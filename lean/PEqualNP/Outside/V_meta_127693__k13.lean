import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127693__k13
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
def w0 : Nat := 14757395258967641292
def w1 : Nat := 12297829382473034410
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18446744069414584320
def w6 : Nat := 17361376567555522560
def w7 : Nat := 11574427654092267680
def w8 : Nat := 12297641735351828480
def w9 : Nat := 71776119077928960
def w10 : Nat := 13889313184910721216
def w11 : Nat := 18429010879589711808
def w12 : Nat := 18428729679490842624
def w13 : Nat := 18374686483949813760
def w14 : Nat := 18432388630850633676
def w15 : Nat := 14699973487531969536
def w16 : Nat := 17294086455919964160
def w17 : Nat := 18446744072850505728
def w18 : Nat := 9838263505978427528
def w19 : Nat := 18432107379212156928
def w20 : Nat := 723578337436019370
def w21 : Nat := 12249977906276641280
def w22 : Nat := 18446744072109424640
def w23 : Nat := 17348130476094714048
def w24 : Nat := 18442240478376099840
def w25 : Nat := 11574251045037015040
def w26 : Nat := 18229670572478745804
def w27 : Nat := 12295014589755599520
def w28 : Nat := 17216961135462248174
def w29 : Nat := 18446744072850558156
def w30 : Nat := 868294004923223244
def w31 : Nat := 225176545447116
def w32 : Nat := 264913582878960
def w33 : Nat := 67553994426286080
def w34 : Nat := 723401728380766730
def w35 : Nat := 3472328296227680304
def w36 : Nat := 5497853135693827148
def w37 : Nat := 47851476196393130
def w38 : Nat := 868082074056920076
def w39 : Nat := 5787213827046133840
def w40 : Nat := 15046755950319947984
def w41 : Nat := 12249978636421081770
def w42 : Nat := 13889101254044418048
def w43 : Nat := 18429010054955990784
def w44 : Nat := 17347865768670265344
def w45 : Nat := 2863311530
def w46 : Nat := 3472275313511104512
def w47 : Nat := 8102099357864587376
def w48 : Nat := 4557361348983324672
def w49 : Nat := 18442520853841248000
def w50 : Nat := 13775712468136176
def w51 : Nat := 14757170082422194176
def w52 : Nat := 17072280789786094828
def w53 : Nat := 768438411859724970
def w54 : Nat := 2459565876494606882
def w55 : Nat := 2497847057451721386
def w56 : Nat := 9799982325021313024
def w57 : Nat := 11529390970613309440
def w58 : Nat := 57421771435671756
def w59 : Nat := 18446744069616700428
def w60 : Nat := 3038287259199220266
def w61 : Nat := 5533882482476993740
def w62 : Nat := 8138128704647753968
def w63 : Nat := 12294826985584066560
def w64 : Nat := 4957412933946328268
def w65 : Nat := 5832250510525092080
def w66 : Nat := 67555025218437360
def w67 : Nat := 922126094231669964
def w68 : Nat := 3526372316402430192
def w69 : Nat := 6872211557990727680
def w70 : Nat := 9259542123273814144
def w71 : Nat := 4042322160
def w72 : Nat := 3038428546443422378
def w73 : Nat := 9982943851654580874
def w74 : Nat := 12288259087233755784
def w75 : Nat := 18446744072277196800
def w76 : Nat := 18446744073453699072
def w77 : Nat := 732585536692857514
def w78 : Nat := 1098596834357477376
def w79 : Nat := 3472540227093983472
def w80 : Nat := 14974187289516638208
def w81 : Nat := 18442521884633399280
def w82 : Nat := 18446649520004508160
def w83 : Nat := 18446744072648392704
def w84 : Nat := 187647121205930
def w85 : Nat := 3002396888967850
def w86 : Nat := 3689292520605548544
def w87 : Nat := 12286007253059807872
def w88 : Nat := 14757183328101338124
def w89 : Nat := 17072245467975044300
def w90 : Nat := 17361429550272098352
def w91 : Nat := 1085086035472220160
def w92 : Nat := 13889366167627297008
def w93 : Nat := 18229445395933298688
def w94 : Nat := 18229723555195321596
def w95 : Nat := 18446687779573189836
def w96 : Nat := 14355223815585792
def w97 : Nat := 1084522862180368332
def w98 : Nat := 6845575888801652480
def w99 : Nat := 8574984534393648896
def w100 : Nat := 8608349214746279936
def w101 : Nat := 13835269164735971328
def w102 : Nat := 18446744072277895850
def w103 : Nat := 4294901760
def w104 : Nat := 9757796331596458
def w105 : Nat := 723401728919775914
def w106 : Nat := 6148820867675914240
def w107 : Nat := 15046526358548119552
def w108 : Nat := 17348130682253144304
def w109 : Nat := 18085043209519168250
def w110 : Nat := 18389041707765399552
def w111 : Nat := 18446744070694653004
def w112 : Nat := 4919131752989213764
def w113 : Nat := 5832249823330324560
def w114 : Nat := 6866968313454157644
def w115 : Nat := 11719107999768421026
def w116 : Nat := 14902110926454845166
def w117 : Nat := 17050888365133589664
def w118 : Nat := 17197820544983690922
def w119 : Nat := 17361640450346250240
def w120 : Nat := 17506092235042726434
def w121 : Nat := 17908837185407744136
def w122 : Nat := 18062524867779689130
def w123 : Nat := 18084954904991541930
def w124 : Nat := 18446742978492890880
def w125 : Nat := 572697258
def w126 : Nat := 17732923536900096
def w127 : Nat := 732409065076558378
def w128 : Nat := 2314885530818453536
def w129 : Nat := 2459715994191571626
def w130 : Nat := 3674993371882992384
def w131 : Nat := 4340569318434327756
def w132 : Nat := 5787390436101386480
def w133 : Nat := 12259548785631472298
def w134 : Nat := 14757319616003606528
def w135 : Nat := 17072020291429597184
def w136 : Nat := 17361552489416007680
def w137 : Nat := 17361641480329887744
def w138 : Nat := 17723071912712929280
def w139 : Nat := 18446612136609155072
def w140 : Nat := 18446638524888227840
def w141 : Nat := 18446744072277852160
def w142 : Nat := 808513776
def w143 : Nat := 280375465148160
def w144 : Nat := 5476460711041321984
def w145 : Nat := 6143003626529903936
def w146 : Nat := 11565420317396476032
def w147 : Nat := 12153149036796881064
def w148 : Nat := 12259548201515919906
def w149 : Nat := 12288071586141437952
def w150 : Nat := 12587190073825341102
def w151 : Nat := 17307333372014493696
def w152 : Nat := 17307597460963651632
def w153 : Nat := 17506321826814554866
def w154 : Nat := 17940239237504338056
def w155 : Nat := 18374311181117467306
def w156 : Nat := 18388477864458649392
def w157 : Nat := 18428941610357145792
def w158 : Nat := 18429011085748142064
def w159 : Nat := 18446744072275623936
def w160 : Nat := 18446744073389473792
def w161 : Nat := 18446744073456844800
def w162 : Nat := 18446744073456906480
def w163 : Nat := 4042260480
def w164 : Nat := 187604171532960
def w165 : Nat := 12009596145805994
def w166 : Nat := 13511005043687472
def w167 : Nat := 57420895262343168
def w168 : Nat := 71777214288363520
def w169 : Nat := 144865785184168618
def w170 : Nat := 3399936244479623168
def w171 : Nat := 3688504376926679856
def w172 : Nat := 4665800408420073664
def w173 : Nat := 5497994422938029260
def w174 : Nat := 5796221163741925488
def w175 : Nat := 8101975731525910528
def w176 : Nat := 12152963597288865792
def w177 : Nat := 12252793386188843690
def w178 : Nat := 12297829381900337152
def w179 : Nat := 12731870419501494448
def w180 : Nat := 12898506148373639936
def w181 : Nat := 14770906057852898508
def w182 : Nat := 14901859258551110154
def w183 : Nat := 15046614663075745872
def w184 : Nat := 15986934255957377024
def w185 : Nat := 17063273453090303180
def w186 : Nat := 17294087486712115440
def w187 : Nat := 17578393774649966592
def w188 : Nat := 17938111029669066992
def w189 : Nat := 18080451305363122858
def w190 : Nat := 18420003542893920160
def w191 : Nat := 18432951804142485504
def w192 : Nat := 18446744069427953664
def w193 : Nat := 18446744072901033984
def w194 : Nat := 18446744073705357312
def w195 : Nat := 2863267840
def w196 : Nat := 56075093029632
def w197 : Nat := 262705969688302
def w198 : Nat := 3602876266761420
def w199 : Nat := 9570295239278626
def w200 : Nat := 13510798885257216
def w201 : Nat := 45036683478958240
def w202 : Nat := 47850746051952640
def w203 : Nat := 66992066674950382
def w204 : Nat := 70369817935872250
def w205 : Nat := 614750729487779976
def w206 : Nat := 2350914877601620128
def w207 : Nat := 2459528347070365696
def w208 : Nat := 3026465129785993728
def w209 : Nat := 3038240899322216448
def w210 : Nat := 3038251937388169738
def w211 : Nat := 3399973773903864354
def w212 : Nat := 3688504170768249600
def w213 : Nat := 3689348595698578176
def w214 : Nat := 4340357387568024588
def w215 : Nat := 4899991162510656512
def w216 : Nat := 4921383587163161676
def w217 : Nat := 5764695485306654720
def w218 : Nat := 5796397635358224624
def w219 : Nat := 5823242624073486416
def w220 : Nat := 5823243173829300432
def w221 : Nat := 6076481798644432896
def w222 : Nat := 6124988953138320640
def w223 : Nat := 6151635617443676160
def w224 : Nat := 6160642816700514304
def w225 : Nat := 8070573679429316608
def w226 : Nat := 9838301035402668714
def w227 : Nat := 9857404096456984780
def w228 : Nat := 9946914504871414282
def w229 : Nat := 9982979173465631402
def w230 : Nat := 10127624197330734220
def w231 : Nat := 10304393179985645312
def w232 : Nat := 11595820078744772844
def w233 : Nat := 11596945995831746800
def w234 : Nat := 11683078652985254434
def w235 : Nat := 12153113714985830536
def w236 : Nat := 12249977906278869674
def w237 : Nat := 12285819786327228416
def w238 : Nat := 12288259233262643882
def w239 : Nat := 12295013902560832000
def w240 : Nat := 12295014632705272490
def w241 : Nat := 12297829379609766570
def w242 : Nat := 12303552709864128512
def w243 : Nat := 12610271374108307200
def w244 : Nat := 12659337080509235200
def w245 : Nat := 13474975696904305408
def w246 : Nat := 13902823983795978432
def w247 : Nat := 14450019894223751304
def w248 : Nat := 14468034567615334600
def w249 : Nat := 14753792382700879872
def w250 : Nat := 14770906264011328764
def w251 : Nat := 14771750482783227084
def w252 : Nat := 14902075604643794638
def w253 : Nat := 15046791272130998512
def w254 : Nat := 16186184042337591456
def w255 : Nat := 16204198715729174752
def w256 : Nat := 16915778495085341418
def w257 : Nat := 16927600444109941482
def w258 : Nat := 17149969068787297792
def w259 : Nat := 17207319646845054476
def w260 : Nat := 17348129651460993024
def w261 : Nat := 17352634144442609872
def w262 : Nat := 17357049576982356128
def w263 : Nat := 17361394228461047824
def w264 : Nat := 17361641479790960800
def w265 : Nat := 17361641480329937088
def w266 : Nat := 17364755143450165452
def w267 : Nat := 17365863605790044400
def w268 : Nat := 17870556004450629632
def w269 : Nat := 18068717592146672362
def w270 : Nat := 18082157223423818288
def w271 : Nat := 18084767257870336000
def w272 : Nat := 18085043209249663658
def w273 : Nat := 18374910784321932288
def w274 : Nat := 18384537154654240546
def w275 : Nat := 18388197282835070976
def w276 : Nat := 18388477658300219136
def w277 : Nat := 18389322083230547712
def w278 : Nat := 18413248040372076424
def w279 : Nat := 18422818335611355050
def w280 : Nat := 18429010878159432320
def w281 : Nat := 18432387754677305088
def w282 : Nat := 18436892453817352192
def w283 : Nat := 18440739275636648618
def w284 : Nat := 18446462600164474880
def w285 : Nat := 18446462601596108800
def w286 : Nat := 18446518678120772352
def w287 : Nat := 18446744070560433228
def w288 : Nat := 18446744070846218240
def w289 : Nat := 18446744072244166656
def w290 : Nat := 18446744072275099648
def w291 : Nat := 18446744072849719296
def w292 : Nat := 18446744073692839680
def w293 : Nat := 707406378
def w294 : Nat := 1061093376
def w295 : Nat := 1600061440
def w296 : Nat := 1886417008
def w297 : Nat := 2004287488
def w298 : Nat := 2324335242
def w299 : Nat := 3435973836
def w300 : Nat := 3486449664
def w301 : Nat := 3503345872
def w302 : Nat := 3722248192
def w303 : Nat := 4244425932
def w304 : Nat := 4290772992
def w305 : Nat := 75642964034764
def w306 : Nat := 84439057059020
def w307 : Nat := 88991722393840
def w308 : Nat := 124176094490864
def w309 : Nat := 211930866303168
def w310 : Nat := 262413911912106
def w311 : Nat := 275608051448490
def w312 : Nat := 281251638476748
def w313 : Nat := 2815479912202410
def w314 : Nat := 4222124651642880
def w315 : Nat := 11868308901603882
def w316 : Nat := 13511829677408496
def w317 : Nat := 13698514725939898
def w318 : Nat := 17732924967157760
def w319 : Nat := 18014394217310890
def w320 : Nat := 45035996284190720
def w321 : Nat := 70369474338488490
def w322 : Nat := 70932570320928972
def w323 : Nat := 71776995251257548
def w324 : Nat := 71777214289019050
def w325 : Nat := 71777214291247104
def w326 : Nat := 71777214293475498
def w327 : Nat := 71777214294393072
def w328 : Nat := 144715667487203874
def w329 : Nat := 578721382704613384
def w330 : Nat := 723390690314813440
def w331 : Nat := 737194002242800138
def w332 : Nat := 759431075163933322
def w333 : Nat := 778570823828900362
def w334 : Nat := 778747724941929198
def w335 : Nat := 868153267434835148
def w336 : Nat := 881804803808480460
def w337 : Nat := 1075813776603614958
def w338 : Nat := 1080880403494997760
def w339 : Nat := 1081145110919446464
def w340 : Nat := 1085102592520617984
def w341 : Nat := 1085102592554306058
def w342 : Nat := 1085367505901322240
def w343 : Nat := 1085367506103487692
def w344 : Nat := 1139129231013249024
def w345 : Nat := 1220494122279768304
def w346 : Nat := 2314850209007403008
def w347 : Nat := 2315026818062655648
def w348 : Nat := 2315037856128608938
def w349 : Nat := 2315115122590281968
def w350 : Nat := 3074316605982386858
def w351 : Nat := 3472399489605595376
def w352 : Nat := 3544614382542585856
def w353 : Nat := 3612504973555937826
def w354 : Nat := 3617008641903833650
def w355 : Nat := 3688729501932519408
def w356 : Nat := 3689348814421884928
def w357 : Nat := 4195677041891871242
def w358 : Nat := 4557361348629626880
def w359 : Nat := 4557377905728555530
def w360 : Nat := 4557642819614592204
def w361 : Nat := 4669178159680995532
def w362 : Nat := 4679311413463761136
def w363 : Nat := 5479838462302243852
def w364 : Nat := 5692636791740321536
def w365 : Nat := 5787125522518507520
def w366 : Nat := 5787213827585143024
def w367 : Nat := 5796221026302971984
def w368 : Nat := 5796256348114022512
def w369 : Nat := 6076574518398440532
def w370 : Nat := 6142909893163614208
def w371 : Nat := 6143191093262483392
def w372 : Nat := 6147507294877799760
def w373 : Nat := 6148914690950168576
def w374 : Nat := 6148914691219673168
def w375 : Nat := 6158391016886304768
def w376 : Nat := 6187101464517476352
def w377 : Nat := 6221347583828601514
def w378 : Nat := 6293499005738876928
def w379 : Nat := 6533133897166379690
def w380 : Nat := 6727533419927764992
def w381 : Nat := 6867144785070456780
def w382 : Nat := 6872493027072409600
def w383 : Nat := 7397838219962377898
def w384 : Nat := 7812738666512280684
def w385 : Nat := 8084084684473004080
def w386 : Nat := 8102064036053536848
def w387 : Nat := 8286749760128316160
def w388 : Nat := 8463671076683317248
def w389 : Nat := 8606378889908846592
def w390 : Nat := 8606510212828919664
def w391 : Nat := 9151454082924314368
def w392 : Nat := 9223512776490647552
def w393 : Nat := 9277556796665397440
def w394 : Nat := 9280934547926319308
def w395 : Nat := 9291067801709084912
def w396 : Nat := 9836011671804479616
def w397 : Nat := 9838113388281462784
def w398 : Nat := 9838338564826909900
def w399 : Nat := 9838826464521914506
def w400 : Nat := 9982791526344425472
def w401 : Nat := 9982802564410378762
def w402 : Nat := 9982941644041390216
def w403 : Nat := 10088217099286645760
def w404 : Nat := 10091594850547567628
def w405 : Nat := 10344486871501832192
def w406 : Nat := 10344636989198796936
def w407 : Nat := 11538398307309101088
def w408 : Nat := 11574427653553258496
def w409 : Nat := 11574438692158220970
def w410 : Nat := 11574515958619894000
def w411 : Nat := 11579599069595762688
def w412 : Nat := 11579775678651015328
def w413 : Nat := 11595643143272005632
def w414 : Nat := 11595644019445334220
def w415 : Nat := 11595819752327258272
def w416 : Nat := 11718929183099977728
def w417 : Nat := 11718966712524218914
def w418 : Nat := 12250053549240676044
def w419 : Nat := 12250066897999035120
def w420 : Nat := 12250071364765024000
def w421 : Nat := 12258985242972432928
def w422 : Nat := 12258985792728246944
def w423 : Nat := 12259361138510266368
def w424 : Nat := 12259548055487031808
def w425 : Nat := 12285961073571430528
def w426 : Nat := 12286100986426097600
def w427 : Nat := 12288258503118203392
def w428 : Nat := 12288822045777242762
def w429 : Nat := 12297266286490593928
def w430 : Nat := 12297829381934025226
def w431 : Nat := 12297829382439346336
def w432 : Nat := 12297829382470806016
def w433 : Nat := 12321754755499010730
def w434 : Nat := 12321755120570116778
def w435 : Nat := 12442333119093935116
def w436 : Nat := 12541591127587597998
def w437 : Nat := 12646300720891473792
def w438 : Nat := 12659530246073876480
def w439 : Nat := 12682330067674640384
def w440 : Nat := 12695841072718327856
def w441 : Nat := 12948693356635160576
def w442 : Nat := 13525154109072801792
def w443 : Nat := 13889241991532806144
def w444 : Nat := 13907046108447621312
def w445 : Nat := 14142644529479861316
def w446 : Nat := 14178457530170343424
def w447 : Nat := 14178532589018825796
def w448 : Nat := 14178673876263027908
def w449 : Nat := 14612502982425184778
def w450 : Nat := 14699974363705298124
def w451 : Nat := 14757245141270676548
def w452 : Nat := 14757395257687539712
def w453 : Nat := 14757395259776093388
def w454 : Nat := 14757451334060670924
def w455 : Nat := 14758014507352522752
def w456 : Nat := 14901848220485156864
def w457 : Nat := 14902073397030603980
def w458 : Nat := 14916149568230969088
def w459 : Nat := 14974412466062085324
def w460 : Nat := 15010726603536781392
def w461 : Nat := 15348501729628968192
def w462 : Nat := 15408221703705526272
def w463 : Nat := 15875430926332779600
def w464 : Nat := 15914838024376868060
def w465 : Nat := 16131612394020339712
def w466 : Nat := 16204163393918124224
def w467 : Nat := 16717616907389298688
def w468 : Nat := 16861734294521965056
def w469 : Nat := 17005851681654631424
def w470 : Nat := 17072196900484849824
def w471 : Nat := 17216886076613765802
def w472 : Nat := 17216923606038006988
def w473 : Nat := 17294086455923110128
def w474 : Nat := 17303093792615755808
def w475 : Nat := 17307597254805221376
def w476 : Nat := 17307598285597372656
def w477 : Nat := 17330115802703130752
def w478 : Nat := 17339122452204154880
def w479 : Nat := 17339123139398922400
def w480 : Nat := 17352369368298684416
def w481 : Nat := 17361376563513262080
def w482 : Nat := 17361464872083148880
def w483 : Nat := 17361641479251992736
def w484 : Nat := 17361641479252013296
def w485 : Nat := 17361641480599371776
def w486 : Nat := 17361641480599392336
def w487 : Nat := 17361641480868896928
def w488 : Nat := 17361641481135255552
def w489 : Nat := 17361641481138339840
def w490 : Nat := 17361939663537963042
def w491 : Nat := 17365863399631614144
def w492 : Nat := 17506054705618485248
def w493 : Nat := 17601461820663854148
def w494 : Nat := 17651002172490708212
def w495 : Nat := 17709373389397054788
def w496 : Nat := 17723342344503427072
def w497 : Nat := 17940362863843014904
def w498 : Nat := 18082515458056126464
def w499 : Nat := 18082791409704958714
def w500 : Nat := 18085043208676966400
def w501 : Nat := 18085043208946470992
def w502 : Nat := 18158790778715962368
def w503 : Nat := 18216212550151634124
def w504 : Nat := 18374779942438196480
def w505 : Nat := 18377782339327164330
def w506 : Nat := 18378345435309604812
def w507 : Nat := 18384256633160204288
def w508 : Nat := 18388290810042930448
def w509 : Nat := 18388478689092370416
def w510 : Nat := 18401426606743552000
def w511 : Nat := 18410996206198128512
def w512 : Nat := 18412967080791375872
def w513 : Nat := 18419722480234004480
def w514 : Nat := 18420002855699152640
def w515 : Nat := 18422817605466914560
def w516 : Nat := 18422818334753423360
def w517 : Nat := 18428729678060584960
def w518 : Nat := 18429010878159388672
def w519 : Nat := 18429855579397947392
def w520 : Nat := 18429949329944106308
def w521 : Nat := 18430135954863095552
def w522 : Nat := 18430136246920871748
def w523 : Nat := 18432201129758315844
def w524 : Nat := 18432201164118054220
def w525 : Nat := 18442521883774550016
def w526 : Nat := 18444642395887274120
def w527 : Nat := 18445899429735890892
def w528 : Nat := 18446462598985482240
def w529 : Nat := 18446462602168762368
def w530 : Nat := 18446462602741415936
def w531 : Nat := 18446462602775101440
def w532 : Nat := 18446462602977214464
def w533 : Nat := 18446650207199275680
def w534 : Nat := 18446650250148948650
def w535 : Nat := 18446743854666219468
def w536 : Nat := 18446744069425070080
def w537 : Nat := 18446744069616749772
def w538 : Nat := 18446744069953552384
def w539 : Nat := 18446744069987246626
def w540 : Nat := 18446744069987281578
def w541 : Nat := 18446744070121990698
def w542 : Nat := 18446744070223098096
def w543 : Nat := 18446744071014645760
def w544 : Nat := 18446744071301001328
def w545 : Nat := 18446744071705198592
def w546 : Nat := 18446744071705242282
def w547 : Nat := 18446744071738919562
def w548 : Nat := 18446744072648454384
def w549 : Nat := 18446744072715763712
def w550 : Nat := 18446744072715781188
def w551 : Nat := 18446744072917930192
def w552 : Nat := 18446744073136832512
def w553 : Nat := 18446744073423202986
def w554 : Nat := 18446744073659010252
def w555 : Nat := 18446744073659019504
def w556 : Nat := 18446744073706209024
def w557 : Nat := 18446744073709486080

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
def s0_d_1 : List (List Nat) := [[w109,w94],[w34,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w109],[w34,w0,w2],[w1,w2,w94],[w38,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [4112]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1736164148113840152
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,2,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s1_d_2 : List (List Nat) := [[w18,w28,w2],[w1,w0,w153],[w1,w0,w40],[w1,w0,w494],[w1,w179,w0],[w1,w52,w2],[w36,w1,w2],[w1,w248,w2],[w354,w1,w2],[w34,w39,w0],[w0,w257,w2],[w60,w0,w2],[w147,w0,w2],[w369,w0,w2],[w38,w35,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 15 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w18,w1,w0,w2],[w1,w0,w28,w2],[w54,w1,w0,w2],[w112,w1,w0,w2],[w7,w1,w0,w2],[w1,w0,w2,w109],[w34,w1,w0,w2],[w39,w1,w0,w2],[w1,w10,w0,w2],[w1,w0,w2,w94],[w38,w1,w0,w2],[w35,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 15) (nx := s1_x_2) (decHints s1_P 17 [12734510242861429262,28423090]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 12 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 12) (nx := s1_x_3) (decHints s1_P 12 [204618808509216]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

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
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w0,w255],[w464,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w28,w2],[w54,w0,w2],[w7,w0,w2],[w39,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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
def s3_d_2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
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
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w0,w153],[w252,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w28,w2],[w54,w0,w2],[w0,w2,w109],[w34,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 16782920098433788136
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64,128]
def s5_QM : List Nat := [1,2,4,16]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 17451714848096318
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32]
def s6_QM : List Nat := [1,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [142]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 155939516545892906
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,9],[0,2,4,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,512]
def s7_QM : List Nat := [1,4,16,64,128,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [78]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 162695019067736642
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (71777214294589695,5,[1,2,0],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(71777214294589695,5,[1,2,0],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,6,9],[0,2,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,64,512]
def s8_QM : List Nat := [1,4,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 8191 3 13 8192 67117057 549755813887 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [3582]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 164946853241684554
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(71777214294589695,4,[1,0,2],false),(14757395258967641292,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,64,512]
def s9_QM : List Nat := [1,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,2,3,4,5,6]]
def s9_d_3 : List (List Nat) := [[w36,w1,w2,w4],[w1,w0,w2,w190],[w1,w248,w2,w4],[w204,w1,w0,w2],[w34,w39,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 5 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w7,w1,w0,w2,w4],[w1,w0,w2,w109,w4],[w34,w1,w0,w2,w4],[w39,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 5) (nx := s9_x_3) (decHints s9_P 10 [439445885728]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decHints s9_P 12 [2168448165412544992]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 209983536720642794
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512]
def s10_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_4 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 211109453807616750
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,512]
def s11_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 264027556895392682
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,128,256,512]
def s12_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 786453085251308266
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,128,512,2048]
def s13_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 858511778817641450
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,8,9,11],[0,2,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,256,512,2048]
def s14_QM : List Nat := [1,4,16,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [2558]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 1079191527864536826
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s15_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [110]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 1796963670810433776
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(2,[(2,0,1)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(1,[(2,0,1)]),(1,[(1,0,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,6,7,11,12],[0,1,2,3,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,64,128,2048,4096]
def s16_QM : List Nat := [1,2,4,8,256,512,1024,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,2,0,6,9,11,13,4,5,7,8,12,17,3,15,27],[14,16,18,19,10,20,21,22,23,24,25,26,28]]
def s16_d_1 : List (List Nat) := [[w467,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 1 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w28,w2,w268],[w144,w21,w2],[w208,w15,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 1) (nx := s16_x_1) (decHints s16_P 1 [5]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 3 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w1,w0,w2,w268],[w7,w1,w469,w2],[w144,w1,w2,w4],[w1,w180,w2,w4],[w36,w21,w2,w4],[w10,w0,w468,w2],[w208,w0,w2,w4],[w0,w461,w2,w4],[w60,w15,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 3) (nx := s16_x_2) (decHints s16_P 7 [27448249141]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 9 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w70,w1,w0,w2,w4],[w1,w0,w2,w497,w4],[w329,w1,w0,w2,w4],[w47,w1,w0,w2,w4],[w18,w7,w0,w2,w4],[w18,w1,w10,w2,w4],[w34,w7,w0,w2,w4],[w7,w1,w52,w2,w4],[w36,w7,w1,w2,w4],[w36,w1,w0,w2,w4],[w36,w1,w2,w4],[w1,w448,w0,w2,w4],[w10,w0,w257,w2,w4],[w60,w1,w0,w2,w4],[w60,w10,w0,w2,w4],[w60,w0,w2,w4],[w38,w1,w10,w2,w4],[w115,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 9) (nx := s16_x_3) (decHints s16_P 33 [3678879127345142595,482803543149252788,292117248795]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 18 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w18,w1,w0,w2,w4],[w7,w1,w0,w2,w4],[w34,w1,w0,w2,w4],[w1,w10,w0,w2,w4],[w38,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 18) (nx := s16_x_4) (decHints s16_P 113 [3108094364303560193,3104862691910488288,13523055198753587633,504879110358705920,9378747096168930167,986385627335367472,16234237604509055979,13836774481803682448,5452242463631479985,106721]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 5 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 5) (nx := s16_x_5) (decHints s16_P 20 [12826817026778136837,2116107029]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 3385069721987198714
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192]
def s17_QM : List Nat := [1,4,256,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s17_d_3 : List (List Nat) := [[w15,w118,w2,w4],[w1,w15,w16,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w1,w15,w2,w4],[w1,w0,w16,w2,w4],[w338,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 9 [13473235525]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 3 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 10 [1726447489311150]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 12171163710188464360
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,6,7,11,13,15],[0,1,2,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,64,128,2048,8192,32768]
def s18_QM : List Nat := [1,2,4,16,256,512,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [78]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 12172289627275438316
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s19_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 16764905425042204840
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s20_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [78]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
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
def s21_d_3 : List (List Nat) := [[w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 3996647458484974
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (12297829382473034410,4,[4,3,1,2],true) := mkSlice (w := 1) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(281470681808895,5,[0,2,1,3],false),(3689348814741910323,5,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(1085102592571150095,4,[0,1,4,3],false),(12297829382473034410,4,[4,3,1,2],true),(93823560602965,4,[2,1,3],false),(264913582878960,4,[0,1,3],false),(5787213827046133840,4,[1,3,4],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(7,[(1,0,1)]),(0,[(3,0,2)]),(6,[(0,0,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,9,12,13,17,18,19],[0,4,8,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,512,4096,8192,131072,262144,524288]
def s22_QM : List Nat := [1,16,256,1024,2048,16384,32768,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 12 12 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[2,0,4,3,1,5,7,8,6,13,12,24,17,18,14,15],[16,19,20,25,26,27,39,21,22,23,29,9,30,10,11,28],[31,32,33,34,35,36,37,38,40]]
def s22_d_3 : List (List Nat) := [[w28,w263,w4,w95],[w28,w119,w4,w95]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w28,w2,w4,w3,w286],[w196,w28,w2,w4,w3],[w130,w258,w28,w2,w3],[w203,w130,w28,w2,w3],[w197,w28,w2,w4,w95],[w28,w2,w4,w95,w124],[w28,w2,w273,w4,w3],[w345,w0,w28,w4,w3],[w0,w28,w263,w4,w3],[w337,w0,w2,w4,w3],[w250,w28,w2,w4,w3],[w213,w28,w2,w4,w3],[w0,w28,w119,w4,w3],[w1,w0,w119,w4,w95],[w353,w0,w2,w4,w3],[w143,w1,w0,w119,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (decHints s22_P 7 [161087642]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 16 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w130,w28,w2,w4,w3],[w28,w2,w4,w3,w95],[w0,w255,w28,w2,w4,w3],[w0,w258,w28,w2,w4,w3],[w203,w0,w28,w2,w4,w3],[w197,w0,w28,w2,w4,w3],[w0,w28,w16,w2,w4,w3],[w66,w0,w28,w2,w4,w3],[w0,w28,w2,w4,w3,w124],[w143,w0,w28,w2,w4,w3],[w1,w0,w2,w4,w156,w3],[w1,w0,w458,w2,w4,w3],[w130,w1,w2,w4,w14,w3],[w1,w2,w4,w14,w3,w95],[w1,w0,w2,w4,w3,w535],[w312,w1,w0,w2,w4,w3],[w1,w0,w2,w4,w3,w286],[w196,w1,w0,w2,w4,w3],[w1,w0,w2,w4,w95,w124],[w1,w0,w2,w273,w4,w3],[w323,w1,w0,w2,w4,w3],[w0,w2,w122,w4,w3],[w1,w0,w2,w503,w4,w3],[w1,w0,w250,w2,w4,w3],[w213,w1,w0,w2,w4,w3],[w1,w0,w119,w4,w3,w124],[w1,w0,w119,w4,w3],[w143,w1,w0,w2,w4,w124],[w1,w0,w454,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 16) (nx := s22_x_4) (decHints s22_P 85 [9301543238665633806,13203165289286998796,13597875235650318358,2594232199275354893,3752953180824613539,4520964588748518658,12349475507219991467,2736]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 29 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w0,w28,w2,w4,w3],[w35,w1,w0,w2,w4,w3],[w1,w0,w2,w4,w14,w3],[w130,w1,w0,w2,w4,w3],[w1,w0,w2,w4,w3,w95],[w1,w0,w16,w2,w4,w3],[w66,w1,w0,w2,w4,w3],[w1,w0,w2,w4,w3,w124],[w143,w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 29) (nx := s22_x_5) (decHints s22_P 241 [8447360957891928094,13198732973007656117,6131874624072087670,299012955354226737,366216550345081614,14128761740987150,3683956681375136180,1011624111351021570,12710588681938272267,4738669880180743688,2672652184696101724,2369775249908638076,11241306909017584678,3618478758472593922,4739217377766531874,3619992236305680816,96013417918972982,14649000409371311068,295199721064]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 9 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 9) (nx := s22_x_6) (decHints s22_P 28 [5405358111115319822,4855798676032062896,293739]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 4145957701597882
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s23_B s14_B s14_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,6,[0,1,4,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,7,9,11,12,13,15,17,18,19],[0,2,6,8,10,14,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,128,512,2048,4096,8192,32768,131072,262144,524288]
def s23_QM : List Nat := [1,4,64,256,1024,16384,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 : List (List Nat) := [[w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [7678]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 17643510907711150
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,17,25),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (6148914691236517205,6,[1,4,2,3],false) := mkSlice (w := 0) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (67555025218437360,3,[0,4,1],false) := mkSlice (w := 4) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (3472328296227680304,3,[0,4,3],false) := mkSlice (w := 4) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,6,[0,4,1,2],false),(6148914691236517205,6,[1,4,2,3],false),(18446462603027742720,5,[0,1,2,3],false),(3689348814741910323,4,[0,2,4,3],false),(14757395258967641292,4,[4,2,3,0],true),(17361641481138401520,4,[0,1,3,4],false),(71776119077928960,4,[0,1,2],false),(6148820867675914240,4,[1,2,3],false),(67555025218437360,3,[0,4,1],false),(3472328296227680304,3,[0,4,3],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(1,[(0,0,2)]),(0,[(0,2,3)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[(3,2,3)]),(0,[(0,1,3)]),(0,[(0,2,3),(0,1,3)]),(0,[(0,1,3),(1,0,4)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,7,9,10,11,13,15,17,18,19,20,21],[0,4,6,8,12,14,16,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,128,512,1024,2048,8192,32768,131072,262144,524288,1048576,2097152]
def s24_QM : List Nat := [1,16,64,256,4096,16384,65536,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 18 18 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[3,2,1,4,8,0,7,6,9,10,21,18,26,11,20,22],[23,24,25,27,19,28,5,13,29,12,14,15,16,17,30,31],[32,33]]
def s24_d_3 : List (List Nat) := [[w39,w28,w11,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w1,w28,w2,w11,w3],[w39,w1,w0,w11,w3],[w1,w0,w2,w12,w3],[w126,w1,w0,w2,w3],[w10,w0,w123,w4,w3],[w0,w2,w155,w4,w3],[w86,w150,w2,w4,w3],[w150,w0,w6,w4,w3],[w9,w150,w0,w2,w3],[w38,w0,w123,w4,w3],[w1,w0,w2,w158,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (decHints s24_P 3 [264971]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 11 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w1,w0,w2,w11,w3],[w48,w1,w0,w2,w4,w3],[w1,w10,w0,w6,w4,w3],[w9,w1,w10,w0,w2,w3],[w1,w0,w2,w93,w4,w3],[w9,w1,w0,w2,w94,w3],[w150,w0,w2,w4,w3],[w1,w0,w2,w187,w4,w3],[w38,w86,w1,w2,w4,w3],[w38,w1,w0,w6,w4,w3],[w9,w38,w1,w0,w2,w3],[w9,w35,w1,w0,w2,w3],[w0,w471,w2,w4,w3],[w1,w92,w0,w2,w4,w3],[w0,w6,w2,w123,w4,w3],[w0,w2,w123,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 11) (nx := s24_x_4) (decHints s24_P 49 [1493605435953610763,7710237346661822915,5239857576136702788,13020683004145624603,1640]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 16 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w1,w10,w0,w2,w4,w3],[w1,w0,w2,w94,w4,w3],[w38,w1,w0,w2,w4,w3],[w35,w1,w0,w2,w4,w3],[w1,w51,w0,w2,w4,w3],[w86,w1,w0,w2,w4,w3],[w1,w0,w6,w2,w4,w3],[w91,w1,w0,w2,w4,w3],[w9,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 16) (nx := s24_x_5) (decHints s24_P 234 [804742665893483154,3098682193913861376,13478906665314564907,3798015871692578352,153129794809476145,915491868572386062,12341142003529040910,9444984674225169282,2576165484785315971,3481406208120741920,4675619742239690760,3466423918065562819,1036499081794555408,1465768921943191600,3675577353716712478,16232246571843211536,2167891773884931682,404225701306]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 9 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 9) (nx := s24_x_6) (decHints s24_P 21 [1491225442994142690,12890844823159723441,1]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 156010435045900970
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,3,11),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (281470681808895,7,[1,2,0,3],false) := mkSlice (w := 0) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (12297829382473034410,5,[3,1,2,4],true) := mkSlice (w := 1) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (280375465148160,5,[1,2,0],false) := mkSlice (w := 8) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (12297641735351828480,4,[1,2,3],true) := mkSlice (w := 17) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(281470681808895,7,[1,2,0,3],false),(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(12297829382473034410,5,[3,1,2,4],true),(280375465148160,5,[1,2,0],false),(225176545447116,4,[2,0,3],false),(264913582878960,4,[1,0,3],false),(12297641735351828480,4,[1,2,3],true),(13889313184910721216,4,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(3,[(0,0,1)]),(0,[(0,0,2)]),(3,[(3,0,1)]),(0,[(2,0,2)]),(3,[(0,0,2)]),(0,[(0,1,2)]),(3,[(3,0,2)]),(0,[(2,1,2)]),(1,[(0,0,2)]),(2,[(0,0,2)]),(1,[(3,0,2)]),(2,[(3,0,2)]),(3,[(0,1,2)]),(0,[(0,0,1)]),(0,[(0,0,2),(2,1,4)]),(1,[(2,0,2)]),(5,[(0,0,2)]),(5,[(2,0,2)]),(0,[(0,1,2),(2,0,4)]),(2,[(2,0,2)]),(5,[(0,1,2)]),(5,[(2,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(1,[(0,0,2),(1,3,4)]),(2,[(0,0,2),(1,3,4)]),(0,[(0,0,3),(1,2,4)]),(0,[(0,0,3),(2,2,4)]),(3,[(2,1,2)]),(0,[(0,0,3),(0,1,4)]),(0,[(0,0,3),(2,1,4)]),(3,[(3,1,2)]),(7,[(0,0,2)]),(5,[(3,0,1)]),(6,[(0,0,2)]),(0,[(0,1,3),(1,2,4)]),(0,[(0,1,3),(2,2,4)]),(0,[(0,1,3),(0,0,4)]),(0,[(0,1,3),(2,0,4)]),(5,[(2,0,1)]),(1,[(3,0,2),(2,0,2)]),(3,[(2,0,1),(3,0,1)]),(5,[(0,0,2),(2,1,3)]),(2,[(3,0,2),(2,0,2)]),(3,[(2,0,2),(3,0,2)]),(5,[(0,1,2),(2,0,3)]),(3,[(1,0,3),(2,0,1)]),(3,[(1,0,3),(2,0,2)]),(0,[(0,2,3),(0,0,3),(1,2,5)]),(0,[(0,2,3),(0,0,3),(2,2,5)]),(0,[(0,2,3),(0,1,3),(1,2,5)]),(0,[(0,2,3),(0,1,3),(2,2,5)]),(5,[(3,0,2),(2,0,2)]),(5,[(3,0,2)]),(5,[(3,1,2)]),(5,[(3,1,2),(2,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,7,9,14,17,19,21,25],[0,2,4,6,8,10,11,12,13,15,16,18,20,22,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,128,512,16384,131072,524288,2097152,33554432]
def s25_QM : List Nat := [1,4,16,64,256,1024,2048,4096,8192,32768,65536,262144,1048576,4194304,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 66 66 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[8,9,5,1,2,3,18,19,0,6,7,14,10,26,30,66],[67,27,31,52,70,83,55,68,69,72,20,25,29,34,76,22],[71,75,85,86,93,107,109,115,134,139,21,35,73,74,78,88],[92,94,99,103,108,111,112,113,116,117,79,90,91,96,98,100],[101,102,104,114,118,123,126,128,129,131,132,133,141,142,43,49],[77,80,81,84,87,95,110,119,121,122,124,125,136,137,140,143],[147,32,33,37,46,89,105,106,120,127,130,144,145,148,149,150],[151,197,218,219,23,24,28,38,41,42,44,82,97,135,138,146],[152,154,156,157,158,163,175,198,199,203,206,212,222,12,16,40],[48,50,51,53,54,155,159,160,161,162,165,167,169,170,172,173],[174,179,180,182,183,184,188,189,190,192,194,200,201,202,205,207],[208,209,211,214,216,220,221,223,224,227,230,232,233,234,235,237],[238,239,240,241,242,243,244,247,250,4,11,13,15,17,36,39],[45,47,56,57,58,59,60,61,62,63,64,65,153,164,166,168],[171,176,177,178,181,185,186,187,191,193,195,196,204,210,213,215],[217,225,226,228,229,231,236,245,246,248,249,251,252]]
def s25_d_3 : List (List Nat) := [[w1,w90,w121,w4],[w30,w1,w121,w4],[w79,w1,w117,w4],[w1,w88,w117,w4],[w172,w1,w502,w3],[w1,w15,w259,w2],[w1,w0,w16,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 7 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w61,w1,w2,w4,w3],[w62,w1,w0,w4,w3],[w70,w1,w15,w16,w3],[w47,w18,w1,w90,w4],[w225,w1,w0,w6,w4],[w231,w1,w0,w6,w4],[w66,w47,w1,w15,w3],[w47,w1,w15,w6,w4],[w31,w62,w18,w1,w4],[w55,w62,w0,w4,w3],[w55,w0,w2,w4,w139],[w64,w1,w188,w4,w3],[w1,w0,w188,w4,w139],[w62,w1,w0,w4,w139],[w32,w62,w1,w0,w4],[w308,w62,w1,w0,w4],[w31,w62,w1,w0,w4],[w56,w1,w10,w16,w3],[w1,w10,w121,w4,w3],[w53,w18,w10,w4,w3],[w32,w68,w18,w1,w4],[w53,w18,w15,w2,w3],[w18,w1,w16,w90,w4],[w31,w1,w2,w121,w4],[w31,w205,w1,w2,w4],[w31,w53,w18,w2,w4],[w1,w0,w6,w121,w4],[w36,w7,w1,w88,w4],[w144,w1,w51,w2,w4],[w1,w180,w51,w2,w4],[w58,w36,w1,w16,w3],[w36,w1,w51,w16,w4],[w32,w61,w7,w1,w4],[w53,w61,w2,w4,w3],[w53,w0,w2,w4,w140],[w65,w1,w185,w4,w3],[w1,w185,w2,w4,w140],[w61,w1,w2,w4,w140],[w31,w61,w1,w2,w4],[w306,w61,w1,w2,w4],[w32,w61,w1,w2,w4],[w57,w1,w10,w15,w3],[w1,w10,w117,w4,w3],[w55,w7,w10,w4,w3],[w1,w51,w117,w2,w4],[w32,w1,w0,w117,w4],[w32,w206,w1,w0,w4],[w55,w7,w0,w16,w3],[w32,w55,w7,w0,w4],[w7,w1,w15,w88,w4],[w31,w67,w7,w1,w4],[w62,w1,w0,w4,w82],[w64,w1,w134,w2,w4],[w172,w1,w94,w4,w3],[w38,w64,w1,w16,w3],[w64,w1,w88,w2,w4],[w61,w1,w2,w4,w82],[w65,w1,w0,w136,w4],[w35,w65,w1,w15,w3],[w65,w1,w0,w90,w4],[w21,w1,w15,w134,w2],[w21,w1,w0,w16,w136],[w1,w443,w0,w2,w4],[w1,w10,w134,w2,w4],[w1,w10,w0,w136,w4],[w351,w1,w0,w2,w4],[w335,w1,w0,w2,w4],[w32,w68,w21,w1,w0],[w21,w1,w15,w88,w2],[w1,w0,w2,w270,w4],[w21,w1,w0,w16,w90],[w31,w67,w21,w1,w2],[w1,w0,w259,w2,w4],[w55,w1,w10,w16,w3],[w53,w1,w10,w15,w3],[w62,w0,w118,w4,w3],[w383,w0,w2,w4,w3],[w1,w15,w51,w254,w4],[w68,w1,w15,w88,w4],[w32,w228,w1,w0,w4],[w67,w1,w16,w90,w4],[w31,w234,w1,w2,w4],[w61,w2,w122,w4,w3],[w379,w0,w2,w4,w3],[w1,w247,w16,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 7) (nx := s25_x_3) (decHints s25_P 24 [12811349051374062353,1059964531534138813,23787]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 85 = s25_d_4.length := by decide +kernel
def s25_d_5_0 : List (List Nat) := [[w36,w18,w1,w2,w4,w3],[w47,w70,w1,w0,w4,w3],[w31,w70,w18,w1,w2,w4],[w36,w70,w1,w2,w4,w3],[w392,w1,w0,w2,w4,w3],[w391,w1,w0,w2,w4,w3],[w70,w1,w15,w2,w4,w3],[w70,w1,w0,w16,w4,w3],[w47,w18,w1,w10,w4,w3],[w31,w47,w18,w1,w2,w4],[w225,w1,w0,w2,w4,w3],[w231,w1,w0,w2,w4,w3],[w47,w7,w1,w0,w4,w3],[w47,w1,w15,w2,w4,w3],[w66,w47,w1,w0,w4,w3],[w64,w18,w1,w2,w4,w3],[w62,w18,w1,w0,w4,w3],[w99,w56,w1,w0,w2,w3],[w31,w56,w18,w1,w2,w4],[w55,w56,w0,w2,w4,w3],[w64,w56,w1,w2,w4,w3],[w56,w1,w0,w188,w4,w3],[w62,w56,w1,w0,w4,w3],[w62,w1,w0,w2,w4,w3],[w62,w1,w0,w4,w3],[w56,w1,w0,w2,w4,w139],[w56,w1,w10,w2,w4,w3],[w56,w1,w0,w16,w2,w3],[w32,w56,w1,w0,w2,w4],[w99,w18,w1,w15,w2,w3],[w31,w99,w18,w1,w2,w4],[w395,w1,w0,w2,w4,w3],[w99,w21,w1,w0,w2,w3],[w99,w1,w10,w2,w4,w3],[w32,w99,w1,w0,w2,w4],[w18,w7,w1,w10,w4,w3],[w18,w21,w1,w15,w2,w3],[w18,w1,w101,w2,w4,w3],[w18,w1,w10,w16,w4,w3],[w18,w15,w118,w2,w4,w3],[w55,w18,w15,w2,w4,w3],[w68,w18,w1,w2,w4,w3],[w18,w1,w15,w16,w2,w3],[w32,w18,w1,w15,w2,w4],[w18,w1,w90,w2,w4],[w31,w18,w1,w16,w2,w4],[w1,w0,w2,w121,w4,w3],[w205,w1,w0,w2,w4,w3],[w53,w18,w0,w2,w4,w3],[w1,w439,w0,w2,w4,w3],[w364,w1,w0,w2,w4,w3],[w1,w179,w0,w16,w4,w3],[w362,w1,w0,w2,w4,w3],[w1,w245,w0,w16,w2,w3],[w1,w0,w2,w493,w4,w3],[w53,w112,w0,w2,w4,w3],[w67,w112,w1,w2,w4,w3],[w32,w70,w7,w1,w0,w4],[w36,w7,w1,w10,w4,w3],[w32,w36,w7,w1,w0,w4],[w144,w1,w0,w2,w4,w3],[w1,w180,w0,w2,w4,w3],[w58,w36,w1,w2,w4,w3],[w36,w1,w0,w16,w4,w3],[w61,w7,w1,w2,w4,w3],[w65,w7,w1,w0,w4,w3],[w98,w57,w1,w0,w2,w3],[w32,w57,w7,w1,w0,w4],[w53,w57,w0,w2,w4,w3],[w57,w1,w185,w2,w4,w3],[w61,w57,w1,w2,w4,w3],[w61,w1,w0,w2,w4,w3],[w61,w1,w2,w4,w3],[w65,w57,w1,w0,w4,w3],[w57,w1,w0,w2,w4,w140],[w57,w1,w10,w0,w4,w3],[w57,w1,w15,w0,w2,w3],[w31,w57,w1,w0,w2,w4],[w98,w7,w1,w0,w16,w3],[w32,w98,w7,w1,w0,w4],[w394,w1,w0,w2,w4,w3],[w98,w21,w1,w0,w2,w3],[w98,w1,w10,w0,w4,w3],[w31,w98,w1,w0,w2,w4],[w7,w21,w1,w0,w16,w3],[w7,w1,w101,w0,w4,w3],[w7,w1,w10,w15,w4,w3],[w1,w0,w117,w2,w4,w3],[w206,w1,w0,w2,w4,w3],[w55,w7,w0,w2,w4,w3],[w7,w1,w15,w0,w16,w3],[w32,w7,w1,w15,w0,w4],[w31,w7,w1,w0,w16,w4],[w7,w0,w16,w122,w4,w3],[w53,w7,w0,w16,w4,w3],[w67,w7,w1,w0,w4,w3],[w7,w1,w88,w0,w4],[w403,w1,w0,w2,w4,w3],[w387,w1,w0,w2,w4,w3],[w230,w1,w15,w2,w4,w3],[w361,w1,w0,w2,w4,w3],[w1,w243,w15,w0,w2,w3],[w1,w0,w463,w2,w4,w3],[w55,w39,w0,w2,w4,w3],[w68,w39,w1,w0,w4,w3],[w62,w21,w1,w0,w4,w3],[w56,w1,w0,w2,w4,w82],[w64,w1,w0,w2,w4,w82],[w64,w21,w1,w15,w2,w3],[w172,w1,w0,w2,w4,w3],[w1,w440,w0,w2,w4,w3],[w305,w64,w1,w0,w2,w4],[w38,w64,w1,w2,w4,w3],[w64,w1,w0,w16,w2,w3],[w32,w64,w1,w0,w2,w4],[w61,w21,w1,w2,w4,w3],[w57,w1,w0,w2,w4,w82],[w65,w1,w0,w2,w4,w82],[w65,w21,w1,w0,w16,w3],[w404,w1,w0,w2,w4,w3],[w307,w65,w1,w0,w2,w4],[w35,w65,w1,w0,w4,w3],[w65,w1,w15,w0,w2,w3],[w31,w65,w1,w0,w2,w4],[w21,w1,w15,w0,w2,w82],[w21,w1,w134,w0,w2,w4],[w21,w1,w0,w16,w2,w82],[w21,w1,w0,w136,w2,w4],[w1,w10,w0,w2,w4,w82],[w1,w134,w0,w2,w4],[w1,w0,w136,w2,w4],[w21,w1,w101,w0,w2,w3],[w21,w1,w10,w15,w2,w3],[w21,w1,w10,w0,w16,w3],[w21,w15,w0,w118,w2,w3],[w55,w21,w15,w0,w2,w3],[w68,w21,w1,w0,w2,w3],[w32,w21,w1,w15,w0,w2],[w21,w418,w1,w0,w2,w4],[w21,w1,w0,w90,w2,w4],[w31,w21,w1,w0,w16,w2],[w21,w0,w16,w2,w122,w3],[w53,w21,w0,w16,w2,w3],[w67,w21,w1,w0,w2,w3],[w21,w419,w1,w0,w2,w4],[w21,w1,w88,w0,w2,w4],[w393,w1,w0,w2,w4,w3],[w385,w1,w0,w2,w4,w3],[w227,w1,w10,w2,w4,w3],[w363,w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 85) (nx := s25_x_4) (decHints s25_P 356 [12883428566925054208,16935155303642684188,677211395068746525,7347279052982636812,4421217572430934076,13123360682235751450,3446330962790281720,441089579608550161,14667235162500358161,2165581616037148959,17370102354949755213,1157145922008969345,144683292274794364,5435028641510288142,1509285459341745952,1085860814554792719,12974736357573067699,3150505234511384820,14050029276194995120,2942556178196960752,508643509595646993,12824513121705856513,9294545356143264272,9291134585418796491,2072184264457051600,17116910108845148336,2958586361337585547,18138545613111566082,13699899463269429202,3030644021114210811,17437690966762987659,13991293349012672635,15145094329960206578,15056308439383777520,14776276275615895343,17509731197574623922,3076710612441169933,8740843094145439,17299154302898639439,11767626755617824546,3289809856287217]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := [[w233,w1,w10,w0,w4,w3],[w350,w1,w0,w2,w4,w3],[w67,w1,w101,w2,w4,w3],[w68,w1,w101,w0,w4,w3],[w55,w1,w10,w2,w4,w3],[w68,w1,w10,w15,w4,w3],[w1,w10,w15,w16,w3],[w53,w1,w10,w0,w4,w3],[w67,w1,w10,w16,w4,w3],[w62,w1,w15,w0,w4,w3],[w1,w15,w0,w2,w4,w139],[w56,w0,w118,w2,w4,w3],[w1,w15,w0,w254,w4,w3],[w310,w1,w15,w0,w2,w4],[w55,w215,w0,w2,w4,w3],[w1,w0,w460,w2,w4,w3],[w55,w1,w0,w16,w2,w3],[w32,w55,w1,w0,w2,w4],[w68,w1,w15,w0,w16,w3],[w32,w68,w1,w15,w0,w4],[w228,w1,w0,w2,w4,w3],[w32,w68,w1,w0,w4],[w53,w1,w15,w0,w2,w3],[w67,w1,w15,w16,w2,w3],[w1,w15,w88,w2,w4],[w1,w0,w16,w90,w4],[w31,w53,w1,w0,w2,w4],[w31,w67,w1,w16,w2,w4],[w31,w67,w1,w2,w4],[w61,w1,w16,w2,w4,w3],[w1,w0,w16,w2,w4,w140],[w57,w0,w2,w122,w4,w3],[w1,w247,w16,w2,w4,w3],[w311,w1,w0,w16,w2,w4],[w53,w217,w0,w2,w4,w3],[w1,w445,w0,w2,w4,w3],[w234,w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 85) (nx := s25_x_4) (decHints s25_P 143 [12811353273450684432,1300997207435693770,1292835662702973473,80820644597500780,11523811882487981103,12755305884784991198,13627398865288425992,17951121547105714495,15860763111627661106,4752107963874804767,3598709254641491519,3598675177506140385,2455674631005208383,17428177323993022225,4679446158986452770,3743128939241029435,356248170671]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := (s25_d_5_0 ++ s25_d_5_1)
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append s25_l_5_0 s25_l_5_1)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 187 = s25_d_5.length := by decide +kernel
def s25_d_6 : List (List Nat) := [[w70,w18,w1,w0,w2,w4,w3],[w70,w1,w0,w2,w4,w3],[w47,w18,w1,w0,w2,w4,w3],[w47,w1,w0,w2,w4,w3],[w56,w18,w1,w0,w2,w4,w3],[w56,w1,w0,w2,w4,w3],[w99,w18,w1,w0,w2,w4,w3],[w99,w1,w0,w2,w4,w3],[w18,w7,w1,w0,w2,w4,w3],[w18,w21,w1,w0,w2,w4,w3],[w18,w1,w10,w2,w4,w3],[w18,w1,w15,w2,w4,w3],[w31,w18,w1,w2,w4],[w18,w1,w0,w16,w2,w4,w3],[w32,w18,w1,w0,w2,w4],[w1,w179,w0,w2,w4,w3],[w1,w245,w0,w2,w4,w3],[w112,w1,w0,w16,w2,w4,w3],[w70,w7,w1,w0,w2,w4,w3],[w36,w7,w1,w0,w2,w4,w3],[w36,w1,w0,w2,w4,w3],[w57,w7,w1,w0,w2,w4,w3],[w57,w1,w0,w2,w4,w3],[w98,w7,w1,w0,w2,w4,w3],[w98,w1,w0,w2,w4,w3],[w7,w21,w1,w0,w2,w4,w3],[w7,w1,w10,w0,w4,w3],[w7,w1,w15,w0,w2,w4,w3],[w31,w7,w1,w0,w2,w4],[w7,w1,w0,w16,w4,w3],[w32,w7,w1,w0,w4],[w230,w1,w0,w2,w4,w3],[w1,w243,w0,w2,w4,w3],[w39,w1,w15,w0,w2,w4,w3],[w56,w21,w1,w0,w2,w4,w3],[w64,w21,w1,w0,w2,w4,w3],[w64,w1,w0,w2,w4,w3],[w57,w21,w1,w0,w2,w4,w3],[w65,w21,w1,w0,w2,w4,w3],[w65,w1,w0,w2,w4,w3],[w21,w1,w0,w2,w4,w82],[w1,w0,w2,w4,w82],[w21,w1,w10,w0,w2,w4,w3],[w21,w1,w15,w0,w2,w3],[w31,w21,w1,w0,w2,w4],[w21,w1,w0,w16,w2,w3],[w32,w21,w1,w0,w2,w4],[w227,w1,w0,w2,w4,w3],[w233,w1,w0,w2,w4,w3],[w222,w1,w10,w0,w2,w4,w3],[w1,w101,w0,w2,w4,w3],[w309,w1,w0,w2,w4],[w1,w10,w15,w2,w4,w3],[w1,w10,w0,w16,w4,w3],[w56,w1,w15,w0,w2,w4,w3],[w1,w15,w0,w118,w2,w4,w3],[w55,w1,w15,w0,w2,w4,w3],[w55,w1,w0,w2,w4,w3],[w215,w1,w15,w0,w2,w4,w3],[w1,w101,w15,w0,w2,w4,w3],[w68,w1,w15,w0,w2,w4,w3],[w68,w1,w0,w2,w4,w3],[w1,w15,w0,w16,w2,w3],[w32,w1,w15,w0,w2,w4],[w1,w0,w90,w2,w4],[w31,w1,w0,w16,w2,w4],[w57,w1,w0,w16,w2,w4,w3],[w1,w0,w16,w2,w122,w4,w3],[w53,w1,w0,w16,w2,w4,w3],[w53,w1,w0,w2,w4,w3],[w217,w1,w0,w16,w2,w4,w3],[w1,w101,w0,w16,w2,w4,w3],[w67,w1,w0,w16,w2,w4,w3],[w67,w1,w0,w2,w4,w3],[w1,w88,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 187) (nx := s25_x_5) (decHints s25_P 1464 [6565598568641547028,1017446279535745457,17781004468393926941,6035205044904657827,2292579862977860085,14200311395271450398,2281947941565460976,1029388742168725448,1221068870240579405,1989480965870891232,1126447165989023019,1509906267844575282,18121670372641220267,4833504981660933115,5988380477221977411,3486059920568291155,9033425966818657283,1157861829747081488,12704742729022115584,12893843812162584542,232719133791161391,801620992973715920,12878077683481379630,15686366371365527794,15568668605520530651,98519243390652216,4679845643023343633,3557282662920880384,1013838632366899219,5532165385979240144,17297870999720595700,14703460164442415041,13699735795041001172,15798691332590129462,15798631903667417585,12999894015947521,12969028941688738994,18387935341620039441,2079539322919035104,5702385262608404379,1009702559152045763,17559730795229159995,17311568622149531458,4631093751828186131,815980564870795012,18161887222364619327,1013104510762224636,1022601901880919034,5832180218790543135,1535446066966819905,4520223577222388494,13064737183694344735,1233424645165642995,233943376536351504,1089042186757013790,153192021820245261,17671855849255336799,16145849913462706133,1270279058791723039,6773764838167539759,5697952095932192847,1294205544196404570,12947624237322998240,6847426398376718608,5693868372302170035,8003300060473286458,2319623942046693298,7548073671013103814,17765662613933831279,155004970392818100,7749277031608616879,3393303351401050342,9727431186811826023,17850421188239884603,17053710375051068838,52618376551403531,8897906685192429810,14034182918439943279,42486026281633522,17355451118991180290,3240041001647796966,16293477746198326285,15802868976461070081,168391990068715317,3891957824553469174,17306611774591555315,17743994953689825031,5702226603800461351,251922500900614158,895953830166093856,8042396696256578110,3346076602562838790,17744028870887032816,16285110763100393319,540201101529449072,8149112828592136194,6862925574649684960,9177774959848321296,16153037485414399928,797541774711260658,12731869918263768544,9158209687986974211,17405574452917284905,1747140741075038547,1153271157376418318,12102810383527456736,3319731357815346511,5480348029872644370,1292938748909982047,2369213230025604223,6866883151023645201,8935061117562011153,18099701366778554354,2454897150355704839,14051089533526739391,7273876513454485887,13889664342499704593,9436782171205379568,7129355500632143919,7779951183763404847,16222328663324083185,10315763638437250032,1747148284960466163,2878485233536074286,17608826179003751743,6409219415435353160,7561845656568076111,1234287705300791521,10312749541666853154,9579644597274333479,5256044860223448305,648818177771381729,224902350388592905,2168640527666122209,15604725589600145426,5699673705886789402,1310014845440155951,15852608775517180462,18113210035631606002,2456044071930478407,14266717370190008255,932558311286568319,17874540639287320578,17955696645322317009,10589985107845349266,13659143940572563855,1303404462485618455,18054764869119852302,2801647925598408021,4568886248384434688,1985900458056872220,1035564035800604833,4472602478767501329,103455281517034]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 75 = s25_d_6.length := by decide +kernel
def s25_d_7 : List (List Nat) := [[w18,w1,w0,w2,w4,w3],[w112,w1,w0,w2,w4,w3],[w7,w1,w0,w2,w4,w3],[w39,w1,w0,w2,w4,w3],[w21,w1,w0,w2,w4,w3],[w222,w1,w0,w2,w4,w3],[w1,w10,w0,w2,w4,w3],[w1,w15,w0,w2,w4,w3],[w31,w1,w0,w2,w4],[w1,w0,w16,w2,w4,w3],[w32,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 75) (nx := s25_x_6) (decHints s25_P 573 [12976020292217926115,16047762884960828860,1165592154351732881,17501898766097778368,10455985951993226065,2177772519223725967,5827783197185859632,16153901921374367968,44755783776976441,8948988203653719134,5815566921607733388,205091768805423663,49558218894216705,18019097393190261806,16158434011154022425,233635228539744320,17356961887962615566,9015720333492084784,136266885334382065,3906411160779709956,1100927032325371151,12397335586201973495,8075218428803686912,14224454306791051488,6545185045599100507,16163947183572263454,1084809018633936947,13601398985177714696,2184773722804568015,14051478233335324704,5497941998458641971,1288948243833813452,76588139775349213,16397871102126395885,17983986883265044295,2279100820767071442,6327867271965438735,15925558770648868284,2891561524786053441,2176749594064986144,2387504133202699042,17078638376823102735,3676014336846002433,17718007605793720016,5616264373980963296,2251820645616451615,2518042286677630538,5485176670565380573,16209037945657685278,16438703792672621889,3315182787562169425,18014966012955984365,851255105209503841,8515862796559362]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 11 = s25_d_7.length := rfl
def s25_d_8 : List (List Nat) := [[w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 11) (nx := s25_x_7) (decHints s25_P 35 [6168765203130037067,9462939352262895708,9494124873711627550,46]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T : Nat := 192223950026762922
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(13889313184910721216,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,5,7,9,11,13,14,15,17,19,21,23,25],[0,2,4,6,8,10,12,16,18,20,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,32,128,512,2048,8192,16384,32768,131072,524288,2097152,8388608,33554432]
def s26_QM : List Nat := [1,4,16,64,256,1024,4096,65536,262144,1048576,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 4 4 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,4,5,6,7,8,9,10,11,12,13,3,14,15]]
def s26_d_4 : List (List Nat) := [[w47,w1,w0,w4,w3],[w36,w1,w2,w4,w3],[w1,w451,w2,w4,w3],[w1,w0,w482,w4,w3],[w1,w0,w2,w504,w3],[w398,w1,w2,w4,w3],[w410,w1,w0,w4,w3],[w420,w1,w0,w2,w3],[w79,w1,w0,w4,w3],[w30,w1,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 10 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w18,w1,w0,w2,w4,w3],[w112,w1,w0,w2,w4,w3],[w7,w1,w0,w2,w4,w3],[w39,w1,w0,w2,w4,w3],[w8,w1,w0,w2,w4,w3],[w1,w0,w2,w4,w3,w534],[w84,w1,w0,w2,w4,w3],[w106,w1,w0,w2,w4,w3],[w1,w51,w0,w2,w4,w3],[w31,w1,w0,w2,w4,w3],[w1,w0,w6,w2,w4,w3],[w32,w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 10) (nx := s26_x_4) (decHints s26_P 20 [11570452712354038066,1773746]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 12 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 12) (nx := s26_x_5) (decHints s26_P 32 [13445621896047837459,4467882063879475730,16645403195]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 858779784776974250
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,18,22),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s27_B s16_B s16_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,19,21,22,23,24,25,27],[0,2,4,6,16,18,20,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,16777216,33554432,134217728]
def s27_QM : List Nat := [1,4,16,64,65536,262144,1048576,67108864,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_7 : List (List Nat) := [[w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [7678]) s27_cfg (LevelN_nil true s27_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 12144132869648326784
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[7,13,15,19,23,27,29,31],[0,1,2,3,4,5,6,8,9,10,11,12,14,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [128,8192,32768,524288,8388608,134217728,536870912,2147483648]
def s28_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_4 : List (List Nat) := [[w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 12144212343723190472
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (281470681808895,5,[1,0,2,3],false) := mkSlice (w := 0) s29_B s20_B s20_L (by decide +kernel)
def s29_Z : List SliceD := [(281470681808895,5,[1,0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,11,13,14,15,19,23,27,29,31],[0,1,2,4,5,8,9,10,12,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,64,128,2048,8192,16384,32768,524288,8388608,134217728,536870912,2147483648]
def s29_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w1,w0,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [174]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def stop_T : Nat := 378302364474166348
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,19,27),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,9,[1,4,0,2,3],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,8,[5,0,4,1,2],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[5,1,2,3,4],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,1,0,2,3],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,7,[5,2,0,4,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,7,[5,0,1,3,4],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (16711935,7,[0,4,1,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395258967641292,6,[4,2,0,3,5],true) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (2863311530,6,[1,4,2,3],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4042322160,6,[1,4,0,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4294901760,6,[1,0,2,3],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (47851476196393130,6,[5,4,1,2],false) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (67555025218437360,6,[5,0,4,1],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18446744069414584320,5,[4,2,3,0,1],true) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3435973836,5,[2,4,0,3],true) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4278255360,5,[1,0,2,4],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3689292520605548544,5,[5,2,0,3],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14699973487531969536,5,[4,0,2,5],true) := mkSlice (w := 10) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (15728880,5,[4,0,1],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (2459565876494606882,4,[5,2,4,3],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3472328296227680304,4,[5,0,4,3],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6148820867675914240,4,[5,1,3,2],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (9838263505978427528,4,[4,2,3,5],true) := mkSlice (w := 3) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,3,0,1],true) := mkSlice (w := 48) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (16711680,4,[0,1,2],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3422604288,4,[0,2,4],true) := mkSlice (w := 10) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (47850746051952640,4,[5,1,2],false) := mkSlice (w := 17) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (22518341739479120,3,[5,1,4],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (23925373025976320,3,[5,1,2],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (45036683478958240,3,[5,4,1],false) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (2314885530818453536,3,[5,4,3],false) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (11141290,4,[4,1,2],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,9,[1,4,0,2,3],false),(71777214294589695,8,[5,0,4,1,2],false),(12297829382473034410,8,[5,1,2,3,4],false),(18446462603027742720,8,[5,1,0,2,3],false),(3689348814741910323,7,[5,2,0,4,3],false),(17361641481138401520,7,[5,0,1,3,4],false),(16711935,7,[0,4,1,2],false),(14757395258967641292,6,[4,2,0,3,5],true),(2863311530,6,[1,4,2,3],false),(4042322160,6,[1,4,0,3],false),(4294901760,6,[1,0,2,3],false),(47851476196393130,6,[5,4,1,2],false),(67555025218437360,6,[5,0,4,1],false),(18446744069414584320,5,[4,2,3,0,1],true),(3435973836,5,[2,4,0,3],true),(4278255360,5,[1,0,2,4],false),(3689292520605548544,5,[5,2,0,3],false),(14699973487531969536,5,[4,0,2,5],true),(15728880,5,[4,0,1],false),(2459565876494606882,4,[5,2,4,3],false),(3472328296227680304,4,[5,0,4,3],false),(6148820867675914240,4,[5,1,3,2],false),(9838263505978427528,4,[4,2,3,5],true),(18446462598732840960,4,[2,3,0,1],true),(16711680,4,[0,1,2],false),(2863267840,4,[1,2,3],false),(3422604288,4,[0,2,4],true),(47850746051952640,4,[5,1,2],false),(22518341739479120,3,[5,1,4],false),(23925373025976320,3,[5,1,2],false),(45036683478958240,3,[5,4,1],false),(2314885530818453536,3,[5,4,3],false),(11141290,4,[4,1,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(0,[(0,0,2)]),(3,[(3,1,2)]),(0,[(3,0,2)]),(3,[(0,2,3)]),(0,[(0,2,3)]),(3,[(2,2,3)]),(0,[(0,1,2)]),(2,[(0,1,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(2,[(1,1,2)]),(3,[(1,1,3)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(3,[(3,1,3)]),(3,[(1,1,4)]),(2,[(0,1,4)]),(1,[(0,2,3)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(2,[(3,1,4)]),(1,[(2,2,3)]),(3,[(1,3,4)]),(3,[(2,3,4)]),(2,[(0,2,4)]),(0,[(0,1,3)]),(2,[(3,2,4)]),(2,[(3,3,4)]),(0,[(2,1,4)]),(8,[(3,0,2)]),(9,[(0,0,2)]),(18,[(0,1,2)]),(0,[(0,1,2),(0,0,2)]),(0,[(0,1,3),(0,0,2)]),(0,[(0,1,4),(0,0,2)]),(0,[(2,1,4),(0,0,2)]),(9,[(3,0,2)]),(0,[(0,1,3),(3,0,2)]),(0,[(0,1,4),(3,0,2)]),(0,[(0,2,3),(0,0,5)]),(3,[(0,2,3),(1,1,5)]),(0,[(0,2,3),(1,0,5)]),(0,[(0,2,3),(2,0,5)]),(0,[(0,2,3),(0,1,5)]),(9,[(2,1,2)]),(18,[(2,0,1)]),(0,[(0,1,2),(0,2,3)]),(0,[(0,0,1),(0,2,3)]),(1,[(0,1,4),(0,2,3)]),(0,[(0,2,3),(3,0,1)]),(5,[(3,2,4)]),(1,[(2,2,3),(0,1,4)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,2,3),(2,1,4)]),(0,[(0,0,1),(2,2,3)]),(12,[(0,2,3)]),(0,[(3,0,1),(2,2,3)]),(12,[(2,2,3)]),(4,[(2,2,4)]),(11,[(0,2,3)]),(11,[(0,1,3)]),(0,[(0,0,3),(0,1,2)]),(0,[(1,0,3),(0,1,2)]),(0,[(0,1,2),(2,0,3)]),(0,[(0,1,2),(3,0,3)]),(0,[(1,0,4),(0,1,2)]),(0,[(0,1,2),(2,0,4)]),(0,[(0,1,2),(1,3,4)]),(0,[(0,1,2),(2,3,4)]),(0,[(0,1,2),(0,1,3)]),(18,[(2,1,2)]),(9,[(3,0,1)]),(18,[(2,0,2)]),(2,[(0,1,2),(0,2,4)]),(0,[(0,0,3),(0,1,3)]),(2,[(0,1,2),(3,3,4)]),(0,[(2,1,4),(0,0,3)]),(2,[(2,1,2),(0,2,4)]),(2,[(2,1,2),(3,3,4)]),(9,[(0,0,1)]),(2,[(0,3,4),(3,1,2)]),(2,[(3,3,4),(3,1,2)]),(6,[(0,0,2)]),(4,[(0,2,4)]),(3,[(1,1,4),(1,3,4)]),(3,[(1,1,4),(0,3,5)]),(4,[(0,1,4)]),(6,[(0,1,2)]),(6,[(2,0,2)]),(6,[(2,1,2)]),(18,[(0,0,2)]),(3,[(1,0,1)]),(4,[(2,1,4)]),(0,[(0,1,3),(0,2,5)]),(0,[(0,1,3),(2,2,5)]),(0,[(0,1,3),(0,0,5)]),(1,[(0,2,4),(1,3,5)]),(5,[(1,2,4)]),(0,[(0,1,3),(1,0,5)]),(0,[(0,1,3),(2,0,5)]),(1,[(0,2,4),(2,3,5)]),(0,[(0,1,3),(3,0,5)]),(32,[(2,0,1)]),(0,[(0,1,2),(0,1,3),(0,0,2)]),(9,[(2,0,2)]),(8,[(2,0,2)]),(9,[(3,1,2)]),(0,[(0,1,2),(0,1,3),(0,2,3)]),(3,[(1,0,1),(0,2,3)]),(0,[(0,1,3),(2,2,5),(0,2,3)]),(6,[(2,0,1),(0,0,3)]),(0,[(2,1,4),(2,2,5),(0,2,3)]),(3,[(1,0,1),(2,2,3)]),(12,[(1,2,3)]),(12,[(3,2,3)]),(11,[(0,2,3),(0,1,3)]),(27,[(1,0,1)]),(0,[(0,1,2),(0,0,3),(0,1,3)]),(9,[(0,1,2)]),(6,[(0,1,2),(0,0,1)]),(0,[(0,1,2),(0,1,3),(2,2,6)]),(4,[(3,0,2)]),(0,[(0,0,3),(0,1,3),(1,0,6)]),(18,[(3,0,2)]),(1,[(0,2,3),(2,1,5)]),(24,[(2,0,1)]),(4,[(0,0,1)]),(3,[(3,1,3),(1,0,1)]),(0,[(0,0,1),(0,2,5)]),(3,[(1,0,1),(0,2,5)]),(6,[(0,1,2),(2,0,4)]),(3,[(1,0,1),(1,3,4)]),(0,[(0,0,1),(0,3,5)]),(3,[(1,0,1),(0,3,5)]),(3,[(1,0,1),(3,3,5)]),(3,[(1,0,1),(3,4,5)]),(6,[(0,0,3),(1,1,4)]),(3,[(2,3,4),(1,3,4)]),(2,[(0,2,4),(1,0,5)]),(0,[(0,1,3),(0,1,4),(0,2,5)]),(0,[(0,1,3),(0,1,4),(2,2,5)]),(3,[(1,1,3),(3,1,3)]),(0,[(0,1,3),(1,0,5),(0,1,4)]),(6,[(0,1,3),(2,0,4),(0,0,3)]),(11,[(0,1,3),(1,0,4)]),(2,[(0,1,2),(0,2,4),(1,0,6)]),(6,[(0,2,3),(0,1,3),(1,2,5)]),(2,[(2,1,2),(0,2,4),(1,0,6)]),(18,[(0,0,2),(2,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,10,11,14,18,19,21,26,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,56,58],[0,1,4,5,7,8,9,12,13,15,16,17,20,22,23,24,25,27,28,29,30,31,54,55,57,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,1024,2048,16384,262144,524288,2097152,67108864,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,72057594037927936,288230376151711744]
def stop_QM : List Nat := [1,2,16,32,128,256,512,4096,8192,32768,65536,131072,1048576,4194304,8388608,16777216,33554432,134217728,268435456,536870912,1073741824,2147483648,18014398509481984,36028797018963968,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 181 181 1073741823 34 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[17,16,28,11,12,27,31,4,9,5,18,26,21,14,6,3],[25,23,2,87,35,122,89,46,22,7,30,56,45,33,47,43],[82,119,0,37,92,145,63,117,91,39,132,59,19,32,36,105],[48,34,52,111,126,187,38,51,24,29,103,1,50,54,68,75],[104,181,184,196,198,15,41,188,189,191,192,264,278,285,20,57],[72,109,139,182,185,186,197,199,200,203,237,251,254,279,286,287],[296,101,183,190,211,212,213,215,221,223,226,233,235,240,241,253],[258,259,260,265,266,268,269,272,275,297,298,299,123,125,127,131],[133,146,193,194,195,201,202,204,210,216,218,219,220,222,227,228],[229,234,236,238,239,250,261,263,270,271,276,281,282,284,289,291],[292,294,295,305,307,308,42,49,60,78,84,90,96,102,148,208],[214,225,231,248,252,256,257,267,273,274,277,288,290,293,300,301],[302,306,309,319,330,341,506,69,74,81,85,88,97,130,147,150],[207,217,224,230,242,243,244,255,262,283,303,304,318,321,324,327],[331,332,333,334,337,344,365,366,367,369,383,403,411,464,489,530],[642,648,40,53,55,61,65,93,106,107,116,120,129,140,155,161],[162,165,180,205,232,246,247,249,310,312,314]]
def stop_d_4 : List (List Nat) := [[w1,w0,w2,w12,w22],[w7,w0,w269,w3,w5],[w1,w2,w12,w141,w29],[w45,w8,w2,w12,w29],[w8,w0,w262,w12,w5],[w27,w0,w2,w19,w75],[w1,w0,w2,w12,w75]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 7 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w1,w0,w135,w2,w13,w160],[w7,w8,w0,w6,w4,w111],[w1,w0,w2,w11,w3,w22],[w1,w0,w23,w4,w3,w22],[w1,w0,w2,w4,w19,w22],[w1,w51,w0,w2,w13,w22],[w25,w1,w0,w2,w12,w5],[w7,w8,w0,w6,w11,w5],[w7,w8,w0,w2,w12,w5],[w114,w8,w0,w6,w4,w5],[w7,w8,w0,w44,w4,w5],[w97,w7,w8,w0,w4,w5],[w7,w8,w0,w6,w43,w5],[w7,w8,w0,w6,w4,w83],[w7,w87,w0,w23,w3,w5],[w7,w1,w0,w6,w12,w5],[w7,w41,w0,w23,w3,w5],[w7,w41,w0,w2,w19,w5],[w105,w0,w2,w4,w3,w17],[w7,w1,w0,w6,w13,w83],[w7,w41,w0,w108,w3,w5],[w37,w20,w0,w23,w3,w5],[w37,w20,w0,w2,w19,w5],[w132,w1,w0,w2,w12,w5],[w218,w1,w0,w11,w3,w5],[w1,w0,w2,w11,w3,w290],[w1,w2,w11,w3,w141,w29],[w1,w0,w2,w12,w5,w141],[w1,w0,w2,w518,w3,w5],[w195,w1,w0,w2,w12,w5],[w39,w8,w0,w2,w12,w5],[w87,w8,w0,w2,w12,w5],[w145,w8,w0,w2,w12,w5],[w8,w0,w2,w12,w5,w102],[w8,w0,w2,w280,w3,w5],[w45,w8,w2,w11,w3,w29],[w45,w8,w0,w2,w12,w5],[w8,w1,w2,w12,w5,w29],[w8,w0,w2,w12,w283,w5],[w165,w8,w0,w2,w12,w5],[w8,w0,w6,w123,w4,w59],[w63,w1,w0,w2,w19,w5],[w27,w8,w0,w2,w19,w5],[w1,w244,w0,w2,w12,w5],[w224,w1,w0,w2,w12,w5],[w1,w242,w0,w2,w12,w5],[w1,w2,w11,w3,w288,w29],[w45,w106,w2,w11,w3,w29],[w1,w0,w2,w517,w3,w5],[w319,w1,w0,w2,w3,w5],[w1,w0,w2,w12,w285,w5],[w318,w1,w0,w2,w3,w5],[w45,w1,w2,w12,w3,w29],[w1,w2,w12,w3,w29,w194],[w77,w0,w2,w11,w3,w5],[w1,w0,w2,w11,w3,w76],[w78,w1,w0,w2,w12,w5],[w1,w0,w23,w6,w12,w5],[w20,w1,w0,w2,w12,w5],[w1,w6,w2,w26,w12,w5],[w50,w1,w0,w6,w12,w5],[w218,w1,w0,w12,w3,w5],[w1,w0,w2,w12,w3,w290],[w1,w0,w262,w12,w3,w5],[w0,w2,w189,w12,w3,w5],[w77,w0,w2,w12,w3,w5],[w1,w0,w2,w12,w3,w76],[w103,w1,w0,w2,w12,w194],[w241,w1,w0,w2,w12,w5],[w1,w10,w89,w6,w13,w5],[w1,w10,w0,w6,w13,w22],[w214,w1,w6,w26,w13,w5],[w368,w1,w0,w157,w3,w5],[w377,w0,w2,w4,w3,w5],[w321,w1,w0,w6,w3,w59],[w1,w116,w6,w4,w3,w59],[w9,w113,w1,w0,w3,w59],[w27,w0,w2,w523,w3,w5],[w84,w27,w0,w2,w19,w5],[w27,w0,w2,w14,w3,w75],[w63,w27,w0,w2,w19,w5],[w27,w0,w2,w524,w3,w5],[w164,w27,w0,w2,w19,w5],[w85,w1,w0,w2,w19,w5],[w1,w0,w2,w14,w24,w75],[w63,w1,w0,w2,w12,w5],[w1,w0,w2,w520,w24,w5],[w85,w1,w0,w2,w12,w5],[w0,w2,w189,w4,w3,w76],[w77,w0,w2,w43,w3,w5],[w77,w0,w2,w4,w3,w76],[w1,w0,w2,w43,w3,w76],[w1,w0,w2,w269,w3,w5],[w336,w1,w2,w4,w3,w5],[w104,w41,w0,w2,w19,w5],[w9,w1,w0,w2,w19,w159],[w9,w77,w0,w2,w19,w5],[w9,w1,w0,w2,w19,w76],[w50,w422,w0,w2,w3,w5],[w50,w1,w0,w2,w275,w5],[w0,w2,w501,w4,w3,w17],[w125,w0,w2,w271,w4,w17],[w105,w0,w2,w4,w3,w29],[w105,w0,w2,w13,w3,w17],[w9,w105,w0,w2,w3,w17],[w63,w0,w2,w4,w3,w287],[w168,w27,w0,w2,w3,w75],[w9,w1,w0,w2,w24,w75],[w33,w1,w0,w2,w24,w75],[w168,w1,w0,w2,w24,w75],[w1,w0,w2,w43,w3,w22],[w1,w42,w0,w2,w13,w22],[w30,w1,w0,w2,w13,w22],[w20,w1,w0,w2,w519,w5],[w72,w453,w2,w4,w3,w5],[w1,w2,w43,w3,w29,w161],[w343,w1,w2,w43,w3,w5],[w71,w1,w6,w43,w3,w29],[w131,w1,w6,w2,w13,w5],[w360,w1,w2,w4,w3,w5],[w9,w133,w0,w2,w498,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 7) (nx := stop_x_4) (decHints stop_P 39 [9363342140205233679,17802467037489904384,1661574410352930672,18075999883800750367,124607289330372481]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 121 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w1,w0,w484,w2,w4,w3,w5],[w100,w1,w0,w2,w4,w24,w5],[w100,w1,w0,w2,w4,w528,w5],[w8,w0,w6,w2,w154,w4,w5],[w1,w0,w2,w4,w24,w526,w5],[w389,w1,w0,w2,w4,w24,w5],[w1,w0,w6,w2,w154,w13,w5],[w175,w1,w0,w6,w2,w13,w5],[w71,w1,w0,w107,w4,w3,w5],[w1,w0,w107,w2,w13,w3,w5],[w9,w1,w0,w107,w2,w3,w5],[w71,w170,w1,w0,w4,w3,w5],[w9,w170,w1,w0,w2,w3,w5],[w20,w0,w40,w6,w4,w3,w5],[w1,w0,w40,w4,w3,w5,w161],[w163,w1,w0,w40,w4,w3,w5],[w1,w0,w40,w6,w13,w3,w5],[w1,w0,w40,w6,w13,w5],[w9,w1,w0,w40,w6,w3,w5],[w9,w91,w1,w0,w40,w3,w5],[w1,w0,w40,w4,w531,w3,w5],[w1,w0,w40,w489,w4,w3,w5],[w1,w0,w480,w2,w4,w3,w5],[w1,w0,w261,w6,w4,w3,w5],[w1,w0,w6,w2,w4,w282,w5],[w1,w0,w2,w490,w4,w3,w5],[w1,w0,w253,w6,w4,w3,w5],[w1,w0,w485,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w3,w538],[w1,w0,w6,w2,w120,w13,w5],[w71,w1,w0,w120,w4,w3,w5],[w1,w0,w2,w120,w13,w3,w5],[w9,w1,w0,w2,w120,w3,w5],[w20,w0,w107,w2,w4,w3,w5],[w1,w0,w107,w6,w2,w13,w5],[w20,w0,w2,w4,w3,w5,w539],[w9,w211,w1,w0,w2,w3,w5],[w384,w1,w2,w4,w3,w5],[w20,w0,w52,w2,w4,w3,w5],[w1,w0,w52,w2,w4,w3,w22],[w7,w8,w0,w52,w6,w4,w5],[w7,w1,w0,w2,w4,w3,w160],[w48,w1,w52,w2,w4,w3,w5],[w1,w0,w135,w2,w4,w3,w160],[w1,w0,w2,w4,w3,w160],[w1,w0,w135,w2,w13,w5],[w25,w1,w0,w2,w4,w3,w111],[w7,w8,w0,w2,w4,w3,w111],[w86,w7,w1,w2,w4,w3,w111],[w7,w1,w0,w6,w4,w3,w111],[w9,w7,w1,w0,w2,w3,w111],[w36,w1,w0,w2,w4,w3,w22],[w36,w7,w8,w0,w6,w4,w5],[w20,w0,w89,w2,w4,w3,w5],[w20,w0,w2,w4,w3,w5,w22],[w20,w0,w2,w4,w3,w22],[w1,w0,w89,w2,w4,w3,w22],[w173,w1,w0,w2,w4,w3,w22],[w173,w382,w1,w0,w2,w4,w3],[w1,w10,w0,w2,w4,w3,w22],[w35,w1,w0,w2,w4,w3,w22],[w1,w0,w2,w4,w14,w3,w22],[w58,w1,w0,w2,w4,w3,w22],[w1,w51,w0,w2,w4,w3,w22],[w86,w1,w0,w2,w4,w3,w22],[w1,w452,w0,w2,w4,w3,w22],[w356,w1,w0,w2,w4,w3,w22],[w1,w0,w2,w13,w3,w22],[w9,w1,w0,w2,w3,w22],[w168,w1,w0,w2,w4,w3,w22],[w25,w1,w0,w2,w11,w3,w5],[w381,w1,w0,w2,w4,w3,w5],[w25,w1,w0,w23,w4,w3,w5],[w25,w1,w0,w2,w4,w19,w5],[w414,w1,w0,w2,w4,w3,w5],[w69,w1,w0,w23,w4,w3,w5],[w69,w1,w0,w265,w4,w3,w5],[w20,w69,w0,w6,w2,w4,w5],[w7,w8,w0,w2,w11,w3,w5],[w7,w8,w10,w0,w6,w4,w5],[w35,w7,w8,w0,w6,w4,w5],[w114,w8,w0,w2,w4,w3,w5],[w7,w8,w0,w23,w4,w3,w5],[w7,w8,w0,w6,w4,w14,w5],[w7,w8,w0,w2,w4,w19,w5],[w58,w7,w8,w0,w6,w4,w5],[w7,w8,w42,w0,w6,w4,w5],[w7,w8,w0,w6,w26,w4,w5],[w30,w7,w8,w0,w6,w4,w5],[w46,w7,w8,w0,w6,w4,w5],[w7,w8,w0,w6,w4,w49,w5],[w33,w7,w8,w0,w6,w4,w5],[w146,w1,w0,w2,w11,w3,w5],[w7,w87,w0,w2,w11,w3,w5],[w7,w1,w0,w23,w11,w3,w5],[w7,w1,w0,w6,w11,w3,w5],[w7,w1,w0,w2,w12,w3,w5],[w126,w7,w1,w0,w2,w3,w5],[w48,w7,w1,w0,w6,w4,w5],[w411,w1,w0,w2,w4,w3,w5],[w114,w1,w0,w6,w4,w3,w5],[w9,w114,w1,w0,w2,w3,w5],[w7,w74,w0,w23,w4,w3,w5],[w127,w7,w0,w23,w4,w3,w5],[w7,w1,w0,w44,w4,w3,w5],[w78,w7,w1,w0,w4,w3,w5],[w9,w7,w1,w0,w23,w3,w5],[w97,w7,w1,w0,w4,w3,w5],[w7,w1,w0,w6,w4,w19,w5],[w7,w41,w0,w2,w14,w3,w5],[w9,w7,w1,w0,w2,w19,w5],[w7,w1,w0,w108,w4,w3,w5],[w413,w1,w0,w2,w4,w3,w5],[w9,w232,w1,w0,w2,w3,w5],[w7,w1,w0,w6,w4,w110,w5],[w9,w7,w1,w0,w2,w110,w5],[w7,w1,w0,w260,w4,w3,w5],[w408,w1,w0,w2,w4,w3,w17],[w7,w178,w0,w2,w4,w3,w17],[w7,w1,w0,w137,w4,w3,w17],[w7,w1,w0,w2,w158,w3,w5],[w20,w7,w0,w6,w13,w5],[w7,w1,w0,w6,w43,w3,w5],[w7,w1,w0,w6,w4,w3,w83],[w7,w1,w42,w0,w6,w13,w5],[w7,w1,w0,w6,w26,w13,w5],[w30,w7,w1,w0,w6,w13,w5],[w46,w7,w1,w0,w6,w13,w5],[w96,w7,w41,w0,w2,w3,w5],[w33,w7,w41,w0,w2,w3,w5],[w9,w415,w1,w0,w2,w3,w5],[w9,w7,w1,w0,w2,w3,w192],[w9,w412,w1,w0,w2,w3,w5],[w9,w7,w1,w0,w108,w3,w5],[w1,w0,w2,w138,w521,w3,w5],[w1,w0,w2,w138,w4,w3,w549],[w1,w0,w182,w6,w4,w3,w5],[w9,w1,w0,w182,w2,w3,w5],[w1,w0,w2,w496,w4,w3,w17],[w125,w34,w0,w2,w4,w3,w17],[w34,w1,w0,w137,w4,w3,w17],[w1,w449,w0,w6,w4,w3,w5],[w34,w1,w0,w6,w43,w3,w5],[w34,w1,w0,w6,w4,w3,w83],[w357,w1,w0,w6,w4,w3,w5],[w9,w333,w1,w0,w2,w3,w5],[w9,w34,w1,w0,w2,w3,w192],[w9,w331,w1,w0,w2,w3,w5],[w9,w34,w1,w0,w108,w3,w5],[w37,w1,w0,w44,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 121) (nx := stop_x_5) (decHints stop_P 310 [9286706114848690178,2166858077449355793,1161964026209939682,2427962609147687456,822763912741519643,7713365370800680974,13814826360611675535,8282597046049961398,1986635477619451314,12745780277911948043,12046865282327754161,1099187405108215981,1301870211331379452,17664387614851942447,5847099886400376800,1594034266644631394,4910090528951177569,6996710772331249680,15057980710977600527,1132707061372618767,17343920433703629888,10446978120390586864,2285694508832196879,13479386668006903842,6994928109093015778,1323248521364698959,2170650002037673765,291520153859191077,2288383566527072847,721421171346344812]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w37,w78,w1,w0,w2,w3,w5],[w37,w1,w0,w23,w6,w3,w5],[w37,w20,w0,w2,w14,w3,w5],[w37,w1,w0,w6,w2,w19,w5],[w50,w37,w1,w0,w2,w3,w5],[w1,w0,w6,w2,w4,w3,w536],[w37,w33,w20,w0,w2,w3,w5],[w132,w1,w0,w2,w11,w3,w5],[w209,w0,w2,w4,w3,w5,w102],[w8,w1,w0,w2,w4,w12,w5],[w237,w1,w0,w2,w11,w3,w5],[w371,w1,w0,w2,w11,w3,w5],[w1,w0,w2,w11,w3,w5,w141],[w195,w1,w0,w2,w11,w3,w5],[w39,w8,w0,w2,w11,w3,w5],[w87,w8,w0,w2,w11,w3,w5],[w145,w8,w0,w2,w11,w3,w5],[w8,w0,w2,w11,w3,w5,w102],[w45,w8,w0,w2,w11,w3,w5],[w8,w1,w2,w11,w3,w5,w29],[w8,w1,w0,w6,w2,w11,w5],[w8,w1,w0,w2,w12,w11,w5],[w8,w1,w0,w2,w12,w5],[w20,w8,w10,w0,w6,w4,w5],[w8,w1,w10,w6,w26,w4,w5],[w1,w0,w2,w4,w3,w289],[w8,w0,w2,w93,w155,w4,w5],[w115,w8,w0,w6,w4,w5],[w8,w1,w0,w6,w4,w59],[w73,w0,w2,w4,w3,w5,w141],[w8,w1,w0,w2,w4,w191,w5],[w1,w0,w2,w4,w14,w3,w159],[w1,w0,w2,w4,w3,w159],[w74,w8,w0,w2,w4,w19,w5],[w63,w1,w0,w2,w14,w3,w5],[w27,w8,w0,w2,w14,w3,w5],[w8,w1,w0,w2,w19,w81,w5],[w8,w1,w0,w2,w14,w24,w5],[w8,w1,w0,w44,w2,w4,w5],[w8,w1,w0,w23,w6,w4,w5],[w97,w8,w1,w0,w2,w4,w5],[w104,w8,w0,w2,w4,w19,w5],[w50,w8,w1,w0,w2,w4,w5],[w1,w0,w2,w4,w3,w75],[w33,w8,w1,w0,w2,w24,w5],[w8,w1,w0,w6,w2,w43,w5],[w8,w1,w0,w6,w2,w4,w83],[w60,w1,w0,w6,w13,w5],[w1,w437,w0,w2,w11,w3,w5],[w1,w244,w0,w2,w11,w3,w5],[w39,w87,w0,w2,w11,w3,w5],[w39,w1,w0,w2,w12,w3,w5],[w126,w39,w1,w0,w2,w3,w5],[w174,w1,w0,w2,w11,w3,w5],[w224,w1,w0,w2,w11,w3,w5],[w106,w87,w0,w2,w11,w3,w5],[w87,w1,w0,w23,w2,w3,w5],[w87,w1,w0,w2,w12,w3,w5],[w1,w242,w0,w2,w11,w3,w5],[w145,w1,w0,w2,w12,w3,w5],[w426,w1,w0,w2,w11,w3,w5],[w1,w0,w2,w11,w3,w5,w288],[w45,w106,w0,w2,w11,w3,w5],[w106,w1,w2,w11,w3,w5,w29],[w1,w0,w2,w12,w3,w5,w102],[w1,w0,w2,w280,w3,w5],[w1,w0,w2,w11,w285,w3,w5],[w1,w0,w2,w11,w284,w3,w5],[w45,w1,w2,w11,w3,w29],[w45,w1,w0,w2,w12,w3,w5],[w1,w2,w12,w3,w5,w29],[w127,w1,w0,w2,w11,w3,w5],[w1,w0,w44,w2,w11,w3,w5],[w78,w1,w0,w2,w11,w3,w5],[w1,w0,w23,w6,w11,w3,w5],[w1,w0,w23,w2,w12,w3,w5],[w20,w1,w0,w2,w11,w3,w5],[w1,w6,w2,w26,w11,w3,w5],[w339,w1,w0,w2,w11,w3,w5],[w1,w0,w6,w2,w12,w11,w5],[w1,w0,w6,w2,w12,w5],[w165,w1,w0,w2,w11,w3,w5],[w50,w1,w0,w2,w11,w3,w5],[w237,w1,w0,w2,w12,w3,w5],[w1,w0,w2,w12,w283,w3,w5],[w165,w1,w0,w2,w12,w3,w5],[w370,w1,w0,w2,w12,w3,w5],[w1,w0,w44,w2,w12,w3,w5],[w50,w1,w0,w2,w12,w3,w5],[w1,w0,w2,w12,w3,w5,w194],[w304,w1,w0,w2,w12,w3,w5],[w103,w1,w0,w2,w12,w5],[w241,w1,w0,w2,w11,w3,w5],[w48,w1,w0,w479,w4,w3,w5],[w358,w1,w0,w2,w4,w3,w5],[w48,w1,w0,w264,w4,w3,w5],[w324,w48,w1,w0,w2,w3,w5],[w48,w1,w0,w2,w4,w284,w5],[w45,w48,w1,w2,w4,w3,w29],[w48,w1,w2,w4,w529,w5,w29],[w48,w1,w6,w2,w26,w4,w5],[w1,w10,w89,w6,w4,w3,w5],[w1,w10,w0,w6,w4,w3,w22],[w25,w1,w10,w0,w6,w13,w5],[w20,w1,w10,w0,w6,w13,w5],[w214,w1,w6,w26,w4,w3,w5],[w1,w10,w6,w26,w13,w5],[w1,w10,w181,w6,w4,w3,w5],[w425,w1,w0,w2,w157,w3,w5],[w315,w1,w0,w2,w157,w3,w5],[w1,w0,w256,w2,w4,w3,w5],[w113,w1,w10,w0,w4,w3,w5],[w9,w1,w0,w256,w2,w3,w5],[w9,w113,w1,w10,w0,w3,w5],[w1,w0,w2,w93,w4,w3,w289],[w176,w0,w2,w155,w4,w3,w5],[w169,w221,w0,w2,w4,w3,w5],[w25,w1,w0,w6,w4,w3,w59],[w1,w0,w6,w123,w4,w3,w59],[w20,w1,w0,w6,w4,w3,w59],[w365,w1,w0,w6,w4,w3,w59],[w9,w1,w433,w0,w2,w3,w59],[w9,w41,w1,w0,w2,w3,w59],[w1,w435,w0,w6,w4,w3,w5],[w38,w1,w0,w6,w4,w3,w22],[w38,w1,w116,w6,w4,w3,w5],[w9,w1,w436,w0,w2,w3,w5],[w9,w38,w113,w1,w0,w3,w5],[w1,w0,w2,w4,w508,w3,w5],[w84,w1,w0,w2,w4,w191,w5],[w317,w1,w0,w2,w4,w3,w5],[w45,w1,w80,w2,w4,w3,w29],[w1,w80,w2,w4,w3,w29,w193],[w1,w80,w6,w2,w26,w4,w5],[w9,w174,w1,w0,w2,w3,w5],[w84,w27,w0,w2,w14,w3,w5],[w27,w1,w0,w2,w19,w3,w5],[w63,w27,w0,w2,w14,w3,w5],[w164,w27,w0,w2,w14,w3,w5],[w27,w0,w2,w19,w3,w5],[w1,w0,w2,w19,w24,w5],[w85,w1,w0,w2,w14,w3,w5],[w1,w0,w2,w12,w24,w3,w5],[w63,w1,w0,w2,w14,w24,w5],[w85,w1,w0,w2,w14,w24,w5],[w1,w0,w2,w12,w24,w5],[w77,w0,w2,w4,w14,w3,w5],[w1,w0,w2,w4,w14,w3,w76],[w78,w1,w0,w2,w4,w19,w5],[w1,w0,w23,w6,w4,w19,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 121) (nx := stop_x_5) (decHints stop_P 446 [16281042597411353503,16196338011842743795,17699057203996849168,17335196431477169991,16496997899699957666,1103188278600398495,18072946520912752652,18234813022579130564,5722374727728652178,2246758218320425247,9359114516400597798,2428018552656965393,18315946333461078123,17459909509833961253,5721629148605166320,4175138580557274648,3421030898020643042,11742712825096077065,17536932283080110832,17680947369168035653,6194150896769138569,12732215422407277007,5043555541560466960,7634116973583862539,12802330698043420735,1202708539579042480,17340933412872388864,10806492798619349233,17969271829015045105,16261109576146914176,12361030745626161152,13447581334172798993,1581046081202882032,17433727518297161519,9797122716082420687,12369981681926343425,3228812136340459776,1007222860884808448,212133113314089755,16261400388207321626,4704786825656077809,7737517393217193023,12105589266043449128,13510588926847230241,9163276183106710310,17743993347260485659,12051442801326305061,14266101548594432863,17343555687249130208,39277901358571301,4586985852097273601,16187055537429184265,49733114657288370,1054]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w50,w1,w0,w23,w4,w3,w5],[w77,w0,w23,w2,w4,w3,w5],[w1,w0,w23,w2,w4,w3,w76],[w78,w1,w0,w44,w2,w4,w5],[w0,w44,w2,w189,w4,w3,w5],[w77,w0,w44,w2,w4,w3,w5],[w77,w0,w2,w4,w3,w5],[w30,w1,w44,w2,w4,w3,w5],[w50,w1,w0,w44,w4,w3,w5],[w1,w0,w44,w2,w43,w3,w5],[w1,w0,w44,w2,w4,w3,w76],[w1,w0,w2,w4,w3,w76],[w78,w1,w0,w23,w6,w4,w5],[w126,w78,w1,w0,w2,w3,w5],[w20,w1,w0,w23,w4,w3,w5],[w1,w23,w6,w26,w4,w3,w5],[w30,w1,w23,w6,w4,w3,w5],[w1,w0,w23,w6,w49,w3,w5],[w41,w1,w0,w23,w2,w3,w5],[w1,w0,w23,w2,w491,w3,w5],[w1,w0,w2,w495,w4,w3,w5],[w20,w1,w0,w2,w4,w19,w5],[w1,w44,w2,w26,w4,w3,w5],[w1,w6,w2,w26,w4,w19,w5],[w30,w1,w2,w14,w49,w3,w5],[w200,w30,w1,w2,w4,w3,w5],[w30,w1,w6,w2,w4,w19,w5],[w1,w0,w44,w2,w49,w3,w5],[w1,w0,w6,w2,w19,w49,w5],[w77,w0,w6,w2,w4,w3,w5],[w50,w1,w0,w6,w4,w3,w5],[w1,w0,w6,w2,w4,w3,w76],[w429,w0,w6,w2,w4,w3,w5],[w84,w97,w1,w0,w2,w4,w5],[w9,w97,w1,w0,w2,w3,w5],[w50,w1,w0,w6,w4,w19,w5],[w41,w1,w0,w2,w19,w5],[w9,w149,w1,w0,w2,w19,w5],[w104,w9,w1,w0,w2,w19,w5],[w9,w1,w0,w44,w2,w19,w5],[w50,w9,w1,w0,w2,w19,w5],[w104,w21,w0,w2,w14,w3,w5],[w1,w0,w2,w4,w19,w3,w159],[w77,w0,w2,w4,w19,w3,w5],[w1,w0,w2,w4,w19,w3,w76],[w50,w1,w0,w2,w509,w3,w5],[w84,w50,w1,w0,w2,w4,w5],[w50,w9,w1,w0,w2,w3,w5],[w9,w220,w1,w0,w2,w3,w5],[w1,w151,w2,w26,w4,w3,w5],[w1,w6,w2,w26,w4,w110,w5],[w334,w1,w0,w2,w4,w3,w5],[w71,w1,w0,w183,w4,w3,w5],[w9,w1,w0,w183,w2,w3,w5],[w142,w79,w1,w2,w4,w3,w29],[w45,w79,w1,w2,w4,w3,w29],[w79,w1,w265,w4,w3,w5,w29],[w125,w0,w2,w109,w4,w3,w17],[w204,w1,w0,w2,w3,w17],[w1,w0,w2,w271,w4,w17],[w1,w0,w2,w500,w4,w3,w17],[w1,w438,w0,w2,w4,w3,w17],[w39,w178,w0,w2,w4,w3,w17],[w1,w0,w2,w4,w516,w3,w17],[w366,w1,w0,w2,w4,w3,w17],[w1,w0,w487,w4,w3,w17],[w341,w1,w0,w4,w3,w17],[w326,w1,w0,w2,w3,w17],[w1,w0,w2,w4,w530,w17],[w1,w0,w486,w2,w4,w3,w17],[w27,w0,w2,w4,w3,w17],[w372,w0,w2,w4,w3,w17],[w1,w0,w2,w4,w24,w17],[w1,w0,w2,w4,w525,w3,w17],[w0,w137,w2,w272,w4,w3,w17],[w0,w2,w272,w4,w3,w17],[w105,w1,w0,w2,w4,w3,w17],[w105,w0,w137,w2,w4,w3,w17],[w105,w0,w2,w4,w3,w17],[w431,w0,w2,w4,w3,w17],[w374,w0,w2,w4,w3,w17],[w327,w1,w0,w2,w3,w17],[w1,w0,w2,w4,w532,w17],[w430,w1,w0,w2,w4,w3,w17],[w432,w1,w0,w2,w4,w3,w17],[w1,w0,w488,w2,w4,w3,w17],[w434,w0,w2,w4,w3,w17],[w236,w1,w0,w2,w4,w3,w17],[w236,w0,w2,w4,w3,w17],[w1,w0,w473,w2,w4,w3,w17],[w1,w0,w483,w2,w4,w3,w5],[w210,w0,w2,w4,w3,w5,w102],[w39,w1,w0,w2,w158,w3,w5],[w359,w1,w0,w2,w4,w3,w5],[w1,w92,w0,w264,w4,w3,w5],[w45,w1,w92,w2,w4,w3,w29],[w27,w442,w0,w2,w4,w3,w5],[w27,w0,w2,w4,w3,w287],[w216,w63,w0,w2,w4,w3,w5],[w27,w0,w2,w4,w3,w75],[w9,w63,w1,w0,w2,w24,w5],[w85,w9,w1,w0,w2,w24,w5],[w1,w0,w2,w4,w24,w3,w75],[w33,w63,w1,w0,w2,w3,w5],[w85,w33,w1,w0,w2,w3,w5],[w1,w0,w2,w4,w24,w3,w291],[w1,w0,w2,w4,w24,w75],[w33,w63,w1,w0,w2,w24,w5],[w85,w33,w1,w0,w2,w24,w5],[w1,w0,w2,w4,w24,w291],[w20,w0,w6,w2,w4,w3,w22],[w1,w42,w89,w2,w4,w3,w5],[w1,w0,w89,w6,w2,w13,w5],[w69,w1,w0,w6,w2,w4,w22],[w1,w42,w0,w2,w4,w3,w22],[w1,w0,w2,w26,w4,w3,w22],[w30,w1,w0,w2,w4,w3,w22],[w46,w1,w0,w2,w4,w3,w22],[w1,w0,w2,w4,w49,w3,w22],[w33,w1,w0,w2,w4,w3,w22],[w1,w0,w6,w2,w13,w3,w22],[w1,w0,w6,w2,w13,w22],[w9,w1,w0,w6,w2,w3,w22],[w25,w1,w0,w2,w43,w3,w5],[w25,w1,w0,w2,w4,w3,w83],[w25,w1,w42,w0,w2,w13,w5],[w30,w25,w1,w0,w2,w13,w5],[w30,w1,w116,w2,w4,w3,w5],[w1,w0,w116,w6,w2,w13,w5],[w20,w1,w0,w2,w43,w3,w5],[w20,w1,w0,w2,w4,w3,w83],[w20,w1,w42,w0,w2,w13,w5],[w20,w30,w1,w0,w2,w13,w5],[w20,w1,w0,w2,w522,w3,w5],[w20,w1,w0,w2,w4,w3,w550],[w72,w0,w2,w4,w49,w3,w5],[w33,w72,w0,w2,w4,w3,w5],[w72,w0,w481,w2,w4,w3,w5],[w72,w0,w2,w4,w3,w5,w161],[w163,w72,w0,w2,w4,w3,w5],[w342,w72,w0,w2,w4,w3,w5],[w72,w0,w6,w4,w3,w5,w162],[w71,w72,w0,w6,w4,w3,w5],[w72,w0,w6,w2,w13,w5],[w1,w6,w2,w26,w43,w3,w5],[w1,w6,w2,w43,w3,w5,w29],[w1,w0,w2,w43,w3,w5,w161],[w163,w1,w0,w2,w43,w3,w5],[w1,w0,w6,w43,w3,w5,w162],[w71,w1,w0,w6,w43,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 121) (nx := stop_x_5) (decHints stop_P 318 [6607895708590609392,1160565102848335651,18104201963243396960,17434678167116688357,801596703361387343,12747427822767578882,2164176070792845499,1156018510295816463,1222715229233790815,7779954019446862111,2378324043845538079,17712383512005369729,6582880512834734870,7401203520527271670,17344969310370930267,2188949189553153729,17751882679871015851,7739068856550281193,13165904855148443318,14919120380226811488,16587584400741511349,1954042440716435378,10313812283789427442,17429638577824793408,2190336492333232694,2402008427059153835,1970026550191911515,1956165488134697615,3398235776178237663,1160621546467892000,15379605491505214575,6439964257278896378,1260147488931849839,9003507223848537874,17581559267573310449,1781931262056148907,704319]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w1,w0,w6,w2,w12,w43,w5],[w1,w0,w2,w4,w49,w3,w83],[w33,w1,w0,w2,w4,w3,w83],[w1,w0,w6,w2,w13,w83],[w131,w1,w6,w2,w4,w3,w5],[w1,w42,w6,w2,w26,w13,w5],[w131,w1,w2,w26,w4,w3,w5],[w131,w1,w2,w4,w3,w5],[w1,w42,w2,w4,w3,w5,w554],[w303,w1,w42,w2,w4,w3,w5],[w1,w42,w181,w2,w4,w3,w5],[w46,w1,w6,w2,w26,w13,w5],[w30,w46,w1,w6,w2,w13,w5],[w46,w131,w1,w2,w4,w3,w5],[w46,w1,w2,w4,w3,w5,w537],[w30,w1,w2,w4,w276,w3,w5],[w30,w212,w1,w2,w4,w3,w5],[w41,w1,w0,w108,w2,w3,w5],[w9,w219,w1,w0,w2,w3,w5],[w9,w133,w0,w2,w499,w3,w5],[w9,w219,w133,w0,w2,w3,w5],[w9,w367,w1,w0,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 121) (nx := stop_x_5) (decHints stop_P 35 [16911546203831449088,359620424980936369,1218206351563297343,17416827842522580209,328]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 472 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w175,w1,w0,w2,w4,w3,w5],[w405,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w3,w5,w544],[w296,w1,w0,w2,w4,w3,w5],[w47,w8,w0,w2,w4,w3,w5],[w47,w1,w0,w6,w2,w4,w3,w5],[w47,w1,w0,w2,w13,w3,w5],[w9,w47,w1,w0,w2,w4,w3,w5],[w9,w47,w1,w0,w2,w3,w5],[w103,w47,w1,w0,w2,w4,w3,w5],[w1,w0,w477,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w278,w3,w5],[w1,w0,w2,w4,w512,w3,w5],[w297,w1,w0,w2,w4,w3,w5],[w100,w1,w0,w2,w4,w81,w3,w5],[w66,w100,w1,w0,w2,w4,w3,w5],[w100,w1,w0,w2,w4,w3,w5,w162],[w71,w100,w1,w0,w2,w4,w3,w5],[w100,w1,w0,w2,w4,w3,w5,w292],[w18,w8,w0,w6,w2,w4,w5],[w390,w1,w0,w2,w4,w3,w5],[w18,w27,w0,w2,w4,w3,w5],[w18,w1,w0,w2,w4,w24,w3,w5],[w18,w1,w0,w2,w4,w24,w5],[w1,w0,w6,w2,w154,w4,w3,w5],[w1,w0,w2,w154,w4,w3,w5],[w175,w1,w0,w6,w2,w4,w3,w5],[w18,w1,w0,w6,w2,w13,w5],[w406,w1,w0,w2,w4,w3,w5],[w1,w0,w465,w2,w4,w3,w5],[w128,w1,w0,w6,w2,w4,w3,w5],[w128,w1,w0,w2,w13,w3,w5],[w54,w1,w0,w6,w153,w4,w3,w5],[w54,w1,w0,w2,w492,w4,w3,w5],[w54,w1,w0,w40,w6,w4,w3,w5],[w1,w0,w107,w2,w4,w3,w5],[w170,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w3,w5,w551],[w301,w1,w0,w2,w4,w3,w5],[w1,w0,w40,w6,w2,w4,w3,w5],[w1,w0,w40,w6,w4,w3,w5],[w32,w1,w0,w40,w2,w4,w3,w5],[w91,w1,w0,w40,w4,w3,w5],[w1,w0,w40,w4,w3,w5,w162],[w71,w1,w0,w40,w4,w3,w5],[w1,w0,w40,w2,w13,w3,w5],[w9,w1,w0,w40,w2,w3,w5],[w1,w0,w40,w2,w4,w3,w5,w557],[w103,w1,w0,w40,w2,w4,w3,w5],[w1,w0,w474,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w274,w3,w5],[w1,w0,w2,w4,w507,w3,w5],[w1,w0,w261,w2,w4,w3,w5],[w1,w0,w2,w4,w282,w3,w5],[w199,w1,w0,w6,w2,w4,w3,w5],[w1,w0,w253,w2,w4,w3,w5],[w349,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w3,w5,w552],[w302,w1,w0,w2,w4,w3,w5],[w71,w1,w0,w184,w2,w4,w3,w5],[w346,w1,w0,w6,w2,w4,w3,w5],[w1,w0,w6,w2,w120,w4,w3,w5],[w1,w0,w2,w120,w4,w3,w5],[w328,w1,w0,w6,w2,w4,w3,w5],[w1,w0,w107,w6,w2,w4,w3,w5],[w20,w54,w0,w6,w2,w4,w3,w5],[w20,w54,w0,w2,w4,w3,w5],[w54,w1,w0,w6,w2,w13,w5],[w211,w1,w0,w2,w4,w3,w5],[w60,w7,w0,w2,w4,w3,w5],[w7,w1,w0,w2,w511,w3,w5],[w70,w1,w52,w2,w4,w3,w5],[w25,w1,w0,w52,w2,w4,w3,w5],[w7,w8,w0,w52,w2,w4,w3,w5],[w86,w7,w1,w52,w2,w4,w3,w5],[w7,w1,w0,w135,w2,w4,w3,w5],[w7,w1,w0,w52,w6,w4,w3,w5],[w9,w7,w1,w0,w52,w2,w3,w5],[w1,w10,w52,w2,w4,w3,w5],[w1,w51,w52,w2,w4,w3,w5],[w1,w0,w135,w2,w4,w3,w5],[w1,w0,w52,w6,w2,w4,w3,w5],[w1,w0,w52,w2,w13,w3,w5],[w73,w7,w0,w2,w4,w3,w5],[w128,w36,w1,w2,w4,w3,w5],[w7,w1,w441,w0,w2,w4,w3,w5],[w7,w1,w0,w2,w4,w3,w111],[w36,w25,w1,w0,w2,w4,w3,w5],[w36,w7,w8,w0,w2,w4,w3,w5],[w86,w36,w7,w1,w2,w4,w3,w5],[w36,w7,w1,w0,w6,w4,w3,w5],[w9,w36,w7,w1,w0,w2,w3,w5],[w1,w0,w2,w4,w513,w3,w5],[w1,w0,w2,w4,w510,w3,w5],[w20,w7,w0,w2,w4,w3,w5],[w7,w1,w0,w89,w2,w4,w3,w5],[w7,w1,w0,w2,w4,w3,w22],[w69,w25,w1,w0,w2,w4,w5],[w20,w25,w0,w2,w4,w3,w5],[w25,w1,w0,w89,w2,w4,w3,w5],[w173,w25,w1,w0,w2,w4,w3,w5],[w25,w1,w0,w2,w4,w3,w22],[w1,w0,w2,w4,w3,w22],[w25,w1,w10,w0,w2,w4,w3,w5],[w35,w25,w1,w0,w2,w4,w3,w5],[w25,w1,w0,w2,w4,w14,w3,w5],[w58,w25,w1,w0,w2,w4,w3,w5],[w69,w7,w8,w0,w2,w4,w5],[w69,w7,w1,w0,w6,w4,w5],[w1,w0,w2,w4,w3,w5,w543],[w295,w1,w0,w2,w4,w3,w5],[w69,w1,w0,w2,w4,w14,w3,w5],[w69,w1,w0,w2,w4,w3,w5,w29],[w69,w1,w0,w6,w2,w4,w5],[w7,w8,w10,w0,w2,w4,w3,w5],[w35,w7,w8,w0,w2,w4,w3,w5],[w7,w8,w0,w2,w4,w14,w3,w5],[w58,w7,w8,w0,w2,w4,w3,w5],[w7,w8,w0,w6,w2,w4,w5],[w7,w8,w0,w6,w4,w5],[w7,w1,w0,w2,w11,w3,w5],[w48,w7,w1,w0,w2,w4,w3,w5],[w7,w1,w10,w0,w6,w4,w3,w5],[w9,w7,w1,w10,w0,w2,w3,w5],[w46,w7,w1,w0,w2,w4,w3,w5],[w35,w7,w1,w0,w6,w4,w3,w5],[w9,w35,w7,w1,w0,w2,w3,w5],[w146,w1,w0,w2,w4,w14,w3,w5],[w146,w1,w0,w2,w4,w3,w5],[w114,w1,w0,w2,w4,w14,w3,w5],[w114,w1,w0,w2,w4,w3,w5],[w7,w74,w0,w2,w4,w14,w3,w5],[w7,w74,w0,w2,w4,w3,w5],[w7,w1,w0,w23,w4,w14,w3,w5],[w7,w1,w0,w23,w4,w3,w5],[w7,w1,w0,w6,w4,w14,w3,w5],[w9,w7,w1,w0,w2,w14,w3,w5],[w7,w1,w0,w2,w4,w19,w3,w5],[w96,w7,w1,w0,w2,w4,w3,w5],[w232,w1,w0,w2,w4,w3,w5],[w407,w1,w0,w2,w4,w3,w5],[w7,w148,w0,w2,w4,w3,w5],[w7,w1,w0,w2,w4,w110,w3,w5],[w58,w7,w1,w0,w6,w4,w3,w5],[w58,w9,w7,w1,w0,w2,w3,w5],[w1,w0,w470,w2,w4,w3,w5],[w347,w1,w0,w2,w4,w3,w5],[w7,w1,w0,w2,w4,w281,w3,w5],[w7,w1,w0,w2,w4,w3,w17],[w7,w1,w92,w0,w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 472) (nx := stop_x_6) (decHints stop_P 2592 [1310550850497741616,16222442740285181432,2522071733277700898,16222267296528260897,1306061580276016672,12763600479631122962,269330939518332973,13608588494599478064,1327190666498876011,5122628472672782,3153147689468834017,3819616675446251790,72954874183033600,1953220195941830160,16150791333490831841,1011094069198266409,2660818148613304018,89549587927400978,3495368509503954961,15216291120939267,5886487128603237811,5886523412969429023,16073351155389305307,17455414559431071360,17446401948837312525,15789058662579861517,6774084542206738961,1956008109726097923,3472282056036720818,2891070363982828544,3315179299174225443,9370629762996708354,1661548995142623456,1310600384541207822,9358814291405312062,16222459478884772827,1300997194166246096,16222544280927605266,1153206487431913505,2486790882820359006,6995847250033320929,72087721189532640,2315096637089125590,154160373580173360,4761165038153256222,2478722939257750016,7401140627240780033,1239367374427983720,7720897094886686976,3617082037505286786,802205886447288577,1239354530838807299,1252904555200798976,7088866708083319403,9579804161782976528,12831072066729939234,2245061546635953846,2327622143085547771,3527675306150207009,2738226858551295506,16297166195361783334,3528586802881396736,9379011193670937378,16145424605976244863,7720209974524322354,179878079637877218,1107324421104931470,2250404581671760158,3120749445349364220,158244084549559810,2522579163838223022,6774279224490336258,802731594699899874,1288585709446378114,2500109460960359042,1958537239136903456,9502685236618956018,17360265988776930091,1374199924560032993,156262734652899875,81366068792285680,1974829605638596112,1302215508873032230,12833891691018660651,6989874361673987509,15237448750674710,7041489848455539555,13266775429025778959,2527388474618937901,16096163305361426,12896672601123979331,14047319898147856710,1300997306695807537,12839286566373630242,1021243087154127121,1883207430428364324,1017815581902618914,3463550688224809599,1084846505531024128,3684843977356779299,2457599876688650594,63632177633501723,1973951448880321056,16144893732144159522,6850010626079699488,1252583578549707441,13816251329720508262,1216805762459640065,7052749192989487792,16145987427283697926,9163551973914775891,68386457999553206,1513496473201158955,18086732081207051003,2234061405496214815,12685236830153536245,3684843908636741567,12854997374539407794,1037203355931357729,1036110566548183906,1395957241200645729,6876911858732601185,6874457920529031012,8646830573760186869,15634755323564520735,17298893474335405151,18087571084303441749,2464086930751125488,16145969964013069792,2455045096612290593,2162097668039455200,2463524524490505733,17417075649123922483,9044248207992845,1967556056802332193,1953240787209363890,16313709512276384546,17415668755228205491,9651794732337136229,9652042975071578463,2716263385399407842,6567851461189231195,3071342736422609471,13461082324727872415,2428043770415871670,17087141317397128207,7717880746910362831,2319215540483129627,3463412420324954128,4896859449988739074,12245571115027862258,2742167857238582587,1018981482302071394,2388626456784032486,12761817815012718257,7354959702959075761,3459664064924427058,223802685669467574,7524224697516535814,95181113661266688,16596875549719270690,17592500626089010513,1972314012715840355,17302597081294020385,1302704211016963459,2540917629438217009,13110584617002610211,2684394356938059301,11178220091566269473,8212066728554865843,4774750543465378290,18194351532829458997,2972096421571542947,4604352668624166747,8210725615685294892,17609380267482695090,5090939020783255767,15273578134547985950,2400701313180825076,1310367301296583459,5719385981517652245,3531103656375231221,1968320436689241115,1959348432626849365,1300979619330002960,12833870405695447842,216484090388097062,14355434266820642,7387710333468479843,3315053926166785439,3602917145457893171,2536338837700018211,14888692423406525211,7137646836016956461,8060381937040356352,18063318390151373874,12759875609847526611,10313788638960551665,1950148313362952000,319549068054458112,17521449045282137345,433593730832932739,12302439989322290,2950702399904350226,2769708335127496209,1310550936415896082,2387154237837697633,3613028357714752274,1234269641752405539,8021391779200168742,3580474886156710167,8049728178887143195,3459662896441681183,18426005044238745872,14110110030832209,2429179790396231939,17521454462021992882,821562103668564707,3343560932290800886,17738823533475985067,3531103663620421176,55113154]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w7,w1,w0,w2,w4,w277,w3,w5],[w20,w7,w0,w6,w2,w4,w3,w5],[w7,w1,w0,w2,w26,w4,w3,w5],[w20,w7,w0,w6,w4,w3,w5],[w7,w1,w42,w0,w6,w4,w3,w5],[w7,w1,w0,w6,w26,w4,w3,w5],[w30,w7,w1,w0,w6,w4,w3,w5],[w46,w7,w1,w0,w6,w4,w3,w5],[w7,w1,w0,w6,w4,w49,w3,w5],[w33,w7,w1,w0,w6,w4,w3,w5],[w7,w1,w0,w6,w13,w5],[w7,w41,w0,w2,w4,w3,w5],[w9,w7,w41,w0,w2,w3,w5],[w167,w9,w7,w1,w0,w2,w3,w5],[w96,w9,w7,w1,w0,w2,w3,w5],[w33,w9,w7,w1,w0,w2,w3,w5],[w1,w0,w456,w2,w4,w3,w5],[w1,w446,w0,w2,w138,w4,w3,w5],[w352,w1,w0,w2,w138,w4,w3,w5],[w1,w0,w182,w2,w4,w3,w5],[w34,w129,w0,w2,w4,w3,w5],[w34,w1,w0,w2,w4,w3,w17],[w34,w1,w42,w0,w6,w4,w3,w5],[w34,w1,w0,w6,w26,w4,w3,w5],[w34,w30,w1,w0,w6,w4,w3,w5],[w34,w46,w1,w0,w6,w4,w3,w5],[w167,w9,w34,w1,w0,w2,w3,w5],[w96,w9,w34,w1,w0,w2,w3,w5],[w37,w48,w1,w0,w2,w4,w3,w5],[w37,w1,w10,w0,w6,w4,w3,w5],[w37,w1,w0,w23,w2,w3,w5],[w37,w1,w0,w6,w2,w14,w3,w5],[w37,w1,w0,w2,w19,w3,w5],[w37,w79,w1,w0,w2,w4,w3,w5],[w37,w1,w0,w2,w4,w3,w17],[w320,w1,w0,w6,w2,w4,w3,w5],[w313,w1,w0,w6,w2,w4,w3,w5],[w37,w20,w0,w6,w2,w4,w3,w5],[w37,w20,w0,w2,w4,w3,w5],[w37,w33,w1,w0,w6,w2,w3,w5],[w8,w1,w0,w2,w4,w3,w545],[w1,w0,w466,w2,w4,w3,w5],[w8,w1,w0,w89,w2,w4,w3,w5],[w8,w1,w0,w2,w4,w3,w22],[w8,w1,w0,w457,w2,w4,w3,w5],[w132,w1,w10,w0,w2,w4,w3,w5],[w35,w132,w1,w0,w2,w4,w3,w5],[w1,w0,w478,w2,w4,w3,w5],[w209,w1,w0,w2,w4,w3,w5],[w8,w1,w0,w2,w4,w11,w3,w5],[w8,w1,w0,w2,w11,w3,w5],[w8,w1,w10,w0,w6,w2,w4,w5],[w8,w1,w10,w0,w6,w4,w5],[w176,w1,w0,w2,w4,w3,w5],[w147,w8,w0,w2,w4,w3,w5],[w8,w1,w0,w2,w93,w4,w5],[w416,w1,w0,w2,w4,w3,w5],[w115,w8,w0,w2,w4,w3,w5],[w8,w1,w0,w2,w187,w4,w5],[w8,w1,w0,w2,w4,w3,w59],[w38,w8,w1,w0,w6,w4,w5],[w400,w1,w0,w2,w4,w3,w5],[w35,w73,w8,w0,w2,w4,w3,w5],[w73,w8,w0,w2,w4,w3,w5],[w8,w1,w0,w2,w4,w156,w3,w5],[w166,w8,w1,w0,w2,w4,w3,w5],[w35,w8,w1,w0,w6,w2,w4,w5],[w149,w1,w0,w2,w4,w14,w3,w5],[w149,w1,w0,w2,w4,w3,w5],[w74,w8,w0,w2,w4,w14,w3,w5],[w74,w8,w0,w2,w4,w3,w5],[w8,w1,w0,w2,w14,w81,w3,w5],[w8,w1,w0,w23,w2,w4,w3,w5],[w8,w1,w0,w6,w2,w4,w14,w5],[w8,w1,w0,w2,w4,w19,w14,w5],[w8,w1,w0,w2,w4,w19,w5],[w423,w1,w0,w2,w4,w3,w5],[w8,w1,w0,w152,w2,w4,w3,w5],[w58,w8,w1,w0,w6,w2,w4,w5],[w63,w1,w0,w2,w4,w3,w5],[w27,w8,w0,w2,w4,w3,w5],[w171,w8,w1,w0,w2,w4,w3,w5],[w8,w1,w0,w2,w4,w24,w5],[w20,w8,w0,w6,w2,w4,w5],[w8,w1,w42,w0,w6,w2,w4,w5],[w8,w1,w0,w6,w2,w26,w4,w5],[w30,w8,w1,w0,w6,w2,w4,w5],[w46,w8,w1,w0,w6,w2,w4,w5],[w8,w1,w0,w6,w2,w4,w49,w5],[w33,w8,w1,w0,w6,w2,w4,w5],[w1,w0,w462,w2,w4,w3,w5],[w1,w0,w2,w4,w3,w5,w541],[w293,w1,w0,w2,w4,w3,w5],[w45,w60,w0,w2,w4,w3,w5],[w60,w1,w0,w6,w2,w4,w3,w5],[w60,w1,w0,w6,w4,w3,w5],[w91,w60,w1,w0,w4,w3,w5],[w60,w1,w0,w2,w13,w3,w5],[w9,w60,w1,w0,w2,w3,w5],[w103,w60,w1,w0,w2,w4,w3,w5],[w87,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w12,w3,w5],[w39,w1,w0,w2,w11,w3,w5],[w87,w1,w0,w2,w11,w3,w5],[w145,w1,w0,w2,w11,w3,w5],[w106,w1,w0,w2,w11,w3,w5],[w1,w0,w2,w11,w3,w5,w102],[w45,w1,w0,w2,w11,w3,w5],[w1,w2,w11,w3,w5,w29],[w1,w0,w23,w2,w11,w3,w5],[w1,w0,w6,w2,w11,w3,w5],[w1,w0,w2,w12,w11,w3,w5],[w1,w0,w2,w12,w3,w5],[w126,w1,w0,w2,w3,w5],[w103,w1,w0,w2,w11,w3,w5],[w294,w1,w0,w2,w4,w3,w5],[w48,w39,w1,w0,w2,w4,w3,w5],[w48,w1,w0,w2,w4,w279,w3,w5],[w48,w1,w0,w2,w4,w3,w5,w102],[w45,w48,w1,w0,w2,w4,w3,w5],[w48,w1,w2,w4,w3,w5,w29],[w48,w1,w0,w6,w2,w4,w5],[w20,w1,w10,w0,w2,w4,w3,w5],[w1,w10,w6,w2,w26,w4,w3,w5],[w1,w10,w2,w26,w4,w3,w5],[w25,w1,w10,w0,w6,w4,w3,w5],[w20,w1,w10,w0,w6,w4,w3,w5],[w1,w10,w6,w26,w4,w3,w5],[w1,w10,w0,w6,w4,w49,w3,w5],[w33,w1,w10,w0,w6,w4,w3,w5],[w1,w10,w0,w6,w13,w5],[w1,w0,w2,w157,w3,w5],[w41,w1,w10,w0,w2,w4,w3,w5],[w9,w41,w1,w10,w0,w2,w3,w5],[w1,w444,w0,w2,w3,w5],[w9,w1,w10,w0,w186,w2,w3,w5],[w378,w1,w0,w2,w4,w3,w5],[w9,w147,w1,w0,w2,w3,w5],[w176,w1,w0,w2,w93,w4,w3,w5],[w1,w0,w2,w93,w155,w4,w3,w5],[w169,w1,w0,w2,w93,w4,w3,w5],[w169,w1,w0,w2,w4,w3,w5],[w221,w1,w0,w2,w93,w4,w3,w5],[w380,w1,w0,w2,w4,w3,w5],[w115,w1,w0,w6,w4,w3,w5],[w9,w115,w1,w0,w2,w3,w5],[w106,w1,w0,w2,w4,w3,w59],[w1,w0,w6,w4,w3,w59],[w9,w1,w0,w2,w3,w59],[w38,w25,w1,w0,w6,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 472) (nx := stop_x_6) (decHints stop_P 2811 [17663755666589745680,2613587815698653779,15568365232439640644,1968550607219384859,2518912954471134481,18032239138319597743,13047375601313309032,17661804539367330145,4559140473940362469,11178491932364259916,11721218648158048843,4779883989087626538,8027939492794089698,11692507822075062009,2535528849400283678,2468222082093490944,3833216612261028643,15922352595070373979,5994295562278908725,6067771762936385013,5976755109163556613,3580523460550504143,1186962747258893339,2606967380264570928,13131934809373671713,3593592904711825506,1779233616734149707,10160403411459840774,7737202864408310550,16222440346132537222,1956284218222973216,6967321607339907874,10333146545053046380,17728716733669125736,5927263814578517546,10053071604021321499,16097255820178338017,12916433811054224705,4902240620598983601,1167277849551913439,1009947635437798303,11020319480941917148,1169322279401928111,12612769495689917340,16145719145928887030,16111892317976474449,816193526072803137,1347334316136542256,4031021517012690443,16192235834304064267,13056136258563126976,2315997146601823743,3617009091802154276,16319623527929306661,12633251834297168465,1250634768343776793,2387155340180381986,9417792429179667793,1153486675782620416,1976558734424285474,2457573576729634226,1306325504918413915,72658279021416449,1237047489184465489,1153168903321574181,1740274097209934368,4675055499718234657,16232413362061845504,10314683456448040961,8439176250854862858,16110816185445100207,5899540559401187921,5899467373875109372,5841557802356694815,3409751916646831170,16222213377842303201,1553987393887794384,3899538217160991057,1234267850745122289,5052465601984004146,3679723474373478434,2893050525646528786,2525959885566319374,17520517536601413646,2306423559425167945,3714933297102598147,17375219556949893345,1216567912637228573,2657442956114268705,2369212337571438958,2441362343983190635,17387287750664724961,1228959459978633033,2382405363159737887,2486667736728470034,16213241361923251750,7061681599761486113,5787127836664422879,2676550596335575840,13430261099308736321,2306654526339420707,2918943207849665106,14275832339019981394,7719469799423672581,5900369858727641122,18279860950661026896,3604080640557975325,2608272337307376735,16084357573877301749,2167856627579888241,16154417383772999685,1033645458759480624,1259052917624790867,12636449063931711711,1013312244388666878,2384698548942799586,6135346218656747794,2525992725189836594,7430366205218783262,12620531261565470754,16289802564397252139,2683623110467068176,6044616804123484672,2683623110395240528,5931894171576099328,2170860223607230690,1235429824184573729,2477506659372556066,14407672877124809253,13094622594826624971,7125067765300503549,2654306492679002943,16268114856805459445,2738471265519085158,2384763437308707426,2767092604207305490,7711853625477917478,144713391139594593,2428040215239135776,12889972909213294817,2428301774121602593,1956271211237671346,1975688333432328737,1304721308602027281,7269141993265159954,5629517138766470674,1233459716427555297,5769693482074579676,3675218900063874384,1950405102577327632,2765791932779142847,1234024643873202214,2453901183562068507,626035670552546075,10232535823298013360,1779637809778264241,1009087860245922064,12790417246287605771,8205277477216457792,16459084802178355563,5090920384716807664,5584250300059295226,2157534898071018996,2161304511857080856,2890741765388689623,17309618087395330827,460570362731579421,6920450113686860054,6920738180462338062,7225480248123883999,9808266139847749638,1015107075956937126,7353844386646990326,7646666206947964427,12734915167276892417,9358205173748588384,11838292169836860957,16725789688032067595,2160973414612576870,12319629740446476952,2157752118636745183,9358232268371333605,16081796722751561903,1360106471101956497,17641714821797173232,1206687625988028445,2158365522805726705,17726995417548866649,1293973405874682141,16258293782377209328,2207126183248661488,10511300653870322143,14492010381407534874,2159055866153147894,15644929012689404166,1914557104709508596,1009088481667452417,17866061268444557323,16134460118700886923,16073806524381527953,2160463241218494817,1153204083406998281,11664042734886256896,16220824063182764210,16071955091497201841,2157753135359980705,13524625644586926442,116532704926890747,17756197024545419745,3276862746884637,7646532772329036299,2310347859516332561,2387194643694486018,9952375734400954147,11105296908616327004,11664247566578348337,12840547717538844971,9299934334340963824,15131490145415561441,1301011022938513375,3391564635720196110,16284204948850152898,2157876312891446720,2279348666431967865,3314931745004723441,1513538233337643233,6113666309651739103,2746617091436229087,1396643494830480885,17374029611441975552,12816992521836013837,4713894357261091093,2158035279342068032,2180761720831844139,11808794332850164202,4675201375013827297,16077360154890332702,11664846999928031153,1289170901087293726,16221579027564215828,3506929668959444466,16087240163453850114,2184527371109612721,16213052185760387553,72340172838084179,368750627147264993,1238771441508363780,1955272640379879459,1275382033977499675,12257420789692670385,17451081179820318563,18649186588420893,1288868549415157681,2310630283396911360,2158106146365407851,158227488586202107,17645421203616567840,4735006218384382817,1446238296276332836,1153450514635359489,16232117780212690947,7401122992235094631,16240379795113140504,3178962726966533621,16246205627217723871,2198109691544936065,12817667981444202817,2167851959360167408,1289188455625265636,1289364387216353822,2158926394204217118,39975036]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w20,w38,w1,w0,w6,w4,w3,w5],[w9,w38,w41,w1,w0,w2,w3,w5],[w35,w73,w1,w0,w2,w13,w3,w5],[w388,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w3,w5,w547],[w298,w1,w0,w2,w4,w3,w5],[w45,w73,w0,w2,w4,w3,w5],[w73,w1,w0,w6,w2,w4,w3,w5],[w73,w1,w0,w2,w13,w3,w5],[w9,w73,w1,w0,w2,w3,w5],[w103,w73,w1,w0,w2,w4,w3,w5],[w421,w1,w0,w2,w4,w3,w5],[w84,w1,w0,w2,w4,w156,w3,w5],[w1,w0,w2,w4,w275,w3,w5],[w428,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w191,w3,w5],[w84,w166,w1,w0,w2,w4,w3,w5],[w229,w1,w0,w2,w4,w3,w5],[w348,w1,w0,w2,w4,w3,w5],[w45,w1,w0,w80,w2,w4,w3,w5],[w1,w80,w2,w4,w3,w5,w29],[w299,w1,w80,w2,w4,w3,w5],[w1,w0,w80,w2,w4,w3,w5,w193],[w1,w0,w2,w4,w3,w5,w193],[w300,w1,w0,w2,w4,w3,w5],[w1,w0,w80,w6,w2,w4,w5],[w20,w35,w1,w0,w2,w4,w3,w5],[w35,w1,w6,w2,w26,w4,w3,w5],[w30,w35,w1,w6,w2,w4,w3,w5],[w74,w1,w0,w23,w2,w4,w3,w5],[w74,w1,w0,w2,w4,w19,w3,w5],[w174,w1,w0,w2,w4,w3,w5],[w375,w1,w0,w2,w4,w3,w5],[w74,w1,w0,w6,w2,w4,w3,w5],[w9,w74,w1,w0,w2,w3,w5],[w27,w1,w0,w2,w14,w3,w5],[w27,w0,w2,w14,w3,w5],[w1,w0,w2,w19,w81,w3,w5],[w1,w0,w2,w14,w24,w3,w5],[w1,w0,w2,w14,w24,w5],[w127,w1,w0,w2,w4,w14,w3,w5],[w1,w0,w44,w2,w4,w14,w3,w5],[w78,w1,w0,w2,w4,w14,w3,w5],[w1,w0,w23,w6,w4,w14,w3,w5],[w1,w0,w23,w2,w4,w19,w3,w5],[w146,w1,w0,w23,w2,w4,w3,w5],[w127,w1,w0,w23,w2,w4,w3,w5],[w127,w1,w0,w2,w4,w3,w5],[w1,w0,w44,w23,w2,w4,w3,w5],[w1,w0,w44,w2,w4,w3,w5],[w78,w1,w0,w23,w2,w4,w3,w5],[w78,w1,w0,w2,w4,w3,w5],[w1,w0,w23,w6,w4,w3,w5],[w9,w1,w0,w23,w2,w3,w5],[w20,w1,w0,w2,w4,w14,w3,w5],[w1,w6,w2,w26,w4,w14,w3,w5],[w30,w1,w6,w2,w4,w14,w3,w5],[w1,w0,w6,w2,w14,w49,w3,w5],[w1,w0,w44,w6,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w527,w3,w5],[w200,w1,w0,w6,w2,w4,w3,w5],[w97,w1,w0,w6,w2,w4,w3,w5],[w97,w1,w0,w2,w4,w14,w3,w5],[w97,w1,w0,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w19,w14,w5],[w1,w0,w6,w2,w4,w19,w5],[w41,w1,w0,w2,w14,w3,w5],[w9,w1,w0,w2,w19,w5],[w104,w1,w0,w2,w4,w14,w3,w5],[w50,w1,w0,w2,w4,w14,w3,w5],[w149,w1,w0,w2,w4,w19,w3,w5],[w104,w1,w0,w2,w4,w19,w3,w5],[w104,w1,w0,w2,w4,w3,w5],[w1,w0,w44,w2,w4,w19,w3,w5],[w50,w1,w0,w2,w4,w19,w3,w5],[w50,w1,w0,w2,w4,w3,w5],[w238,w1,w0,w2,w4,w3,w5],[w1,w0,w108,w2,w4,w3,w5],[w220,w1,w0,w2,w4,w3,w5],[w376,w1,w0,w2,w4,w3,w5],[w148,w1,w0,w6,w2,w4,w3,w5],[w9,w148,w1,w0,w2,w3,w5],[w332,w1,w0,w2,w4,w3,w5],[w1,w0,w151,w152,w2,w4,w3,w5],[w1,w0,w151,w2,w4,w3,w5],[w344,w1,w0,w2,w4,w3,w5],[w9,w1,w0,w152,w2,w3,w5],[w1,w0,w6,w2,w4,w110,w5],[w9,w1,w0,w2,w110,w5],[w1,w0,w6,w2,w266,w4,w3,w5],[w1,w0,w2,w266,w4,w3,w5],[w1,w0,w151,w6,w2,w4,w3,w5],[w58,w20,w1,w0,w2,w4,w3,w5],[w58,w1,w6,w2,w26,w4,w3,w5],[w1,w0,w183,w2,w4,w3,w5],[w1,w0,w2,w4,w3,w5,w540],[w125,w1,w0,w2,w4,w3,w5],[w129,w21,w0,w2,w4,w3,w5],[w71,w129,w1,w0,w2,w4,w3,w5],[w129,w1,w0,w2,w4,w3,w5,w292],[w401,w1,w0,w2,w4,w3,w5],[w316,w79,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w3,w5,w542],[w142,w79,w1,w0,w2,w4,w3,w5],[w142,w1,w0,w2,w4,w3,w5],[w45,w79,w1,w0,w2,w4,w3,w5],[w79,w1,w2,w4,w3,w5,w29],[w427,w1,w0,w2,w4,w3,w5],[w1,w0,w260,w2,w4,w3,w5],[w1,w0,w2,w109,w4,w3,w17],[w39,w1,w0,w2,w4,w3,w17],[w1,w0,w2,w4,w279,w3,w17],[w178,w1,w0,w2,w4,w3,w17],[w1,w0,w2,w4,w3,w17,w553],[w125,w1,w0,w2,w4,w3,w17],[w373,w1,w0,w2,w4,w3,w17],[w1,w0,w2,w4,w81,w3,w17],[w66,w1,w0,w2,w4,w3,w17],[w1,w0,w137,w2,w4,w3,w17],[w1,w0,w2,w4,w3,w17,w555],[w142,w1,w0,w2,w4,w3,w17],[w340,w1,w0,w2,w4,w3,w17],[w1,w0,w2,w4,w3,w17,w556],[w325,w1,w0,w2,w4,w3,w17],[w27,w51,w0,w2,w4,w3,w5],[w355,w1,w0,w2,w4,w3,w5],[w1,w51,w0,w2,w4,w24,w5],[w386,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w3,w5,w546],[w71,w226,w1,w0,w2,w4,w3,w5],[w210,w1,w0,w2,w4,w3,w5],[w39,w1,w92,w0,w2,w4,w3,w5],[w1,w92,w0,w2,w4,w3,w5,w102],[w45,w1,w92,w0,w2,w4,w3,w5],[w1,w0,w2,w158,w3,w5],[w1,w0,w2,w4,w3,w5,w548],[w1,w92,w2,w4,w3,w5,w29],[w424,w1,w0,w2,w4,w3,w5],[w1,w0,w475,w2,w4,w3,w5],[w223,w1,w0,w2,w4,w3,w5],[w84,w27,w0,w2,w4,w3,w5],[w9,w27,w1,w0,w2,w3,w5],[w396,w27,w0,w2,w4,w3,w5],[w216,w27,w0,w2,w4,w3,w5],[w63,w27,w0,w2,w4,w3,w5],[w27,w0,w2,w4,w3,w533,w5],[w164,w27,w0,w2,w4,w3,w5],[w223,w27,w0,w2,w4,w3,w5],[w31,w27,w0,w2,w4,w3,w5],[w9,w27,w0,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 472) (nx := stop_x_6) (decHints stop_P 3176 [2157700454129988017,12921280458314293804,12402337298595454449,2387489444427009539,3292615572746985984,216778298160692658,2357267628340285459,1153236108462960672,3107959909266887201,2449994344299630178,9287015266613572096,2388052553321556779,2387489444426031542,3323667686312579374,3548276227899046939,45511784614927123,2427635575896989467,2162258052133317467,2738225958487220498,2157225595933687846,842374204349362876,12817274985374228769,2171826288648011275,2308132957381009888,3605325162508656642,13033641750720274226,12721414510612286210,9417792347358486552,17383896606556826411,1305482187858037789,12826289124330381745,2382984749883990705,7125365733517697026,13969939967143686370,16105400522350916286,15184124531687210945,1153450373475381256,8052962860315581953,7350157351765291654,3099041741648867725,1153241678951223403,7722374520417423905,10164912619738505739,15425148003308142854,13919483922562950664,15799510565193310474,1373914893067612724,153125437259788507,9372513230034964481,15122844401402783410,2428053387339632897,2472960440565555712,1315541142047379893,4734374082280299314,11651017093416820212,230211463402429184,17428987956370520816,1009830662693057482,3765818791535108166,7336890892074032643,16446587290150529642,2157763386049421061,18157861688993247293,1781367547727230176,12684337635447201808,512839512875528368,4841616209701436406,18428463600317100062,2180270116843846941,12014792326197932512,6792519228668642982,144993310795963888,14051527507417350720,2158350259844881919,1017237431889480957,1139937449398194380,18086527442375024116,306312391099157939,5104559490268610,12833870400851026433,1958434834780792870,8133222621201046306,18031882891878850326,2158109198981565195,17545494144470688606,129736846862945057,13811320736899338379,17477078218843302067,16099170328902323741,13452507966254529761,18137281986362875080,1311442364640546333,17158134225779622144,9707148955294233088,5833585775773201199,17415908817120472763,2818680174623711043,140138319444971980,2072879713613779114,4612514911327493617,284253497386641934,1963816015369281008,14699930466860872115,145140262583847953,18311058118376627696,9159752920041725426,17334106453640682992,16120908515181895453,11465584929987871217,2157557502165447135,17866306726913856735,3313437660138212893,207037540473894912,10073579387426569297,18163651765787998448,76562444348752641,9707148631896752656,2318777053570461839,3315496911707633231,2157557447767679455,17303545519166156655,13452781003351232285,1010085052297376026,207037114896530098,4746813011181407012,1009678160585838596,4548055841177809747,17573057841972770048,6392093244605354029,13045616415457280735,17922077873934032976,1153220975690223661,2157505769588261599,12695081869953239838,17366742593344513323,206924179378981133,1297073105969091111,16308346250432876801,2157875204337825104,10032886041456861181,17920877418231890655,1311437008812064813,63100910229516544,10053924119559278987,13763808976456073695,10055411097226754746,1305483013198451423,6133905029077316177,16193742867261497378,10065853789485531829,3151337468042160939,1018095060052392747,2878330549046436352,1153203108702137842,1756885518613897766,2747724755110012257,4467973260494123302,12734523955023397915,81657640833974433,2427741602811355152,7052920356094509675,17370399245034664498,7740422642475262288,2310629183634743576,7037738111721366016,5621366660128440545,1349803294714630145,63420878145269233,2670558853944369168,6608279221932396865,16213413878012359137,2534051114829078705,9024851839815187,13766967960562368530,5909869360200421396,2457488963652599554,3975903140782369,2671442867756601698,7329284097583747807,6567978892323270946,80538544556343899,16312601969057522192,1009117640300569010,2383188214564261409,2716323557285950766,2738229336426566246,2449994627487371813,2428111073693539089,1378987720010834354,7740316810425577488,1006667428742758914,5122792494163689,13141522412957513393,2749085517079820982,12330294032694453083,16117076140141764488,1359821744269817874,4468100765125884601,2891507022037909986,10080167723173826562,1264111052496560267,795836276509030587,16579467746569248907,7399746174622026417,1359912360077352795,7018321695399635821,7401203167992875790,16097473289171899103,6998137207313362706,6995691890679688801,3104869887720301279,13452571904832696619,7264043458853777584,17756404080640460022,9180109504775916045,16579458759553080163,6571365323258342896,2512833453620636507,7716379291581113780,7380012973064779446,1349585311377007327,17312364325942748849,13165911087968014172,805688474436286133,12891075604368157366,17430744949517039030,2188949948264251949,3311167032308446731,7401281355915551122,12324965363923772939,12325062503088327526,12325132870674484139,13992115744506068747,8008209249945330399,12920593215231030159,1007311739763996346,17756403665436873034,17430622903726428012,16603477062612751149,17729376973906949809,7016945966920704813,3104161978242524849,12324957361247007019,1039112616807174443,7380386116413582182,1004609117197755921,1007318346157061738,12766321806910087018,795847822282010098,822771910140889963,9452475859327645198,17753384530059277023,13231820969557599021,13168726249951382192,442021636559253984,8227496760361289262,626112499764201574,7533960472477836082,383459115647501835,13142876179715351078,27549949181963760,1013311024797364326,16216941856332783618,12911239658570187301,7748127607678379698,16221968065939636705,3665667459723193121,3256910822227763500,3665669594225520115,1322669314061577726,5256228548673407779,12817559056510073787,16190969723089715680,86186447687651329,148935586288963841,1432149276895863042,76596183439509566,12834715642328571920,1153573583757248544,9358829675977319200,27326162754079499,13118457958380015617,6204646529662543969,2738204107803350373,12109601270472433726,377777703535829634,11894378127301936270,11791359866461872158,5922271855965642755,27620696344175026,7124749736439841282,16072051932058179120,3759926109467468354,16312038821261762566,11466835490856034864,3759927930428599796,2653147003879575778,362071748798192446,239347485634679653,16309962931639026946,2676020047178260480,6709788461004128479,158227832236823522,2676561395020336672,5932966606184782693,815154853335933520,350723340249661573,11652309441009016880,99344175456286]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w399,w1,w0,w2,w4,w3,w5],[w1,w0,w455,w2,w4,w3,w5],[w84,w171,w1,w0,w2,w4,w3,w5],[w9,w1,w0,w2,w24,w5],[w63,w1,w0,w2,w4,w24,w3,w5],[w85,w1,w0,w2,w4,w24,w3,w5],[w85,w1,w0,w2,w4,w3,w5],[w1,w249,w0,w2,w4,w24,w3,w5],[w198,w1,w0,w2,w4,w24,w3,w5],[w33,w1,w0,w2,w24,w3,w5],[w63,w1,w0,w2,w4,w24,w5],[w85,w1,w0,w2,w4,w24,w5],[w1,w249,w0,w2,w4,w24,w5],[w198,w1,w0,w2,w4,w24,w5],[w33,w1,w0,w2,w24,w5],[w177,w1,w0,w2,w4,w3,w5],[w66,w41,w1,w0,w2,w3,w5],[w20,w25,w0,w6,w2,w4,w3,w5],[w1,w0,w89,w6,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w514,w3,w5],[w69,w25,w1,w0,w6,w2,w4,w5],[w25,w1,w0,w6,w2,w4,w3,w22],[w1,w0,w6,w2,w4,w3,w22],[w25,w1,w42,w0,w2,w4,w3,w5],[w25,w1,w0,w2,w26,w4,w3,w5],[w30,w25,w1,w0,w2,w4,w3,w5],[w46,w25,w1,w0,w2,w4,w3,w5],[w25,w1,w0,w2,w4,w49,w3,w5],[w33,w25,w1,w0,w2,w4,w3,w5],[w25,w1,w0,w6,w2,w13,w5],[w1,w0,w116,w6,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w505,w3,w5],[w20,w1,w42,w0,w2,w4,w3,w5],[w20,w1,w0,w2,w26,w4,w3,w5],[w20,w30,w1,w0,w2,w4,w3,w5],[w20,w46,w1,w0,w2,w4,w3,w5],[w20,w1,w0,w2,w4,w49,w3,w5],[w33,w20,w1,w0,w2,w4,w3,w5],[w20,w1,w0,w6,w2,w13,w5],[w20,w1,w0,w116,w2,w4,w3,w5],[w20,w1,w447,w0,w2,w4,w3,w5],[w72,w1,w0,w6,w2,w4,w3,w5],[w72,w0,w6,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w43,w3,w5],[w1,w0,w6,w2,w43,w3,w5],[w1,w0,w6,w2,w4,w3,w83],[w1,w42,w6,w2,w26,w4,w3,w5],[w1,w42,w2,w26,w4,w3,w5],[w1,w42,w0,w2,w4,w49,w3,w5],[w33,w1,w42,w0,w2,w4,w3,w5],[w1,w42,w0,w6,w2,w13,w5],[w235,w1,w0,w6,w2,w4,w3,w5],[w46,w1,w6,w2,w26,w4,w3,w5],[w322,w1,w0,w6,w2,w4,w3,w5],[w1,w0,w6,w2,w26,w13,w5],[w235,w1,w0,w2,w4,w3,w5],[w417,w1,w0,w6,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w506,w3,w5],[w30,w46,w1,w6,w2,w4,w3,w5],[w30,w46,w1,w2,w4,w3,w5],[w30,w1,w0,w2,w4,w49,w3,w5],[w33,w30,w1,w0,w2,w4,w3,w5],[w30,w1,w0,w6,w2,w13,w5],[w229,w1,w0,w6,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w276,w3,w5],[w46,w1,w0,w80,w6,w2,w4,w5],[w46,w1,w0,w6,w2,w13,w5],[w239,w1,w0,w6,w2,w4,w3,w5],[w212,w1,w0,w6,w2,w4,w3,w5],[w33,w1,w0,w6,w2,w49,w3,w5],[w239,w1,w0,w2,w4,w3,w5],[w177,w1,w0,w6,w2,w4,w3,w5],[w1,w0,w181,w6,w2,w4,w3,w5],[w402,w1,w0,w2,w4,w3,w5],[w113,w1,w0,w2,w4,w3,w5],[w1,w246,w0,w2,w4,w3,w5],[w96,w41,w1,w0,w2,w3,w5],[w33,w41,w1,w0,w2,w3,w5],[w9,w113,w1,w0,w2,w3,w5],[w9,w133,w1,w0,w2,w3,w5],[w9,w133,w0,w2,w3,w5],[w9,w1,w0,w476,w2,w3,w5],[w9,w1,w0,w2,w3,w192],[w9,w1,w246,w0,w2,w3,w5],[w9,w238,w1,w0,w2,w3,w5],[w9,w1,w0,w108,w2,w3,w5],[w96,w1,w0,w2,w267,w3,w5],[w9,w177,w1,w0,w2,w3,w5],[w9,w240,w1,w0,w2,w3,w5],[w9,w240,w0,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 472) (nx := stop_x_6) (decHints stop_P 1652 [2427741594206737376,16155029799146914315,10053735741740163428,310190844650984960,7218695519641658462,6061464549809563045,16078585304663121763,166690383414110274,4818615493498356306,2306424797178892838,16321725784761901073,17294954233540501328,3315775822937760813,4617320045121439233,8583290530451172852,280382104190115740,16303279553040752288,3311446595779691088,2493883866176561844,14136222960278434460,2603658944419201250,16112769132499361573,7288281337205500881,13141508137255576160,27549949187337712,7072065547215089766,6919887162259301088,16158920608640426208,15289150965683265093,16149527715119229596,9370623105675828771,16149910623063384576,3522377996535259168,17671859204470661632,23326577231328301,1526141174921867743,6048916001876214309,3310827701948198389,11592127258321181684,12253725729993985578,2427921473322888690,6137830503945154034,13241109687005762271,16322502964744757681,2427917779574931696,3049745729497226091,17367338051220230879,16081319487796360493,4984911826748030290,3311358853286573323,13137808323427438837,2675208729756824400,3310442776879821829,11592052295085462037,2173482331164454395,2500025512298959583,17321652357856968229,7124437604036086813,2727793946506830337,3311750338232607455,17367310980224192582,371078774643557933,11164499493500747812,1235430100059492578,11286805777418961122,3008934897708024290,2572082423436436191,167213920029720101,8515728991098905889,13125214602979848283,1304666626420974001,1308685878896226926,18186344218823910111,3314195086260164141,626282993339536118,16075794080994998448,2161621591075548242,104390937181019956,16072804404709884129,3976098690794261217,6281947595521946335,1232844417190490847,17343189966333498079,8277523129491906362,13164953094520778232,16076362715707087542,13199484950270777970,14352393644046119647,16129411107219435745,18407020153400204914,13492932015545190445,1742313630456115935,13445265738690649937,16073473372500792600,1015764504030346834,1232852362590728651,1918843996917666114,13308385023940653791,5985612319059262136,17378248436869705137,7564581450660450395,6625295526974870188,6628378091202673345,2644955141398178988,14610497486740701665,16190054594008447530,2356052285508948259,2315046038039306248,18158566199815127814,17730965795931094085,18334962534080133165,7750528030252029997,17410667618248163553,1522159014564493357,1490939007994695186,18398013311367062012,3310393549915117101,14970213635521110328,14944350731330600191,2457798957046244115,13524872702810664432,13773505221123817243,5835024352360142021,16074964570781754639,12682441181178696578,1955989620232614123,8659841627465981986,16149384759015986363,9570707740889377,4990606321284818213,16069268840296174098,16189503882128279217,802116900019577363,2306448161517994114,2383565290950623490,5920740232841554728,6404134420355558866,5899857008347124752,3315499249586713936,2161921679552743103,50073378463212987,49575136221745163,3461894126818041408,6129400206055331120,2157758200680169748,10236081436503433163,2168908590987558401,1520899123587428538,13105507764928846622,2169471540262350321,801106233768217371,223827244072689950,1270209408333250894,5400801033861471200,2169011115195765631,2162097278551137803,1458609184753126917,795823220345322049,14424453744565429472,16508789553511420181,13487730784676544945,16140042462713065696,14704758558903109953,16144010263473991866,3111621748919216,1464572844268454373,12818681603906648641,1527920107186327041,6493717752912669265,12818473810681192538,6511723338159732049,90]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 540 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w47,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w278,w3,w5],[w100,w1,w0,w2,w4,w3,w5],[w18,w8,w0,w2,w4,w3,w5],[w18,w1,w0,w2,w4,w81,w3,w5],[w66,w18,w1,w0,w2,w4,w3,w5],[w18,w1,w0,w6,w2,w4,w3,w5],[w91,w18,w1,w0,w2,w4,w3,w5],[w18,w1,w0,w2,w13,w3,w5],[w9,w18,w1,w0,w2,w4,w3,w5],[w9,w18,w1,w0,w2,w3,w5],[w128,w1,w0,w2,w4,w3,w5],[w54,w1,w0,w2,w153,w4,w3,w5],[w54,w1,w0,w40,w2,w4,w3,w5],[w1,w0,w40,w2,w4,w3,w5],[w1,w0,w2,w4,w274,w3,w5],[w199,w1,w0,w2,w4,w3,w5],[w207,w1,w0,w2,w4,w3,w5],[w54,w1,w0,w184,w2,w4,w3,w5],[w1,w0,w184,w2,w4,w3,w5],[w54,w1,w0,w6,w2,w4,w3,w5],[w91,w54,w1,w0,w2,w4,w3,w5],[w54,w1,w0,w2,w13,w3,w5],[w9,w54,w1,w0,w2,w3,w5],[w70,w7,w1,w0,w2,w4,w3,w5],[w7,w1,w0,w52,w2,w4,w3,w5],[w1,w0,w52,w2,w4,w3,w5],[w128,w7,w1,w0,w2,w4,w3,w5],[w36,w7,w1,w0,w2,w4,w3,w5],[w7,w1,w0,w2,w4,w190,w3,w5],[w1,w0,w2,w4,w190,w3,w5],[w201,w7,w1,w0,w2,w4,w3,w5],[w201,w1,w0,w2,w4,w3,w5],[w25,w7,w1,w0,w2,w4,w3,w5],[w25,w1,w0,w2,w4,w3,w5],[w69,w7,w1,w0,w2,w4,w3,w5],[w69,w1,w0,w2,w4,w3,w5],[w7,w8,w0,w2,w4,w3,w5],[w7,w1,w10,w0,w2,w4,w3,w5],[w35,w7,w1,w0,w2,w4,w3,w5],[w7,w1,w0,w2,w4,w14,w3,w5],[w58,w7,w1,w0,w2,w4,w3,w5],[w7,w1,w51,w0,w2,w4,w3,w5],[w86,w7,w1,w0,w2,w4,w3,w5],[w7,w1,w0,w6,w2,w4,w3,w5],[w7,w1,w0,w6,w4,w3,w5],[w91,w7,w1,w0,w4,w3,w5],[w7,w1,w0,w2,w13,w3,w5],[w9,w7,w1,w0,w2,w4,w3,w5],[w9,w7,w1,w0,w2,w3,w5],[w1,w0,w252,w2,w4,w3,w5],[w1,w0,w2,w138,w4,w3,w5],[w34,w1,w51,w0,w2,w4,w3,w5],[w34,w86,w1,w0,w2,w4,w3,w5],[w34,w1,w0,w6,w4,w3,w5],[w9,w34,w1,w0,w2,w3,w5],[w202,w1,w0,w2,w4,w3,w5],[w37,w1,w10,w0,w2,w4,w3,w5],[w37,w1,w0,w2,w14,w3,w5],[w37,w1,w51,w0,w2,w4,w3,w5],[w37,w66,w1,w0,w2,w3,w5],[w37,w1,w0,w6,w2,w4,w3,w5],[w37,w9,w1,w0,w2,w3,w5],[w397,w8,w1,w0,w2,w4,w3,w5],[w1,w0,w472,w2,w4,w3,w5],[w207,w8,w1,w0,w2,w4,w3,w5],[w25,w8,w1,w0,w2,w4,w3,w5],[w330,w8,w1,w0,w2,w4,w3,w5],[w132,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w515,w3,w5],[w8,w1,w10,w0,w2,w4,w3,w5],[w8,w1,w0,w2,w94,w4,w3,w5],[w38,w8,w1,w0,w2,w4,w3,w5],[w35,w8,w1,w0,w2,w4,w3,w5],[w8,w1,w0,w2,w4,w14,w3,w5],[w58,w8,w1,w0,w2,w4,w3,w5],[w8,w1,w0,w2,w4,w81,w3,w5],[w66,w8,w1,w0,w2,w4,w3,w5],[w8,w1,w0,w6,w2,w4,w5],[w60,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w11,w3,w5],[w1,w0,w2,w11,w3,w5],[w48,w1,w0,w2,w4,w3,w5],[w1,w10,w0,w6,w2,w4,w3,w5],[w1,w10,w0,w6,w4,w3,w5],[w91,w1,w10,w0,w4,w3,w5],[w1,w10,w0,w2,w13,w3,w5],[w9,w1,w10,w0,w2,w4,w3,w5],[w9,w1,w10,w0,w2,w3,w5],[w147,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w93,w4,w3,w5],[w9,w1,w0,w2,w94,w3,w5],[w115,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w187,w4,w3,w5],[w1,w0,w2,w4,w3,w59],[w38,w1,w0,w6,w4,w3,w5],[w9,w38,w1,w0,w2,w3,w5],[w35,w73,w1,w0,w2,w4,w3,w5],[w73,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w156,w3,w5],[w166,w1,w0,w2,w4,w3,w5],[w46,w1,w0,w2,w4,w3,w5],[w35,w1,w0,w80,w2,w4,w3,w5],[w1,w0,w80,w2,w4,w3,w5],[w35,w1,w0,w6,w2,w4,w3,w5],[w35,w1,w0,w2,w13,w3,w5],[w9,w35,w1,w0,w2,w3,w5],[w74,w1,w0,w2,w4,w14,w3,w5],[w74,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w14,w81,w3,w5],[w1,w0,w23,w2,w4,w14,w3,w5],[w1,w0,w23,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w14,w3,w5],[w9,w1,w0,w2,w14,w3,w5],[w1,w0,w2,w4,w19,w14,w3,w5],[w1,w0,w2,w4,w19,w3,w5],[w96,w1,w0,w2,w4,w3,w5],[w148,w1,w0,w2,w4,w3,w5],[w1,w0,w152,w2,w4,w3,w5],[w1,w0,w2,w4,w110,w3,w5],[w58,w1,w0,w6,w2,w4,w3,w5],[w58,w9,w1,w0,w2,w3,w5],[w129,w1,w0,w2,w4,w3,w5],[w79,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w281,w3,w5],[w1,w0,w2,w4,w3,w17],[w1,w51,w0,w2,w4,w81,w3,w5],[w66,w1,w51,w0,w2,w4,w3,w5],[w226,w1,w0,w2,w4,w3,w5],[w1,w92,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w277,w3,w5],[w27,w1,w0,w2,w4,w3,w5],[w27,w0,w2,w4,w3,w5],[w171,w1,w0,w2,w4,w3,w5],[w9,w1,w0,w2,w81,w3,w5],[w1,w0,w2,w4,w24,w3,w5],[w1,w0,w2,w4,w24,w5],[w33,w1,w0,w2,w4,w3,w5],[w66,w9,w1,w0,w2,w3,w5],[w25,w1,w0,w6,w2,w4,w3,w5],[w20,w1,w0,w6,w2,w4,w3,w5],[w20,w1,w0,w2,w4,w3,w5],[w1,w42,w0,w6,w2,w4,w3,w5],[w1,w0,w6,w2,w26,w4,w3,w5],[w1,w0,w2,w26,w4,w3,w5],[w30,w1,w0,w6,w2,w4,w3,w5],[w46,w1,w0,w6,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w49,w3,w5],[w1,w0,w2,w4,w49,w3,w5],[w33,w1,w0,w6,w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 540) (nx := stop_x_7) (decHints stop_P 10500 [16653216934579202844,12912366430088805816,9363862457563570429,17802689138770525147,1266066618772306737,2243671261926866460,17518910136181170675,18162755257524806413,9435511787755389648,3677468855151828593,1121643220068994608,3328414299763515679,16162016843671805488,17418862373150524336,1578249097405206944,1157446055505761807,4258240369557311091,16248163807482335719,10733486379800287185,13335072690476767247,5426298471415365141,10516715530932760907,17429294585139507475,3829505409301939213,3536203208582095701,6565717326054962657,16082656708891250162,11034068684273037376,10923770098316488754,13563598484130820135,2514051960743867314,216703859927577347,13847725597940244976,16390640700767039499,144696842665787505,17677224690048885506,2369741349503908736,1663817330843332659,17698890452101363919,17362680556681224544,1549726390901059905,2098415794331464206,17496804511071695217,13815902424148983739,1004627592814784811,8149020750403672349,2390615089732387601,13020259608391946977,2166830522131267860,16221456994823966226,1006802311547248960,3570845560337391908,17374383653432451422,16362477654936510791,3994975465717050897,5768602392919611166,1217028466731266384,4256098327540609283,3459662897249923379,1158847941806272798,63983124745630465,1014451281755968773,4255359867261164815,3536184635768758579,16094701866745647409,13835587312090477376,1216027837864881665,4255341656621248528,2432537680553058784,1957147202967159324,17717340086333516786,2317546074078587819,193686677602960620,8318152306124136456,17510051092026564099,144152756806095191,2090186860677599758,2465499802740916912,2382917675645941559,2500109323521405549,13993372553195552800,17018753484611043886,14053239679166918338,193686677663784974,5700767807803875371,17454592514837303598,17446384459449310708,2503490267536764693,2374226200734267295,6193680025863206384,10245745356223537963,10439502858358240736,230423492915701631,72349853709173475,17666214654526896910,17334514258002589088,459086791056753411,16141743512413547278,2675489052620234289,5958793383528018475,8498539422571959595,193901474016845872,1234514192931765006,12831085204718560549,3103743067627334434,130636279609037057,8092971486045667662,12835769126222963571,1225755227957952561,6184382496204972288,13068620786254763357,1158277307468963154,17424444619218752224,242947108172798948,9651693056484717854,1352487622575480605,1165397329103205057,5827987851573220032,17341666301948673797,10591990643296424121,5561688237691280175,10341039980739295103,17451663103989696764,506410918242668460,10360797789671141857,3183077129861538492,3012048470210783359,221081032675426345,5913555215291957808,1315654598289058082,1306362853976908481,16362470400256450849,6791198594833198849,809243593528120000,3726084656454844639,1157956172662439473,13914010876222902288,16357973676851878690,9080105044710003393,16159161814565650659,1009581335072749040,3517344500545544203,11385958786273596173,3196160503951659308,2477725204346966721,12849388908012774172,10949955109617983265,13557560772688770850,17736971600143500514,6921951706030801559,10668453758551155775,3418146244558135851,11041875651058868833,16098228307392181811,7999870662166415680,16149454225628802571,2162258570496095985,1009771718871221823,1012007008536298247,11474611859286068737,16196615647275589485,2747230005500175029,2893041751577214658,2449973763314417694,2457668944210044454,3718058119911204379,18270937197950940923,4567326713151252167,17731133489110038120,17796851759392028376,7953310721372120755,3615886925043089403,3617343100404506160,2549920174825157646,17091779529819697766,4107300329981370962,16419562266450583758,230319383296533249,76013082855539427,17707028526149942030,16384934527204472224,2533327236160103200,2675387781234293504,3606875550409274107,136055780781273627,1084820499101453827,16365518439025675786,3621529902699994625,1307628244104523822,2545138724319870754,9809675565964354098,11192820167694610658,16310670122851179298,2360500976464540084,6135880645722840567,3004216628096401970,17503789772398923579,2676584808268651328,2243398398715962734,13381700489963581218,5912133558114140405,11192106645613127090,1217479697952293106,7076089488404265254,7521495309761590162,5845420687537268030,1969873357362666322,7164975657616612134,7451596268094206390,12921787622587064416,4278631985346577921,7305878409045970715,11193031729221035365,6221429446153032117,18114985555038680406,16097473221374704053,1005880577724083264,5445455973654574548,3581472291859013929,10311855673417343518,5934590864922668832,16366700425557385810,4554598423226295586,16642412186562720766,11170327523554082415,16641464295065199503,6574814799651511090,159375802156561755,10842240610269083440,3632267865604702212,8017640890960929334,3694157808830653031,7521619985418483030,8079469777151565716,17465209366909235251,7302709066044154369,10842241144844806248,16818807574540271620,10333554589884695648,18090414032729601174,18045679490794840951,3593833976787109496,3727471641250312951,3593851547013931843,12253791070923468345,10674704509986206772,12669503107903533535,17753225510999618897,7125586255917614109,6212225459248438771,16169950740015750646,7184949234773489504,3702872858682471274,8243368655560355690,16673644557553759847,6919049065429987424,3634194752489263515,2191482826517505586,7393612512691697186,6235346470438912223,700791995735531366,5923114360640725250,9868986820201711349,8635028763581580899,4036845651233951,13731449918071052725,11204169782034988370,2205612622552127131,4159551552100102553,11177451947404895051,3611471765104053014,4989587975759143692,17760779226611424036,3766017991508991878,11035394864543033378,1274775547083397272,5420567800235277183,11194176380843807059,13794515729593774417,14076481239263016689,14214580075332563376,13081186271428671920,17991604662763118417,11187979151874467101,2158507832464939861,18406071941448458037,11192647565968689398,3644073066551084196,3006594628554204050,7125281913230141737,4783493953714544929,7089399610416972002,4911290196887479362,2540971750859119426,10246247304520925105,18103109004663282098,11199946902516120106,11193023002925221347,12175961262653155931,2177968923251844162,5791724022938580379,10328553974731563858,3772424455922525288,3472750571551920129,3761415716110144782,18244608977002181646,3823050665915274269,16505364224392509966,17702233216344329520,1023799966259582237,6048645522652722523,6465393229545013680,10374309686298653009,3581236070449738175,13381130844428624910,6465321078099221297,13381812492879378869,11194176966810617161,10596410279348673541,470210667564097566,16154465121118062926,1216171039578578992,4638307258682343648,12963982840648599008,14203864288899324337,17431552791558538576,15356701999768257821,1049875877582347840,3748125414461247891,6349592539416133865,7126134929518388824,1607786052397885289,3905231545327118529,1006102987867807586,9035180397090461029,9828549962538999654,14467405224045667926,13836677713510531112,1784832888911460789,2536137214466898113,7366687994513874005,9042477482613082616,16771579877448310943,16814630175522797969,13050040391478384916,887741518309563217,1593699285877460053,4927464890843685343,16797936127181163550,6365871371194736256,7052447029724992516,6561236563896950613,3548907155521553829,5336282615468057614,4747713412427627278,13971355834385118517,16468614605333644632,16183931758614107573,3822998691403465552,6773663442426397950,3030682522059211235,1009934299545404131,661469987961243635,3617094879106108932,17524665048474190848,268707135798334727,308604184958197792,6786980747413676804,16144896555503119920,2157752631839163317,7052360194070959270,376987017251859979,3315620254697328133,2532435884516443397,7052392958977396739,12717948744764612668,5899780636629777136,16358167882238331648,63980636968379147,4776596124765914158,17659816159936135746,986010498647392531,5857799192266228563,8205315886113196485,572559982547167984,11969992241485711344,2522058800864904276,3045088812787737522,5634053918434808388,1022332714972352048,7939861743150308912,16203446981025290720,2458495060106564697,1311149053830152736,13092566038705021565,5915164161902448165,80542671581614674,5778364819938037253,413771398626009118,220123387596496750,1011061445179409198,360818712474017835,16308117159946818910,2716333743305597489,2675701326801928222,5900368763733222693,2388440380665375010,6566990487002227250,2670113091385455071,5931894791173460517,12836699457727816274,3612211746156687913,1019416995130843938,5932052501704353061,2674616058020778578,2819341496596243233,5846608138700270005,5931946962313368353,17664565955317277266,5932693653182121757,5932688925546928926,5932689118880488274,135985402587852370,6426085202493301726,208013522601620050,1289437259388946915,8194050968570394401,5220199291975827470,1236462384118326272,6981120892995834659,8205298057377267692,14696056143522242044,16653732855312160177,4478548415141247729,167231329130283487,16290226722445615648,17447265065229622769,3612782048586109622,2716322732401620162,2675826630813700319,2453953975047627378,1306925915567325663,17658035956896174629,3982111982125535,3409470251316817447,16353992955453645096,2310595614367359504,14017486767025837408,3062974590954180145,12954637294184116498,1563170286558032156,5292256885929476110,17372661888575759360,1301961527151434834,1066183359920543730,6076252485987619121,2161307666549527011,6031218086086968824,10511153308003029407,3575632793957899760,2962789795516965651,5268634080403131379,7574479911410544949,410283974912725329,4004226876553122050,17501324091921146174,16216904887734183437,1005775230154916592,16083217265506587942,2157547537843696224,2670112311596888473,11982336557987086,3617043963733745666,10511158754273247011,1022937004250374450,1309863454979597090,2450523578428447525,9358234964306559493,1004965864773137196,1019236442748166726,3626050870878281269,5990406680363544114,10536511236863210674,4675372285577994805,3828276449491702354,355997907362378252,888020618262487951,17339386301395591922,12675132604192594461,16081652641202827823,3414561614922118289,11664105460202362294,12817907970045074212,2716342317331394341,3616955723612099089,8205315666977435330,16098158245203484955,1328887790613505697,2383216656310230817,2456302508011446881,16077330700269917991,13411141427356629409,2434791474354660111,17514255405488922605,136266882299588912,1009667929366867460,14844404077701832179,4818922001672637955,16153920468399697984,16159162032247070785,16177176224597745136,4940184913167646880,2157227184486030836,18035542054153609019,3314932616181799709,16070839848012939521,5350586084038281393,17298531906164481866,12816991695024081693,207501147431104797,1383134572945924353,1737847520175784208,14250954092849520398,2157437388186131957,16076757754380925814,1014367508336988865,16234383679243902139,1133567994615943121,17409260248432106421,5591775248859919910,63414656565146079,5843897563917914315,9316854649531862548,16247894501297684865,10664595254904197376,10993727463922867841,3322145655330444440,15298055161723273695,15572919398317825524,63414656296344564,1928067318963502561,2158365642346860558,18284475473205518268,11830425989657401563,72305607437312388,2157753217894653585,1623127519588966842,5625528571074058478,1577418836920098579,16087160321337322014,12745654105613934273,4692259199762120979,4702072758557482481,2166163109411152158,1009942309628928081,90076660423461377,1886466396129538318,77687373785268283,13767151118717091905,16073349070987792386,1356110171859918001,11664062511199596564,2215564355473249053,63521401833519646,265960618769047822,6980299051270934848,16149368011153801500,3608071811459056416,2405064996382957618,2911621586837692257,4755873929495732704,2774981488730971634,434041037699286150,2324460095320367106,5040169930268144,16071128211896868417,16108564392389326545,1333592483262904785,1225278239333991617,1157426204079296768,1446851766721646144,5037291590366803172,9333714644227067934,17302343647857991809,5481245994290007325,16433987012312170986,1009845217863420930,2383287608422801418,2531058325867471907,9416215338805330399,2603662394068992646,1245278223275803172,4702076192398904822,15122878514555183393,16087161481317327131,2180553115984735441,1289209137086340593,1174896241425088991,16221473474496827406,9358815381037329986,2180552839978385633,1254285438153618145,4702906180799680991,17086079624283349313,2184195101097845777,5489355584018716696,16275831064803379937,1289263084839330288,1225280262256427487,1446192128259825168,22799602262748692,16153881833913577489,1373063566667628610,11389849808837664531,5545601139547642,4746812830511078977,16221477541498650881,7124804425849255425,2163772998134292576,28711023878713622,17726746488096784863,1312269340227157533,16078732341445538354,2657650562485565569,3129471717867388344,2432192296769413160,2433675152139100640,3315219318939001286,16275762771403343366,269972694096812840,17416176361200017154,17501021420244418077,16099104088597253661,723107044704087521,2163386103183368256,1009103248589549060,1009574474385329672,4468747376007253507,16153019885715131905,2157752262477340800,135879510739377096,13105545757977488350,212195908736909794,1009563746017607982,2165586856910986760,12686605095514345931,12690628474412150274,16168028295658167820,6945078480645194000,16173571269573533742,6989605087463484259,7161833774197015007,17738378333269297950,76562361914642205,2157241817992716305,8522532400777785695,2159582537464274998,9419826037462785919,13171641021386588299,3155617118120480098,17679213612497567920,1185773867030056477,13120306694836207120,13771433861221759228,16069349074510571766,4702048140812946673,1243530120032162184,8133398607138015300,1459232197920632880,80132631848824846,1421625285384387761,1291067520481902848,72340172842275841,4674804862438083098,3810115996561840670,1215992655593205984,265958716099834080,1282143867617505054,13105549547695815371,2067614730973989632,3315497990959330272,3115324437212033795,17545464766577785643,17510757176060348701,18383113342978944797,2162627084932001872,12932740348965427,2404783521407295539,8133460803718082993,3683385405110017826,2158123485358535135,3967094195846767385,193742981364375584,12849368068563939371,3675745449919298594,4746884651985055792,206888518263112515,4269341195687112197,16158919519062995891,3311236926452678708,577269375157395552,4108091252180663150,990808350013018063,3311276231384640430,12876551900394099104,4954010117143272963,12739571751906967595,16130768407949748994,16136447990267706882,280546018036924434,15910333527499349488,288252366722673195,3102065792199680064,10024432452229540768,14177069041038131312,12975678878725032988,16433076507740596866,288481777302973936,17490470980723020511,4954836946450772786,17659728082408989151,17368152711962052893,12253803383030780205,16083270027791168273,13920051127135370002,16132225849252568832,4299313957558943506,4487013355955810532,2512793217734951953,4344587985752028097,5179194744405789352,4409551105042709216,3545796220086513716,3310149835867534139,4270454857795821665,16145932713943351300,1418980229775229872,3828868092778187887,271783740832739807,16089675778873109422,3312591095860250146,16157812516271963154,16157555552795234321,1347332937312428048,56001806733078784,17878717824878993887,17669189439192227637,1543699710631569693,76562362164903952,5795031834677018640,11686274163116355056,13992115744503542975,4340362979375826059,1153832128596445995,16085732037843292163,2192270819106772002,1009206797469399083,1010000442578374147,193901333052269279,13764613825160415246,16164181210234691080,13912684397582266383,3103743067895751347,2499255015335726593,3683385114938516516,2320162369536859634,3459107977240301416,3328688088619802382,508344912564923953,16082357572186734896,230260764657652018,14920619286525566723,3311894134122348816,1770441594552727091,1225032975543593569,511722611486359824,16087752816703058974,12000513206135952690,352425655100802574,1270472767828057857,5766115731739373824,12817579758228938225,75999349019041616,76579886185066768,17388403663557418753,16249882394715312941,3544627125119856817,17365897759101563136,17357296404795855661,1230377637736716045,1203356078056607760,4702130942921334544,1743701257315475777,4247971067848751130,1216866833430814196,4827912546221428750,4704647587993134001,16072787822472519697,518722158394737202,12745348770986590494,17717213778820140547,4265950166558921757,1457833335647739395,4774460958494033774,158191145379376626,2324665996029604145,15141403699145949919,16295199869932527397,1523662278726788560,2172730831868991250,13989098393720459564,13092602030846660882,16096818777242557205,7172877479658460482,7052932455994764784,9524540653546540491,10024556984711856863,17765962880999890422,1663823951015879725,10045480667831990062,7554381329607736502,10064291499691068363,9520031132187478925,883513865692797109,18304048701780349742,16200624270189922056,13970199077704514626,16177176362039930371,17399394635096260784,16070565298199041053,17783499990383382338,5971514917982769428,1663820933501365746,6137833202123675415,17388135468037984991,16110833786553333037,1509074284930583122,1136365018977329004,5971498443574693649,3316375972756869133,16514119720389055238,614289805786441216,7786166363564803422,12686922678317223680,5238214729297562370,10016302461658141152,12704807596518473904,848662414626435624,22527346950427359,2162591902170742795,3532561470313259313,16081812291948057056,207748186986385762,1360104770469355808,3106940584679444496,2315132787556232690,5369339927809552,843407741691926769,3311661811641490352,3534763933817711462,16227332576026423312,16145406317174337016,12687086749324677139,3169791053533659147,135390220434542609,7124463737676082974,16163618259425504778,4819051909767762063,80504801241248225,796583040364970350,3558371548748439808,2403393738709786750,4064543091588259681,16375338112946932559,3310395435262352897,145297716648403926,433759742406614798,2604246222436840198,6341916987415867443,4901937228489613144,2823178017104199907,4630237284324831967,15361202186212995296,4612865246801374704,245215214340103747,8277350046412957699,1009243926688906759,2163995048709485279,8277454013899604452,16180554134777784425,5683576290083364418,235108434734004192,229127721480774367,4602735664058152205,12046550724530552880,16622432641094112,208379504351229243,16083947590461349696,15644930292147158130,5009561640274043125,3311272107831255104,2373399164763505127,9259403098664686303,12556951942833636416,16431433749331182403,5364595438710439937,5730002067414704192,1742316912476012556,1009936745644801948,16069831790751646431,712694933223900290,16149486327329644292,16161132525894295600,2180270538753105986,4602778162274885696,406914823490661952,251643087411872814,4674807745170243870,3738063421597151968,4265950442510566880,7779189162072382979,6004726842025439500,9430340462061679630,17460394380105284027,13890658317959682093,17447430619036827424,16071427320683948077,2688897327784915346,17703898870405305055,5702949475676475172,13168414416839875362,1528217507692994329,12639684356450032449,11357379293258990157,14218479114241503432,13889585789340332224,14044789867175943664,17911624379561267392,16112786528867948845,14496519383803056609,15156061601139110114,17477394362757032409,16069422444381903650,2532344819147218834,9385980062733639712,17441406191200804253,874274532691486140,14204569989782104818,17428686861982080288,6395906615191723819,873176857910294725,14205914679903367762,1519220872986139944,16073807624002526988,18393227989096558210,1210094045819246109,4192273609492909003,3814853182263215121,17699954781857293023,17920070534853388845,17929226733754481197,5707457168191737652,17883214787767113907,16070283820902047707,2158836061167284833,1631111593472379914,2159126235173236208,18132301116193239468,3320495215174713645,13965389825453359327,13025732502506566324,17482724100236501316,1462723060890989609,13871332604410198081,8859108560325979636,3318769054309797851,8491855009029635,339705442391802335,13024714424547729483,580402561692860898,12766400943220599566,342522036309020946,1203269330421235937,17728751951636540948,2158176259446053165,1347384546365268250,14042664739837959966,17397340158083935743,18177922617739124292,3311644631340101105,3311339885060874091,18210501765413134203,12795535254967613624,2157877193368743421,13415642871053279046,5697382479928942352,14653792899369620725,6634307113062846251,13381003508985427279,17706233940964932796,17715742199774459165,3310280063870515741,1486519881160323131,17430157281636127455,4749683733789985581,14640626950021726494,12124838159567614436,15793546512652427402,720019199369753312,4818955243914276356,1011073514306029792,12889114988750675978,3765520758952091422,17918276887108252997,4980407007349913901,17996184128477847364,14708176163745860141,16874495277088588884,43894585700982337]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w1,w0,w6,w2,w13,w5],[w409,w1,w0,w2,w4,w3,w5],[w1,w0,w459,w2,w4,w3,w5],[w41,w1,w0,w2,w4,w3,w5],[w1,w0,w251,w2,w4,w3,w5],[w1,w0,w186,w2,w4,w3,w5],[w202,w9,w1,w0,w2,w3,w5],[w9,w41,w1,w0,w2,w3,w5],[w167,w9,w1,w0,w2,w3,w5],[w9,w1,w0,w251,w2,w3,w5],[w96,w9,w1,w0,w2,w3,w5],[w9,w1,w450,w0,w2,w3,w5],[w33,w9,w1,w0,w2,w3,w5],[w9,w1,w0,w2,w267,w3,w5],[w314,w9,w1,w0,w2,w3,w5],[w9,w1,w0,w186,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 540) (nx := stop_x_7) (decHints stop_P 1068 [14164629641422816383,11953865079505104377,12889260549554233118,11953921332164111861,5367800280463488030,2531410157743915566,11178814022464250148,2911621586936533525,2598053764598474021,2603719560489411995,4747504869891727940,11187579338272949284,877624547775889986,9660726005427614432,9646933869050332806,16198196633704337632,1244084766211366928,2368919896932483812,3310781528683126273,3548326353110577948,2162718837015126833,3521867883641691955,2376807636572976398,12704745809119146208,6014607811222178565,3819900425933795922,3316107286306030339,208592001095966291,292174061821101534,9286440986716687230,16335982281435033824,2184251407385625857,1649800705848053331,361745939855054080,4613005776852486666,16546477042797130804,712783581449290880,373237902244859972,364232124641707150,3315494149573051662,3834029160418057733,16526815400967428576,17316343866630082097,3841663678088756269,16146827454992199694,3873904182772519249,6030572639176708366,1032260502076862944,17306194125044142931,5767710002597867037,5621025992662145822,8948079351482417363,17366034292083278816,16184861672662405933,6534544946719077297,363472919853359583,16149364970551837086,16165354559048900690,16165072927049573682,16163665631884619254,1513221629615857680,16155502669461326673,3310392308255174128,796578731911807180,7927394032907694304,2158878145469334239,5815573552301995413,12952655718843811083,3314934090683847392,16509652959735393793,1009103189200412161,6773781080978820609,16155502708061680097,16160041740347911664,5489310565711872176,5899537409290290144,13807479053880284234,361707827494536521,18261634777632773,4972067468611965156,289459986873140526,723396209180672020,12985025703205688350,951631842149797443,9079488708229329376,724528078539255812,16455594487811422990,6511723339161673297,4013081428840538,16501282514697191492,5765027898414130481,11551821280770387969,15196575694149517488,5353183828267175517,485]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 166 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w18,w1,w0,w2,w4,w3,w5],[w54,w1,w0,w2,w4,w3,w5],[w7,w1,w0,w2,w4,w3,w5],[w34,w1,w0,w2,w4,w3,w5],[w37,w1,w0,w2,w4,w3,w5],[w8,w1,w0,w2,w4,w3,w5],[w1,w10,w0,w2,w4,w3,w5],[w1,w0,w2,w94,w4,w3,w5],[w38,w1,w0,w2,w4,w3,w5],[w35,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w14,w3,w5],[w58,w1,w0,w2,w4,w3,w5],[w1,w51,w0,w2,w4,w3,w5],[w86,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w4,w81,w3,w5],[w66,w1,w0,w2,w4,w3,w5],[w1,w0,w6,w2,w4,w3,w5],[w91,w1,w0,w2,w4,w3,w5],[w1,w0,w2,w13,w3,w5],[w9,w1,w0,w2,w4,w3,w5],[w9,w1,w0,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 166) (nx := stop_x_8) (decHints stop_P 1649 [1084937663190382459,1040348068741844598,1041124156360419147,13190883308931102588,12482324028932912615,17518174832474984209,1043443638146568066,17892694363935281131,4260382711530714004,5470548827154853903,16964263186906872863,8626499381467311469,16969202668049784443,3459867868234743479,17518560224452201039,3345390381376221409,11523600903407384955,16696846089450375157,4264806563276190512,17634324525765056499,3331956188755959780,3349342111871695740,3557730481525473103,11500957472464960815,11470501070538662871,5040534969201850779,16416532380096263067,8136166115190216626,12747776953699995259,8939249498854461076,3596541631135297147,2199550525266195268,6864405255377122025,3978846137179452471,4123392007810522894,16378200134131967923,12929407040191608768,16399281006773140199,2175303507048932336,4878589465123042111,13236892612258558691,12463132385857894324,9797963824424769807,4548453514132377433,16993625658383984563,17650424663043177552,3421536417972199035,9208158175868458992,4591405658474957626,3597199507625823029,13534369339246070603,8626491118010135012,5215146716651609886,16683514367345496111,16706660680148168946,14263154329433149233,16687938614645747943,4540183992383011835,2053440810166227352,17404239646900069364,11339833616775215227,13184709152132360571,1051442590534823756,9794061140287265551,1050480640535881607,1051521146233462367,8207843633709074840,8732054713940802318,17358925814154818574,8970078081100408807,16073703251255398887,3357969619605163040,9359878548168286047,17851907947254246174,16069759256514146065,12785696475816310801,17906998119002715324,13742603081713651632,1365716869554724734,8613995965027502876,16969201965499774873,17962968513650949815,4626028703495534881,10020422277335892720,3463043004866489143,16968212573033043443,3725387547836889887,3330257408352351035,16950268885505638071,5003295723530325827,12987328609860910777,4265950853673007939,13055784633826489967,13275455009697547454,12747190511441339326,5696623888000028279,4103033570085549936,3629653325671280871,3725386399386381876,3765869603514169319,12948767794987615375,8278657606920125235,6765237767920646926,13101603937976700991,8489583667361739236,8678170884102322494,7561841872813388558,1098443692332253671,14337895057958309489,1221571376583745099,16968183577208310558,1256481267687944571,3593612931410009785,15100201107640811191,8788752594401812156,5439504526091902845,9131025698987625758,16048378772894480363,5443708494977682812,923463591042927902,2175776488322702923,1051513079528549625,9476454272053262715,16823551831874674323,16717941299960674672,16087777306808498577,16123764048687020849,16825704717448289585,12932995829079775616,1024358285975162439,9287630856148435177,11043674705365283044,11237417799233254451,8013103620297044867,16803919442559483658,17596763949470356529,913531107339879304,12739609140652984911,7491650853529398007,11092581438367309615,4751517639315289268,17672651857127022072,4540175359667561501,5256421229261617560,16480995353118762164,11022913991216067392,9359640594803278255,17981062299148437832,5429921355908905025,2182983863197453124,12652747356728963305,13372047748461170327,3521745605256285844,2203209758563874042,16831070141837259236,5439945826036817473,16479203523075604969,16376009583819477233,14407924726125769906,12818567506380926788,13021132429661057507,12919485150486870852,5900825950388173619,1026556015652833455,12705181598363004679,3423549047159271652,951300983120408632,3725404006490810867,8015065040331993915,16407146377946657718,12936858979760618289,12913011193551733939,1025471284444967860,940578260904895411,17605097837596660191,18063785401953410984,13020949659988759837,5696456441153443571,16478907839797653724,14121950582792049585,18261880015308390271,15491660592926374870,1985339]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 21 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w1,w0,w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 21) (nx := stop_x_9) (decHints stop_P 52 [17849787855614227983,2268567330307930992,15544112231036008378,16208472114172248314,9580481006721367823,69822926581341820,1089445121892858655,14578101347800564208,1511]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18068441709235385267
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [13, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [15, 14]⟩, ⟨.not, [11]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 7) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127693__k13

theorem PEqualNP.Outside.V_meta_127693__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18068441709235385267 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18068441709235385267 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127693__k13.upper, PEqualNP.Outside.V_meta_127693__k13.lower⟩
