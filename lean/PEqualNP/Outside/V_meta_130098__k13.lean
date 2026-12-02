import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_130098__k13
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
def WT : Nat := 0xffffffffbbaaffaaffffffff88aa00aaffffffff50500000ffffffff3322ffaaffffffff2200aa00ffffffff0f00ff00ffffffff00f000f0ffffffff0000aaaaffffffaa55555500ffffff00ffffffaaffffff00ff55ff00ffffff0055555500fffff8f8fffff8f8ffffaaaa00000000ffff7070ffff7070ffff4444ffff4444ffff0050ffff0050ffff0000ffffffaaffff0000ffffaa00ffff00005f5f0000ffff000055ff0000ffff00005555aaaaffff000055000000ffff000050500000ffff000000550000fffaf0fafffaf0fafff0f5f0fff0f5f0fff000f0fff0a0f0fff00000fff0a0a0ffccffccffccffccffaaffaaff00ffaaffaaff0affaaff0affaaaaaa00000000ffaa0faaffaa0faaffaa0aaaffaa0aaaffa0ff00ffa0ff00ffa00000ffa00000ff77ff00ff77ff00ff5f0000ff5f0000ff55aa00ff55aa00ff50ff00ff50ff00ff44ff44ff44ff44ff330000ff330000ff0a0a0aff0a0a0aff00ffeeff00ffeeff00ffa0ff00ffa0ff00ff50ff00ff50ff00ff00ffffffaaff00ff00ffffff00ff00ff0050005000ff00ff0000005500ff00fcfcff00fcfcff00f0f0ff00f0f0ff00af00ff00af00ff00aaaaff00aaaaff005f00ff005f00ff005000ff005000ff003030ff003030ff003000ff003000ff000c00ff000c00ff000300ff000300ff0000f0ff0000f0ff000000ffaa00aaff000000ffa0a0a0ff000000ff00a000ff00000055000000fcfffcfcfcfffcfcfcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfc5454fcfc5454fcf0fcfcfcf0fcfcfcccfcfcfcccfcfcfc00fcfcfc00fcfcfbaa08aafbaa08aafafaaafafafaaafafafaaaaa00000000faf0faf0faf0faf0faaaf000faaaf000faaaaaaafaaaaaaaf8fa00aaf8fa00aaf8f88888f8f88888f8ccf8ccf8ccf8ccf888f888f888f888f5faf5faf5faf5faf5f0a0f0f5f0a0f0f555f000f555f000f4f4f4f4f4f4f4f4f3a2f3a2f3a2f3a2f0ff0000f0ff0000f0fc00ccf0fc00ccf0faf0aaf0faf0aaf0fa0000f0fa0000f0f0f0f07050f050f0f0f000f0f0f0a0f0f0f000f050f000f0f000f0f0f0a0f0f0f00000f0f0f0a0f0f00000f0f0a0f0f0f00000f0f0a000f0f0000050500000f0c0f0f0f0c0f0f0f0aaf0aaf0aaf0aaf0aa00aaf0aa00aaf050f0f0f050f0f0f000f00050005000eeeeaaaaeeeeaaaaeecceecceecceecceeaaeeeeeeaaeeeedd55dd00dd55dd00dcdcdcdcdcdcdcdccfcfc0c0cfcfc0c0cfcf0000cfcf0000cf00cf00cf00cf00ccff80a0ccff80a0ccff4050ccff4050ccff00ff88aa00aaccfe00aaccfe00aaccfcfcfcccfcfcfcccfc0000ccfc0000ccdf0000ccdf0000ccddffeeccddffeeccddffaaccddffaaccdcfcfcccdcfcfcccdc0000ccdc0000ccccf0f0ccccf0f0cccc88cccccc88cccccc4400cccc4400cccc0000ccee00aacccc0000cccc88cccccc0000cccc0088cccc0000cc440000ccc8ccc8ccc8ccc8ccc0ff00ccc0ff00ccaaaaaaccaaaaaacca0cca0cca0cca0cc88ffaacc88ffaacc88ff00cc88ff00cc88cc00cc88cc00cc884400cc884400cc880088cc880088cc880044cc880044cc50cc50cc50cc50cc40ff50cc40ff50cc40cc40cc40cc40cc00ffaacc00ffaacc00eca0cc00eca0cc00dc50cc00dc50cc00cc88cc00cc88cc00cc44cc00cc44cc00cc00cc00eeaacc008800cc008800cc000000cc00aa00c8ccc8ccc8ccc8ccc8cc88ccc8cc88ccc8c0c8c0c8c0c8c0c8aac8aac8aac8aac888c888c888c888c4c4c4c4c4c4c4c4c0f0c0c0c0f0c0c0c0f000f0e0f0a0f0c0e000a0c0e000a0c0d00050c0d00050c0c0ccccc0c0ccccc0c0c8c8c0c0c8c8bbbb0000bbbb0000bbaaffaa11005500bbaaffaa00000000bbaaff00bbaaff00bbaabbaabbaabbaabb00bb00bb00bb00babababababababababa3030baba3030baaafaaabaaafaaab3a0ffa0b3a0ffa0b0b0b0b0b0b0b0b0afafa8a8afafa8a8afaf0000afaf0000af00ff00af00ff00aeeeaeeeaeeeaeeeaaffaa00aaffaa00aaff5500aaff5500aafaaaaaaafaaaaaaafa0afaaafa0afaaafa00f0aafa00f0aabbaaaaaabbaaaaaaaaffff00005050aaaaffff00000000aaaaffaa00000000aaaaff00aaaaff00aaaafafa00005050aaaafaaaaaaafaaaaaaaaaff00000000aaaaaaaaffffaaaaaaaaaaaabbaaffaaaaaaaaaa0a0a0a0aaa00fa00aa00fa00aa000000aa000000a2a2a2a2a2a2a2a2a222a222a222a222a0a0a8a8a0a0a8a8a0a00a0aa0a00a0aa0a00000a0a0000099aa55aa99aa55aa8f8f88888f8f88888c8c8c8c8c8c8c8c8a8a88888a8a888888f888f888f888f888c888c888c888c88888f8f88888f8f88888aaaa8888aaaa77777070777770707755ff007755ff0073007300730073005f505f005f505f005f0a5f0a5f0a5f0a5f00ff005f00ff0055ff550055ff550055ff00aa55ff00aa55f500f055f500f0555555551100550055555500ffffffaa5555505055555050555550005555500055550050555500505500f5005500f50055005550550055505454fcfc5454fcfc50ff505050ff505050f0f0f050f0f0f050005000faaafaaa4c4c4c4c4c4c4c4c4c44cc444c44cc4445454444454544444444cccc4444cccc44004400440044003f3f30303f3f30303f3f00003f3f00003f2a3f2a3f2a3f2a3f1f00003f1f00003f003f003f003f00372237223722372233ff105033ff105033ff0000bbffaaaa33ff000033ffaaaa33ff000033ff22aa33ff000033ff20a033aaaaaa33aaaaaa337f0000337f00003377ffaa3377ffaa33730050337300503333ff00333355003333cccc3333cccc33333c3c33333c3c333333003333330033303300333033003322ff003322ff003322aaaa3322aaaa33223300332233003322002233220022332033203320332033113300331133003310ff503310ff503300ff00ffffff003300ff003320ffa03300ff00330055003300ff0011005500322232223222322230ff303030ff303030f00000b0f0a0a030333030303330303030fcfc3030fcfc3030baba3030baba30003030300030302222aaaa2222aaaa2020aaaa2020aaaa11005500bbaaffaa0ff0fff00ff0fff00faaffaa0faaffaa0f0f00000f0f0a0a0f0c0f0c0f0c0f0c0f08ff880f08ff880f050f000f050f000f040f040f040f040f00ff000f0affaa0cff0c0c0cff0c0c0cc00cc00cc00cc00c4c0c4c0c4c0c4c0afa0aaa0afa0aaa0a0f0a0a0a0f0a0a0a0a0aaa0a0a0aaa0a00aa000a00aa00084c084c084c084c0500f5f00500f5f00500f5000500f500040404040404040400ffffaa00ffffaa00fffcfc00fffcfc00ff303000ff303000ff00ff0050005000ff008800ff008800ff005000ff005000ff004400ff004400ff0000a0ffa0a000ff00000055000000fafafa00fafafa00f8f8f800f8f8f800f0f0f0a0f0f0f000f000f00050005000f00000a0f0a0a000cc000000cc000000aaaa0000aaaa0000aa00fa00aa00fa00aa000000aa00000055550000555500005500aa005500aa00550000aaffaaaa0050f0a00050f0a00050f0000050f00000500050aafaaafa00440044004400440033000000330000000c000c000c000c0000ffff000055000000ff00aaaaffaa0000ff00aa00ff000000ff00000055000000f3000000f3000000f0f0aaaafafa0000f0f0a0a0f0f00000f0f0000050500000f0a00000f0a00000f000aaaafaaa00005500aaaaffaa00005050aaaafafa00000000ffffff0000000000fafafaaa00000000bbffaaaa00000000baaafaaa00000000aaaafafa000000008800aaaa0000000033ff22aa0000000000ffff00ffffffffffff0000ffffffff3000f000ffffffff11005500ffffffff0000f000ffffffff00005050ffff00a0ffff00a0fffafffafffafffafffaf0f0fffaf0f0fff0ffa0fff0ffa0fff0ff00fff05f00fff0ff00f5f05500fff0f000fff0f000fff0a0a0fff0a0a0fff00000fff00000ffc0ffc0ffc0ffc0ffaf0000ffaf0000ffaaafaaffaaafaaff88ff88ff88ff88ff555500ff555500ff00ffccff00ffccff00ff00ffa0ffa0ff00ff0055aa55aaff00f000ff00f000ff000000ffaa0000fcf0fcf0fcf0fcf0fafafaaafafafaaafafa0000fafa0000faaa0000faaa0000fa00aa00fa00aa00fa000a00fa000a00f8faf0faf8faf0faf800f800f800f800f7c0f7c0f7c0f7c0f5f0f5a0f5f0f5a0f5000000f5000000f3f3f0f0f3f3f0f0f3f0ff00f3f0ff00f0f0f050f0f0f050f0f05000f0f05000f0f00050f0f00050f0a00000f0a00000eeeecccceeeecccceeee0000eeee0000eeaaeeaacc004400d5c0d5c0d5c0d5c0ccffffccccffffcccceecceecceecceeccdc0050ccdc0050ccccffeeccccffeecccc0000cccc8888ccc0cc00ccc0cc00ccaa0000ccaa0000cc8c0c0ccc8c0c0ccc88fcf8cc88fcf8cc888888cc888888cc80ffa0cc80ffa0cc80cc80cc80cc80cc44cc00cc44cc00cc00cc00cc004400c0ffc0c0c0ffc0c0c0ccc0ccc0ccc0ccc0cc00ccc0cc00ccbbffaaaabbffaaaab0f0a0a0b0f0a0a0aaffaaaa00000000aafaaafa00000000aafa0a0aaafa0a0aaafa0000aafa0000aaaafaaa0000f000aaaaaafaaaaaaafaaaaaaaaa88aa00aaaaaaaaaa2200aa00aaaaaaaa0000aaaaaaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0a000a000a000a0008aaa0aaa8aaa0aaa8800aaaa8800aaaa77550000775500007350ff507350ff5070707070707070705d0c5d0c5d0c5d0c555544445555444455550000ffffaaaa55505550555055505500ffaa5500ffaa5500aa005500aa0055000000ffaaaaaa50f050f050f050f05050f0505050f05050500000fafaaaaa50500000505000003c3c3c3c3c3c3c3c370037003700370033ffaaaa33ffaaaa33ff330033ff330033ff000033ff00aa33ff0000337700003330ff003330ff003330333033303330323232323232323230f0303030f030303030f0f03030f0f022222a2a22222a2a0fff00000fff00000f0f08080f0f08080f0a5f0a0f0a5f0a0f00ff000f005f000c0f0c0c0c0f0c0c0c00cc000c00cc000c000c000c000c000aaa0a0a0aaa0a0a050005000500050000ff00c000ff00c000ff00a000ff00a000ff003000ff003000f0f0f00050f0f000f0000000f0a0a000f0000000f0000000a000a000a000a0000f0f00000f0f000000fafa0000fafa0000f8f80000f8f80000eeee0000eeee0000aa000000aa000000a0a00000a0a000000a0a00000a0a000000aa000000aa00000000afaaffaa0000000088aa00aa000000002200aa00fffffffff000f000ffffffffaa00aa00ffffffffa0a0a0a0ffffffff55000000ffffffff50005000ffffffff00aa00aaffffffff0000ff00ffffffff00005500ffffaaaa55550000ffff0c0cffff0c0cffff0a0affff0a0afff0a0f0fff0a0f0ffa0a0a0ffa0a0a0ff500000ff500000ff0c0c0cff0c0c0cff0aff0aff0aff0aff00fffcff00fffcff00ff00ffaaff00ff00ff00ff00ffaafaaafaaa00000000f5005500f5005500f3000000f3000000f0fff0f0f0fff0f0f0a0a0a0f0a0a0a0f000f000faaafaaaecececececececece0f0a0f0e0f0a0f0cececececececececcccffccccccffcccccceeeecccceeeecccc4444cccc4444cccc0044cccc0044cc550000cc550000cc00cc00cc88cc88cc00aa00cc00aa00afaaafaaafaaafaaaeaeaeaeaeaeaeaeaaffaaff00000000aaaaeeeeaaaaeeeeaaaaaaaaffaaffaaa0aa00aaa0aa00aaa0a0aaaaa0a0aaaa55555555550055005050a0a05050a0a033ff20a033ff20a033550000335500003333550033335500332200003322000033005500330055000ff00ff00ff00ff00f0ff0f00f0ff0f008aa08aa08aa08aa050055000500550000fff0f000fff0f000ff00ff00aa00aa0055ff000055ff000000ffff0000ff000000ff500000ff50000030300000303000000c0c00000c0c0000000000aaaaaaffffffff00550000ffff0000ffffa0a0fff0fff0f5f0f5f0ffaa0f0affaa0f0aff00ff005500ff00fafaf0f0fafaf0f0f3f30000f3f30000f0f0f0f05050f0f0f0f00000fafaaaaaf000f000f0a0f0a0eeaaeeaaeeaaeeaaeeaaaaaacc000000e0e0e0e0e0e0e0e0ccccfcfcccccfcfcccccc0c0ccccc0c0cccc0c0ccccc0c0cccaa00aaccaa00aacc0000cccc0000ccaa550000aa550000a0ffa0a0a0ffa0a0a0f0f0f0a0f0f0f0a0f00000a0f0000088aa888888aa888855ff000055ff00003320ffa03320ffa03300ff00bbaaffaa3300ff003322ffaa303032323030323222aa22aa22aa22aa2200aa002200aa0000ff0000aaffaaaa00faf0fa00faf0fa00f0a0a000f0a0a000f000f0aafaaafa00f000f000f0a0f0000000003300ff00ff0f0000ff0f0000ff0affaaff0affaaff000000ff00aa00faf0aa00faf0aa00f5a0f5a0f5a0f5a0f0f0c0c0f0f0c0c0ccdd0000ccdd0000cc0c0c0ccc0c0c0ccc00eeaacc00eeaabbbbaaaabbbbaaaa7050f0507050f050330077003300770008cc08cc08cc08cc00ff000000ffaaaa00ff000000ff00aa0050f0500050f0500000505000005050000000f0000000f000000000aaaa0000ffffffffffaaffaaffffffff3300ff00ffffffff00500050fffffcfcfffffcfcffff8888ffff8888ffff0000ff550000fff05f00fff05f00ff00ff00ff005500ff00ff005f005f00ff00a000ff00a000ff000000ffaaaaaafcfc0000fcfc0000fafa0aaafafa0aaaf0fcf0fcf0fcf0fcf0f0fcfcf0f0fcfcf0f0a000f0f0a000f0f05050f0f05050f0f03030f0f03030cccc0088cccc0088c0f000f0c0f000f0aaeeaaeeaaeeaaeeaaaaaaaa00aa00aaaa00aaaaaa00aaaaa0a0f0f0a0a0f0f0a050a050a050a050770077007700770055000000550000005454545454545454500050005000500033aaffaa33aaffaa33aa33aa33aa33aa33223322332233223000f0003000f0002a2a2a2a2a2a2a2a11005500110055000f005f000f005f000050a0f00050a0f00000ff000000ffaa00000000ffffffaaffffaa00ffffaa00ffff5050ffff5050ffff3030ffff3030ff00fff0ff00fff0f8f8f8f8f8f8f8f8f500f500f500f500f0f0fafaf0f0fafaf0f0f0f0f050f050f0f0a0f0f0f0a0f0eaeaeaeaeaeaeaeaddccddccddccddccccffccccccffccccccaaccaaccaaccaacc880000cc880000cc0ccc0ccc0ccc0ccc004400cc004400c0c0f0f0c0c0f0f0aaaaaaaaaa00aa00aa0aaa0aaa0aaa0a5f5f00005f5f000033333030333330300f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0a0f0a0f0a0f0a00fa00fa00fa00fa00000000bbaaffaafffaffaafffaffaaff0cff0cff0cff0cf000f0f0f000f0f0cfcfcccccfcfccccaaaafafaaaaafafa5555ff005555ff0000ff00cc00ff00cc00ff0000aaff00000000f0000000f000000055000000550000000000aaffaaaafffff000fffff000ffffc0c0ffffc0c0ffff000055550000f0000000f0000000ccfc00f0ccfc00f0af00af00af00af00222222222222222200f0f00000f0f00000000000aa00aa00fa00fa00fa00fa00afaaffaaafaaffaaaaaa0a0aaaaa0a0a33ffff0033ffff0033000000330000000f0f0a0a0f0f0a0a000000000000aaaaffff0000ffff00aaf050f000f050f000cc440000cc440000aa00ff00aa00ff0033ff22aa33ff22aa0ccc0ccc0ccc0ccc00fa00aa00fa00aa00000000faaafaaa00000000aafaaafaffffffff55555500ffaa5500ffaa5500cc00fcf0cc00fcf033ff00aa33ff00aa00ffaaaa00ffaaaa00000000ffff000000000000ff00ff00ffffff00ffff5500f0f0f0f050505050f0f0f0a0f0f0f0a0ccc0ccc0ccc0ccc0bbaaffaabbaaffaaa0f0a0a0a0f0a0a00a0aaaaa0a0aaaaa00000000a0a0a0a00000000000aa00aafbaafbaafbaafbaaeeeeeeeeeeeeeeeeccee00aaccee00aacc00cccccc00ccccaaaa8888aaaa888888aa00aa88aa00aa0055ffaa0055ffaa0000cccc0000cccc00000000fafaaaaafff0fff0fff0fff0ffaaffaa55005500f0f000f0f0f000f0cccccc00cccccc0000f000f0a0f0a0f000000000ffaaaaaa00000000f0f0f0f000000000aaaaffaaffffffaaffffffaaf300f300f300f3005555aaaa5555aaaa0aaa0aaa0aaa0aaa00f0a0f000f0a0f000aaffaa00aaffaaffaaffaa00000000ff00ffaaff00ffaacccc8888cccc8888cccc00cccccc00ccaaaa00aaaaaa00aa0f0f00000f0f000000cc00cc00cc00cc00550000005500000050005000500050aaaaffaaaaaaffaaa8a8a8a8a8a8a8a8ffffffffaaaaaaaaffff00f0ffff00f0ffff0000ffffaaaaff55ff00ff55ff00cc44cc44cc44cc4400ff00f000ff00f0f0fa00aaf0fa00aaf0f00000f0f0a0a055505500555055000f0affaa0f0affaa0a0a0a0a0a0a0a0affffa0a0ffffa0a0ff50ff50ff50ff50ff000f00ff000f00f0a0f0a0f0a0f0a0aaaaaa00aaaaaa00fff0f0f0fff0f0f0ffaaff00ffaaff005500ff005500ff00ffffffff50505050fafafafafafafafaf5f05500f5f05500aaffaaaaaaffaaaa0000fcfc0000fcfcffffffff55550000c8c8c8c8c8c8c8c8ccff0000ccff000088cc88cc88cc88cc88888888888888884444444444444444ffa0ffa0ffa0ffa0ff00aa00ff00aa00fcfcfcfcfcfcfcfc00aaaaaa00aaaaaa5f005f005f005f0000000000ffffaaaa3377000033770000ffffffffff00ff00ffffccccffffccccff00ff00ffaaffaaff00ff005500550055005500ffaaffaa5050f0f05050f0f0ff005500ff00550000ff00aa00ff00aafaaafaaafaaafaaaf0faf0faf0faf0faaaff0000aaff0000aafaaafaaafaaafa0f000f000f000f00fafaaaaafafaaaaaf5f0f5f0f5f0f5f0ffaa00aaffaa00aac0c0c0c0c0c0c0c0ffaaaaaaffaaaaaafff0ff00fff0ff000000ffaa0000ffaaffff5500ffff5500303030303030303033003300330033000000aaaa0000aaaacc88cc88cc88cc880c0c0c0c0c0c0c0cfffff0f0fffff0f000ffff0000ffff000050f0f00050f0f0cc00ff00cc00ff00aaaa0000aaaa00003322ffaa3322ffaa5050505050505050ffaa0000ffaa00005555550055555500f050f050f050f050ff550000ff5500005555000055550000ffffffff55005500ffffff00ffffff0055aa55aa55aa55aa00f000f000f000f0a0a0a0a0a0a0a0a00f00ff000f00ff00cc000000cc000000ffff00aaffff00aa3333000033330000ffffaaaaffffaaaaaa00aa00aa00aa00f0f0f000f0f0f000f0f0a0a0f0f0a0a0a0f0a0f0a0f0a0f0f000f000f000f00000f0f0f000f0f0f00000ff000000ff0033ff000033ff000000000000ffaaffaa00aa00aa00aa00aa0000f0f00000f0f000ff000000ff0000aaaaaaaa000000005500550055005500f0f00000f0f000003300ff003300ff00ff000000ff000000cc00cc00cc00cc00cccc0000cccc0000ffaaffaaffaaffaa00000000aaaaaaaaffffffff00000000ccccccccccccccccffff0000ffff0000f0f0f0f0f0f0f0f0ff00ff00ff00ff00aaaaaaaaaaaaaaaa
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
def s0_d_1 := dS 12 [0xd0d9a230d7c2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 22 [0x9a023027c3d0d4234230d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 4 [0x10dd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x423]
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
def s1_d_1 := dS 11 [0xe7d2205a2f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 21 [0xda02302b23ac023083d23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (dH s1_P 0 4 [0xdddd]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2170205185142300190
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16]
def s2_QM : List Nat := [1,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_1 := dS 5 [0x83d22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := by decide +kernel
def s2_d_2 := dS 28 [0xac023c5d42383d22483d23083d23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (dH s2_P 0 2 [0xd]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 5 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 5) (nx := s2_x_2) (dH s2_P 0 5 [0xddddd]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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
def s3_P : List (List Nat) := []
def s3_d_1 := dS 11 [0x6e2f2249dd2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 22 [0x2a42389423c5d423483d23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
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
def s4_d_2 := dS 4 [0x423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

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
def s5_d_1 := dS 12 [0xe82f4206b2f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 21 [0x9a04302b43d0d04389043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (dH s5_P 0 2 [0xdd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (dH s5_P 0 4 [0xdddd]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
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
def s6_d_2 := dS 4 [0x423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 13744632839234567870
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,128]
def s7_QM : List Nat := [1,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 6 2 4 1365 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1]]
def s7_d_1 := dS 12 [0xac30d22a83d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := by decide +kernel
def s7_d_2 := dS 22 [0x2a0430430d3ac023083d23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (dH s7_P 0 4 [0x1dd]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := by decide +kernel
def s7_d_3 := dS 4 [0x423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (dH s7_P 0 4 [0xdddd]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12948046500200494
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 0 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 30962719891783790
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64]
def s9_QM : List Nat := [1,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 1 [0x8e]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 166072770328658510
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(71777214294589695,3,[1,0,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,64,512]
def s10_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_3 := dS 14 [0xc1d0424d0d0414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 2 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (dH s10_P 2 4 [0xd0d1]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 241509215155913562
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[3,0,2],false),(6148914691236517205,4,[2,1,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,3,[0,3,1],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,2)]),(0,[(1,0,1)]),(2,[(1,1,2)]),(2,[(1,0,2),(1,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,64,256,512]
def s11_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,0,5,2,4,3,6,7,8,9]]
def s11_d_3 := dS 20 [0xffd42146b427442703d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 8 3 [0x227]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 3 = s11_d_3.length := by decide +kernel
def s11_d_4 := dS 20 [0x6b04215042103d542174]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 3) (nx := s11_x_3) (dH s11_P 8 19 [0x9310d316800dd4242e24]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := by decide +kernel
def s11_d_5 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (dH s11_P 8 14 [0xd5d534e11e30e0d7e0]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 552262331160725418
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,128,256,512,1024]
def s12_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x6e]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 570277004552308714
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false),(6148914691236517205,4,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(3689348814741910323,3,[0,3,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(1,[(0,0,2)]),(0,[(0,1,2)]),(1,[(2,0,1)]),(0,[(0,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,128,256,512,1024]
def s13_QM : List Nat := [1,4,16,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 9 9 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,2,1,0,4,22,40,5,12,13,14,16,19,21,6,7],[8,10,11,17,31]]
def s13_d_3 := dS 56 [0x6b0f3d144293d14cc2174f6d6b0446b0ec144295d74ec21741ee0414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 9 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 8 = s13_d_3.length := by decide +kernel
def s13_d_4 := dS 269 [0xffd42156b04103d524e02103d50f3d2140f3d2103d515e042150421ad150a9d4215042d8e1504bdd2159a6b041504272d150421c6d50efd42150424b15cc021458cc0215580d7d21507d04215584217553e04215f6d042150421f9e504295d156b0430d1514e0230d150ec2140ec230d154230d175ac421750aa2f42150421a23f5042df2f15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 8) (nx := s13_x_3) (dH s13_P 9 50 [0x1a001a6ad100102d15a0a0a100d0192108a3d820d4a0777a0013dd11d30]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 33 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 65 [0x6b04215042103d5c1d0421501842159a04215580421504217504230d15ac04215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 33) (nx := s13_x_4) (dH s13_P 9 172 [0x3363aa339a0e36011023ad23363d0e31d101dd0d22a211e01101130d0e020d0e00e101130d1e0102d2d30111e01d0d010e020d0e250e233ad3d0d0e1d02522d32a3101052d1e2982ddddd3221d101dd0442d0e30e24410012d1100d0d030d0e011]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 9 = s13_d_5.length := by decide +kernel
def s13_d_6 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 9) (nx := s13_x_5) (dH s13_P 9 24 [0xd3d31d1d1d13d2d232d2d112]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 646276407923050744
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,32,64,128,2048]
def s14_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0x0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 859637695904615406
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(6148914691236517205,4,[1,2,3],false),(3689348814741910323,3,[0,3,2],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(3,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,8,9,11],[0,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,256,512,2048]
def s15_QM : List Nat := [1,16,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,0,2,3]]
def s15_d_3 := dS 15 [0xba2f42144ee0414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 4 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := by decide +kernel
def s15_d_4 := dS 22 [0x6b0414ca042150421633f5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (dH s15_P 4 8 [0x33110dd1]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := by decide +kernel
def s15_d_5 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (dH s15_P 4 11 [0xd2e1d2d21e1be0]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 2012576792965946350
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s16_B s6_B s6_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[3,0,2],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,3,[2,1,0],true)]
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
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(2,[(1,0,1)]),(0,[(3,0,2)]),(0,[(3,0,2),(1,0,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,256,512,2048,4096]
def s16_QM : List Nat := [1,16,1024,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 8 8 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,0,5,4,2,3,6,7,8,9]]
def s16_d_3 := dS 24 [0x9e2f2145883d2142983d214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 8 3 [0x722]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 3 = s16_d_3.length := by decide +kernel
def s16_d_4 := dS 21 [0x58042152904215083d214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 3) (nx := s16_x_3) (dH s16_P 8 21 [0x69128210d2323dd0e23300]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 3 = s16_d_4.length := by decide +kernel
def s16_d_5 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (dH s16_P 8 18 [0x42e15e0d55d441e10e0d00]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 3237011625050123500
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s17_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 1 [0x6e]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 13762084554082664188
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,15],[0,1,8,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s18_QM : List Nat := [1,2,256,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 15 12 4 16 18764998447377 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2]]
def s18_d_3 := dS 37 [0x43e2f249a2f421404272d4efd421402b7c14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 2 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 5 = s18_d_3.length := by decide +kernel
def s18_d_4 := dS 28 [0xda042159a042150427c1502b4215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 5) (nx := s18_x_3) (dH s18_P 2 10 [0xd10dd10d2d]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 4 = s18_d_4.length := by decide +kernel
def s18_d_5 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 4) (nx := s18_x_4) (dH s18_P 2 8 [0x5e1dddd1be]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 16918593107414149834
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s19_QM : List Nat := [1,4,16,32,256,1024,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 17220338886723170042
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s20_QM : List Nat := [1,4,256,4096]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 15 12 4 16 18764998447377 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 := dS 5 [0x4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 0 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 8787537449400376
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,7,[4,0,1,2],false) := mkSlice (w := 0) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (6148914691236517205,5,[2,4,1,3],false) := mkSlice (w := 0) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (1095216660735,4,[0,2,1],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (280375465148160,4,[0,2,1],false) := mkSlice (w := 8) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (14355442858917939,4,[2,4,0],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (47851476196393130,4,[4,1,2],false) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (23925738098196565,3,[4,2,1],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_12 : SliceProp true s21_R s21_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,7,[4,0,1,2],false),(12297829382473034410,6,[1,3,2,4],false),(6148914691236517205,5,[2,4,1,3],false),(1095216660735,4,[0,2,1],false),(280375465148160,4,[0,2,1],false),(14355442858917939,4,[2,4,0],false),(47851476196393130,4,[4,1,2],false),(2459565876494606882,4,[2,3,4],false),(12249977906276641280,4,[1,2,4],false),(23925738098196565,3,[4,2,1],false),(723401728380766730,3,[1,4,3],false),(868082074056920076,3,[0,4,3],false),(1229782938247303441,3,[2,4,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_12
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(3,0,1)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(1,[(1,0,3)]),(0,[(1,0,2)]),(0,[(3,0,3)]),(1,[(1,2,3)]),(0,[(1,0,3)]),(1,[(3,2,3)]),(2,[(2,0,2)]),(2,[(2,1,3)]),(0,[(2,1,2),(3,2,3)]),(7,[(3,1,2)]),(0,[(3,0,1),(1,0,3)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(3,2,3),(1,2,3)]),(0,[(3,2,3),(1,0,2)]),(0,[(1,0,2),(0,1,4)]),(3,[(0,0,2)]),(0,[(1,0,2),(3,1,4)]),(0,[(1,0,2),(1,0,3)]),(1,[(1,0,3),(1,2,3)]),(1,[(3,2,3),(1,0,3)]),(1,[(3,1,3),(1,0,3)]),(1,[(1,0,3),(3,1,4)]),(0,[(1,0,3),(1,2,4)]),(0,[(1,0,3),(3,2,4)]),(0,[(3,0,3),(1,0,3)]),(0,[(3,0,3),(1,1,4)]),(3,[(1,0,1)]),(0,[(3,0,3),(2,1,4)]),(3,[(2,0,1)]),(0,[(1,0,2),(1,0,1)]),(5,[(0,0,2)]),(5,[(0,1,2)]),(4,[(0,0,2)]),(5,[(2,1,2)]),(4,[(2,0,1)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,11,12,13,16,17,18,19,20],[0,1,2,6,7,8,9,10,14,15,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,2048,4096,8192,65536,131072,262144,524288,1048576]
def s21_QM : List Nat := [1,2,4,64,128,256,512,1024,16384,32768,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 55 55 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[7,3,11,2,5,8,4,10,26,28,1,12,22,21,47,19],[6,24,34,0,17,18,30,25,20,23,77,9,35,36,42,169],[40,43,60,73,144,13,14,15,16,37,41,61,62,64,67,75],[110,113,128,139,147,224,29,45,48,55,59,63,66,76,85,94],[95,105,106,117,160,168,171,245,33,38,44,51,57,58,65,68],[69,70,71,72,74,78,80,81,83,84,86,87,93,96,97,98],[107,108,111,119,120,121,122,123,124,130,131,132,133,134,138,140],[142,143,155,157,161,175,177,178,179,180,182,192,193,201,208,223],[225,27,31,32,39,46,49,50,52,53,54,56,79,82,88,89],[90,91,92,100,101,102,104,109,112,114,115,116,118,125,127,129],[135,136,137,141,145,149,153,154,156,158,159,162,166,170,173,174],[183,184,185,186,187,188,189,190,191,194,195,197,199,202,203,204],[205,206,207,211,212,213,215,216,218,219,220,221,222,227,228,229],[230,232,238]]
def s21_d_4 := dS 412 [0xded75d4235ded96d423575d42288a521dc5e4235ffe0213521de3e42350fdb82f421504cbd288a553d42288a57893eda03578dafcd2357817dda03517dda0283578da53d235da53d22835042a13f352de0423500d3de0425042023f3500d78042500d21d042500d78da02500d7839d4257839d423ad54a2f4213521d81d423500d7881d42581d4221e357881d423ad578da81d235da81d2283578fcd2b2357853d2b23500d7802b257894e02357881d2b23521d04216d521dd8d423578acd0235acd022835c3eda0135b2e780425]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 55 2 [0x56b]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 42 = s21_d_4.length := by decide +kernel
def s21_d_5_0 := dS 1520 [0x8042500d780423600d780421600d0421b9600d042283600d042713f3600d04221e3600d780427c60427c21e36780423bad6042283bad6780423ad7c600d04213600dd1d042169fd427c13621d0427c3600d04218a678da027c3600dda021367839d427c3600d39d4213639d423ad1367881d4235d1d81d4213681d42138a67881d427c3600d81d4213681d423ad136da81d21357802bc7d2360a6e4235780a6e4236045e2f213621d02b4236862f0421367802b231c653d2b21357802b27c3600d02b213694e0213581d2b213543e04216d543e042316d67804216d578042316d6d1d042116d6042116d8a678d8d4235d1dd8d42136d8d42138a6ba88780426ba780421c6cee042136042e03f136da04212d360427c12d367804e9d23604e9d2283604e9d138a67804218d3604218d2836880418d1360418d138a6acd02135acd0218d13600b2f218d136780450e2360450e2283608a2f42136172f042136d0d0a6d2136d0d0428e13678042381e604228381e6780470e2360470e228362dd0423533e0423c0d60425ad3c0d6780423c0d6042283c0d6780490e2360490e2283678c5dda0236bc0a6d2136882f042136382f04213637dbc02136182f042136042303f13678dabc02360de0423aad6780423aad6c3e042136d1d0421aad60421aad8a6da0213aad67855e0423604213543f67804238d36b2e04213604213743f6,0x4d9d138a6780420ad3688040ad136040ad138a6c82f420ad1367817d0423617d04228367804cbd23604cbd2283621d0421c8a607dd211c8a6780421c8a617d04138a604cbd138a67835e4231c67853d423553d42138a676d53d42357853d4231c676d53d0423678da063d23678da0c7d23678bee04236780fe04236da9fd4213621dda0423623d78da0236da020ad136dadee0213678da0231c617dda0135da53d21359eeda421368ed78042368ed04228360421358d623e042358d6042913f358d678042358d604228358d623eda0423678fde0423621d9a04236789ada02369ad1dda013678042391e678042b03f3678042113f3600d7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 42) (nx := s21_x_4) (dH s21_P 55 302 [0xb9981a0da0004fe11ffe1455fe48b0ffe422d84ffe1efe3c80e2b4efe8ad20220c28a8a511fe0c0cdd1850efeda0da04fe1efe114dd22dd00dada851cfe1dfe1b56116dd582c25840b10b6a6a85c01fe4bd4b10b10b1bfe0b60b15c1afe17fe1516fe0b58d0e4b0b9b15fed1620003fe1518fed05c4c1d1afe9b8d6a5d4c1ccaca020ddca2017fe15fe4c5dcadddd001d554e40e23018b00fe5512660e13c6b41d11fe5e25a1a1a01fe2c1cdd422d4dfe5e26e4021a0d0e40230d4cc56b6b4cfedada0535513fe4112fe4130ddda0201a1e081b84a0e161b88ca5110284484451fe111a1a0e4d261fc148d155611a1a]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_1 := dS 475 [0x78042c03f367863e42357863e4b6d23678eee0423604b6d2c0e367804e0423678042d03f367893e042367805b2f423678fcd423578fcd4c7d23604c7d2c0e360a6d230d136b62f0a6d2136682f0a6d2136ac0a6d213688ded0423678048dd236048dd228367875d4235887875d423675d4248d35887896d4236042f13f38a68821d0428a688780428a675d42138a67837d0423621d37d042367ed21d042367ed37d0213621d0423bad6c5e42138a621d07dd423607dd213bad6e3e42138a672e21d0423621db5e042360fd042150fd04218a6047d2f218a623d8878042623d08dd213623d37d021367804d9d236]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 42) (nx := s21_x_4) (dH s21_P 90 68 [0xb14a4a0e50b155821fe114420fe14fe50e2b54521a123fe06fe10b4a4a5d4a4a8d1e150fe4ad4b58fe03fe522fe4d1b21a8b57fe5d1ad46ad76160b]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5 : List (List Nat) := (s21_d_5_0 ++ s21_d_5_1)
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append s21_l_5_0 s21_l_5_1)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 195 = s21_d_5.length := by decide +kernel
def s21_d_6 := dS 1284 [0xe042138a70448218a6042f03f1364904218a6077d4213604228e13623d780423623d8804213723d042138a704229e3504d9d21360420ad13676d0423576d04231c67804231c617d04213604cbd2136d1d04211c604211c8a6042131c8a735e42131c653d4213553d42131c653d042131c7f3e042136042013f136aee4213578da04236d1dda042137da042138a723dda02136da02131c6da044e2f21378ed0421360421358d6da0421358d7789a042369ad1d0421379a042138a79ada021360421391e6780427c3600d04213600d0427c13704213bad60423ad7c137d1d0427c1370427c138a7da027c13639d427c13681d4213581d427c13681d0427c1377802b4236d1d02b4213702b42138a702b2131c602b27c136762f04215042116d50421316d604279e35d8d42135ba7804236ba88042137ba042138a7ba042131c7bada042137ba0427c13704212d3504e9d213604218d1360450e2136da4a0421374a0427c137db0421360420ed136a62f021350c7e213504c7e213678d0d04236d0dd1d042137d0d042138a7d0d49042137d0d042131c7d0d0427c1370421381e60470e2136788904236d1d8904213789042138a704213c0d60429c350490e213678c5d04236d1dc5d042137c5d042138a7c5dda0213678bc04236d1dbc04213788bc042137bc042138a7bc04482137dabc0213604213aad655e04213604238d136,0x7804b6d23678042c0e3678063d42367804c7d23601b2f21350a6d213504a6d21369fd4213588780423688d1d0421604248d358804248d36048dd213675d421358875d421368896d4213621d0423521d04238a67804238a68804218a688042138a737d04213637d042138a77ed042138a7042138abad707dd42138a772e042138a7b5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 195) (nx := s21_x_5) (dH s21_P 55 1944 [0x995991e4d4141d4d12128fe1627fe7a02d1a0d4422d16c1626fe2a0022d43e2111e00e62e2d20e05a00d4d4e2d3e2d20e01e103ee003ee1d2e428fe26c21e40dee05d3e4dd3e41212d2d2de001ee609ee0d2e4d2d21e40bee008fe1107fe10e8588512e559fe824fe84856fe0e80e6ad153016206fe0e2a35cccc032a2a771625fe05fe51d031e5a44602da0345bfedada23d30345afed22305ee6d1ad1ade3dd2d0e7a11553e24e7dd0e7a11551dd33dd2020d07a337a7a2e37a7a1e37add0e0115510e21a1a25e3da023012d103d221024e10e71e24e14e233e7de120203e3be10bee005ee11e21e15e32e5a2e37e11e25e11e21e10e22e30e5a3e35851e85181ffe10e9853fe0e86a4e50d30e72a2a7a7a56a6a32a2a7a7a0e7d0e237156a6a32722302031e0773357577171dd3e7277071e30e71e377337dd11a2115512e00e25e385880e58180b10e985c0e86a4e5d855160232a2a51b1b7a7a16335d5151d1dd12a2a1e2020223e305ee61e21e65e32e52e3dd11a2115512e0221e1a00e21e33e1a9b98583e98919898550e44e5023030015421a1a00303d47feda5e72200e22eda0e002fe458584455143c100fe412fe40e5444e512c0d3001d0453002d054d003d0fc011c0e20d0d40da40e708b77003e707005d3e4d1e4d2fc2dd3e0d002e3001e30031e0d41e012d11e47e0d41dd13e473e071e033002e300330e0,0x125b11e4be0d41ab221e4dd1e03cfe3e03cfe5e03d0e05e61e29e501ee6447e210e2525227afe278fe0c2112e64482fe0cfeac81fe142fe0e14113bfe2bfe57dfe5857cfe79fe807fe16b6b442e1dd241fe75fe2e200115511e2111e2003dd227efe2120e0211555e22e71e20e12e24afe22121002e12006c0dfb2212e26622d00e62e20ffe220206161dfbdd12012a7bfe00523e3bd3b6e21e00e28a8a0e0d1e8a2b2b2d20e8a220201e8a74fe0e22afe001ee300d23e8ad8a7e22b08a0e21e5a2d1b033e5a4e10e25e17e0be1be0be10bee03dfe3bfe3afe49c49b02fe10cfe72fe144ba9c855844ddd1d120afe2202d02cfed44222efe22d41e61e021e0d00d0e022d0efed5e2d2da10e211220e61e0202d0e75bdd22d21120e53e2377000e7225d5151d1dd1011e2020220303d44221223afe0e41470fe1ba3e91e41d10afe021a00e2020d420102022d4d22e4220e009fe2200523e4d4ae23e032016efe38fe6bfeac116afe449caa9c429fe4568fe58533fe30fe844d1d1ddddd37fe35fe2234fe62fe2211d0e5d110011221a1a003d2234fe67fe2ffe4d12ab52522121dd3e202022323d22d66fe65fed17a32fe022002d0d41020d1202a31fed49fed2e28c272e0d48fe2d2d2556a5e2caca0d2ecad2d20eca220201eca8c0e261fe0de3dca2d2dcaca21b00d2e21e07030042bfe4429fe411447c5efe44aa3e95dfe,0x5e140fe4d99dd2e51e10dfe10dfe6e1d439fe41e5110dfe1d1e198fe551177fe41e1d4d6e91e10e42e140fed39fed1176fe64fe4e5dd0e50e1d0e400ee10fee005ee11e25e1220fed2d22d7e11e25e13e20223d2219fe05ee13ffe1a36fe1a01ee311bc144fe108fe3e1bc1140cfe97fe496fe895fe0e593fe8fafad22e15e289fe1205ee61e2de50e1221e62114e294fe77550e7dd0e2ab2116611e288fe22e7223d1e4aecec245fe20e4a221a21a1e4a1e2de3d4aec0e24a4a45fe21e4ad4a5e2077ddc4bfe0e2dcdc2a26a6a20e55e23775e63efe71fe69fe2dfe9e501ee646fe1e646fe6691fe90fe8efe8dfe680fe58bfe58afe112e6bc1e1bc1192fe4ac4142fe58583ad2e1d10fe3e66e261d10fe1e166d2ad7b87fe1e216fe025b00e7b4e23002d7b8ffe22022d4d0221643fe035fe61d4b41fe28cfe2add44d7ffe226cd2ad1b2a3771605fed1b1b2a2a60e1dd2e27e13e20e12e2020223237762e100d2e20e1221e10e22e121e10e54e21e737700e7be16e230204fe244fe110e43dfe0e92e1486fe484fe4e9eaea4d160d1a016283fe20ab061d05b022fbfb685fe43febe60bee0d42d]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 134 = s21_d_6.length := by decide +kernel
def s21_d_7 := dS 155 [0x7804235d1d04213688042136042138a6044821364904213623d042136042131c600842136da0421369a0421360427c13602b42136ba0421364a042136d0d04213689042136c5d042136bc042136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 134) (nx := s21_x_6) (dH s21_P 55 842 [0xd7020a0ad7325b3a0bfedd7efad1efa3e1dd10afe111e61dd0d09fed0d6ffe16cfe37fe36fe1166131fe2dfe5ffe08fe2a2a3d2a2a3d123fe2a116612a52fe2a18fe2a14fe2a8b8e1dde13a7e11e21101d8e11e71131011772200fe6e1d4e106e11e25e101bfe021e08e1d0e1d0e1ea11310e00e1d1e411dd10e4119e430fe06ee0ea009a2e4d2e4d0e0d00ee0dd7eead1eea4d28c209fe2d2d12dd11663e10010e40e6442ffe0e207fe00ad003200dd3d006fe01166400b025a005a0002ee17e08e1d0e0d07ee0d0e00a2e0d2eaad2d20eaa22d0d22e42cfe007c20e005fe054fe1eaa2e73c0013fe01dd2dd123eaa2e4ba7c2371e032d2e4d2d29e4d05ee010e0d8e4baae0d2eba12ddd21d5ebad2d20eba0e422022e47caa2d2005cfe0e022fe021febaba040ad003200dd3d003fe021e0d2e4d2d24e4d7e0d00d11e0dd1e09a2e4d2e4aa08ee0d0e00a2e0d1eeb11dd1155110d11550d0d015e32e0a4e34e0a9a9a1e3d51e3d0e3d0e300e3d3e305ee1d0d02e15e32e0a2e38e1d0e3d0e3d01e3dd4e3d1edb6ad7d76a556ad0d06a55070d00a4e32e0a5e31e0a10e3d0e36a6a0e50e31e00e3d3e3d1ecb6ad2d26a552202025501e2330a0a6e32e0a2e310e3d0e39a9a1e3d51e31e00e3d3e3d1ebb4d2d245545e0d2e033005e39e03300330e00e533003300334e0d2e4dddd9e4d3e04e32e01e35e010e0d8e4d0e0d6e0,0x13ffe73fe1138feac133fe63fe2afe27fe125fe5151dfe59b54c501fe0e3ad1d1d1d2e54e13efe9e1ab3e132fe2efe60fe26fe5e17a1cfe7a19fe7a02fe7a2c8e1fa11d01e1dd1e1d31e10a0a1e1d1e3a11d15b0bfe112e3a116dfe211e3a0e27724fe711e3a2e7221cfa5b0bfe3e3ad5d62e1028c2d202d3]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 19 = s21_d_7.length := by decide +kernel
def s21_d_8 := dS 6 [0x42135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 19) (nx := s21_x_7) (dH s21_P 55 33 [0xd2e9adddd1e9adddd1e9adddd0ad0ad1e9a0ad0ad0ad0ad]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 11961767389986602
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s22_B s10_B s10_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,5,[0,3,2,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,8,9,10,11,12,13,14,17,19,21],[0,2,4,6,7,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,32,256,512,1024,2048,4096,8192,16384,131072,524288,2097152]
def s22_QM : List Nat := [1,4,16,64,128,32768,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 := dS 6 [0x42135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 1 1 [0x9e]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 13363988313111162
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (14757395258967641292,6,[0,3,2,4],false) := mkSlice (w := 2) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (18374966859414961920,5,[2,0,1,4],false) := mkSlice (w := 8) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (1095216660735,4,[2,0,1],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (280375465148160,4,[2,0,1],false) := mkSlice (w := 8) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (67555025218437360,3,[1,4,0],true) := mkSlice (w := 4) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s23_B s4_B s4_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,6,[0,4,1,2],false),(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,6,[0,3,2,4],false),(18374966859414961920,5,[2,0,1,4],false),(1095216660735,4,[2,0,1],false),(280375465148160,4,[2,0,1],false),(14355442858917939,4,[0,2,4],false),(1229782938247303441,4,[2,3,4],false),(4919131752989213764,4,[2,3,4],false),(14699973487531969536,4,[0,2,4],false),(67555025218437360,3,[1,4,0],true),(217020518514230019,3,[0,4,3],false),(868082074056920076,3,[0,4,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_12
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(3,0,3)]),(2,[(1,0,3)]),(0,[(1,0,1)]),(1,[(1,1,3)]),(2,[(1,2,3)]),(1,[(3,2,3)]),(7,[(3,1,2)]),(0,[(3,0,3),(1,0,1)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,9,11,12,13,14,16,17,18,19,21],[0,2,7,8,10,15,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,512,2048,4096,8192,16384,65536,131072,262144,524288,2097152]
def s23_QM : List Nat := [1,4,128,256,1024,32768,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 21 21 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[4,7,10,11,8,5,0,2,9,1,18,16,19,3,12,17],[15,6,13,14,20,21,22,24,25]]
def s23_d_4 := dS 18 [0x72f04235c2e780425]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 21 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 65 [0x96d42136672f042136782a042362a42133960421368d67804230d36c2e042136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (dH s23_P 21 25 [0x433142a2a88daa155450ba082a2ad05]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 7 = s23_d_5.length := by decide +kernel
def s23_d_6 := dS 48 [0x780423588042136042138a6042133962a04213604230d136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 7) (nx := s23_x_5) (dH s23_P 21 137 [0x1e02e82e0a1e0ea2aca2a880e0a7a01ee0220e00e4a3220e00e54e3113d120e54e02e21e05a5a3e1a22d2215a1a10e54e06a6a002323442e14410e011e0da19a1e1d8a42e1d1120e103d0e030e3a332e12e422d22d201e21e42e1441e10e32e1]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 6 = s23_d_6.length := by decide +kernel
def s23_d_7 := dS 6 [0x42135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 6) (nx := s23_x_6) (dH s23_P 21 28 [0xd1e600dd01e66e72e901d11e6d1d1771e9]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 54022218920750316
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s24_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (23925738098196565,4,[4,1,2],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (3472328296227680304,3,[0,4,3],false) := mkSlice (w := 4) s24_B s4_B s4_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,6,[0,4,1,2],false),(17361641481138401520,6,[0,1,3,4],false),(6148914691236517205,5,[1,2,3,4],false),(23925738098196565,4,[4,1,2],false),(5787213827046133840,4,[1,3,4],false),(361700864190383365,3,[1,4,3],false),(723401728380766730,3,[1,4,3],false),(2459565876494606882,3,[2,4,3],false),(3472328296227680304,3,[0,4,3],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(1,[(1,1,3)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(1,[(3,1,3)]),(1,[(3,2,3)]),(3,[(0,1,2)]),(3,[(0,0,2)]),(0,[(0,1,2),(1,1,2)]),(1,[(3,1,3),(1,0,4)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,16,17,18,19,20,21,23],[0,1,4,8,9,12,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,64,128,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,8388608]
def s24_QM : List Nat := [1,2,16,256,512,4096,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 20 20 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[7,3,6,15,8,1,4,12,0,13,10,11,14,9,35,28],[2,5,20,24,27,29,33,36,16,17,18,19,21,22,26,30],[32,34,38,40,42,43,49]]
def s24_d_4 := dS 236 [0x7804e04357848e2f2357804fe2f3578b92f423578d3d043578077d435077d42835788bd42358bd42283523d077d1357804d9d3504d9d283578cfd4235cfd42283576d2a423576d894235077d131c58bd2131c5852f0213578040935ece04235a2e780425042723f357804b7e2578049dd3509dd131c5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 20 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 26 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 330 [0x78063d4236bbe78042367804c7d2366ce7804236b1d780423678010d4236784904236077d413549077d413649282f421368bd42135498bd4213623d780423623d490213604229e3504d9d135cfd4213576d0423576d04231c67804231c64902131c67800842360082131c678d904236bb04235780423396040913578ac04236ac02131c60fa2f4213604213443f6780483d236a2e04213604b7e2136049dd135083d2131c6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 26) (nx := s24_x_4) (dH s24_P 20 114 [0xd31d3ad31d0a13d9b318bdddaba22ba47a27a60dd05a0e21b5a14a31ca7d0aa1144dd22dd22dd0e190dd0bd00e134b1dfa0660e2002500d19a3b32bd1d0d1dea08a0e2660e2001d]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 36 = s24_d_5.length := by decide +kernel
def s24_d_6 := dS 73 [0x78042354904213623d042136042131c600842136d904213604213396ac0421360483d2136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 36) (nx := s24_x_5) (dH s24_P 20 208 [0x1e3cbbbda7b1e36b15b13e35a19a1e11e3dddd1dd1d0aab04a02a2a001e0ad2d1e2a274a11d0d0d1d9d0e0991e400701e9d900d44552e410e0d2e0dd3e7d71e1a4a0ad0ca0771a1a01011a1aaa8ad3a00d00a00e3a6e41e0d112e2002e11e24e011d03e1d12e6d224e01e10e200d10d0e60e21e0d0d00e11e22e0d10d0d1e12e6d200d220e0110e23e0]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 9 = s24_d_6.length := by decide +kernel
def s24_d_7 := dS 6 [0x42135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 9) (nx := s24_x_6) (dH s24_P 20 24 [0xd2e85e5dddd1e81e5d1d2e13e5d6ad6a]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 570540887343036394
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (281470681808895,6,[2,0,3,1],false) := mkSlice (w := 0) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (14757395258967641292,6,[2,0,4,3],false) := mkSlice (w := 2) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (16557098929935,4,[3,0,1],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (1085086035472220160,4,[3,0,1],false) := mkSlice (w := 16) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (6148820867675914240,4,[1,3,2],false) := mkSlice (w := 16) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (3689292520605548544,3,[0,3,2],false) := mkSlice (w := 16) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (12249977906276641280,3,[4,1,2],true) := mkSlice (w := 9) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_13 : SliceProp true s25_R s25_T (14699973487531969536,3,[4,0,2],true) := mkSlice (w := 10) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false),(281470681808895,6,[2,0,3,1],false),(14757395258967641292,6,[2,0,4,3],false),(16557098929935,4,[3,0,1],false),(225176545447116,4,[2,0,3],false),(1085086035472220160,4,[3,0,1],false),(4919131752989213764,4,[2,3,4],false),(6148820867675914240,4,[1,3,2],false),(14757170082422194176,4,[0,2,3],false),(3472328296227680304,3,[0,3,4],false),(3689292520605548544,3,[0,3,2],false),(5787213827046133840,3,[1,3,4],false),(12249977906276641280,3,[4,1,2],true),(14699973487531969536,3,[4,0,2],true)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(3,0,1)]),(2,[(1,0,1)]),(0,[(1,0,2)]),(0,[(3,0,3)]),(0,[(1,0,3)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(2,[(0,0,3)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(2,[(3,0,3)]),(3,[(0,1,2)]),(0,[(3,0,1),(1,0,3)]),(6,[(0,0,2)]),(6,[(0,1,2)]),(0,[(1,0,2),(1,0,3)]),(0,[(1,0,2),(0,1,4)]),(2,[(0,0,3),(1,0,1)]),(2,[(1,0,1),(0,2,3)]),(1,[(0,1,2)]),(0,[(3,0,3),(1,0,3)]),(1,[(1,1,2)]),(0,[(1,0,3),(3,2,4)]),(1,[(2,1,2)]),(0,[(3,0,3),(1,1,4)]),(0,[(3,0,3),(2,1,4)]),(1,[(3,1,2)]),(3,[(0,0,2)]),(0,[(2,1,2),(1,3,4)]),(3,[(2,0,2)]),(0,[(2,1,2),(2,3,4)]),(0,[(2,1,2),(3,2,3)]),(0,[(1,2,3),(0,1,4)]),(2,[(3,0,3),(0,2,3)]),(1,[(0,1,2),(1,1,2)]),(7,[(2,0,1)]),(3,[(2,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,6,7,8,9,10,12,13,14,15,17,19,21,22,23,24,25,26],[0,2,4,11,16,18,20,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,64,128,256,512,1024,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,16777216,33554432,67108864]
def s25_QM : List Nat := [1,4,16,2048,65536,262144,1048576,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 52 52 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[12,3,6,9,7,11,4,13,10,5,2,28,8,26,22,15],[23,42,18,1,17,29,31,47,40,19,25,0,16,21,24,36],[41,45,38,44,37,14,20,34,43,59,63,93,128,57,58,60],[75,82,104,32,33,48,61,64,65,66,72,81,83,86,94,97],[112,120,121,132,162,184,185,49,52,53,56,62,68,74,76,77],[84,85,88,91,92,98,100,102,103,106,108,111,113,114,122,123],[126,127,130,135,148,151,178,186,188,30,51,54,67,69,70,73],[78,79,80,87,89,90,95,99,105,109,119,125,129,133,134,136],[137,138,144,145,146,147,153,156,157,158,159,160,164,165,166,170],[171,175,177,180,190,194,204,205,206,207,232,236,27,35,39,46],[50,55,71,96,101,107,110,115,116,118,124,131,139,142,149,152],[154,155,161,163,167,168,172,173,179,181,182,183,187,189,191,192],[195,198,199,200,202,203,208,209,212,214,215,216,217,219,222,223],[230,231,233,234,235,239,240]]
def s25_d_3 := dS 58 [0x4293da0d442a03f144293d813f4cc2a0d744288e74ec2a0d7404858e14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 52 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 7 = s25_d_3.length := by decide +kernel
def s25_d_4 := dS 796 [0x79c62f0215790ab2f2156b7ee0415790f3d215ede1fd01358b2f4213504e2d1ad15d8041ad159a79086e156b04141e5c1d9a790159a0a9d48157904272d5fed42d0e15fedd4d2135884293d15448293d155be4293d1542d0e93d15d4d293d1359a790472d59a44893d154293d191e542fdd93d1579042c6d59a7904c6d583e7902b157902b181545e0448150497e481504e2d4b1579044b157de04481504f5d4b15d8cc02156ccc2281579cc0215cc0f5d21502203f135ccf804815f80d7d48150d7d484b1598cc482156cd049b15d8049b1579049b1504f5d9b15d8031d21579031d215031df5d215d807d04156a07d04159ae0d0415e0d02b4154484b17588cc2175cc482175d8294275a94482158de217357904228d56de042155bd0228155bd0238e155bd217357904231e5f6d042a0d56cd0421504295da0d504288e15f6d7904257904295d5790ec215884295d75448295d7588ec2175ec482175362fec21359a79ac0159aac4817579bc02b15bc2b4817559d02b48150258e1353ee04215ace04215d80438d154268e735]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 7) (nx := s25_x_3) (dH s25_P 52 23 [0x7a7a630fe9b3cd10fed49bd6d2a131fe3add0efe5d]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 88 = s25_d_4.length := by decide +kernel
def s25_d_5_0 := dS 1390 [0xc042281658cc048216ccf802136580d7d48216f80d7d21360d7d24b13698d80421698790421604211d1598d4d02136985844821698cc2135049b2815048f2f9b150429b281604489b1504e89b136031d22815031d48215031de821366a042176d8042176e0d04215e0d0421767904217607d042281607d04211a6dde0217366b042287604ee2f2136d4d0217369a0448176042cf2f13602b448176662f042136584482176424b1736cc21735d82904216792904216d4d290213629422875294482176294e82736a94213509b2f213504c2f2135f72f0421360421823f5d0d7904216d0d4211a76d0d4228176d0d448217642dbd173604228d281604238e28d160448228d165bd021355bd0228d1364228d173604482131e6bce042150bb2f213588f6d0421600d2f21358804295d16f6d04482160448295d167904230d160ec228150ec482156b0ec1350ece813584e0ec2136ece7d21350ec2b8e150ec4228160ec4e813684e04213698ec21354295d735448230d176ec21735ec421736d8ac0421679ac042169aac0228169aac048159aac0e8136ac0272d136ac44821769aac21736d8bc0421679bc04216582f042136bc42ab136042103f136bc02b4815bce7d2135bc4482176bc2b2173659d042281659d044821659d02b2136cc0213559dcc0213604482149e604238d281604268e13604e838d1360ec21354238d1736,0x42d0e72d160448272d16c1d0272d136d4d0272d136fed4272d1364293d1354272d93d1369a044872d169a4293d13604272dfdd16044821c6d69a04481c6d6042fdd1c6d673e04228167902b41502b1848150f3d21356b4e7d13518e7d2135d858042167958042166b58042286d4d580213658018422869a5804481645e0421365802b448160497e213658f8044816c80424b160424b281604484b1504484b13604e84b1365804484b16cc022815cc048215cc0e82136c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 88) (nx := s25_x_4) (dH s25_P 52 621 [0x88126fe08fe3d2a0e9b425fe20b8141fe07fe4dd22e0dddd2dd2a1331a1a6ffe9bd6efed88115d2a2a1d2a1d1637b7b837b7b606fe616fb110e6dd0e63e7a50e33eda2e033990e300e7a0e00e3003efe64120fe1efe6bc44224436321fed03616cfed221cfe3dfe314d911ffed1ffe3d33517fe4d0131bfe17fe88d1dfe00d0d1dfe8805fe02fe338d202d1cfe302fe6d3dfe1bfe3d2a6d13cfe1afe6100fe104fe19fe65b11441e1a199334a505fe01fe0066fed5e044d1c0004fe1c443300fe1d1cd1c44334d322044d3bfe00d3bfe1e84d322018fe10e43afe17c0e439fe03fe2e18bd14d148100e413320081d1365c4110d6634c1117fe02fed3e0dd7c44d0dfe0440770dfe01fe0dfe0e04d1e0331e03300e7a001201e91137fe13fe36feab442ffed4415febaba4414febaba3dd131a1a8d3326c338d26c21dab1d001e900330033d1d003300fc1dd133fe31412fe41ec1dd1632fe448800e3a003a3aac033ad3a1e850c55331e01e300e300e3a00e3a003a3a9c002000e3a3e01e50e00e3a1e033acac9c9c5500556e00e5a23e0dec1d40c3e0dd1e0d02cc61d655c31a0e62e360e25c6d10ffefb040e1d654c333c31e3a5500e3a2e00e3024cd004043c1334d0d23eea20d1d1d04110efe140327ecad40]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 := dS 438 [0x79086e421683e790421679afd04216eed790421679085d42169de7904216d86b0415096e4228166b1fd04136482f0213579042103d60f3d228150f3d482150f3d2189e56b0f3d1351fd041350f3de8135d4dd82f02136d4d01a2f2136ca42ab1361fe42ab1367b2f42ab136c5d42ab136c1dd804216c1d7904216042af2f15c80421ad160421ad2816880a9d42160a9d448216d801842167901842161842ab1368804bdd21604bdd48216042141e59a042141e69a7904159a79042169a6b042816c1d9a022816c1d9a04815c1d9a0e81369a0a9d213604272d2816]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 88) (nx := s25_x_4) (dH s25_P 128 146 [0x71fe22fe6104fed6db120fed66b11d1131900e3a1e03311645fe18800e7a70e037ad7a1e8551eda1e0337a7a01197d00e7a02e7ad0109fe2a2a42fe6111e361d2a1d32c31306fe441e628fe0e142fe6cc0e6d640fe23fe112a2a0e127fe6dfe2a2abc1d062a1d6330e2a1e32c1160bd30fe41140]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := (s25_d_5_0 ++ s25_d_5_1)
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append s25_l_5_0 s25_l_5_1)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 195 = s25_d_5.length := by decide +kernel
def s25_d_6 := dS 1337 [0x37042d8e136c1d018213604bdd21369a04228169a0448159a04482169a6b041369a04e8136c1d9a021369a042fdd1604272d1369a04272d137abe0421360421c6d369a0421c6d3773e0421360efd4213602b448156b02b413602b182136462f042136042179e36d8d421354e7d213504e7d21365804228165804482166b580421375804e8213758018421379a580421375802b4213758f80421370424b136580424b137cc02135cc04213658cc0213658cc042137580d7d21369804228169804482169804e8213798584213604f9135049b1350429b136031d213504211a76042281760448217607d04213607d04217370490d217376b042173704e8217370aa421369a042173702b421737584217362904228162904482162904e8213729421736042703f1366b2a041362a018421370d5d421360421b0d36782f042136d0d0422816d0d0448216d0d42173604228d136042131e3604230d2816042b8e30d1653e042136f6d0421360421f9e3604295d1360448230d166b0430d13604e830d13614e0230d1360ec21350ec230d1360ec42136984230d1364230d17365c04213604219c36d62f02135ac0422816ac0448216ac04e82137ac01821369aac02136ac421736cbe042136962f0421365de042136bc0422816bc044821699bc042137bc04e82137c1dbc02136bc02b2136bc42173659d042136042149e3604238d136,0xd80421579042156b04228166b04482166b042bf2f16096e421360ffd42136996b04136097d4213607b42136042189e03d604228103d604482103d66b04103d3624e02103d360f3d21350f3d2103d360f3d4213615e04213604e8103d36d4d02135d4d04213652d4213542ab135042ab136c1d0422816c1d0448216c1d04e82137c1d0421923f60421ad1360a9d421360184228160184482160184e821]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 195) (nx := s25_x_5) (dH s25_P 52 2796 [0x1339e2442e0d100e1000e1446060004fe039fe0012e011ac4e00e4001e361e318fe33003e5330033001100e40e00e3d330e23e0d05fe031e01100e41e0100e22e72e014400112e01e30021e3d332e04400110e0d69fe0e3004a4a0030002fe2e010e03d3d3133d12e461e31c1e357c3e5337e01afe331e01e31125e53e01133010019fe003fe111e0210e09c1e02a2a00662e0330022003e5ca1e31ecad2ecad3ad300d3a1e8d002e31eca016fe201fe01e53a3a5a5ad0200caca800d3a2e033002e2003e5338d0e3d1e82001e32e8d004e3238fe25a3e23e5a3e055001e2d023e012e55a5a226e0111e0d002ffed0e01000e20e0d0d444e11e27e15e21e40e10e0ae17e21144be10bee244d60015fe6000e64e00e6110ba140e0d6466314fe2e31a1a35fe2e1a31a2e30e60e366466c3220011021003320e30e73e02e32e28d33d633d200fe30e20e50e3d5e51e23e062fed3e7d226e00e200332330e21880e40e03e32e033000e8002e3fb22e0331e0221880e42e00e30ffe20e044d600e63a3a776640e611fe0040e611410fe100e4d64430e6fc334dc40e6cc43c2e32e60e462a2a331d2463a322d131fe12d200330e02e3220e0334e0fb3380e3ad6333a000e20c22d325c4e30ffe30e21e70e4d4e7d727220efe224d4d01e2d2276e41331d2d5e20e72e4110e00e4d30019e24d2e4113300d441e3d0e32e2d2e322d7e2,0x300233dd33d3e3527fe3e546bd10034ffe27fe1eead2eeadea300d2eea75fe226fe0e03321e84c002e320028d331e82002e3770e22e80e24e31e200ead1e0ea880e0d33026fe002e20770064fed1e062a2a0e0d0d0fb20e044d8b01e401e78a8a011002bfe74fe004afe77662ebad8b441a1a4cfe2e58b8b1a1a8a410e52afe0e51e8bd8b4449fe1a1a662e1a48bd20201994bfe44fe48fe4a004d1e5d28e040fe0044be103ee21e13e21e4d2e4d43004bfe0bee24d2e411330012e4d43300d01ee21e4d2e4d4300d0bee20e41e046fe001d5b1e73e022fe0774e447fe00129fe0d5b3e71e024fe0006fe0770e5131dd3e5bd5b44636309fe28fe2caa2c408fe421fe7c5b5b35fedcabd3300e3001131eab11223e32e5abd0e05b4102910045b3d20206a1d0e05b4d02910045b5d207fe02077330e72e80e24e33e281d313200fe5b4d0030281d3123d0010c24e063fed22e0dd70e044ddb0024fe0440e00eaa11404ebaddb441e1a08fe4aa2e50edb4e1a4dbd207fe21e02021e0d400e4d0dd0e022022002e4112e033004e2d339e0330e5992e52337710ce10224e51e90e12e00e51e10e50e121e7d775e5810e31001e51e1d003e32e51e9406fe0e12eba3ffe0041e1d14114eba13d0e10e1a21fe12e1a6bfe31efe0e32b2b4e1a4d4d0e4d111e2d28c200e24d2e411d0e4d3300310e2dd4e28c2e2d1e22e4110e00e4d300,0xe70e0774d688331e62dfe3662e30e61e36348efe3867a30e70b0b4a4a2d0e74433112e73377333e70cfe3e33e5003320e32e00e3222e0dd14412e03313e73e3885ffe0e10e65efe3e6115fe68afe002efe1e1d1d0e6114004d3e65dfe5e658fe509fe51e614fe2e65bfe35afe30e2a0e11e53131d0e131e60e13e589fe384fe31e2a332e565fed30b556633115e300332e50e0b90e1611335cfe4a110e4a116c4a191e711008d33d633d3388fe0e30e20e323e3d31133813110efa330e61e585fe383fe3991e32e57bd2e7b11d337bd33774a4ad1e4a1d0e4a0e9b02d2dd0213fe4a81d34a4a3322dd7b3309b0033001880e40e00e30cfe32e02eeb112e0ebd2020e01035e71e081d4a4a3323deb4a338d0e30b1e5188440e84a1e32e500550e04411e04e24e3d6e62dfe37e14e61157fe1a28fe1a5e6fc33e1910b3000e50e30bfe100e10e94e380e7ad6337a23e3002e30cfe3320e381fe30994e1336e11e0b550021e90e10e04e103e100e11e7d3e7113e044be10bee2997e1d6e11e0227e5ad3115e5a3afe300e102e11e01e20012e2ca021e11e03e12e5aec224459fe0d6b02cfe1e06b0e00e6b11056fe054fe79fe00e61e0d6b4458fe57fe4cfe42c0e4117dfe355fe37afe11e6b53fe30afe0e651fe38a2cd1330b6b440022046bd22017bfe552052fe4ad7732e2d326b403d0d203210d0d0078fe50fe3dd14433113,0x9cfe2e1695fe691fe1e180fe4efe73fe41fe1e137fe6668fe6ade16a1161fe11694fe690fe18dfe8cfe682fe17ffe4dfe72fe70fe123fe3cfe136fe6634fe0e10e6a61fe11d66ddddd90e101d1e1bcbc5ffe159fe29fe002e12e6a009bfe662efe400410e36a0e1335510e34b4b1e32e56a114e3551e93e32e58d330b0e31e80e0b2e30e533202005514410e02e50223003e30110e92e70e097fed170e11e73e10e72e32e077200e102e11e01e102200d30e0111e70e91e02e30e161e398fe331e04e90102e161e79afe0e74e0110e30e16a31d0e161e399fe1e33e55e060fe331e52e102a2a00662e01e30e02e5da331edad2edad7a60fe30096fe7a1e80e72e31eda0e02e50773dada800d7a2e033d330e032331e07733771e80e71e32e80e75e3773377200551e00e5442e02e5223e02e1d013300d771100119901ee17efe76fe43fe25fe2e12e987fe34a2e3d3d384e14a34a3e34a4a30e12e90e4a4e3200244be10fee2990e10e91e11e001ee1d008ffed00d1e1001e90e12e03e120031e11e03e10d012fe88d61e75efe61e02e2a1093fe772e0d63660e35dfe33e6362e31e6d61e34392fe3865cfe322019000b003662e3001e2a3e32e0dd1443311330e4a3306e33e500dd008bfe214412e03311e2eaea0e0330e20e088d6771e67a7a2e6112efe71002cf]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 146 = s25_d_6.length := by decide +kernel
def s25_d_7 := dS 161 [0x42281504482156b04213699042136042103d3604e82136c1d042136018421369a04213602b4213658042136980421360421736290421362a042136d0d04213604230d13689042136ac042136bc042136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 146) (nx := s25_x_6) (dH s25_P 52 959 [0xfe3e1d1d10a124e129fe08fe20fe6afe0e138fe1e1d121d1d0e112fe4a4a4c1e3bd2e3bd6300d6e0a0afe0a0a77fe1e0a1e3b2e03321e0a3c29a9ad3e3b2a2e6132bfe0d3100a0afe0a22dc0d0221ecbd0ecb2a2ad6377d3e0a0afe5e0a48fe0a661e2a2e6132afe3d3130ad0a62a2a244fe77205fe33232fe2e0a0c322d7221efad3efadfad1d313d12e0ad6e0a111efa43fe21ffe2e5fc2e0a9a9ad3efa911ddd3ddd30e20e12211fe3d522996e1d0e1d2e15e0ad0a0e10e0a6e1d0e1d0e11e0a3e109fe23efe21e11e0a10fe211d122d1d0e11eaad2eaadaad00d1eaa200d2d2d1e407fe228c0200202e25eaa0e21d03fe0dd10dddd220a0ad20c08a8c01e4d2e4d4500dde2d6e26c5e29a2e48a2e48a22d11e2dd1e2d2e20a5e25e8a9a9ad2e8ad8a0e21e8ad8add1016fe01dd00d1e8a22dc022d3e7d2d1e48caa0d0221cfe20019fe213fe02ec0e267fe21e4d2e4d4500d03ee2d01ee4aa2210e2dbe2997e1d6e1200d5e11e0120e13e25e1d0e1d3e1d10e20e12b111e4d2e4d4313102ee2d2219e29a2e41b2e4d0e2d0e22bae21e2bd6e2b9a9ad1d3d0d3d02b2b44d1d300d11e244120030ad2211fe322ddd2e31e40d2d002e12210e20e5a2244be103ee22e1be4d0e2d3e1d2e20a5e21ebbd0ebb44d6300d5e2d22d8e2dce21e410e2d0e2d0e2d0e214e21e4d2e4d43d3d2e2d5e2d5e2d8e27e4d0e2d0e210e2d6e2,0xe8a86fe12dfe11d0e9a667cfe654fe2e651fe6147fe25fe23fe1efe0e9a111c18fe134fe66cc5bfe10cfe1d2e9a0e8a656fe653fe150fe4ffe64afe11e9a46fe24fe22fe1dfe11afe7c11e9a33fe665c1e6ad2e6ad15afe110bfe3111e6a0b30b334efe3349fe11e6a45fe53ffe51bfe5501fe5530b0b39a9ad4e6a2e14b0bfe3d323232afe32503fe3d523997e1d7e11e75e11e01e1077fb9a2e18a2e14b2e1d0e120e120e1d0e15e4b9a9ad2e4bd1e14b4b11d10bfe6a3d3112cfe0e19910ad232bfe020ddd1e71e311991d02016fe021e02e5077399be1d1e18a2e19a0e16a6e14a55fe4a52fe14d]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 20 = s25_d_7.length := by decide +kernel
def s25_d_8 := dS 6 [0x42135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 20) (nx := s25_x_7) (dH s25_P 52 35 [0x1e1bd2e1bd1bdddd1e1b0ad0ad0ad0ad1e1bddddddddd0a0ad]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T : Nat := 16918593064464476864
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[6,7,9,11,13,14,15,17,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,16,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,128,512,2048,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s26_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,65536,262144,1048576,2097152,16777216,67108864,268435456]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_4 := dS 6 [0x42135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 0 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def stop_T : Nat := 1247590556142034858
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,9,13),(3,0,8),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,9,[0,2,4,3,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,9,[2,4,3,5,0],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,8,[4,3,2,5,0],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,8,[4,1,3,5,0],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3435973836,7,[0,2,4,3],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592571150095,6,[3,4,1,0,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (858993459,6,[4,0,3,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4042322160,6,[4,0,1,3],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3472328296227680304,6,[4,3,5,0],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (13889313184910721216,6,[4,5,3,0],false) := mkSlice (w := 6) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18374966859414961920,5,[0,1,4,5,2],true) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1431655765,5,[2,3,4,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (56294136361779,5,[3,2,5,0],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (225176545447116,5,[3,2,5,0],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (868082074056920076,5,[3,0,4,5],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1085086035472220160,5,[3,0,1,5],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (6148914689804861440,5,[2,3,4,1],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14355442858917939,4,[2,4,0,5],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12249977906276641280,4,[5,1,2,4],true) := mkSlice (w := 9) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (17294086455919964160,4,[0,1,4,5],true) := mkSlice (w := 12) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,3,1,0],false) := mkSlice (w := 48) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (13107,4,[3,0,2],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (52428,4,[3,0,2],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (808464432,4,[4,0,3],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1347440720,4,[3,4,1],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3233857728,4,[4,0,3],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (52982716575792,4,[3,5,0],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (211930866303168,4,[3,5,0],false) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4919131751843889152,4,[2,3,4],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (5787213825698693120,4,[3,4,1],false) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (13889313181676863488,4,[3,4,0],false) := mkSlice (w := 38) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (252641280,3,[0,3,1],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (1431633920,3,[2,3,1],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (2852170240,3,[1,2,4],true) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (4026593280,3,[1,0,4],true) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (3311419785987,3,[3,0,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (13245679143948,3,[3,0,5],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (13511005043687472,3,[4,0,5],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (14355223815585792,3,[2,0,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (54044020174749888,3,[4,0,5],false) := mkSlice (w := 6) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (57420895262343168,3,[2,0,5],false) := mkSlice (w := 18) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (217017207094444032,3,[3,0,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (6148820866244280320,3,[2,3,1],false) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,9,[0,2,4,3,1],false),(14757395258967641292,9,[2,4,3,5,0],false),(3689348814741910323,8,[4,3,2,5,0],false),(17361641481138401520,8,[4,1,3,5,0],false),(3435973836,7,[0,2,4,3],false),(1085102592571150095,6,[3,4,1,0,5],false),(858993459,6,[4,0,3,2],false),(4042322160,6,[4,0,1,3],false),(3472328296227680304,6,[4,3,5,0],false),(13889313184910721216,6,[4,5,3,0],false),(18374966859414961920,5,[0,1,4,5,2],true),(1431655765,5,[2,3,4,1],false),(56294136361779,5,[3,2,5,0],false),(225176545447116,5,[3,2,5,0],false),(868082074056920076,5,[3,0,4,5],false),(1085086035472220160,5,[3,0,1,5],false),(6148914689804861440,5,[2,3,4,1],false),(14355442858917939,4,[2,4,0,5],false),(12249977906276641280,4,[5,1,2,4],true),(17294086455919964160,4,[0,1,4,5],true),(18446462598732840960,4,[2,3,1,0],false),(13107,4,[3,0,2],false),(52428,4,[3,0,2],false),(808464432,4,[4,0,3],false),(1145324612,4,[2,3,4],false),(1347440720,4,[3,4,1],false),(3233857728,4,[4,0,3],false),(52982716575792,4,[3,5,0],false),(211930866303168,4,[3,5,0],false),(4919131751843889152,4,[2,3,4],false),(5787213825698693120,4,[3,4,1],false),(13889313181676863488,4,[3,4,0],false),(202116108,3,[0,3,4],false),(252641280,3,[0,3,1],false),(1431633920,3,[2,3,1],false),(2852170240,3,[1,2,4],true),(4026593280,3,[1,0,4],true),(3311419785987,3,[3,0,5],false),(13245679143948,3,[3,0,5],false),(13511005043687472,3,[4,0,5],false),(14355223815585792,3,[2,0,5],false),(54044020174749888,3,[4,0,5],false),(57420895262343168,3,[2,0,5],false),(217017207094444032,3,[3,0,5],false),(6148820866244280320,3,[2,3,1],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(0,[(0,0,1)]),(1,[(0,0,4)]),(0,[(3,0,1)]),(1,[(2,0,4)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,3)]),(1,[(0,2,4)]),(1,[(1,2,4)]),(3,[(1,2,4)]),(0,[(1,0,3)]),(1,[(3,2,4)]),(1,[(2,2,4)]),(3,[(2,2,4)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,2)]),(1,[(0,1,4)]),(1,[(1,1,4)]),(3,[(1,0,4)]),(0,[(1,0,2)]),(1,[(3,1,4)]),(1,[(2,1,4)]),(1,[(3,3,4)]),(3,[(3,3,4)]),(0,[(0,3,4)]),(0,[(0,2,4)]),(0,[(0,1,3)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(2,1,3)]),(0,[(0,1,2)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(0,[(2,1,2)]),(0,[(0,2,3)]),(1,[(0,1,2)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(1,[(1,1,2)]),(3,[(1,0,2)]),(0,[(1,2,3)]),(1,[(3,1,2)]),(3,[(3,0,2)]),(1,[(2,1,2)]),(8,[(1,1,3)]),(0,[(0,0,1),(1,0,3)]),(0,[(0,3,4),(0,0,1)]),(0,[(0,2,4),(0,0,1)]),(0,[(2,1,3),(0,0,1)]),(0,[(0,1,2),(0,0,1)]),(0,[(0,2,3),(0,0,1)]),(0,[(2,2,3),(0,0,1)]),(8,[(3,1,3)]),(8,[(3,2,3)]),(0,[(3,0,1),(1,0,3)]),(1,[(2,0,4),(1,2,4)]),(1,[(2,0,4),(2,2,4)]),(1,[(3,3,4),(2,0,4)]),(15,[(2,1,3)]),(0,[(0,3,4),(3,0,1)]),(0,[(0,2,4),(3,0,1)]),(25,[(0,1,2)]),(0,[(3,0,1),(0,1,3)]),(0,[(2,1,2),(3,0,1)]),(0,[(0,2,3),(3,0,1)]),(0,[(0,0,3),(1,0,3)]),(0,[(2,0,3),(3,0,3)]),(2,[(0,1,4)]),(0,[(1,0,3),(3,0,3)]),(1,[(0,2,4),(1,2,4)]),(0,[(0,3,4),(0,0,3)]),(0,[(0,2,4),(0,0,3)]),(1,[(0,2,4),(0,0,1)]),(0,[(0,2,3),(2,0,3)]),(0,[(0,2,3),(0,0,3)]),(2,[(1,1,4)]),(2,[(3,1,4)]),(2,[(2,1,4)]),(1,[(2,2,4),(1,2,4)]),(0,[(1,0,3),(1,0,2)]),(2,[(1,0,4)]),(1,[(1,2,4),(1,1,4)]),(0,[(2,0,2),(1,0,3)]),(2,[(3,0,4)]),(1,[(2,1,4),(1,2,4)]),(1,[(3,3,4),(1,2,4)]),(2,[(3,3,4)]),(0,[(0,3,4),(1,0,3)]),(0,[(1,0,3),(0,4,5)]),(0,[(0,2,4),(1,0,3)]),(1,[(0,0,2),(1,2,4)]),(1,[(2,0,2),(1,2,4)]),(1,[(1,2,4),(0,0,5)]),(0,[(1,0,3),(0,1,5)]),(1,[(1,2,4),(2,0,5)]),(0,[(1,0,3),(2,1,5)]),(0,[(0,1,2),(1,0,3)]),(1,[(0,0,1),(1,2,4)]),(1,[(1,2,4),(2,0,1)]),(0,[(2,1,2),(1,0,3)]),(0,[(0,2,3),(1,0,3)]),(1,[(1,2,4),(0,1,2)]),(0,[(1,0,3),(3,2,3)]),(1,[(1,2,4),(1,1,2)]),(2,[(1,0,1)]),(1,[(1,2,4),(3,1,2)]),(2,[(3,0,1)]),(1,[(2,1,2),(1,2,4)]),(0,[(1,0,3),(0,2,5)]),(1,[(1,2,4),(0,1,5)]),(0,[(1,0,3),(3,2,5)]),(1,[(1,2,4),(1,1,5)]),(0,[(1,0,3),(1,2,5)]),(1,[(1,2,4),(3,1,5)]),(3,[(1,2,4),(3,0,5)]),(1,[(1,2,4),(2,1,5)]),(1,[(1,2,4),(3,3,5)]),(1,[(3,2,4),(2,0,5)]),(1,[(3,2,4),(1,1,5)]),(1,[(3,2,4),(2,1,5)]),(1,[(2,2,4),(3,2,4)]),(0,[(2,0,3),(1,0,2)]),(0,[(0,3,4),(2,0,3)]),(0,[(0,2,4),(2,0,3)]),(1,[(3,2,4),(0,0,2)]),(1,[(3,2,4),(2,0,2)]),(1,[(3,2,4),(0,0,1)]),(1,[(2,0,1),(3,2,4)]),(1,[(0,1,2),(3,2,4)]),(1,[(3,1,2),(3,2,4)]),(1,[(3,2,4),(2,1,2)]),(0,[(3,0,3),(2,1,5)]),(0,[(3,0,3),(0,1,5)]),(0,[(3,0,3),(1,1,5)]),(1,[(2,2,4),(1,0,5)]),(1,[(2,2,4),(2,0,5)]),(3,[(2,2,4),(1,0,5)]),(0,[(3,0,3),(1,2,5)]),(0,[(3,0,3),(3,2,5)]),(0,[(3,0,3),(2,2,5)]),(1,[(2,2,4),(1,3,5)]),(1,[(2,2,4),(2,1,4)]),(1,[(3,3,4),(2,2,4)]),(0,[(0,3,4),(3,0,3)]),(0,[(0,2,4),(3,0,3)]),(0,[(3,0,3),(0,1,3)]),(0,[(0,1,2),(3,0,3)]),(1,[(2,2,4),(0,0,1)]),(0,[(2,1,2),(3,0,3)]),(0,[(0,2,3),(3,0,3)]),(0,[(3,2,3),(3,0,3)]),(0,[(3,2,3),(3,0,2)]),(1,[(3,3,4),(1,1,4)]),(0,[(0,3,4),(1,0,2)]),(0,[(0,2,4),(1,0,2)]),(0,[(1,0,2),(0,4,5)]),(0,[(1,0,2),(0,1,5)]),(1,[(1,1,4),(0,0,5)]),(0,[(1,0,2),(3,1,5)]),(1,[(1,1,4),(3,0,5)]),(1,[(0,1,2),(1,1,4)]),(0,[(0,2,3),(1,0,2)]),(0,[(3,2,3),(1,0,2)]),(1,[(3,1,2),(1,1,4)]),(1,[(1,1,4),(0,2,5)]),(0,[(1,0,2),(0,3,5)]),(1,[(1,1,4),(3,2,5)]),(0,[(1,0,2),(3,3,5)]),(1,[(1,1,4),(3,3,5)]),(1,[(3,1,4),(1,2,5)]),(1,[(3,1,4),(2,2,5)]),(0,[(0,3,4),(2,0,2)]),(0,[(0,2,4),(2,0,2)]),(0,[(3,0,2),(1,3,5)]),(0,[(3,0,2),(2,3,5)]),(1,[(3,3,4),(2,1,4)]),(0,[(3,0,2),(0,1,3)]),(1,[(3,1,2),(2,1,4)]),(1,[(3,3,4),(1,2,5)]),(1,[(3,3,4),(2,2,5)]),(1,[(3,3,4),(1,1,5)]),(1,[(3,3,4),(2,1,5)]),(1,[(3,3,4),(0,0,2)]),(1,[(3,3,4),(2,0,2)]),(1,[(3,3,4),(0,0,1)]),(1,[(3,3,4),(2,0,1)]),(27,[(3,1,2)]),(1,[(3,3,4),(0,1,2)]),(1,[(3,3,4),(1,1,2)]),(3,[(3,3,4),(1,0,2)]),(1,[(3,1,2),(3,3,4)]),(3,[(3,0,2),(3,3,4)]),(1,[(3,3,4),(2,1,2)]),(0,[(0,3,4),(0,1,3)]),(0,[(0,3,4),(2,1,3)]),(0,[(0,3,4),(2,1,2)]),(0,[(0,3,4),(1,2,3)]),(0,[(0,3,4),(3,2,3)]),(0,[(0,2,4),(0,1,3)]),(0,[(0,2,4),(2,1,3)]),(0,[(0,2,4),(0,1,2)]),(0,[(2,1,2),(0,2,4)]),(0,[(0,2,4),(1,2,3)]),(0,[(0,2,4),(3,2,3)]),(0,[(2,1,3),(0,1,3)]),(0,[(0,1,3),(0,1,2)]),(0,[(0,1,3),(0,2,3)]),(1,[(2,0,2),(1,4,5)]),(0,[(2,1,3),(2,4,5)]),(0,[(2,1,3),(2,1,2)]),(0,[(2,1,3),(0,2,3)]),(0,[(3,2,3),(0,1,2)]),(1,[(3,1,2),(0,0,1)]),(0,[(2,1,2),(2,4,5)]),(7,[(0,0,3)]),(0,[(2,1,2),(0,2,3)]),(0,[(2,1,2),(3,2,3)]),(1,[(2,0,1),(3,1,2)]),(1,[(0,1,2),(1,4,5)]),(1,[(0,1,2),(2,0,5)]),(0,[(0,2,3),(1,2,3)]),(0,[(3,2,3),(2,2,3)]),(1,[(0,1,2),(1,1,2)]),(1,[(1,1,2),(0,4,5)]),(1,[(1,1,2),(3,4,5)]),(0,[(1,2,3),(0,4,5)]),(0,[(1,2,3),(0,1,5)]),(1,[(1,1,2),(0,0,5)]),(0,[(1,2,3),(3,1,5)]),(1,[(1,1,2),(3,0,5)]),(0,[(3,2,3),(1,2,3)]),(1,[(3,1,2),(1,1,2)]),(1,[(3,1,2),(1,4,5)]),(1,[(3,1,2),(2,4,5)]),(0,[(3,2,3),(2,4,5)]),(1,[(3,1,2),(2,1,2)]),(1,[(2,1,2),(1,4,5)]),(3,[(2,0,1),(1,0,4)]),(0,[(0,0,1),(0,2,4),(1,0,3)]),(0,[(0,0,1),(0,1,2),(1,0,3)]),(1,[(3,3,4),(0,0,4),(0,0,1)]),(0,[(0,3,4),(0,1,2),(0,0,1)]),(15,[(2,0,2)]),(0,[(0,2,4),(0,1,2),(0,0,1)]),(0,[(0,1,2),(0,2,3),(0,0,1)]),(25,[(2,1,2)]),(25,[(0,0,2)]),(25,[(2,0,2)]),(0,[(3,0,1),(0,2,4),(1,0,3)]),(30,[(0,1,2)]),(0,[(2,1,2),(3,0,1),(1,0,3)]),(1,[(3,3,4),(2,0,4),(2,2,4)]),(1,[(3,3,4),(2,0,1),(2,0,4)]),(0,[(2,1,2),(3,0,1),(0,3,4)]),(0,[(2,1,2),(3,0,1),(0,2,4)]),(0,[(2,1,2),(3,0,1),(0,2,3)]),(0,[(0,0,3),(0,3,4),(1,0,3)]),(2,[(0,1,4),(1,1,4)]),(0,[(0,0,3),(0,2,4),(1,0,3)]),(0,[(0,0,3),(0,2,3),(1,0,3)]),(2,[(3,3,4),(0,1,4)]),(2,[(3,1,4),(1,1,4)]),(1,[(3,3,4),(2,2,4),(1,2,4)]),(0,[(3,0,3),(0,2,4),(1,0,3)]),(0,[(1,0,3),(3,0,3),(2,1,6)]),(1,[(2,2,4),(1,2,4),(3,3,6)]),(0,[(0,2,4),(1,0,3),(1,0,2)]),(0,[(2,0,2),(0,3,4),(1,0,3)]),(0,[(2,0,2),(1,0,3),(0,4,6)]),(0,[(2,0,2),(0,2,4),(1,0,3)]),(6,[(3,1,2)]),(4,[(3,0,3)]),(2,[(3,3,4),(1,1,4)]),(1,[(3,3,4),(1,2,4),(0,0,6)]),(2,[(3,3,4),(3,0,1)]),(1,[(3,3,4),(1,2,4),(3,1,6)]),(1,[(1,1,2),(3,2,4)]),(2,[(1,1,4),(1,0,1)]),(2,[(1,1,4),(3,0,1)]),(0,[(3,2,3),(0,3,4),(1,0,3)]),(0,[(0,3,4),(1,0,3),(3,2,6)]),(2,[(1,1,4),(3,3,5)]),(0,[(1,0,3),(3,2,5),(0,4,5)]),(4,[(1,0,3),(3,2,4)]),(0,[(0,2,4),(0,1,2),(1,0,3)]),(1,[(1,2,4),(1,0,1)]),(3,[(1,2,4),(2,0,1)]),(0,[(2,1,2),(0,2,4),(1,0,3)]),(1,[(0,0,1),(1,2,4),(3,1,6)]),(1,[(1,2,4),(0,1,2),(1,0,6)]),(1,[(1,2,4),(0,1,2),(2,0,6)]),(1,[(0,1,2),(1,2,4),(3,3,6)]),(1,[(3,1,2),(1,2,4),(3,3,6)]),(1,[(1,2,4),(0,1,5),(1,0,6)]),(1,[(1,2,4),(0,1,5),(2,0,6)]),(1,[(1,2,4),(3,3,5),(0,1,5)]),(1,[(1,2,4),(3,3,5),(3,1,5)]),(2,[(3,1,4),(2,2,5)]),(2,[(3,1,4),(1,0,5)]),(2,[(3,1,4),(2,0,5)]),(24,[(2,0,1)]),(2,[(3,1,4),(2,1,4)]),(0,[(2,0,3),(3,0,3),(0,2,4)]),(0,[(2,0,3),(3,0,3),(2,1,6)]),(2,[(3,3,4),(3,1,4)]),(1,[(3,2,4),(0,1,2),(1,0,6)]),(1,[(3,2,4),(0,1,2),(2,0,6)]),(1,[(3,3,4),(2,2,4),(1,0,6)]),(0,[(3,0,3),(0,2,4),(1,1,5)]),(1,[(3,3,4),(2,2,4),(2,0,6)]),(0,[(0,3,4),(3,0,3),(2,1,6)]),(0,[(0,2,4),(3,0,3),(2,1,6)]),(2,[(3,3,4),(2,1,4)]),(0,[(0,2,4),(3,0,3),(1,2,6)]),(0,[(0,2,4),(3,0,3),(2,2,6)]),(1,[(3,3,4),(2,2,4),(2,1,4)]),(6,[(1,1,2)]),(0,[(3,0,3),(0,3,4),(0,1,3)]),(0,[(3,2,3),(3,0,3),(0,3,4)]),(0,[(3,0,3),(0,2,4),(0,1,2)]),(0,[(2,1,2),(3,0,3),(0,2,4)]),(2,[(3,3,4),(1,0,4)]),(14,[(2,1,3)]),(1,[(3,3,4),(1,1,4),(0,0,6)]),(1,[(3,3,4),(0,1,2),(1,1,4)]),(2,[(1,0,4),(0,2,5)]),(0,[(0,3,4),(1,0,2),(0,1,6)]),(2,[(1,0,4),(3,3,5)]),(1,[(0,1,2),(1,1,4),(0,0,6)]),(0,[(0,2,3),(1,0,2),(0,1,6)]),(1,[(1,1,4),(0,1,2),(1,0,6)]),(2,[(3,3,4),(3,0,4)]),(27,[(0,1,2)]),(2,[(3,3,4),(0,1,5)]),(2,[(3,3,4),(1,1,5)]),(1,[(3,3,4),(1,2,5),(3,1,6)]),(2,[(3,3,4),(3,1,5)]),(2,[(3,3,4),(2,1,5)]),(1,[(3,3,4),(2,2,5),(2,0,6)]),(2,[(3,3,4),(1,0,5)]),(1,[(3,3,4),(1,1,5),(0,0,6)]),(1,[(3,3,4),(0,1,2),(1,1,5)]),(2,[(3,3,4),(3,0,5)]),(2,[(3,3,4),(1,0,1)]),(1,[(3,3,4),(3,1,2),(0,0,1)]),(28,[(3,1,2)]),(1,[(3,3,4),(2,0,1),(3,1,2)]),(1,[(3,3,4),(0,1,2),(1,5,6)]),(1,[(3,3,4),(0,1,2),(1,4,6)]),(1,[(3,3,4),(0,1,2),(2,0,6)]),(1,[(3,3,4),(0,1,2),(1,1,2)]),(1,[(3,3,4),(1,1,2),(0,4,6)]),(1,[(3,3,4),(1,1,2),(3,4,6)]),(1,[(3,3,4),(1,1,2),(0,0,6)]),(1,[(3,3,4),(3,1,2),(2,1,2)]),(0,[(0,3,4),(0,1,3),(0,1,2)]),(0,[(2,1,2),(2,1,3),(0,3,4)]),(0,[(2,1,2),(3,2,3),(0,3,4)]),(21,[(0,0,2)]),(2,[(3,0,1),(1,4,5)]),(2,[(3,0,1),(2,4,5)]),(1,[(0,3,4),(3,1,2)]),(0,[(0,2,4),(0,1,3),(0,1,2)]),(0,[(2,1,2),(2,1,3),(0,2,4)]),(8,[(1,1,3),(3,2,4)]),(3,[(3,0,2),(0,3,4)]),(0,[(2,1,2),(2,1,3),(0,2,3)]),(3,[(0,3,4),(1,0,4)]),(7,[(1,0,1)]),(28,[(0,1,2)]),(1,[(0,1,2),(1,4,5),(3,3,6)]),(1,[(0,1,2),(1,1,2),(0,0,6)]),(9,[(1,0,3)]),(9,[(3,2,3)]),(29,[(2,0,1)]),(9,[(1,2,3)]),(6,[(2,1,2)]),(24,[(0,0,2)]),(9,[(3,1,3),(1,0,3)]),(21,[(0,1,2)]),(1,[(3,3,4),(3,1,2),(2,1,5)]),(1,[(3,3,4),(3,1,2),(2,1,4)]),(2,[(0,3,4),(0,1,4)]),(7,[(3,0,3)]),(21,[(2,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,8,9,10,11,12,14,17,19,20,21,22,23,24,25,28,29,40,42,44,46,52,54,56,60],[0,2,4,6,13,15,16,18,26,27,30,31,32,33,34,35,36,37,38,39,41,43,45,47,48,49,50,51,53,55,57,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,16384,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,268435456,536870912,1099511627776,4398046511104,17592186044416,70368744177664,4503599627370496,18014398509481984,72057594037927936,1152921504606846976]
def stop_QM : List Nat := [1,4,16,64,8192,32768,65536,262144,67108864,134217728,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,8796093022208,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,36028797018963968,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 431 431 68719476735 28 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[27,25,18,15,40,24,21,35,34,39,28,14,29,31,104,19],[8,232,22,43,37,36,99,30,16,44,107,42,33,288,90,23],[177,54,272,58,3,121,292,32,378,327,41,69,122,165,6,98],[202,203,53,368,38,344,278,404,88,163,85,64,265,270,210,216],[215,212,264,371,164,7,181,236,135,295,343,123,65,113,282,55],[126,50,87,9,132,219,84,114,63,152,220,150,190,2,159,273],[237,291,373,398,417,60,129,141,374,89,234,329,162,186,57,151],[155,178,391,160,206,82,86,131,197,346,146,156,260,410,157,235],[81,184,238,395,56,375,133,182,183,207,223,66,83,134,198,199],[226,253,356,369,399,425,80,147,174,189,247,316,47,78,214,268],[355,357,1,124,158,233,281,49,59,74,318,349,386,52,68,161],[224,307,359,75,166,200,211,254,115,116,217,231,243,61,72,106],[139,154,188,229,310,336,20,45,51,76,239,320,337,345,380,411],[413,0,79,92,119,149,169,218,225,245,341,352,93,94,112,117],[201,208,213,244,248,249,255,280,383,70,71,95,105,108,144,179],[242,251,340,358,148,185,205,227,241,250,275,293,324,464,652,240],[360,384,77,111,168,195,204,267,289,362,377,382,388,405,406,408],[416,474,719,109,110,125,143,259,261,279,300,350,367,372,385,409],[432,585,662,46,48,62,67,73,142,180,192,258,271,274,276,419],[422,447,454,469,655,663,666,732,246,257]]
def stop_d_4 := dS 432 [0x88c4d380553802ad1550692ad1556b5d04dd15605a1928560a5a22856d865d0156d80a69156b5d069156f0d4f8e356f0d5a235688f0d08156380192856380a2285603e06915605a01d28564bd38025638001d28560081c9e542d0a7e13565cd06915605a09285654d380256380092850add21ea5f80add135ebf805a35eb05a4b35380e811d550add215950addf9135a86a0dc15a86a08d2f15a86a0bbd15a8d80dd2f15a8d80bbd15a8d80dc15a8deb41356800e2735685a09735f8685a735882aeb08156890820d15eb89084815600818ad56800818ad5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 431 4 [0x3a3a1a8f1a8f]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 46 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1490 [0x6fa020e2156c8020e2756d8041f2d366883a021663a04821638021f2d366fa3c02166fab80216b8021f2d366a041f2d360cc2f21f2d3605a2f2d7363a021f2d363c021f2d363a0213fc6a8d6841736eb42184d3642d6841736000e27356496828c73605a097356b3e684091364968091736680828c73668080917363adb01356a86a58413666a5841366a0413c96a808b082166808217ea649f8681736f805a7356a8f8008136f86808173619d021e9563a021e9563802e975664d027595664d0273560692759563a0f91356b80f97356069f97356a86a294136a93dd08215649a969d1356a969d0813566aa941356a8a9082136a9082122d36a93dd008256a969d0083566aa9043563aa9023563ca902356a90a7d2356b82968273666a294136638292736d8a90435638a902356b8a902356a906923566a9082136a96808213688382a68016883865e0156688382a0166882a580816882a6808176883a2a01563a021340d660dc2168d6680dc2168d660d5d5a236680d5d5a23605a251eb0d56605a2b0d366805a2b0d36883801b0d5638896804816380481502e663889048168900820d156689420d13665889084816eb89f841366f84dbd136896808481763a8904815666fd021366b8021c0d66fd6802136b868021c0d668425ad73600818ad5560418ad3665c0084816680418ad365c6800848166dcd02136dcd6802136,0x6a3a01356a8883a0216883a02122d6a83a0482163a0482122d688a1d3a01563a0213cad63a090d481563aeb02136a878380236a838022836a888380216a83804821638eb02136a805dd2136a86a0aa136a8d80aa136a8007e2136a8fa3c0216fa3c02122d6a83c0211a6a8c83c02163c0213b56a83c02281632d3c02156fa3c6802163ceb02136a86a0181362bd018735605a23b35606919735609d01819356a8d8018136a8074d2136a879018236a8fab80216fab802122d6a8b80211a6b867d27356a8c8b80216b80213b56a8b802281632db802156fab8680216b8eb02136b801973566a09d0135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 46) (nx := stop_x_4) (dH stop_P 431 47 [0x50501e51b7fd1b6fd01b5fd01b4fd0ca05b3a1b3fd3a09a7a7a69a00ed1b1fd1b0e4e6fe1affe6fed1affd8]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1533 [0x8021e96385802e9566580821e96a905d21e956a90821e956664d02159664d68021596638021596664d021366b8021596606921596386802159664d6802136b868021596680692159619d0215956027e21595664d021e9565fd02159566380f9136608ae2ff91366b80f91366069f913638680f9136b8680f913668069f9136b8580f935658069f93566584f9283665808f913619d0f91356a908f91356380f91e95664d09b159566cd04159563809b1595664d09b1356b809b159560699b15956a8b1d05a23633d057e215633d030e215605a04d7356fbe33d0415633d07c2f215633d0bd2f215633d3fd021560ad2f211a5633d490215605a21a82d56a86a490136a86aca0136a86a09d2f136a86af8d01366aeb04136a86a017e136a86a3fd01366a33d0415633d0a7d2156b52f0211a56a86a0a7d136a87805a2360dc213b56a82bd041360bbd213b56ebebed0415605a1973560a5a2735632d0bbd215632d0dc2156a8d8490136a8d8ca0136a8d80ed2f136a8d8f8d0136d8eb04136a8d80abd136a8d855d0136a8d8069136d819d01356e0d05a2356e0d0dc2156e0d0bbd215605a2d6d356a8a52f02136a86a04136a8d80413633d0082156a86a008136a8d8008136880081d6d56a888a1d00816a8067e2136a800890d4816a8889900816a80e5d2136a8008e84816a2d3a048156883a6802163a680482163a02135ed6,0xdb58eb413663808b216eb08b082164fd680082163868021ea6680dc21ea66806921ea664fd008216638021ea660dc21ea6606921ea6eb00821ea66804171e3638f80352c638f8680136b8f8680136f8680691369cdf86818136604171e36638f801366b8f801366f806913649ebf80136ebf8008136ebf84a41366a8d5841366f808b0816f86808b081649eb04b136eb0084b13660084b1ea6680084b1ea6d805dd13560f1d211d1560dc211d156f3e00811d156008e811d15698d8380356380211d1568898993805698380e84856562f073d2156069211d156a908b08256a9f8008356698d858436983808b2569838f8035698f8680813665805d21e9663]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 46) (nx := stop_x_4) (dH stop_P 440 50 [0x1b7fddd1b7f1b7fd01c0f001c0f4b00d4b00eaadd3aa9a9aaadd1bbfd43fe9a9a3a1a1a001b8fddd43fe3a00300b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1521 [0x1d136638d5e21366380edd13660dc2124d66041833f366952f008216600821b9e66c2d66d00816600813ed24d6666d38021663802124d66c2d38013660692124d66c2d0691366c2db801366d867d413663867d21366b867d2136a3d3802fb366380219ad6654e02125d663802125d6654e021366b802125d660692125d6638008d1366b8008d136606908d136688bcd02166bcd048216698d44e0216698db8021605a2fb0c366d899d413663899d21366b899d2136008209e13668838014d16b3d638048166e52f021366b80214ed66041c9e366008486ad1664fe021366ba783802663802cb3662fd02136642d018136642d087d136386802cb362fd680213642d6801813642d68087d1360a7e2cb13638d902cb566380212d3638680212d365cd0691556c0690915644dbb38025654d38025544d38009156380092855bb386802363868028c3638680091363825e021366bb05a236605a28c366000e2136654d0692166d80691396674e02281665cd04281660428199e6655d009281660690928166490092816654d00821660080928166bb380236638028c3663802283966380091366069091366b8009136384a0191563886d021567fd62d0181567fdf4e04156bb384a0256384a0091563862d02156638db013605a220d3560dc220d156a2d00820d15668008220d166008220d1658eb05a2366db58081366db5818136,0x63880d2136688380b9d166e8d38048166387bd01366c8d43d2136638080e1368ee3802136380ea2f213663804b2f13663807f2f136638e5e213632eccd02136638f5e213660691913660a692136680d6921366c8074d2166c865d02166b802161d66b80191366b80a21366b880d21366b8066e1366feeb8013635d67838026638027ad3663fe0213663cd01813663cd0b6e1366380201e3663bd05a236605a2fbd3660cb2f213664bd0692166d8069151d66062f022816603e042816604281733f6655d001d2816606901d2816649001d281664bd008216600801d281663bd38023663802fbd36638022851d6638001d136606901d1366b80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 46) (nx := stop_x_4) (dH stop_P 453 84 [0x7a61ccf3a1ccf1cef1cef3a1cef3a3a1cdfd1cbf3ad1ccf4a4a1cbfd1cbfd66555b1cafdf8fe3a1c9f3adcbcb1e41c8f0e5bfe1a2f9a9a5bfef8fe644001c5f5bfe5bfe6f8fe1c8f1c8f1a8f61c8f1a8f1a8f1c7fd1c5f27fedf8fe4a4a1c5fd1c5f6d2e3b501b2f1c2f1c1f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 1265 [0x33f356b2d380213613d38048216c4d3804825613d3802136c4d3802356883805b156889938052c6380e84852c6380481522e652d38048156b4d38021366a2d38048168899386801638680e848162cdccd0213644d380191563801928553868019136380a02285638021394d68838680b9d16e8d38680481638048154ae63895e048156aae38021363802403f156387bd680136387bd75e015638078e159563868080e136e6d78380236e6d38022836e6d88380216e6d38048216982f02135692d069213606921394d6c868074d21652e79018236016e1821360182ad135692dc8b8021665d0215c1e665de1d0215692db802136a4db802136b4db8021366aedb80216c865d680216b86802161d6b8021394d66010d5a23667cd05a23667a060e21667a0f1d2166d2e7a04166b5d7a041667a04dd21667a087e21667a55d0216655d0192816655d0a2281667a490216649019281660a4170d366490a228166d87a04166d80a428166b5d042816604281a9e667a04170d660a428170d667a0692166069192816665d02281660a69228166d80691b9667905a2366790dc216605a20b366f0d4138a6649f0d2136688f0d413660dc2161d667a008216600819281660a08228166f0d084821668800810b66f0d08213668807b08166884cd008166d8380136688380481668899380166380e848166380228b966380191366380a2136,0x92dc80dc216b5d7a680416b5d04dd1550a05a22856d865d0155d80a069156b5d0691556c069191566c65d021566c0a6921560692139e56085d5a2356f0d04f8e356f0d05a2356680dc2161d6a4d036e4136042ad2815692d38021360fd2f48215688f0d00815688c4d008156886807b08160082ad15538025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 46) (nx := stop_x_4) (dH stop_P 463 99 [0xdc441d9fdc0a0a1d7f1d6f644f9fe1e41d4fdc1e9adc61d3f1d2f09d7fe1d1f1dcf4aebfa81dbfd7fe880ed6001dbf5b5b00c3fedcdc1cff5bdd9a3a63a4a1d9fd1d8f1d7fddf9fe0e1d4fc3fe1d6ff9fe1cffddd61d2fdd1d1f4a4ac3fe4a1cff1d1f61d1f3ad7a2b7a67a7ac3fe1cffdd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 573 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1555 [0x182131ae601e2f213560dc2168d56262f021356b4e0421360d5d5a2356dbe042136018213cad68804281b0d5704a0d1b0d35704e8151e5605c2f2135605a2b0d35605a21b0d357880081b0d566fe02135638021b0d3579edca021560dc21b0d35706c2f213569ed0182156880181b0d357b8021b0d357e62f042136018213e1e62dd6804213789684211b3768042161e37e72f041356896845b136388904815638896802137380213502e73806a2f21357890180b356b8896802137b80213502e768910d4213762dd0421376042161e376890448281768900848166388902137689018481376b88902137890420d135758890084815765889448137658890821376588918213758eb894213765889f8413765842dbd137f804dbd1357890084817573a8902135747d05a215665847d4213702c2f2135604092815605a21c0d5602e2f213566fd021356b8021c0d5660425ad1376042281c0d76018213c0d7680425ad13768042281c0d768018213c0d70425ad73576842173c0d70418ad3565c05a23565c0084815665c044813765c008213765c01821375c6804481375c6800821375c68018213765cf8041375cf86804137018210ae560e6e213560e6e219c35705a29c35605a219c357dcd021356dcd0219c357380219c3570cd2f219c357c52f0219c3570dc219c3570dc2f21356b80219c3576008219c3768008219c37,0x6a290473573a290273573c29027357a90082356a93dd042357a969d04356a90421a357a900827357a90aa23566a29041357d8290473573829027357b8290273576294211a376290821737a904228357a900821357a901823566a942136a9684213604f9d28156018f9d1356604f9d1366804f9d1362a6804a0d13788382a0156382a6802137380213540d73865e021357b82a6802137b80213540d76882a04281762a04a0d1376882a008166382a021376882a0181376b82a02137882a580081576882a58413762a58082137882a00817573a2a02135705a21340d638021340d60dc21340d6b8021340d60a92f421365800821340d7008217340d701c2f21356eae0421360692f42136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 431 645 [0xd5e75dbe75e40e20eaa1e43e2881e722881e218e7117a1d1f1d3f0e3b1c5f1e03b1d2f5e0dcad403b7aca1eb1eb1d1fcac3fe8caca4a0b0e3a2e82e5bd5bca55b5bc3fe80ffe0ffe4b4b30c3fe11128fd3a126ffa81cef0d30b0bd31fe1cdf3e7a3e2a1e3b4c4c1e7a2a3b3b2e7acaca1e59a7a7a0e5b1a1a20e7a7e72b7a7a333a2a2bd7a1e42e20eeb2e20e7a7e7441e2a0a0a1e0c1fec1fe2a442eaadd00cbcb1e421e7a0e4a9e73e0dd004a110e4a5e79a9a1e2a35c003113e05e23e41e27fe9a9a00d1af5fe1af5fef5fe1e1a0e9add0ef5fe1a405f5fe1a1a330b0b1c5f5c3e0b00b0e35c31e0b3e1b40d3b9a222e401a3b3b0771a5a5a0e9a3e2441e24409a5c1a0409a9a0e1a4a4a1e2441e2a23a3a6622335e2884e72e80e20e11c2f1c4f0e3b1c3f40e3b1e044dd221e0a1e700220061b7f123a3a6caca21c2fcaf7fe84a4acaca1b3f0e4acaca3e8d2ca261b9f1c1f1c0f2f7fe8fa0d4bf7fed11dfd3a11cf23aba1bef111bdfd1bdfd0fa81bbf0d9d003e5005001e57e2efe3e41a2f403e44e5440e0a3e41e5441baf1b8f7e41b9f1b7f9a03e43a3a629c9c2d6d3a3a61b6f222b552d6d1b6fd2534dfe1e41b5f0e1b0e41b4f1b2f1e41e502e91e5fafa441b3f1b1f1efa1e3d30e4001b3fdd64a4a21b1f2d1d62b2b552512443e5003e51e04e54b4be6fe1aff2e09a1b04b4b400e54040e01e2400e5d7a7ad6,0x1e0f1dff1def0b0b1e51e2f81e1f0bd3ffed1e1d151ddf2a5d1ddfdd1e21dbf1d9fd7fe1d8fd1d7fddf9fed151d6fd1d6ff9fe1d4f0330dd0e50e20e5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1509 [0x76842cb17374c0aa2136a8002d2136bb4902735749028c735768428c736a80409136040911a56b3e0409135749009173570aa09135668409173668409217374c00821737bb0082735700828c735700809173573a4a02135762d421735750d01827357db00817357db0aa17357db01817357a8584211a376a58417357a85808217376a58041357a85800821376584211a37658490d21376580821737db5841735704211a3c970082173c970aa213c96a808b4213708b082175704211aea57008217ea576842173ea7a8f80413649f8017357f800817357f80aa1356f868417366a98047357983a027357983c0273576a9804135798d8047357983a0213579838027357073d21735798b802735798580827357005d21e975700821e975704213b59570c9d21759570aa21595601827595604213b35704211a595704228759570082175957018273595704f9287357008f9173570aaf91356018f97356d8296804137d80413512e798d80413574902ebd1357008482ebd1570082ebd135738296802137380213512e7b8296802137b80213512e76d8290413763829021376b82902137a8294211a376a29417357a8290821737a94482135749a921356a90821356caa921356a91821356a93dd421357a969d41356a969d421357a94003f1356a8a942136a942122d36a94211a35749a9217357a908217357f8da921356a9aa21356,0x99b8027357b80e827357b86802173703c2f217357b80273b957fa09d02135709d0211a357c809d027357020e2173570ce04213660404d13660a4213604213b43f666a0413666a041737604213b376d80417376e0d0421376880082177600848217763a0213663a0217376380217376fa0aa213760aa90d213763c0217376fa01821376c80182737601890d21376018e827376b8021737fa0421f2d3704211af2d370490d21f2d3749021f2d73700821f2d7370aa21f2d363ad90213570082173fc709bd217357a8d04184d3570082184d35709c2f2184d3570182184d357a8d04173570aa2184d3576842184d73742d041735]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 483 485 [0x1a5fd61dcfd0e52a0e500d5215f04b2d5a0e02214f52a5d0d4b4b20e63e722881e75e29fe22881e20e8a61faf1dbf61e8a61faf20cf4a4a3a3a68a6d4a3a212f7a16ef3a4a211f616dfdd55caca31fe31fe6209fd7fee1fed20ff65d60e5208f20ef65516cf16bfd60e5d61fe5d1561fe55d5d55d61fe1e7d61fe3e231fe207f86d02a0e51a9a03301b09a05aaaa055dadbdb9a206f9a055dddadbdb4204f1d3e28fe3efb0e41eef202f4d22d1fefbe722fafa3e732e01e2200ffa8801fff40d5e09fe3e2d2d1fdfbe711b4860e1bdfa8801b0d1fcf4b02a5502a552a663d02a552a551fbfd02a1faf61f9f111f8ffa1f4f3a0efe0efed52a2ad3a3a422fe22fe1b0e41e21f8fd61b04fa81b41f7fd1a4f1f4f3e71a4f2bd41add2b1b4d441e201ee8afe04b01eef09a9a1a1a001f1f1b1ecf0e4b1f0f02a52c2c01ebf1eef2a5d01f0f2a5d0d31542a51b41edf3ebc22d1edf551e2330a0a031541edf2a51b41edfdd11eaf2a5d9a1eaf3e10fe22dd551e23ea1fe30340441dcfd7fe1e9fd1e5f1e4f91e7f0c1e4991e41e8f41e6f9225e422ddd220e10c1e922a1e4f1e20e51e3f1e2d0c0c42a545dd1b4221e1b441e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1577 [0x21363a02135053f73a02b2f21357a83a02136a83a021357a83a0217373a02135ead73a02122d363a02122d737b1d3a0213573a0211a35734d3a0273573a027352c7883a0217573a04821757a1d3a0213573a090d213573a68021737a83802136a838021357a8380217373802135ead73802122d73734d3802735738027352c77838027357380228735788380217573804821757386802173705dd217357a8fa0aa213788d0aa21360aa04d1356a80aa211a376a0aa17357a8c80aa21370aa213b357a80aa22813732d0aa21357d80aa17357a8880aa2137007e217357a80aa482137e0d0aa213570aa213cad6a83c02136a83c021357a83c0217373c02135ead73c02122d737fa3c02156fa3c0217573c0211a75734d3c0273573c027352c7c83c0217573c022817573c680217373c02e23f7357a8fa018213788d018213601804d1356a8018211a376a01817357a8c8018273701823b7357c801823b357018e2d27357a8c80182137018213b357018197356a801822813732d01821357d801817357a888018213788c80182757074d217357a8018482137c8018482757e0d0182135779018273578899018735701827361d57018e848735756d01827357a8b802136a8b8021357a8b8021737b802135ead7b802122d737fab802156fab8021757b80211a75734db8027357b8027352c7c8b8027357c8b8021757b802281757,0x4e848287570421233f357a804f5d21376ee0421357d80417357a8b1d008213700821735ed7fab1d008215788d0082173700804d17357a8008211a37008211a82d576a00817357a8780082137c8780082757008213b35700819173570a0821735780d08217357a8008228137d800817357a888008216a8880082177a800848216a8008482177e0d0084821570084821d6d57a800848213788008481757e0d0082135700821d6d357a8a1d008213788a1d00817570082173cad7067e217357a800890d213700890d481757a8990082137889900817570e5d217357a8008e82137008e848175744d3a0213573a021352c7a2d3a021357883a021563a04821563a04821357993a02135763a0213573a0213571d73a68]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 538 541 [0xd661b1b024bf3a239f43fe0e0ffefa3a2efa24ef3a243f43fe63ae7fefafa238f1e43fe4e0ffe3a24cf241f43fe6033a0b0b324ff14ef0fafa6624ff1b00302a66d1b1b024effb24df0bd2b23ff9a0b0b90efe0efe23ef9ad2b4b4b24cfd2b023df9a24bffb24afd2b1b0e4b99d2b5c5ce7fed2b0b1b4b4b066248f1b1b212f247f1cef4b0e1b4b4b0e1bd4b1e1b211f246f4b1bbf000e1b01b0031fe70fedd3e31fe70fe0e31fe1ecffe1b243f241f2a2afbfb31fe70fecffecffefb61e31fe242f240f31fe31fe70fe31fe1e6fb631fed4d4b0e031fe31fedd23ff4b4bdd4b23df0d31fed0dd623bf23af239f238f2a2afbfb4c4c236f6fbf6fefbf6fe66d6404143fd664d5b3b5c5cd5b5b3b5cdf6fedf6fe44232fa0fea0fe441e21e41e2235f5a230fa0fea0fed60a22fffb2a9a9a022ef50234f5a22df92fe92fe22cf05dfe5dfed60a43fe43fe233fd6400e543fe9a9a1e222ff22dffbfb2a2a66232f230f0e2a6fb4055231f6fb0e520ff22bf1e4dd0d64665d6dd6dd6d0e5075fe75fe221ffb2a441e2a3e40e2229f3a21ff5fbd6216f2a2d50d021df92fe92fe9a9a021cf5efe5efe3e5a217fd2d1e2224f3a21bf92fe92fe21af05dfe5dfed6a1fe43fe43fe223f0d6400e5222f243fe020d64b1a5f224b2a2a21df21bffbfb2a2a66221f21ff0e2a6fb4055220f6fb0e520ef219f1e4dd0d6466d50143fd6dd6d,0x24b2a0edb0d1e8bfea0fea0fe80efe0efe245f01b252f1b40efe0efefa88aa1b4251f3aa0fea0fedaa3d663244f023bf92fe92fe1b33050fa8801b0226ffa1b1b2a1b250f3a23af92fe92fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1608 [0x734d6a0473576a047352c76a680417376a017e17357a86a0411a376a0411a82d57a86a042137a80411ae9e37a80a7d211a370a7d211a82d576a0a7d17357a8784902137c8bed0421572bd0413b3570413ba33f357490213b3579fe0213b35708c2f213b357ca0213b3576804213b37a804213b3704213b22d372bd0417357f8d0213b357060e213b357a804e2d21370f1d213b357bed042156a80419136041911a5649019173570aa1913560184197357a80a42136490a2173574de0421560404d281567a0427357041928735732dca02135732df8d02135732d55d021357a8d804136a8d8041357a8d8041737d804135ead7d804122d73734dd8047357d8047352c7d868041737d80abd17357a8d8042813732dd8041357a8d8042137a80428170d3732d04170d357a806922813732d06921357d80691735719d02281357a88804211a78804213b57a8880422817a804212ed3704212ed22d37a8042a0d137a8fa0448217a80448211a7a8c804482170448213b57a804482281732d04482157e0d49021357e0dca021357e0d68042137a8e0d042137e0d042122d37e0df8d02135749021d6d357a87904213704de2f2135788041d6d357a8a1d4902137a888a1d04137a1d0412ed357a8042169e37a849090d2137a80490d48137a804d7e21376a0417357a888990413788990428757a804211cd37887b417357a804e848137,0x58008f9135758018f93566584f91362bd9804135704f913b35798380f91357073df9135698b80f913570b7df91356985808f91357a94f91356005df91e956018f91e956008f91e956018f915956986cd041357049b13b357983809b1357073d9b135698b809b13570b7d9b1356a949b13560c9d9b159560189b15956049b28159570089b159560189b13595798d8031d1357031d213b357a931d21356005d215956005df91356a8043f2f136a8b1d4902137fab1d057e2157fa33d042157fab1d4902157a804e7e2137fab1d030e2157680404d136a80404d1360404d122d3649004d1735733d04215633d04211a570404d11a563fd0211a82d5788d04211a3733d0421357490211a82d57a86a04136a86a041357a86a0417376a04135ead76a04122d73]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 596 550 [0x28df28bf52aaa330bdd0e52e2550e2d5d5e7aa9a9a1a033f5fef5fe9a288f3b0d0b0b1e510fe10fe55aa9a1ebf0aa9aaaaa3e2289f5d1e23eaa288faa1e51eaa3e53eaadaa1e5aaaa9a9a3e50286f00a3130a0a00285f3b4b0b0b0e50e0550283f9a0284f003e2591e20b0b55285f282f55d282f3e5d15282f0b0b55d282f55d0dd040a9a09a9a05efe5efe441e2bebcbe10fe77fafa1e7d5fb8280f327ffd4278fd22889e722fafa3e23e81e2fa88aa41ad0e2babaddd26ff5a27af26efaa32eaa1e2daad277f33a3a4278f252f09a9a5daadd251fd229f1fbf1e9f271fd66d235f1fbf6254f0a0254f8a0e68a6dddbdb0d26cf1d9aaafb5254f3a43fe26cf43fe230f5daa9add669a244f1a5fd5fb300a31a9a0130a033040227f51a0a268f0227f9a9a022ef53b3b0d2c02b2b3a3a6221269f3a3afb2b2b01af01af6ddbdb9a228f21a0ad05330a0a0227f330a0a00e2babad00a22fafa1e232e01e2fa88040d1e41e20a22fafa1e2fa44d1e29e422fa8a8a03226f263f004bd554bd04bd250fd224f25dfd66d234f6253f0a0253f8a0e68a6dddbdb0d25bf1000afb5253f3a43fe000a25bf43fe21bf23af521af05d66425af1a5fd4b1e043fe43fe0043fe43fe254f5fb8a8a6253f5fb1e43fe1043fe43fe0dd1d2a66440d222f330024ff05d5b24ef254f139fe254f5fb224cfd1eb8fe24bf253f4b253f5fb92e7fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1576 [0x73d482156073d482135799073d2135703b2f73d2135768073d213698d8018135798074d2135798790182357018211d1357c898b80215798b8022815798b86802137a3db8021357b802135d1e798027e21357698d80413769838021376073d2136698b8021379868409136031d091356a9dfd42136a94213c96a9f841356a944b135698a90821357a977e21356985808b082579858f800835758a90082357a908b42357a9f80435698d858043579838580235798b8580235769858422837698580821379808b08215798f8008135798f8684136f8031d13560415d1e9566005d21e96601821e9658005d21e957658421e96f8041e95604191e95638021e956600821e9604091e9565800821e957658421e937985fd021e9570b7d21e956985805d21e957a9421e95698d8041e9570421e93b579838021e957073d21e95698b8021e957985fd0213570b7d21e935798580821e957a9421e935701808e135664d021595660c9d21596601821596680c9d2159668018215965801825956380215956b8021595660422815976008215966018213597680422815976800821596680182135979864d02159570b7d215956a9421595698d80415957983802159579864d02135798b802159570b7d213595701821e95957380f91356b80f91356604f9281376008f91366018f91366804f92813768008f913668018f91365804f928357,0xf80420d1357ebf8042137f8044813c970dd04213c976580084b137eb044b1360084b13c960184b13c9604ff2f13560084b1ea566044b13ea768044b13ea7049f2f1356031d19135698d8680413798d80abd1357a3dd8041357d804135d1e798d8069135705dd2281357d80413b3570413b70d35755d0213b357069213b357077e213b357c804211d15704211d28157490211d135723d04211d1570084211d157ca0211d135788987b4135704e811d135798d80081357008211d15600848211d157008211d1357889899008157980e5d2135798008e848157987838023579838022835788983802157983804821579899380235798380e8235798386802137a3d380213573802135d1e79819d02135788073d2156]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 655 727 [0x4b4b629df291f5bcffe03b3b094fe1f2f299f28af4b441e1b2e0b2e1bfafa1e1b000e1b2e0b801b00d50b0b0e50e67e5048bfe1a009a9a04009a9a0200d9a00421af21cfaa004629bf290febeb29cf09a9a0040298faa02c2c2adf64a69c9c7a2a8f2a1f295fca70fe0b0b0e50dfe0dfe0ef6fe629ff293f7a7a2a0f2288ce70e96fe2e15e09fe443e7441e2441e2441e22a4f4289f990e1b1e22aff2aef52a2aff82aef0bd3ffed1e12adf1d9f2acf2abf2a7f1d8f28ef1d7f4dc4fe2a6f28bff9fedaa001b04ddaa441b3905ee71fe441e230e03e21e7a2a8f62a9f53e61e8a1e72a7f2a9f52a08aa0115d5e7aaaa1e230e01e23e02a8f62a7f1f0f1e03e7ad62a6f51e630e01e2d2a6f52a08aa05de8feaa0fbfe003e21b2a5f5d1e230acac01aa0a0a041f0f288f01f2f0b0b0e50e0551b550e1b4aa00fbfe0e8feaa041e01b2a4f5d50e43e5442a3f2a2f41eff1e44a4a552a1f29ef55d29ef5e50b0b5529dffcfe7e5dfcfebe544225e4221e3b2a1f29df1e40029ff29bf1e44a1529ef4a4a55d29ef55d6dd2b15fcfe120b0b55dfcfe7e5d6ddfbfe1eff9a287fe8fee8febc3e2441e2041b3286f03b285fdfbfe41eef9a284f009a283fe8fe493fe93fee8fedd0d41e3b295f291f1eaa9aaa293f290f28ef1ebf9a9a554a15292fc4fe1e9cd292f28bf55d55dd555e72b15fafe121edbdfafe7e5ddbe5128dfc4fe1,0x9921bef10e97a2bcf4a2bdfdd221e13e7991e40b0b4222e422441e2991e42bcf2bbf3a7ad23a5bd22881e21e43e262b6dbdbeb0441a1a00441a1a02b5ff5fe042baf9a0d5c1e01b1b9a9a0330a0a03b3b026af2c227f9a9a021cf511a0a0a2cd12b0f550b0b5522d922b6f2b5f0441b300e0b2b6f80e0b2b4f2b0f55d2e0b3080b0b882b3f991b4b4b300330e4b2b2f0d4b4b1baaaa04d03b3b02b3f3b4b4b402b2f3b00d4bd04b4bd]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1540 [0x76580084821763858021376c858018237658018e82376b858021374958eb0213758eb0082137658d908213758008213fc765879d421370448e1356040948e13576584a0821376584a18213758eb4a42137db580081357db5801813576db58413665842184d37042f2f13c9603d2f213c96063d213c960f1d213c96041913c960419213c970d2d213c96d80413c9606dd213c96097d213c968800821c960084821c9600848213c97380213c9601848213c97b80213c96069213c96040913c96002d213c9604220d13c973808b21566c808b4217608b0821665808b08217eb08b4213708b0821c96fae042136018213b1e6018f7d1356604f7d1366804f7d13606d2f213c960dfd4f7d13604f7d13c9668042281ea74fd008215638021ea56ca680213ea70dc21ea5606921ea5668018213ea76042281ea7600821ea66008421ea76ca0213ea76018213ea765800821ea7eb04213ea704f7e213c9705d2f213c9600821eac96e4e04213661dd041360f92f421561dd0413c96f8063d1356f868042813704171e35638f801356b8f801356f806913569cdf801813576f804281376f80081366f8018136f80413fc6a4df8041366f80182137658f8008137ebf804136658f84a4137a8d58041357f804184d35749f8013c96f800813c96caf8013c96f801813c960ddf80413c97f808b081566f808b4137f86808b4137f80413f1e6,0x62d002d2156bb4a00821574a00809156384a021395764a428c13762d0082156662d4213650d05a235650d0dc2156650d0082137650d018236650d018213750d018239560bc2f2160d35705a260d35605a2160d357cfe02160d3573802160d35760082160d376018260d36db05a135638db01356db0dc1556db0081366db018136d85804352c7d8586804137d804135c97a2d0420d1357490220d1357ca0220d13576804220d1370dfd4220d137008220d15600848220d157008220d1357385802352c7385868021373802135c97580181935658018192357018220d1357b85802352c799b85802357b8586802137b802135c976d85804137604220d1376885800821]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 703 626 [0xe3000e8a63e8001e51e01e51e63e53e0552e65e57e25e03e52e00dfe6651e8a1e71e03e51e03b3b2e3f663b2e03b0e09e67e503ee06855d655fdfe5663e0b1e8a2dbf0e56213f112e0f109d0d12dff199d90e46e92defd91c1f3049944662cdf62d6f2ccf5b210f44222e40e00e422009049964042cbf5b20df52adf1125ef12def21c0fc3fe4a3a87a14dff7fe4a7a7ad14af2d9f2d2f2c7fca237f27a0e5145f25ba2c6f7a5218f52c4f2bef5d2d8fd8fe52c3f2bdf586804a4a01e41e2fdfe822dbf2daf12c2f205ffdfe52a03302dbf52a1a05d5d112c1f0e1d12c1f205f441e7441e7441e2990e40e61fe1e41e2441e21e466990e40e61fe441e21e42e0ffe0e43a3a1e42e92e0ffe440e94c4c2e42944661e4992e44e61fe1e41e2441e299661e02d9f62acf0e46d7a7a2e62c0f7a82d8fd3e966881e2441e2a1e422881e788be7441e2447e7441e22d4f22d3fd1e31e3b2d2fd1e4652d5f1e2a1a1a1e42d1fd00995e42d0f2d4f448a5d2d0f20e4add2d0f1e85265d8a5d264a2bcfd8fe5cffed290e40e61fe991e488665e7661e71e2441e2441e2db2caf1212cef0eaa2e92c8fd4d442c7fd2abf0e93e42c6fd3e93e42c5fd3e9d9c2c5f1d9c9cd2c5f4a4a2b2bdd9c9c774a4a1e24a4a1e22c0f4a3a2c3fdd0e22c2f2e21bef5e72c1fdd1dada1a4113ffe3ffe5e467fe67fe99225e42291e42c0f2bff33dd441e2,0x221e82e6f43542e5f08800884431eaa1e1bdd2e4f3b5d0551e00]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1568 [0x82cb1576d942cb137380212d35660082112d37680082112d37c8bbca025654d0692156d80691395674e02281566cd804139576c069213957c8ca009156c8680409165cd04281560428199e5606909281566c040928157b8d68040913713d0409136684095b1364cca0091364c0409281668040922817b8d6804213754d002d215644d002d09156002d092815668002d091364c6bd02136bb6bd023566bd028c3566bd009135644dbb0082157bb6800821376800828c13754d008215644d00809156008092815668008091364c38021364c3802135744d380213957bb380235638028c3563802283956380091356386802133974c45d018136c80180915601809281564c0180913668018092137c8e4d02156e4d0228156e4d68021367aee4d0213574ce4d02136e4d0213643f645de4d01356e4d00913564cb802136b800913566bb4902137649028c137654d04228176d80428139760428170d39760692281397654d0421376c804091660409281660409281376b8d040913760409228176b8d0421376002d091366bb0082137600828c13760082281397600809136638021339760180913660180921376e4d021366b8021339745d0413a1e6040913a1e6040913fc64a0081915686d0082156384a021b957380ca2f213576384a021371ce62d4213574a002d0915662d0182156f4e62d0421577fd62d0415662d0409156,0xb3d6b8021376042313f13760422814ed760182134ed7604486ad1376c2d046ad137600826ad137601826ad13760082119e37c8ca86d0215786d0f1d215638082f021357c886d0182157638d902137041913fc605a213fc6380213fc60415d28156680415d13605a2141d3573802141d3570c6e15d135601815d135660415d1360992f415d1360415d13fc6ba78380256ba3868021373802135c43f76809bd21366ba780082176ba38021376bab802137609bd2136ba38d9021573802cb3562fd02135642d018135642d087d1356642d04136642d04cb13760082cb13760182cb1376087d2cb13742d680413642d6804cb137680082cb137680182cb13768087d2cb13742dd904cb157d9087d2cb157d9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 743 735 [0x11f4a0e3ffe9c310f14a4a3add6d3a55d7a552b2bdb30df1204f4e12e2bdb30cf1204f12b2b0bdd66dba0e5d5b0e5daaaa53d0e800309f308f44141f6d31fe6d223e400304f1e42faf61e0307f0ae42f9f63e0307f9a9a1a2f001e42f8f63e40e6306f66223e41e287e74e83e4307f002f7f5bfe1eaadada31e1b0e41a2f1e02f6f5bfe115bfe5bfe44d3eaa302f3e42f4f5bfe306f0e01d5bfe5bfe0a210e24a4a3e71e2880e20e2b9e73e4225e422ebeb881e21e4771e83e75e42e20e5bfe3e288e71e4223e71e422005e71e0305f55301f565300f561fef6304f1e42f2f600332e400303f02e81eaa0e8fafa0e31eaa302f5e42f1f5bfe0e85bfe1edb2fff5bfe0e81fdf2b2b7e81e3b1e44c4c6305f303f5d0e3b2f0f301f42e6f5e41e3b2eff300f0044d1e4302f40e02eef0e644d0e4d443b3b2edf2fff42e5f3e4dd65bdd551e4229a9a441e29e4223e422ebeb02e27e4226e70e61e71e41e23e71e41e21e41e26e40e640eaa2ebf5bfe1e48d552a0fdd52faf2f7f2f9f2f7f62f6f1a8f6d2f4fdd2eef62f2f14a650e24e8dd22dd774a4a1d2f1f9c2ecf0e2885e72f0f5652eff56d2f1f4a2eef68d1e9c2edf2ecf3e8dddcad556222ebfd9c9c7722661e77ad6d0fe60e70eeb3e21e7884e20e01e22eaf082edc4431eaa1e1b2e9f0881e00e30e0dd3b0062e3fca5054e72e8550ecb2e8f2e7f1a7fd0e8d1e03e211,0x6318f5b3a3a679c9c7d6dd316f68d4a7d63b2e9f2e9f01e80e30e03b9a062fef20e01e2663e03e2a1e0ca2e633e0a0e02e20edc9e71e01a1e03b020e03e21e5a1e0a3e2883e720e07e720e01e2314f642e6304f446630ff308f30ef31fe1e69e5314f52f2fd5313f309f312f141fe2fe661e530af2e4f04e9313f30ff30af2e4312f30ef9e4311f30df993e4310f30cfaa0e40a994a4a9c3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1610 [0x601801d136601801d21376f52f021366b8021351d7fad638021370421e33f36600821ed137601821ed36601821ed13760082111e376018211e366008edd1366018edd1366d804fb1376c866d042176044f2f136604228124d7600842124d76ca021324d769ce0413660421b9e376c2d04281376c2d66d0413760413ed324d7666d008216666d0082fb1760082124d660082fb124d76880082fb176008482fb176c2d0081366c2d008fb1376008fb13ed3763802fb1376c80182fb37601821324d76018e82fb376c2d0181366c2d01821376b802fb137a3d6d804137a3d63802137604d2f2136a3d6b802137a3d0082fb137601d2f219ad66018219ad66008219ad6602d2f2125d660182125d6604228125d760082125d6601821325d760408d28137600808d136601808d1366046f2f136613e04136613e0410c376042513f1376d80410c3760ee042137688008210c7600848210c76bcd021366bcd0210c376380210c37698d010e21376010ecdd2137644e0210c37698d01821376c801820c376018cdd21376018e820c376b80210c374902fb10c370082fb10c37a5d6d804137a5d63802137a5d6b802137a5d008210c3704209e1366041f2f1366880414d281760414da0d13768800814d16638014d213768801814d1376b8014d21376dce0421376042413f137b3d604482817b3d60084816b3d63802137b3d601848137,0x60a182136680d1821366d8018136688c80182176074d21366c8018482176790182366790182137601820b3668899018137601821361d76018e848137656d0182137601821326d76c8b802166c8b8021376b8022816699b8021376b80e821376b80213b976b885e021376b8076e21378ae6b8021376b8162f021376045f2f13663802106d3735d67800821735d6380213735d6b80213760eb2f213663cd0413663cd047ad137600827ad137601827ad13760b6e27ad13760082101e3763bd490213764902fbd13764bd04228176d80428151d760428170d51d76069228151d764bd0421376c80401d1660401d281660401d281376a3e0401d13760401d228176a3e0421376047e01d13663bd008213760082fbd1376008228151d7600801d136638021351d7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 794 543 [0x2235cfd29fe29fe7735bfd5e53e38fe667a7a360f2d2e7a55667a24e620e6221e8a5e7ca3a63a635ef22ca655728a0e6185fd0e6185f91fe7e6d3a3a91fe7a7addd567ad667ad622881e76358f56347fd5357f353f6356f17df66e4fe661e54a4a3a355f4a0e3ffe3a354f14a4a3add6d0e3ad0e3a17df6d8d5532afdd534ff34cf34ef34cf34bf3ad349fdd343f347f14a650e74e8dd77dd774a4a1d346f3a341f0e7885e7345f565344f56d346f4a343f8d1e9c342f341f3e8dddcad5577340fd3a3a1e7661e77add2fe6633efcad880e8a61e12e65e50dfe663e8a681e3ad63e53e8a116881e7334f252665d661e7133af213a333f1d339f3a7a338f71337f7a7a2e6339f7a80e4ad336f334f1e864a338f4a3a87a4a7a7ad3a3a335f333f4a4a2b2bd4a3a7ad4adddca32ef7a558a5d255332fd3a3a77d7a564a68ad4a7a32ef32df32bf327fcad94fe2e3a0dfe0dfe0ef6fe6329f326f7ad632afd31cf1e3a32df2e63e8a3e3ad2e61e3a32bf328f55d328f5e54a3a3a328f1e3ad328f55d6dd4a3a3a325f1e3ad325f55dd5e522881e70e8a661e8a64a4a3a3a68a64a3a324f7a3a4a323f6dd55caca31fe31fe6d1fe322f65d60e5321f655d61e5d5ddd31cf73a3ad3e277881e71ca14a3a31bfca0e81e3a2e8dca573a3a6caca742fe31afca4a4a88316f0e4acaca2e5bd5b7ca75b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 1553 [0x16627d0a413660a41913660ad2d2136680d419136680dd2d213667a0423667a0421667a0422817604192816604192281760a42281667a042137604192813760a4228137680d42281376d80abd1366d804281b9760428170db9760692281b976d806913666cd80413766c06921376d80411b3760411b70d376069211b376ed6d8041376ed606921376d8044ad1376044ad170d37606924ad1376794902137679ca021376490210b376f0d421366f0d44821376880410b37649025b1376889904281769904a0d137606e421366ca021361d768807b413764907b21376884cd04137604e84828170be042136604228126d76ca021326d76d80413664902ab1376010d08213767cd00821376c87800821760081913660a082136680d08213660082281b976d80081366008211b37600824ad13767900848217600848210b760084825b17600848ddd217688008481667900821376008210b37600825b1376008ddd2137688990081660e5d2136607b08213764cd00821376008e8481660082ab1376008a0e2137678380236678380213763802283663802281376883802166883802137638048216638048213769938021376380e821376380213b976380b9d21376e8d380213763843d021376c8d38021376380e3d213768cd380213762fe380213742e63802137638ccd0213732e638021376018e2d21376018191366018192137,0x182132ae652d018481357b4d0182136b899d021357b80bfd21357aedb802156aedb802152c7b88fd021357b867d021357c8b802152c7c8b80215c1e7c8b8e1d02157c8b8091d2157c865d02156b8e1d021357b8091d21357b802135d43f7b802161d56b857d021357b807b21357b80213522e752db8021357b802ab1357634db8021376b802132c76c8b8021576a2db802137b80210c357cedb8021357c8b8021571d76b8021371d7c8b868021699b86802137b8680e82137b80191356b80a021357b880d021357baeb802136b8066e1356649010d21376d3d0413667cd490213767ce041366c87a042176c8780f1d2176c804191660d2d1913666b0a421370a772f421366c80a42]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 867 662 [0xaa35af5bfe1e43a4ad6224a4a1e7d3a4a774a4a1e74a39dfdd0e22e822881e722889e70e22e822881e70e82881e722881e722881e7551e70e7a4a60e8a22dddd66391f38dfd38bf38ff8838ff38ef22d38af7788390f38cf22d388f77d37ff8a7a7a4a654a4a45fed37ef9c363f4a4add37df29fe362f4a15361f669c61e8ad387fddddddd387fd373fd6d66377f662f9f1e7a3a0e7a34ef3e68a8a618af68a0e63a0e652e68a8a66189f68a663a6656dd668382f591fe5d22381fd22d37af5e7381f37cf6637bf6d7a7a866ca26fe26fe22881e7ca5d379f7a12b4a2b378f7a0e2ca881e724a2655e49fe2b7a7a4a67a7a4a0dfe37ff837ef1e9c372f363f4e837df4a4a29fe29fe371f362f3e84a4a55370f361f55dd4a373fd64a66377f664a2e7a4a6650e65664a7a7a83a4a4a37bf186f66d0b84a84a6684a84a6637bf376f6887a80e3a6e80e6d80dfe66d5688668686375fcaca1e4a379f4a4a3a0e4a2b2b4a378f4a4a0e0dfe0e5bd864a2bd860e4a3a0e4a374f0eca1e80e2b314f0e6185f6358f1e6185f4e7a2eef6373fcaca6343f0e6373fdca0e6375fca1d1f0eca36ffca7a7aca376f3a3a31bfca5b5b7a376f2e7aca374fca376fca1c2f0eca36efca31af0e6d6d7ad6dcaddd5dd7a1abf2a1fdca36cfd0dfe2d2f132fdcaddb9fe0dfe336f17bfdca1aaf32bfdcad365fdaefed6227a235dfd9c9c3e77a7a,0x7e43e2a25c5cd3a5f43fe1e2a31df66449a004fb63a4f61e406432ff21ef0e63a9f9a03a8fd635ff3a3f0e4d1e9d1e4aaaa0d640035ef3a2f440d6409ad631dffbd632ff55465b5bfb400e5042a2a91fe01e691fe5e6d6d01af01af40e035dfdc4217f1e435cf6d35bf02e40e640e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 1659 [0x13738680e821372cd6380213738f5e021357380292f2135788380215dad738048215dad738872f02135738e5e0213576380213dad7dae3802135744d38021b957380228b95638019135638680213b97380a0213573880d02135788380b9d15638680b9d2137e8d38048156e8d38680213738021354ae73895e0213573807a2f21357783843d023573843d0228357883843d021573843d04821573843d680213742e380213573802135253f73875e43d021573843d0215957387bd01356387bd43d013573843d078e1357c8d386802137c8d02135dad7c8d43d0213573802133ae638021353ae738080e135678380e3d2357380e3d22835788380e3d2157380e3d482157e6d3802136e6d38021357e6d380e3d21373802135353f7380da2fe3d213738680e3d21372cd0e3d213570e3d2135dad743d0e3d213578cd3868021378cd0e3d213573802135f43f736d0182136d3d018135668018e2d2137c4e018135692d018213692dc8018213706919135668018191369cd018191357c80181915664e01913560a069213579cd0a182135701821394d60187e2f2135780d069213577a01821560181928156b2d0182136074d21352c7c8074d21566074d21357074d213571d768074d213679afd018235779085d182357018190b356c801820b5613d01821366801821361d78807b181357a4d0182136018e80b35656d680182137,0x60e5d213570e5d213571d7680e5d21368807b08156a4d00821366807b08213752d00848156b4d0082136b4d0082ab1370082f0eab137680082ab13738021323f35738d5e021357380392f21357385fe0213573899d021357380bfd21357388fd0213573867d021357d838013566c38021357380211b357883802152c7380482152c7a2d3804815638048210b57c3d3804821573804825b15738048218e1578838048156380210b357c3d3802135738025b1357380218e1357993802352c78899380156380e82352c7380e848156380213522e752d380213573802ab1357644d380213763802135ae7634d380213763802132c76a2d380213768838021576380482157380210c35738ccd021357ced380213578838021571d73804821571d7638021371d73800e2f21357883868021688386802137386804821699386802]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 940 635 [0x443b0cffecffefb664330f1e61e4377f6642b5f4008e91e6444bd6462c43cdf603b3ccf0e63c8f2e5b0e45b5b3b4400e3b40063b04d6d993b3cef63b03b403b44376f663cef2e4001e40e02e40044000e60d66d4d46004403cdf04d375f3c7f2b3f1e43b3b96e03ccf4d0e3b3cbf00e3b374f3c6f2b2f43caf2e4dd03b3bd5b5b6633ff45e631effb330f6443c8f0e5b3b0dca5b5b3bfbd1fefb3c5fcffe0eca3b03c7f5b1d3f2e5bca0e5b3bff0e5bebeb665b5bebeb662eeb5b3c6f5b65b1c4f5e6ca1e5b3bef66d5bdd6364ffb364f663b3b99fb603b64366f1e61fe366f403c4f01e43c3f40e0373f63c1f0e4d0e4d443b3b372f3c2f42eaf3e4665bd5d371f6d4370f4436ff3bff3b97e0d36ef3bef000e3b3bdf000e3b3bcf0e4d5bdd03b3bd6aa003b3b03b0403b00d629df3b9f5b03b3b03b8f0403b3b7faaaa36dfd3b3b1eaad3b00d3b62d6f1acf3b6f5b369f6636cf53b1f40e94c4c1e41e3b36bfd1e43b5f640143f3b4f6643b3f5b3b03b2f5b5b3bdddd2a2afbfb4c4c6fbfb36af66061fed441e2a3e42261eac3ecb3a7f3b0f1e2a3aafd2a0442eaa5e4363fdc404226f000eba0edcdbdb9e74425a5a441e24e42e21e4362f63aff43a1fd1e2a361f044229e422663e2a4055360f3aef3e467ad2eeb555e67a609a9a0d622edc3e0a3e21e70a0a4e22e9663e2a01af63a2f903a6f91e2a22edc3e0a3e2655d,0x2b4a1e2b7e5b4a2b3e9379f3d6f99330c0c090e3991e0c55d862b4a3caf5c881e1b8800e8d381e1b1e3a3c9f43fe0e52a4a0033ff664d0431fe4631ef66]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 1612 [0x37b2d0f6e2136684b0e211b37e4e4211b36e1d4211b357b2dd804136b2dd80411b37b2d0411b70d37b2d0692136b2d069211b37d52f0211b3576842159e367905a2356790dc215649085d2135752e790421370fc2f210b35705a20b35605a210b357037e191356f0d04138a5749f0d02135788f0d041357c3d85d421357c3df0d421357042e0e0b357790420cd35713d49025b137c4d4902135705a25b1357c868425b16b4e425b13613d79042137c4d7904235788c4d041357996804a0d1370d92f41356042613f1560dc2161d56ca68021361d7036e7b41357a4d8807b413788046e7b4137a4d026e42137886807b4137496807b2137a4d097d2136684e8211b3704e8280b56cde041356684e85b136016e421360419281560421133f35752d044828157042ad135652d7b41356b4d04228137b4d042a8e137b4d4902ab1374902f0eab13705a2ab13570dc2ab1357496802ab13736d008213678e1d008215792d008213644d00819156680081913600821394d67a008215600819281560a008228157b2d0082136b2d008211b37bfe0211b357085d0848215734e048210b57f0d008482157c3d008210b5700848210cd5713d0084821613d0084825b17c4d0084821577900825b157085d08213578800810b5634e0210b357f0d00821357008210cd35713d008213613d00825b137c4d00821357880085b1560e5d21352c7,0x4191394d60d2d21394d60d2d421394d72ce7a0423577aca021567a68042166ae7a042157d2e7a04156b5d7a041567a04dd21567a087e21565ce7a0421577aefe021567a55d021567a27d0415668041928167a04191567a0d2d21560d2d192815655d0a02281577a490215649019281560a04170d357490a0228157042281394d7d3d0428156091d4170d35792d04228137d899d041357d80bfd41357d88fd041357d867d041357634dd8041376d804132c7d80410c357d8ced0413576d8041371d7d87a04156d80a0428157b5d042815604281a9e567a04170d560a0428170d577a0692156069192815665d02281560a069228157d80691b9566c7a0421576c0419281576c0a422815704228139e576c06921b9576c0ec2f21357192f4211b357b2d04b0e21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 983 714 [0x4391f60e40e1b3e6f390f3e43e5f0038ffdc1eaa31e1b2e438efba1e938df1eba0e438cf3e438bf61e03e5f00e4dcdc443e5f3eaa3c3f3e438afdc3e4f0e066443e7f1e0389f63e3f4e43e6f3c1f388f3e2f3e1f1e0d1e4387f6d2e4d1e9a661b1b3e4fdcdc0a3e2f3e1fdd6dd1e62a26626e65e70e8a663e8a0e63a0e61e7a3d3f8e62a662a1e6ebebbe700386f663e93e0f00385f0e63e0552a5d3adf00e1a991e61e02e9a0e00e9a384f63def256f01a0e9441a1a1e41e2d383faa382f53a3ad3d8f381f011304a660e5402a54256f046ce74e2b1e2660e20e4a3e7603d7f0195fe01e90e13e4222a442eaa380f3ddf555b5d93dcf1aef9d91aef993d6f4aeb2b0e4a1e230edc2e0a0e05e2332e20edc1120e2b9e70e2b1adf88db3acf9e87e2afe2a0edb025c5c443dbf3dda0e83d5f31a1a3abf1132e9334a3a3a43fe4a152a2a51a5f1a5f42a5404a3a3a0e40e6aaaa5441e3ad3b0f551eaa3c4f02e81eaa1e8dc1edb3c2fdc9e81e3a3c0f3aff551e437ff600332e4fafa0e31eaa3c3f5e437efdc8833c1f37df881e3a3d3f2e62a0e62a0e63a0b0b303b3b1b003d8f37cf63a3993663930314ef03a0e4a3d2f1e66e0ffe3a4afa4a663d7f3d1f30b0b0d33660b32a501b1b441e037bf63d8f24ff30e04e40e0301b1b00d37af52a441b01e3a3d0f3e6fafa663d7f3cff3005fa6d24ff3cef0883e6003000e302e866,0x22881e2881e26fa00a223e46e7baba3eaf60e8a00a4439cfba00e0a334439bfd333e9f1e433001e439af600d04e4399f8a1e400a223e4398f65e41e21e42dcdcbaba1edc8e71e23e41e29e422396f3e8f395f67e4ce2afe393f13a392fd4a3a3a3aff3e420e5bfe3a14a3a3a3b0f31ff660e41a1a0253f664331f6631ff253f8a6331f4253f0a000a04]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 := dS 238 [0x36dd3d04136d3d056e413636dd3d042137d3d680413636d063d2136d3d063d13567a063d21567a0c7d2156c87a68042177a04215c1e77a060e21567a0f1d21567ae1d04215778e1d0f1d215792dc8ca0213792d0f1d4213792d0f1d2136cae0419136c8ca019156c868041916063d191356680d2d19136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 573) (nx := stop_x_5) (dH stop_P 1003 82 [0x1e41e21e49e720e5bfe8e72e2b441e21e45e21e41e21e42b68a4439ef8a3e439df600330e4300344d2a3daf1e4a3daf3b0f66224a4a3e23e48e72e822e04e20edc9e7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1672 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1623 [0xd350888041b0d35704e81b0d35749021b0d35700821b0d357ca021b0d35701821b0d35729d01821357629d04213729d6804213704213e1e689010d42135082dd04213578904211b3508042161e35789044828157890410b35789045b13578907b41357890084815638890213578901848135799890181357b889021357678890421308689042281308689044813769989041376890082137689018213758890448135085889008213508588901821350865889421375889f8041350858042dbd13508890448173508890082173508890aa2173508890182173508588942173508d72f0421735084947d02156647d0421375847d0421350847d04217350882e01821357042c13f13570421623f35733e04213570425ad1357042281c0d570409135649021c0d56ca0213c0d57018213c0d57604213c0d76804213c0d7042173c0d508c72f04213570421033f357db0413565c04481357995c041357495c0213575c00821357ca5c0213575c0182135765c0421375c68042137d95c04213508f80413565cf80413575c0421735085c89018213508e2e018213570421d23f5604210ae5604f913560421f23f9c35080422819c3508490219c357008219c3578fe0219c3570d6e219c357ca0219c357018219c357604219c376804219c37890d6e219c350889018219c35085c04219c3508a5e018213572a8901813572a5c041357,0x882a04281572a04a0d1357882a008156382a021357882a01813572a018e81357b82a02135762a0422813086882a0413762a04e813762a008213762a0182137882a5804135082a5800821350862a5842137882a041735082a00821735080421c33f340d71de0421340d7042223f1340d7780421340d7042281340d749021340d600821340d6ca021340d601821340d6d90421340d7580421340d704217340d72a01821340d71bd042281571bd0182135761bd0421371bd68042137042131ae6042e13f13570421523f357fce0421357042b13f1357ca021368d5701821368d576a4e04213704213153f602a2f4213570421b23f357490d5d213570d5d0821357ca0d5d213570d5d1821357a1d018213576a1d042137a1d6804213704213cad69ed042156042151e56042281b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1672) (nx := stop_x_6) (dH stop_P 431 2540 [0x33ee7c5e5de311bf11bf3307ee5355d01ee57e41e1a3eac447e5d44e0a553e453a3aaaaa5e42e07c3e9a44d43e0d5e41cef1cbf0e055aaaa011288d8d1e16c4e4a12e51afe81e5885d03ee1288d8d1e16c4e2b12e5681e5885d4e11c9f01ee1ea10330302d2315bb550d114e0a0e06e57e35e57e6be0a2e0550e06e506ee8a2e015ee1dada1e91e4f8fe1e41c5f1c2f11223a3a5e4d341177335e7330e1444e20e155331e0c7e54e33e0c0e50e4d5e42a2a33d1e33e41c4f1c1f553953a3a66445e36e90044b4b55441e96e52e40e1a3e90e58e42a2a1e4995e41c3f1c0f550e73a3a4e40cfe6e90025a5a1d20e15d5d1e16886116b6bf7fe1e101ee51d20e15d5d11baae16886116b6b1bef1e15e5baba2e131ea8822408031ee6bdada1e4dd10e41e90e7dada8e41220e1ea1130c0c4ba11220e1a21a229a9a6e5660e9a1bdf41e2fc1a1a1b2f9a0e55e10aee0a1e00aee54e12e4de12e32e5d0aee531eefc00e310a054b00e310a054b1e51e3555e35e54b4bdd3e5dd1e53a3a51e32a2a4e32e1add3e4bd4be6fe1aff44b4b0e52e71b1b0a7eba5e5d50e4b222e74407ebad4b0e57e22e74407eba5e5d5d254b4b2e7440779a6e5ad4b2e55e268865e15d2e51afe250e21e1be768865e15d2e562505ee7221a1a455221a1a4553221a1a40e37e46e51e45e90e59a9a3e59a9a0e21e9a0e24e6a11331e27efa3e313e20e1,0x8f122f0e32122f122f44eaaf9fe3300330e00fe0e321e31e21eef203e733d231e2000e20e122331e2d110e32e8222e0331e2337e733227b20e11ecefe5e31e6a1f2f5e6a5b5b1e7f1ecefe1e2f8d7fe83e31e6a1ecefe33f8fe8e36e6a1e3bd0e3b6a1e6fd3b0e6a63bd2e3b43b1b6f0e3b3e03b6a3b4d49a2e0d2001e6a0a0e01e5f11ff0e0211ff11ff1e9a40e1a7c1a1a001eac3e70e40e1a1e01e19fe4e20cfe1a1a9a1eaa01e4fd9a0e069ad61e01d1f0e9a49a1b1f0e9a01e9a4e022ca55d16d11e8f4a3a3aca61cff61d18d1122881e7f811ef11ef1e5f1e1f10e4a2e81c5f0e16c4a6e14a4a1e24a4a21e14a4a8e26b14e788d0e4aca55dca1e0f552eca1e81c4f5e6fe0e4a0eca8e5cad22dca50eca1dff550eca651cef51c3f225220eca8e51e2f1e1f21da3d7bd1e0f52a0334b4b21dff0e52a1a4b4b1d225d5d1d7f1221e11ddf2e11dcf3e105bfd1d1dada1dbf1dbaba0eead1da88022d7fe0a011df9b22a5d30d011cf92a5225ba92a50e25ba955ea0e1ea1120c0c9ba3221e55e37e507ee0d02ee080e7a52e8a6111d7f1e8222e7a00ee5d1ea03300330ea880559a9a2207e44e53e40e1a1e0d01e51e8cfe0e16e40e90e31e92e42e5048e50e12e4119e32e50447e23e46e70eaa8e30440e53e20e8eaea7e43e91992e451e4044c3fe1cdf41caf010aaaa922eaea3e4d33440e33e451e01cff1ccf001aaaa,0x3e7d7722881e2ae12e26cdbdb6dbdb0e51e2d774eea2e4de1a2e32e1ad0aee2a32e78e32e42e1a0445e21e7336e47e32e1a0447e21e35e77e30440e53e2331e18e31e12e451e40445e11ec1fe3e45ec1fe1e0a22d43e0ad3e41ecb2e44eaad41e03e4cbcb1e00e21e7a0e4a0e21e11e23e7a4e7d775e60aee0a1e00aee2a4e0a5e6be05e21e60e30e00e23e61e01e32e5a2e0a2e00a0a1e07e22e27fe3e49e27fe0e4d5e40e32e40e0b1e47e96e0b1a1a0e71e44e94e26e40e9a2e40e71e48e95e2771a0e5a1eac1e260e7209f72e9a2e5a1fdf9a0e24a110e4a2e21e4a220e4acaca20e55e7d7718ee2dfe5eea1e3de1a2e32e1ad0aee2ade11fff0e41fcf405ee105ee3be6be0206f9e0a2e00bee13033208f3310a01a5c330013d1e3202f31a111a1fbf7e1010e3d0e31133d32e7337b0e5a0e39e21e27fe2e30027fe3327fe27fe327fe27fe1e30e27fe338e27fe5c5cd27fe3e1add2e1a1e0b2e3000b330b0bd31e0b1e30e0b330e1ad0b3e5cd5c5c8e0b2e7d4220a0a2e71a5a5a1e1a3e5a7e2d1ad21a5c5c2e7d4220029a2e7d2e5afc3e5ad5c2e1a7e21e42260e71f8f75e40cfe2e90e24a4a220e4a0e26b4a4a6552e7d7711ee37fe4eea2e4de1a2e32e1ad0aee2aea1131ebf07e41eafd0e7eaea14e31eaa1e35e0eadbdb0a0a0d01eaea1be3001eaa2e0a1e00eac01e9fd0e0aaaa00e3220e310e0a006a6a001e,0xd3b1e6a3b222fd6a6a3b3b4c4c3b3b219fd3e3b43b200f0e3b1e00e6a3b3b4d49a001e6a0a0a221f12bf4e9a1fbf0e01a1a1e01a0e02e1a0e0779a9a001eac1e21a52e9a4e2fc1a1a1e6a9aaaaa1e09a220fd009a9a669a9a217fd3e9a49a1faf0e9a01e9a4e0225f4a3a3aca26621642fe8d88223f812af12af221f21ef12e4a2e1d5e81e10e0bfe1e18810e4a0e20e10e4a4e24e12e0bfed81eca4a55d0eca21df2e0bcaca1e4a0b4a0b0e4a1eca1e0b2e5bdca22dca5523ecb2cb2e2550eca2e72e5b21ff21ef1dada7b7b301d21df5b0ffe033022fe215f0b0b0e4b3d122129fd2e21e10e20e10e24e1064f1e7da88021cf0a0128f3110310ffe5bd03d0126f0efe214f4b4b990b0b4e2b3e77eaa6e7111e2b0e24e2b3e1cadbdb6e2a1e72e2b1e737112e2b777e2a331eaa4e70eaa3e3caaaaa0e1a3e231eaa77110e75e313eacaa1a1eaacaaaaa660e21215e3ade305ee2a0ecadae1a2e2b3a3a2b1e301eeca0e1ad9eca5b5b2efa215f2a214f2a5eca0e3a3e73b3bac9e1a05ee2ad2e1aca7e1a73a3a3e79a9aaadecad2eca1a6eca5b5b779a9a2a1e25eca0e70eaa223efad773e11e25eaa0e20e2ad5e22dfe772e1aa330e23322e10e2a0e22e137fe0e733aa5e12ad2e2aca22abe79a9a221eac3ecb5b5b1e9a1e20e1a3eca5e4223e4f9fe32e23e42260e7210f75e47c1a1a1e0d03e2882212e26c4a4acaca20e5,0x30a0a006a6a00225f12df0e3208f331aaaa7e04efa1e0a0e0224fd112e3207f33103005ee0fe22bf1e6a5b5b223f0ee0fe821ff821cf81e6a6e3202f332e6a7e36abe30e3b6a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1580 [0x8584482173508580821735758aa21735758182173575842173c9758f84173575844b17357a8580421375804211a3508580490d213508580082173508658421737584a42173508042173c9708b42173508042173ea508f80417357f8042173508980421a735089800827357980aa273579804211a3508980422873508980082173508980182735798584273570421e97570421e9735080421759570421735950804f91735700a2f4213572991d4213572904191357290419213508b72f0421357d829041357294211b357042ebd135704482ebd135082942ab13578829008215729008482157290084821350838290213572901848213508b829021357629042281308629008213762901821376d929421370421c23f3572904091357a72f0421357a829421737294211a73508294482173508290821735729aa2173572918217357a9421356a94217357a929421357290421a735082900827357290aa27357a9042356a904273572904211a35082904228735082900821735082901827357629421737a90421357c8ecd0421576ecd042137f4d042135792e01821357042cb13570428c135704228178d5704f9d1356ca021378d5701821378d5760421378d7680421378d72904f9d135750d0421357f62f0413565829008235758f82904357582901823575829427357f829041357d4e018213579829082135798291821357,0xb8021735709d02173576b1d0421376fa0421376fa0421730860421382d7604211a37604211a73086c80421730860422817308688042173086044821730860490d213760490d217308604e821730860082173760aa217376018217370421f2d737a8d9042137fad9042157d90082173508042173fc7091d421357f4d042735704241d735779d042173508ba0082173508ba0aa2173508ba0182173508bad942173508042184d357042184d73508042cb1735084c0421737a80421339704211b35704211a3957bb04273570428c7357040917357040921735080082173395084a00821735084a0aa21735084a01821735084a421733950805e042135705e04217350850d042173508db0417357a858421737584211a735]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1672) (nx := stop_x_6) (dH stop_P 557 2157 [0xf55250e21ecb2252522ecb0e88fe8e522882211e21122888e79e14e22e1323882e50209e21e44e26e80e201fe01fe1e41e14e4be14e41e15e52257f1e5a2a255f1e224bf3e7dd0c0c4e7fe9254fd130f50e90e1b0e4252f247f2e40e20e41e0c245f1e22e70e42e5250f1e21eaea1e72e42e144d1e91e5d0e4d4d0e4d2e91e7d442e2dd1d1245521d0e7d0e744d3e5addd2522d247e2442e71e48e95e2d1512ff23ef2a0e0b55d12ff5540e5241f23df0e522d12ff553e723cf1e29e15e5d0aee5d882d2e15e51eea110e788d1e15d2e5d25be71d0c0c4237f1e2321d1512ff131f21235f22a51b4d12ff236f130f45234f22d12ff1e512ef0e75520e52233f21ecb1e2d1e15d1e2232fce788d1e15d2e5d255d0e1d0e74412e23e15e566336e23322e10e5ae20e33e74e820e6220e11e22e7ade50fee20fe445e5440e5444e90440e7c1e51dee05fe13ee04fe1e73e4230f335e43e20e32e71e3d3de1a2e32e1a22ff42edb22ef1122df2e81e25e1a2e56e40a1e3b1a3b3b5e5021e53e42e76e401e9ad9a9a0a1e403e47e244113e22e1d4a4a2e5ca25880e21e1be8113e22e1d2b2b2e56258807ee71e44e26e80e2121e40e14e8a0e08e57e05e506ee8a2e015ee1994e53e40b0b431e47e731e9440e50e744990e7afe4e42201e244be7448e77e4114e9771e41eac6e72e9a6e92e2995e45442e53551e45e27efe7efe5055,0x1e28afe1e7322e92e70e43e2112e92afafe0e2ea0e20eda287ffafa0e2282fda22eda0e2a1e2ae1dfed0c0c428ef2628af0285f331aaaa028dfbabada32e1d22fe51b4c4fe135f274f40efe289f286f284f5280f4b2d0e2d134fd1e219e7ead933e1dfe0e744d5eda2ad2e2ad249e7d640d0a440332fa803313d5bbd1b4d21d0e76b0e733aa1e7dd1a21a22d241e2d5e7931199da11221a1a9baba1e12d1577fe02a0e0b55d77fe55274f577fe77fe1e5bbbb4e522d77fe555e705e21d152c026cf3326dfaaaa000ad1577fe26bf3268f2a5d2cd77fe4274f5272f26af267f4b4bd422d77fe555e726ef269f5022265f1e5a8c0e5255d03ee71eea1e182202efa4e5a2e50255d7e2ea668808033885d505bb1eea110e733d0e726bf3e15d2e5d20e5d255e2ea1033d233d2d5bb5d54d1eea110e733aa0e7d5e15d2e5d20e5d255e21e43e76e41122332e45e2441e20e42e21e44e26e80e25a5a1e40e8300330031e47e76e41130e42e21e425afd0e423af64d8e4d4e9221e41e21e622e4225e13e71e41e1323d25ff2252206e1344260f221e42e20e11e4880e43e80e4399003e91e0b4e40b0b1e42e90e0b0e93e0b1e900e939939d1e90e0b403300335d342e9259fd0e4239f64d1e44e92c9e42901a1a52044258fd0e4238f64d4e49a0042c6e4d15132f211e21210b0b55d132f1e8236f0b0b2e822fe2e0b0e132f8e5d132,0xfe50c2f4a7a7a4ad2262c7f3a6f0fe4a4a221e4a0e12e4a13ff2bef1e13ff28dfce121113ff2c2f28df2b9f2113aca2bdf0bff688655dd3a4a3a4a55dd3e70fed70fec4fe22fec4fe5236f570fe70fe22fe2b7f22fe550efe0efe2d260ecb22dd70fe0e55e22b6f3e72d26d20ecb22d2dd70fe2e53e25ffe3e72d2d1e11e7122d77dd13df2522d261fe9e722fafa22ea1e2eaea2e21eda0e2a0e25eea6afe0e74e2883e74e8fa880d00efe2b4f3044882eea60e78805eda2ad2e2a0207e213eecc22e89e721e84e7112e89e2da88aaaa0a0a002232a661b1b013bf2b1f07ff2a5513af2adfbb8c2a55139f2aff55bbdea0e8a013298f0e1663304e13d2e15d2e50d55d7e1ea0e1d15d5bbd2ea0e1d1545bbd4423363eda2a29df2e2ad265e247fe29eea113e22eda2a4f2da2e2ad22afafa223efa669eea1cee08fe2e703e22a3f21e0a0e07e230e2d29cf7e739e23efad29bf3e2d3e71d0e76c0e73322d04e7d223dfcfe1a20a22d201e2d5e7da2b2b002239220a0a0dd0efefa6633030dd4bd51b0138f2a663d04e8fe4b2a554295f5a2a554fbfe2294f5aea661b1b0d111e46e12e45e15e5ea0e5432ea0e50d1121eea1e103302e5d2e50d55d1128bf128bf4e12293f1e5a137f291f1e2ea9e7dd0c0c4093d0e135f274f0e90e1b4e4bbbb4e42e70e422e403e21e741e20e47afe22e403e22e70e41e20e1dfe3e22e70e4,0x6dddd66d0d4d400ddddd2d6fd275f2c09a09add2bcfd0e4275f4238fbbbb06fed4045500e099fd51e2a550e7d2d55d6e5a557afe3e2d51ebb0e520e61e26222e7aca660e53e7d7722e4a141f2c0f1e26112e4acaca80e5be822141f2c3f670fe52bbf881e211e4ad4a4a52522ca268822d22d1e71e28811e7ad7a7a12e7a51e6ca0e8a60e212128ef237f0e7170e6228d18a6570fe28ef2baf220dfe91fe2bffd70fe50c4f228d18a6570fecbfe87a4a12c8f3a7a7a2287]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1674 [0x30888fa042175088804211a750888c80421750888042281750804212ed73508042a0d1735088806dd2173508a804482137a80448217308fa04482175080448211a7508c80448217508044822817508e0d0421357e0d042173508e0d04482135080421d6d357044821d6d350879042173508880448173508a8a1d04213788a1d04173508042173cad70421769e3508042173343f508a80490d21370490d481735081be04217350804d7e2173508a89904213799042287350888990417350804211cd7350804217361d50857d42173577b4217357a804e8213704e82287350804e84817350856d04217350804f5d2173508a80082136a800821737b1d0082173508fa0082173508008217382d508008211a73508780082173508c800821735080082173b950800822817350888008217578800821735080084821757008482173508a1d008217350800890d2173508990082173508008e821735083a0213563a0217357380217357a80aa2136a80aa21737fa0aa21357fa0aa21735080aa21382d570aa211a73508c80aa21735080aa228173508880aa21735080aa482173508a1d0aa213570aa90d213573c0217357a80182136a801821737fa01821357fa018217350801821382d57018211a73508c801827357c80182173508018273b95701822817350888018217350801848217350801890d213579901827357018e827357,0x421735ed7a8fa042137a8fa04217308fab1d042157fab1d0421350804e7e2173508fa030e217350888d042136bb04213570404d13560a042135788d0421737a80421382d70404d173576a041356a804211a37a804211a730804211a82d5704211a382d508fa04211a35086a04173576a0411a735086a0421735080411a7e9e35080a7d211a73508a878042137fa78042157042112d35789d421735710d4217357a8c8042137a8c804217308c8b1d042157c8780427350804213b35704213b73508c804213b350804e2d2173508c80f1d2173508a804213b97042160d35704211ab9570419173570a421735780d4217357a804228137a8042281730804228182d570422873b950832d042135732d04217350832d0422813508c80422873508d80417357d80428173508d804217350804281770d3508069228173508a888042137a88804217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1672) (nx := stop_x_6) (dH stop_P 744 2479 [0x314f5a312f1e5a30ff2efb2a6efb22a22a2e25a5a2a1efb72a72a5ebafbfb0e53fe770e53fe231ef231bf3e5a30dffb0e2a5e263e720e9a30af3e42c3f148f220e148f3e42e9a0441e24fe00220d148f22309f24fe0e36fe5d0e7664e401e5ad5a5a0a1e43e2d6224d5a308f0e36fed622305f35fe35fedbb8cd622dd5a304f0e5dfed64aaaa4b4b0a0224bbdd69a009ad2204b0a779a5a5a0e9a3e260e7d72e9a2e5a0a9a0e29a9a2eba2e9a3e5a0eac4e9a2c2fba0e20e4b6dddd66d0d4d400ddddd27bf2c09a09a2c1fd0e427bf4242fbbbb1e75fe43e75fed522f8f22f5f5a2f2f5a2eff1e5a2e7f2efb2a3efb22a22a2e25a5a2a1efb72a72a5ebafbfb0e4cfe770e4cfe2301f22fef2fcf6e5a2e5ffb2e2a3e263e720e9a2e2f3e42c0f146f220e146f3e42e9a00e406fe4400220d146f0e22e1f2d5f05c2fec2fe2d7f5d0e7664e401e5ad5a5a07fe3e41e2d6224235fe2d5a2e0f2d4f5bbd145f02202f1f2eef002ddf0ec2fe2d3f0aff2bff145f22442a2a22ddd2e8fc2fe1e35fe55d61e2fdfe0aff4d5dfe5dfe0e735fe1e201e200e2d2e5a099f2d6f143f2142f5e2d622d35fed5a2dbf5efe5dfe5dfed640d1a02ebf4b0adf022422e8fbbdd69a0d01a2e9fd220d24b0acf9a9a2eba2e9a3e5a0eac4e9a2befba0e20e4b1e7d2e5a2daf4b24b6e7d03e5a4b2e20e5ad3ebad2e5a2d9f4b5a2e4b2bdfba442255,0x7f0a02e9ffa2b2b0a0a02e8f1ead4b5d6dd0a0363ffafa35df3a35bffafa359f355f3a34bf3a348f0e2a32bf6efb1efafafe2afb2e0ffe0efb2efa0efe2a0efe2e3a1efb62a2a0e0efe36bffafa366f2a2a35af358f3a351f3a34df2a2a33af338f3efb329ffb291ffafe291f2a255f2afbfb0e0efe2a0e0efed6369f0334f00efed8836fe36fe4fa8d1b1b4044fed0efefa803365f29cf4bd24fe1b435ffd66d3d4b333f0e36fed630362f1b0324f30885dfe5dfe44fa663d1bc2fec2fed9bfefa66330304bd35fe1b143f143fddd6638d4b1b0323f5dfe5dfe6d3ad1e14df2e0ffe3350f2e4b34af4b343f330f3e4b322f4b2c8f14df0e484821cf0e4b03034b354f4b14cffa66330354f301b0030314bf6d3ad1e14af1e0ffe14af3e4b334cf4b4b347fd3d34b354f342f32ff3e4b321f2e4b2c7f14af0e90b90b4bd7fe4b4bd66330d03d3d3341f0d2bd4b332ef9a0efed0b0bbbd9d2bd34b4b32df9ad5bd03340f1e4b0b0bbbd99d5bd35c5c1b4b4b1bd1b31fe31fe1bd2e1b4bd4b31fe4bd1b1bdd4bd4b1b31fe2c6fddd31fe2b5f1b1b299f1b278fbb1b21bf4b4b1d9f31fe1bd1b00e1b24fe24fe01b1b0ebbd4b4b1bbb1bbbbb31feddddd31fedd1b1bddd27cf278fdd4bd4bd2c5fd0e1b27cf1b243f8c8c2ebb1b1b6dddd4c4cd0440dddd277f2cdd03b03b2c4fd0e4277f4239f8c8c2cd2cbbbb442319f2317f5a,0xfd323f5fa391f3a3afafa375f0e3a35bffa3a3a2f2f1eda38ef22fa3afafbfbfa0e2acefa393f37cf3a35af3a314f390f22fafb2a1fa2b2b39fe1b404b0e2d63aa010a04b22fa2b2b0a0a02f1fd4b0e2d6830374f10a04b22dd337bf0376f0a054bd42fe83036cf0a054bfa88aaaa4b4b1a00303538bf389f1fa0e3a371f11380f2236effafa3a3a359f355f3a3a2eff1e3abeda38df38cf3a378f384f22377f358f3a312f1d2b39fe32214ef9a04bd630aa0e20a04bd603220a02eefd4bd6d03370f0e20a04bd353fd2edf2c9fd1eaea1133001130e39fe445500223ddd311f3357f0e39fe321ea0e717739fe39fe22114e737ef2e5a31e5ad352f525220205e23a10e39fe339fe37ef356f0a0d8a8a02ecfdfa8800d354f0a003137cf0e5ad351f3e237affafa2e5afbfb20e2a3e72e1d2b2baa350f1a9a11372fd3376f1eea110e733aa5eba2a34ff2e2a310f22a7e2d6220e39fe0376f0354b0a0fa839fe39fe002254b1a45a378f0e5afafa377f3e5ad34df5a5a55a5afb5acedad2b2baa221234cf1a9afa2b2b39fe1a404b5d639fed0a0375f2e5a3a34bf1e2373ffafa2e5afbfb20e2abe7374f4b4b0d2b2b0d34af0a02ebf7b7b372f0336cfd66331100336cf0a054bfa8133aa0e254b0a02eaf0e21e0c95e25e7d1e5a1e0c94e2335e25a371f2e5afafa36ef1e5a3a348f5a5a1e3abeda370f4b4bd2b2b0d221234,0xf0303db8fed66d30a0b8fe3c5f1d60301a1a000e39fe4b5d65a5a376f39fe0a0153f4bd66d4d4b308f333f5fa0e2d363f2240fe4e5afbfb20e2a9e70e25eba2e43acf4417ee06fe220010e47e20e43e70e44e2005e2fa20efa38bffafa152f2f8f1e240fefa3b6f11fafbfbfa0e2abefa22152f319f2fcf3bbffb2a60e23eba1e21e00a3b4f0dfa66362f0a44c2fe3aaf1eaea0e70e3271f0228840fe40fe392f38af13d31d13d361f5d5050d0d2f7f2cbfd22440344dd0e288d1d318f54b2fbf400e30a0a02faf223b5fdd2b030111a1a02f9ffa661b1bc2fec2fed5fafa220efa23a1e5a3b3f5a5a2a2522fb2fbfafa223aef1e2ea5e77e69e0a2e0550e06e5d203e23b2f21e0a0e04e2d0e78b0e73322d02e73a9f4e5ad360f1a20a22d20222f6f2d5e2d1e736e7d35ff3e235e2ea1e7330e535ef6e2fafa0e2fafa391f389f13a5f39cf39af3a399f136ef92fe35df92fe2f5f2e92fefb397ffb0e21210e7ea1e40fe22fa3a3f5a92fe317f2afb61e2d3e4d335e41e2fa663dd0a0143f288388f88d2f4f1e841e8112e80011331130080e53e8fa822d316f41377fe77fe5239bf398fd396f033100afa661b1b0c2fec2fe6dddd66d0330dd279f262f8bfe35cf2e8bfe0315f8bfe8bfe2f3f2cafd0e4279f423af0303d8bfed663d0a08bfe395f1d42fe42fe301a1a001134b5d65a5a36cfd0a014ff4bd664dc2fed4b2db,0x2e2a10e7fafa05eba2a36af2e2a0208e2fafa38dffafa156f301f1e240fe22fa3e1f11fafbfbfa0e2abefa22156f31ef87fefb2a80e23eba4e23e0fd3dbf2dd369f8fa41b00a3d6fd2b39fe30e39fe1a1a9afa8d1b1b40500ee32e2a300f1aee2a18ee07fe0e32e71e33abf3de1a2e32e1a2fff42edb2d0f77d2e81e25e1a18ee03fe2333d7f3e5a2a368f2e2a31df245e2117eeafafa1e23a1e5a3def5a5a2a2522fb2fbfafa223aef2261e72d0e7d0e733223d9faa8ebad367f1a21a2231cf247e206ee8a3e62cdf5e6290f27afb8fe23bf09ee01e2fafa240fe393f38cf13d4f3cbf3c9f3a3c8f1377fa0fe366f2ea0fefb3c7fa0fea0fe2fef0e2121293f257f7741fe41fe1e87fe22fa3d2f5aa0fe31bf2afb293f622d2d3e2d5a5a3caf0e5ad3c6f3e2d6d0aa35a0a0d365f1b42339fe1b42200a6dddd66d0330dd27df27afb8fe364f2eb8fe031afb8feb8fe2fdf2ccfd292f290f292f27df256f244]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1635 [0x8213508985808213579858182135798584213c979858f841357985844b135758a942135798a942135798580082357985808b4235089858f80435758a9042357985804228350898580082135089858018235769858421379808b421350898f80413570421e941d57990421e95704e821e957005d21e95601821e95660421e96680421e96580421e957c80421e9570421e9b95700821e95660421e9370421e93957580421e9350898005d21e9579801821e9579858421e95798042281e95089800821e9579801821e935089858421e9350862e018213570408e1356bb042159570c9d2159560182159566042159668042159658042159577804215957042281595700821595601821359576042135976804213597d904215957980c9d215957980182159579858421595798042281595089800821595798018213595080421e959570421e95604ce2f13567804f9135704f9281357008f91356018f91356604f91366804f9136d904f913575804f91357018f9213579804f9281350898008f9135798018f9135798584f9135704f91e95604f91e935704f91595698049b2813508980089b1357980189b1357985849b1357049b1e956049b15956049b13595798031d22813508985831d21357031d21e956031d215956031d2135957031df91356a80421b33f37a804213243f7042135ed6042141d357010d421357a8b1d042137,0x580184b1357658044b137044b13c9658044b13c9746d044b1357044b13ea5729d04213c975804213e1e75842ab13579810d4213579804e2d2135089804191357980a42135798d804135798d804281350898d804213508980428170d350898069228135080422813b35089804213b3508889804228150898042a0d13508c898044821508980448228150898790421350804211d13570448211d1350888989904135089804211cd3508987b4213579804e848135089804f5d2135089878008213508980082281350888980082157980084821579800848213508989900821350898008e82135089838021357073d2135698073d21357c89801821350898018228135088898018213508980184821350898b8021357980b7d21357698042281308698008213769801821379804091357985844]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1672) (nx := stop_x_6) (dH stop_P 997 2658 [0x72a2a0e75e313eacaa51eaa10feaaaa40df40af22407f268f21212e82a2a501ee30e10fe1e5d5e10fe2b2b40cf55409f2e8406f5267f2e0b1e10fe52a2a3e79a9aaa0eba2e9a1e5a1e10fed2e10fe53e10fe540bf55408f779a9a5405f22265f22ecb1e10fe288d5e11e5d2e5d6e5404f0fee1288d5e11e5d2e5d1fee50e70eaa222e81e13e2a1e25eaa0e20e7d115d55d25d4e73e12e2aaa330e23322e10e50e20eba2e9a4eba2e9a3e5a0eac6e9a9ecbd1510feaa3268fd0aaac0b0b55d10fe553fdf0e510fe10fe1e53f9f88330e8267f50e5c1e10fed10fe1e5d10fe557e73fafaa553f8f9a55265f220e5cd10fe1e5d4e28ebad220e13e788aa9e15e5d2e5d0cee54e11e788aaaa886eaa2e5d83e53e7f0eacaa03ee11e3de12e32e5d0aee5d155c03eefd300a0b0b55d5c5590e55c5c1e500e83edf0e84b530b0b1e5cd5c1e5d5c557e700553eff3ecf1e2fc5a5ad5c1e55e96e5ad225e10aee0a1e00aee50e13e7883eef9e15e5d2e5d0aee54e11e7880288d5e12e5083e5d855d7e1d15efe5efe04daa00a448e22e5d225e106ee01e3c1e00aee54e12e49e15e53e8f1e50afe0afe0cee55e17e45e11e53c3c43e5d1e4ce13e788aa9e15e5d1e5fcfc0cee52a8ebafafa0e2a0e79efa2a2a3e72e3ad73e3afb72afafa779efa5e60aee0a1e00aee2a1cee1bfe19ee14fe22d36bf1e287fe4e5afbfb20e2a3e26afe77,0xe23faf5a5a000e5ad93fe1e5d7e744e2d22d1593fe3daa000a0b0b1e5d93fe55429f0e593fe93fe1e5388272f53f9f0b0b000e0b1e93fed93fe1e5d93fed2c5410f04aa0d5d544d447e5bc1e4427f5a5a000e5a06fe06fe0e54e12e4de12e32e5d0aee53e47e734e5abc440e53e22e82a2a501ee30ebc1e5420f5ebc2b2b425f55423f2e845270f2e0b1ebc52a2a1e72e40eba2e9a1e5a1ebcd2ebc53ebc5424f55422f77445421f2226ef22ecb1ebc28841ef5e11e5d2e5d17ee528841bf5e11e5d2e5d1fee5113e4d20e5440e21e10e2a5e43320e12e40e21e45e734e5abc440e53e20e4772a2a0e45e31412e451e4bc4441ef41bf04426bf21212e82a2a501ee30ebc1e5d5ebc2b2b41df5541af2e84526af2e0b1ebc52a2a552a2a57e45e9a07fe43ebcd41ebc1e441cf419f044524454269f0e2886288d5e12e5ca83e5d855d01ee10e2886288d5e12e5683e5d855d07ee11e733220e11e21e13e2a2e21e10e50e20b0b55414fbc554550e1b1e5088270f530e0b3f0f0e0b0ebc0e0afe1e5dbc557e70410f526ef223f8f0e5a3eff0e5adbc0e58e44e2d22d15bc026bf271f33eef41b0b0b55dbc554550e1b1e508826af530e0b3edf0e0b1ebc0afe0afe1e5d2cdbc0410f55269f9a3ecfd4e11e788028835e12e5083e53e8f855d5e10e40e131ee3c5e10aee0a1e00aee5331eaa6e7aaaa4e5a10feaaaa0e53e20eaa7,0xf1e240bfcbcbcaca0ecb3dfe3dfe8e522881e2d7e7437f880e31e23310e01fe11d010e1a1e19254f99be4429f44274f3fdf991b252f4450f1e49e269fe69fe2250f2244de7453f221e471fe13e96e2452f2245e96e2451f22445e2d0e7d75e4d0e9d3e90e25d9e7431f428f11416f41e23fcf0e13f1f0e13e9f0e5d51e20b0b2e52a44ef844df0b0b274f7e5241f44cf5d44bf3ffed3e29e144af225d6e71e12e2ad882d122e10e52e2d1515bf446f214407f235fd15bf445f15cf274f552a444f8443f0b436f4406f991b234fd15bf0e52e2553e7421f45405f1ecb69fe0e5233f0e2d115d3e243cf435f2e2404f3e1232f5e7d1204aa000a0a4413ffed1e2d0e73e12e743bfaa10e31e2d410e1a1e13310e9b113e81e24e0d20e0a5e07e211e02eaa8e71eaa2e5a0e00e53e2005eba2e03eac2e07e15e60aee0439f7e643ff5e643df5273f57e05e607ee00e0a4e643ef5e61e25e028865e11e5d2e5d6e543cf0fee11e65e14e8aae618ee11efa115d22d2e11e21e11e2a66880e2d122e10e50e20223e0a09e86e00e59e80e23e0d20e0a5e05e25e60dee0d7e6438f5e6436f5272f57e00e28866886e7a2e5d63e5ca0e8a65e1435f8e11e2a5e12e23e0d20e0a5e01e263e73e1b885d54d2112a0880088aaaa10e0b0e2a42ef93fe55432f0e593fe93fe1e5bc88273f53fbf0b0b000e0b42df93fe0e5d93fe557e7bc410f0,0xa462f033000a36dfdd7e1002230e180e147cf882e1dd47af478fdd461f50506e1331188479f477f47df0440a7b7b262f30262f52c03033aaaa000a11d1e0c99e2335e2475f033d7b00a262f033037ff00a474f5efe5efe44033001b0330d0b473f5efe5efe03361f3001b477f0b472f5c8841e80e5c0e814df14df830b0b6e5c46af1b2e0b85c8838800e80e0b475f88471f1e5c0e0b92e0b5c5c0e0b14af14af0b30b0b1e5c0e30b0bdd0b0b1e5c469f5c1e0b8033aaaa005d00468fd470f2cd9903300467f30e5cd46ff0330e4b1bdddddd459fd4448f277f4552c2c446dd6439f042ef4420f4414f0bb277f40ff3b401f0e6a3f5f3b44bbbbd2e82a2a2e1b2e0bd88dd0bd0b1b1b2a2a2e51e0afe6a0e1b01b1b0b0bd5458f55d2e81b5276f2e0b2c52c2c0b0b1e52c2c551b550e1b1e542df0e80afe0e8276f5400f0e0b3f4f0e0b2c2c0e5460f0435fe9a035fe5efe5efe2f4fd5a45ff5efe5efe042f7faa05dfe5c09a9a0b4fe2cd0405d25c09a9a005d0dcfedd457fd4447f275f42c2c556dd0e642cf441ff4412f0bb275f40ef9a3fff0e03f3f9a440042bf407fe4413f042bfd559e7433f42af55417f411f1e23fef0e5a3f2f0e5a0e2c7efe55d15e1fe446f641ef2cbf40df7a7a8a0b0b55de1fe445f0e5e1fee1fe438f0e841df0e80efe540cf0b0bcaca0e0b1ee1fede1fe9e5de1fe551e243ef655424f41c,0x774222e41e21e45b0e7495f75e40cfe2e90e2161fd0e210e20e17a2492f0e26b12ca3a3a4e7d774e3a2e403ee3ad2e3ad409eeda77444e20e14e46b2e90e2441e21770e3a3e4d990440e0a1e213a3a15e43e4dfe0a1e401e4d1e4dd2441221e41e14e46b2e90e277444e21e10e2a5e43993a3a3e90e23e75e41e14e99e4008e203303009a9a0a22889e743af880e31e230e5ad0e5ad020e1a3e2886e70e36e2a1fe47bfa1fe464f45afd4449f279f4da1fe6dd0e6430f0e3415f08bfe279f003ebf1ea1fe0e433403f0e03f7f3a1fe48af103488f0acac02c5033009a9a1a1a001262f15ff5c04aa0487f00ad5c45ff473f504485faa0d0332230dd0a0dd11403f152c42ff271f3402f3f6f3eafd45c5c392f3001b1b0262f52c40336ff3000a300483f00a5c388f25c5c38af300482f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1607 [0x865804e8213086580082137658018213758eb04213758d9008213508658d9421375804213fc75804241d3575879d042135084c58042137bb580423575804091357580409213508584a008213508584a0182135086584a42137db5804135758042184d35089be04213c970421d33f3c977804213c97c804213c9704213b9c970422813c978804213c970448213c979904213c9704e8213c97008213c96018213c96d904213c970421339c97580448213c90858008213c9758018213c97c808b4215708b082156608b4213708b42139575808b08215765808b42130808b4213c9746dca02135746d01821357646d04213704213b1e604f7d135646d04213c9746d08b421575804213b1e7580428c3575804f7d13575891d421357042281ea5700821ea56008421ea57ca0213ea57018213ea57604213ea7d90421ea575804f7e2135085800821ea5765804213ea0804213eac97649d04213704213f1e61dd04135649d04213c9749d0421ea575804213f1e758f4d042357581dd041357584211b35778f8041357f804281357f80081356f801813566f804136d9f8041357f84a041357f807b41357f8018213576f804213758f8008135758f80181357658f80413758f84a0413508580ddf80413508f80413c9658f80413c97f808b4135749df804135758f8044813508658f80421308580dd04213508f804213c97580084b1357,0xca50d02135750d018235650d01821357650d04213750d6804213750d0421395750dd9042157c8042160d35084902160d3570082160d357afe02160d3570ac2f2160d357ca02160d357018260d3560182160d3576042160d3768042160d3750d042160d350849db01356db0081356cadb01356db01813566db04136db6804136db50d041357db04160d35750d040ed1357040ed160d35758e1d4213575804191357580419213508d8580413576c58421357eed0421357eed044821350804220d13570448220d135085804220d1350852d58421357885800821575800848215758008482135083858021357c85801823575801823b95758018482135089958018235758018e82357b8580213576c858042130865804228130868858042130865804482130]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1672) (nx := stop_x_6) (dH stop_P 1177 2758 [0xfe47fe2e44b8f993a3a3e90e2443e2d4e40e277445e21770e2a5e449df99003e90e24e83e45e2002277445e260e7d78e40e2399000e92e72e41e2663e40e0ce45e71e4d440e1a2e22eaa0e477dada6e41a1e44b2f444b0fd0e21213e3d0e94e67fe2e41e67fe0e1ad0e44b2f42b4aff1e67fe1e34443f280f441b1b405ee34e58fe2e41e58fed0e4d40e1a24aef0e58fe7744aa2e2d240e58fe2e9a6e9221a24a4ad1e66fed2e66fed66fe24a4a10e22e3ffe1e4af7fe2111e66fe122174a4a10e72e3ffe6b6b771710e70eaa1e230e26b0e7d70eaa1e22eaa3e30eacaa110eaa1e10e74222eaa3e39b0eaa31e9d0e76b771e35e95e733e90e30e58fe2e9a0e99a9a4e94abf58fe2991a0e58fe2e9a8e92201e4a1220e4a66fed1e66fe0e12e4a0e10e4a1e66febe167fe67fe1e44aaf67fe444df1e91e67fe4a4f67fe444a0f44336e4280f4099773e41e23e958fe0e74a2f78e40e209966fed0e24a8f2e21ddf49ff4a4a0e266fe3ffe3ffe0e2112e7d77dd91dad192b4a1f049cf4dada1e73e1bdada4d0e4d4d0e4d46b6b776b7744da2e21b1b99dada7944d6e922da77445e26b6b7e40e20eda1e4d2e4dada17e4dd0e2444eaa441e26b0e7d76e40e2494f1e92b49af32d3121ddf20e121d96499f304dfe2eda44d2e0c4e97eda944d7e91eda0ffe0ffe991e4498f162f40b445b5b44496f3a4400e4493f2e432e94b4b4,0x9f4774222e41e21e458fe58fe4e44a2f0e9495f3e90e23e94d9f6220e01e41e21e69e0d01ee09e64d8f2ec6fe444f286f49e0d0e6d0e8a0e61226e7a0e21210e7170e64e21e00e70e45e2c6fec6fe3e94d7fc6fe444ef441ec6fe4d5fc6fe1e44a0f99004e9344286f4d2212249ff7a8d771e4d1e4bbfebbfe4efe4efe4e411499f1e4660e2441221e45770e2a3e41a990e0a1e25446a6a4e4224460e74d3f73e44d2f99000e90440e3c1e288220e80e24d1f4a4a110e4acaca20e53e7d774e2a2e4de3a2e32e2ad0aee2a0e31e72e4de1a2e32e1ad42edbd77d2e81e25e1a441e2672e44cdf993a3a0e9d440e2abe201e44b9f40e277445e20e47fe0e2a5e43993a3a3e90e277443e26e4333e277445e2d0e7d75e430e913e90e277443e29e414e22e95e44c7f444c5fd1e25e78fe01ee31e78fe3d3d0e44c7f1e92b2b4c4f0e78fe2e848284f40e39a9a1b1b4331e78fe51e46e94e44c3f78fe41b1b42252a2a55e41e3b4c2fd24402201e4544d3e452a2a55e41e9a0a1e401e4d1e44c1fd244020e40e28818d1e4a58588ca8688d8dddd8fe01ee81e733225e83e492b4bef34dfe30e4dfefafa991e44c0f78fe484478fe8444bcffa4401e430e9493f4e9284f45b9fed2126224a492fd3efa2e41e944d2a1e4d1e4d1e45efa0e8a660e24baf7a7a113e7a2e7d775e60aee0a1e00aee2a06ee8a3e6d5e61e207ee0441e247,0xbf20eca220eb9fe4e74cfe77dd0e24f3f2e21def5e74d6f24bff20e14a9f49bf22497f122cffe5522e1dfe4faf22fe4f9f0e8fa0330033022169fd2212e24f8f22884e2d8fe7e70e2ad5e26771e2a66880e24adfda22eda0e2a0e2ce8fafa4e2d1da3130032e40e2a5e43320e3a2e40e25e2a6afe0e744221e4de71e45e26c0e74ddf75e43322dd2e40e21da3113325a34f5f4f2f952a03302b1f4f4f424f1f952aaa02aff5d5d1e24f0f1e11e84a8f114eff3e1d10e5d5dd3e128bf1e11e2a663304e528bf134a7f2e14a7f0c0c4d210e2a4a6f13efa2e74e4d3a42e3ad446e2a4efa2e71e3afafa0e2a6e73e45e72e4112d440e2a3e242e91e46efa4e9d440e2a3efa1e75e43a2122d2d2a1e4d1e45e20e4772a2a443e9d993a992e42a1e44def44660e2121443a3a3e44e4f1e44eda4e43a4d440e2a3efa990e3a43a3a441e3a0e9220e43a3a4e3f4e2f3a3a4e0f1e3a5eda7743e0c97e794421e9d990e2a3e21e42e3a1e41e96e45eda1efa22fe2a2a2e42e3ad44dd0e91b1b2a2a40e2ad0e44def2e922fe22fe2a2a62efa42a289f2e0ffe41b1b442a2a1e72e42e3a44d1e972a2a4d0e4d42a2a2e95ffe5ffe77677442a2e2992a22a241e7fafa223efa47fe773e2a2e21eda0e2a0e22e2a60e76e42edad2da2e2ad3e45efa9149af3a499f2d22a2a991e422fe22fe42a440e22fe4d5f0e44bcf2e44a4f0e9496f4e928,0xe57e05e57e6be0a2e0550e06e5111e410e4114e4114775e450bf443e28b0e74eaf75e43320e00fe2e40e250afba4e9f300330014d1e4504fd4449f4466444e7fd9e48bfe1e939910e91e4116e40e51e41b1b1441e21770e2a5e4399113e90e2913a34dfe4dfe9912a2a113311331d4dfe3e42e4dfed9511f50ff9d509f5050503fd21214dfe1e3f3144510f99d4dbf349cf4dfebe43992e5a991fafa1e4502f16ef484421ff95b5b444e4f3a1e4399003e94b4b991e434400e41e16df1e43e9501f16df90b0e91e2f66994e3f3a1e939900990e399dd2e94b4b9464e2f033aaaa004d34d40e9500fd4448f444c4c444e1fd444daf0e44caf2e44b4f996a6a0e9bb8e4991e44fff16cf27e400990e35fe42a2a21e90cfe0cfe4452e404472e4d2d1e41e26e40e00e4229442964e0f1a002d07744507f91e22e9001e92e71e92e2442a2a4424e44fef16bf29958e9001e45a5a4d1e4d44fdfd4447f4466444dffd5e44b3f9a40e044bb0e40cfe5e44fff24d9f4a4a26feb9fe5522112bafed15b9fe2446f1264c5f88124b0f7a40fe502f21ef4a1b9fe552287a2091f501f1e1f214a7a7a2d2eefe4fef12124a2e1badd55db9fe4faf4f5f445f5c4fe521df1e0f4d8f64d7f84c4f84c0f6554aff4a4aaf0eca498f4a0eb9fe70fe70fec4fe5522fe22fe0efe4fbf0efed22ddb9fe5524f4f2e21dffb9feb9fe624c1f0e24aef4a,0x1e8a7e57e0a1e5d0e4003e40aee6528f4e6526f3e05e6be054fbfe51e64e02e4527f66445fbfe51e6be05225665d55dd2e568223e101ee52e8a0e6be52e63e19e59e7d447e71e10e51e07e25efa220a0a2e057e65e05e5001ffed3e0dd0e07e69e0ccd3e0d1e0520f6444b0e5007e8a5e0a5e54e00e57e65e03e0a1e05e27e8a5e0a5e55e05e607ee00e0a4e651ff5e61e25e09e6be04e0a8e2880e63e15d2e5ca20e5d2521e1be73e63e11e8a2e6552e604ee7551e09e6be506ee0dae06e60e36e0d3e651bf2e62e34f2f5e8fe509ee09e8abe503ee0ad3e0a0e07e503ee63e8a51af5e64f1f5294f507ee068861e5d2e5d2e54f0f1bee18e8a2e626ee14e8a0e04e5be67e101ee8a2e0551e0de14e0a0e08]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1582 [0x42137042d13f1357c8bb0421574c042281397bb0422815754d0421395754d04228157d80428139570428170d3957069228139576c042281395084c0422813754d04213574c45d04136bb45d04135745d048c135745d0428139577804091357c804091560409281560409281357b8d0409135704091d9e35704095b13574c0409136bb0409135704098c1357040928139570409228157b8d04213570421d9e35768040921374c002d2136bb002d21357002d28c1357002d22813957002d0913566bd021339574c0082136bb0082135700828c13570082281395700809135638021339574c01821364c018213397bb0182135701828c1357c80182139570182281395745d018133957018091356018091339570180921357e4d021356e4d02133957b8021339576bb04213760428c1376c804213976042281397604228133908645d04133976040913660409133976040921376002d2133976008213397601821339704213a1e3974cd9042137d9040913576d942133970421339fc7ba018213957042cb139570792f4213574a0419135786d04213570c92f421357042603f13574a00821b957384a02135764a008213764a018213762d4213564a0409139574a002d2139574a01821395762d04215662d04213957bb4a042135084a0428c135084a040913574a00821395764a421339762d04213574950d02135750d00821357,0x415d13560415d141d3574902141d3570082141d3577fe02141d3570c6e2141d357ca02141d3570182141d3576042141d37d90415d1357042141d3fc7679d04213779d68042137ba04211b3508ba780082157ba38021357bab802135709bd21356ba09bd213576ba7804213086ba0422813086ba00821376ba0182137bad90182157d962d042157bad900821576bad94213742d04135642d04cb135704cb1933f3570082cb13570182cb1357087d2cb13576042cb13768042cb137d9042cb157d9042cb135080082112d35700c2f2112d3570182112d3576042112d3768042112d37018e9d21357040e2cb1357040e2112d3574c042123f1374c0421423f37bb0fb2f213574cbb0421370db2f28c13574c0428c1374c78]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1672) (nx := stop_x_6) (dH stop_P 1323 3117 [0x3e74ad1e4a1222e4ad222e4a9c543f4a114a4a65601ee1553e2ca1e4ad4a4a2e54fe223e863e755d88d8dca1e4ad1e4a2e5de2fe3e863e8553e2ca23a22d2dd23ee2fede2fe551e265e2fe263e73e15e7d1e4ad4a4a8a8a5e6227e831e8a661e2881e25e7a0e26e2a12fe12fe3e70e0221e81e06c0e753ef1e81e25eaa0e2111e23e82217e81e1663e82e23e0d20e0a5e0227e85e40e2550e700e42e55e74e36e45e21e33e7ce06e830e053df0e0a09e842200e300fe00fe3eaa0e4331e053cf0e0a0ae88e01e31e01e31001e0c0e90e12eaa3e96e0be17e01e5a5e0a2e05e11e0d0e3053bf01e81e6d884431e01e1b0e053bf0e0539f1e652ff3e640521f051df006a6a003b3b1e0d1e04d0681e7ad61e84f5f51e6529f5520f551bf0b0bcaca3e7a8e50e8a1e654f4f522528f527f5551ff25551af7a7acaca3e7a8e55e60aee0a6e06e8d84000e32e01e21e3537f305e7533f8822e13e2d33555e7532f8822e53e2553e7536f20526f24e59e15e5d05ee53e822d1e1d15e51e2a113e72e1d332e5d30225e8223e8531f4235a100e0a24155052ef04242213932eaa530f0e0a00e12e33e842210e301fe01fe3eaa0e133d0e3d3355d054e652df884431e01e1b0e8d1e80e8a652cf9e82e6332e02e5d0e0a66d11667e841298f14e0be82241e11e39e01e67e57e00e50e4d5e41e62e90e41e0529f664556e69e9369fe69fe3,0x8f5e09fe2b2b546f88d81e3530f048fcfe41e31e09fe4dd444c4c4d0e4d1e4d1e4d446a1e3bd1e3b545fd000e452ff0afe1e458e43e7a224559f2e28fe0e2a2e7a4462e23a3a2a0e28fe66455fe55fe0e72e3a0e28fe1e60e55fe5e4566f1e9a563f9a9a55df21e28fe3e4220e424463e75e45e70e4bcbc5e5a44fe44fe2e241e71e43e90e40e04fe0e41e04fe4e20e45e2565f1e9a561f3e43e240e7bc5e450e43e73e4564f20e0560f5e42e20e02d0e75b0e76e455bf21e03e43e21e07c9a9a0ee3fe3e7d44d00ee3fe2e9a42241e09fe558f2e09fe1a3e09fe2544f0ee3fe774401e20021a1e09fe2d77e3fee3fe0e76e40e055af21e09fe3e41e20e42449a001a072e022452a2a2e9a4220e40e0a6e0543fd2001a1e00e63e7d44d009a062e02242542f77d664402e2009a9ad466440e16fe3c0e407fe07fe1e9a0016fe16fe2d0e7d0e76e4d1e9ad9a9a1e20e4206e4d642e65e43e0d1e9a541f0e644002cfe5e480e2d549f1e2620e1220e4a112caca20e5be7822116221224ad548f2252522ca26252efbe73e2550f4a4a3e21880e24e83efe3e70e2d882254ff254cfdd1e2172fd1e263e78d7a54ef4a18a6172f547f5e2fe66113e23a23a22ca2ca88223e86c4a4a540f3e72d88dd1e4ad224a1e59fe546f2e59fe544f2e59fe1e82e21210e59fe2e82e71711e59fe0e6c113e20e12e59fe54af259fe88223e853ff,0xb1b2e82efede35e4bfe0e31e4bfe42244d3daaaa5e2efe564f2e2efed2eaa254ff0e4bfe3e7d20e0231e2efe0e4bfe002e30e4bfe0e07e301fe0eaa2e2efe570f1e42e2efe09fe0054ef4bfe03300121441e33e454dfd0e7dada14e32e412211e72e301fe01fe4e72e42e32e1a09fe20ae2d0e76c771e31e21efa0e20e3221e1a22d772e30e01fe1e3580fce3d0e4563f45e31e20e39a9a1b1b2e81e72e2b1b1b46c770e6c1e41e36e74bfe4bfe448e309fe440e1a3e270e33e72e44bfe444e32e41a1e409fe447e23d774bfe4bfe5e7441e3442efe1e457bf3e43e23003030222eaa222eac4e054cfd3003001e33e454bfd0e72a2a14e36e9002211e71e3114e70e41e30e5a2e32e1a0207e22fee6c01ee3579f2e28fe5e30e22e0ffe0e28fe2e80e72e0ffe0e28fe1e60ea6fe74e4578f449e7448e30440e7c3e232e79e3577f0e404fe04fe0e41e04fe5e23e7d3e457bf335e43e23d0e32e71e3dae31e09fe3e3576f5e09fe2b2b54af77d71e3537f31e21e31e09fe2d0e74c0e70e4d1e2d1e26a1e3bd3b3b1e20e427c1e453e4be30e2a56ef2e28fe5e34829df2e0ffe0e28fe3e82a82e3a0e28fe1e60e7bfed2e4334456bf1e4549fd3531f429cf52a2a5448e300e40afe1e40050e82a2a58e30e456af1e451e4044548fd429bf05051e466d3e4570f2e31e4569f5e4547f0e6553d330e8fafa41e3dce31e09fe0e1a56,0xd990992e41e51e459df598f596f454404b0e48828862e1dd2e15d5d2e5cad5594f02ee18828862e1dd2e15d5d2e56d2e52aaf2e12aaf07ee1d1225dbe233aaaa15d50d3112a0e808052a2a2e42a2a8e30e424fe1e4044d1e4592f591f404b0e50e72e47745e5a0e40e57e20e72e47745e5a0e42e56e2886885e15d2e5ca25de7288686eba5d2e562505ee72a2a1e40ecb2e9a4220e40e0a2e05ecb1efa1e18e30e11e351e41e50e05fe8e50e12e4117e33e06fe05fe05fe4551e45e14e4341e3a5e4ae71e8223e2b2e2a28fe24be73e47e70e4bcbc5e5a07fe07fe2e23e41e2448e328fe440e2abe741e71e43e90e4577f440e04fe4e20e48e32e42a1e428fe1e4be77e43e328fe440e2a9e73e68e32e40a0a3e024e6d442e25e5a2e43acf7e4580f335e47e75e41e23e3ae257df444e76e4115e458ff00555f6223e4588f3440e0a1e4667e458ef00554f0e658cf0e0588f32e01e4587f4044664003e1b0e4178f1e0553f0e6111e466d3e4586f40d3e0d44569f3e4552f0e658bf0e0585fd15d3e60a3e45e33a7a7a2e42a1e428fe440e21210e72a1e4ffe3e4572f1e4551f66222e67e41e01e30e06e0a6e32e3a566f421eeda3e42e24eba444e30440e0a2e22e5a31e78e40a1e40444e24e93e77e43e22efe2efe2e03e44e74bfe4bfe003e309fe000e1a3e21e74e31b1bfafa4d0e4565f1e9a2b2b550f77d2e70e39a9a1,0xe24e8001e86e03835e8001ffe83e0d06e8001e88e0380e0cc83e0d07e8004e80a0a1e86e0a1a5a5a5e22e0224e8001e86e0d5a5a2e0a7e23e8a20e0a0e26e0a1a1e5a5e24e03e620e00e26e0d5a5a6e0a5e21e812e80e212122d24a8852522ca2622d8fe04ee70e0223e8d0e75aff1e81e25eaa0e24e8003e86e0d22e0a3e07e287a0e4a0e7a9c7a4f8f113e7a223e9cbe80e6220e8a69e12eeb223edb6e82a0e52e60a0a5aef1e45aaf631e0550e04664330e400572f44d441e3b5a9fd05a6f4450e41e64d0e45a5f0e4593f43e3b005a4f0e424fe2e45a8f0e62e43e64e43e016fe442e62a2a2e41ecb2e09a0452a2a660e4000e506fe06fe2e9a55a7f55d66440452b3f2ecb002cfe2cfe001e5051e40e53e42e9a2e05aafd0fe568a551f4a15d0fe62268ad0e4a55dd0fe3e859ff5592f2e4a54fe54fe8e5dd0fe5560e5d0fed0fe2259ef222ecb1ed0fedd0febe56e72e5536f055e72e81e12a2a3e76e01e3d053e680e02e8595f30e00e552df0e81e8a61e8594f0e152cf5e82e2bdada2e41e1a2e32e1a5a3f415a1f1159cf11e3412abf109ee1adada0e2bdada8e41a1e45a2f445a0f59bf597f314412abf99111e91e1332e12e432e0c2e90a1e40447e12a2a1e452a2a0e4ce30990e4d1e4d1e404459ff59af595f354404b02a2a4452a2a1e43e9d990990e43e51e05fe59ef599f22544020e42a2a4452a2a1e43e9,0xe32e71e3d3de1a2e32e1a5b2f02edb5b1f77d2e81e25e1a2e730e8440f2e822e0881a20a225b3f207]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1622 [0xfb1308604482fb1308604e82fb13086c2d041366c2d04fb1376c2d0421376c2d042fb1308604fb13ed3760082fb13760182fb137a3d6042281308a3d60082137a3d60182137a3d042fb137604219ad6604219ad376042125d660421325d760408d1366cce042137698d042137698d04210c308604213a43f76042e8e1376042e8e10c3086c804210c30860422810c30868804210c30860448210c308604cdd2137604cdd210c308604e8210c3086008210c376010e210c376018210c37042fb10c37a5d6042281308a5d60082137a5d60182137a5d04210c3760421f33f37604213143f760414d22813086880414d137604e814d13762be0421376040f2f213768ce042137604be2f2137600814d2137601814d2137b3d6780421308b3d6042281308b3d60448137b3d69904137b3d60082137b3d6018213760421043f376042134ed760426ad1376042119e37c8d90f1d2157d986d042157c886d042157d904191357d9042161d57972f0421357042ef2f1357c8d9008215738d9021357c8d901821576c8d9042176d904228176d904e8213086d900821376d90182137d925e042137c804213fc704213b9fc79904213fc704e8213fc7490213fc6008213fc6ca0213fc6018213fc6c8d90421fc749f4d021357f4d00821357caf4d021357f4d018213576f4d042137f4d04213fc7c8042141d5704228141d572ee04141d357,0x600848213769900821376008e821376380213667801821376c801821376018213b9760182281376880182137601848213769901821376018e821376b8021366c8042106d7604228106d767be042137604213943f763be042137604e82106d30860082106d3760182106d3735d678042130835d604228130835d6008213735d6018213735d042106d3760427ad1376042101e3763bd0421376042fbd1376c8042151d7604228151d76042281351d0865ee041351d760401d13660401d1351d760401d21376047e21351d7600821351d7601821351d7042106d351d7fad60082137fad60182137fad0421351d760421ed1376042111e37604edd1366c8042fb1308604228fb1308666d042137666d042fb130866be04213760421324d76042fb1324d086042213f137688042]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1672) (nx := stop_x_6) (dH stop_P 1464 2682 [0x85cbf83a3a5c9f110e4a4e85c4f0e16c4a4a2e0bfe4a4a774aae74a4a70e10bfe1e16b70e188d0e4a0e3adca2e0b4e85c2f55c0f0e3a0eca3e5b3ad77dca5caca6ecb655c5f55c1f220e3a0eca3e5b0e8668864e3a6e8a6de1288d8d1e16c4e4a3e3aca81e5885d01ee168860e1d71e16bd2e3ad5d05ee528866e3ad2e5ca25de750fe081e68001e82e00e85bef885e74e80e01e3d5bcf8800e82e300d04e80e70e0223e88b0e75baf1e81e25eaa0e20e70eaa224e80e21e3005e7ce02e23eba7e00e21e32eac2e05e850fe083e680e02e82e00e853cf880e650fe2e05bbf665a6f004c0e65b8f2e6405b4f1e00e3b50fe50fe1e050fe50fed01e0a6e22e023e650fe0e2d2e2881e28e8a7fe1e721e8a0e62266e210e7a4e74ffe7714a4a2822b82e7ad61e84faf8660e8686e7a3e87bfe88220e8a662e251e25e7a4e755fe7721e8a66be70e11e25e7a0e20e10e6223e0a07e86e00e0a9e81e24e0d20e0a5e05e271e02eaa7e72e00eaa0e00e0a3e202eaa3e3a2e03eac2e05eda5e6de0be2a8e0dae05e608ee0d7e6ca5e64f9f82b4f85e05e2ade0abe2a9e0a0e07e0a5e607ee00e0a4e6ca5e61e25e04e7883e700ee86e01e86e41e01e45e8ae02e81e0a5e77e0a0e26e45e0a5e7be01e21e8223e80e2118255ae83e67e7ae02e80e2335a5a7e21e00e8003b4f2020e05b7f21e01e5a0e03e24e8001e85e0a3e07e235a5a,0xe76fe57ffe1e50e73a3ad7e25d6f5e728869e3ad2e5d17ee50e28866886ae3ad63e5ca0e8a601ee12885f5f9e3ad2e5d17ee50e2886288dae3aca83e5d855d01ee1288d9e3ad2e5d17ee521e8a66222e7aca660e57e722e4a17df5e1f1e26112e4acaca80e5be82217df5e4f694fe5881e211e4ad4a4a52522ca268822d8fe220e6afe3e71e28111e7ad7a7a17a7a1e8a651e6ca660e21210e7170e6228d18a6594fe220dfe91fe5e0fd94fe5228d18a6594fe87a4a15e9f3a7a7a22894fe5574a7a7a4ad2265e8f3a64a4a221e4a0e12e4a3a5dff1e3abe120e3a5e3f20e3aca5def688655dd3a4a3a4a55dd3e94fed94fe22fe0efe0efe0e55dbf22fe5dbf55d7f594fe94fe0efe0efe2d260e3a22dd94fe0e5de72d26d20e3a22d2dd94fe2e5be70e13e7dd7e2d3a3a17bf11e71719afe1e3ad17bf1e55d7f4e822fe2e3a1e17bf9cfe1e5d17bf552e7551e757572e3a0e9efe5cafe4e5d5e2d3e713e77e7a00ee7113e72e1d73e3aca7588de75d4f4a1766719c9cca8d2e4a0e3a5d2f83a3a5d0f1e1d88111e4a0e14e811e70e4a14a4a111e4a774e14e7887712e76c4a4aca9c9c0e58e71e7a4a4a1e74a4a1e8a1e6ae74a110e4a0e21e4a220e4aca9c9c0e59e70e4a0e76b1e4a770e3a6e7d81e3a2e4a3a4a3a4a1e5d4ecabe0bd3a77673a2e755dca52ecabecb77ca5ba21d15ccf4a3a3aca65c6f61d142fe8d11778,0x4a3a626f5e3a01ee1553e7ca1e4ad4a4a2e56fe77be855d88d8dca1e4ad1e4a2e5de4febe8553e7ca73a77d7dd73ee4fede4fe557e765e4fe0e73e10e73e85e7681e3ad63e83e6621f561ef561cf3a3acaca4e7a9dfe1e5661e50e651e6620f61ff5561df25561bf3a3acaca4e7a80fe1e53e80e8a61e1d5e80e68774e3ad55dd06ee52880e64e3ad2e5ca20e5d2ce568869e3ad2e5d17ee5619f4a4a26fe605f7117aefe5576617f7117612f7ad3a3aaefe17d0e660ff0e8a61e71226e7a1221770e617177611f7a60ef0e87780e7d4a4a110e4acaca70e5ae78818d1e4a58588ca868860df8dd604fd8fe1e819e86774a610f5aefe60cf7161e7d7a7a17a7a1e8a1e66e74a160bf787a7aefe54a176d760af4a2e1603f1774a4ad1ec7fe609f2ec7fe602fc7fe74a4a10e72e3ffe1e4a5c3f772e9c177174a4a10e72e3a6b6b77171d4a4a0e7c7fe608f77c7fec7fe3a3e71e15e71e4a1770e4a3a601f1e3a0e12e4a0e14e9cde1717a7d76b170e3a607f773e3abe7d6d8d8d655dd3add4acad3a4a55d2eaefe5522fe0e0efe5fbf55dbf55dbf0efe22fe22fed767d1e7d7d7dca73a7daefe51eaefeae7aefe0e7d3a3ad1fe65f5f5ecf5f2f7a7a8a078f1e3add1fe555fbf0e5d1fed1fe555f8f0e85f4f0e80efe55f1f3a3acaca0e3a1ed1fedd1fe55a5fe1e5dd1fe555e75f9f6555f6f5f3f1e25f0f3a3acaca0e3a76f,0x1e6bfe0e61e6bfe0e25250e7570e6d2e7a655f7a7a1eca3a0e7a221f1e7a22652f661ecad1e7a2255d0f7a6677a7a5d3e7a653f66dd66d22e7a1eca3a3e7a1e5f2527a7a5c9f7570e6d0eca2264dfca3a3a1e262d20eca23a3ace7cad3a227a7add0e7a2264cfca3a4eca4fef2bdf0e2525603f5def0e7575baba6dd64bfd3e7ad7ad65a8f541f64fdf457f2bcf258f220f7a7a1e4f0eca0e48fed52e7ad6d66642f624f6600f5fcf5ddf5d8f5cff7a7a5c8f1e6dd62880e71e878e82e7116677a7a1e8a0e63e762e71e8773e80e711875500ee8120e60e8212122d24a52522ca268822d8fe1e219e787a0e4a0e7a3a7a13e7a223e9cae80e7887170e86688ae7ad69e81e653e78e7a552e7664e7644fd2fe568a8a634f4a3a3ad2fe7768a8ad81e3add2fe7e863ef563bf2e3a56fe56fe52e6dd2fe1e560e5d2fed2fe557763df222e3a1ed2fedd2fe53e62e8a63e8622f5e828862e1dd3e3ad5d2e5cad02ee52886886e3ad2e5ca25de780e2d62cf1e2620e1220e4a112caca20e5be7877116771774ad62bf7757577ca7603ee7633f4a4a3e71880e7ae80e7d8877632f762ffdd1e7183fd7e78d7a631f4a18a6183f62af5e4fe7113e72e3aca73a885e76c4a4a5e87d88dd1e4ad774a1e72fe629f2e72fe627f2e72fe1e82e71710e72fe2e82e7172e3a0e6c113e70e12e72fe62df772fe8877be84ad1e4a1772e4ad222e,0x64a4a66d2e7a0e4ad6d2e7a66ff5e64a4a7a7a4a4a5d664a4a7a7a4a4a5d0e6d4a1eca0e4a3a3a66ef1eca1e4a7a7a0e4a1ecadca4a4a54ad5ca4a2b2b4a5d54a4ad1e4aca1e4a7a7a0e4a3a3a66df1eca4a4aca4a5d4a4aca4a5d52b2bdd0dfe66cfddcaddcaddcadcad5bbf5a9f545f539f500f459f2c4f259f222fcaca1e6f0e0dfed0dfe0dfe0ecadcacaddddd645f643f628f623f606f5fef5e5f5d9f5d1fcaca5caf0e4cdddd60e20e8a66222e7a30fe30fe8e7622665bf659f7a7a650f64ff0e91fe0dfe0dfe224fff2bff2266d3a3a652f0e91fe2e0dfe522577605f5e0f66757520dfe1e262ca23a22d2d7a7a48fe248fe64bf185f30fe30fed1e2d9e70e60e20dfe1e7ad7a7aca0e7a64ef0e6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1564 [0x21352c7c8b802156c8b8021357b80228156a2db802135799b8021357b80e8213576b8021357b80213571d7b86802136b80213b957b885e021357b8076e21357604b6d2137678063d21376010d4213767cd0421376c878042376c878042176c8780421308604e2d21376c80f1d21376091d4213768be0421376780423b976c80421b97627d0413b97604191366041913b9760419213760d2d213b9760a4213660a4213b9760a042137680d42136680d4213b97604213843f76042283b976042281b9760422813b90867804228176c804228376c80422813086d8041366d804281376d804213760428170d37606922813766c042281308604211b3760422811b3086ed604228130860424ad1376042284ad1308688c80421768804228176042a0d1376042148d3768806dd21376096d4213764be0421376c804482176044822817679042137679044821308604210b3760448210b308688044813760425b1376044825b1308604ddd213760448ddd213086990422813086889904137604211cd3760bd04213760421361d76f2e042137699097d2137607b4213764cd04213767804e821308604e82281308604e8481376d3e042137656d04213760421326d7604f5d213769904e81376042ab137604e82ab1308604a0e2137604e8a0e2130867800821376c800821376008213b9760082281376880082166880082137600848216,0x2cd380213573802135dad7380213b957380b9d21357e8d380213573843d021357c8d38021357380e3d213578cd3802135789d01821357010d1821357c8780182157018e2d21357e1d01821357c8e1d018213508091d1821357c8091d18213508c801821b95727d01813b9570181913560181913b957018192135764e0213b9570a0182135780d018213570182281b957d801813566c01821357018211b35788c80182157074d21356c8018482157790182356790182135701820b356018210b357c3d0182135701825b1357889901813570bd0182135701821361d5757d0182135707b1821357018e848135756d0182135701821326d5799018e8135752d018213570182ab135734db8021357b80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1672) (nx := stop_x_6) (dH stop_P 1667 3446 [0xa60e24a4a7a7a4a0e74a4a7a7a4a6622882280e28b4a4aca9c9c550e9c10e2d6e72226fe26fe7a7a24e4a58588ca8688d654fbe821e7a0e4a0e24a4a220e4aca660e5be74acaca2e4a0e21e4a220e4a3a3aae7d122d67bf0e28865e16b6b2255621220e12e72dfe1e7d1773a67af2e78865e16b6b71e3a3e70e12e72245feca3a696f4a16694f0e26fe9c9cca4ad0e4a222e4a10e4a8b1e4a679f4a9c9c653f221177112b2b4a7a7a1e8a60e4a226e7a1221e64a4a10e4a26fe889c652f1e87a0e4aca9c9c0e58e8188d2e820e45fe8d1e4a8b4e4a45fe58588ca8688d651fbe86626fe6d4a1e8a3e61266170e64a4a10e4a0e20e4a1e18e728865e1d678f225226221e4a37fe1e72110e4a2b78866e3a677f771e3a2e71772e9c0e72110e4a668ef3e7a676f675f0e65aaf0e682e7aca662e48fe56d5644f1e65d56d1e4a0e0dfe91fe1e862e4a30fe30fece8660e868afca1e4ad1e4a0dfe80dfe30fe30fe66cf185fd1e8d9e80e6d6681e7ad7a7aca2e7a674f673f666bfe6bfe0e66bfe6bfe0e6547f65d6662af65d0e63a67df1eca672f6eca502f82c8f8223f5eca7a7a87a8ca682f4a0e3a1e860bf85e9f85d2f5eca0e5b2e87a881e7a682f0e4a0e7a671f7a2e81e7a87a0e4a3a3a00ee81eca679f4ad6d6ca682f4a670f00eeca501f0b2c7f0b1eca1e7f4a4a0bd61eca60af3a5e8f3a1eca5cbf4a4a3ad60eca1e6,0x91fe1e7ad7a7aca0e7a64ef66674f673f652e6552f66adf6aaf1e6635f66a8f6a5f2e6d15d1e62268a8a21161e21224a18af688f2e18afca2622661e25e8a221dd8a618afd2e6d3a3ad2e67768a8a21161e71774a189f687f772e189fca761e766774e8a771dd8a6189fd1e64a26fe188f65bf887a2e4acaca1e8224a4a4e817e869df0e7a10e38fe7a7acaca7a7a225f7a24e7a225d4f7a66773e7a80e7a69cf1e7a692f5e38fe7a51e7aca0e7a121224f7a7a1715d3f7a42fe42fe213e7a2e25e7a51e7aca7a7a9e787a2e4a7a7a0eca9c9c7a81e7a87a0e4a3a3aae820e7a22e7a1e26e7a0e21e4a211f2e70e7a72e7a1e74e3a3e81e72e826fe4a2288186f659f882264e4acaca0e4a8877664a7a7a696f2e7a220e610e7a8a8a66caca0e7a1e8f227a5ccf771e64a4ad681fd6658f657f66880e61e26fe6556122166717160e4a686f60e26fe8226fe26fe20e45fe0e260e269ff2e45fe8b24a0e24ad680f52522ca2622656f26d1e219e74a0e7a4a4a26fe6669ff685f3a66d181e6d66682f0e8a6880e7a8118e8221e11e288221e16c21d67ff225221e62e161e70e614a88684f4a1e67788771e11e71e16c6c73a67ef771e3a4e72e12e614a88683f4a0e669df4a3a3aca2226fe68a4ad4a4a67df4a9c9c655f0e4a7a7a1e4a699f11d2e4a10e4a692f4a4a2b2b4a697f111e20e26fe3e7a692f3e7a0e4a51e6ca0e8,0xa22ca27a88226c2f1e21228b4a4a3e726c7f886baf6b6f1e4a45fe224a1e5afe68df2e5afe660f2e5afe1e82e28280e5afe2e82e78781e5afe0e8bd88220e820e45fe2e5afe6c6f25afe88226c1f1e26bff5e74a6b9f1e4a45fe220e4a0e45fe222e4a9c65ff6e9c45fe45fe4a4a124a4a45fe45fe4a4a171baba88220e82ca1e4ad4a4a4e30fe6c0f1e26bef5e726c3f886b8f6b5f1e4ad224a1e29fe68cf2e29fe65ef2e29fe0e82e282821e29fe1e82e78781e29fed6afe7d88220e82d1e4ad4a4a2e29fed229fe882215e72288221e82e28282821e82e281126552e76afe772886b4f5e11e568bf2e565df1aee588220e8211e4ad4a4a2e18dfd218df8822d8fe5e70e85e788778878877d8fe770e6afe2e82e788d80e6880e8a2e61e822d2d8822d2d6b2f6b1f1e218cf6b0fd5e728d7ad4a45fe8a618cf68af8a630fe185fdd21e8a0e62210e7a6e77e7a1e840fe40fe4e86824a26fe8a60dfe91fe268a64a4a2e49fe689f2e49fe65cf664a4a6504f45af2caf25af0e49fe3e7a4a7a4ad0e49fe0e7a4a7a4a64a4a661af5fff5ebf5daf0e49fe1e64a7a7a4a0e6d664a1e8a649fe1e66aff0e6554f66aef6acf0e7a12e7a637f66a9f6a7f0e62e7a4a7a4a0e38fe7a2e9c7a7a4a2e7a110e4aca7a7a551e7a224a4a7a7a4a6677a7a12e7ad66692f7a7a26fe3e38fe63a1e6ca0e6553f616abf66636f616a6f3e6d66,0x64e49a004d4d4e4dd6e64666ebf609a09ad45df2e4fd6dcf6508f2def004f004f5e63a3a64d669a061e96650f6dbf6d7f6d5f64460ffdfe49a009a1e61e42e9a04664d0e62e9d4d421fed41e60e46e064ff6644042ddf0e43e60e43e0d4d421fe445e61ffe7e04e664ef1e6445ff2dbf40fee09a003e9a06daf69a00e9a6e049a5b40e5b9a5b2e9a9aaaa1e00e9a64df6d4f507f2daf01e9a0e069ad61e0d9a9a000e9ad9ad9a1e019fe0e9a4e45b5b4d3e40e9a64cf6d3f42d9f9a04dd8e42e6dd6d66d7a0e66d6f6e65666d6f1e6445dfd49a009a3e61afe6d6f2e6d42e4f4d609a09a0e6d5e6556d0e63eebd5bd1e6506f45ef2d8f25cf227f5b5b1edf01ee61afe2e6004f06ee61ffe3e45e0d1e9a64bf6d44d42d6f3c7e464af3e66e42e01e4005e4d640e66e42e0d9a9a649f3e65e40e04a7a0e4a3e7a2212e38fe2e7a0e27a7a10e77a7a10e622e8a66222e7a48fe48fe8e722d690f0e21162e21122d4a22550e60e21ebf4e677d68ff0e71162e71177d4a775561e7663e73e61e86bdf60e8220e4a2e2666c8f190f6bcf2d1e726190f68ef8a691fe0dfe68a6b7f826fe26fe0e4a2e26fe2e4a9c661f1e9c84a4a12884a4a1712b2b6d1e4a0e0dfe91fe1e862e4a0dfe0dfece8221e82e2118255881e247fe47fe1e788771e82e71187553e877882e77e88b8b4e61e26c7f4a4a1e26c3f1e20ef4fe26e8220e823a23,0xe205e4226d1fd03fe03fe65ef1e740e2d260e7d7755442e21a009a9a2d0e26d0fd5565df2e51e2553e7440220e02ecb9a9a520e500d3e4d20e04e0a1e203ee63e8a65cf5e64464f2f3f40bee01e51e60e5447e60e242255e08c8c2e5d776e62e23e0523e00a0a222e61e2004403e965bf193f42f1f9a1e91e03e43e0702f0022440e02e64d44d0fee03c2e0665afddd61e04463f2f0f45e06003e96fbf20e01e9659f692eef09a2204e9a01e90aee6658f1e65e05e6be0d4d41e64e02e4657f64462f2ecf41e6be052256e66fbf3e6be0d6e00e0a4e6656f5e61e21e01eef2e01e70e96e6d023e64e025fe23e06f6f5a5a4e0a9e2001e50e61e06e6992257e00e2d775e61e21e6221e07c200e0a2e0220e64e02000e46a6a1e4655f192f42ebf0e9a1e0a0e9a6f8f403e40e00e40e0223e0a4e72e425fe1a1a0a0a2e253a3a0e7be919fe43e06e3f3e4654fd244aaaa442eaf6e2f0e92e21ecb3e7440e9007e90e577d0e96e1f1e9d0e760e74405e90cfe3e9222e9290e242e0d20191f191f5e425fe0e9a6a6a3e4653f191f42e9f226f3f4001e93e4652fd42e8f1a06644d3a0e42e90e03c3c0e452250eba0eaa7e5a25fe2e9a1e5a0e0a1e05e4651fba244545a9a0775e42e20e44e19fe0e25ad226dff5c55c5ccbcbbaba7ecb6644003e5afc5a5a4e5c1e5d0e760e74405e5a6def4b22e4b1e21e1a62e46ddf642dff0e46,0xe40e9d4c4c5e471cf4c1e4663e9d4d3e40400e4c0e46603b03bddd733f71ffdd1e4c44c4c1e672bf71bf4d46d446cfe6cfe1e4d446a1e3bd1e3b66cfdd44d453bf05e40e3b9d43e93b92e3b3e966bfd93b3b993b3b6e91e4d40e966afd3b904e964d1e4001e9d4d0e4dddd669fd446dd650fe50fed4420f4d02c2cbbbbd3bd0e6ad3b44552c2c72af471af471afbb40e9668fd0e4d1e4d0e44c4c44dd44cc0e44caf0e413fe44d996a6a0e9bb0e4dddd6dddd4c4cd04402c2cbbbb3b003b667fd1e4ddcccc4b4b71af2cd4718f440e9666fd5e4d464d2e411fe3e92c0e4001e51e42e66e47e06e4d770e66e42e0d02e4221e41e0440e22e5a115f0e02e4706f441a003e93a3a56e02e9a4e9661fd92f9f01a1a9956e6fd4fe2e544543e51e7bcbc50e052255dcbcb000ecb0ed4fe0e56e9f4404435fe9a0d4fe54426e5fd3fecccc5d0e760e74402e2001a1ed3fe223e46e8fd664435fe44d3fecc5441e270df1e5a6cfe1e43e203e41e75e44e0a5e225fe1e5a0edc3e770df44705f00eba1e9a1e06fcf5a5a0edc06d2f0e0d00e1a1e9a2660f77d7744050bf222f6f0e25a5a9a9ad201e7d5e401e5a70cf3e45e23eba2e07eba5e02e5a0e0a6e065ffba50af5a2001a1a5a5a51e76cfe3e44e0ad0e5a6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1605 [0x80448298e13508790425b1350888045b1357889904281579904a0d13579975d0413570bd042281570bd68042137006e42135778042161d57ca021361d57680421361d7472f04213570e92f42135757d097d21357a2d07b413578807b41357a4d042136a4d07b42137046e7b42137026e7b42135086807b42137a4d9904213707b97d2135704e8211b350804e8482815704e810b35704e85b135756d68042137042132ae60592f42135704228126d5704191356ca021326d57680421326d7572f0421357d8041356042503f135707b4e8135752d042281350852d044813579952d041357042ab2813508b4d042136b4d042ab137042f0eab137042a8eab135084902ab1357ca02ab135768042ab137b4d04e8213789d00821357010d0821357c8780082157e1d00821357091d08213570081913560a0082135780d008213570082281b957d800813566c00821357008211b3577900848215700848210b57c3d0084821570084825b15788008481567900821357008210b357c3d0082135700825b135788990081560e5d2135657d0082135707b0821357008e84815652d008213570082ab135744d3802135738021355ae734d3802135738021352c778380235678380213573802283563802281357a2d38021357883802156883802135738048215638048213579938021357380e821357638021357380213571d7386802136,0x372f04213570421433f357c8096d421579ae0421364ce0421357092f042135768096d42137790421352c08794902135779ca021357679042135087904213571d08796804213779042135e43f0879afd04213508085d42135779085d4213508085d448213508c804210b570422810b57a2d0410b357041910b357490210b357dfe0210b357037e210b357ca0210b3576804210b37f0d04213577904210b3508f0d0448213508880410b357c3d6842136042e0e135704210cd357c3d7904213508c3d04210b350804482e0e135080448210cd3508c80425b1570425b2815713d04213613d0425b137042803f5b137c4d042135704298e1357a2d045b135749025b1357ca025b135768425b136680425b13713d0448213713d044825b1308c4d04482135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1672) (nx := stop_x_6) (dH stop_P 1871 3242 [0xe44e9d4d5e4041e644c4c6603b03b774f773f768f766fd46df328fd75ef4c50ef325f0e64402ee6676f2e65aef5e01e65e0738f4726f4ce021fe002e60e47e0675f6404474f324f0e45e60e42e0404021fe4400ee08e6674f4e6569f7e04e6744f2e06a3e0737f4725f45e6744f442e67e9d006a0e0673f6644473f323f44dd000e41e00e42e03e5b772f0e3b6a75df5b3b6a1e03b6a6a2e3b43b5b40e5b3b5b3b43b5b45b4d3e5b767f1e6a5b672f75cf757f753f5b4472f322f422bf2e6a5b474bf1e5b73ff2e6a736f4724f404040440446a76df0040404400e40401e43e076df0044671f752f04403b006e4004040e00e400e40e040400e400e469d66d5e6a765f91e690d06a76df06670f75bf756f751f69471f321f91e6a1f2f3b3bdd66974af64e6a73df9f1fef1fed0735f9723f93e63b3b3e6d1e0441e60e90d0e066ff663b3b003b3bdd1e03b3b1e044f1fef1fed09d0e3b9d44e966ef750f470f993b3b3e93b92e3b2e93b93b0e04d1e4d41e95b5b4d1e42e966df74ff46ff43b99dd8e44cdd4c4cdd4c66cadca4cdd4c4c755f1e4c74ef747f4c550e4c755f0440446dfd43b003b664733fd41afe755f4c4040d4328f46603b03bdd0e6d4c4cd471ff43e6197f742f0e6dd5bd65bd5bd65adf567f650df46ef320f25ef22af5b5b1f1f01ee4c1afe4c4c0e197f742f2e673ef5b5b73cf734f72cf71df719f3e4c,0x6689f2e62e3447bf35cf40cee081e0776f05563e8444e63e8377fe77fe35e07c7c2e5d6d5e6884b35e05d3e0775f66688f2e63e1b3003e390e095e0686f6033795f1e63e02e31e90b0b9d94e60e02e3001e3660e90e0793f00f1fed3e0771f5e0685f6d0b356f0b0379af00e0b33d00770f1e00e0b61e0b1e34e0b90bd91e02e30b3e06d6d1e69d356f93003003e366d00b0b78cf0076ff7e6684f0e61e01e30b008e6793f3e076df7e6682f1e648354f40e078cf5e62e01e35e02e303e91e41e0681f6636e68e90b0b4d53e60e31e0333e6d2e02e300330e0ccd3e076cf3e0680f630d5352f503031e076bf0551e62e0b2e62e8995d58e03366d6d1e60e31e04d352f466d2e0302e30e076af5e667ff0e6333e0335ee5fe767f1e6a5b5b67df0ee5fe5b4477f34af41e6a0e35b5b8e3787f9e36a9e32e2b9d9be32e99a99a3e36e6a2b2b67cfddd5b1e39476f349f90e39a9a999a331e0c550e95e89e90e539d31e9333e9d3a996692e3005e9333e967bfd1e91e31ed5fe7e32ed5fe5b5b4e32edc765fbe6a5b5b679f0ed5fe5b4475f347f42e3784f1e31e6a33d0e30b55763f5c5540e0b1e5c0e566882e35c5c4b4b0e34e5c1e5d3ad3a66d1e30b0b4e4b0e1a762f2e4b678fd1e41e4b4e6745f0e0761f6656cf0e0745f4e640d2e0d0d040d06e61e43e64e3b66446760f66461e41e63e461e42e975ff4c4326f1e40e4c1,0x13e81e24e1a0e81e41e35e4d1e5a0e35e4694fba233033ee8b1eba6e41e1a2e3b0e5a693fba244acac0a001e0a5e4887eba8b2e2b0eba5858868688baba03ee830eaa221e81772a2a3e81e25eaa0e233ee02fe12a775e61e24e0a2e0222e6223e077330e0c2e9001e6a4e27b1f32e27b3f3155c400e41daaaa3d1e5a33784f31a1a6f3f1142e10e40e1d30e1335e71e40e34e2d1e26a5a5a7b0f60e2810311a4b24a4ad9e3a783f2e2a6f2f1aee2a24a4a7aff5e5a7aef782f223a2243fe221e4a2e128863e13a5eba7adf781f2252260e22e1d660e3153a3ad3a55d1e327fe27fe3e14cf691f7aaf441e34b4bd2e1a53a0e750e74405e5a1e21e1ad1a22e1a28865e1d780f22522611e24e11f9f5e74a4a0e5a2e4a12e4a5a5a1e3abeda001e4551e40e56e48e0440e02e4d640e61e4003e42e0332e4690f6440044001e468ef64362f31e0cccc0e04663e97a8f37a3f44d0e30edffed4fe3e81e1b3e81e30077fe77fe00e3000e0b0ed4fe0e5330eccd3fe5d0e862e80077fe77fe01e30ed3fe0e85e1b3d330e8fafa41e37a2fce31edc0e1a743f0e4710f1e9a2b2b68df88d81e353df048360f40e39a9a1b1b00e87a1f3303fe03fe741f70bf68cf6e835ff1b1b60e8d2e8331e80040e39a9a1b1b0e43355740f707f68bf4e835ef1b1b5e84001e0b9a9a1b1b0e51e6d3e4d2e31e4744f5e468af6d3886e60e36e0777f3e,0xe11f3f115e620cf5e74a3e7a0e4a7c9f222e4a798f0e8a2e6deda3a4afafa797f4a1e67c8f27c7f796f0330011000a0e42122990d6d433795f6631221131230fa0e6d37ef0078cf0e0a0885e61e03000e30e01e82e46a6a0069df19cf4374f00ec2eaa97e03a3a7e469cfd12e0ec01e390e0a01100112e43e02e3ffed035e41e27c4f447b5f04e288228e80e28bbaba6dbdb0e57e722330e22a0e713e81e25e1a69bf2e80e21e31e41e2d2e42e252a2a0e79e969af7c2f2445226a43e0ad3e42295fe95fe42fe42fe24e2b5858868688d6f9f03ee833221e81772a2a3e81e25eaa0e20e71e00e30e22a775e61e20e05e1a222e61e23e31e22e92e70e32e97e1a331e70e1006e70e30e72eda9933787f31a1a6f8f7c0f7bff1e0699f7bdf47df372f33dada0e90e30d0e31124a4a99e3a786f2e2a6f7f1aee2ad1e0c1e94a4a7bef5e94acf8e92e72e1d1e0c1e98865e16b3e93e10eda2e92e29d6220334dfe4dfed122d785f0e28865e16b6b2255610e20e18e720af1e74a3e0c1e92e4a1e97bbf990e2ade7399331e9d0e76771e34e95e1a3e23e1a3a2b2b11221a1a0d1e37b9f20e06a1edc5e47b5f01e46a6a00696fdc4370f227b3f0e36a6a0e2d02e733002e41e26f6f447e200221efa00d22e31e2d77001e20e2b95fe88db6f5fbe842fe0e2b6dbdb0e52e8110e8d0e85e2ade35e3a2e32e1a6f4f0cee2a330e22a0e7,0xe77b5f1e5a7b9f2e0c2e95e21e7110e73e60e71e62e7330eba7e71e31e00fe0e32e72e42e32e1a7d6f20e1a6fcf205e21e60e31e0332e61e02e3000e36a2f67d4f5381f503001ffed3e0dd2e01e70e0c0e0a0e22e8a1e0a1e1a3e5a5e24e00e0a1e60e90e00e22e64e0d3e5a3e0a1e05e21e70e90e0a0e22e8a1e0a1e1a3e5a5e25e06620e60e22e62eba8b3eba1e8a2e68a8a1e607ee77d3fd22d791f226a1f5e71772a2a7711332e2320e029a9a550e2000e390a000e3447d3f79bf6a0f7d1f213a30024dfe0330e0334e0793f0e0a441e069ff6d37ef32e00e301e40e031e65e14e8a1e622ee52e15e4341e12e49e52e73305e15790f2e50207e2661d47cff2239fe100379af50e6d134dfe2217d0f223304d224dfe99300339fe220d2799f0a06e71e31e27cbf3e73228e31e202e71e02efe20a0a0e0220e62e0224a4a69e3a78ff2e2a6faf1cee2a221eda1e2fafa221eda583f24a7cef78ef222a221e62eda11e761e722e63e7dada0e6221e16c212e8a4e61e263e11e77c7f0e5a7cdf78df8e76620e13e5a000e5a0020e53e20e71e43e96e45e21e72e177331e73e62efa0e70e319ef1e13662a2ad5e64d381f433e0302e32b2b69ef0e63e03300d4e00e22a775e8a1e21e8a0e23e1a220e8a3e0a1a1a0e02e0a2d5e61e2665e96fe7b7f2e96fe582f2b4e8a08ee6dbe622e61e266221e16c210e8a6e63e296fe96fe,0x116e40e07e50e2a2e42e92e05e51e11e0119e0a2e0550e06e54e20e8000e22e302ee0a1e01aee2a20e07e72e01e235a5a5e00e53e2007e7ae02e820eeb22eeb1e28eeb8e8212f1e70a0e61e06a4f0e6d44e66e08847dbf2e41e0a6a3f8ad0e40e02e8a7e0a5222e40e62a2a7717126fe61221662b2b0e8a9e626fe4e61e95fe1e612213e6446fef0330e92d794f0e22a0e710e73302e2009a9a5503e26fdfd614479df3a2b2b003339fe207d2f22e7337e5a6fbf993e2004e9664e31]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1311 [0xf1357c8780f1d215778e1d04213508c4e041356c878e1d0421508e1d0f1d213576b091d421350892d04213692d091d421370892f91d4213768091d4213792dc8042137091df1d21357ade041913570419c8e1357c804191567804191357604192135080419213571d086804192137042c8e13570d2d1913566b0a0421350860a4213570a4213571d70a680421370a0492f421370421394d60a0421394d7c80a04215727d0a0413570a041913570a0d2d2135704213b994d780d0419135780d0d2d213577a0423567a0421567a0421b9577a0422815727d04281b9570419281560419281b95704192281570d2d2281b9570a042281577a042135704192813570a042281350880d0422813508010d4228157e1d0422813508091d42281350834dd8041357d8041352c76d8041357d80413571d7d86804136d80abd1356d804281b957d80421352c086d804213508d804213571d08d8680421370428170db9570692281b957d806913566c68421366c042281b95086cd80413576c06921357b2d042136b2d04211b370421333f1b37a2d04211b350804b0e211b35080f6e211b357684211b366804211b37b2d04228137b2d0422811b308c804211b3508d80411b3570411b70d357069211b3576c04211b3508042a0d1352c086042a0d13508042a0d13571d0868042a0d137042159e357c8042148d5768042148d37272f0421357,0x604b6d21350804b6d213571d086804b6d213789d063d21357a2d010d421350836d04213636d010d42137056e10d42137bde010d41357d3d041356d3d010d41357d3d010d421350868010d4213736d7804213778d3d041357010d63d21357c878063d2157c8010d42157787a042157c87a04215704e2d21352c08604e2d21350804e2d213571d086804e2d2137042903]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1672) (nx := stop_x_6) (dH stop_P 2014 2150 [0x65300330017a7a3030221652eeb2beb2b0e8a62edbebeb8e2b4a62eeb0e95fe2e6551eeb222e2b00d1e5ad43e0c4e96b1f6d41e6d3e4d407f1f3e0d44744f3e46b0f6d47ecf0e08e6d8e0777f0e66aff4e658ef00448af395f403ee019fe4e01e65e14e8a1e626ee5dd7ecf6dd441e0a666aef2e658cf0443e06e658cf03a1fe8bfe30e08e0a0d3e0776f1e66adf2e658bf0448e658bf0477fe77fe41e008fe08fed002fafa69e3a7a0f2e2a704f1cee2a22a2a61e23a227e9fd6fe79ff2ed6fe7e8f2622661e23e8a1e73e62a5e71222b3e8a2e68a8a0e61e261e7662a2b2b0a0a661223d2d2b2b0e0a07e7f2d775e61e21e02e0a1e22e61e2005e61e22eeb22deb227baf4e8a1e68a8ace6d07ee61e21222b1e8a2e68a8a2e64e2ebeb1f6f3e64bbf7e70e60e2fa1e7a7e4f7a7a3a3e38fe62ed6fe7e1f660e22a260e72a72e6222a7e3f7e2f8a6d6fe7e0f2e6fa660e1b1e626df31100ad26d6d5e6a1fe38bfe31e0a2e00a0a666acf2e61e48e0663a3ad1e65e013143e0a2e00a0a666abf0e61e03e1b6d6d7e62c44b47e05d0775f1e66aaf2e61e4002a0e54e60a0a84660a05612a2a0e8a642fe0170307a12208a8a63eeb80eeb7c6f1eeb65e19ffeb51eeb60eeb1eb17defeb2122cfae42fe7a42fe12a0e71771e01e25e0a3e01e2d3e73e35e27c4f3e4213eeb2e25eeb51eeb6ebeb03ee71e43e21770e2a7e43328e0,0x22d2d887e233226bff3e81e5a5e81e20e39a9a0a0a0e41e56bef2e80e21b1b5e81e21e30e03fe0e40aee66bdf1e65e05e63e00e3000e0a0e4d489eba1e6d0e4706f1e0666bcf77d3e700300a0a44d462e4d00d3d44d0e422d3e7812f1e3810f33d1e480ff445e27e40e61e47fbf007f7f2e9d1e07f5f006bbf667f0f26e47f9f00e42200d7e41e22afe2afe0e00e72edc0e36eba7f9f37f8faaaa5e2afe705f2e2afe7f4f1eaadcdc6baf77d3e77eff2aaaa5a5a31e2afe3e7d441e3442afe1e480ef3e43e2331eba7e91eaa5e96b9fba30032200d3e4d335e41e2337faf7f6f22d7f2f6b8f3e77eef3e27edf1e34e64e47e0d1e07a3f1e0a3e06b7f66330483aaf41e63e4be01e30e0551e42212edc2e33edc9e300fe0eaad1e07a2f1e41a1e0710f006b6fdcdc33043a9f082033dd7a1f03fe70bf6b5f3826d30e0280315707f6b4f10e200120de4d02e21e0315d4fe317e5f0442226dfaaaa03dccd3fed660e481448264e4800f643a0f48a8a8e4d4d2e945e641e8a2e61e8a6d48cf3a2fd7fff6519f39ff03039968a2e6dd5e8a0e67fcf1e64a7a668a8a7fcf1e6448cfd41e60e2b00349fe7fcf2e6d43a2f44e8a1e6d66030369e8a6e6518f48ef39ef264f05ee649fe662eeb2beb2b60e8a0eeb2beb2b0aee61a1a3e66b3f5e6448df39df408ee0d7e47f1f006b2f6d0e3d33e0301a1a00e42fe3996564a7a0e62a2a6,0xe2b4a2b12a0e71771e31e20efa1e94e34e93e233446c8f633e04663e9829f3d447a8f3aaaa0d4fe50e40405e11e31e12e32e5713f517ee130404829fdd0e30edffed4fe3e81e1b3e81e30077fe77fe00e30e0880ecc0e43a1228220288805f9e3a7a7f2e2a712f1aee2a88221e82e23a3a822a2a882e211e788221e82e21182556e82a0e84e288221e82e2118255881e28e84d4f1e7823e4ad711f1e2805f2e4a826fd80e2abe8330eccd3fe6d0e862e80077fe77fe01e30ecc0e85e1b5a5a1122335a5a8baba7e84e5a3e1a0e2d0e78b771e31e20efa1e5a0e3221e1a3e233aebafafa4d0e470df1e9a2b2b6c7f77d2e70e39a9a1b1b2e82afe01ee33e07e72afe2afe4e5ad000e1a3e241ee8b0e22a0e71771e31e20efa1e5a5e3221e1a3e22e32e71e380efae31edc0e31e25fe4425fe25fe1e9a2b2b6c6f77d2e81e20e39a9a1b1b06c5f13a228228800e85e7fafa70e29fe0e87716e82e729fe0e82e2882215e722882288e729fe2e82e281126550e22cef772288226e80e229fe4e82e2811265522a1e70e83e788808f03ee3a7a4f2e2a709f0aee2a22882229fe2e80e212e82e283a3a282a2a2e26c3f6e7881e24e32233226c2f2e80e21773a3a3e81e2440a0a08e3233226c1f3e81e5a8b0e7820f3e82e20e39a9a0a0a2e21e03fe6c0f2e80e21b1b60e781ff3e82e21e30e10df0e23e8220e823a1e4ad4a4a2a22a,0x12a2a660e70017a7a221baba0e2b2eeb1eba2e8a2e60e2babaae2b4a6001e21e42e66e47e02a1131223baba1e49e3a7a9f2e2a716f1aee2ace43a3a22836f834f6e40e61e7ce41122835f2b27e62a20e63e24e43a0e711ae422001e23200e32e71e3807f01e1a2e32e1a715f026ccf77833f71e31e207ee1a4e4d0e7d7ae4221e42e0d2b2b0e021e8a2e62e21122d2b23e60eba8e72d1f1e78e42e7a832f440e2a9e73e45e7807f1e4831f000e1a2e22eaa6e4d770e66e42e0d02e4221e41e02e23e02e4830f445e2334e25e41e25e47ebad0e0d03e233446c9fd3e4330e40e73d4e982bf0e4d0e482af220e4030111a1a0fafa12a2a12b0339914a0e8221895fe95fe0e2b2e95fe2e2bdb714f1edb82b2b12a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1468 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1590 [0x3508fa0421357fa0421735080421382d5704217382d50804211a35704211a7350878042173508c8042173508042173b9508042281735088804217350804482173508a1d0421735080490d213570490d21735089904217350804e821735080082173570aa21735701821735760421737d9042173508ba042173508042173395084a0421735085842173575804217350898042735798042173508782904213508c829042135082904213b95082904228135088829042135082904482135089929042135082904e821350829008213572901821357629042137d9290421350829042133950829421735729042735729042173508ecd0421357ecd290421350892e04213570421378d57290421378d508f82f04213575829042357582904213508d4e04213579829421357782a042135082a0422813508882a0413572a04e813572a008213572a0182135762a0421372ad9042135082a58042135082a0421735080421340d62a0421340d703a2f4213571bd04213570421368d57a4e04213570d5d421357a1d04213570421b0d35729d04213577889042135088904228135088904481357998904135789008213578901821357689042137d989042135085889042135088904217350847d042135782e042135704213c0d57a82f04213575c04213575c8904213508e2e042135704219c3578904219c3508a5e04213572a89041357,0xba5804213508580421339508584a0421350804213c965804213c9708b4213575808b421350846d042135746d580421350804213ea575804213ea50849d042135749d5804213508f8041356f8042135758f804135758f80421350858044b135729d5804213508987804213508c898042135089804213b95089804228135088898042135089804482135089899042135089804e82135089800821357980182135769804213798d904213508980421339508985842135798580423579858042135080421e9560421e9357980421e957980421e9350862e04213570421595604213595798042159579804213595083ce042135704f9135604f9213579804f9135798049b135798031d21357a8042136a80421737b1d0421357b1d04217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1468) (nx := stop_x_7) (dH stop_P 431 7418 [0xe6f5e6fe7e6a2e99fe55b5b001dff51d6faa001caf1c3f1c2f51b7f1b3f1b1f56ae6fe9e6ad88d1e1d11d1e11e5d2e5d6e51ecfde11e2f0e5f9fe0e51c9f0e51b6f1e119ee50e81eaa1e0a01e52eaa6e81c7f22337e5eaea3e80801e1332e00e9a01fe880e1d225d5dd3e51e5f6e11e1f4459b22117e52eea03305533d2e12e51e5f7b7bd1eea1e503302e1d0322e1225d2e56ad55d5505bf551e5f5d8e11e0f51d3f59bd51c4f22114e57e63305ee0d6e0a7e6d1e6331e0d5d2e18e62e3003301ee03300330e05e5de35e12e32e5d11ee53e3d0e5d3e36a2e58c7e51eea0e51eea2e5eaea5d2e3d2e3d9e3dae31e01fe1e58c352e36a300d353e3d0e4d1e02b2bd55d5002e01fe2e35545d531e01feae50aee0a1e006ee5ce6d0e5d0e5d3be5eaea551eea2e45e9bd9b9bd3e9b1e5d0e4d9d0e9d2e95d55d5d3359b551c4f551aff1e9b4e51eea55041e30011f0e5d3d5e9b0011f1e50011f1e9b7bd1e51e3110e35d8e15e31b2f0e51aff38e56e32e13e51e7b1b2f5e51e3de12e32e5d12ee5d2e3d2e37b55d0e36a2e58c6e5eaea0e51eea55021e30d50eea0e733d0e505ee7b1e5d533d4b8cd554b4b556ad4b4bd522d4b1e7b5d55d7733517fe22e7b22500af00af2e16e51e3554e30e11e3110e32e56ad55dce12e39b1b2f5d4e3ce5de35e12e32e5d11ee58e39b0e304ee51e31e52e32e5d06ee55e3d7e5de34e15e6a,0xe1be6ae01e39e0ade62e311330e1c3fece014ee10e32e71e3d3de1a2e32e1ad02edbd11d2e81e25e1a17fe17fe1e3dea4e3d0e3d0e31d9f0e36a2e1a8c0e1a2e04e14e32e1d2e3d2e309ee18c352e36a304e3d0e4d013ee15e6333e68e01e39e0a7e6d5e61e2005e1a17fe2e6d5e6d0e3dbe001fe334e12e401ee1d0e4d4d0e4d49e1010e30e137e1010e1a12ee10e32e73e37b7b1e32e7b6e1a2e32e1ad1a2edbd11d11e31e27b7b5e1a17fe17fe1e3dea9e312e36a2e1a8c2e1a9b33be1d31e1d0112e733d335e1d8e1f7fe5e1d3e1d1a33d5c8c152e16a15c5cd1a22d5c15ee10e31e72e4de1a2e32e1ad1a2edbd11d11e31e25e1a17fe17fe1e3dea9e30e1f8fe8e1a7b1e32eaa1e0a01f5f061f30e00e061f2e34220e33e05eaea0e00e31001e36a00550e050d0e51e0d32e00e30e060f0e01e31fef0e301e313e0a051e06a001f4f060f0305daaaa0e00e060f31e0d7fe0e3431bdf3001e3d03e33e05eb1fe1e3d8e3d8e1a1faf33e1a1f8f02edb1f3f0eb1fe2e81eff11e9f12e3d3e1a1eb1fe7e31cff6e31d9f4e31e05ea3fe1e31e1a2e32e1a1f7f6a11f2f1ea3fe1e31e21e1a1ea3fe5e31cef7e36a6a9e319e3d4e3f8fe1e35ea2feae3d2e34e6a1e5d1e6a3e5b1f1f0ea2fe2e81eef51e8f537e6a2ea2fe8e31ccf0e31bbf2e39e6a5e99fe09a9a05e6ad00d5e6ad2e6a53e6a0e5b1f0f1e99fe09a9a51edf51,0x331e0112e00e30edafe0e033dafedafe244f2e02e313e0a01a1e06a0023dfdafe0e2120e0331edafe22ffdafe0e3226f331e04320df3001e3103e33e05ed9fe1e3d36e1a242f33e1a240f0123cf0ed9fe2e8238f1235f11e1a00ee320cf2e32e00eda2e3d8e318e3c3fe1e35eb3fe1e31eb3fe5e313e1a2e32e1a23ff6a2edb23bf0eb3fe11e31e23316e1ade320bf4e3f7fe4e31e6a5e85fe3e32e6ad34e6a1e32e6a0e1ad6e6a0e5b23af1e85fe1e3237f0b234f0b6a6a1e32e6a3e85fe22df85fe9e3216f0e3209f2e39e6a0eb2fe3e79a9a0b2feb2fe2e6ad5e6ad2e6ad2e6a0e1a2e5b239f0eb2fe779a9a01e22e6ae6fe2e6a3eb2fe22bfb2fe227f75b5b00225f1a21cfaa00214f2213f1a207f2206f1a6ae6fe9e6a24a2d1d5e1d11e067fd067f067f522dca5e1236f01ee1224f0e121bf0e1212f0e1205f3e11e54c05ee14e0bfe2e71e00e31e20e35e13eda2e20e3113e00e260e122af0e11e0112e20e35e00e30e11e31e1d122066fd22d4e75e12eda0330e23321e1aaaa550e217fe0e1229f1e144210e210e20e15521e17b7b223e9b1eda110e73303e1d3e132322065fd1a25226a201e2064f2e74e115fe0e1228f1e12125e7b9b9b2110e210e20e1550e2311dd11dd33d9e1c1e2ad1a33dcad1aca1adca4e1c0e0bfed331d1d1e12e2a5e11e31e11e32e16e1a2e32e1ad1a0cee162fe62fe6e3113311ae1a1,0x3fed2e13fe53e13fe5274f0e7ffe7744524af2245f526af25ef229953e13fe2e7ffe56502258f5252f20534fe24af2247f205021b1f55e13fe4afe245f5288d5e11e5d2e5d2e5273f6e125df9e125af0e1251f0e117fe4e11aee51e78822d2e19e710e811221e17e53eea2e21e10e50e2d221eea2e16e42e1d212e513fe3e44e86e7d0e230e410e41e14e52ec9fed0ec9fe7744d0e72e45e144d5e5a5e7efed2e7efed7efe7efe0e4d2e90e12e4ddd21dfee7fe6e93eea0e17788d9e15e5d2e5dce5e7fe03ee1ddae11eea110e744d2e788d7e15d2e513fe23e5d255d11c9fec9fe0e744122e7fe24e12e52e7121d0e21e14e58e6d0aee0a7e6d2e611e00e22e1ce6d0e0302ee010e030e012e46e23e10e410e41e18e53e41e15e53224e12e4de12e32e5d11ee53e3d7e36a2e58c5e5331eea0e1ea4e31e702e3d2e3d2e36a4e3d8e31e58c352e36a304e3d0e4d1e9a2b2bd11d102e312e3110e21e12e52e16e42e1d212e513fe1e401ee700e21e10e41e14e55e10aee0a1e008ee5ce6d11d2e16a6ace59e15e5d1cee51eea2e4d2e12e5e7fe173fe73fe9b1e11e41e90e42e5d23e5d2e71e46e9a4fe2e10eea3e4d99114e9c9fe225e11e31e11e32e16e1a2e32e1ad1a10ee17e3113311ae1ade12e49e15e5d2e5dae5a4fe03ee1c9febe16a0e131e71e00e31e230e260e7230f72e31e23eaa3e70e02e3110e06a000e1a3e2,0x2e1dfed0e1dfe7744d2e1dfe2e4c4fea4fe3eba44d5e5a5e69fed2e69fed2e69fed2e90e1dfed72e41e1dfe7efee7fe4d99d3e91d771dfe1dfe0e744d3eda22d69fed34fe252211fe240e2d771dfe1dfe0e744dc4fe22e7fe0e2991e5f40c0c41e1dfed0e7d2d20e1dd20e7b224b5523eea0e17788d9e15e5d2e5dce5c4fe05ee17b7b00ee11eea110e788d2e788d5e15d2e52c23e5d20e5a4fe22d25e1dd11dd11d117b7b0e1bb558c8c0e57efe113e48e72e40e2002e43e72e411213fe440e53e2d0e42e91e40e81e42e825bf440e38e95e84e913fe44550e410e8d881144344259f441441e75e414144d4d51e413fe1e4de7d3e40e2001e40e81e40e078f443e9d991992e451e413fe44276f078f21e4260f4141d4210e078f660e4255f2e4044144256f4417e99afe0e4113e427cf1e4110e43e14e43110e02e43e14e41413fe44550e44e13440440e1990e1411441e10e9220e4076f076f27bf27af076f076f278f54541e126df7e1663319b1100e1311331e1dd1e101a1a2e143e0c9ce7331e96a0e132e94e194421e913fe990e53e29b221e42e11e41e96e4110e44e1d42e14e43116a6a110e31e16a6a112e40e14ea5fe2e42e0bd44dd1e90e13fe1e5d6e13fe5275f0ea5fe2e824cf4246f526cf265f25ff1e0b1e13fe2ea5fe5650435340534fe24cf4390509355e13fe4afe246f54e7ffe2e41e7ffe944d1e91e1,0xf2faf1a5a1a5a5a6a5a05a5a2dbf5a4b55a5abb2ccfba440e5a10e25a5a13e0efed0efed4e0efe0d3d3d0d3e0efedddd292f4afe28ef1e0efe4bdd4bdd4b4b3d4b4b3d4bd4bd1ebb0e8cdd7ebbd6ebb0efe2cbf1e0efe2c5f2bff2b0f2aff2a4f34fe29bf2a4f29bf292f28ef26cf265f25ff234f4b4b1e8f3ebb3e53fed53fed4e53fe02ddd20d1e53fe0e7d2d291f2c3ebad5ad4b4bd24b4bd2e5a1ebbd2ebb2e8c6ebb22caf0e53fe772bef22aef2a3f11fe22a3f2291f226bf264f225a5a1e7f1ebb3e4cfed4cfed4e4cfe02ddd20d1e4cfe0e7ddd2d28df4afe3ebad5ad4b4b213f24b4bd5a5ad22d5a1ebbd2ebb4afedbbbb8c3ebb22c9f0e4cfe772bdf22adf2a2f34fe22a2f228df226af25ef225a5a1e6f1ebbd2ddd2dd2d2d1e1d1d11212f211dd122d1e3dfed6e3dfe1afed3e3dfed2e3dfe2121fcfe17fe2fcfe21125df2e12e5717117fed17fe771222e12e50e15fe0e7d0e760e7d322002e70e1223082fd0a25220201e22bcf6e215fe0e7d770e1d22022322022d0e2d0e2d1124b550e21eea1e103305e15d2e52cfed55d11080f11d0e10e45e50e7dd1d222e1bb558c8c2e51d773edbfe0e1d771edbfe022322322d0e23322d00e7d1e2d3e27b2122d2d12232e07ffbb207ff07ffd1efe252216fe201e2dbfe3e72acf4e21b1b1eea1e103305e15d2e50d55d1e1d1299f1299f3e10e7dd1d221d110e7b5e5,0xe23322d04e7340f0e27b1e5ad3e5a2e9bfebb29bfe9bfe303f2e9bfe21fe20e9bfe2e1f29bfe22d1e2d5e26d40fed1e40fe0023d32040fe40fe233cfd2fafe9afe0e40fe0e7dddbafed331f328f0303316f30ff1ddd7bd130cf5dfe302f2e5dfe02eff5dfe5dfe2e0f5dfe5dfe5bb5bbdbb2d1f40fe220e4fafe4260f21211ddad1e091f033d300ddadadd110e7b321f1331ff2e7b315f7bb4feb4fe301f300f3eb4fe02eefb4feb4fe2dff2d0f091f0e4141235f7b1eaea0e10d03230203319f3d2230df7b321fbbbbd1eb4febb12211ddad1eeefe033d300ddadadd11eefe7b7b321f4e7b331af7b7b30ef0eeefe0e1ddd323d2d3318f3d2230cf7bddcfedcfe2fff2fef3edcfe02edfdcfedcfe2def5bb5bbd8feeefe2a5f9b2a5f126df17b1e9f21211d772dfe2dfe0e733aa3e7d2e7b31e5a08cf2fdf1a21a222ecf24b9e215fe0e7d0e7d2d21e11e5abbbb20e8c22311f225e86fede31e7b2e86fe8e31e17b7e1a2e32e1a2ddf9e1adbdb2cef1e86fe1e329cf5a5a130e7b1e30e7b4e1a1dbaba86fe86fe0eba33aa2ebad1327b7b6ebad5ad15e5a08af2fcf1a5a1a5a5a2ebf5a4b5a5a55a5abb2cdfbaba29cf0e5a10e20e7b1d0e70bfe0e73300e7d1e7d3e7b33e5a089f2fbf1a21a226a2022fdfe24bbe7d2d23e7b1e13e5abbbb20e8c22d0e2d0e21d0eba0bfe0eba3300ebad0e5ad1327b7b9ebad5ad13e5a088,0x53f225e41fe356f02ee31e24fe2e32e24fe2e7f1e24fe2b2b2d7f1e41fe2c6f2e34824fe41e31e24fe2e41fe3e300e3355f8e36a6a36e24fe10e32c3f0e38d41fed1e41fedd233235df41fe41fe2288334f32bf39fe339fe324fe308f2e24fe2f4f2f3f24fe24fe2e6f2d6f41fe220e48480e41fe0e736fe36fe35df40fe2235fed11319fbbbbd1e24febb122133dea32e6afe6e31e73d2e3341f2e36a4e3d8e39e44fe6a303e32e44fe2e5f1e9a2b2b2d5f1e6afe3d2e31e21e31e44fe1d776afe6afe0e741fe2d776afe6afe7700e233235ff35ef0e72b4f3e27b1e5ad3e5a2e44febb244fe44fe307f44fe21b222f2f241e2345f5e205ee6347f1e030348fce0d0e06a01ee06e36fe6a1e0a7e62d4f4e62b5f1e0102b6f0e029df290f36fe261f5e06d87fed1e87fe00235dfdd20e87fe0e741fe41fed87fe87fe22293f290f135fe240fe333f32af0aa0aa1ddd7bd1318f36fe306f2e36fe02f1f3e36febbd36fe36fe2e4f2d3f87fe222a6f29df21212a6f293f26ef266f2d0e760e7d322000e734ff8e5a099f305f0a20a22020ae740fe40fe2d2202232215e5abbbb20e8c22d0e2d0e26dbafed1ebafed020e320bafebafed2233cf88332f329f030335fe304f2e35fe1ffe2f0f0e35fe2e3f2e2f35fe2d2fbafe220e48480ebafe0e7ddd40fe33cfd1130dfbbbbd1e35febb12212e7bafe2d0e73cfe77022122322d0,0xee39e0afe6a37e0afed33e0afed1e9a2b2bd11d102e311d2e31141288f1e12e50e13e788399f9e15e5d2e5dce5d05ee1395f396f11289f11384f2e137ef2e1379f551e0afe5e54e11e7889afe288d5e12e52c83e5d855d7e144e1088d84e1288f130e137df0e1378f550afe0afe2e55e10aee0a1e012ee5d0e0348f11d2e16a2e16a2e58c5e51eaea11eaea1d33d0e12e313135efcd2efcd2efc1d11d1d331d1287f1e12e55e11e32e17e3113311333e17e31133117e1a2e32e1adde1a15ee13e788d9e15e5d2e5dce5d05ee1dd1e1d31e1287f116a0e1377f551efc5e50e13e788d9e15e5d2e5dce5d05ee1d01e1dd1e17b11f7fe0e16a2e519fe5e50e13e788d9e12e51e2c551e2cce5d05ee1d01e1dd1e1bb11d2e16a2e18c3e5357f352f349f343fda336fda32dfda317fda310f1e32fe30bf2e32fe2e9f2e32fe2c7fea2b7fea29efea15fe1eda2e2adeadea15feea15fe6e3a17feeaea0e15fe371f236ff36ef364f2361f360f2351f2342f1eda335f5a32cfdada320f2dada31bf2e5a1e32fe30af6e32fe2f6f2f5f3e32fe2e8f2e32fe2ea2ea2a7f29ef22a7f2eaea26ff2eda2e2a7ea7ea2e15feea222eda2e2a15fe770e15fe6e6350f0aee0a7e62d8f5e61e25e017fe2e6d5e6d7e06a006e75fed002d0e767736df36cf22008eba75fe309f0a20a220207e215fe0e7d7787fe87fe23222c1f3e5abbbb20e8c223,0x5bb28df2390f38bf388f5a5c5c6a6a381f5a1c2f58c8cd2c13fe245f5288d5e11e5d2e5d6e53c3fbe13bbf3b5f1e13a6f39ff1e115fe1138ff2e11c2e11afe2e53dfe14ee51e788220e11e23e13eea2e21e10e53e7660e839df31e238df11000e10550a0a2e5270f221eea5e13e22e1d212e52c25881e20a7f4e8226e5272f223b4f880e31e231101fe01fe0e116fe551efe1efe2e54ea4fe2e42e144d1e95e7afed2e7afed2e90ea4fed72e40e1d99d2e92e73b0f3acf139af411dfec4fe2387f11380f1137bf0e7afe55269fdd29e15e5d07ee52eead882d2e12e5c4fe0bee1263fd112e788d1e15d2e5d255d11a4fea4fe0e7441c4fe24e15e52eead880e2d122e10e54e73b9f3b3f113a4f41e238cf119b9b0e111fe5534fe34fe2e525cf222e6eaea663b8fd01e12e0d1d5e3cd2e3cd1e066d11d6613b4f1d128bf1e12e508ee6d0d2e030373f0aee09e3cd07e3c6a1e0a7e6d3e611d2e01130e0d128af15e00e13e7883aff9e15e5d2e5dce5d05ee10afe396f1128bf11386f2e137ff2e137af551e3c5e54e11e788d2889afe5e12e5d83e52c855d7e1d7e1396f81e138828af1385f11000e10550a0a2e54e12e4de12e32e5d12ee50afe0e3355f11d2e16a2e16a2e58c5e51eaea11eaea1d333a2f0e12e313135e0afed2e0afed2e0afe1d11d139df331d1289f1e12e5111eea1e11eea3e1eaea1368f2e303d2e3d08,0x22122820e83f0f880aff3dcf1e844e83b8f88330e835fe83380eec881ffe1ffe80e18fe7e89afe8d1182c2c80e53e833ff5e8220e8211e5ad5a5a525222c22c881e2d1e217e7373f221223221223b7f880e31e235a5a00fe00fe0e5a21fe21fe20e1cfe2e28820e9afe0e7883f2f3eff1ddd1d13e7f5efe3e5f5efe3dbf2e5efe2cd2c3d6f9afe2243c6ffafe421210e9afe0e63aff33a2f3399f040fefafe34efdd392f338af0e0383f30037cf1e5efe0e48d11883ebf1883e4f80adf0adf3daf1146e1088330e87b1311000e10010e1a7e1d228182c2c80e5884e13880880e1dd0e180e13e8f3e1d223e7f880acf0acf3e3f3e2f0acf0acf3d9f52c52c113d2f9e10e610e3117b131100110e31e1dd1e10010e1a3e1d2e5a0abf3e1fbe7d882e5a2c2c20e5221e1d4e73bff010e31e23116a6a0e16a6a10e1a1e1331e16a6a2e1d6eba88d1e5a0aaf3e0f5a5a55a5a2c1babaae13bef010e31e5a3116a6a0e17b5a5a6a6a10e1a1e15e9cfed88d2e0bd88dd0bd0bd0e2c1e5d6e2c53d5f0e9cfe2e83d1f3caf3c5f292f28ef246f2e0b3e2c2e9cfe5653b6f03aef8353a1f3398f805bb292f28ef391f3389f0b5c5c6a6a382f0b353e2cd2cd0e2c13fe246f50ecafe3e7d2d2ebad5ad1e5a1e2cd2e2c53e2c53d4f0ecafe775253d0f3c4f228df2245f225a5a51e2c2ecafe5653bcf03b1f3adf3abf53a7f3a0f39bf397f0,0xe26b0e7d71e4d22d999b9b0e911fe440cfe0cfe0e4d220224e4efe5e31e4efe02e3257f2e3d04ee31e4efe8c352e36a303e3d3d3d0e4d1e9a2b2bd1e4efe366f2e313d2e348e8fe40e39a9a1b1b40e4efe0e74efe4efe0e41e944d0cfe1e411fe1e4d1e4d4efe24412448444efe844d8cfe4400e4344423f1e43344401f4dfe3e4e8fe45e60aee0a7e6d5e61e25e06b2e6d5e6259f00d2e06aae02b6f0077445e260e7d77660e4d1e440cf99003e90e26b0e7d71e4d22d999b9b4e9d223225e6bd33d5e0cfed2e0cfed0cfe6bd1e6bd33d6b3c1f295f248f1e0cfe0e6b2e31c5f39b2e1a9b3d35e6b1e32e6b7e39b9b339b9b4e1a2e32e1ad5e1adbdbd1e6b1e391294f131e9b4e1a2e6b8e32e9bbe1a10e31e9b6e6b2e45e0cfed2e0cfed42d0e6b7744d3cef3c8f22a0f224bf21e0cfe1e6b944d6e9221ebf3e6bd6bd0e6bd43234d2248f24bf24e0cfe2295f2a0f21e9b3e6b944d2e0c4e9d6b91992991ebf1e6b944d8e929b9b1e6bdda99aa330e93e9b33e9294f90e16eb5fe2e49e9b5eeffedeffeeffe0e4d2e91d0eb5fe774413cdf1129ff23e120c0c10eb5fe1dadaddad71104d2d4020e16b9b6b9040a20a4027b29ff277445e237fe0e7d75e43999b9b2e90e217fe0e7d73e40e16b3e9d220e180e20b0f3e6f8e79afe9afe4e5a2c2c20e52210e2d3e70e6223a3f31e2393f5a5a000e5a0020e0a1e2022122368f,0x111e41142e141e10eea5e43342e12e540e13e42e111fe550cfe0cfe2e52abf441d0e76b773eead1e2435f1e29b2122d2d0cfe1e411fe1e43e20e42e212fe0e7448f0e7372f22322322022441f44332e43320e01fe2e40e20e5d5dd2e1440e1299f1e10e74221d110e9b8e51eea6633011418f1411f2e12e5299f2bbf1ddeaead6bea17fe17fedddd2edaddaddaddad5e33fed2e33fed2e33fe17fe17feeaea6b6bdeadea17feea298f1eda2e2a4eaea771eea2e42eda44d1e95e33fed2e33fed2e917fe17fe776b7744ea3cffeaea2a1f22eda2e2a1e6b43ef4438f2428f4424f20eea40ff408f40ef9dada404fda403f9400f24e33fe2298f2a1f26e6d08ee0d1e0a03ee624ef0e035e09e6d4e6d0043c2ffbfe47e010372f0e0bbfebbfe1e4d1e41ebbfe4e411409f1e4dbbfe2443c9f4424411ebbfedbbfe44437f0e401e440dfaa40e03e4344fbfe45e47fede31e47fe3e3d0e4d1e92b2bd0e47fe2e81e20e39a9a0c0c43e47fedea4e3256f33d2e36a2e36a6a1e38c8c1e32c3f3377445e247fe0e7d0e7d4432e430e9402f3e90]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1556 [0x4482137699042137604e8213760082136601821366042106d3735d604213760421351d7fad60421376042fb137a3d6042137604210c37a5d604213760414d2137b3d6042137c8d9042157c8d904213508d904213b9508d90422815799d904213508d904e8213508d900821357d9018213576d904213704213fc6d904213fc7f4d0421357d9f4d04213508042141d357d9042141d350879d0421357ba7804213508ba0422813508ba00821357ba018213576ba042137bad9421357bad9042157bad904213508042cb1357ba042cb13508042112d357ba042112d350804e9d21357ba040e213574c0421364c04213397bb0421357bb04213395080428c13570428c1339508780421339508c804213957042281395704228133950845d04133957040913560409133957040921357002d213395700821339570182133957604213397d942133957d90421339508ba04213957c84a042135084a04213b9508994a042135084a04e82135084a008213574a0182135764a0421374a421339574a042139574a0421339508d94a04215750d042135750d4a04213508042160d3574a042160d3508db041356db0421357db4a0413574a040ed1357ba4a421357785804213508c858042135085804213b95085804228135088858042135085804482135089958042135085804e82135085800821357580182135765804213758d904213508,0xc3d04482135080425b1357044825b13508997804213508990422813508889904135704211cd3570bd04213570421361d57f2e042135799097d2135757d04213579957d0421350807b4213579907b42135087804e821350804e82281350804e8481357d3e042135756d04213570421326d5704f5d213579904e8135752d042135752d04e8213508042ab135704e82ab135087800821357c800821357008213b9570082281357880082156880082135700848215600848213579900821357008e821357380213567801821357c801821357018213b9570182281357880182135701848213579901821357018e821357b80213566780421376c8042137604213b9760422813768804213760]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1468) (nx := stop_x_7) (dH stop_P 1119 7741 [0x44344dada99f0fe9b9b49b9b441ef0fe0e9220e40c1f0c1f474f473f0c1f0c1f46ff5454468ff0fe3d2f12a5f19b1eff21210ef0feda44efda447f66330113340bf1e9b0e3409fdd2ddd33201a1a07b2a5f0e797743e0c0e946ef995e20bfe0e744df0e70330e23996a6a3e94e794421e911fe990e0cfe2e21e1dada1e41e90e0bff1e41e92e446df3e4467f0bff41440e2d413fef4210bfe0bfe4444cfda5e43992e9b0e14e9b3e45a5a6e22fe2e41e22fe9d44dd1e91e11fe0e0cfed6e11fe22fe466f1e22fe463f4445af3d1f3caf3c5f2a4f29bf24cf4237f991eef1e11fe3e22fe44bf22fe446f22fe64443f0440f434431f342af40413fe24cf441cf3414f9046a6a407f9345e11febb2a4f29bf5e5ffe0e7d4d441e5ffe944d4d22d41e11fed2e11fe0cfe3e11fe2465f0e5ffe7744459f3d0f3c4f22a2f224af22991edf3e11fe3e5ffe44af5ffe445f7620443cf242ef40213fe24af241bf416f413f9026a6a406f9206f25e11febb2a2f22d2d1d1d122d1e88fed2e88fed2e88fe462f212458f13c3f11fcfe211236f0e11ecf2e5442f43ff43bf242df429f427f20e141af415f412f40af111c1c405f1205f288fe88fe1e54c215fefcfe7717171222e12e50e6b15fed15fe4e70bbfd22d1e744e26b0e7d770e1421f0e2d0e2d1124550e260e7449f770e62242cf31e2419f320e02aaaa550e2022322366f22022,0xd0d5044dd2e066d11d1496f01d414112a9f2e14e51eea1e634342e0391e134001e500119b47b2a9f114e8a0e0551e64e1d2e048bf0e1484f0e1482f19e57e05e5348f148bf3e61eea1e63495f320e61eea0e6d2004e13e0321132e5a1e5d0e0d08cd5500556ad00d5022dd2e066d11d771219b2117b21221222e12e57e69e0a2e0550e0551e64e13e624ef48bf1d3e1483f0e1481f15e52e6eaea66332e6d0e0d0d505d66d11d66331457f12a8f1e52e12e0312e1a9e11e34e17e03311339e0a9e011ee17e03311ae1a6e106ee8a1e00e56e63e1ce6d0e1d5e509ee16a8e10aee0a1e04e56e67e1ce6d0e1d0e1c3fe1ae55e10aee0a0dee004ee36a0e17741e20e45e260e7453f75e441ef320e02e44e72e411211fe440e0cfe3e2282f220c4f0c4f42e91e4471f4446bf0c4f2448443bfe3bfe44452f8cfe44444f44332e4399ecec4e935fe41eaea444e911fe440cfe0cfe0e4d144433f24404414424ef443441e744773e49b2122d2d0cfe1e411fe3e4470f447e23cfe0e7451f0e7286f5e43320e00fe2e40e2cbfecbfe1e40ecbfe445e9d999b992e40cfe1e411fe4446afcbfe2443c6f0e4d4141ff4211ecbfe450fcbfe4660e4432f2e4144344257f4404441df99004e940fe4dada449b9b3e4475f1e4469f0c2f4144238f9b0bfe0bfe4444ffda5e43340e03e47b41eaea4e49b411fe440cfe0cfe0e412210443440,0x41e6dd7e16fed2e16fe1efe2e16fe664bbf0e55fe3e64b5f404a7f02e2009a3e16fe0e1d243bf22d5f2d22d88dd1cd11224f211ddd2e4a1224a5e54fe1afed3e54fed2e54fed54fe5114a4b7f2bfe24b7f2114a0f110e21e12e52bfed2bfe77188110e71e12e50e12fe333e62e33e63e30e07e3ae02e35e0ace01efe1efe00ee01d771e62eea2e23e0d30e0a5e00e2d771e60e3002e25e012fe0e6d660e11e26e0335e1ae36e12e32e5d8e5303ee16a0e3d01ee10033e0a06e83efe3efe0040495f00e3ecec3e06e86e00e53e8d4e80e0334e0d30e0a5e04aef0e0a0be8d1e842200e300fe00fe3e00e411e03eac0110e03e10e092210e36a6a3e04e12e00e30e02e0a3e11e3d15e33e12e03eac2e0110e07e10e045a5a10e36a6a110e31e1d34e00e18e6d06ee0d7e64acf6e64a1f345af52aff2e0b00ee649df0e0493f0e0489f2e06aae00e35e607ee00e0a4e64abf6e64a7f0459f52adf51e0ce649bf49af1e048ff48ef1e0487f2e06aae051fe0068865e11e5d2e5d6e54a0f11458fae12bfe11499f0e148df0e1486f2e11c1c1bee58e33e600ee3ae02e35e0aae0d302ee0eaea0e16e75e1d2e15e5d2e5d7e56603ee1dd11497f01ee11eea7e1d33d0333e0d34e0a2e03e5d0e0a66d115e61e1412acf1e16e5d1e842210e30e01fe5e51e1ae0a1e00cee5496fde1de02e5006a0e02e61eea660e4001e11e01e91e5d0e,0xe3e2335ea7fe3dce34edf4e31ea7fe2e30d1f0d1f0e44cff1e9a2b2b4c4f0ea7fe733efe2e20e39a9a1b1b40e3ea330afe5e33afe9e315e3d5e4ffed22341f223e4ffedd40e31e4ffe4eff3226f334ecf4e4f4e3f302244d3d005e3afe4dcf2e3afe4cef2e3afed1e0664c3f0e4ffe0e63e21d21030031e3afe3d635e64e42e31e6d2e43e04ebf7e301fe2e0a2e03afe3afe1e04d6f1e41efe1e016fe004c2f3e630e0120e1dda36eccfe4e31e7d2e3d2e3d39ebcfe6a303e3bcfebcfe0e44cdf014c1f0eccfe1003e3112e20a0a2e17c02ee35e6cdd33dd0e6c2e3d3d35e7c4d5f2e7c4ccf2e7c6c4c0f1e6c4b8f334a2f45cf3d3f2b2f271f301fed31e7c33d6c36e6c4e31e7d2e3d2e3d2e36a8e39e7c4dbf37c3e37c7c0e44cbf1e9a2b2b4bff0e6c734b8f3e34a9f31e20e39a9a1b1b42e2bdada11e3d301fe3301fe01fe7e301fe01fe3301fe01fe0e3110eda8e3d0e3d7e1a2e32e1a4cafde1adbdb4bef11d11e345bf12b1f131e01fe2e30e01fe4e1a33da6fe36ea6fe4e31e7d2e3d2e3d2e36a4e3d8e31e60e1efe4e3d5e16fe664bdf0ea6fe0e63e34a8f31e21e31e16fe33d7bfe36e7bfe4e31e7bfed2e3d2e3d2e36a4e3dae31e651fe316fe16fe0e1efed5e16fe664bcf0e7bfe0e63e34a1f3482b0f41e31e16fe66d55fedae55fe4b5f51fe41e7d243cf22e5f2d22d44d01e55fe6ad00225f200ddd9a2e022,0x21e30410eea0e70e3443e12e3113311344322335e06fed6e06fe6ad3e06fed2e06fe1d11d773319b2117b21221222e12e50e12e4119e32e52cfe1e41139e10e3257f0e47e1506f5506fe06fe2e55e11e31e11e32e11e33e17e31133117e1a2e32e1ad9e1a17ee12e4de12e3551e2cfe7e56606ee13e3d0e1d8e18c3e54fff334f4f1e3da3da31e64fe4d9f2e64fe4d3f2e64fe4b9f33ea45efea2b8f1eda2e2a12fe312fe12fedead6e3a6beaea0e12fe0e3502f2e3500f2e34fcf34f2f4e34e7f8e35e64fe4dff364fe3e364fe64fe0e44d2f42e34b9f3e3eaea0e21eda2e2a0e12fe1e30e12fe0e71eda2e2a12fe770e12fe0ea8fe3e734fdf0e34fbf40eba2e31e5a5e07fe4d8f2e07fe4d1f2e07fe24c6f0ea8fe77334a4f45df222b4f0e25a5a31e07fe5ea8fe04fbf4330afe0afe3a9f3022e31214336a6ad6e07fe1202372f2123d77a8fea8fe0e74e30e231e44f1f1e34e6f3307fe1e44def1e43e20e33e77cfe7cfe223afe448e316fe440e1efe3e20e7cfe3e70e3445e7cfe021e3040e30e7cfe2e31e9143312335e04fe4d7f2e04fe4d0f6e04fe6ad3e04fe24c5f0e7cfe77334a3f435f222b3f2202122b6f21229931e04fe3d777cfe7cfe0e71e45e34e7368f222e33afe1e44f0f1e34e5f3e304fe1e44ddf3e41efe1e416fe441e20e34e23d772e66e44e04eef30e0a5e05e23e6d223afe003e316fe000e1ef,0xe02eba1e06ad003200dd32e5a1e6d0e0d08cd0a0a000a0a6ad00d0a22d1e066d0e1bfe2e8366f2123212460f222c1f0e200800a0a04e63efe88001e87e0d22e0a3e0229e81bfe0e6d2e6259f0e2ae00e22e6dada1330e0ae3ce0a2e02edbd11d2e845ff12c0f138e00eda337e0330033ae033000e33e4524f1e451ff66224e63e32cfe00551e4041e64e44e04e0a4f3f3e43e65e31002e451e02cfe0051ef0e60e41d1e64ffe4ffe3e44fef444e04e0a5e9dfed02ee30e61e5d5e2cfe6651df0e9dfe66519f2e3452bff2e0b1e2cfe2e9dfe3e3514f0e350df8e31efe1efe330e04e80fe2e41e80fe2e09a041e6d2e2cfe52e2cfe6651cf0e80fe6651bf04b5f400452bdf59a0053e2cfe2e80fe56616fe4b5f4513f43abf550bf4258f5508f9a1e01dff53e2cfed2cfed42e0d88d5e11e5d2e5d2e5518f01ee112fe11511f0e150af8e11afe2e53dfe14ee55e60aee0a0dee004ee34aaf0339e15e5d07ee50eea2e76e0334e150ff01ee14a6fd112e6332e02e5d0e0a66d111e6331e1412bcf1e15e5eaea3e8086e05e850ef2214e04e0a49ff881eaea111eea440e344111eea11041e3043e12e313993311dd336ad11335e05fed2e05fed6e05fe6ad3e05fe1d11d1dd14b4f314112b9f119b4117b2b9f2e12e51e8cfe1e18e31e12e42e52cfe40e53ae14b4f0e30e40e106fe42e1507f5505fe05fe2e51eaea0e11eea110,0xe032e00e32e3efe1e61e3d2e50fe10e813dd82e6224e050fe1e054df0e0a0880e30e81e3efe544f3e8086e05e86e00e0a3e84b1f883e63efe331e24e0d30e0a5e0227e83cfe0e6543f0e64b3f0e81e25e00e27e63efe04ee0ade6549f0e62e700106ee0534f4e03cbe03afe002e71e02e31e232e20bfe0e7542f70e02e20e36a6a3e04e71e0d30e20e30e00e0a3e2001e3d01e30332eaa001e0def2e03eac2e0548f0def33000e21210bfe0bfe00541fda1e045a5a006a003e31e0d34e00e48e6d08ee0d7e6547f2e6519f2e0463f82c5f87e00efe2e653ff5e653af0e052ff02ee00e38e6d07ee00e0a4e6546f2e651bf2e01e25e05ffe2e653df5e6538f0e052bf02ee016fe002d88d66886122d1e0ddfd0ddf0ddf522d65116518f114b7f211462f0e2273f1e15e5537f22d8f252af2427f2527f81e121bf24c61e54c212fe4b7f77188110e71e11e51e612fed12fe72e6eaea66dd01eda2e0d0d1e6d0e0d0d0a00ad2e02bfe2bfeeaea0e2bfeea4b6f0461fea2c4f1eda2e2a8e6d0aee0a6e02bfe2bfe2e6ea2e01e25e06b3e6536f0e0528f02ee04b6f004e20fe660e4001e20fe1e01e91e6d0e0d0d0e4d1e066d0e20fe2e8421f222c2f0e200800a0a03e20fe1e634322e0321e034001e0a0012322c3f2121e72e022ae83efe88ae02e820fe0e6d3e60e27e00e21bfe227e1bfe1e63535f8323c3c3c0f00e70e6d880d,0x3dfe3e1afe546f51cf4bbf4abf465f3d4f2c9f274f239fcaca1f0f1e1afe5b4f5b0f5a1f59ef588f585f56ff56bf55ffcaca559f0e1afe1e4c1166d88d657ef6d7d7592f6688611d811563f6177d1ebdfed7ebdfe577d60e3a66188111e2bfe12fe711e71e12e55aff115a0f7115a0f12fe1e75e3a1e6d88d9e3ad2e5d06ee5d04ee112fe11d0e1d8e11afe2e53dfe2e583fe6e1d7595f757bf7d77d88dd1cd11564f711ddd2e4a1774a5e56fe1afed3e56fed2e56fed56fe1e3a2bfe72e12fe77188110e71e12e55a0f2bfe7d71159df110e76e3a0e12fe68869e3ad2e5d0aee5d00ee12bfe11d0e1d0e1d2e11cae3a6efe3e17d7dddd7ddd71e1d1d177d11dddd1cd11561f71e9efed2e9efed2e9efe554c71e3a71717177111e17fe15fe72e12e57171584f1156ef71156ef15fe75e3a0e6b288d9e3ad2e5d0aee5d00ee1dd1e1dd1e115fe11d2e11c2e11afe2e53dfe2e58efe3e1d2ddd2dd2d2d1e1d1d11562f211dd122d1e76fed6e76fe1afed3e76fed76fe1e3a212117fe22e15fe221222e12e5717156ef17fe7d71156af7e3a0e15fe788d9e3ad2e5d0eee5dae1d0e1d0e117fe01ee3a6dfe3e174a4ad1d5e1d0e1d0e1d0e1d0e1d5e3ad2e3ad9e3a23ee1d88d1e1d11d5e3ad2e5d51bee1d0e1d0e1d0e1dbe3a4e0bfe5e3efe02235e50fe54bf1e06654af0e3efe3e70031e50fe0e3efe53cf0e7350f0535f2230,0xe5ccf2e6bfe5c1f0e6bfe561afe6561afed1afe2e7a549f651ef4c3f4c2f646af3d6f2d1f276f427f61ddd1623df7a7a1f4f68a8a65baf65b2f5a9f5a8f6598f587f577f56df592f61ddd16567f7a7a55df68a8a1e67ad88d7a2e1c5e9f1c1c5e3f1e1c2e81fe5cbf5caf3e81fe5c0f2eca1e8469f12d0f123cf2e1c0e81fe1e1d7a5e1f8d7a5d7f81c5e9f1c1afe1afed3e81fe3acaca11224f8d812e8591f1576f1566f0e1c3e3a0e0bfe564f811d8116d4a4ad6115e9f5e1c5d9f1e1cdd5dff6dd5d5f61cd1c2e0e6f5c9f5c8f0e0e6f3a63a5bff63e3acaca3a3a1afe664a4a1468f1d8fe11e1c1f3f121bf611dd1663a3a664a4a1590f1575f11e1c55cf1563f611dd2e3a1e624a4ad1d6e1c5d4f1c1e89fe5c7f2e89fe5bef2eca24a4a11e21e1c1f2f11e89fed4ad2d4ad21e1c5d4f1c1afe1afed3e89fe3acaca11212f2d21774a4a11e71e1c55bf2e3a0e0bfe562f211d711d4a4ad1e1cd0e1c5d4f1e1cd4ad4ad4ad4a1e1cd1c1e0e4f5c6f0e4f0e4f3aca3a5bdfca3e3acaca3a3acaca548f4a4a1467f12ccf123bf2e1c205f4a11dd11ca3a3a15b6f4a4a158ff1572f1565f2e1c561f4a11dd3e3a0e0bfeddddcaddcaddcadcad0e3dfed6e1afe547f51df4bcf4acf466f3d5f2cbf275f23afcaca1f1f1e1afe5b5f5b1f5a2f59ff589f586f571f56cf560fcaca55af0e1afe1e4cddddcadcadcadcadd2e1afe,0x1f8f0e0d0d4e00ec5fe3e79a9a0c5fec5fe2e6ad6e6a630f2e6a627f2e6a0e1a2e5b5bef0ec5fe779a9a046ef22fdfe221e6a1f7f2e6a2ec5fe75b5b00d2d9001e6a630f1a1e19fed2213f2d21c2f24e90fe2e45e6ad0e0630f1e6a5e90fe00d4d4001e6ad2e6a626f2e6a1abe6a0e5b5bdf0e90feba044046df45a2dbf5a423ff2e6a206f4d5ad5a1b1f41e6a2e6dd66dd622fd00d062e0d0d65bcfddd66522f4c7f046cf3d8f2daf277f23ef001f6f0e61e4c0e2ffed8c2e0d0d061bf61af619f614f2604f3e7a225dbf1e48fe5cff2e48fe5c4f3e7a51ff262e27a7a1f5f1e48fe5cfe604f63cfe614f2d7a1217a5dff21afe1afed3e48fe61afe2122d8f2d21665b3f762e77a7a55ef68a8a1e657ef217d712ddd613f8603f602f4a5f6f885eff4a26fe4a26fe4a1e0dfe5cef2e0dfe5c3f2e0dfe54af884c4f8846bf82d2f84a26fe26fe81e0dfe3cfe613f85cfe603f602fd4a1e26fe5d7f81afe1afed6e0dfe1843bf8d8185bbf885aaf88599f8578f84a26fe26fe80e0dfe80e3bfe595f818d818613f3bfe8614f52fe2d2d8607f606f605f1cd45fe45fe5e1f245fe45feddd2e4a45fe224a5e30fe1afed3e30fe5cdf2e30fe5c2f1e30fe4addd2122d5f2dd12e82e28282828d71257bf212e82e787878780e3cfe604f6603f602fddd52fed63bfedd65f5f7a7a5eef7a7a5e4f7a5daf16ddd7a1cd17a5d5f61e6bf,0x5c8f2e61e30e0473f3e2f2fef27af003e3d3d4e05e9ffe3e32e6ad34e6a2e32e6a0e1a663f6e6a0e5b5c7f1e9ffe1e393e1f2fbf96a6a0e32e6a2e9ffe6e30e01e34e6ad6a1e3d0e3d0e35ea9feae3d3e31e6a2ea9fe6e30e01e32e6a0e1a662fce6a0e5b5c6f0ea9fe5b1e343e0f2faf430e6a1e3d3d0e31e6a4cdd4c4cdd4cdd18fe65cfdd6ad6a4c6add6add6ad6ad4c5c5fddd4c54cf523f4d4f4adf472f3dff2f7f279f241f6a6a1f9f4cdd4c0e18fed18fe18fe0e6ad6a6addddd6e6653f08ee00e0a4e65c4f5e61e21e0ce61cfe7e01cfe0e0d0e0d0e04e82fe66d064df4000e82fe66641f0063ff00990991e662bf62af4e1ffe18fe2e1ffe665c3f1e82fe54bf044cff40471f43dcf2e3f2e2f49a009a1e1ffe3e82fe661cfe64df40e0d91e0632f41e1ffe5e18fedd43cf4dd258f49eb6fe64df18fe40e73e6d40645f01eba6ad00637f200ddd5a2e05a5a05a5a1e62ffed21fe21fe622f2e21fe1cfe2e21fe665c2f0eb6fe6d23abf22e5f2d22440470f222e1f0e2009a1e21feae6d9e618fe01ee0d0e06a6e0629f3e03e46fe2e00e46fe5e65c1f4e64cef0043dbf2e0f400d0d8e04ebefe44dde0638f6e04e6a0a0a3e00e5b5c0f1ebefe1e043daf2dff4240f6e00ebefe0e063e0637f0e0632f0e04e6ad4e0225f0e01dff06e6d3e6ce0633f08e6dd1e0dd9e04e6a0a0ace65bff5e646ff3d9f2def278f1e0,0xa9e3d330e13eba33d5e1d11696f1e15e5672f2e562ffce5476f08ee1010e30e16a0e17b0e1fc3e1ce5334eba2e311d1e35a5a1e1a10eba30e10e36e10e32e5a0e36a6a0e17b5a5a3e1a1dada3e733d11dead0eda6b6bd1021e30d1e105ee7b0e1adada1d1a33671f4bd1a2262ef4b1a1a4b4b1a1a3e4b15d3f11d773313fef0e227df10e33e7b21a1a11d0eba0bfebaba1e31e5a330e5a1e37b7b3eba2e31e12e35a5a5e1a5d2f0eba1e3221e310e38e668af09ee066cf66bf9e65cff2e6524f1e043e6f305f41e0ce637e06a0e05e2ffed0e0d0e04eabfe66d02ee31e61e18fe5e1ffe665cef1eabfe54df2e348304f41e31e1ffe2eabfe3e307e31cfe1cfe33d0e3d0e37eaafe4e30eaafe0e63e3684f2e36a4e3dae31e618fe321fe21fe0e1cfe65cf5e21fe665cdf0eaafe6d2e3d2e34aef348303f41e31e21feae6d9e6301ee0d0e06a9e066af669f2e00e46fe2e00e46fe5e65ccf4e64d6f0043e5f302f400d0d8e00e60fe3e5b677f5e6a667f1e6a3e5b5cbf1e60fe475f3e4f301f27cf242f6e6a1e60fe03036a67cf319fe19fe003039e60fe01e39e067cf2e38e0666f1e03e5b5caf0e60fe601e30e048300f437e03300332e033003e319fe1e033000e33efefe5e6a673f31e6d3d36a67cf2e6a665fce6a0e65c9f0efefe6474f3e3f2fff27bf1e6a1faf33dd31e6aae61e38e6d4e02e38e6d0e3dae0664f03ee6,0xe02e31e19fe6b1f0e36a8f0e30e13e73399e15e5675f2e5635f01ee5312f03ee1010e30e19b0e16a5e1be5113112e35e233e10e33e96a114e1a3e12e31e9d1a1a553e1a1e19b221dada3e73399d2e9bd5e9b699f35e57fe674f2e57fe634f2e911dead0eda6b6bd1021e30d1e9b1e14e9b6b6b417f35e57fe15ddf11d7733123e9f1311f223e9b1fbf11e57fe0e37733e0c1e9d0e70bfe771e31e21e9b5e1a3e2333e71e30e2699f33d1a1a57fe57fe0e1a1e13e33e45eba4e06e45dbfba45a0e25a5a31eba2e46a001e300fe446a001a1a1e40411e40e0fcf4e46a6f31e92e36a0e01e0fcf1e06a0f332e00e3ecec02e32e41a1e06a3e05daf0fcf04430ff01daaaa99698f695f35eb7fe1e3d9e3d0e31eb7fe6e3003e369ffae1a673f33e1a633f06edb5d9f0eb7fe0bfe1e343e8f30ef40e3d0e3697f5e1a5e6330cee0a7e65d8f5e645a5a41e38e62e3003301ee03300330e02e88cfe8cfe4de3ecec3e1a2e32e1a632f02edb5d7f88d2e84830df430eec3e1a6b6b1e3dea4e302e36a2e1a8c2e1a10e3d2e3ea0e315e31eba002e00fe2e3d9e3dae300fe00fe0eba8cfe8cfe08c352e36a304e3d0e4631f1e02b2b5d6f88d8d2e312e345a5a431e00fe9a9a0a0a05e6de38e6ec33dbe0a01ee65d5f5e643e7f30cf43e313d4e04ebffe2e41ebffe5e36a3e1a2e32e1a630f42edb5d4f0ebffe71e32e2696f5e1a7e31e6,0x3663e033e1d3d2e367ef0e0a2e0110e61e02e3118e6d1d11e01e301fe01fe13e00e63e7d33d0e6dead0eda6b6bd2e11e01fe47bf2d2324f2d77d2e01fe6bdf5e01fe6a4f5e01fe7c4e8f331e6d0e0678f0d1a22639f01a1a001a1a2e00e65e8f11d6d0e633001e20e33e01fe1fcf101a1a1366d6d5e647afd323fd33e03003e33e6d2230e1d1e367df0e0a7e65e7f0e63e03e311e31e71e02e38e70e02e36a6a0e06a000e1a7e71e06b6f33e5a0e00e0a3e2000e300fe00fe01e300e30e100f000e9100f100f6bcf2e04e36a1e00e91a1e06a005e4f100f229316f012003639336b9f333e0ec1e90e00a0a1e93935eacfe1e3d36e1a677f33e1a638f0db5e3f1eacfe1e343ebf315f41e1a7e30e08e36aff331eacfe2e3dae3d6e369bf1e303ee60e30e01e32e6be069bf6e01e38e08c4e06a1e0a7e65e2f2e60e30e01e300993eaf314f9000e32e00e32e71e3d3de1a2e32e1a637f02edb5e1f77d2e81e25e1a10e3ea3e30e069ff0e36a2e1a8c2e1a10e3d2e3ea0e314e3888cfe8cfe41eec1e0d06ee32e0c8cfe8cfe08c352e36a304e3d0e4636f1e02b2b5e0f88d8d2e313550f2e348313f40e39a9a1a1a05e6333e68e01e39e0a7e65dff5e61e2001e3ce600fe2e36a2e08c2e010e3d0e35e7dfe1e31e7dfe1e32e6a7e1a2e31a1a1e6a3e5b5def1e7dfe1e31e26a6a5e1a2e7dfe6e3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 598 [0x4b6d2135778063d2135789d04213577889d04213508010d42135778010d4213508c878042357c878042157c8780421350804e2d21357c80f1d21357e1d0421357c8e1d04213508091d421357c8091d4213508780423b9577804213b9508c80421b95727d0413b95704191356041913b9570419213570d2d213b9570a04213570a04213b950880d042135780d04213b9508042283b957042281b9570422813b95087804228157c804228357c80422813508d8041356d804281357d804213570428170d35706922813576c04213576c042281350804211b3570422811b350888c80421578804228157042a0d1357042148d3578806dd2135775d0421357096d421357c804482157044822815779042135779044821350804210b3570448210b35088804481357c3d0421357]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1468) (nx := stop_x_7) (dH stop_P 1747 2695 [0xfe1e043f1f32ff40010d0e0243fce0ea0e010e06a5e01e700d2e03310ee08c4e06a1e0a6e025f3f77d71e0d2e012e25e05eddfe330e0be36e03e6a0e1a1e03e5b5f2f0eddfe2e84832ef437e03300332e033003e38c1e033000e35e1ce06bafce0a1e08e51e006ee18e0d0e1d0e1c3fe3e1ce50e03e7d0aee0a8e0dea1e06b6b9e0d0e0dde0885f1f11d13e01e27e00e33efffe2eec9e36e2f2e32ef1fe0e963ff1e03e65eff0efffe693f0f329f9ecec4e36cef3000a0a00e366ae36a6a8e35e631e65e06a6f00ee06e1f4e06a9e0a7e06a9e65eef1e693eff328f95e01fef1e06cdf3e02e64d660e400beec1e6d0e067bf0d404463ef63df2e0665edfddd6633043eef322f41eec01a1a0e6ea4ead1e61e32e05eec001e1a001d47bf4dd14331e63e01e36e66d8f4e3680f0e0a5e05ecf60336d2f6bef2e61e37e01e300fe00fe6d8f1e0147afd13e6ea7ea21e636e2f33e00fe0e70e6d330d2e0d2e00fe6d6f8e00fe69ffd4e00fe6a5f331e6d0e067af08cd1a1a001a1a6ad00d1a02263cf63bf2e0665ebf77d66330d212324f212e21e00fe1fdf301a1a01e61e31e0333e64e02e3001e33e6ec6d8f3d3e36d6f1e367ff1e0a2e01a1a5e05eaf6d1323f10336d1f235e633be0d8e067cf1e0a7e65e9f5e648321f40e36bdf5e65e02e36a7e02e34e1663309e15e5679f2e563af7e5d116608ee11e60e30e1d0e1d5e1be5,0xe02fe003032e0303d0e02fe0e0303ae6d9e63ae0a1e002fe02fe4e0710f1e6600f4e64f8f0043f8f33af40070df0700f04ee06aae02e69d62e03300337e03300339e0a8e00e65fffddd61e393f7f339f931e0333e03300337e033003e36a2e08c3e033000e37e0ae6d2e08e669bf0e0ec02ee0a2e019fe4e06a1e65fef4e64f7f3e043f6f338f400106fff4e0ae6d9e61ffe01ee0d0e06a8e0629f0e066af669f008c7e65fdf4e64f6f0043f5f337f40070cf06fefae04e1668809e15e5682f2e5643f7e5d11664e147cf06ee53c3c1e131e105fe0e17b8e16a2e58c5e50e0d3e681e0d0013e0a051e0d0e65fcf3e64f5f0440e06fdfae63afe3afe4f5f049afe40fe308fe08fe6fdf4e04e0a3e6dead7ea26b6bd0e61525f32002e7701f2012327b204fe77d063e032003d0226a7f5e08fe681f6e08fe6ad3e08fe642f1e00e65fbf77d6d0e6525f22e041ff0e2280f2200200f3e08fe6d6d5e63afe3afe21e029afe340fe43e616fdf0d5e0d00d4e0a2e00a0a008fe1e0d0e65faf2e62201e40e0d2e01e106f3e31eec2e107f0e4641f1e02b2b5f6f0e106f848332f431eec9a9a0a0a2e807e36a6a02ee36f7fce36f2f3e32eec5edefe34e06bcf5e06a6e0a7e06a3e0665f5f0edefe643f2f331f41e0244fbe06b9f00ee0226f4e042fe42fe4d43e010e0ea8e03ae06bbf5e069bf02ee0a2e08c4e06a4e042fe5f4fddd42,0xea6e33e000fe7e1a2e32e1a649fde1adbdb60ffdddba1e347ef5a5a283f31e00fe2e313d4e1a4ef2fe5e30e70e63e3726f2e36a4e3d8e31e60e1cfe1e31e1cfe5e21fe6660ef0ef2fe6732f2e372ff2e31e21e31e21fe0e83e7735f33725f722f7fafa2e3d2235e03fe686f2e03fe647f2e03fe260dfd60bf7d2d770e38823faf2345f0e28231e03fe6b6bd7ea2dead712181e30212021bfe29b2331218335e03fe0e31e7d33220e32d1e3d332e03fed303fe332260cf1e71e31e80e23cfe0e7d0e712e82e20e39a9a0a0a0e20e13e733721f9e15e5685f2e5646f3e560af5e10e32e1344f01ee1010e30e19b0e1348f5e1be53e8220e3211e3d332e10dfd310df3322609f2e74e34e7366f3e81e20e39a9a0a0a0e46e33e0d31e07e3de0a05ee6607f0e62e8de04e75e6ddd40e31ebad36b9f33ddd3e5a717f3712f005e65fed2e65fe645f2e65fe711f1e066606f1e10afd22341f4e270ef2030031e65fe5e637e60e31e6d2e43e0dbe300fe2e0a2e065fe65fe1e0684f1e0a3e01cfe1e021fe00605f6d33d033048340f448205e6cdfe04ee0ade6604f0e62e7de010af006a01ee0d02ee00eee6603f2e60e3be04e33afe3afede34e60e30e6cdfecdfe007e3ec4e0a3e018fe1e01ffe00602f6644833cf448701f1e610af10af334e02e0ad3d32e6dd66336e02fe683f2e02fe644f66601fddd6633047df3f9f33bf281f0,0xe5e1ffe66617f1eadfe554f2e34834af41e31e1ffe2eadfe3e307e31e18fe74df0e3746f0e35e1d3371ff9e15e5689f2e5651fae50e30e1480f04ee101e10afe0afe1e124ef0e17b0e1d2e16a6ace53d3e3dffe650f0e81e341e83efe3efe882e34835fe00e30eec880edffe6e871ff2e3ddffe30e50e30e80e3cc2e83e73371ef7fafa2e3d2235ecc688f2ecc64ff2ecc12dead7ea26b6bd7021e31802127b220fe2331812334ecc88616f77d770e388433f0e2285f228231ecc1e323e3cc64ef6d0e83bfe883efe881e300835fe41e30ecc1e81e346e871ef2e3dcc30ecc3310e809ee37e0ade6614f0e62e7de000fe00fe02ee00e6cdfecdfe32e60e35e0742f34e0a2e02e0a3e0ae710af10af3e021fe000e1cfe3e25e73cdfe7e3743f4e31ef4fe2e3115f115f0e464df1e92b2b613f0ef4fe7735f0e33e20e39a9a0c0c2e86a0e365fede34ef3fe5e31e7003e372af39ec0fe6a303e3c0fec0fe0e464cf02612f0ef3fe7734f2e312e32e20a0a01e325fe02ee35e8b742f743f33729f723f0e8b2e300fe36dff35e25fe687f2e25fe64bf2e25fe8b611f1e8b551f334b2f47ff3fbf346f284f3dd31e25fe9e8bd0e31e73d3e3728f2e36a8e39e25fe73df325fe3e325fe25fe0e464af1e9a2b2b610f0e8b7733f2e3730f2e31e20e39a9a1b1b40e32eba1e3727f300fe3300fe00fe7e300fe00fe3300fe00fe0e310e3,0xe32eba330e0ae32e03300337e0330033ce0ace00e661ffddd61e345a5a430e00e31e04e1a6e675af0bee0a7e661ef5e61e21e0ce621fe7e01e2ffe767f0e075bf0e04e12e49e15e568cf2e5655f7e5665e1354fde10e60e130e19b0e106fe5e1be53e40e20e62e76e41e07e60e42e0d00551e00e20e014fe220e63e7759f44720f00d062e02245e14fe68bf2e14fe654f1e00e6dead7ea26b6bd0e63432009b207fe23212326a6ad0e0d3dd3e14fe0e661df77d0e6440023fdf2353f0e200202f0e14fe1e06e4d770e66e42e0d32e420e65e7720f0e42e0d0014fe14fe0e010e23e00aee661bf1e610ee004ee372ef0339eba5e6cfe653f1e06661af0ecdfe3e70030e6cfe2e61e30e033d0e6cfe0e4350f0d220ecdfe0e62e9751f2e6cfe74ef22372dfdd45e60e38e06cfe1e068af1e0a3e0619f663304834ff43e63e31ffe0018fe18fe1e4041e60e36e02e0a750f223724f442e2b9d93e3ecec1e32eec2e310e3ea4e36eec7e1a2e32e1a652f9e1adbdb618fddddb1e393fcf34bf9ecec3e313d4e1a4eadfe66d02ee31e60e31e18f]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 357 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 184 [0x780421357c8042135704213b95704228135788042135704482135799042135704e82135700821356018213566042136d90421357ba04213570421339574a0421357580421357980421357042173572904213572a0421357890421357]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 357) (nx := stop_x_8) (dH stop_P 431 1556 [0x51f5ddd242f51f6f1e12e52e83fe517fe52bfed00cfdd218f5dd1dcf5ddd1ab5ababd11b6f56a58c58c56a56efed57e17fedddd1e17fe9bd9bd9bd9bd5e34fed2e34fed2e34fe17fed1e17fedddd224f223f222f1f5f1f4f1dbfd7fe1cff9b9b1bbf1e34fe3e17fed17fed0e17fedddddddd73fe1dbfd7fedddd9b9bababd9b1c4fd5e34fe8c1f5f1f4f5e6dfedddd2e1d1d1d1d5e4afed2e4afed2e4afe5d1e6dfed5d5ddd1f3f1f2f1d8f1e12e55e6dfeddddd5ddddd58c1f3f1f2fddd1ab5ababd11b3f523fe23fed3e4afe56a573fe1d8f53e15fed15fed4e15fedddddddd3e15fedddd1f3f6dfe1f2f1e15fe7bd7bd7b7bf8fed7b7bdd7bd7bd5e8cd6e8c23fed3e8cd2e8c15fed1e15fedddd1f5f17fe1f4fdddd1e4f1e3f1e2f1cef7b7b1baf1e8c5e8efedddd2e1d1d1d1d5e73fed2e73fed2e73fe5d1e8efed5d51dbfd7fe1d8f5ddd0e12e52e8efe562fe5ddd5ddd517feddd1ab5ab1e6fe56a568fe568fe56a56dfed55e62fed33d62fe62fe2eabd5eabdab5eeafedeafeeafe19fe6a19fed2e6a62fed1e62fed331d1d12eab1affab6a19fe19fe6a3e62fed62fed10bfe0bfed3d3d3d3d1d3d1d3ab1affab6a6a1e19fe2e6a5e8dfed33d5eabdababd1eab5ee9fede9fee9fe56a5d2e6a8dfed1e8dfed335d5d51aff3eab1e52e8dfe00bf0bfe0bfed3d005fd3d005fddd005fddd005fabdab6a6a1e19fe2e6a,0xe84fe0bfe292f33261fe7fe22af1fef1eaf1d4f2eab1c4f3dddde6fe36a19fe19fe6a5eb0fedddd1eb0fe6add6add6ad6ad0e23fe1e004fd5e23fe4c4c2a3f0eb0fe4c291f285f26af260f248f229f1fdf1e9f1d3f6a6af7fe1e23fe5eaffedddd1eaffe6ad6ad6ad6ad1e23fed2e23fe8c2e23fe4c4c2a2f0eaffe004f290f284f269f25ff247f228f1fbf1e8f1d2f6a6a1bef1e23fedddd1cd1cd1cd1cd1e74fed2e74fed2e74fefafe283f268f25ef246f227f1faf1e7f1d1f1c1c1bdf1e74feddddddddd1c1cd1e74fe0e17fe6e2bfe66dddd01e2bfe2e0d0d5eecfedecfeecfe00df000dfd1e066d1e2bfe282f281f280f267f266f25af0245f226f1f9f1e6fc3fe001bcf000df00df03e2bfed2bfed0e2bfe83fe25af0dd210f0dd239f0d0ab0ab01c8f06a08c08c06a01efe267f266f5e6efed33d0e12e313135e51fed2e51fed2e51fe5d1e6efeddd265f3251f5244f51f8f1e12e55e6efe1efe265f3dd21df5dd1dff5d1ab5ab11b8f523fe23fed3e51fe56a583fe251f512fe12fed12fedae12fe265f6efe31e12fedd23df320cf3dddd33dd1e12feabd01fe01fe1caf301fe01feddd2e301fe301fe39e1efe23fed3e1efed2e1efed2e1efe12fed1e12fe267f2bfe266fddd325df25cf25bf243f225f1f7f1e5f301fe01fe31e1efe4e83fe66dd01e12e0d1d5eebfedebfeebfe505d1e066d1e83fe25af00cf2,0xbd00fe00fe2d3f300fe00feddd2e300fe300fe39e1cfe23fed3e1cfe2bdf2e1cfe2b2f2e1cfe3cfe2a9f1e3cfedd21df320cf3dd295f33263f24ef22ff206f1eff300fe00fe31e1cfe5e5cfe2f5f02f4f2f3fddd5e5cfe52fed03bfedd0e5cfe662e8f002e1f002d6f02cafab0ddd0abdab02c5f05e46fe2bcf2e46fe2b1f0e46fe8c06a08c023fed6a1e0662a8f0e5cfe6294f0286f271f270f024df22ef205f1eef239f0dddd1dcf01d6f001c2f000df00df05e98fe0d33d06eabfdfeabab2d5f1eab6e63fe2bbf2baf3e63fe2b0f2e6a0bfe2a7f1e98fe033024cf22df204f1edff9fe2eab1e63fe2e98fe02e0bfed02d3f3d02c7f3abfdfeab23fe23fed3e63fe06a6ad01caf3d01b8f34e8ffe66d33d08ffe8ffe3eabfdfe5eab2c9fab3e8ffe2e0bfedd2d1f3dd2c5f3abdab6ec8fe2b9f2b8f0ec8fe19fe6a19fe2aff6a3e19fe6a6a19fe19fe6a662a6f0e8ffe6633024bf22cf203f1ecf1eab1c1fab1c8f3dddd1b6f0019fe19fe6a5e79fed33d79fe79fe2eabd6eab2c4fab5e6ffe2b7f2e6ffe2aef2e6a79fe2a5f1e79fe293f33262f24af22bf1fff1ebf1eab1c0fab1e6ffe3e79fe0bfe0bfed3d3d3d31eab2c4fab23fe23fed3e6ffe19fe6a6addf8fe3dd1b3f35e84fed33d5eabd0eab2c4f1eab5e84fed3d3d3d31eabdab5eedfe2b6fedfeedfe19fe6a19fe2adf6a3e19fe6a6a19fe19fe6a6a0bfe2a4f,0x5e52fe30df30cf30bf304f303f2f5f01e52fe2e02d7f02cbf5e2ffe2bff2e2ffe2b4f1e0662abf0e52fe66287f273f0250f231f208f1f1f1d7f001c3f1e2ffe5e52fe5cfe2f5f01cfe304f303fd0ab0ab02d1f023fe23fed3e2ffe06a0dd210f0dd218f05e3bfeddd302f32f4f2f3f0e3bfe332e9f332e2f3ec3ec35e18fe2bef2e18fe2b3f2e18fe3bfe2aaf1e3bfefbfee8fe3272f3264f24ff230f207f1f0f3ecec31e18fe5e3bfe1cfe302f35cfe2f4f2f3fd3ab3ab32c7f323fe23fed4e18fe6a3dd23df3dd1dff39e3cfe302f3bfe31e3cfe304f52fe303fddd32f8f2f7f2f6f1e3cfea]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 21 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x421356]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 21) (nx := stop_x_9) (dH stop_P 431 42 [0x5e97fedddd1e97feabdabdabdabd5e68fed2e68fed2e68fe97fed1e97fedddddddddababd1e68fe]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17199153517567516757
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [15, 11]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 13) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130098__k13

theorem PEqualNP.Outside.V_meta_130098__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17199153517567516757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17199153517567516757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130098__k13.upper, PEqualNP.Outside.V_meta_130098__k13.lower⟩
