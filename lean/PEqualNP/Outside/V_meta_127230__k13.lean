import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127230__k13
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
def WT : Nat := 0xffffffffff66ff66ffffffffff44ff00ffffffffff33ff22ffffffffff00ffccffffffffdddddd00ffffffffcccccceeffffffffcc44cc00ffffffffcc00cc00ffffffffbbbb8888ffffffffbbbb0000ffffffffb0b0b0b0ffffffffaaaa8888ffffffff8888ccccffffffff888888ccffffffff55555544ffffffff55550000ffffffff4444ccccffffffff44005500ffffffff40404040ffffffff3333ff44ffffffff3333ff22ffffffff33333322ffffffff0f0fccccffffffff00aa00eeffffffff00550044ffffffff0000f0f0ffffffff00000044ffffffccffffff44ffffffccff55ff44ffffffaaff33ff22ffffff88ffffff88ffffff550000cc44ffffff00ffffffaaffffff00ffffff44fffff0f0ffffccccffffceceffffceceffffccccffffeeeeffffccccffff8888ffffccccffff4444ffffcccc55554444ffffc8c8ffffc8c8ffffc4c4ffffc4c4ffffc0c0ffffc0c0ffffbbbbffff0000ffffbbbb00000000ffffbabaffffbabaffffaaaaffffeeeeffffaaaaffff2222ffffaaaa33332222ffff333300000000ffff0f0fffff0000ffff00bb00000000ffff0000ffffff44ffff0000ffffeeeeffff0000ffff4444ffff000044440000fff4fff4fff4fff4fff2ff22fff2ff22fff0fff0fffbff00fff0fff0ffc0ffccfff0fff0ff40ff44fff0ff20fff0ff20fff000d0fff000d0fff00010fff00010ffeeffeeffeeff00ffeeff22ffeeff22ffee000effee000effdcffdcffdcffdcffd0ffd0ffd0ffd0ffccffccff00ff44ffccff00ffccff44ffc8ffc8ffc8ffc8ffbbffbbffbbffaaffbaffbaffbaffbaffafffaaffafffaaffaf0000ffaf0000ffaaffeeffaaffeeffaaffaaffeeffeeffaaffaaff22ff22ffaaff22ffaaff22ffaa008affaa008aff55ff55ff66ff66ff55ff00ff55ff44ff54ff54ff54ff54ff50ff50ff40ff44ff40ff40ff40ff40ff3cff3cff3cff3cff33ff00ff33ff22ff310000ff310000ff300010ff300010ff20ff20ff20ff20ff200000ff200000ff04ff04ff04ff04ff00fff0ff00fff0ff00ffeeff00ffeeff00ffccff00ff44ff00ff00ffffffccff00ff00ffffff44ff00ff00ffeeffeeff00ff00ffccff44ff00ff00ff55ff44ff00ff00ff33ff22ff00bb00ff00bb00fefe3030fefe3030fcfefcfefcfefcfefcfcf8f8fcfcf8f8fcfca8a8fcfca8a8fcf0fcf0fcf0fcf0fca8fca8fca8fca8fafafafafbfbaaaafafac8c8fafac8c8fafaaaaafafaaaaafaeafaeafaeafaeaf5f5c4c4f5f5c4c4f2f2f2f2f2f2f2f2f1f1c0c0f1f1c0c0f0fff0f0f0fff0f0f0f0fffaf0f0fffaf0f0fff4f0f0fff4f0f0f0f0fbfbfb00f0f0f0f0fb40fb40f0f0f0f0f2f22222f0f0f0f0f040ff44f0f0f0f0e2e2e2e2f0f0f0f0e0e0eeeef0f0f0f0c0c0c0eaf0f0f0f0c0c08888f0f0f0f060606060f0f0f0f050505050f0f0f0f04040ff44f0f0f0f04040eaeaf0f0f0f0404040f0f0f0f0f040404050f0f0f0f040404044f0f0f0f00000ff44f0f0f0f00000eeeef0f0a0a0f0f0a0a0f0f02020f0f02020f0a0ffaaf0a0ffaaf040f040f040f040f010f010f010f010efeeefeeefeeefeeeeeeeeeeeeeecccceeeeaeaeeeeeaeaeecececececececece2e2e2e2e2e2e2e2dddcdddcdddcdddccfcfcececfcfcececfcf8a8acfcf8a8acfcccfcccfcccfccccfeccfeccfeccfeccdcccdcccdcccdcccccffffcccceeeeccccccccffffffeecccccccceeee2222cccccccccccc00aacccccccccc00cc44cccccccc00004444cccc0c0ccccc0c0ccccc0000cccc8888cccc0000cccc4444cc44cc44cc44cc44c0ffc0c0c0ffc0c0c0c0f0f0c0c0f0f0c0c0d0d0c0c0d0d0c0c0c4c4c0c0c4c4bebebebebebebebebbbbbbbbbbbb4444bbbbbbbb88888888bbbbbbbb0000ff44bbbbbbbb000000aabb11bb11bb11bb00bb00bb00bb00aa00b4b4b4b4b4b4b4b4afafafaaafafafaaafaaafaaafaaafaaaaafaaaaaaafaaaaaaaabbbb00000000aaaaaaaaffffeeeeaaaaaaaaaaeeaaeeaaaaaaaa8888ccccaaaaaaaa888888aaaaaaaaaa66666666aaaa6666aaaa6666aaaa2222ffffff22aa88aa88aa88aa00aa22aa22aa22aa00aa00aa00aa00bb00a2a2a2a2a2a2a2a290909090909090908c8c8c8c8c8c8c8c88cc88cc88cc88cc8888c8c88888c8c888888888ffffff88777766667777666670707070707070705555dddd5555dd005555666655556666555555555555dd00555555555555cccc5555555555445544555555554444ff44555555554444cccc55555454555554545555000055554444554455445544550050505050404044444c4c4c4c4c4c4c4c444454544444545444444444eeeeeeee444444444444440044004400440055003333ffff3333ff443333ffff3333ff223333ffff3311ff443333ffff3300ff443333ff773333ff443333ff223333ff223333666633336666333333bb333333aa3333333333bb33aa333333333333ffaa333333333333ff66333333333333ff44333333333333aaaa333333332222eeee333333330000ff44333333330000eeee333333330000444433333333000000cc3333323233333232333300003333222233330000333300223320332033203320331133113311ff44331033103310331030323032303230323030f0f03030f0f0301030103010301022223232222232321e1e1e1e1e1e1e1e14141414141414140f5a0f5a0f5a0f5a0f500f500f500f500f0fff4f0000ff440f0ff0f00f0ff0f00f0f0f0fffffff440f0f0f0fffffff000f0f0f0fbfbfaaaa0f0f0f0fbf0fbb000f0f0f0f0f0f44440f0f0f0f0c0c0ccc0f0f0f0f0c0c0c000f0f0f0f0404ff040f0f0f000f0f0f000f040f040f040f040f000f00bf00bb000f000f000f000f000f000f000400ff000a0acece0a0acece0a0a0a0a0a0aaaaa0707070706066666030300000303000000ff00ff0044004400ff00ee00ff00ee00ff00cc00ff00cc00ff00aa00ff00aa00ff000000ff00cc00fc00fc00fc00fc00f000f000c000cc00ea00ea00ea00ea00d000d000d000d000c800c800c800c800bb00bb00bb00aa00ba00ba00ba00ba00b000b000b000b000af00aa00af00aa00aa00ee00aa00ee00aa00aa00ee00ee0055004400550044003c003c003c003c00320032003200320030003000300030000f0000000f0000000affaa000affaa0000fffc0000fffc0000ffcc0000ffcc0000ffcc0000ff440000ff000000ff440000f4f40000f4f40000f0f00000cccc0000ccee0000ccee0000cccc000044440000c4c40000c4c40000aaaacccceeee000054540000545400005050000050500000323200003232000000ff000000aa000000440000004400000000ffffffee00000000ffeeffee00000000ffccff4400000000ffbbffaa00000000ff66ff6600000000ff00ff4400000000ff00bb0000000000f8f8888800000000f0f0cccc00000000f0f0aaaa00000000f0f0202000000000f0f0000000000000cccceeee00000000cccc888800000000cccc444400000000b0b0b0b000000000aa00bb00000000005555444400000000333333220000000000ff00aa0000000000440044000000000000ffccffffffffffeeffeeffffffffeeeeaaaaffffffffaaaa2222ffffffff66666666ffffffff444444ccffffffff44440000ffffffff33330000ffffffff04040404ffffffff00cc00ccffffffff00008888ffffffff000000eefffffff0fffffff0ffffffeeffffffeeffffff55cccccc44ffffff33ffffff22ffffff00ffffffccfffffcfcfffffcfcffffaeaeffffaeaeffff3333ffff3300ffff3232ffff3232ffff3030ffff3030ffff0a0affff0a0affff0404ffff0404ffff00ffffff00ccffff0000ffffff00fffc0000fffc0000ffeec0c4ffeec0c4ffccffccff44ff44ffccff00ffccff00ffbbffbbffbbff00ffaaffaaffaaff00ffa00000ffa00000ff55ff55ff00ff44ff44ff44ff44ff00ff33ff33ff22ff22ff33ff00ff33ff00ff10ff10ff10ff10ff0eff0eff0eff0eff00ff22ff00ff22ff00ff00ff00ffccfefef0f0fefef0f0fcfcccccfcfcccccfcecfcecfcecfcecfafafafaeaeaeeeef5f5f4f4f5f5f4f4f3f3a2a2f3f3a2a2f1f1f0f0f1f1f0f0f0faf0faf0faf0faf0f0f8f8f0f0f8f8f0f0f4f4f0f0f4f4f0f0f0f0fbf0bb00f0f0f0f0f3f3f300f0f0f0f0f3f3a2a2f0f0f0f0f0c0f0c0f0f0f0f0e0e0e0e0f0f0f0f0c0c00000f0f0f0f050504040f0f0f0f04040ff40eeeeeeeeeeeeeeaaeeeeeeeeeeeeee00eeeeeeeeeeee2222eeeeeeeeeeee0000dddddddddddd0000cfcf0000cfcf0000ccfcccfcccfcccfccccccccccceecceecccccccc88888888cc44cc44cc44cc00bbbbffff0000ff44bbbbbbbbbbbb8888afafaaaaafafaaaaaafaaafaaafaaafaaaaafafaaaaafafaaaaaaaeeaaaaaaeeaaaaaaaabbbbbbaaaaaaaaaabbbbbb00aaaaaaaaaaaaaaeeaaaaaaaaaaaa0000aaaaaaaa22222222aa00aa00aa00aa005555ff555555ff4455555555555555cc5555555555555544555544445555ff445511551155115500550055005500550050505454505054544444f4f44444f4f43333ffff3333ffcc3333ff770000ff443333777700004444331133113311330022222222ffffff2211111111111111000f0f0f0fbf04bf040f0f0f0f3f3f3f2a0f0f0f0f3f3f22220f0f0f0f0f0c0f0c0f0f0f0f0f04ff440f0f0f0f0e0eeeee0f0f0f0f0e0e0e0e0f0f0f0f040444440f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a00ff00ff00ff00aa00ff00ff00cc00cc00ff00f000ff00f000ce00ce00ce00ce0055000000550000000effee000effee0000ffff0000ffcc0000ffff0000aaaa0000ffe00000ffe00000ff300000ff300000ff220000ff220000d0d00000d0d00000cece0000cece0000c8c80000c8c8000022220000222200000c0c00000c0c000000ee000000ee00000000ffffeeee00000000ffff888800000000ff55ff4400000000ff33ff2200000000ff33ff0000000000bbbbaaaa00000000888888880000000000ff00cc0000000000ee00eeffffffffffffeeeeffffffffffff00ccffffffffff00ff44ffffffffcccccc88ffffffffcccccc44ffffffffaaaaeeeeffffffff00aa00aaffff00ccffff00ccffff0000ffffaaaaffff0000ffff00ccfff2fff2fff2fff2ffeaffeaffeaffeaffe00000ffe00000ffaa000affaa000aff77ff77ff66ff66ff33ff33ff33ff22ff32ff32ff32ff32ff22ff22ffffff22ff0fff00ff0fff00ff00ff00ffffff22fafa3232fafa3232f8f8f8f8f8f888aaf3f3f2f2f3f3f2f2f0f0f0f0f3f30000f0f0f0f0c0c0c000f0f0c0c0f0f0c0c0f020f020f020f020eeeeeeeeeeeeeecccfcfcccccfcfcccccf8acf8acf8acf8acccccccceeeeeeeecccccccccccccc44cccccccc44444444cc00cc00cc00cc00bbbbbbbbbb00bb00b8b8b8b8b8b8b8b8aaaaffffaaaaeeeeaaaaaaaa00008888aa00bb00aa00bb00aa00aa00bb00bb00a0a0a0a0a0a0a0a0888888888888aaaa777777777777666670707070606060605555ff554444ff44555555555555ff44555555445555554455554444ff55ff444444ffff4444ff444444eeee4444eeee444444444444eeee444444444444cccc44444444444444cc3333ff333333ff22333333333333ff00333333333333cccc33333333333333cc33333333333333aa333233323332333222222222ffff2222222222222222eeee11110000111100000f0f0f0fbfbfbf000f0f0f0fbfbf0000040404040404040400fe00fe00fe00fe00fa00fa00fa00fa00550055004400440050fff00050fff000440044004400440000ffff0000eeee0000ccccaaaaeeee0000cccc0000eeee0000aaaa0000eeee00000000ffffff4400000000ffff444400000000ffccffcc00000000bbbbbbaa00000000bbbb000000000000aaaaeeee000000003333ffccffffffffffccff00ffffffffff22ff22ffffffffcccceeeeffffffffcccc0088ffffffff4444ff44ffffffff33332222ffffffff0000ff00fffffafafffffafaffff0000ffff2222ffa0ffa0ffa0ffa0ff66ff66ff66ff66ff000000ff000000f8f8f8f8f8f8f888f0f0f0f0f0f0ccccf0f0f0f0c0c0eaeaf0f0f0f0c0c0c4c4f0f0f0f0c0c08080f0f00000f0f00000f000f000f000f000eeee0000eeee0000cececececececececceecceecceecceeccccfcfcccccfcfccccccceecccccceecccccccccccccceecccccccccccccc88cccccccccc44cc44cccccc44cccccc44cccc0000cccc0088c4c4c4c4c4c4c4c4bbbbaaaabbbbaaaabbbb0000bbbb0000aaaaaaaaaaaa88887777777777774444555555556666666644444444444400003333333322222222333322223333ff220f0f0f0f0f0fcccc0f0f0f0f0c0c08080f0f0f0f050504040f020f020f020f02030203020302030200ff00ff00ee00ee0000ffee0000ffee00000000bbbbbb00ffffffffffaaffaaffffff55ffccff44ffffaaaaffff8888ffff5555cccc4444ffff0c0cffff0c0cffff0000ffffccccff00ff00ff44ff44f0fef0fef0fef0fef0f0fcfcf0f0fcfcf0f0f0f0fafafafaf0f0f0f0f040f040f0f0f0f0c0c0c0f0f0f0f0f0c0c0c0ccf0e0f0e0f0e0f0e0ddddddddddddccccc0c4c0c4c0c4c0c4aaaaaaaaaaaa2222777777777777770077777777777722223c3c3c3c3c3c3c3c333333223333332230203020302030200f0f0f0f0f040f040000fafa0000fafa00008888000088880000000000cc00cc0000000000aa00aaffffaaaacccc8888ffff3333ffff2222ff220000ff220000ff00ff55ff00ff44f0f0f0f0f0f0aaaaf0f0f0f0c0c04040eeeeeeeeeeeeaaaadcdcdcdcdcdcdcdccccceeeecccceeeeaaaa8888aaaa8888555555550000444455505550555055504040404040404040333333333333ffcc101010101010101000ff00ff00ff00cc0000ff550000ff440000555500004444ffffffffffff8888ffffffffff55ff44ffffff55ffffff44ffff8888ffff8888ffff5555ffff4444fff00050fff00050ffccffccffccff44ff300000ff300000ff00ffffff00ff44fafafafafafaaaaaf8f8f8f8f8f8f8f8f0f0f0f0f0f0c0c0f0f0f0f0f0f02020cccccc88cccccc88bbbbbb00bbbbbb00aeaeaeaeaeaeaeae333333333333332233330000333300000f0f0f0f0f0f0c0c0000000033333300ffffffffffccff44ffccff44ffccff44ff50ff50ff50ff50f0f0f0f0f0f0ff00eaeaeaeaeaeaeaeaaaaa2222aaaa222288888888888888cc0f0f0f0f3f3f3f000f0f0f0f0f0fff000f0f0f0f000000000000ffff000044440000fcfc0000fcfc0000000033332222ffffffff0000aaaaffff00aaffff00aafcfcfcfcccccccccc0d0c0d0c0d0c0d0aaaaaaaaeeeeeeee5454545454545454333333333333ff220f0f0f0f3f3f2a2a0f0f0f0f0c0ccccc00cc00cc00cc00cc005000500050005000000000ffffffcc00000000ffffff2200000000ffff222200000000bb00bb000000000000004444ffffffffffff00aaffffffff0000eeeeff33ff22ff33ff22ff00ff00ff22ff22f0f0f0f0f0f0fcfcf0f0f0f0f0f03030f0f0f0f000000000ccccccccffffffccccccccccffffeeee5555000055550000444444444444ff4400f000f000f000f00000ffff0000ff00000000ff000000ccffffffccffffffccddddddddddddddcccccccccccccceeee44444444ffffff440a0a0a0a0a0a0a0a000000cc000000cc00000000eeeeeeeeffffffffffccffccffffffff22222222fffff0f0fffff0f0ffff0000ffff00aafffcfffcfffcfffcffee0000ffee0000ff00ff00ff00ff44fefefefefefefefef0f0f0f0fbfb0000bbbbbbbb000000000f0f00000f0f00000000ffff0000ff44000000aa000000aa00000000ff00ff000000000044444444ffffffff55554444ffe0ffe0ffe0ffe0cccc4444cccc444400000000ffffffaa0000000022222222ffffff22ffffff22fffafffafffafffaffccffccffccff00ff55ff55ff55ff44888888888888ccccffffffffffffff22ffffffff000000ccff33ff33ff33ff00f0f0f0f040404444bb00bb00bb00bb00babababababababab0b0b0b0b0b0b0b00f0f0f0f3f3f000000000000000000aaffffffff000000aaff55ff55ff55ff00f3f2f3f2f3f2f3f233333333000000000f0e0f0e0f0e0f0e0c0c0c0c0c0c0c0c00000000aaaaaaaaffffffffcccc4444ff30ff30ff30ff30f4f4f4f4f4f4f4f4bbbbbbbbbbbb00005555555555550000ffffffffffffffcce0e0e0e0e0e0e0e0cccc0000cccc00000000fff00000fff000000000ffffccccc0c0c0c0c0c0c0c0ffffffffffffff44ffffffff00004444ffffffaaffffffaaffffeeeeffffeeee505050505050505000ee00ee00ee00ee000000000000ff4400000000000000ccffffffffcccccc0000aa00aa00aa00aa0000f0f00000f0f0ff55ff44ff55ff44cccccccccccc4444c8c8c8c8c8c8c8c833303330333033300f0f0f0f0f0f0a0af8f8f8f8f8f8888877777777666666660e0e0e0e0e0e0e0effffffff0000ff44aaaaaaaaaaaaaa0000000000ff44ff44ffccffccffccffcc32323232323232320000ffaa0000ffaaffffffffffffffaaffffff44ffffff44f0a0f0a0f0a0f0a0aaaaeeeeaaaaeeee00000000ffff0000dddddddddddddd00ff00ff44ff00ff443333333333330000000000000000eeeeffffffffffff4444fffffffff0f0f0f0f0f0f0f0f0f0a0a00000eeee0000eeeeffffffffcccc888800004444000044446666666666666666aaaaaaaa888888880000ff440000ff44ffff4444ffff4444aaaaaaaaaaaaeeee0000aaaa0000aaaa0f0f0f0f0f0f0f005555555555555500555555555555444400000000ffffaaaabbbbbbbbbbbbaaaa88888888888888aa000000000000aaaa0f0f0f0f04040404ffffffffcccc0000ff55ff55ff44ff4400ff000000ff0000ffffffff88888888cfcecfcecfcecfce0000ffff0000ccccffffffffeeeeeeeefafafafafafafafaffffffffffff2222cccccccccccc8888ffffffffaaaaaaaabbbbbbbbbbbbbb0033223322332233220f0a0f0a0f0a0f0af0f0f0f0c0c0cccc5555444455554444fff00000fff000000000ff000000ff0000000000ccccccccffffffffffffccccffffffffff44ff44ffff2222ffff2222f0f0f0f0f0f0f0003333222233332222fcfcfcfcfcfcfcfc00000000f0f0f0f0ffaa0000ffaa0000cccc8888cccc8888ff22ff22ff22ff22ffffffff0000ccccbbbbbbbbbbbbbbaaffeeffeeffeeffee3333333333332222f0f0f0f0404040400f0f0f0f0c0c0c0c000000000000ff00cccccccccccccc00ffffccccffffcccccccccccccccc0000303030303030303033333333333333005555555544444444ffffffffff00ff0022222222222222220f0f0f0f0f0f000000000000ffffff00fff0fff0fff0fff0000000000000ccccff44ff44ff44ff44ffffffffffffaaaaffaaffaaffaaffaaffffaaaaffffaaaa0000cccc0000ccccffffffff444444448888888888888888f0f0f0f0c0c0c0c0eeeeeeeeeeeeeeeef0f0f0f0f0f00000ffffff00ffffff004444444444444444ffffffffffffff00ffffffffccccccccffffffffffff0000ffff0000ffff0000ff00ff00ff00ff00ffffffff00000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaacccccccccccccccc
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
def s0_d_1 := dS 12 [0x95df2d25b4a2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 22 [0xf2d123124a395d023025b3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 4 [0x10dd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x1023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (dH s0_P 0 4 [0xdddd]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2170205185142300190
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16]
def s1_QM : List Nat := [1,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_1 := dS 4 [0x4822]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 24 [0x181231902348220482314823]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (dH s1_P 0 2 [0xd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 5 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x1023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 5) (nx := s1_x_2) (dH s1_P 0 5 [0xddddd]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_2 := dS 4 [0x1023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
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
def s3_P : List (List Nat) := []
def s3_d_1 := dS 11 [0x3ed2202f2f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 21 [0x95d023025b31902304823]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x1023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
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
def s4_P : List (List Nat) := []
def s4_d_1 := dS 11 [0x8a2f021add2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 24 [0xf2d103132d0395d10302e103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 2 [0xdd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x1023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (dH s4_P 0 4 [0xdddd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 13744632839234567870
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,128]
def s5_QM : List Nat := [1,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 6 2 4 1365 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1]]
def s5_d_1 := dS 11 [0x185b2e1d482]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 21 [0xe1d103105b31812314823]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (dH s5_P 0 4 [0x1dd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x1023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (dH s5_P 0 4 [0xdddd]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 17451714848096318
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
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
def s6_d_4 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 1 1 [0x8e]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 465566715463730806
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false),(6148914691236517205,3,[1,2,3],false)]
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,16,32,64,512,1024]
def s7_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 8 8 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,1,3,4,6,5,7]]
def s7_d_2 := dS 16 [0x83d05ed317ad5ed3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 8 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := by decide +kernel
def s7_d_3 := dS 14 [0x83d024417ad244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (dH s7_P 8 2 [0xdd]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_d_4 := dS 36 [0x59102451024a45e1d102451025b451048245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (dH s7_P 8 13 [0x73d25561d2441]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 5 = s7_d_4.length := by decide +kernel
def s7_d_5 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 5) (nx := s7_x_4) (dH s7_P 8 18 [0x225e0d1d11e0d3d313d1]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 503847896420845310
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false),(6148914691236517205,3,[1,2,3],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s8_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_4 := dS 7 [0x1048245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 4 1 [0x2]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 1 = s8_d_4.length := by decide +kernel
def s8_d_5 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 1) (nx := s8_x_4) (dH s8_P 4 12 [0x5e13e01e13e023d2]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 574780672900204538
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(2,[(1,0,1)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s9_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 6 6 127 9 7 128 72624976668147841 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4,5]]
def s9_d_2 := dS 7 [0x68b9e43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 6 1 [0x5]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 1 = s9_d_2.length := by decide +kernel
def s9_d_3 := dS 7 [0x10b9e44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 1) (nx := s9_x_2) (dH s9_P 6 1 [0xd]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
def s9_d_4 := dS 31 [0x57e1024591d102451024a85b7e10245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (dH s9_P 6 12 [0x1240d1223321]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := by decide +kernel
def s9_d_5 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (dH s9_P 6 17 [0x1e022e13e0dddd3e0221e1]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 864141364252511230
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[0,2,3],false),(6148914691236517205,4,[1,2,3],false)]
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
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11],[0,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,256,512,2048]
def s10_QM : List Nat := [1,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1]]
def s10_d_5 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 3 12 [0x1e01e23e01e11e05e1]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 1080317444951510782
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s11_QM : List Nat := [1,256,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 1 1 [0x0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1152376138517843966
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s12_QM : List Nat := [1,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0xbe]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 3458254332640505854
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(6148914691236517205,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,13],[0,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,8192]
def s13_QM : List Nat := [1,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 15 12 4 16 18764998447377 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2]]
def s13_d_3 := dS 38 [0x1fc2f2445b2f02441a8e24438e0244105ede84]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 2 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 5 = s13_d_3.length := by decide +kernel
def s13_d_4 := dS 32 [0x362f1024506d102451024e85105ed245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 5) (nx := s13_x_3) (dH s13_P 2 10 [0xd1d0d1d2d]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (dH s13_P 2 9 [0xdddd5e05e14e]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 4539134736135503614
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s14_QM : List Nat := [1,256,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 15 12 4 16 18764998447377 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0x6e]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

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
def s15_d_3 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 0 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 16918030148870662856
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s16_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 := dS 5 [0x10244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 13185549601790
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
def s17_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11],[0,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,256,512,2048]
def s17_QM : List Nat := [1,1024,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 := dS 6 [0x102455]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 1 [0x26ee]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 8513784823824190
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (12297829382473034410,4,[4,2,1,3],true) := mkSlice (w := 1) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (93823560602965,4,[3,1,2],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SliceProp true s18_R s18_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(71777214294589695,6,[0,4,1,2],false),(3689348814741910323,6,[0,2,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,4,[4,2,1,3],true),(1095216660735,4,[0,1,2],false),(93823560602965,4,[3,1,2],false),(14355442858917939,4,[0,2,4],false),(71776119077928960,4,[0,1,2],false),(3689292520605548544,4,[0,2,3],false),(6148820867675914240,4,[1,2,3],false),(217020518514230019,3,[0,3,4],false),(361700864190383365,3,[1,3,4],false),(1229782938247303441,3,[2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_12
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(1,[(1,0,1)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(2,[(1,0,1)]),(2,[(1,0,2)]),(2,[(1,1,2)]),(4,[(1,0,1)]),(7,[(1,0,1)]),(5,[(1,0,1)]),(7,[(2,0,1)]),(5,[(1,0,2)]),(4,[(1,0,2)]),(0,[(2,0,3)]),(0,[(0,0,3)]),(2,[(3,0,2)]),(4,[(2,0,1)]),(5,[(2,0,1)]),(2,[(3,1,2)]),(4,[(2,0,2)]),(5,[(2,0,2)]),(1,[(1,0,2),(0,3,4)]),(1,[(1,0,2),(3,3,4)]),(1,[(1,1,2),(0,3,4)]),(1,[(1,1,2),(3,3,4)]),(6,[(0,0,2)]),(0,[(2,0,3),(1,2,4)]),(2,[(3,1,2),(1,0,4)]),(1,[(1,0,2),(3,3,4),(1,1,2)]),(1,[(1,0,2),(1,1,2),(0,3,5)]),(1,[(1,0,2),(1,1,2),(3,3,5)]),(6,[(0,1,2)]),(8,[(1,0,2),(1,1,2)]),(0,[(0,0,1),(2,0,3),(1,2,5)]),(2,[(0,2,3),(3,1,2),(1,0,5)]),(7,[(3,0,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,8,9,10,11,12,13,17,18,19,20],[0,6,7,14,15,16,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,256,512,1024,2048,4096,8192,131072,262144,524288,1048576]
def s18_QM : List Nat := [1,64,128,16384,32768,65536,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 48 48 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[6,4,8,5,7,3,11,10,9,12,2,20,19,1,18,0],[22,31,13,28,23,25,26,16,14,15,30,24,35,33,17,41],[38,37,39,27,29,34,48,52,44,56,57,87,45,49,51,65],[71,32,46,50,54,81,36,55,58,59,68,72,73,75,76,101],[180,198,278,40,53,67,82,83,84,92,93,94,126,132,134,182],[21,42,43,60,62,74,79,86,88,97,100,102,108,110,117,122],[123,130,133,145,154,155,158,159,169,171,189,199,64,70,77,80],[85,91,95,96,98,103,109,111,113,114,115,120,127,135,141,144],[149,151,153,156,163,164,167,168,170,172,181,185,186,190,192,201],[209,210,211,225,226,255,283,284,61,63,66,69,78,99,104,105],[106,107,116,118,125,128,136,137,139,140,146,147,148,150,152,157],[160,162,166,173,176,177,179,183,187,188,193,197,202,207,212,213],[214,220,221,224,244,279,281,292,293,309,310,47,89,90,112,119],[121,124,129,131,138,142,143,161,165,174,175,178,184,191,194,195],[196,200,203,204,205,206,215,216,217,218,219,223,227,228,229,230],[231,232,233,238,239,240,241,242,243,245,246,248,249,250,251,252],[256,257,258,259,261,262,264,265,270,271,272,273,274,280,287,289],[294,295,296,297,298,299,300,301,302,304,305,306,307,308,311]]
def s18_d_2 := dS 33 [0xfa0bee83023d903f3023dbae387dd9ca3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 48 1 [0x1a]) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 4 = s18_d_2.length := by decide +kernel
def s18_d_3 := dS 409 [0xfa240be4ab8b22a4f5e8b22a48b2c03fa848b24913f4fa0b3ee84fa0a879d440efa0e84faabd2ae84fa8b2ae848b2a8ca48b22ae84070da879d40b87d0ca40b023dca4023da03f540b0279d487d0a8ca4023da8ca4023d2ae84d5e02a8402d979d403d02ae8403d5942a402b03fa8402c2d413f48b242a491d8b22a4023deed548b24cad4020a623f4ecd0cade8402223fe84d5e02d9402d9523f403d015de8441d2d9ca40b2d9ca487dd9e85401d015de8403d59415d4592d9ca48b2415d459259dd9402c3ed3e401d02ae84]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 4) (nx := s18_x_2) (dH s18_P 48 22 [0x4c8c8cebebd8c8c6acbdcb43c3cebdebebcbd1a]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 46 = s18_d_3.length := by decide +kernel
def s18_d_4_0 := dS 1454 [0x59242ad9503d594a8550b2e242a5a0d02c2da8502c2d2aa8595e02c2da850259dc2da85590259da85dcd0242a5024aa8ca5ab18b25526d8b24558b7d2f2455a0d18b24518b242a591d8b2a855102a879d540e102e85fa102ae853ad02a8ca502a8ca14d5022ae814d502e023d455102c2d2a5e1d8b24550b0268d55025b2ae85b0d0242a5ecd024cad58b240a55024cade3e50e2e4e3e5552d020ae85020acae8585e020ae8502cad0ae85ecd00ae8550e2e0ae855ab41d4825552d41d4824541d4824ca5d1d872f245503d02415d552d02d9e8502d9ca402d9cae85bcd02d9e850215dd9e8503d0d9e8550cbdd9e85541d2d9e855ab0b2d9550b2d9e85587d24d9550482d9ca5048215de85022cdd95501d41d4845501d02415d501d0d9e85541d72d48455072dd9e85570e072d455a5e048264d50482c3e64d5b72f48264d550264dd9554822ae47954821f2f45548f2ef4d45572df4d4579548264d5795594824ca55948c9e455482df2f455bcd5924d95592415dd95ab592d95503d594d95559cbd4d955592d9e8558b24d9554bd24d95559482415d503d5948455d1d592d9555972d4d95559482459d5592c2dd95501d41d1455a5e10264d5102c3e64d50264dd3e5503d59145518b24558b48245504822ae85022cda85501d0242a501d0a8e855072da8e85502a864d550b482e8555948242a5d1d592a855d1db0d2455,0xfa02aa8e85fa0eede855faabda8e855fa8ba8e855fa02a8ca5fa022ae858b2a8e85517d02a8ca517dfa0e85552d070da8e85070da8cae85a0d070da8e85070d2aa8e85172f070da855070d2a8ca5fa070de85541d02a8ca502a8ca25d552d0b02e850b02ca40b02cae850b87d0e8550b02023f550b023de8554bd023d4550b8b24550b20ae4550b02a8ca5a0d0b02e850b022ae85fa0b0e85587d0a8e8550223d42a5070d23d455023da8e85503d0242a502a8d9ca5a0d02d9e85022ad9e8503d0a8e8550cbda8e855fa0d9e8555902a8ca5a0d5924d95]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 46) (nx := s18_x_3) (dH s18_P 48 166 [0x7b7add07a5b0dfe7a0cfedd8b147ad7a0c15b0e9a35fe1cfe2afbd6adcdd9afb04fe03fed9a1bfe0ddc401bfe5cdd5c6c33fe0bfed2a2afb09fed2a6c7bd7a0db33fe0bfed0bfed1d19cd5bd8b7b8aaaa7ad1afe32fedaaaad31afed00cec0afe4c17fe2add2e2afb9adb5b0c5b5b09fed2aec7bd00d0ddcd1aabac7bac3d002aabab662a066db0afe4c1add00d39cd03cdcb7bcb3d1ab63]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 := dS 273 [0x41d12c0dca55912c0dca5591259dc0d5faabd242a5e5e8b2455a0d8b24a858b242a48b242a558b242aa85ab8b2a8554bd8b2455f5e8b2a85508b242a5fa8b242a517d8b2455e0e0242a5272f024558b70d2455070d2baea8502b3ee8402b3ea8e850fe02a8e8502a879d402a879de8540e02a8e8552dfa0a8e85fa0a8cae85a0dfa0a8e85fa02ae84]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 46) (nx := s18_x_3) (dH s18_P 86 67 [0xcdb9c36fed0e2c8c2c2c0cfe91fe1a37fe2c0ffe2c1a8cd8bdd8b0efe8c2cd8b7a441eaaebeb331efe3411441cbc34fe01feebeb1dfeaaaa17fed7a5b5b09fed7ad2e7a36fe0efe]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := (s18_d_4_0 ++ s18_d_4_1)
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append s18_l_4_0 s18_l_4_1)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 179 = s18_d_4.length := by decide +kernel
def s18_d_5_0 := dS 1475 [0x468d5652d19024e8619024cae8685e0240a5024cad0a5ecd0240a56dfe0240a560240ae3e560e2e240a56020ae855c2e4824554821ae45552d04824e8604824ca504824cae86ab0482e85641d48245541d4824e8560482c9e45604822ae456d1d08d2f2456d1d022cd45604822cd456bcd024d9502415dd95ab02d95503d024d9560cbd24d95602d9e8550b24d9550482415d5ab0482d95603d04824560482d9e856d1d02d955d1d0ad02456048246ae5606d01d04845601d0484e85601db0e0245601d024d956048245ae5670e048245604ed2f4d456d1d02f4d456072d484e856072d24d956072df4d455048264d550482464d5648f2e2455c4d48247954ed48247950ad4824579601d48245796482f4d4579672d48245796ab59482456c4d59482456594824e856b0e59482456594ed482456d1d592455d1d594824565924d955594824d95601d594845501d594824565972d4845559b8e482456594824c2d56593ed48245659482f4d45641d14824561022cd45603d102456102d9e85610246ae5606d01d1045601d104e85610245ae5670e1024561072d4e85610264d55102464d56d1d591245659124d95601d26d024565926d482456048242a5fa04824560482a8e856d1d02a85501d024a856072d24a8560b482455594824a856d1de1d024560482468d567ad48245560e0482456d1d025b456072d5b455b0d482455,0xfa1abd245618b2455108b2456fa18b2456a0dfa10246fa10242a618b24a856a0d1070d2461070d242a652d102a8e86102a8cae86a0d102a8e861022ae851022aa8e86fa10a8e8561070da8e8563ad02a8e85602a8e814d560b102e85610223d456a0d0b102460b10242a65910242a610b2e2456102c2da8561024a42a6dcd102456fae1d02456e1d02a8e8560be1d02456972f10245610268dc0d5602468d14d560268da8551024123f5607ad24a85610ec2f2456e0e102456b0d124c0d56102483e56b0d26d02456025b42a560e02a855025ba8e8560b025b456b0d024a856025b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 179) (nx := s18_x_4) (dH s18_P 48 727 [0xab53b3b9c127fe35fc0d1e35fc0d4a3ca06bfe0e0556655111e500d51e0505523322e1b42fe1e312fe2e54e3d0e60d506696fe3241fe36a6a95fe1ebb31e82e36afe26fe9a69fe3b3b333b3bd24fe300d384a83d625fed68fe0b0b3d33ddd331e6add3e02a2a0e00e91e2a1e72a2a3323fe3ffecccc31e2a3cfe2a63fe332b2bbc2b33222fe3efe2b2b40fe01a1ad0e039fe10fe221e033dd3bfe008035fe1dfe60d01ffe91ffe996051a1a67fe56a62febb54e1a50e2a3dfe52a66fe53b2a2a34fe3b1a0e2a21fe004fe00e1a2a2a0e1ad65fe03fe90001fe564fe01c1bfe6c02add2addd91c1e1add1a1ad005fe002fe1e055d0500d1a1a00d6c2a3afe1e2a38fe53333fe3b33ab9961fe00ecdd9911fe0ffe4c0551a1a5000fe00e2a99d05011fed003dd904b09537fe0dacb50ffe0d05d01c0bfe0d5775770dfe1e6dd91c0e70cfed71e622a2a9d9b01a1a62e1a65e1a60efe99661a1a771e1a9921e2ad22632329d2992323dda0dfed6631a1ad04fe1a1a0e2d02fe0036d8836d1a1a0e000fe00fe99ddd000fe0dd0d1a1add05c002dd6d0bfeec64b668a968a9d0e92e60e2dd0990e696332fe330fb019fefc016fe16005dac0050050afedd6d1e72106db3c0dd30e82a0c1e2adc5339c3b3300d3d990ac0afe4c0551a1a50e03c00e11e9ddd0935d00dab00d00e522661e02d0d63000e53e866cb00650e60e7d0e53e2,0x8b0d6bd8b6b6b98fe8b8bd08bec08b6b26ffe143fe7c57b7b6efe7a7addd317c7c7a7a881eaa14fe328fe0e3d1d4e17b7baa13fe0eaa42feaa0c3343fe3d0d41d3d4abaab4c600d56a6a]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 := dS 1157 [0x4d652d102c0de86102c0dca5102c0dcae8641d12c0de856591024ca6ab5912c0d565912c0de85695e1024c2d6102459dc2d6ab102c2d5659102459d65912c2dc0d56fee102425d610241be25d6ab10225d5641d12425d561024a41be61c2e24a4561024a4ca641d124a4565912425d561024113f56672f02ed245602ed2cf2f456592ed2455a0dfa024a86fa0242a5fa0242aa86abfa02a856faabd24a8568b24a85508b24a856fa8b24a85617dab02a85617dfa024560dc2f24a8560242a14d5ab02a814d56e0e024a856a0d070d24a86070d242aa86ab070d2a856070d2414d56fa070d2456070d2eeda856020ae4a85652d02a8e8502a8ca402a8cae85a0d02a8e85022aa8e8502eeda8e856fa0a8e855fa02a8e85617d02a8e856070da8e855070d2a8e85641d02a8e85602a8e825d56ab0b02550b02e8550b87d02456dcd0b024560b0223d4564bd0b02456a0d0b0245a0d0b024a860b0242a50b0242aa86ab0b02a856fa0b0245617d0b024560b02414d560b070d24560b02a8e85687d024a8560223d4a856a0d024d950242ad95ab02a8d95603d024a8560cbd24a856fa024d956070d24d95602a8d9e856a0d59024a86590242aa86ab5902a8565902a8e8565924a8d9560b2e24a8564bd024a85602c2da8555902c2da856a0d024a4a86024a42aa86ab024aa856dcd024a856028f2f4a856024aa8e8565924a4a856,0xf62f1024552d06d102e8606d102cae86ab41d1025652d41d1024641d1024ca652d102425d61024ca25d6102d2f245652d3ad102463ad1024ca652d102414d61024ca1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 179) (nx := s18_x_4) (dH s18_P 144 578 [0xfe60fed5c0122002b45fe0e05da96009988001e931fe31bb88fe4e7a07fe7a54fe1e7a7c7c7a7a55b1fe29fe87fe86fe85fe7c581fe37b7baffe7a0aefe0b0bda5fe906bdddddd6b8b8b84fe56fe6ba3fed01fed6bd0904ffe01feda4fe56fe8b6b0141430fed7a57fe0551b50e1b57a1b13fe58fe51b1b4aaaa41d5052fe1851fe7a7a314d4a15fe0b0bddca0b0b02ffe881155fe7ffe7cfe23fe17fe17fe0e1dd2e4187e180fe53fe28fe7dfe1e1a1fe4efe5b3cfe9dfe5b2bfe5b45fe5b4453fe328fe3d2e1a7fe7efe50fe5b06fe5b7bfe22fe5b5b881131fe52fe2efe76fe09fe09fedd0e410e4aaaa13fe3d1e11e407fe81fe54fe13fe51fe114dfe2dfe117b7b834a4a41a6fecacadd7add7ad30fed4cfe49fe440eca15fe00dd0dd0b30fe15fe300ddd14cacadddd44fadba15fe00ddfad3bfe0e041d0e021fe0e9a6a9add9ad6a6a1e07afe9ffe005fed9a6a6ad20fe4ffed79fed6c09b2ffe6a2efe1e6a553e6a51e9a4dfe5e9a29fe9efe556aab59a21fe6a4cfe0d09a6a6bfe6a9a09bd4bfe0ddd9bd05fe78fe4afed20fe14004ad0dd51a1a76fe56a2afebb52e1a52a50e2a77fe52a2dfe53b2a2a48fe3b42a2a21fe411ad2cfe74fe096b6b575fe00db7a49fe0001fe04b6cd419dbdd4bddd05fe02afe173fe48fe47fe5146fe04fe14d02fe00dd3cd6b6cd36b6b6c03dd1d11d333e0d5c0029fe5d6bd0e0,0x11221140fe03ffe15afe50fe3efe112b22b06fe0514fe13828fecccc23fe4e159fe0e18fe3cfe18fe16fe0e2b5afe2b2b22fed3bfe059fe2bfebc04fe44d02fe0072fe1271fe289fe7]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := (s18_d_5_0 ++ s18_d_5_1)
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append s18_l_5_0 s18_l_5_1)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 264 = s18_d_5.length := by decide +kernel
def s18_d_6 := dS 1178 [0x25d573ad1024563ad1024e8571024e814d5746e10245610f2e2456c4d1024796ab102c0d56102c0de856ab59102457c4d59102457591024e85759124c0d565910b8e24572fe1024561024c2d56591024c2d57183d02456ab1024a457e52f1024a457852f102456102425d561024a425d57c4d1024a4571024a4e85759124a45667d1024561024af4d4575926d10245726d1024a45791d590245691d024a45602ed2455a0d024a850242aa85ab02a855fa024a85617d024a856024a814d56070d24a85602a8e8550b024550b024a856024a8d95659024a856024a4a856a0d10245a0d1024a8610242a510242aa86fa102456fa1024a8571070d24561070d24a857102a8e8560b1024560b1024a857591024a8571024a4a857e1d1024e857e1d1024c0d57e1d024a85617d102456102468d56e1d102468d57107ad245660e102456102414d561025b4e8571025b4c0d57b0d1024561025b4a45726d025b456025b4a856e1d025b45606d190245619024e8560240a55ab0482456c4d04824560486ed245606d048245604824e856b0e048245604ed482456d1d02455d1d0482456024d95504824d9560ad048245601d04824560482f4d456072d482456482457955948245506d10482457104824e857d1d1024561024d9560ad10245601d102456102f4d4561072d245659148245626d048245604824a856e1d048245604825b456,0x10c2e245681dc4d10246102703f5528e02455106ed2445d61021ae45610a8e2456138e0245652d1024552d1024e861024ca51024cae86ab102e85606d102e85641d10245641d1024e8571024e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 264) (nx := s18_x_5) (dH s18_P 48 2620 [0xd2d3dd0772e1a70059590026fe069fe3efe66fe1a1add5e00ffe1e04a4a221e2a94fe52237fe2333e2a73d32e80e2a0e22a2a922fe3e2a73d2e963fe2293fe23e80a0e92e2a1a1a2a2e00e1a5e092fe2e02a1a1a9024fe0d9d93e02a1a1a90024fe09968fe967fe91a1a001efe0e932235579d4e95d1a1ad2ad2e024fe002a1a1a2ad55d0e0d0e00e1a00d3e01c2e032255d35d099d5570d51a1a1e2ad090553dfe565fe1a1afb501dfe04b4bd5790e73afe1e63222a2a7d770e5db77ddd99d71e91ffe36fe0efe2e93222a2a9d050e92990a0a0e93222a2ad50995dd2e564fe798a39fecb58a1cfe8adada7d9d77d7932230077dd0e71e938fe0dfe62e931e727700ee1ad2dae1a0a2e2d4e1addddd220d22606d0d22d0dddd06dd1cfed6d1e2606d1e00ad6d3602fe0e695599553235959103fe01fe61fed005353019fe4a1a1a0060fe02a1a1a90e0fc099ac99c2e912215569d6be01225511516fe099d5560d1a1a505c054b54b3e054b54b1e0651e7122116d1e70e6dd60e932fe99ec72e9122119d150e9332e9220e912211d51991e65dada51e78a8a6d1220e166dd0e65e90c663c2e622e9dd69665ffe22606dc2e63e2334e6366220e2a5d522d22e838383838e2880e32255d351e3d5570d14418e0d050055d5d88d52e0d033d570e588770e322307d0e721e52e7d0e732230d501e3d0e50e8a1e5d6588d63e8a1e6,0x33442e354fe5530fe1a2fe7afe553b6e11e35535353537c0eba7a0bbaba4efe1e0b5efe12211eba5500d2ffeddd00b0b2ebadd557dfe0b556600d30eba0eca61221caca0e35e7caca4e60eca0e7dd5515febaba3655babacaca1d33d1dd1d61e4a1e4d6d67cfe03fe001441d0e4ad4a4a002efe4a2afe4a04a19fe0ab00d009a6a6a9b1e04dfe9b48fe9b0e0fb09b9b12211e062ffed6557e0dd5509b552e02d05c60dcd5560d35532dd557da535383352efeca6635064afe0078fe551e35d55fadd5144112e52efa4bfefa55330577fe066fafa1e71160e2664a3e70e61220eaa6fafa4a4a0e6d04afe0fad1e4ad1e4adfa4a4a47fe4a0afe35506647fe122117d6e7dad771eda71edadb75661b0e62bfeea1e64c122151e6006d1e61eea12255115aaaa665bad5501b1b54a4a554a4a58304a4a0e6532afe06502dfe0358ad6675fe6674fe1e6cb8a6122116d0e60e8a1e61e8a0dada660e7880e1b533d50e32e8771e3855d352e34410e52eeadea6eaea1e57ead33d5d5506550e7377d332e70e6a772e06606322303e72e6322d233daa0776a6a0e077e03e4a9bfe00e4a04a3d88d330e03e3883dddd0e0d05ee02e1a6cfe0012fe041fe1e211fe2332e1a31a395531e21a1a33223e2a20fe2210fe2332e2a0e1a95531e2d2330e2a0e22e2a771e2a950e372e2d770e30e1a770e03ffe71a1a61e066322300e79552e7322,0x8fe0e053531e02d070e08bfe08fe773e2d2d0e07700d0031fe7d06607fe662e066da51e7122115d5e70e59966775ffe3558813571811e06614414e0600e6d2fe02e614413e00e61e02eda002e2a8830e02a2a8833e0d9d900e85e0d2e00e30e8d1fe55c9fe0e4c2fe44b8feb7fe588fe5bb1e485febba9febb102ee435e1d0fecffe5cbfe5c8fe4e1c1fe11b6feb5fe587fe53b7e184fe3ba8fe3b445e1cefecdfecafec7fe1e1bafeb4fe012feb0fe058fe082fe01e44e15e47add7addba0b0b5ccfe55bfebabac0febabffeb3feadfe1441ca5bfe00e0b1eba5500d55feddd055dfa665d55fa8afeb2fe51150e41e54bfefa5ca505d014455110e5d1b0e5dea2bfe5ea4a4a5ba0e5c6feea06fed5505afe5dddca665bfe55dcacabefecabdfe1441bad0eca0e0ad05559feacfe83fe0d011d44d1d11d44d18afe4a4a06fe0ad11e41e1ddd06fedd1440d0d0b9fe89fe026fe86fe057fe0031fe00d1e09a9a6a6a9a0e0dde09a6a6a9a3e0dddd025fe09ad6ad6ad9add09b9bdddd0d0025fe51e014413e0d55fed83fe55144551155d1a55d2a0e5d0fc504b4bd55dd55d0d1a1a5025fe51e056fe0ddd0600d001cd2e007fe01441d55d1e0d0d1e007feddd0dada1441d55d2e0d1e007fe0d0e01e45e21e43e809ee23380fe5553fe452fe7bfe5520e11e8558585858114e48e151fe9e1a0fe3b4ffe3b7e12e349fe2e31afe,0x5e11e21e128cfe1e13e344fe2311221e45e7e4fe12be49e25e43e83e29e49e25e43e83e21e1d22e711226e14e71e11e6113e36ffe23771221ae02e70e05350e76612210eea1e6006501b1beaea0e60e51e45e21e43e809ee290fe1e490fe44e2fe2e0fe24dafeccccdefe8dcfe844c5fe47ffe73fe6efe114e404ee1d9fe11d6fe2bd3fe2b5e1c4fe17e39afe330e48ffe5e18ffe11e1fe2bdffe2b1d8fe2b2bddfe3dbfe311c3fe17efe46fe6dfe443e1e3fe5dfe000eaa6cfe3e4661e14aaaadd0e42e71e12e766d2e08bfe2e043fe062fe12219e05cfe3553dd05cfed7fe0bcfe14fe770e041dd7705cfe00bbfeaa0efa4a54a512210efa1eca775d0e5dd4a550fe66041dd66ba54a06fe1e4224488225e43e21e84463e46ae43e2445e605fe20e63e12220fe2880e14e2005dfe1e18efe0e012fe016fe3e01e1441e1dd1d1161e0440e060044d2e08dfe3e026fe003fe008efe58fe11fe0d5fe414110fe6622d008fe8dfe57fe0ffe0600d2e008fe00d001c05c00220e008fe0e0d4fe0e00cfe662663e0122101e72e6122d211dd061e0666e0535300abfe079fe002d008fedaafebc060012211650e63e8a56650e60e505dfe82fe414177228cfe2e74e0122105e799553122d211dd070e0d0]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 124 = s18_d_6.length := by decide +kernel
def s18_d_7 := dS 190 [0xab10245610245286c4d10245681d1024561024545d6106ed245606d1024561024e856b8d102456102457961024c0d56591024561024a45626d1024561024598691d02455024a8551024a856e1d1024561025b4561902455048245510482456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 124) (nx := s18_x_6) (dH s18_P 48 950 [0xed4a4a1e5a40fe5a05fe5a5a39fe4a1c4a01cfe4a02fefc04e10e23e1ce25e13e33e3a7e122332233227e300ee4d2e2d2d6e46e22e43e3a4e86e47e81afe3a0e8110e20e0d5e012210044fe014fe3e0d0e00e49e09cfe2e3a1221000a04b4b00fe00c6e038fe4b1dfe4b3e3ad220d22606d04e3ad2e3a27fe0e3a42fe22606afe63dfe3afe2e61e3a5efe3adb3a3a3d1e23700d7dd001e3a27fe3a0a6fb7d60a7d2203d1e23700d7dd00d22707d08e3a27fe3a3ad3e3a12fe22da097feda23fe1ffe0d7dadaacd0a77da0efe73e3a03ee1d2d20a0a6e12e0a0dfe2e0a4c0a0a7e1883388338833883e35e45e31e2336e403ee26e32e43e0a3e22e18830e5a11882e0d0d01e0a5a6e0ad0a0a1d44d1d2e5a0e0a1441dddd0e5ad5a11440dd000fed2e0d0d033d8d0e8d3d330e5a3e3883dd10fe51efe5dd0e5ad5a11883dd000c53e0d0d0111e43e15e0a11fe0e0a0cfe0e0a00e0a9c0e0a38833883fa6d63883fa7d2e74e0ad2e0abc3e0a3c0a0e31e833fafad6dd060e0a3a7fb6d73a60abc0a3880e31e833eaead6d5eaea3883ea6d61e3883ea8ad8ad68a8aac53a668ad6d5e0ad0a0abc0a0ad6e0acb0a0a322332230dd09e3a4e0ad3e0a3a0a0ad220d22d0dd0d22d0dddd0dddd0e3ad3e3ad2e3a0e0a322332230dd0331e23300d9d500d5d9d5d93a0e83e3ad2e3a0e0ad0a0e20e0a00e0ad0e0ad0e0ad0e0a1e3a5e0a,0xbe12dfe6e172fe1170fe26dfe25e141fe17e334fe334e41144114411448e3be11e28e103ee22e88e13e83e22e14efe9e146fe3e129fe213fe25e16e304fe338e11e20e1d8e34e4d8e49e25e43e86e25a2e4d0e40e17e20a2e8d2e86e45e13e24cfe4e405ee24e86e43e83e28e1dbe10e46e12e71122d8e100ee303fe332e11e410e5a2cfe5a0e1441e0770770014412e5a1e67735fe61bfe19fe0111e4115a2cfe5a2e044fe6d7000a610fe6d60a611d2d0e4d1d1d2e5a2cfe5a5a11e43e1d0e5a11440dd0014fed000e5a71fe0045fe0099fe001441dd4a4a1ef]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 23 = s18_d_7.length := by decide +kernel
def s18_d_8 := dS 6 [0x102455]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 23) (nx := s18_x_7) (dH s18_P 48 44 [0xd5ad5adddd5add5ad3ad3a5a3ad3ad3ad3ad0ad0a5ad0add0ad0ad0a3ad0add3a]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 17732914946965502
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21],[0,16,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152]
def s19_QM : List Nat := [1,65536,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_6 := dS 6 [0x102455]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0x22ee]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 17942646790012606
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (6148914691236517205,6,[2,1,4,3],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (17361641481138401520,4,[4,1,3,0],true) := mkSlice (w := 4) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(71777214294589695,6,[0,4,1,2],false),(6148914691236517205,6,[2,1,4,3],false),(14757395258967641292,4,[4,2,3,0],true),(17361641481138401520,4,[4,1,3,0],true),(1095216660735,4,[0,1,2],false),(280375465148160,4,[0,1,2],false),(6124988953138320640,4,[1,2,4],false),(217020518514230019,3,[0,4,3],false),(361700864190383365,3,[1,4,3],false),(1229782938247303441,3,[2,4,3],false)]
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(0,[(0,2,3)]),(1,[(1,0,1)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(1,[(1,1,2)]),(1,[(1,0,2)]),(0,[(0,2,3),(1,2,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,7,9,10,11,12,13,15,16,17,18,19,20,21],[0,6,8,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,128,512,1024,2048,4096,8192,32768,65536,131072,262144,524288,1048576,2097152]
def s20_QM : List Nat := [1,64,256,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 18 18 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[4,7,8,5,9,1,2,3,6,0,18,19,21,15,16,27],[33,10,11,12,13,14,17,20,30,31,32,34,35,38,41]]
def s20_d_4 := dS 160 [0x102ced6be5ab83d025583d02ced55102ced5cd5abd8d0255d8d02ced5512c2f0255ab132d4a55fb2f2459851d2f2459850c2f045985023e4598500d2f24550245733f502d9e45502459be532d4a45985]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 18 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 17 = s20_d_4.length := by decide +kernel
def s20_d_5 := dS 228 [0xab5910256102456be683d02455abf2d10256102455cd6d8d02455ab1024a56ab132d0256132d04545d6132d245796132d4a45510245a33f636e02459864ee02459860245980fd60cd2f2459865a0245986bc0245986024598f1d61a0245986590245986f2d0245986024a4598632d0245986]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 17) (nx := s20_x_4) (dH s20_P 18 72 [0x86a30d22add1222a8ea30d21add1441a5a5a0d6363dca160e1220a22302dd4a03230dd3a03430dddd0ad03]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 24 = s20_d_5.length := by decide +kernel
def s20_d_6 := dS 82 [0xab1025581d1024561024545d6881024561024579659102456f2d1024561024a456132d024560245985]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 24) (nx := s20_x_5) (dH s20_P 18 209 [0x5e04b3b2b1b1e07e803ee0110e01100770e00e34e12e210e35e01e71e0677176a4a7722e0110e01100660e00e32e14e410e35e076611e60e0660b3a66200dba16110e22a2201d00332e150e2d0e2daa1771e4da4401d00332e150e4d0e4d9a01600334e1fa118a1a1665d7a2d4d22d1102d0e020e30e21e40a5e250e38e0dddd5e0dddd5e0dddd]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 10 = s20_d_6.length := by decide +kernel
def s20_d_7 := dS 6 [0x102455]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 10) (nx := s20_x_6) (dH s20_P 18 26 [0xd1e900dd00e900dd01e9dddd0e5dbe5]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 216172773574180862
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s21_B s13_B s13_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25],[0,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432]
def s21_QM : List Nat := [1,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 24 8 256 (ofL [72340172838076673,4521260802379792,72340172838076673,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 := dS 6 [0x102455]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 1 [0x21ee]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 265712352306921466
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s22_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (6148914691236517205,6,[3,1,2,4],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (1085102592571150095,5,[0,3,4,1],false) := mkSlice (w := 0) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (18446462603027742720,4,[3,2,1,0],true) := mkSlice (w := 16) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (361700864190383365,4,[3,4,1],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false),(6148914691236517205,6,[3,1,2,4],false),(14757395258967641292,6,[0,2,3,4],false),(1085102592571150095,5,[0,3,4,1],false),(18446462603027742720,4,[3,2,1,0],true),(14355442858917939,4,[0,2,4],false),(57421771435671756,4,[0,2,4],false),(361700864190383365,4,[3,4,1],false),(868082074056920076,4,[0,3,4],false),(1229782938247303441,4,[3,2,4],false),(4919131752989213764,4,[2,3,4],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(1,2,3)]),(0,[(3,2,3)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(2,[(1,0,2),(1,1,4)]),(5,[(1,0,2)]),(5,[(3,0,2)]),(0,[(3,2,3),(1,0,4)]),(2,[(3,1,3),(1,0,4)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,23,24,25],[0,2,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,16777216,33554432]
def s22_QM : List Nat := [1,4,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 20 20 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[5,7,6,4,1,8,0,2,11,12,14,3,18,19,9,10],[13,16,21,23,24,32,15,17,20,22,29,30]]
def s22_d_3 := dS 10 [0x19f2f63e54]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 20 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := by decide +kernel
def s22_d_4 := dS 92 [0x6b2f02455172e263e558fe024554b2f024550fe2f4a855a0dab02a85ab022aa850ad2f2455024a13f5506e02a855]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (dH s22_P 20 2 [0xd7a]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 10 = s22_d_4.length := by decide +kernel
def s22_d_5 := dS 179 [0x1020f2f456662f102456102463e5648e02455c4d48e0245606e1024561fe1024561024ca56ab102e856c4d104e856e5e024a856a0d024a856024a8502d60242aa856ab02a855c4d024a856024a8545d6fa024a856024a814d56]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 10) (nx := s22_x_4) (dH s22_P 20 88 [0x224a4ad20d18a3a2a3a2a11d8a3a2a3a2a1ea0205a5ad20213122da6a02aa011d020a7a209a1220dd202000e21102dd20d2201201120ca]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 19 = s22_d_5.length := by decide +kernel
def s22_d_6 := dS 49 [0xab10245610245286c4d1024561024545d61024e856024a855]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 19) (nx := s22_x_5) (dH s22_P 20 156 [0x3001b21e00e2aa00a00331bad10e02e20e0a10e3030e0d331222e0221e026a33100113110b59590e19a1e10bad0331e51e91e1d1d0e1d3303132e53e833584e1fad33dd011d10e01e50227e00e24e100ddddd2e00e4d1d1d1d12e21e022ae01e2]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 6 = s22_d_6.length := by decide +kernel
def s22_d_7 := dS 6 [0x102455]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 6) (nx := s22_x_6) (dH s22_P 20 26 [0xd0d0d1ad1a01ad1a71e6774e61e74e4d7e4]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 16918030294899550954
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,4,[1,0,2,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,4,[1,0,2,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,5,6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,2,4,8,10,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s23_QM : List Nat := [1,4,16,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 := dS 6 [0x102455]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 1 [0x0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 17213020468607512298
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,4,[2,0,1,4],false) := mkSlice (w := 0) s24_B s15_B s15_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,4,[2,0,1,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,21,22,23,25,26,27,29,30,31],[0,2,4,8,12,16,17,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384,32768,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s24_QM : List Nat := [1,4,16,256,4096,65536,131072,262144,524288,1048576,16777216,268435456]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 := dS 6 [0x102455]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 1 1 [0x0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def stop_T : Nat := 506381210675052390
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,0,8),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,9,[4,0,1,5,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,8,[3,2,0,4,1],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,8,[3,1,0,2,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,7,[3,5,4,0,1],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6148914691236517205,7,[3,1,4,5,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,7,[3,0,4,1,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (16711935,6,[4,2,0,1],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (252645135,6,[3,4,0,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4042322160,6,[3,0,4,1],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1095216660735,6,[1,0,5,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (16557098929935,6,[3,5,0,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (23925738098196565,6,[1,4,5,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12297829382473034410,5,[1,5,2,4,3],true) := mkSlice (w := 1) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (14757395258967641292,5,[0,2,4,5,3],true) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1431655765,5,[3,1,4,2],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4222189076152335,5,[4,5,0,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (5787213827046133840,5,[3,1,4,5],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3435973836,4,[4,0,2,3],true) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (56294136361779,4,[0,3,5,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (187647121205930,4,[5,1,2,3],true) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (225176545447116,4,[5,0,2,3],true) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (71776119077928960,4,[2,1,0,5],true) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (1229782938247303441,4,[4,3,5,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12249977906276641280,4,[1,5,2,4],true) := mkSlice (w := 9) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (18374686483949813760,4,[2,1,0,5],true) := mkSlice (w := 24) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3855,4,[3,0,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (61680,4,[3,0,1],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (983055,4,[4,0,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (5570645,4,[4,1,2],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (15728880,4,[4,0,1],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1347440720,4,[3,1,4],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (64424509455,4,[5,0,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1030792151280,4,[0,1,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (22518341739479120,4,[1,4,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (219043332147,3,[0,5,2],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (365072220245,3,[1,5,2],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (18764712120593,3,[3,5,2],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (4785147619639313,3,[4,5,2],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,9,[4,0,1,5,2],false),(4294967295,8,[3,2,0,4,1],false),(281470681808895,8,[3,1,0,2,5],false),(1085102592571150095,7,[3,5,4,0,1],false),(6148914691236517205,7,[3,1,4,5,2],false),(17361641481138401520,7,[3,0,4,1,5],false),(16711935,6,[4,2,0,1],false),(252645135,6,[3,4,0,1],false),(4042322160,6,[3,0,4,1],false),(1095216660735,6,[1,0,5,2],false),(16557098929935,6,[3,5,0,1],false),(23925738098196565,6,[1,4,5,2],false),(12297829382473034410,5,[1,5,2,4,3],true),(14757395258967641292,5,[0,2,4,5,3],true),(1431655765,5,[3,1,4,2],false),(4222189076152335,5,[4,5,0,1],false),(5787213827046133840,5,[3,1,4,5],false),(3435973836,4,[4,0,2,3],true),(56294136361779,4,[0,3,5,2],false),(187647121205930,4,[5,1,2,3],true),(225176545447116,4,[5,0,2,3],true),(71776119077928960,4,[2,1,0,5],true),(1229782938247303441,4,[4,3,5,2],false),(12249977906276641280,4,[1,5,2,4],true),(18374686483949813760,4,[2,1,0,5],true),(3855,4,[3,0,1],false),(61680,4,[3,0,1],false),(983055,4,[4,0,1],false),(5570645,4,[4,1,2],false),(15728880,4,[4,0,1],false),(1347440720,4,[3,1,4],false),(64424509455,4,[5,0,1],false),(1030792151280,4,[0,1,5],false),(22518341739479120,4,[1,4,5],false),(219043332147,3,[0,5,2],false),(365072220245,3,[1,5,2],false),(18764712120593,3,[3,5,2],false),(4785147619639313,3,[4,5,2],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(0,[(3,1,2)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(1,[(1,2,4)]),(0,[(1,1,2)]),(2,[(3,1,2)]),(2,[(2,1,2)]),(1,[(3,2,4)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(1,[(1,2,3)]),(0,[(1,0,1)]),(2,[(1,2,4)]),(0,[(1,1,3)]),(2,[(2,2,4)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(1,0,2)]),(1,[(1,3,4)]),(0,[(3,0,2)]),(1,[(3,3,4)]),(0,[(1,2,3)]),(2,[(1,1,4)]),(0,[(2,2,3)]),(2,[(2,1,4)]),(0,[(1,0,4)]),(0,[(3,0,4)]),(0,[(1,3,4)]),(0,[(3,3,4)]),(1,[(1,0,3)]),(2,[(1,0,4)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(10,[(0,2,3)]),(0,[(1,1,2),(3,1,2)]),(2,[(0,1,2),(1,1,2)]),(2,[(0,1,2),(1,2,4)]),(0,[(3,2,4),(3,1,2)]),(2,[(0,1,2),(1,1,4)]),(2,[(0,1,2),(1,0,4)]),(3,[(1,3,4)]),(7,[(1,2,3)]),(0,[(3,2,4),(1,1,2)]),(0,[(1,2,3),(1,1,2)]),(10,[(1,2,3)]),(0,[(3,3,4),(1,1,2)]),(9,[(1,0,1)]),(1,[(1,2,4),(1,0,3)]),(2,[(1,1,2),(1,0,4)]),(0,[(1,1,2),(1,0,3)]),(0,[(2,0,3),(1,1,2)]),(10,[(2,2,3)]),(2,[(3,1,2),(1,0,4)]),(0,[(3,1,2),(2,4,5)]),(7,[(3,2,3)]),(10,[(3,2,3)]),(2,[(2,1,2),(1,0,5)]),(1,[(3,2,4),(1,0,5)]),(0,[(3,1,2),(1,0,5)]),(1,[(3,2,4),(1,3,5)]),(0,[(3,1,2),(3,0,5)]),(1,[(3,2,4),(3,3,5)]),(0,[(3,1,2),(1,3,5)]),(2,[(2,1,2),(1,4,5)]),(0,[(3,1,2),(3,3,5)]),(0,[(1,0,1),(3,1,2)]),(1,[(1,2,3),(3,2,4)]),(0,[(1,1,3),(3,1,2)]),(0,[(1,2,3),(3,1,2)]),(0,[(3,0,4),(3,1,2)]),(0,[(3,3,4),(3,1,2)]),(1,[(1,0,3),(3,2,4)]),(2,[(1,0,4),(2,1,2)]),(0,[(1,0,3),(3,1,2)]),(0,[(2,0,3),(3,1,2)]),(0,[(1,1,4),(1,0,1)]),(0,[(3,2,4),(1,1,4)]),(1,[(1,2,3),(3,3,4)]),(0,[(3,0,2),(1,0,1)]),(0,[(1,0,1),(0,2,5)]),(1,[(1,2,3),(0,4,5)]),(0,[(1,0,1),(1,2,5)]),(0,[(1,0,1),(2,2,5)]),(0,[(1,0,1),(3,2,5)]),(0,[(1,0,1),(1,2,3)]),(0,[(2,2,3),(1,0,1)]),(0,[(1,0,3),(1,0,1)]),(0,[(1,0,1),(1,3,5)]),(0,[(1,0,1),(3,3,5)]),(0,[(3,0,2),(1,1,3)]),(9,[(1,1,2)]),(0,[(2,1,3),(1,0,2)]),(1,[(1,3,4),(3,2,5)]),(0,[(3,0,2),(1,0,2)]),(0,[(1,2,3),(1,0,2)]),(6,[(1,0,3)]),(0,[(1,0,3),(1,0,2)]),(0,[(3,0,2),(1,3,5)]),(0,[(1,2,3),(3,0,2)]),(1,[(1,0,3),(3,3,4)]),(6,[(3,0,3)]),(0,[(1,0,3),(3,0,2)]),(0,[(1,2,3),(1,1,5)]),(0,[(1,2,3),(3,1,5)]),(0,[(2,2,3),(1,2,3)]),(0,[(1,2,3),(0,4,5)]),(0,[(1,2,3),(3,4,5)]),(9,[(1,0,2)]),(0,[(1,2,3),(1,0,3)]),(0,[(1,2,3),(1,0,5)]),(0,[(1,2,3),(3,0,5)]),(0,[(3,3,4),(1,0,3)]),(1,[(1,0,3),(1,2,5)]),(1,[(1,0,3),(1,4,5)]),(1,[(1,0,3),(2,4,5)]),(2,[(1,0,4),(1,2,5)]),(2,[(1,0,4),(2,2,5)]),(2,[(1,0,4),(1,1,5)]),(2,[(1,0,4),(2,1,5)]),(0,[(1,0,3),(1,1,5)]),(0,[(1,0,3),(1,2,5)]),(0,[(1,0,3),(2,2,5)]),(6,[(2,0,3)]),(0,[(1,0,3),(0,4,5)]),(0,[(1,0,3),(3,4,5)]),(2,[(3,3,4)]),(0,[(1,0,3),(3,1,5)]),(0,[(1,0,3),(0,2,5)]),(0,[(1,0,3),(3,2,5)]),(2,[(0,1,2),(1,1,2),(1,0,4)]),(28,[(0,1,2)]),(7,[(0,2,3)]),(30,[(1,0,2)]),(0,[(0,1,2),(1,0,3),(0,4,6)]),(0,[(3,1,2),(1,1,2),(1,0,3)]),(0,[(1,2,3),(1,0,3),(1,1,2)]),(0,[(3,3,4),(1,0,3),(1,1,2)]),(0,[(1,1,2),(1,0,3),(0,4,6)]),(0,[(1,1,2),(1,0,3),(3,4,6)]),(2,[(3,3,4),(1,1,2)]),(2,[(3,1,2),(1,0,5)]),(2,[(3,1,2),(1,4,5)]),(7,[(2,2,3)]),(0,[(2,1,2),(1,0,3),(0,4,6)]),(30,[(1,0,1)]),(10,[(3,2,3),(1,0,4)]),(7,[(3,2,3),(1,0,4)]),(0,[(3,1,2),(1,0,1),(1,3,5)]),(0,[(3,1,2),(1,1,3),(1,3,5)]),(0,[(3,1,2),(1,3,5),(1,1,6)]),(0,[(3,3,4),(3,1,2),(1,3,6)]),(0,[(3,1,2),(1,3,5),(0,4,6)]),(0,[(3,1,2),(1,3,5),(3,4,6)]),(0,[(1,0,3),(3,1,2),(1,3,6)]),(0,[(3,1,2),(1,0,1),(0,2,6)]),(0,[(3,1,2),(1,0,1),(3,2,6)]),(0,[(3,1,2),(1,0,1),(1,2,3)]),(0,[(1,0,1),(1,0,3),(3,1,2)]),(0,[(3,1,2),(1,2,3),(1,0,3)]),(0,[(3,3,4),(1,0,3),(3,1,2)]),(0,[(3,1,2),(1,0,3),(1,1,6)]),(0,[(3,1,2),(1,0,3),(0,4,6)]),(0,[(3,1,2),(1,0,3),(3,4,6)]),(2,[(3,3,4),(2,1,2)]),(0,[(1,0,3),(3,1,2),(0,5,6)]),(0,[(1,0,3),(3,1,2),(2,5,6)]),(0,[(1,1,4),(1,0,1),(0,2,6)]),(0,[(1,1,4),(1,0,1),(3,2,6)]),(0,[(1,0,1),(0,2,5),(1,2,3)]),(0,[(1,0,1),(3,2,5),(1,2,3)]),(10,[(2,2,3),(1,0,4)]),(0,[(1,0,1),(1,2,3),(3,1,6)]),(0,[(1,0,1),(1,2,3),(0,4,6)]),(0,[(1,0,1),(1,2,3),(3,4,6)]),(0,[(1,2,3),(1,0,3),(1,0,1)]),(0,[(1,0,1),(1,0,3),(0,4,6)]),(8,[(1,0,2),(1,1,4)]),(11,[(1,0,1)]),(0,[(1,2,3),(1,0,3),(1,0,2)]),(0,[(1,0,2),(1,0,3),(0,4,6)]),(0,[(1,2,3),(1,0,3),(3,0,2)]),(0,[(1,2,3),(1,0,3),(1,1,5)]),(0,[(1,2,3),(3,1,5),(1,0,3)]),(0,[(2,2,3),(1,2,3),(0,4,6)]),(0,[(1,2,3),(0,4,5),(1,0,3)]),(0,[(1,2,3),(3,4,5),(1,0,3)]),(1,[(1,0,3),(0,4,5)]),(0,[(1,2,3),(1,0,3),(1,1,6)]),(0,[(1,2,3),(1,0,3),(2,2,6)]),(0,[(1,2,3),(1,0,3),(0,4,6)]),(0,[(1,2,3),(1,0,3),(3,4,6)]),(0,[(1,2,3),(1,0,5),(1,0,3)]),(0,[(1,2,3),(1,0,3),(3,0,5)]),(0,[(1,2,3),(1,0,3),(3,1,6)]),(0,[(1,2,3),(1,0,3),(0,2,6)]),(0,[(1,2,3),(1,0,3),(3,2,6)]),(0,[(1,2,3),(1,0,3),(0,5,6)]),(0,[(3,3,4),(1,0,3),(1,1,6)]),(0,[(3,3,4),(1,0,3),(1,2,6)]),(0,[(3,3,4),(1,0,3),(2,2,6)]),(0,[(1,0,1),(1,0,2)]),(31,[(1,0,2)]),(1,[(1,0,3),(3,2,5)]),(9,[(3,1,2)]),(6,[(0,0,3)]),(9,[(3,0,2)]),(1,[(1,0,3),(3,4,5)]),(2,[(1,0,4),(0,2,5)]),(2,[(1,0,4),(3,2,5)]),(2,[(1,0,4),(0,1,5)]),(2,[(1,0,4),(3,1,5)]),(0,[(1,1,3),(1,2,3)]),(0,[(1,0,3),(1,1,5),(0,2,6)]),(0,[(1,0,3),(1,1,5),(3,2,6)]),(0,[(1,0,3),(0,4,5),(1,1,5)]),(0,[(1,0,3),(3,4,5),(1,1,5)]),(0,[(1,0,3),(1,1,5),(0,4,6)]),(0,[(1,0,3),(1,1,5),(3,4,6)]),(0,[(1,0,3),(1,1,5),(3,3,6)]),(0,[(1,0,3),(0,4,5),(1,2,5)]),(11,[(1,1,2),(0,3,4)]),(2,[(0,1,2),(3,3,4)]),(11,[(1,0,2),(1,1,2),(0,3,5)]),(0,[(0,1,2),(1,0,3),(3,4,6)]),(2,[(3,1,2),(3,3,4)]),(0,[(2,1,2),(1,0,3),(3,4,6)]),(1,[(0,1,3),(3,2,4),(1,3,6)]),(2,[(0,3,4),(2,1,2),(1,4,6)]),(1,[(1,0,3),(0,4,5),(3,3,4)]),(1,[(1,0,3),(3,4,5),(3,3,4)]),(31,[(1,0,1)]),(0,[(1,0,3),(0,2,5),(1,3,6)]),(25,[(1,0,2)]),(25,[(3,0,2)]),(6,[(2,0,3),(0,0,1)]),(9,[(3,0,2),(0,2,3)]),(2,[(1,0,4),(3,1,5),(1,2,6)]),(2,[(1,0,4),(3,1,5),(2,2,6)]),(28,[(0,0,2)]),(9,[(3,1,2),(0,2,3)]),(6,[(2,0,1),(2,0,2)]),(0,[(1,0,3),(0,1,5),(3,4,5)]),(0,[(1,0,3),(3,1,5),(3,4,5)]),(0,[(1,0,3),(0,2,5),(3,4,5)]),(0,[(1,0,3),(3,2,5),(3,4,5)]),(0,[(1,0,3),(3,1,5),(0,4,5)]),(0,[(1,0,3),(0,2,5),(0,4,5)]),(0,[(1,0,3),(3,2,5),(0,4,5)]),(1,[(1,0,3),(3,4,5),(1,2,6)]),(0,[(1,0,3),(3,2,5),(1,1,6)]),(11,[(1,1,2),(3,3,4)]),(2,[(0,1,2),(1,1,2),(0,3,4)]),(2,[(0,1,2),(1,1,2),(3,3,4)]),(7,[(0,2,3),(1,2,3)]),(11,[(1,0,2),(1,1,2),(3,3,5)]),(30,[(2,0,2)]),(25,[(1,0,1)]),(25,[(3,0,1)]),(33,[(1,0,2),(1,1,2)]),(26,[(1,0,2)]),(27,[(2,0,1)]),(9,[(3,0,2),(1,1,4)]),(32,[(1,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,5,6,8,9,10,11,12,13,14,15,16,17,18,20,21,24,25,26,28,29,32,33,34,40,41,42,48,49,50,56,57,58],[0,3,4,7,19,22,23,27,30,31,35,36,37,38,39,43,44,45,46,47,51,52,53,54,55,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,32,64,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,1048576,2097152,16777216,33554432,67108864,268435456,536870912,4294967296,8589934592,17179869184,1099511627776,2199023255552,4398046511104,281474976710656,562949953421312,1125899906842624,72057594037927936,144115188075855872,288230376151711744]
def stop_QM : List Nat := [1,8,16,128,524288,4194304,8388608,134217728,1073741824,2147483648,34359738368,68719476736,137438953472,274877906944,549755813888,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 303 303 1073741823 34 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[30,26,36,24,28,34,17,11,25,23,20,32,7,8,37,33],[10,19,31,94,35,172,9,45,21,184,44,186,40,97,73,60],[95,29,81,62,166,41,167,6,58,48,27,43,139,168,39,161],[1,170,69,180,185,2,120,64,96,50,84,147,86,121,101,160],[142,91,132,103,70,111,171,78,80,135,153,130,152,87,113,52],[148,112,38,106,159,226,244,71,102,99,140,154,79,137,88,143],[163,224,258,89,164,182,193,150,98,59,100,181,272,117,123,245],[92,157,162,200,229,234,63,145,146,61,104,119,128,246,42,127],[253,49,57,210,216,235,4,141,230,260,51,74,191,250,254,255],[0,46,107,225,262,3,76,105,126,242,256,259,267,273,155,165],[257,5,114,54,144,201,249,55,158,67,77,108,173,236,243,252],[288,295,361,566,66,93,192,303,372,408,56,177,203,205,241,248],[266,276,337,338,343,355,471,543,53,151,227,340,347,349,432,556],[72,75,122,136,156,183,274,306,307,324,350,362,368,373,374,416],[452,467,580,65,115,124,179,233,305,310,313,317,320,327,342,346],[376,406,413,414,455,468,474,490,503,1194,47,90,118,133,198,202],[222,228,277,304,321,325,326,329,330,335,336,341,348,351,352,353],[354,357,358,365,367,391,407,410,411,439,443,449,451,459,465,470],[485,494,495,519,530,569,574,1145,1354,116,199,217,268,269,312,314],[315,328,345,356,364,366,377,383,392,401]]
def stop_d_3 := dS 168 [0xa0ee9064d8fbebd08433e7608457d13874d8fb580848fdfb20842dd13874c916d383457d18383457d18ec3439d97d400d416d0b9b84e1eb9464682f18234103e2f64d8140d58411d2cb084f52f476410d6858084]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 303 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 19 = stop_d_3.length := by decide +kernel
def stop_d_4_0 := dS 1412 [0x4d788a51019e7865a0e10786510ce2f786510b949d6510b93fd6590e108a65c6e108a65b4d10b965c6e107865193d0a3d6516d0278b85e1e247865193d0e4d785181019e6516d10b965a0e18106511b0b9651802e2f46599180b9b85c62f180465c918b9465180b94b6d510b905d65c1d1297d6510ed2f265282f10265e62f102651297d622d5582f10235c82f1023517e102651023153f5102f0d4ce5102f0d553f5092f10235102cb22d510eac865c1d20d1275c1d1058651058622d563d10c8651bb2f0265c1dc918235c1d0c0235168e0265102f0db53f59dd023f0d510a3dc86510e4dc8785c1d10b96510b9622d590e10c865140d2cb75140d6a765140d38765140d5876519392cb08511d2bb765d0d11d25751040d2cb5d8140d2751040d5865d81915808510584b085a6e10465ac0b946510584bd3d5a6e1044b51039e44b5f6d18024b5180b944b510586d3d563d100a65102cbd3d5186923d3d5f6d180265180b90a6510dd62f102510d1297d08510d1058085f810bed65f81021d651bed76085121d7608521d476b85121d2876547d684765682cb6b08576e68476521d476b6568586b608563d6846b6511d24cb6511d27608511d38476511d2a3e765cde11d2575d1e11d4765d868158085686c5846547d680465d868584b851c021d46521d4987654821d476510d6827085684858608510d6858465ac6923085,0x11b058651809ed4659918058b8547d180465105805d65180584b6d55c1b038351b02b7d651c16d02651c1b026516d038983510fd2f6085b62f1078659910a3d6510a3d6085462f10a3d6510a3d823f650a3df9e465d6d10a3d651058d786508d1078651089e786509103fd65ba10a3d651089e578510383fd6510ae2f786510a3d8a6586e10786586e10578510a3d2865762f10786510de2f7865d6d10e4d785262f10e4d78510e4da23f7850e4d7f2f47859910e4d78510e4d78085db103fd6510e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 19) (nx := stop_x_3) (dH stop_P 303 42 [0x89efe1a9efe8a9efeaffe135faffedddd1a9dfeaefe0ed7dfe1baba5afebaaefec9fec9fe125f7dfe0aefeddfafa115afe125f0ed0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 := dS 1396 [0xcb08549127b6d5f0e1276549158d76518958d765491ea6085189ea6085491ea465189ea46510ea013f6508d491765fb387608508d189765d810dbd085d84912a1d5d8fb27085e3d247b6d5161d38708599108edb859910eab8557d12765c91ea46599c913875c918ed46599c91ec7513bea46513b8ed46518979e765991069e75fb0586085e9058608518d18906528d15860851c5d58608553d18d10651058b6d085107e2f6085b6e10608518de0d1065105869d65b6e104659947d10b85105874e085bce1058085d810ea085b1d18d1065d818d10085d849158085fb5876085d81895808518d189765105888d651058f3d65b92f1058651f7e058653909ed4659939058b8547d390465c1e105865390584b6d510eabb6563d10bb65e9d1058651058a9d6563d1086d651039e86d6547d9c04658fd491208527efb2308588e98923577e103835e82f10235102cbb9d510588cd651038d2d085109ad88d6531e10ec351058bad652dd1038352dd127655a1ea465995a1387511aea465106e2f4654ca5d1065a5d106a65f8c8d1826511b297d6511b01e2f65bfd1b0265acde902651b0243d65eb1b0383516d0383b85c916d236557d18236599c918383557d1823b8599c918ec351297d05d65056d39d400d5c916d253557d182535c91821fd65bac9183835e2da5d026509a5d1065a5d103865f8c91826511b02cb516d105865,0xe9058d365f8fb03865033e3608599e903835f8e90386508de90365d8491ebd085d898dfb20851adfb230851ade923085d818903e085d8e989235b1e1038351297df3d658fd1ad1208597e169235a72f10235109ad69d6557d10383557d10ec35e9058d535033e53085f8e903855f5de90383508de90535a7e10383531e1038351024fd90d51024fd085491dbd6085fb2cb7085fb6a76085e902a1d6508e892765189dbd6085e989276501e1276528d12cb0851c5d2a1d651c5d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 19) (nx := stop_x_3) (dH stop_P 311 44 [0x12ef12ef13ffb2fed13cf13cf32fe13efb0fef4feba4afebaba077fe77fedb1fe129f09cfe77fe77fe13efd77feb1fe1b1fed13cfd0edf5fef5feb0feddf4fedd]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 := dS 122 [0xf8fb06a65fb0ebd6085ab2fe90265f84ce906599e906a35f8e906a65e900e2f6085e90ebd6085e902c3d65e9023b6d5e90243d6549126ce65f809e9065]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 19) (nx := stop_x_3) (dH stop_P 321 3 [0x4afeb2fed]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 313 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1496 [0x68106a6610bed3608644d68026086f86802690d6f88bd102661021d360869de1021d4661c680ec466021d436b861c7bd024661021d53086021d453b8610bed53086f8681038661021d28366f868026b86681277fd66682479ce666812cb70866816a76086682760890d68bd1276086681387608637d6814766121d47656824cb7b8668276b808668ec476b866838476b867bd2476b86121d4576668138287666822876b866822802d766681587608663d68147666858476b867b681584667b68158283668158287666824cb6b6668276b60866838476b66685846b6511d2476511d2a3e5376d1e11d453761021d47666812b3d766680c24766d868127086686c247666dd124766681204d766688ad24766d868247b866869247b866810586086d86815846668158469a66805846b86105846c9d61c680260861c68038466021d498366682987608668384987667b685849836685849876604821d436610d680230866869482308604821d453611d02a3e536d1e11d04536dc680230866848276086684838476610d6824766684858465ac0236086ac0384366ac6924366ac0384536ac0253086ac0228366ac05e2f4536ac02ded366ac0253463f6106a9b608610389b6086102b3d9b660c0249b66d81029b0866c0249b66169029b08610204d9b661038289b661027ae9b669dd0249b66102289bcb6102eae9b661024cbc9d6,0xf6d1026510276d3d610380a76616920a76610580a65f6d8810236162d023d3d61025cb6fd6180236d3d6180380a366186920a366180380a536f6d1802536180224d36618020a7866180b90a5361802ded366f84c104866f810486a66f8d6e10266e90236086f810f8e26610d1056d208610d1297d46610dd2f246610d13d102086182f10246610e8e23086c0e1023086f809104866f81048386610d3a102086f820e1023610df8102361022be3a6d6f81023a6d61023a6d0861048ea46610d1027086c0e1247669910485866104858608610d1058466d1d105846610d1802308618048b94663a2f1026086f8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 313) (nx := stop_x_4) (dH stop_P 303 274 [0x33d0fe489fe91fe449fe047cdd49fe49fe0e689fedd0fe88fedd0fed2cffe0d31376fe76fed14dfd80310014cf9dfe17c14cf1aefedc9fe107c001814bfd1cdfe4afe4afe184cefe1f7feba1135f4ffeb3fe0ba4ffe1cefed1ccfeba0e19ffe1d444afe40eba126fbabaf7fe9a5afed009a0cfe0b3fe0142f0e5afe0cfe641415afe15afe0d405afe5afeccfe00134fbad414afeb0fecafe1b2fe016affe7cd110a10a169ffe125f13ff9dfedcafe13efd125fb1fedc9fe67cd7c7cd125f0060e06d4d0d66413cf0f5feddfad4b09efe11b0fe1f4fe0011affe104b0feaefe81daffe10d1617cd6d17c181135fd4ffe134f15afed1619efe9dfe0a9f7dfe4afa0a9faefe9dfe123fddc9fe07cd124f123fd67c7c1e06057dfed551122f1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1496 [0xc1a2d02368c1d4d0266168e0253618102f0d6618dd023f0d61d4d0280d66181058c8661802c8dad3611d02c85361802983f0d6c1d102786610278622d60910c878661038c878661038c857868c102786610280d78668cdb10536db10580d36db10c87866d0ddb10578610b9c86510b9c87866d0d10b957861810b9c8661027c3f0d68c02b2d9836f819106a66f81040d2661040d6a3661040d38366d81040d236169040d2365de103844b603839d434b650d1040d2661040d38536162d040d2361040d6a536f819103866191277fd661912cb70861916a76086140d2765140d276086191387608637d1914766140d257661913828766191587608663d1914766193924cb661939276086193938476619392bb766d0d193925763911d2476611d2bb53761040d2766d819127086191204d76610274b0861038474b61910586086d8191584661058464b611d02bb53688e6e10236881040d23619186923086180234b08618038434b619180b9466ac0247866ac0b94536ac02c8366ac02538a6180b94555d66de1009d44b6009d39d434b6f6d1024b510274bd3d61009d474b61692474b6105844b53902bb7a36180234bd3d618009d434b618692434b618009d47a36f6d18027a3618027a3d3d6180224d34b618024784b6180b947a361802c834b618027a38a61803847a3618027a308618022834b603839d0a366169023d3d6,0x1025cb8a68c20d10236072f1025368c13d1026617e10253610253f0d61023f0d22d650d1023f0d6102f0d651023f0d66b8d1023f0d626d1023f0d6102983f0d650d102322d6162d02322d6efd10265efd10236613d10280d6610280d3f0d6c1d3a102663a102622d6c1d1027661027622d60910c87661038c876620d12c87661692c87668c10276610280d7668ca910536a910580d36a910c8766d0da9105761058c8651058c8766d0d105857610280d3f96102793f0d6d0d5a12536c1d1d4d02661d4d02622d661e02c8366c1d18023b86c9182c8366c1d1a2d02361a2d038c8360c02c8366b4d18dd02368]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 313) (nx := stop_x_4) (dH stop_P 341 187 [0xb6fe9d17dfd350e3ddd9feddb6fe3355a3fea4fed7efed1bd40eac1bddd2e1bfafa5d5171fa2feda2fed99dafed44dd9fe57c7cda1fe4578fed1bac45acd1bddd4e1bfafa8a1b7c7c13d8fed7fed3fed4fe00d4fe131cfe8bfe167f1d8fed3fedbad7febaf9febad126fd193fed1108bfe13ffd13efb1fed6fed5fe4d6feddda0fed3fe93fed1cfe1d2fe48afe093fed91fe1d2fed108a91fe7cdd18afe88fe7dfed1fecffe0edd1fe0033b4fe489fef8fe48afe07cddd00e6b4fe88fe88feb4fed2d1fe0d116f116f89fe88fe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1530 [0xfdb4d102361025ce8a660910788a661038788a66b4d1027866afd1028a6610385788a6d0d3bd1057863bd10788a66d0d10fbd578610fbd788a66acd102786609102878661038287866db1049d53699db107866db10786086d6ddb10786610e4d478510e4d47866badb107866d0ddb1058a6b4ddb10536db10788a66db105322d6db1028786610b949d5369910b9786610b9786086d52f10b9466d6d10b9786610b948a6690e1047866e7d10b9466ba10b97866d0d10b958a6b4d10b953610b98a6510b958a6610b9788a6610b95322d610b9287866aa10b958a65a124786611b02786609193d078661810a3d466193d038786661e024786699180278b86c9182478661a2d0384786102dae7866a2d02478b860c024786610205d786613b2478666c0247866103847800d61029ae7866e3d1247866193d03857861e8d027866db193d078661810e4d4786991810b9661810b96086eb180b9466180b946b8691d180b9466180b94a866c6d10b946610b94600d618193d0b96630e10b946610b94c866d6d1810b966193d0b978661810b98a66180b946b66d6d180b952b650d102364e613d10230d6610230d766a91030d5361d4d0230d6610230d7866db1030d53611a247866103847c786c1d1056d266c1d13d102661056d2622d613d102622d6c1d20d1023616902322d6c1d92d1023650db4d10236b4db8d10236d82f102536,0xeb180584661805846b86c6d105846610584600d691d18058466180584524e6180584a7d36180584a86618193d0586630e105846610584c8668811b02365c1b023665c1803830861802b7d6086180384b7d66991c1802661c180260861b02983661c091804661c180384669918038983650d10249d3610278363f664c10786086106a78608699091078660910786086d6d0910786610a3d46510a3d4786699103878661038786086d6d1038786656e1047866102b3d7866d810278086169027808610204d786610233d78661bbd247866c9124786610249d7866ba0910786610a3d4566d6d1038578656e104578699103857861038578086ba10387866a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 313) (nx := stop_x_4) (dH stop_P 383 239 [0xddd668ad808a7efe1062fe8a0ed61b1b1bef1bdfddde0fed1d81ad8a8adffe1aef94fe1a1b1f1b6f1b2fddd11dd0e0d00d1a9f11abfd1ad11ad62fe62fe53e87ffe1adfdd1a6fd1d91bddd1b194f441bd1b8a1b1a8a1ad1a1a19ff8b8fed1adb9fe81a3f8a193fd19cfdd0d001dd162fe8dd199f1b8a1a62fe87ffe8adcfed8a78fed1b1bd1a1ab7fe08ad8ad194fa1fe78fed1bd2e1bfafad78fe8ad78fe1a8a78fe18bf5192fdfafe01a189f4ddbfed1588185f62fe888a8a18ff8a0d16bf0189fd8addd78fedddd88ad8a8ad108a78fe162fe0e1b8a1b7c7c00acacddddd5a4fea2fefdfedb6fe9fcfe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 1510 [0xcc611a2f1d31fd651d2c0da7d35a5d1026086f84c181066f818106a6653df8180266180243d608644d18026086f81802690d6c8d1823608611b056d26613d11b0266acd11b0266e2d1b023661b0232b661be902366f811b02664c11b036611b06a36653d1b023661d4d1b02660911b036611b038366d811b023611b69023619b2f02366eb1b02366eb180383086991c1802b861b0236b861c31d1804669931d1803b861c180ec46699180ec3b8699091803b86180aad436699180383b8699c9182366c91823608609c9184366c918384366c91893d236618e1e243661cc918246699c91823b8631dc9184366c918ec436699183b23b86193da2d0383693d0c023661056d205d6613d10205d661d4d0205d66a62f1038436062f0384300d603839d4300d60239d4300d61db2f0243650d11b02660911b053611b038536eb1b02536ba091803b86180aad4536ba180383b8699c9182536bac918236609c9184536c91838453681e0259836a5d102366e2da5d02536a5d02532b650d11b023611b62d0236e2d1b025365c1b02536a5d10265f809181066f818103866ebf8180266eb180382836f818026b86c91822836618022843d6644d180228661e8dd4d02661e8d02933f363a11b0266993a1802b863ac91824663a10205d663a1038400d611b027661810ea4669918027b8610205d76610384700d699181058661810586086,0x10278dd2d661025fd6086103845fd66bac910ec3631e1029836991036d2661036d26086091036d4661036d38466102bad76610ea498669910389876a910bad5361058bad536d9d105846610584ead66baa939098363905849866ba3905898369c058498662dd102366995a103836995a127665a1276086095a147665a1384766c7d1026086c7d0910466c7d1038466e4e10265b82f1023b86f82f1029836102983053f69911a276611a2760860911a476611a384766a911a476611a58476607e11a246699102cc66102cc608609104cc6610384cc66ba102cc6610228cc660dd104cc6694d0dd105cc6107ed4cc6694d107ed5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 313) (nx := stop_x_4) (dH stop_P 452 150 [0xac8841099d1e6f1e3f1e1f01e2f5afe1e6f8ad066e6fe1e4faa1e2f1d1e2fd1cfedd0e8a92fe1336649feaad0e8d11e81efa22fafa1e51dff1def11ad1ad1d8f1ddf76fedd1a51d9fddd76fe51a1ad51a1a8cfe1c6f8cfe1bdfde0fee4fe1a7fe1da7fe1ccfddbafed190fe4feddd62fe1cffd41befe3fe1dde3fedd1caf3d1c6f1c9f1c8f1ad131adbafe1d510da6fe7b177f01c2f441c0f62fe1c2f8add7efe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 := dS 1502 [0x84524e6390584a7d36390584a8663912e10586650e105846610584bb661058489d66102bbcb660910bb7661038bb76620d12bb7661692bb766e9d102766102a9d766e9da910536a9105a9d36a910bb7661058bb651058bb566d0d1058bb56e9d105853610585a9d361058bb766aa1058bb56391058bb66d0d3910585634d102cb0861027063f6610be2f47661ac2f2476634d1058608634d63d104665dd02bb5363902bbfed3610286dcb66103886d766169286d766105886d65102cb6b086108e2f476610ea46b6676e104766382f1247669910586b6610586b608663d1046b66ccd10584669c102cb0869c024cbb869c1058608663d9c104669c05846b869c105828665dd02313f536105847cd668849fb230868849e9230864927e12308688fb02308688e90230868849189236883c1892368810ea466102f3d3f9610228543f361022843df961f8d2283f96102a9d3f9688ca2f10236880a2f1023610ea47966991038797677e10236699da10383691e10236691e02532b6b4d102374d6fcd1053b9d61029e53b9d6f4e10236650d1023b9d6162d023b9d610271d3f0d613d10271d6610271d766a91071d536da1023f0d68c102374d6fcd1071d53610271d3f96f800e102365c390584661028cd766105846cd66105858cd36154d0383086102d2d608610384d2d66102d2d88d66109ad4d2d66109ad5388d610278d766,0x991058b8547d1046547d1046b8613b0584661058f3d536d810584086b1d1058466105843ae66d810ea46616c058466b1d10586086105860882d61058a1d6086d8105808518d10760864915876086189587608616e63d1046663d10465d66d810587086d863d1047610584d2d66109ed4766161d58476610584cc66d810584b869910587b8647d10476613b584766e5d1058466f9d10584662c105846610583be2836e5d1058286639102cb0861f7e027663910ea4669939027b86a9c1e105369939105866391058608663d3910466eb390584663905846b86ba39105866c1e1058536391058286691d390584663905]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 313) (nx := stop_x_4) (dH stop_P 488 232 [0x20af4e81c2f6e7c88e1fe137f11d81fff8a8a80e9fe0e1f4fe206fd81d1a8a8a1a8205f8204f202f8893feb0fe8a8a1d11d1ad8201f1d1ddd17b118ad001fcf008affe01fbf7c7c81faf1f1fcbfe068ad18bfeaab6fe1aa1fdf7bbefe001fbf41fbf7b7bdd7efe11a1f6f1ddd667b7b1f9fd8a1f4f18a0ed67b0e1b8a1f4fb6fe1bd1ba4fe41f5f7a1f4f1ba3fe7efed2e1bfafa1f5f1f4fdd7c7c1b1b1a89fe818a8a108a91fe1d2fe1a1a1f3f92fe89fe1f2f1f2f07c91fedd00e6189ffe1e0143f17c14cf1cafe1b2fe07c7cde8fee7fedde7fed551edfd8a1add5acac5bdfe8abdfed9cfe1e9f1a1a1e9f8d11e8f8a1e8fd1aac]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 := dS 1475 [0x65d661038a1d6086491387608618938760869937d1076637d1076086cb2f0c02466d8102a1d086d84c107086d8106a7086d849127086d818927086d809107086d810387086d811e12476d81066d7086d81076d70864916927086d810233d7691de3d24766e3d24a8766eb10387086102788d66161d276086161d384766161d269d76610269d7661b5d2760861b5d38476699102ccb86c7d31d1046631d104cc669931d107b86108ed46b86c7d10ec46610ec4cc669910ec7b869909107b8610aad476610ea46b869910387b8699c912766c9127608609c914766c9138476699c9127b8631dc914766c91ec47669913b276613b2760860913b476613b384766082f13b24669913b27b8631d13b476613bec4766102f3d766fb257608610aed4766ba10ea6510ea42866aee10ea46610ea4243f667b10ea46610ea469a6ba10ea76699103879a61dd1047669937d10576ba37d10766ba13b276610ea286510ea2876637d1028766d809102876d810382876eb10382876161d22876613b22876610228dbe661f8d228766a910f3d536a910a1d6086a949176086a9189760861079e76086d8a9107086a9104cc6699a9107b86a913b47661069e4766991013e75d81013e476a9103be283618d106085491058608618905860863c1058608653d10586086105860890d6e0d10586086109ed465161d05846626e105846610584690d6,0x49e927608649102a1d66fb0276086e90276086b1d4912766102a1d682d698d18927661892cb70864c189760861896a76086f72f1892608649189276618927682d63c102a1d663c189276628d12760861c5d27608653d491276610244e6086102f53f6086192e2760861fdd276086ece102608610254e6086102a1d690d6c8d12760861edd27608618927690d649e0d127660910a1d6086094917608609189760869910ea6510ea608510ea46086ffe10ea46610ea4923f6627d10ea46610ea4c0d6610ea4a866692f10ea46610eaf9e4669910ea76610ea7608616e10ea46610ea4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 313) (nx := stop_x_4) (dH stop_P 523 258 [0x237f4225f1a23afc8fe216f224fd87fe215f237f79fe51cfe1cfed63fed63fe1cfedd234f44d213f1ddeafe4d231f1e8441e8aad18a8abad22efd22df4e1220f77fe77fe16e7b1a8a1e9fe11dd1e9fe1e1baba7b1a1add7b7b12af12af007bd3e0e9fe111a19cfed1dd4e18225f1a1ad188d204fd202f1cfee9fe4e1e9fe1f3fe88129f0d128f01ba1e9f222f200f222f38fed20cf100e877fe221fd8821cf219f00e821bf5afe77fe220f1e0f0d92fe1e0f21ef21af0121df5afe21dfd1cfedd21bf4ddd4d7a1fff403e177fe77fe01ee1baba2e1ba62fe18a8aba218f7b0e8ad0e877fe217f81d803e177fe77fe5e84fe11a1a206f214f205f8211f20df1e8204f18addd202f8a17cdddd8d7c7cd8d1e8e2fe08ad07cd8]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 := dS 1552 [0xc3d08607d16920851ad1230851ad1023086b1d3c16923621e3c1023628d16923086169c5d230861690243d08619c2f02308644d16902086782f102308621e102390d6e0d1692382d641e16923086169d2e2308616902f3d36e90233d36610233de53f66e3d0243b6d6161d0383086161d09ad46610269dd2d66991036d2b8631d1036d4661036dec4667de10aad46699c910383699c910ec3613b07ed46699e902536f8e902566f5de90236609e9053086491058d536189058d5363c1058d53608d4910536fb03853086e90385308608d189053608d3c1053616c021fd66b1e1025362c1021fd66a7e102366ba2c103836bac9103836882f102536c8d10235d361bdd02390d610235d4fd29610254fd296fb06a53086e9028be308601e102536e9890253628d162d23086189c5d2536162dc5d230864910235d361bdd023086f0e102536f8e902536e90228366fb06a52836f816c0266f82c10266161d0382836f810b5d266f8c91026649102a7d36982f10253607d102a7d3649102543d61022844e661022854e6644d10214e363ae9026086d83a4912086d83a18920863a102f3d663a10293e66f8ffd10236189277fd66fa2f027608608e0276086862f10a1d60861003ea1d60864c10a1d608610dbd608510dbd76086106aa1d6086962f10760864912a1d7664912cb70864c491760864916a76086fb27608549fb276086,0xf8e0d106a66e0de90236607de0d1026697e1023664941e123661026ce6086f810d2e266091046d6086f80949106609e9036086f809189066f8093c10661046d386086f849103866fb03836086e903836086f818903866f83c103866f8e0d103866d4e67e102660c0242ce660c024d53f660c024353f66dde0c024665a2f0c243660c0243b6d6d898d4912086d849fb23086d849e923086491ad123086d8fb023086d8e9023086d81892a1d086d849189236d83c189236d8e92f102369bd1066d308616c297d4668de10aed4661dd104e43f66b1e102366992c1038361056d2f3d6613d102f3d66c1d2c1023616946d2085fb69023086e9690230861692c3d085b1d21e1023616902]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 313) (nx := stop_x_4) (dH stop_P 571 208 [0xaa24bf25cf8a8ad32fe32fe8a3ba25bfdd11a0e32fe3259f256fd77fe228fdddd13253f225fd1f0fd252f24ff251f1f0f32fedd224f24ffd225f225fd12cf12cf8024efdd12bf32fe35fe0e5c8fe87fe0e30e63fe840e30e5332fe30e32fed32fe532fe5424bf4235f233f11fe311feaaaa83d7ad88223f0222f9cfe1e9f8a249fd21dfa7fe1d21bfe4fe1da8fe243f87fed0e11ff0e11cf5adddd3241fde3fe1d33923ffdecfe4afee7fe235f233f39d376fe76fe4afe62fe1a44bafe139331e832fe2e8aebfe11e8a1a887b7b1e823df238f1226f1e1baba226f11e8225f123cfbad9cfe23bf44224fdbadba228fba203f0e4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 := dS 485 [0x4c1046d60861046d6a6086f84c491066f849106a664910ebd608649146d26086f8fb0265f8fb026086fb06a36086f849fb026698dfb026086f8e90265f8e90260864ce9036086e906a36086bfde9026086f81e90266bfd1026086f849e9026698de9026086b1de90236649102c3d66f81e7e0266f887e1026618946d26086f84c189066f818906a6601e102366e98902366189003e6086f81009e266f84c3c1066f83c106a663c102374e63c102c3d66102753f6086f810c5d266189c5d236653d1046d26653de902366491023b6d64910243d66f810fdd26610bc2f26086f8c8d1026644d1890266f0e102366e0d1046d266]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 313) (nx := stop_x_4) (dH stop_P 605 87 [0x12bf12bf32fe32fe3ba264f3267f262f254f51a266f260f5ba259f44ba267fd23bf4afe476fe253fc8fed76fe25bf256fd12df264f262fdddbcfe12dfd5aa8a8a12df423af87fed425ff3d51179fe524ff237f23af214f250f1a84234f525ef25df232f3d3d4411ddf76feaa231f3aa]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 1098 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1565 [0x584766681584576768158528377682476b6668584536b611d2453766810276087681038476720d68124767d86812476768124769a768169247676802476b87102476c9d77b68102283768102287676810584666810584767aa68158457788681023087886812476788681228377681024f96768102283f976860d0243676860d02532976dd102453768124797676802528390d78868022832b7680ec453b877bd02453b877bd024598371c680246668029836087680384983677b682498377682498766685845983777b6802498376802498767680296d53688680243b878868029832978868249837768024983f97680482360876804838436710d680243676869482436768048384537680482530876804822836711d024536dc68024367dc680253297dc680228362a2f024536684824766684858453675d682457650dac02436ac024366ac0245367ac0253296ac025283681dac024537ac024537ce7ac02ded536ac7a2f0245371029b6086103849b6620d10249b67d810249b6710249b69a71690249b6710259b60871038459b67f810259b6102289b661025289b67b8d10249b67102453c53f7102454ce9b71027ae539b79dd024539b78810249b67881022839b71024799b67162d0249b67162d022839b7102459bcb7102eae539b7162d0243c9d705e102466102499d767102499d3f97881029d283688029d49836,0x681038360871021d436668102b3d367680c024367158e024367d8681023087686c0243676dd102436768169023087681692439a76810204d3676808ad243671c680246b87680236b8087680ec436b8768038436b87d8680243b8768690243b877bd02436b871690243c9d71021d4536681038530871021d4536768102b3d537680c024537158e024537680253b808768038453b8768106a530876802530890d78bd102530878bd10252837f868102666810382836768022836b876802502d308768022802d3676dd124537768124cb767681276086681384766682476b867b68124767681257608768138457676824576b877b68122837768122876668252802d3777b681584537681584539a7681]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 303 987 [0xd7c7cd0cfe0e0d00a1fe60e7c0cfe0cfe119a000e3a0e0db5fe7cfbfe0a088fe1dd0a1b3fe66d0e4d440d1e6a1fe6078fe6060e0661e0ad00a1e7c0a0a0060e0661e0ad00a001e0a4d0d22fed2fe8bfe4cdfe0bfe814b0f7fe9a9ad814d0dd92fea0fe110cfe00d110dfe00cfeb5fe66d14d93fe0d881cc025cfe4f8fe66dd19fe11cc7dfe408158f1cc814b4b20a0a0bfe817cd105f4bdd7c7c0e0d7c7c4b4b00ccfe6010d2e7c0e4b0e3a09a9a0e01e69a9a3a63a814b10e0a4b12004fe8812810a430884b4b661444afe14ffe1404048afe0b4fe1000e14e255d91fe1d4ffe153fd89fe12020dfe00664d440d088fe1119fe00a0011006dd7c110224b26619fe11e622663e210104b1202215cffe14efcdfecbfef7fed9ffedb3fe0a0d697fe143fd142fcefe0a9fcafe5220ab2fe1e00a0a00e0a4d0dcefe0a0a0cefe05d20a550a3e20e0a1e63e297fe97fe4d0d00ccfe60d60e4660e060e0d00a000a0a00e0a7c7c1e0602e0a2e2002201e244d0e0d066d66413ef55cafe4b2fe0d620e4cafe0e4b1fe5d2d43e264b1fe0d2d4ad221e5a22440ecababadbaf6fe88f4feaffe0e14ffe4ffed06e0cfe1144d0dd110cfe00d200cfed10cc4d0e40e14ffe4ffe134f9e511e455babad8822110e54149efe09dfe0e4d5d51155220cc4c9fe5aefe0017dfe4dd5d41e33e80e4bcc01e1551e155113e1a1e15511221e1003e1a,0xfefe107ffdfebaba11f6fe1190f4b4b4ffed1e0d0e017df0d8fe018df000e4ffe0cfe0d0fe5d7fe1f5fe81f9fe21b0fe812118bfe1f4fe81d6fe137fd5fe244308822fe14ef1affe810dfe6d4fe1135f81d3fe14018ef18cf14186f8afe17bf1d4ffe17af1b4fe4ffe0fcfeda0fe10693fe5cfe41d4b6fe07dfe41e04b4b1e04b4b0e4ffe4b014df5ababa1118bf4b4ffed4ffedbfe00177f018af0d1fe81811414ffe0d8daa444afe54baba84540eba82bafefe4186f0e5413388baba0e10e56eaada4febaba11134f1d24da3fe1aa441a1eaa7efe1ad5fe000dfe183f4d00cfe17cfd9fe0d1e1448bfedbadbafdfeba173f4d417bf4fafed4110bfe44111eba5afed00d0e0cfe0fcfe016bf5afe5afe0cfe0cfe119a0e0d0cfe2e066a0fed2e4d40d0d0171fd010e019fe001100a2fe10a0a4491fe15afe5afea4fe00153fd0e4a3fe1dafe1220dfe4babadbafbfe4d0a0a47efe110bfe44111ebad444afea2fedafe89fe10ab5fe6192feb5fe7c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1561 [0x2f1020a53783d020a53650d18020a3618020a36618020a53671802536fd61802524d3681d18020a53718020a537871802ded5361873d020a537f81048260874c10483608710486a36087d6e1023608710f8e236087091048360871048383608710d102308610d1056d246710d13d10246710d10482308710d8e482308710482423f367d810482308710e8e24367169048230871048204d367c0e102436710d92d1024371048233d36716c024367e3d1482436713b48243670910485308710483853087fde1025296f81048266091048283671048382836710252830ce70ee10252837bcd10228363a10482608710d3a1024673a1024684e720e1022836dc1022be36f8dc10236dc1023086dcf7d1022837dc102283fc710d10228361024a6d6610243a6d6794d10253a6d710253a6d297102283a6d61024283a6d71024530ce7f8dc104823715e102466472f10453610482760870910484767104838476710d10247671694824767104858466d1d10584537f88810482378810482308711a482436718048236087091804843671804838436710d180243670918048453718048384537f5d180482537180482283673a180482467dc18024367dc180253297dc1802283618048247867db18048453718048b94537180482c83670482b2dc8537104824786710482c8367f868102608768106a360876802360890d78bd10236087,0x102474b6105847a36390247a3610296d7a3683d0247a36e6d18024361802434b6180247a34b718027a329618027a24d3675e180247a37180247a37871802c87a361873d0247a3710253e536162d02434b7e6d102466103847a36f81027a361027a3086e6d10228361022834b6da0247a3618024534b7180247a367180257a329718027a283681d180247a3750d10273e3610273e53610236d3d610380a366169020a36750d1020a6610380a536f6d10253610253d3d650d10224d3610224d366102b23f536025f2f0a5361020a76610580a53639020a53611c2f020a5379dd020a5368810224d36da020a536162d020a367162d02536fd7162d0224d361020a5cb61020a53cb7102323f53677]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 401 744 [0xf0440e5442eaa33e40e3111c8f0e4244aaaa3e23e40e3baba110a0abafe41e63e294bafe60241c8fdffe0d2941c8f5d2d4e205ee9c44a6fe34341e3baba31c5f4e2fe1bcf449fe49fe331e049fe49fe4ffe301c2f0de0fe0d3e1fe09c431bafbe9c1e05e49fe1b9f044a6fe431bff0eaa1b8f442eaa31e41e31bef947e9c22e4d42e3baba220a0adffe403ee9c4d0d001c0f606d1e401e63e0d00a000e49fe0e62e40e91e07e9cd331e20a1eaa1e65e22e9cd430d1fee9c1e01e0a00220e01e244d0e0d066d0e61b6f41b4f002494dffe0d620e49009900d92d45e26d490d02d4a9223e5a1b3f1b2f1b1f331aff31d31d31d14dd411a7f3181fe1a6f0b2f3131a3f331a5f1aef1abfb9fe7ffecffe44a5fe0e311dd80dd80d7ffe131a9fd44324fe1a8f14efdb8fe03313181fe5a3160e41a7f1a6f13388118440e54541e02fed31d311311e313102fe30e4a0a1e11a5f1d800a00802d30a0a20a1e502fe30e4a1a2f3e51a3f1a1f1132e02fe0e9cefe0e3a5fe1102fe330ad31e20a332e23e3881e0a0a5feea30eada5fe032244dd1e0a440eaea3551e3220e80e21e02224fedefeb9fe14cdfe00d8b0f7fedddfe6b3fe108110dddacfe8b1d616199f68a2e8b1e69a66ccfe60d7caa36fe57ffe100d0a001521090a9592e20adcfe0e0d0048b00ba195f4192ffffe33481a1add182f113cf8d44dd181f4afe4d180f41a1184,0x231fe4d0d00e5fe606d0e01e63e0d00a000a0a00e61e01e0a4d1e01e63e21e01e0a00220e01e244d0e0d066d0e61cdf4e3fe00241cff41cef0d620e41cff0e41caf00dd2d45e26d41caf0d02d5d223e5a3e43e22e31fe1e32002e200e20e00e33e07fe1c9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1595 [0x173d02537173d02538a78c173d02537173d02580d371de102c8537102c853a53f7102c853ce6102c84be36151d2c8536102b2d30d53702b2d47c98378c102b2d537102b2d580d3702b2dc85983702b2dc8d95372ad102c8367f7d2ad10c85372ad1056dc8537102c853253f717b2f04536048d2c8536d0e10273e36f819102608719106a360871040d23661040d23608719103836087d8191023087191690230871910204d36710234b0861038434b61040d2536719103853087e6e10253619106a530871040d25361040d2530871040d252837f819102661910382836719124cb7671912760861913847661912576087191384576719122876619158476619392476619392bb53773911d24537719102760871910384767d819124767191692476710c8e24761024764b7191058466193902bb5373911d024537f888191023788191023087d0e180243619180236087191803843671918692436718024364b71918038453719180253087191802283671918024786719180b94537191802c8367191802538a718ac02436718ac0253297ac02453787ac02c8536ac73d02453710584555d68810228355d71802528355d718024537ce718024555d7871802c85355d7e6d10253e3610253e7a3610234bd3d61009d434b616902434b7e6d10244b61009d47a36f6d1027a361027a3d3d6e6d10224d3610224d34b6102723f7a36,0xd0d102598375a12c8536b0d12c8536b0d102c853759105bc8537c1d18102367181023622d7091810c8367181038c8367eb1802c83671802c836b871a2d02c83674dd102c8367091810c8537181038c85371a2d02c8537b4d1810253718dd02538a78c181023678c1d4d025371810253f0d71810280d3671d4d02580d373a18102c86737e102c853718102c8767a91810c8537181058c8537152e02c85373dd1802c85375c1802c83675c1802538a71802c8983678c180298361802c8d9367102c87866102c857867d0d10257868c10253787102580d3787db10c8536db10c85378710b9c853610b9c8537873a102c8578718102c87867db1810c85371810b9c8537102c85312d711a2c85368c1027c3650d173d02c837173d02c8367d0d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 474 841 [0xfed31a8f36fee6fed1c5f1a9fe7fe13cb3e34341e3baba1141edf1e4f430331e0d0ea301ecf0d1e3f0dba206f1e41fbf5ad3131e41e7faa54e4204f3137e41e6fd4bad4e4ba203f50e41332eba02fe4eaad1faf138a36201f4d02bfebefe1e144e8fedbadba1fdfba1f9f1f6f4dd0e4144112eba5afed00d0e2bfe1f5f02bfe2bfe100110e02bfe2bfe004d5afe5afe1faf0a0a4babad1e0a11e0a4ebabdfe67cd7c7cd2bfe0060e0100883e62bfe2bfe006d4d0d660e41f4f1e078fe1f2f0dd1f1fd4d36fe1ebfe8fe4de2fe11edf07fe011ecf0c1c2fdbdfe12bfe0b8fe4d8cfe1cfee1fe07e800231fe31fe4e2fe4d080d1e9f6168cfe07cd108f07fed67c7c0660e08800e5fed008a0e7c1c0f0e7c0e07fe660e01d5f91e8f94d002fe02fedd324fe00221e0225e6fe1bcf1e4fcbfe1e3fe0fe9ffed1d2f1baf143f21bcf4d0d61d2f1c9f1b9f142f91c8fcafe55bafedffeb2fe1e2f01cdf1b6f1e1fd1ddf1ccf1b5f1e0fe3fe1b4f1dff91caf1def1b4f01e1f41dff941defd41def0d2d5d1e200e5fe00a000a0a00e65330a0a9bafe91cdfd0e3fe944244aaaa0e23e43e244bcfe34341e3baba31c5f41d9fbbfe430331e0d0ea301d8f0da7fe01c5f8cfe031fe431d2f1e32000e200e20e00e33e07fee4fe044bcfe431bff0eaa1d0f442eaa31e41e31bef1cff0e4244aaaa1e22e4d42e3baba220a0a1cef41eba1e2,0x234f4a4a23d0e30e293e21efa7a7a25a230f22ef3d220f227f44583fed8dfefa21ef1a22df31b21df8a7ad2dd95fedd2443d4ecea1a1b21cfac31a22af440e922bf344d40e9d3229f21bf227f44d237a55dd221f44d211f5225f21af1a5d5323941bfa224f0e41ad7c7c2d9d7a25ec291e2ec2e2210f0e5d3e54ececdd2cfe2cfedd217f1b215f214f1b3b3b440e521bf21afdac216f213f0e4a4e523d219fac445535d218fac1efadd3e5ad7cfe7cfed0e1bd1bac1b1b5eacfafad52fe52fed5a2eafe0e41ad7c7c235452350e3232e4ad1e31e1b1efa222efa0e31efa22fafa20efa3e51a210fdde1b1e0221e1b221b1b1e20e40a0a1e40e2ba20ff20ef33413d200f20df313e9febaba20cfba4e420bf20af441fff41f0f4dbad441fef203f109f1fdfd313e8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1571 [0xd7102412d66ade1025312d71025312d64e73a1024512d7102ef2f5312d710230d366bde1025361025364e6f7d10230d53710230d53fc713d10230d53710230d53771024a30d53710230d5833f3710230d5312d710299e30d53711a245312d711a230d536bc1a2d02437bc10247867bcdb10453718102412d67193d025312d71810230d3671d4d0230d53710230d537871811a2436711a24537871860d024367102303f5363a1024500d7dfd102466103847c36dfd81d10243710247c3b43f710247c767a910457c3710247c3f9718103847c37162e0257c371802498300d710247c7867db10457c3710247c312d711a247c36c1d1023661023622d60910c83661038c836620d102c836716902c836792d102c83670910c85361038c853620d102c85371025033f36b4d1025363bd10538a610fbd538a61ddd02538a7b8d102538a7162d02538a7d0d10258a63bd10c853610fbdc85368c1023668cf7d1025378c13d1025378c1025133f37c1d10253610253f0d68c10253f0d78c102ee2f537102c853f0d7efd1025361025322d610280d366f7d102580d3713d102580d378c10280d363a102c8668c10253fc7102580d3fc7101ed2c8537024f2fc8536102c8766102c85767d0d1025768c1025377102580d377a910c8536a910c853771058c85361058c853778810280d36102c853f978c10279368c1024a5371024a580d37,0x10b94786610b945786710b9538a610b953788a710b952837873ae7d1024573a1025788a73a102528787aa1025788a7aadb1045787aa10b94578788102478678810228378710247978671024786b6710b945782b710249878675a12453787181027860870918104786718103847867eb18024786718024786b871a2d0247867c6d10247867102478600d74dd102478671810384578718102788a67181022878671e8d0253787db181052837db181047867db1810538a71810b94661810b9478671810b9538a718024786b67db1804536b7180b94536b7db18045782b7180b945782b75c18024786718024987867db18045983784ddb104578784d10b945787bc1024767bca910453710205d5361024312d00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 565 776 [0xd9a7b52fedd82fe2e9adddd9a9a1e2f0dcfe08dd88a8add215fdeafe8a1e9a008bdcfed270f9a26ff0d214f0d5a7c7c26ff009a9ad1e0d06b00a26b09fe05a1006bcc426bfcc1a26af2eaea0e3222eea0e31e84ea335526df302eaea33220eea0e3acac26cf26bf5ea551e31eead32eaea3d55eaea329d5dac320eea32eaea350e32eaea0e309fe6b14268f266f1a267f00ea32eaea99269f268f44d55eaea99d445dac3266f0e3d3023533e502e30e21e80e86fe0e33e6b00201fe01feecfe6b1a23cf079fe86fe265f1ea1e340e2421afd6b1a218f0e2eaea0e35533247fd260f3d245f25ef0e3252f251f6e324bf324af324df1e3246fd325ffda8fe3fa330efa243f32efaacac331b333e1b242f1b1bd241f2443495fed240f4ecea4dea30efa0e33e5a1e1b5eac259f4432953533e5d325cf3933255f0e3fa33fafa1b1b31b331b330e1bd434924cfd44d3355440efa0e35a5a1e1b3eac2233acacd3257f23ff94e3252f251f3233dd2327a55d323255f533e4ad9e3253fd33ddd3d235fdd20e3248f23355248f5524bf24af2e534e533d1e3d221e3dd2e3acac22249fecfe53235d532329532e4ad1e2ddfa1bfa1e1bfa1e1b551b1b1e4aececdddd23bf1bebfe238f1bdd3efa0e523ffecfeac23af237f2efa4e523d23dfac5532d23cfac1efadddd0e1bd1bac1b1b3eacfafadd5a51e379fe1e5235d2331e4ad2e32,0x8277f276f8ddd8ad8a299f297fd8ad9a00e9a002e9a8b8b0e9a008d8276f8a8a298fd295f9ad1bd296f1b1bd1bd7cfe7cfe1b294f2e1bfafa8a213fd7cfe7cfe8add191294f40d00e853180e2809a8b000e7c88293f266f0d99527cfd8dfe440d21ef0d9a28bf284f0d21df027bf00ad2d27afd288f289f01d8844ddd277f14d9a0dd09fe09fe48dfe09ad276f804fe4dd062fe265fd21cf0270f0e456b1280f21af4d1a8a8a991a218f0d217f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1599 [0x3f73a1810260873a180246b87c6d3a1024673a1024600d718102760870918104767181038476720d181247671816924767eb180247671802476b87c6d102476710247600d77b1810228371810228767a9181052837a91810476718105846691d180584537180584a853718193d05853730e1058453710584c8537181058476788181023087181024f96718102283f97d7d18102283718024dad3618028ae5361811d0245378818022832b75c1802360875c1803843675c1802476718024b7d661871e0243671871e02532971cba180236ba18023b86c918245361c180246618029836087091804983671803849836718a2d0249837f5d180298367b1802498371802498767a91804598375a182498367180296d536181a249836788180243b8788180298329718024983f97d7d1802498375a18124367cee1025361025343f3610249d53610249d5378710245ce786710278608609104786610384786620d10247867d81024786710247869a7169024786792d102478671024786b87e7d10247867102578608709104578671038457861038457867d0d1025788a7b4d10253787afd102538a7102d23f538a7102788a661025788a673bd1053788a710fbd53788a7acd10253787102537822d7102287866e7ddb104537db1045300d7db1047866db10457867db10538a6db1053788a7db105283787e7d10b9453710b945300d7,0xc91824366c9182436b87183b2436b87d8180243b8718690243b87c918124367181a2d03843718102dae36718a2d0243b87180c02436710205d366c6d1a2d024371810205d3671813b24367186c02436710384300d6103824300d7169024300d792d1024300d71810384300d718024300db874dd1024300d7181029ae36718e3d1243671808ad2436711b0253670918105308718103853087eb180253087eb18038453709180453b8718038453b87c918245367193da2d0253781e1025361881e102537180235d32961802535d329718dd62e02537a5d10253611b02536f818102660918102836718103828367eb18022836718022836b87a4d1802283671802528343d744d18025283718022802d367181e8d023671e8dd4d025371025283a4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 676 855 [0x3f0d9a12f3f00c242f038fe241f0d5fe11cfe240f002f0f006627ad2eff66002eefcc4d80cc0e09fe4a8fe08d2edf1001fe36b6b401feecfe41a23cf07b23bf09add82fe0e9add2ecf2e9f9a9a60601dd18a8a2e8f2e7febfe2e6f224f8a1e9a0066d8addd6d1bd1bd6600c238f0d3001fe01fe301fe79fe1a31e01e0a4223f002e40e90094222f152e3fd2e2fd12e1f6b0064d0d6612e7a1e00a00111e422994403ee39fe1e61e7a0e6996d2dff2ddf2dcf10e2003e255dd1d5a1dd1440e91e12e41e9466226b00dfe0dfe5a1aaaa1e65e2aaaa3e61293f3232e4a255f3353231e5deaea0e32c6f4452b0f2a4f09fe09fe1a2bdf4d1809a441a1a2b3f8dfe0ecadd2d5f2d0f2aef882a2f82ccf2cbf114411ddd2bcf1e09a9add2e062fe62fe284f1ddd2bbf00d7e9a000e844d0288fd0e89a00285f209a8d8804fe44d4844d282fd11409a8d286f0029df4d1a1a412c0f811d2b2f9ad62fe284fd2b8f62fe62fed4e9a0011ddd2b1f12b7f2b5f2a9f29bf42bef32baf2a8f29af445d2b9f431bfa9ea9220f8dfe2b9fd44dd2b6f2b4f2a7f1b299f297f1b3b3b4459d8dfedd298f1add1bfa8addfa1b2b3f1a8a99558dfe2a6f296f112cfe2cfe1ad58dfe5dd2a5f88295f82211441ad1a2a6f811ddd2a7f1e0dd0e09a9a0e011d2a5f62fe8dfad2a6ffafa52fe52fe2efa1a216fd52fe52fe1add829df8a8ad276f8a296f1,0xa0add66dd2faf6628cfd22ff3e6d6dddd2d1e67a412c7f3128bfd22df35128af83fe34289f266288fd95fe220eea0e32f9fdd2f4f831bfd287f443286f33285f0e386fe0eea33d62fe86feea386fe2f3fdd02f8f86fed25ff09fe4186fe284fea34d09fe1283f44282f00d319f318f0e1a44317f92e4f2defd36bfe5a2e3fd312c0f13d303f315fd311f1dd0310f10ad9d301fdd2e83fe1e4d2e43392e490e40e91e049949955307fd0e5dd531e5d83fe2e5fd1a1a44d9d0e9306f305f304f302f545513388110e502fe1e51a55d0e5d12b2f1a3d303f1312b1f8a3dd7a24dd151a39fe300f939fed92fff0e4d551a52fef280f3d2d9599133133d246f81dd114d80804246f08d0217fe2f1fda8fe4407b24]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1581 [0x75a103843675a1247665a3924536c7d102466102ff2f5363a102452fd710296d366e4e10253610253263f610296d53fc710223e96d537ba5a1023b8731d5a104537f5d5a10298375a12498767ba1029832fd7ba10298312d75a1245312d75a1230d5369911a0236711a02360870911a0436711a038436711a24766a911a4537711a584537707e11a2453711a024767a911a045371024cc6610245cc6794d1025cc6ba10253cc71025283cc70dd10453cc7107ed453cc711a024cc670dd11a04537ba11a023b8731d11a04537f5d11a02983711a2498767ba11a2f1d36a82f124536102498cc67ba102983cc788a91049837883902498378810296d36a52f10243f97102402d3f975a124983f9711a24983f978867d024983765e102283610243e283688b0d1228361027be283688151d2283655e102283691d51d2c0d53651d024a7d3627d51d2a8536885a25b49837881a25b49837ba51d0298368851d2498362bd5a10243710243e4983788b0d1249837f81810260874c18103608718106a3608753d1802360871802360890d711b0236611b02360871811b02367292f10236087091810360871810383608718102b3d367d8181023087181690230871810204d3671810233d367181bbd24367eb180236087eb1803843671861e0243671c180246b87180236b808731d180436b87180ec436b8709180436b8718038436b87,0xede1025361025388d610278d5377154d0278d367154d025388d710278d53d2d7106ad236087106ad38436710245fd66102f13f536ba31d103b86ba10ec3b8610293e536bac91023b8731dc9104537c910ec4537ba13b023b8731d13b0453713b0ec45371cba102b86bac91029837991c102661036d24661c10260861c09104661c103846618c2f02532971edd02532971025743f36102bad536102bad5377d9d10247671024ead767102987608709104987671038498767d9da9104537a91045ead377ba91049837a910498767d9d10584537105845ead377b10584983710584987677b3902498373902498767a9390459837390584598377b9c02498379c024987679c058459837995a1023675a10236087095a10436]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 816 725 [0xad00166361f08378f8ad0377f89fe08d66d6360f375f373f88fe667a6375f60dfe0dfed66dd66022373f60d7c371f370f4aa136fe4daa36ff1cfe41436cf136ef036bf1a31d36df036af8a3166dddd1e614e60e04e61e7a0e61e96aaddd2212e2884e21e63e2002244369f62e349fe6e6d6360eaa661e3aaaa443e607fe411fe11fed5a5a0e922fe22fe4d0dfe0dfe1aaaad13324ef332eaea30e293e23365f4435ef22fe53364f1135df363f035cf362f035bfdddd361f360f1104fe35ff1e0ddd3994b04fe11dddd358f88356f0e80e535af359f8357f355f3e54d180e5d18dd8dd04bcccc9949922fe22fe60232e290e4ad1e32eaea30e293e21eaa8121884a4a04e60e0aeaea4401e11e51e1553e1555e11e51e10e50e155111e21e13e51efa22fafa0e52efa353f3e21e0221e01e2d0e5001e23e01e7b227b7b0e4a0e7b3e24b23e1220e4b1e25e13e51e155110e20e11e299351f350f34ff34cf344f3351add343f312d8fd342f312d7fd341f39fed44ddd94fe31af30bf33ff33ef2fcfd33df33cfd2f7f1ecadca340f33af337fdd341fdddd1a1d94fe5d292f3583fe1ca306fd312d5f6bfe305fc5fe339fd31312d0f512cdf3c3d312ccf17fee6fed25ff12cbf12caf4412c9fd32c8f304f339fd2e2fd12e1f331f0a28ef231f0d336f334f329f2114302f2dff32efd1dd327f1dd326f12ddfd32df1d2dcfd032cf1,0x44551e3553340e3d55aac4386f44d4455aac02fe31385f44384f00114d0d088602e61e02350e3be66fede60fe1e63e0a3e46fe9eaea99d9eaea991e75fe7e28fe94414d0bee28fed380f37ff37ef0e84e25e31e12dff8afe331e136cfd1e12ddf05e136bfd007e12dcfb4fe1e136afd31e63e27aeaea0e337df537af379f378f4dcccc377fcccc136cf836ff364f91fe136bf36ef363f0d1136afd136df362f153f1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1614 [0x2608642d091046642d103846607d1025296102797608709104797671038479767882c10243742d1024f96b52f10243f9799da102367da1023608709da104367da1038436791e102536da1024767a9da104537da0245324e7da024a7d360de1025374d71025374db9d7fcd1045374d71029e45374d73a1024574d7fcdda104537da22e10236722e1025374d7102453c43f710271d366f4e10253610253b9d68c10271d36f7d10271d53710271d53fc713d10271d53710271d5377da10271d3678cda1023613b2f0271d53710271d5374d7102e9e71d5377bda102437a8dda104537da10243f9788da1023297881024374d78810271d36da024ae536f92f02453683d024a7d36d7dda1024371024a71d5378867d10228374fe6bd1045376bd104e03f537372f6bd1045376bd1eb2f04537048d24a7d36e2da1e025283710e102436710e102532971025843f36102d03f53688100cd2836102503f536dee1025361025943f3600e1022836102e13f536102dadcbe36102dad28361025cbe361024334e6794d1025334e7102003f53688da02432b75c103830865c102760875c103847675c105847675c390247675c39058453710258cd3610246cd76710258cd3771058456cd37102b7d608610384b7d66154d0236087154d0384367154d024767102103f5361024d2d6610253d2d88d7109ad453d2d7154d024d2d6710278d366,0xd81076d2836881076d2836f9d10243f972c10243f9799102f966102f9608609104f96610384f966e5d102283f97a4d102283f971022802d3f97aa10228f96102aae5364ad1024f9674ad102283f97102489d3f97102aae53f9732e1024f96732e102283f9710247cd3f97884ad1022837d810228f968847e1022837f88838d102378838d1023087881022838ce7bc102283f978810228312d710230d5333f3710230d53f971021cd30d53799160d02367160d023608709160d04367160d038436794d160d02367160d0232967160d024233f379fd10243679fd10253297102453d43f7f888160d023788160d0230871bd102283f97da2f024536881022831ce78810a9e2836102f3d5367b2c102437a8d2c1045372c1019d45377dd1019d45379942d1026642d1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 904 541 [0x112210e31e810e3113e1ad8e100ee30e12e81e311ee101fe01fe4d0a1d0e40ad0a0a11221e2c7a350e3ea30dfe101fe3a9f0dfe103a9f7a35d0532110e0a2e25dd35330a01fe79fe0dfe5312320eea32eaea79fe124fe02fe38080e0381531e251210e3113e1a7a353e37a31a38a37e105ee313ee1330e60e512c0e80e1d0e1d133a3f3117fe4d5431a3deaea35d55f1fed531e56b6b4398f0dfe0dfe1a397f332eaea33e21e01a8a9955d39ff39ef1ad88ad001a394f31a8a8a99033221e339df0e3acac22399f398f5d1e534e51e3d1e3d532e4ad2e2353d553532932d5dac54290e2395f0e255d3e53533435ddac31a3393f33533d1e51e63e21e61e21e05a95a91e03321e0220022003e2053233e51e63e2111a1a113e1a2eaea0e3232e4a255f3353231e5d30e20a1e50e40e32e42e0a2e44e0a2e42e0a23533e58a8a3133112e3fba331e138df0eba884385f10384f391f0038ff660391f06d0e40e34390f38ff5dfa38efd8ad7e30eba385f331e12e2f47e10384f1e12e1f0538df38fe31138cfd86fe86fe38bf8a36b44387f0e40e3114d438af0d088389f4e055dfa388fd8ad06b44386f223340e30efa387f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1542 [0x7a9104bb537a9391047673910584663910584567ba3910585373910585283791d390584537390584a85373912e105853750e1058453710584bb5373910584767aa391058457102489d767a9104589d3710584589d37102bb766102bb5767d0d102bb577e9d10253771025a9d377a910bb536a910bb53771058bb5361058bb5377aa102bb57739102bb767d0d39102577a93910bb537391058bb53734d1024cb6734d1027608734d1038476734d1692476734d105846634d3902bb537395dd02453710584fed3639024fed3610286d766105886d536390286d5361024cb6b6710276b60870910476b671038476b671692476b67ccda9104537109e2f4536105846b66ccd105845379c1024cb679c102760879c1038476720d9c1247679c169247679c02476b877b9c10228379c102287679c10584669c105845679c1058528379c105847675dd02453610247cd7671058457cd378809103086881038308688102b3d36880c024368810c024378810233d36883c1023297884c10308688106a3086884912308688491023087881892308688189023087883c102308788e0d1023087884c10283688491228368818922836883c10228378810228343d7881cdd228368810ed228369ee102283644d881022837885bd122836881f8d2283688102760878809104767881038476788a910283688391022837d81022876d81066d2836,0x102528dbe3710252843d771022802d7671f8d25283777ba91042837e5da9104537f9da9104537a92c104537a91076086d8a9104767a910476b871013e4766e5da910528377ba9102836a9102876610586085eb1058466105846b867b105842837e5d10584537f9d105845372c10584537d8105846610587608663d104766d810584767eb105847671058476b877b10584661058469a6e5d1058528377b10582836105828766e9d1025361025a9d3613c2f02bb537391024cb6739102760870939104767391038476720d391247673916924767eb390247673902476b877b3910228373910228767baa93910537a9391052837a93904a8537a93912e1053750ea910453]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 942 1070 [0xd7f1d8addd6d7b1bd1b1bd00e600c3d6f0cfe0cfe3d5f67a01fe01fe3dff3e6f1a3ddfd8a3d7f7ad245fa8fedd3dcf1b3dbf3d6f1bdd3efa7a7a53e0f3dff3daf33d9f37a3d3def3d8f5537ad3ddf3d7f1efaddd23af0e1bd1bd1bd1b1bdd3d5f2e1bfafa3d5fd237ffad33d4f1f4f443b3d3f1f3f43b1afadd7c7c1b3d2f2bfe31fe31fe1a3caf81d3cef4de2fe11edf8113fe2bfe011ecf0c3c9f1d8b18cfe1cfe3c8f81d7cdd2bfe2bfe0e68800e5fe1e9f08a8a0e7c3c7f0e7c2bfe660e03cbf93ccf94d0e0e5fe00a000a0a00e61e00a0a4d1e02d4e2fe0d003c7f606d0e01e63e0d00a000a0a00e62e40e91e0663c6f188bd9feb9fe1d183c0f4fafe00d0dd8b8b016bf18d1e01e0a1ddfe61dd3bef668ad8b2e0669a66a1fe60d7c3bdf0cfe3bcf17dfeccd3bbf0e40cfe6e02d43b9f6023b8f0e47cdd0cfe0e0d7c7c0cfe0cfe6610158f2e7c0e0cfe1e9a0e07c3b8f0373f103b6f0d0e69a3e00a0a4d223b6f1ccd7c1a1a0e30e1333e18a8a313311333e1babade1330e141a1a3388331e18a8a113388331e835fe35fe0e33b0fddf3fef3fed33b0fdd37fe550e33b0f3aff0e3f2fef2fe11d30e1cfed4410e31e11e1a35fe332e0a30e0a5332e2f2fef2fe1e274fe141330a3abf45336e232e202fe30e20a1e53aaaa144aa33eaa30e0a51e33aaf110e82c1d2e11a1a111e1a5310a0a1e122112e2882280e312e2,0x3d310e390fe10ef40eaa8a0a435f7efe3d0e1ad7b7b1ad142ff0e1dd142ff111ebad11e80e1d1429f1e82a6d1d6d0d081429f0e1d17b1e12a4e1d3e100e100d1e11e1a0a0a2e11a1a0a0a111eba1e80e10e8ad8e8d412f411fd140ff7e8dddd5e82f1f1ebfdefed2fe4e8000e82f0f082e7c1e8d800d662e0d8ad8ad87c88dd5e862eef6d403f3e801e82efff8fe8a8a3fff3fef3fdf68ad18840ff8d2e8661e8403fbdfe92fe668add8a0e10e3ad0e802eefd00c0c8addd1d8409f1e8d81e1dd1409f3e83f4f3cef3c0f3bbf1f9f173f11408f3e1d1ad1a1408f1e13f3f3cdf3bff3baf1f8f172f113a3a6e16dd0e83a13f2f00d6608dd662eef6dd8dd86d3f1f3b9f171f4e80a0aa2fe0e88a8ad0a8a1e82e0a378f0a068d668a882e11e61e8d6606b5fe3fbfd880a880a0adafe80e0a1e8a880a3e8d0a0a8a1e10a0a3e83eef0a0a3b8f0afbfe7a37a3933255f33537a1e37a3faf9a7abefe109fe09fe1a3e5f1d3f4f1f6fda8fe4107b3e4f00d9a1f5f12f3f0c3e3f0cfe0cfe38fe3e2f01d5fe01cfe3e1f003f2f00e67ad3f1f66001fe317a3eef0a01fe3dff41376f7b7bd1a3ddf167b0efa07b3dcf009addd0e9add3edf3eaf9a9a606012eef2edf18a8a3e9f3e8f3dbf3e7f3d4f8a1e9a002e9a663f0f3eef391f375f1378f3e6f8a8a3daf1d374f7b7bdd8a3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 1523 [0x5bd1252837102f3e2836102213f536ffd1022836ea2f024536142e02436794d142e02537102f3d537710277fd66102479ce6798d10276087102a1d6086102a1d76087102cb70864c1076086106a760864912760864910276087b1d10276087102760882d718927608618902760873c1027608753d10276087102760890d7e0d1027608709107608610ea46510ea476610387608637d104766f1e24765102b3d766f1e0247660c02476610c024767d81027086d810276087d809104767d810384767d820d12476d81066d4767d81076d476716c02476716902708610204d766108ad24767d892d1024770b2f102476710233d766e3d124766e3d10247671bbd24766eb10276087eb103847671024d2d767161d24766161d0247671b5d24766c7d10246b871024cc6b871024cc7671024cb7b8710276b808731d10476b8710ec476b870910476b871038476b87c9124766c912476b8713b2476613b2476b8713b024767d810247b871690247b87a92f1024767102cae76651e10247672c10247677b10276087102769a087491257608718925760877b0910476709104769a710ea456610ea457677b1038476710384769a737d1045767d810257087d809104577d810384577eb10384577161d24576713b245767e5d10228767091028766103828766d810228767169022876eb102287671022876b8785d10228767a4d10228767,0x1025c3d086102283c3d74e710228c3d6610214e283c3d7118e022836707d102508607d1022866169228d5d361025d5d3c3d7a1e102283671025283653f7a4d4910253707da4d102537102543d0861022843d661025d5d343d71cdd02530871cdd0228367102528344e7100ed253087100ed22836744d102508644d1022866169022802d375bd102530875bd102283671025283f43f71f8d02530871f8d0228367102528354e744d85d102537102502d3c3d73a491026087b1d3a10260873a10260882d73a1890260873a3c10260873a10260890d7d83a1020863a16c02467d83a10249a73a2c1024673ac91024673a13b02467d83a1024b87aa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 1079 1234 [0xe11fcf17ef112e2a5e13e44e11e806ee0662e1638fe0e11e8661e14bfe4bfe166d7fe4e15e83e49e0665e11e8662e166d6f9fe882060f9fe5ddd42ff840ff409f8dd1e1e8fe8bfedbdb0e1476f475f0e1edfe478f2e811d1414f11442fd0e144bf115e811dd880e1d414f10e8413f01d6fe510ff1811e8d3bfe1e14bfe12c2c12c5e15e83bfe3bfe11e7fed4fe80ccd3fe8473f610e81473f0e1442e12e8d113eba4e13e8dd2e81e1000e80665e11e866113e01470f8438cf385f8146ef46afd11038bf384f45ff46df469f4d0407f08004d0d0405f110e4d1e041ff44d4d0d662e11e61e0aa467f463fcc8821d466f462f842ef404f08cccc6641867a3bcf17cf436cf35df118845bf454f17bfdd1d457f44ff08ddd8d08456f44ef17af36bf35cf1d45af453f0dd36af35bf1d01459f452ffcfe66dddd1e614e60e00e6dddcc0dddd42cf400f1104fed1e0ddd60419f04fe403f6a0fe018633fe493fe0e84e13e81e41e00e87a3fdf64d01882c2c0e10e838fed1cfe446f0e1d445f2e1d17b43ef1d1e1dd1e13aef3a6f1e1037cf0e01d1d1d43df0e1dd1e1dd43cf18843bf143af1439f062fe4438fd437f01fe01fe3fbf5143bf2e11a1a143bf111eba11dd5e143af0e10e3afe0e84fe11d4e143af3e1439f0e11fafa4fe12cdd2e8111e0a2c2c2e21d8409fe0a81d0a2359f141880ada3fe0e8a1bfe0e8a4190fe436f0a,0x5f2114caf531d183d440e34c7f18abad1863fe0eef81810eff132fe32fe184c6f48810e4181818dd11e818a8a810e8104d2faf44d16680032e0ffe3e23533e5d30e20a1e51e01e237a44df5434f418f111eca0e1813e81cfed1e1202f185fcc0880cc184f51a51a1a8a4acf73fe73fe8110fedd6eca4bdf4baf495f484fd88d84b1f4adf47ef10ff114a5f49af1a4adf47ef0e73fe433f410f184b8f1bfe1bfe1a6efe37feca01fe01fe2c118115e84b7f4abf0e12c1e13faf3d2f3c6f3bdf201f183f7b7b1ad147df0e14b6fbffe147df111eba1e8dd2e10c0c8ad147cf0e81e1d1e84b5f4a9f147cf5e8200f182f38fe38fe4aefd47bfddd494f483f432f40df4a1f496f1bfe4a7f1474f4bfe2e1d4dd4d53fe426f4aef4a7f47bf474f3bfe3bfe43fe43fedd56efe412fd0e7fca811bfec7fe1ad37fe18411f4bfe4a6f1cfe1cfed4a6f47afddd493f482f431f40cf4bfe4a7f10e3bfe21fed114a4f497f4456cfe425fdd47af0e3bfe21fe4d85fe424fdddaa9afe423fd490fedd81dd44ddd64fe18422fddd181faa0f7f421fd447b7b1ad1edfe0e1dd1edfe111eba3afe3afe0e1491f487f3e1d7bdd0e1414f445f117bdd7b11414f445f117bdd7b3e3a1045ef07b0d0d0d02f6f0019ff001414f445f1ddd7bd7b3e11e3a3f8f03c4f0e00c0c8ad1478f0e14efe4efe0e1480f1e1dd1478f4e1470f0e11fdffdfe11dd1,0xe301fe01fe3e301fe992201fe301fe0e30e21fe2e3880e32101fe01fe301fe35301fe01fe202fe2e30e510e52e30e5351e30e10fe1e8a1e32fe7e52255353318394ccfdd3d511e40e3d3311fe3449941e311fe11fe2e3880a0a11fe332eba300f453e3155114cbf0e31d18314402fe220a0a442e3aa3aaaa99aa10eaa2e3aa30eaa4afe4afe2fffaa1e30e12fe880a0a21eaa33139aa30a130a441a310e315543]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 1597 [0x87e0d1038530870c72e024537ba16c023670916c0453716c038453710aed4536ba103839a61dd104536992c102537ba2c102367092c1045372c10384537f6e10233d537178e0233d537161d0253087161d038453710b5d25308710b5d384537ba09103b8610aad4536ba10383b8699c9102537c910253087bac910236709c9104537c91038453713b0253087ba13b023670913b0453713b0384537e902532964c49105329749106a532974c18905329718906a5329728d10253297189025365d7cfd96e105296cfd1059e5296fad4910253710235d390d610235d365d6c72f10235d32971bdd0235d32971bdd02532971ddd02530871ddd025365d71098e25308718902539cd74c49105308749106a53087491028be3087fb025308649fb0253087e9025308649e90253087b1d49102537102f3e3086c5e10230864c18905308718906a53087189025382d749189025373c1890253728d1025308710c5d25308753d4910253710235d3086192e025308710fdd253087c8d102530871edd0253087189025390d749e0d102537e902528364c49105283749106a52837fb0252830874c18905283718906a52837f8091065f8103865d8f810266d809102836d81038283616c0228367f810269a62c10228367ebf810266eb10382836161d022836710b5d228367f81026b86c91022836713b022836785d1692283610253c3d82d7,0x53d1690230871690230890d7e0d169023087f9d1690243711e1024362c16902437792f10204d367ba2f10204d367d892d1024f97d8d92f102437d810233d36f6e10233d367178e0233d36791de3d024367e3d024a8367e3d1024853f67eb10383086161d0236087161d0384367161d024d2d6710269d366161d0269d36710b5d23608710b5d3843671036d246b871c31d104661c10ec46610aad4366c91023608709c9104367c91038436710293e3661cc910246731dc9104367c910ec436713b02360870913b0436713b038436713b024cc6731d13b0436713b0ec436726e16902437169024390d7482f10243b8751e1024453f67fb02536087e9025360870949105308709189053087093c105308749103853087189038530873c103853]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 1232 801 [0x35cf452f035bfdcccc44ff0466f44ef0462f311fe11fe311fe11fe820e8aaaa4c8feba4f0f44cfddd87fe4f5f4eff313badd331d118fd113f9cfed313ddd331117f116fd3135a0eba99d3e1de61fe3e1344d4e8f99d3d1a3deaea314493133c314d2f62feeaea331440001ee55fe5e1315f001ee54fe2e46fe9531317e46fe311feaea31d310feaea31313e75fe9687fe87fe3e69933099cfe1116f116f9118020fe8e394dafd31e40e3d334e4f3449944a4a3340e34431e49944309d430d4d9f11d03343c8fec8fe4313ba9113f9cfe3134e1f931cfe1cfe44e0faa0e40ebad443b2fc8fe443b5fc8fe4994d7f987fe87fe94fe0e94def3b1f87fe993b4f4def87fed4394dff31e0ffe2e3449901fe01fe4e30e37fe3313313d3b0f1cfe1cfed3aff444dcf4d81431dd394ccf4daf4d8f33e40e3d33d31e49940e31313443991393313d39499d90ad91e0a0e7a31135a9113f9cfe31134d5f9aa445ad0e310e36e1306fba1a7fba10bee1a04ee1305f203f1a6ffefede8a0e11e50e30e84e1434d4f2e50e143bf2e10e30e132e143af0e10e31311babad230e17e833114d3f3341e01fed430e12eba304f4330e82e1534d1f4eaa2e1439f11303fbaba0e3134d2f0eba5d2438f1109fe1a3d220e0a4430e15e84d0f33511331e1302f186f1e11fed0a301f1321cfe1cfe3155437f11359f63fe63fe0e52e20e63fe2e3422553,0x39afed81dd183dd64fed0f7fdd301fe0e12e622117a6d13882e1473f11e31e144d311d472f0d471f00e813131e1470f3311339fba30eba13502f0eba5502f346ef3c31138cfd46df86fe86fe38bf8a3d0e4500f223340e30efa46bf46cf4d44d1f311385f46af440384f469f00d4fef4fdf00621e1336f03e1467fd005e8334f18ef1e8463fd5e1d0045ff1e1331f04d0f45bf32efcb31336cf1145af32df036bf7b7b31d459f32cf036af7b7b310a0a33369f62e34c4f4e6329f443010e6457f327f0467f7b7b31d456f326f0463f0c0c3153454f1135df453f0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 1480 [0x6f8102690d6c8d102360871edd0236087189023690d7f8e0d10266f8e0d1026087e0d106a3608749e0d102367e0d1023682d741e1023608710d2e236087f8091060860949103608709189036087093c1036087f81038608649103836087189038360873c103836087e0d103836087d4e102b3d6667e102b3d367aa2f102b3d36727d0c0243670c72e024367c4e0c02466192f0c024367bfe0c0243670c024c13f3678b2f0c024367c4e10c0246757e0c02436791d0c0243670c024a8367b7e0c024367d8f8102086d84c103086d8106a3086d849123086d8491023087d818923086d8189023087d83c1023087d8e0d1023087d809103086d810383086d8102b3d36d80c02436d810c02437d811e102437d8102f9086d81066d30861066d4f966d81076d30861076d4f966d89bd10230879bd1024f9679bd1066d43679916c0236716c023608794d16c0236716c02329670916c0436716c038436716c056d246713d16c02467e2d6c0243676c02432b67d816c02308716c024f96716c066d436716c076d436742da8d1046642d1019d46610aed43661dd104366992c1023672c10236087092c1043672c103843672c9a2f102367102f3d3662c102f3d367d82c10243742d2c102467a8d2c1043672c1019d43677dd1019d4367f81690208649169023087b1d16923086b1d169023087169230882d61690230882d73c169023087,0x1046d26086f84c1065f84c106086f8106a65f8106a6086f84910266f84910260874c49103608749106a3608798d491026087fb023608649fb0236087e902360861e9023608749e90236087b1df810266b1d49102367102c3d60861e7e023608707d1026086f8102682d687e10236087f81890266f81890260874c18903608718906a36087189023682d7491890236718902a1d60871009e236087f83c10266f83c10260874c3c10360873c106a36087b1d3c1023673c1890236728d1023608710c5d23608753df81026653d4910236710243d6086192e023608710fdd23608744d102608]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 1098) (nx := stop_x_5) (dH stop_P 1295 1125 [0xfe34cf192f44d3499f34bf31349cf194fe53498f31149bfd3497fd349afba536f330e74fe2eba54542f1eaad3eaaba548f335ffed496f544f4aad83fed509fd5d508f83fe1dd31507f33540f3353ef3153df33ba8a8a3e11e1ad11d3494f11bf11bf1ababad11ffd3493f311495f11ef118fd11df4e1a53bf33538f31537f33536f33e13e8ad9cfed11cf3483f138a1ddd11bf3482f311484f4ffed11af313d119f0eba7e15560e01fe535f33aa3e166daa63fe63fed1d1e122e1222e8111e61d530f6152ffd188d11d10e30e50e80e51a1a8e53133147df30e1331311e3810e833847cf883380e3113f3fe334c7ff3fe3527fdf3feddf3fe0e3514fd35527ff3fe47bf51dd513f55334c6ff2fe3527ff2fed526f0e3f2fe2e3d3f2fe47af147ef0ecbd4431331edfe30e133130e133130e1331478f1133131311baba550e11e6333e10e6210a0a80e1477f0a811e388332c2c320fe20fe0e3115530e8338476f33831e1524f39e8553311331475f33131e89e1d3524feaea3deaea3134ecf4d4f3d8009e19e85e1d1e144bf6e1442f0e1d51ff314eaf3d4d3f431a3deaea337a7a1e339df0e34c5fd3506fd44dfd43531a38a318533535fe551e10e5d551a2e5474f53fe35133dd5530e63fe30e63fe512f0e3d63fe0e3cbcb3363fed6efed81433d332fe332fe0e30e32fed332fe30e32fe3509f5518332fed37fedd85fedd,0x3355ef38558f33548f2e83e8ad540f53bf3530e51e35fe8811833572f456ff1b1f56df568f566f43e35fe576f575f0e3553571f56cf573f43fe43fed34b6f11bf11bf1ababa56bf9cfed34b5f11ef11ef8a1570f56af52ef551a56ef565f4b1f53fedd144dd4c8febabadba53afbaba52af51af444b4f44b0f1e4d52df4b3f51af4d476fe121f121fdd76fe87fe87fedd53ff539f4c8f76fe564f55cf529f519f76fe4aff551f345fd76fed83fed1551f547fd52cf4b2f55cf519f121fd76fe40e30e5338830e11e543562f0e54aef35d563f55df2e01fe30e21fe3e3883d1e3518f3516f11556f3d6e3533515f353546f330e10fe3310fe10fe88caca33131338380e343fe0e35561f334301fed353ef538f330e35fe88111e5455af5e51e1bfe55ff55ef0e343fe55d43fe43fed3bffe3114bdfd34a9f3114baf534a6fd4adf527f4a7f4b1fcb51d56cfed528f1bfe4b1f10ff10ff1d3153df537f331338811851b1f554f5333e74fe559f558f334118fd4ffed512fdd545f526f4a4f44a5f4553f45510f4a3f1d81d431d50ff4a2f0e30eba34ffaaaad338baba110eba5354ef2eaa4a1f3aadd54ffeefe1e11fe0e411fe11fe3e388d3350ef449ff340e30eba34ef45349ef33114a0fd31149ff349df444e354bf350cf0e34334afe4afe34df193f330e12fe3312fe12fe8849cfd33131338383354cf33535ffe334afe4a,0x55578f577f541f53cf151e10fe510fe10fe88573f5560f532fe551bf32fe51a1a552f549f5e1351fba1b3fba10eee1a33576f3355ff31559f33ba5e81e1ad1107ee8350f20ff1b2f195fde8a332e1575f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1639 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1671 [0x243608681024369a086816902436086802436b87102436c9d7681025360808681038453768103845360820d681024530868024536b808f868102537681025308768102528308086810228367680252802d37102528643f3768101ed245308aa681252837aa6877d245376877d0245377b6812453708681245379a08681247666812457676812528377681584537768245376b77b6810245308681024767681024576086810252837086810584537681058453708aa6812457788681024360888681025329088868102283788681245370868102453f9086860d024537681024539a086810247936086810257932908681245793708152e02453768048d24537680252832b78868024532b086802457932b081c680245376802453b87680245983b808680249836768025983297aa68245983768245983776802459837085a680245378868024983750d6804824376804824367680482453608680482532976804825283781d6804824530875d6802453768024536b7dc68024537680245f1d37aa6848245376848245377596848245376832d4824537ac024536ac0482453710249b66102459b6710252839b7aa102459b7b8d1024539b08881024539b08102457939b08162d024539b0805e1024537102453c9d7102499d367102599d32971024599d370888102499d371029d52836881029d45371029d457937029d459836,0x10245384e71024f1d36794d1025f1d371025f1d3297c52f102453710245ebe3710245f1d3fc085a1245f1d37da0245f1d37dc1024f1d3701d0ad1045371072df4d4537104824767a910484537104858453775d10245773904824537881048243608881048253290888104822837881024f1d37dc10247937da0482453783d04824537103d2f2453767d0482453775d102452b7104824983608dc102498375a1482453711a4824537b0d14824537151d48245375910485b4530850d180482437180482436718048245360818048253297180482528373a18048245308180482453fc0881d180482453081804824545d30875d1802453718024536b7dc18024537180245f1d371804824537808180482c85371873d048245308180482b2d4530818104824360810482453780810482c85376810236087681038436720d6810243608d8681]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1639) (nx := stop_x_6) (dH stop_P 303 2520 [0xd19fe00a1e0110066d2d404b266d7fe0dfe19fe11e622667e50e6001e2d50e210e2d5d0e5d1e24b2e27dfe11e2d008e53e45e091fe0e2005e244d0e0d00d60e466d008afe665e0153f606055a0fe493fe0d2692fe6620a97fe97fe89fe0e4a0fe3e4b5fe0e60a9f0a9f3e088fe60995d2d7220a55f8fe2e20a1e597fe0e0a2e2d0fe1e2cffe261e01e2d1fe00e203e2000e25e4220a0a3e40a0a2e60e0a00d60e0992d5d22d0e53e0a5e20a0a1e4a001e21e622661e53e697fe0e0a2d3e21e02200225e4a1e0a3e0221e0ad00a001e0ad62e0d02e0a4660e062e00a0a00e0a5a0e60060e01e20e061e0221e01e5000e0a6e20d2dd00e7d2e7d772e0d021e70e66e5600202d2e20e7d77d002e21e6220e61e22e4a600221e0a8e215e4d445e0d8e0dddd0e02a3e407ee014e01013e4d2e4142fcafe440d3e02211b2fef6feb0fef4fe3e00e4594d450e4130e4d4d0e46a140e0bfe0e2f5fe137f3e7220224e02e25e4ad501d00d7d0d13d5d0210e20210e2d51134fd5d01cc00d7d009efe022e43e2338e40e07e29e41e32e02a3883323d3e026e0d021e42eea4e33e02209dfe0b0b4c4c3e08e41e35e017fe17fe22fe22fe322fe3e030e0dfe32d404bcc2eaea0e34e2d008e4a7e10e1a04ee13e5c9febe17e1a7e73e1d55110e24e17dfe10e4a0e10e24e1a4e23e120e11e57e11e23e10e22e58e1003e19e70bee13e2d9e1a,0xe0d0a0a1e0fafe0dfe1e411da3e0111e020e4d0e0dfed40dfe44ba18ff40a0a1e4d0dfe0dfe0bfe1e40e10e4fdfe0dd00d0d2e7cd1e018df61e016bf7c7c0cfe0cfe9a1e00e3a2e0d1fe1e63e0ad00a1e43e0ad60d6060e0183fa1fe138100e0a30dfe0dfe4c4c4d0d00181f180f0dddd3e42e0d663e48afe6010d0dada2e42a003a3a0e0da0e0224182f4b20dfe17dfa4fe0dfe078fe0a0ada109dfe881d2d5a4b217cf0dfe1e0a0bfe8100d04b004b4b004b4b7c7c1e04b4b7c7c4b4b00b4fe62e00e4b1e7c00e4b0e3a09a9a0e0d0fdfe1e69a9a3a220d661e5da003a3a2e04e217ef17df167f131f6fe6a10017bf0fcfe0b0b4c4c17efd8fe13810b6fe17fe17fe22fe22fe5d217cf554b227efe551e212f5fe2e56a6a22c9fe14e217af7e5dd4bd7fe120e0a0dd020a0af9fe04fe1e0dfeaefe812d5d0e21e0a220a1e59e204b0dfe66d810e2a4fe0e6b0fe0b6a122fe6617fe810e2d4b6611e04b4b00221e01e4b0e5a0e58e04b4b1e5a665e0221e01e50022e01e52a2a4e20e4d445cfe5cfe4e40a447efe5cfe2e40e1799167fd10a0a665cfe7a100a2fe020e40eaa0e44e20e122004eaa2e29e45cfe5cfe0d6600167f5cfed1e011009920e404bd122e0d022e4d2e40d002200fafe078fe6612e01c0011000b05e422fe22fe4e466d8fe22fe36fe011e0110099ae46e2110e06e26600d0e0dfed00dfe6e40dfe0dfe,0x334133110e414bf4488baba110eba14fe0e44b4b72fed0e04e0cfe19cf018af01b5f0072fe72fe0cfe0cfe00d6fe013301e0cfecefe0e01e72fe1e0cfed0cfe09a9a0e0189f66cdfe81244d0dddfefe1b4f131f7fe8117bf0cfe00d0310200cfee0fedbfe66d1b3fe81dd186f04c4d1b3fd4fe0d11b1f1ccfe8110cc0e0a2fed05cfe3e4d40e0d0d0066dd00defe0185fd013e0110019fe0e09efe3033e41e34e02a303300133cc3d0184f3e055422feba1aff199f41aaf4dafe13311cbfe1338811e04b4b5e0cfe4b4b72fe72fe4b4b00d3fe2e01e4b1e72fe1e4bd4b09a9a0e04b72fed72fe1a3f07ffe01a9f0fbfe133119ffe13311d68144d0dd2205cfe4d41a2f0ddcfe0e1441a4f454455442e5410e4143f42e588baba0e10e51e49e50e40ebad4417ef22fe4d4422fe22fe44a0fe4d992e40e22fe88baba110eba90e45445a4b2a3fe41a1fd9921a998a8a122e4d450ebad4b4b2244195f4182f4d0e4a5fe4493fe4133110e4142f0e41a3346ababa110eba0b0e4aaa3fe5d0eaad1e70e5194f2e55eaa0e1a0e51595590e534e5a995e54eaa62a19a5e41e52e4112eba6e21221e02200224e4a000e27e02200221e0225e43e2ddfeb7fe193fd9fe1200a0a20dfedbfe00cfe192f66d10dfefefedbfed0e4d3e41e0d2e0fffe5e0d2e018ef9e412e0da7e03a4e020dfe00d0dfedbfe0dfe4d1e4195f0dfe440d0190f2,0x6221e300e3d1e61eea4e300fe00fe0662a4e60b660dee03fe1e91e60e24fe0e30662a1e6996631ee03fe2a0020e61eea992e7a05e20e61eea994e0a03e20e60e91e21e62e2b1e0220e00e91e6f62e02200d0266002b2b0affddd661e0f68b1d611e60aff0aff60c0c002a6d2e02e6da668afe62e00a0a1e01e0a1e5a0e6064e066d60a660a0a1e62e0ad68a2e8b1e69a66b4fe601e0a0e0662e2d1fe20e06e21e60a0a61e0a990e6990e00e60e91ddf2e0a1c1ddf6636fedd120a15338a8a1120a7e20a771c1e20e60e31e21e601e20e60e31e23e66e2b1e60e20a0a2e93e205e21e60a0a60a0a2e92a1e62a2a1e93e0222e01e22e4a3e09e21e00a0a00e0a0e5a0e62e00e60e90e7a221e0991e06ebb220e4a0b0b2b2b61dcf0b2eaea0e94e290e27a008e4a1e60e20a0a2e93e206e2d4a90e291e32e293e21e00a0a00e0a0e5a1e64e00e61e0220e00e7a1e5a23e01e9ae21e6551e22e064e20aefd66dda7fe6d0e60aef3e61cff0aef1ccf2e05590aefbbfedd261d2f6077d96690e6e4fe0e6992e0592d7220e91d0f7e22e7d1e01e67e260e23e4a220a0e690e61e0a0e01e9002d5d22d27e4a0a0a4e4a2e655994e0a13e2d79dd062002d590e20e7a4e4ae3fe2e700d2e01caf41c9f0d7901e8b2200602d4a90e7a292e22e95a5a3e4a93e2441a4fd422febabadbaa6febaba1bff1bcf44b8fe418bf4d4dffe1e48bfe4d,0x220e0a3eea0e3060662a62a0e60e7a6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1600 [0xb610247a34b71027a32961027a24d3675e10247a3710bd2f247a37aa10247a3710247a3775a10247a3710247af1d375910247a37132d0247a37180247a36e6d10245371024534b710247a36710257a329710257a24d371027a283681d10247a378810247a3710247a79371802457a3750d1020a3650d1020a5371020a3661020a5367102536fd6102524d3681d1020a537106ed20a537aa1020a5371020a5377b8d1020a537881020a5371020a57937162d020a537591020a537132d020a53718020a53610482360870910484367104838436710d102436710d104824360810243684e710d8e48243608d8104824360816904824360892d104824360810482436b80810482536080809104845370910484536081048384537104838453608f5d1048253794e102532971025329ace7f8104825371048253087104822836725e10252837102528ebe373a10482467104825283fc0875dba10253775d1025283775d102452830810245f23f3794e10245371024203f53720e1024537ccd1024537102453ace7ba102536b710252836b766e104536b71049e4536b739024536b766e10484537104849e453775d102456b7dc102436794ddc102537dc10253297dc1022836dc10242837dcf7d10245308dc102453fc0810d1024537102453a6d725e10245371024603f537dc1048243608dc10482532908dc10482283715e1024537,0x18102b2dc853082ad102c85372ad10b2d453718102f03f53718048d24537d0e10243619102360871910384367d8191024360819169024360810c8e24361024364b71910253608081910384537191038453608f81910253719102530871910252830808191022836710252824d37aa191252837191247661912457671912528377191584537719392453771910247671910584537aa19124577193902453788191024360888191025329088819102283719da0245371983d02453750d1918024371918024367191802453608191802532971918025283781d191802453081918024537808191802c8537191873d024530818ac024537102528355d71024555d778810245355d08162d0245355d08180245355d7e6d102436e6d10247a37102434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1639) (nx := stop_x_6) (dH stop_P 488 3186 [0x310a0a6a2e0a2e7a550b0fd08b1dd10e0b0f43e0a7fe0a7fe1e04e8b660a1121f1f1444e22e42441e26a6a11ae4a1e13fe48e20a0a599221f0f0e21226a116e246994a4a559922e61eea1e31e266ce21e44e2444e32a006e23e40e34a4a0e30e4a66ce4a0aeaea0e31f6f3366990a0a220a3e38a8a002a1e0a1e7a53ee06fe221e913fe13fed1e0a10a0a13fe13fe4410a10a0a6a0a6a0e0a0e7a0e0a4661e0a001e9001e0a0e90e00e8b661e0a661e9660a0a2e0990e60660a0e690e61e0a0e01e900e91e00a0a1e01e0a3e5a0e94e01e60a0a1e61e0a1e91e8b00990e604e0a1e21e022331f3f0eea0e300fe00fe1e0a991d2f92fe00e31e633e8fee7fe2e38a8a006a6a000e0b2b2b02feea3e4a04a1edf0e62a006e4a30e4ad3eea4a4a331f3f924fe24fe36699e4feb5fe0e34431ecf0e62a0088000e17fe24fe24fe9d02fed902fe1f2f00fe1f1f00fe02fe9900fe0a20a20a9920a20a292922e92921d0f0e2f8fe20a1f0f21ebf0a270e302fe02fe0a20a00fe00fe222b2b2e202fe994a91eea99de4abdfe75e32e02fed2eaea32a0020a0d2a0022eaea0e3d26e4a0a3e30e8a20e07e20e304e0add330a0a7dd0a0ad0ad00a0a2a3e0a3e7a0a0a2eaea95e202d2e32a006e20a334a0a3eea92eea0a0ace4a0e91d2f0a0a10e9e4fe1d9920a22e920a0e21d0f4e20a772e2b221e7f62665e20e62e20066998a8a006e2,0x220e63e02e22e5a6e20d2dd00e7d2e7d772e0d021e70e61e22e4a600202d2e20e7d77d0020e0441fffd13fe24fe24fedd214f213f1f9f13fed33d1eafe320ff31120ef0e13fe8811820cf20af13fee6fe441dbf14fe1dbf48bfe4acfeacfe0b2fd0013311e01e0b2f01e4f00bcfe0bcfe0e08b6e000fe00fe81fed8b8b02e8b13311e8b1e81fe2e8b1e3f008b8b1d9f9a1d9f0d6fe02233d0eea0e31f8fd66d1e2fe9fe31d8fd5fe66e8fee7fe1e30e0c30e038800113205f0d661d8f0a8b01331e7f660a0a3e366060662a62a33befe5e608fe66d664d3d660a8b0dd661e1f02b4ddd4fe4d144dd661d62408b1331316d19fe02fe02fe424fe202f201f133113311e0acfeacfe1e01eacfe3e5a8cfe08cfeae0acfe5ad0b2f1fef133113312e8b00fe00fe5e8b1e00fe1e81fe1e8b008b8be5fe9ae5fe0d3fe000fe81fed81fe1fdf0133113313e40e24fe881181e41d5f41d5f0e40e29fe4e4330e41e946606fe06fe1e388002a5e499d60e43e344060662a62a1e61e96602fe02fe1fff13fe02fe0e13fe111f4f02fe1e8f1e02fe81181def02fe440e545498e02fe4413fe13fe3e90e13fe111f3f390e24fe991181ddf24fe441e9a0fe4221e29fed13fe02fe13fe13fedd00fe00fe11f0f3231121e13fe1a338a8a116a220a0a44bbfe0bbbfe493fe402fe92336e212d0e903fe226a116e21d0a102fe9902fe02fe3d1e,0xe70e61e22e5600202d2e20e7d77d0023e024af024e4246f0eaa0e08e233be4d0eaa0e07e28e479fe35e4245f0e32e02a34e063320a0a633d5e0243f029e0d024e4247f35e4234f0e32e0d34e063320a0a60e2b5e0242f03e479fe336e4247f0e3ae036fe36fe3336fe36fe3336fe5e0241f0aa33232e42323e5a33223302ee24daad344d2d325e72eba33aaaa330a0a20a20a3321c1c220e07fe5a5a2de7240f2e70e01e30e07fe23ff2e08e5a0e26621e02eaea0e395fe333e20e0a20a4e30a004e22e62e300eea1e31e2664e2d1e202e2d02d00e7d2221ef22e7d1e5d000ee205ee4de0222f3e0ebfe1e4d440e06e200ebfe024e4235f0eaa0e08e2333e4d0eaa0e06e2ebfe2e4d447e0d8e0633d0e0231f3e403ee0221f2e021e0d023e479fe35e4234f0e32e0d34e063320a0a63322af5e0220f03e479fe4401ee01e42e633229f03ee08dfe2e04daad944d2d31e42eba99aaaa330a0a20a20a992295fe22228f0a0a5a5a2de721ef2e70e00e3003321df1e04e30e26625e02200223e03e5adaaaa5a5a2e21e0d2e21e02203e4a662e01e22e4a7e0223e0ad00a3e40a0a2e0d601e61e400d63e061e01e60e25e60e270eaa34fe0eaad000e200e2d1e234a0e3d333e20e0a20a4e30a004e22e60e361e31e2664e2d1e202e2d4ad22daaaa1e20022dd1e270e4ad0e4ad008e21e00a0a00e6002e62e0a0e5a0e4a3e0d0661e,0xfe2002e2d0e244d0e0d066d0e6275f4273f1e0254fd2e0221f40e6153f271f055277f4276f0d622243f0242f220f89fe0e4277f0e4272f1e08dfe3e4252f241f0e688fe270f05d2d75e226af2221ef50e2240f1e2d0fe2223ff21dfcffe26d7272f0d00269f268f24ff21cf26ff2d5d221e5a0e2267f2224ef1e221bf1e4a26ef2224df21af26df2d7d0e2269f1e221bf3e4a02d2e21e7d0e5d002e20e41a4579fe490e41e31fe245f432e44eba0e13fe0a0a26bf31fe3e726af723e025af00a001e0ad601e60e0660e061e02eaea3d020a00a0aae31fe1e0254f0243f1e08dfe2e4d03e6d0d7d0005ee4de0255f3e0261f1e4d440e06e200261f024e425df0eaa0e08e2333e4d0eaa0e06e2261f2e4d447e0d8e0633d0e025af3e403ee0254f2e021e0d023e425ef35e425cf0e32e0d34e063320a0a63331fe5e0253f03e425ef4401ee01e42e63336fe03ee0252f2e04daad344d2d31e42eba33aaaa330a0a20a20a332295fe229c0a0a5a5a2de7251f2e70e01e30e07fe250f1e04e30e26625e02200e07fe3e03e5ad30e07fe2e23e01c2e21e02203e2662e01e22e4a7e0223e0ad00a3e40a0a2e0d602e60e0a00d63e061e01e60e20e0a1eaa222e60e270eaad0eaa07fe000e20222e1c2e61eea1e31e2664e2a8fe1e21e00a0a00e6002e62e0a0e5a0e4a3e0d0661e0220e63e02e22e5a6e20d2dd00e7d2e7d772e0d021,0xf1262fcb23af20bf14ee1284f3e45e105ee024af3032e423cf33e4d0e34e02a33e0d30e06331633262f0283f5e0279f0aaaa436feba29af28ffd3133113311e007fe07fe5e2bfe278f4e01e07fe249f3001e9bfe238f3000e07fe8b8b0e007fe9bfed9bfe293f028ef13311338a8a344294f4aa4427ffaa53e4110eaa248faa3eba02fe1e43eaa1aaaaad1eaa0e40ebad4427ef36fe277f0e4dd4479fe93e41e36fe247f33eba90e4aa445a07fed9921a991a1a322e4d4aa0ebadbaba224428df40a276f0e41144245f33e4caca44234f33eba2b0e41aa944aa91eaa34e5a99aaaa99aaaa99aaaa99236eaa553e48eba4e26286f6d0e4d3e41e0d2e028cf6e028bfae014e02a03ee00a0a02e0a4d1e428df0a440d0a0a0e00a0a2e011e0a8e020e41e0ad40a41e0a0e411ceba661e0ad00a1e7c0a0a0060e02a9e62bfe2bfe00661e0ad00a001e0a0e4d5e018cfd01c1c4d0d00282f606d6d3e41e00e62e0d10025afd2e6dbdb0e4231f42e0662e0d00a000a0a00e0a7c7c0660e02a0e026cf0e01e07fe259f0a0a8a8a0e7c230f0e7c0e07fe660e04e0a7e02e21e00a0a00e0a4d5e0258f1e0a22ff40e6d2fed027ef0a1eaea30e0a2b27ef20fe31324fedd20aaaaa0a2e21226bf2caca2295fe328a8a113e20a1eaa2b221e63e23e6a8fe1e222bf50e2158f221e00a0a5e0256f1e0a223f0e5a0e64b0e0223e0222f40e291,0x1a7bfe22e3fe2d5922dd1e242d2e20e5a7bfe0e22a7f221e0223e9ad02e21e9a0e20e7a3e4a0e9a2e21e5a70e50e9a2e21e9a220e9a0e7a5e4a9a9a1e2d552a222a2a3e207ee4de027dfbe4d440e06e244294fd436febabadba2a1fbaba2a0f29ff44291f4288f27cf0e4dd4423cf344114429df37eba29fe0e407fe07fe9bfed0e04e2bfe290f0287f2bfe2bfe27bf0e0110029cf33e01e9bfe23bf3000e2bfe8b8b0e0d286f1eaea30a2bfe0208fd6285f01c4d27a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1671 [0x5312d081810230d5371811a245371860d024537dfd102453710245300d710247c36710257c329710257c80d37102457c3fc0881d10247c37102457c37088810247c371024a457c30810247c98371810245300d081810247c36081810257c3290881d1810247c308180247c9837102457c37808bc10247c3750d102c836102c8366102c85367d0d102536d0d102c8537102538a6102c8538a78c1025368c102c8537102580d36102c8580d373a102c8537102c853fc781d102c8537102c8545d37562f102c85379fe102c8537102c8c23f537109d2f2c8537aa102c8537102c8537788102c8537102c85793759102c8537f2d102c85371024ac8537132d02c8537102c8532b7102c859837102c8d9537e1d102c85371025bc853750d18102c83718102c836718102c853608d0d1810253718102538a78c1810253718102580d373a18102c8530818102c853fc0881d18102c8530818102c8545d30818102c8537085918102c85308181024ac85308e2d1802c85371802c8532b75c1802c85371802c8598371802c8d953784d102c8537102c85378718102c8537808bc102c8537102c857c37173d02c853718173d02c8530880e102c853780e173d0453718102453ce71810244be3718102803f53718151d2453718d8d02453718102b2d528308bee18102453081802b2d4598308bc102b2d45308102b2d457c308102b2dc8537,0x5a18124537b0d18124537b0d18102453085918105b4530884d1025283710245e23f371023cd53684d1023cd53784d77d024537181023cd5371877d024537e7d1024537e7d10245378081024537800d081024786610245786710253788a71025283787db1045378710b94537873a10245787aa10245787881024537808102457937808102453786b0810245782b7102459837808e7d181024530818102478671810245786081810253788a081810252837808db18104537db181045378081810b945371810b945378083a181024578081802453786b08180245782b75c18024537808180245983780884d10245787bc1024367bc10253297bc102453fc08bc102453708bc1024a45308c6d102453710245312d7bc10245312d0810230d536bc10230d537bc10299e45308bc11a24537bc60d024537bc1810243608bc1024537808181024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1639) (nx := stop_x_6) (dH stop_P 685 3050 [0x4d33d1e3b2cdf3b2c3f1e41bfafa1b441c9f1ccf5592def2dbfdd292d2f2d0fd3323b2ccfec33ec43b3b553b3b551e4a1e3b2cbf3b3e51bfafa2e4a93e54e40fe55d93b3b1e93b3b2d1f9272f991e41e3bd3391bfafa940e92d0e20e7a2cff3e2d22caf21eec2bef22acac22b0f3e4ad2e54e30fe592d51e20e93e2d22c9f21a2e5acac22aff2e2d3b2c4f42acfa21b5a5a24ec31a23d2ac3321ad5dd290e41a225a5a1ad221e3b22443e5a90e25e4a227a7a3b3b993b3b0e7ad993b0e9442e91efa2d5d1e21e5a0e27a7a4e4a27a7ad2550e9d554e20eec7e52aef225d4a90e59552e751fe51fe2e92adf771e3b1e21efe2e20e4ac5a5a4e232323b3bd3bd44e1efed3b53b3bdddd5aac5addacd3b443b220e3b929944d1efe1efe5dd299422442350e342d0e21a55ac5a5a2d1e24232230e5334e2efed2e53323ae2dddddd1e54dd423355991e570fe5a5a995a5a92925a225a5a1efa22fafa20efa3e53b0efa2b5f0efaec0e22b4f0e28a50e5a2b3f1e21e0223e09e52a8f9a4e0220e00e7a2e4a1e02e21e5ad551e5a2e21e00e20e7a2e4a1e02e21e5ad551e5a2e21e00e20e7a2e4a1e02e21e5a7551e5a2e21e022000e20e7a2e4a0e01e2d0e53e01e21e022000e20e7a6e4a3e01e21a2aff6a221eaea31e6b5a12b1f1a2aef01ad6a1a2aff1e6b3226b6bd1efadd2efa3355992e570fe5a5a0e2fafa5ad5ad4e5ae3fe,0xdececdac302f2eacd22fbf20eec2f3f2acac22f2f27a27a20eec98fe0e7a27a2e2dd5dd52efe304f5ac5d6e4a533530e5304f1e533ae4a45d0e50eac5a5a6e4a9d5d950eecdecec304fececdac301fac5992eacd22faf3e52f5f0eecacac22f1f292921e92e7a292e2459551e3591e5d2e59955998e55e9fafadfaacfafaacac2efa1eac559950efa1bfa21efa0e1b5a5a1e1b5a5a0e1bdd4e1b5a5a21e5a0e1b1e33e1b3e31e53d229922efa0e3fa1e37eac3321e5a1efa55fafa55a0e51efa3e55a5a6e4a0e1b1e33e1b4e30e595a2e93efa1e3fa2e3550e95a70fe9921e91e1b551b1b0e51e1b3e51b1b5e574a4ad0e4a1e3b224222efa3b6e51b5a5a6e232323b3bd3bd40e71fed3b53b3bdddd5a1b5add1e1b23b3bfafa9290e42350e3d553e242d4e51b5a5a4e24232230e52e3d2e5338e21e1bacac51b1b20e1b2ecf5a5a0e1b1eac55990e50e5a9921efa222efa22efa5e55a5a4e21efadd2efa3355990e51efa1b1b0e5a23e5a1e1b222e1b20e1b5e5acac3e27222a7f2e20e7a0e40e90e47a7a2efa993e49977997429220e3d2e998fe330e2992d1e22bff0e25e7a229227a334a940e34a4a0e30e5a994a78e4a9551efa7a7a0e1b5efa1e7a1e91e4a95a0e91efa7a7a1efa1e7a1e91e4d9d992b3f92d1efa0e94e5a91e3b551e20e3b1e4acfafa2e23b8e2dd3b3bdd2d9f3b3b2d7fdd3b3b14fe2cef273f41ccf,0x9e203e2334f1ffe21ffe1ffe22332f2e231e21e1ffe40e5d558a8a008e2309fe09fe33433308f1eea0e3030332a32ad1ffe309fe1330309fe933009fe3220e32e1ffed1ffe21ffe1ffe1eea33433307f2e3d30e6b0332a221ffe330f4c4c0b0b990b0e2b5540e3308f0e31e1ffe0e17fe0e30332a317fe22fe22fe17fe17fe317fe17fe0e24fe9953323240e532bef2e53323ae22a002324301fdeaea1e31e6bd00e32e299011032d42fafd6b2eaea0e32f5f554e2d2e0b6b4e21a2f1f4b4b6b6b31e27a7a30e0b0eea942e30e2327f8e29224909a0632bf1309feea32242dbfd906221ffe32af1ea349099d31991ea31e27a7ad0559755ae22b1f22009fe09fe0e232d5342c9fd6b2eaea1e3d01e26b6bd1e22e3b3efa1bfa50e3b2e51bfafa21e468fe68fe7a1efa2e23b06eeec3d3d333e3bdfa33d1b1b303f0e3bfafa331bd33d0e3b2fef3b0e414fe14fe1bfafa1bd332e414fe332efa3b41c9f421e3b1eec3330ef33308f0e33b33312f33307f0e3d35a33d30eacfa331bd3323b2fdfec33ec9332ec3342e3b3efa1bfa50e3b2fcf3b2e51bfafa51e4542f0f1efa2e4a3b315f3b530ef5d551bfafa6e4a1e3b315f3b4e51bfa8e4a92e50e1b5a5a6e4a315f3b3bd33308f333e3bdfa99d1b2efa331b499d1e3bd33d1bfafa1b0e92e49332efa9494551e32e3bd3b542e3d95a99d91bfa991b4992441efe1efe5e90eec,0x2cfe2cdf2cfe2c3f49a009a0e01caf1cff222cfe369fd6b935cf35bf22009fe340f32af09fe2cfe2ccf055d365f362f3b994499459d367f6b299122d2c9f41e05ad0e035af1e5a1cef1e01133ff329f11e5a2c8f5a2c2f1e5a1cef9e0d5ad0360f35ef0359f07cfe2c7f00e9ad9a6b9a9a6b6b3e9a6b6b52fe52fe9a9a274f01cdf01e9a1e6b1e52fe2c6f52fe2c1f8a1e9a008b1cdfd52fed09a35ff35df0358f9a52fe2c5f000bef2c4f02e2d0bdf9dd001e7a0bcf97a7add2e00e92e0d42d1f06b007a7a20e7a32bfd790bbfd6b09fe05922dd1e02e29a4e20eea0e36b04fe04fe357f02e32e04fe353f04fe3440e334ef338a8a002a4c32b31eea04fe04fe40e334cf0e30e04fe0e32a002a41fe0e92a000c0c34afdd6bcc4348f0dfe1a347f4b0e04fe0e309fe0e240e5d550e8a20e04e22e04fed1e09fed04fe334d434cfd3404fe04fe09fe09fe02a02ad04fe0ecc220e04fe909920eea3022328fd345f343f0eecdecec3d5d353eecdacd1eac55335d2d6e5ac2d29292e22e9293e2eaea0e3d2d0e20e30feac2344f2342f1e21ad2a0e2eaea1e3d327f1e2d5502297fe0e2eaea4e397fe22022d304fe340fea30033ef433cf339f337f123d53d6b124433af338f0d49099009fe09fe0e209fe328fd2c0f2d590e20e7a3e4ad2d2e20e30fe2eecac22b2f3e2d590e20e7a4e4ad22327f1e22bff1e502e2d590e291e5,0xfa20e41e21e4a1efa2e21e3b1e23b2e20e41bfafa2e21e6220e60e22e01e3b0e20e7a3e4a0e3b2e20e42e3b1bfafa2e21e622660e25e60e20e01e20e04fe0e3381f1e04fe0e340e3d338a8a002a21e04fe99009fe339ffea338ff388f2244d22309fe36df4391fea309a38ef387f09fe09fe36ef36df1d0e2cfed2e2cfe396f2cfe2cfed09a0d9a38df09a9a02a386f9a9a1e2cfedddd0e00eda1e2cfe9a009ad0d0dada378f1e42e0da001caf00220e09fe00d0e09fe36df09fe09fe2cfed2cfe395f1e2cfe390f09fe2cfe2cfed9add9a38cf2a2a385f2a09a09a221109fe37bf379f09fe9909fe0376f0e00e42cbfd3b99d391f3d3d3b3bd3bddd38bf38affa1bfa384f383f1b380f3b443b3b37ef0e3b9499440e91ad5308fd350bfe0bfe3e09fed0bfe09fe441389f16a16a382f6a37ff0bfe4410e237af09fe90e13fe9944359f0d1d100d0d1e7cfedd7cfe7cfe007cfed1e037df6e09a9a4e0358f9ad6ad6a9a9ad9ad1e52fedd52fe52fe9a9a52fed002e9a009a9a37cf1e9a8b8b9a9a377f9a9a00d335f0befd0befd00e9a1e01e9a0e022005d22dd1eda3e02e29a5e23d53d188000e20210e2d5316a22d4909a08b0602eda7a7a497a7a0e0d99000e91e0991e032620e7a3d43406ad338f9009feeaea3490990e04fe0b0b2cfed2cfe36afdd366f9a364f363f9adadaddda361f2cfe2cfe275f01cff0dddd0e01e,0x2daa90e7a1e299375f1e22eff3ae21e07a7a001e7a2eef9900661e061a2edf0025a5a2ecf2201e0bfe42e209fe21a0e53acf3e56a6a112e22e1ffe1eea334553acf3e53323ae28e3b55d5d552efa33553350e3b6e51bfa]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1717 [0x818102360870918104367181038436720d1810243608d81810243608181024369a081816902436081892d10243608eb180243671802436b8718102436b808181a2d0243608c6d1024367c6d181024360810243600d71810243600d084dd18102436081810253608080918104537091810453608181038453718103845360820d1810245308eb180245360818024536b808181a2d0245308f5d18102537fad180253297180253299cd718162e02537cce1025329710253298a7f81810253718102530871810228367a4d180252837180252802d37181e8d025371ee1025283710252880d373a18102467181025283fc0818101ed2453081837e102453087b181024530818102476718102457608181025283708a918104537a91810453708181058453718105845370888181024360888181025329088818102283718102453f908181024539a081810247936081810257932908181024a528308d7d181024530818152e0245308e2d18025283718024504e37180a2e2453718392f024537b5e18024537180252832b73dd180245378818024532b081802457932b085c180243675c1802532975c18024537081802453b7d71806ad245371871e0245371c180245371802453b87180249836718025983297180245983fc081802459837085a1824598375a18024537181a24598378818024983718024a4598308181024983608,0x11a024a45308881024a49830867d024598371c102452b75a1024532b0811a024532b088810249832b088895d1022837162f10245371023f2f45378895d02498378810245be371add02528377ee102453710245b33f37add02459837103ed25283765e102453710245143f372bd1022836881025b283710243e45371026f2f45372bd10247937881025b479308bab0d102537b0d1025283788b0d124537b0d1245793727db0d12453727db0d10245308b0d124c0d5373ee1024537102457be373fe1024537102483e537b0d102483e5308b0d183d0245308ba151d02537151d025283788151d24537151d245793727d151d24537151d24c0d53755e102453710245c33f37cfe10245371024d13f53791d51d02453751d024a853759151d045375c51d0245375a025b45983081a025b459830888025b4983751d024598372bd102498375a1025b4530811a025b45308881025b498308b0d10245983]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1639) (nx := stop_x_6) (dH stop_P 943 2571 [0xdd2f7fd2d5f8a1e9a0066d06600c2f6f03cff3b2f13137bfca3003cef0337f4c4c0b0b3cff3b1f20fe3130922fe22fe17fe17fe5d5223c8f551e21237af2ca0e52f5f558a8a113e23cdf7e50dd0a0a3b0f0112132ef23fe2f4f09a661abfea3220e6379f4cca3660ffe322fe3ccf21a2f1f4b22d3aff1eaea34b4b6b6b0e5a2d4f22661e0bfe1e4a10e21e5a1e95e21e19fe0019fe19fe2e79e21e01e622660e20e61e22e01e622660e22e63e21e03e7a2e07a7a1e40e7a22990bfe0bfe7a7a0bfe0bfe0e40a993c8f7a10e9112e91eba1e00a0a00e0a42d3f3e0d1e0ad40e6d2fed03b2fd0e0a0e65cfe244d0e0d0e03c5f11035cf42d2f3e019fe0e03c4f1e4663c3f04417fe17fe0e42d1f1e13e499663c2f0d06b0066003e7ad07a1e47a7a04e7a1e01e622661e53e23e02d7d0e20a7e52e0223bef19fe219fe19fed245e21e092e2993e20019fe19fe9919fe19fed7a2e9d96993b2f7a17e91e0220019fe19fed19fe219fe19fe0e0c5fd419fe19fe0c5f0c5fdd6b6b2219fe3b7f3b5f663b3f1d32bf119fe35bf0e0b610c5f2d0f1e0779919fe19fed40e17fe19fe19fe0096993b1f17fe9910e9110e91e05a166d2d0c4fd6b00dfe0dfe622d0eaa90c3f2eaa9be21e60e0a3e261e20e6771e2d50e2158f0e27a7ad0eaa90e0c2f55ce2d5d551e26a3e2110e2d778e55ad264b4b02243aef339f0e0130376f133caca3,0x9341f1d2e1f33e43b9f17fe0e41d5f2e40e17fe881180e41d5f0e14fe4e4dd2e490e4940e90e7b1e458fe1e0dd0e066990e72e49491e40e9445e91e02e490e494994e4d932cf90c7b7b9443b1e94433443b991efe1efe1e388002a41e940fe40fe90e44e30e4090992a92a4993e4996e4553f3f0bfe0e50bfe0bfe0e54550e0bfe1e588110e502fe595e51a55d2e5440bfe0bfe993cff17fe990bfe0bfe17fe17fe277f0e9d0e9308f0e91e0bfe0e17fe8811940e9221e14fed0bfe50bfe0bfedd6b6b220bfe3d9fdd0bfe0bfe3eef3ebf276f4bbfe413311e0bfe390f0bfe369f1caca3eaf3307f32dbf8a8a116a442bbbfe592d3e51a0e50e1a0e2d995dfe3e2d959955d2e77a7a4e51a4e90e1a772d0e590e290e22e9d2368f1e28a8a1a1a0e2ec1e953231e512d2ec552efe226a112e215313531e5330fe2e53355338e55e9f0fed09a0df0fef0fe00a7fe01dd11ef0fe303ff0fe2d9f44e0a7fe01e9a00e9a2e081121a301f61a300f4b1a2d8f2a3daf3b8f1eaea30e0a0020b0bc4feddd3d7f9a3d6f3d0f9add1e0dd66c4fec4fe60601dd10e01ec4fe2fefc4fe2d7f0c0c002a0e06622c4fe3d9f6b3c5f3b7f01357f330f01fe01fe2fdf0d2d3d8f6b0a0a401fe2faf41e05ad0e03b6f1e5a61e011356f32ff11e5a2f9f5a2d6f0e5a663e0d6607b2f8f00e9ad9a6b9a9a6b6b1e9a6b6bdd9a9a60601e9a0e6b0e8a,0xf41df9a9a6bfe6bfe9a9a27bf01d9f011416f340df3409f11e9a3a6f9a372f01e6bfe323f32e8f8a1e9a008b1d9f3e0f663a5f3c322f244d0413f1bdfd419f1313a4fea33cef9a0040ef1003209a661c0f13a3fea3d3dff00b4d418f27af0404f140bf13a2fcb321f03010e4d405fd19fe140af03a1f4320f1308fe1244d0e0d0e03def110371f42e7f1e019fe03c4f3e466d0e03befd19fe7a7a2e39fed419fe19fedddd3e6f19fedd66ddd19fe3ddf11413f611414f408f119fe370f39fe2e6f1e02409ad40ff0e013311303a0f43d244dd0d411f1136ff83fe2e5f3220eea0e33e5f04fe04fe3dcf33353f04fe340e3d330e0c30e033cc3205f3d304fe36efea333ef4d9a0dd133334f31ffe09fe09fe3433325f2e31ffe1ffe030332a32a33d3d3e4f1ffe13303d1ffe3dbf08fe330d3242eaf09ad06d13407f1ffe36dfea31d136cf0ccf2e4f00b4ddd355417fe402f401f400f93c7f3bdfd31331139ef13311e082fe82fe0082fe82fe1e5a8cfe2e01e82fe1e5a31ff32e3f1e5a8cfe9e082fe5adc5fe3f2f03fef03bcf1331139df1331a1a32e9a6b6b3e9a6b6b6bfe6bfe9a9a278f0e5fe01e9a39cf9a36bf01e6b333f332df11e6bfe31ef32e2f1a1e9a008be5fe6b6bfed6bfe3f1f03fff3fdf3c6f3bbf1331139bf1338a8a363c31df44909177f24d43f0f0d117a7a19fe2207a39fe939fe3effddd0e14493baf,0x443f0a0a2e10e5a0e07fe3e1d0e1a437f0e10e0a1e1a1e7a2e60e13e1a9905e0a2e7b0e91e7b1a1a663e5a61a0e60a0a0e60e0aae5a0e66e10e37e1a00e07fe2e11eea4e3d4e1a4e0a4b4b0e07fe30e60e30e64e37e5a3e7b2e1a1e39e1a7e94660e90663e10e24e13e4b8e143bf5e2117e51e152e155442f2e23e13e5441f223e4b6e1555e23e1d55112e22e143af20e4a112e53e11e21e120e1553e14e20e1221e51e7b227b7b2e50e7b1e243ef997b7b2e57e5a1e7b557b7b0e52e7b4e50e7b50e9440f1e93e1d22e4a0e14e54b4b0e05e22e1330e16e1a8e21e7b3e20e7b4e52a28e5a2e7b3e51e31e1aae4a1e0221e01e2d0e5003e57e0d24e5a1e7b557b7b5502e7b5599d2e5005e4a3e1a1e3a223a3a1e51e3a223e4a4e07e11e50e4b1e26e14e5a0cff2943df17794b4b220cef2943cf01e4b01e11a1a22111e2dd1143af126a0e1000e1a0a116a4e100e155d553e122d3e50e4b5e23e10e01e30e6a439f30e1994e02e4a1e6ad294490e4b226a6a07fe1e4b099437f220d205a99d21e07fe34b4b443f3fd0bfe17fe17fedd42df42cf3e7f0bfe42af429f0bfe3e3fdd425f421f0bfe0bfe27cf41dbf4ddd3325f32eafd13311e0bfe3a8f0bfe374f881184429fe1dbf82fe82fec5fed0e03e2f041ef00c5fec5fe00bcfe013311e03a7f0373f01ec5fe324f32e9f1a0e0bcfe9a8e06b6b6bfed9a9a03e9a3e1f424,0x6b447f2106a5e00e5a3e1a66d114e7a0e1220e7a1e41e22e0990e06e2990110e495cfe5cfe9900e5cfe90fcfc20e0111a1a111a1a6a6a2e13e1a3e20e144e21e12e22e18e1a6e27e18e1a224e11e51e21e11a1a220e6a220e104e4a0e10e33e20e10e22e1a1e21e10e53e12e59e1555e26e10e24e1a4e22e1330e18e1a8e21e100e12e72e22e6b7e142e12e1a446f224e1220e17e23e1d22e4a0e10e24e1a6e24e60e16e1a6e201ee11e1a5e15e1a95a95a1101ee1a441f8e11e1a111e1a444f10a11442f126a0e11a1a6a6a116a6a1177445f10a11441f126a6e1d1a1a1e15e1a2e17e0a438f4b4b07fe07fe6e16e52e13e20e11e51e21e11e1a1e7a3e1220e36200a23e13e5a5e17e5a115e1a1e11a0e199444f0a0a1e1991e15e1a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1639 [0x5371024535fd717c2f0245371036d2453731d10453b8710ec453b87c91024537c9102453b80813b02453713b02453b8081c10245b8731d10459837c910245983081c1024661c102498671029836087091049836710384983671690249837dce10253297102532990d7f5d1029836e72f102459830810245433f3710245633f37d9d1024537d9d10245370810245ead3710245ead37087b102498377b1024983708102498767a910459837a9104598370810584598370839024598373902459837089c02459837085a10243675a102532975a102453fc08aa5a1245375a1245377c7d10245371024532fd710296d5365a10296d5375a10223e453085a102453b8085a10249836085a102598329085a102450fd3085a1245983708102459832fd0810296d59837bc5a1245371024598312d0810230d5983711a02436711a025329711a02453fc08aa11a2453711a24537711a024537083de1024537102453cc711a02453cc0811a02bf2f4530811a02453b80811a02498360811a025983290811a02450fd30811a24598370811a245f1d3710245983cc081c881024378810243b8788102983297881024983fc08881024983708885a1249837885a1024378811a249837d8102498371024983f97881024983f908881021cd4983088838d02498378860d0249837102d9e4537102459be375ee1024537102af2f4537d7d10249837,0x10245d33f37d72f102453715c2f02453788102404e37100cd5283688100cd4537100cd457937182e02528378ee102453710245e33f37102fae536182e02fae53710a2e25283700e102453710245043f3714c2f02453710cc2f24537c91024532b0813b024532b082ee10252837102528390d73dd102528371024dad3610245dad371028ae5361023cd532b7188e025283710245f33f3788102432bb808881022832b710245334e7fce10245378810247932b08da024532b7da02457932b085ad02457932b085c102360875c103843676ee10245375c10247675c10584537085c390245375c3902453708102456cd37102456cd37081024b7d66154d024367154d0253297154d024537082de1024537102453d2d7154d02453d2d0810278d536154d0278d537106ad24367106ad2532974de1024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1639) (nx := stop_x_6) (dH stop_P 1096 2714 [0x394322fe22fe022fe22fe439f94b5a5a990e3d0d1f990dfe0dfe0ecc1e2443d6232230eaa2e342eaa33be290e2eaea30e294e246bf1e246af1e9451f2230660e7a0eea3dd343f323221eea1e31e98fe0e2332d1e2342f8e291e2ddccccdd4b4b33cccc465fcc461f3310011ecc45ffcc458f44338a8a002a33339f1dcf1c1c4c4c5522fe22fecccc33cccc3343341ecc0e22fe88002a1e936fe36fe22fe22fe2a0021ecc220222e00dfe4e503e21e0dfedcc0dfe33cccc0dfe0dfedd04fed1e09900dd4b204fe1ecc22cc5e58a8a006e20202ccccdccd3434dcc5ccccdd0d02a02ad2a0e04fe0e21010e2d5d4b20dfe20222a22dd4b0e3607a7a0224a4a453f0e311450f63b3f4c4cd0e3601922fe22fe07fe0e3d0d0f69027a7a1eea0e3d1e3d8e29226600e202daad088033fe33fe22112233fe33fe3eaa1e31e203e20eea1e36331e13b2f167f01e333fe33fe1e11fe004a4a3333fe336331e13b1fd8fe4433fe33fe01e31100e3066d6a6d2d7fe1202eaea30e243df4e2449f3e21e6223e6d31e26a6a0e20e0a2b0e2eaea34eaa43cf0e2448f3e20e33fe0e33e21e1229b200ae4a2200a06033fe33fe4433fe33fedd1e2d66d001e13b0ff9fe2330e0a0e104a33e2115e24a2e3110e20a0a4e4a1e00e5a2e16eaa5e04e27e1227e02e5a4e1a5e22e0229e16e5a1e4b0e96e16eaa3e01e29e01e1a661e13aff4e03e4a0e3,0x21e07fe34b4b3e60e20221e64aaaad3eaa2a0ae22e61eea1e31e2662e205e20e04fe0e30e04fe0e340e3d338a8a004b4b30e01e9493f48ef48af24d6ecc2e2cccc4eaa2a06e23492f48df489fcccc0e33fe1e36331e13b8fa1fe33fe33fe00e33e4a0e36648cf488f6486f482fd9fe220220e9b00fbfbdedfe626d20d6fd0e0d6f4dd48bf6a6a487f6a02a0882120047bf46ef6357f6465f453f461f1e1485f481f1e13b7f0fafe78fe8e02e5a1e1a6356f6460f44ef1e10e03b6f4e0d66dd1d0d5f6464f484f006ad66dd6ad0d4f06463f483f480f16bf1e19fe0019fe19fe1e0d3f0e947af969944df7a17e7a0e00e966d7ad0d3fdd600dfe0dfe66d2d40d69022dd66dd07fe07fe32e647bf663663aef66160e00e6edfe2e64466476f368a8a000e6062e1caaaa36fe36fe6630e631e69664466474f33e636fe36fe0e0688000e6062e36fe2a00244473f11e6223e60e01e62e2333e23e0ad60a30e61e0ad696609e60e00e622d6266222e60e200221a1a0eaadaaaa0e8a20e03e2112e20e31fe0601e6464474f630e631fe31fe02a06d7e6010e60e9cd366daad363e9c649fed1e49feaaaa33aa2e644cf0e9c0a0a33262626292e22e92923b4f0e2168f21e60e20e0a1eaa223e61e9c257f0e20e34fe49fe2472f0e2168f222e9c5a5ad2a007fe07fedd07fe0e3cc14435cfe5cfe1eaa246ef333b5f102cccc434c4cd0e,0xe09fed009fe1e44b1fd1e409fe09fe2e02ad3e0228e0d44aef06b02444adf0eecd344d5d343eec0efa1eac5533542d6e5ac5a5a203ee72d5d1e242d2e20e4ac5a5a9e244d0e0d0663310e0bffe662e41e02e63e061e04424fe24fe7e41e24fe1e031e63e065e02e22e01e22e4a9e0223e0ad00a3e40a0a2e02a600e61e00e7a1e01e04fe224e04fe2e2440e5d558a8a006e249cf6266220e62e200e0a338a8a002665e201e231e02e300d1e34a4f334a1f33e7a0880e0380e7a2e388d1e30e04a3f334a0f31e7a8899173f1e60a0a62e0a333bff692e60e0a000a0a0e1a66d368a8a000e6060e166ddd0e3921443011ecc22cccc1e50ecc5e58a8a006e2ddd0e3600e7a0e0d4e32e7a1122000e27e02e5a1e3470f33455f35e7a4e0d0e390ecc22443011d449bf3349af0e1499f11338833243328000e83311e4000e1003bef0e2a2fe1e0fbfb2eaa88002a22edfe2d3e29e30332e23e1222e80e25eca4e32e1d131e16e8311491f47ef33468f1e33e13bdfdafe16e0d030e05a2eea3e311490f47df33467f331e13bcf0be10e02e1d130e10d7f2eea2e36e1331148ff47cf33466f333e13bbffbfe1e14a4a0e13e4a0e6a2e242e4a2e13e2440e31e4339afe0e4994331afe1afe33e488003d662e9342fe42fe33e40e30e4030332a32a633d34364fe31e4993e43e13381e446ff33454f81180e42e80e1443b9f0eee45a0e39,0x22e61eea1e31e2666e201e21e01e22e03e21e4d0e501ee00a0a1e01e0a1e41e02e0a1e00e7a1e00e90110e49019901109901e40e11fe3311fe0e4991e40e31afe1afe2eba20a0a2e4aaaa4412fe12fe40e7a1e1afe131336a36a0a332311fe32e7a4afe99a3fe4e41e0a4e41a1a444ccf341a1a0e0a4cdf32eba0a0a0e41101ee4d44de01e0a1e403ee03cbf2e0de44ccf33e4d0e34e06e0a4e00e0ace4d44de01e0a1e403ee03caf2e0220e7a0e40e90e47a7a2efa995e4996e4220e45e51eba6e2ce41e50e0ce210e02235352c2c16a16a0a20a211fe11fe0e122c2c113c8f7efe0a20a22c2c1e11fe222e0ad1e9d90a0a0992a1e0a990a0a1e08fe1e209fe1e2440e5d558a8a005e264c8f0223308fe08fe3308fe08fe7a7a664c8f7a0e08fe0e62e91e066d106694eca1e34c7f1e13114c6f0e32eba3c7f41e32e12e44bdf4eba4bbf44acf0e41e1d336e1304c5f1000e13c6f02e12e04bcf03e31e14baf04abf4e00e24e01e22e4a9e0114d0d06a6a4c4f05e14c3f0e03c5f1e010fbfb4c0f00bffe62e42e04b9f660e0d04c2f004bef662e03e7a5e01e91e0ad0d00664e02e7a3e4d7a40e7a00ee0d4d0d15e4d445e0d7e0883310e0bffe3e40e08802ee03c4f2e0244d0e0d0e04b9f13311e04b7f04b4f2e44b3f44aff4be04417fe17fe00331e44b1f44aef2e41e17febe0d06b444b0f1e0222e02e21e4d0e57e0223,0x3e08fe1e208fe08fe2455d3e52a08e21e60e25e60e200221a1a0eaadaaaa8a8a002e2110e21ecc1e22ecc6e58a8a004e20e33fe0e33e2112233fe33fe006e4a7e10e1a03ee12e1a4d4f5e103ee73e1d1a1a3e20e10e24e1a4e23e120e18e1a8e21e0bfe440bfe0bfe221e0bfe1a0e54d1f3e56a6a116e20e04fe0e30e04fe0e240e5d558a8a004e22e1ffe1eea334554d1f3e53323ae28e3b55d5d552efa33553350e3b6e51b5a5a203ee71e3b222e3b2e20e41b5a5a6e21e13fe440e13fe5533224d0f0e210e0a11223e0a1e74e2eaea0e3d22e4a0e0a20a3e38a8a006e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1679 [0x42d1024a85308d842d102437a4e10245371024403f53712b2f0245377b102439a7f9d102453710245382d7a8d104539a71019d4539a72c10245372c1024539a087dd1024539a0842d102459a7a8d104579372c102457930842d10246642d102479671027936087091047936710384793671690247937a4e10253297102532982d7992f102457930842d10245777b10247937102479767a91045793739102457930842d8810243788102439a788102793297881024793fc08d8102479371024793f97da102436794dda102537da10253297da102453fc08da10245370891dda024537da024a853710245374d7da10245374d08da22e1025375fe102453710271d536102471d537da10271d537da102e9e45308da1024539a08da102479360888da102437da10257932908da10245abe3081024579374d0810271d5793745eda0245371024ae579375ad1024539a085ad10247936085ad102579329085ad0245f1d3710245793953f08afe10245371024b13f53791d83d02453783d024a853788f2d1022837ba1025cd368810245cd371d8d0252837591d8d04537d7d1022836881024a2837d7d10247937da1024a4530867d102528378867d1024530867d10245793086bd104536efe10245371024d3e5371048d4a453791d048d24537048d24a8537e2d102528d5d308102528443f37e2d88102283710e1024537e2dda024537,0xaa881022837881024767881022837788a9104537883910245308d81022836d810242837d81024577d810244cd37b1d102453710243ae537d81066d4537d81076d453716c024537d88810228378810244cd37881076d453710243f99a71024f966102283f96aa10245f974ad10245374ad102453f90832e102453f908881024f96788102283f97884ad10245308d810245f9735e881022837881021cd28378847e102453088838d102436088838d1025329088838d1022837881024538ce0888102513f537bc881022837bc102453f908bc1021cd45308bc38d0245378810245312d088810230d537160d02436794d160d02537160d0253297f7d160d0245308160d02453fc089fd10245377fe10245371024813f53788160d024360888160d0253290888160d0228371bd8810228371bd102453f9081bd60d024537881024531ce088810a9e4537]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1639) (nx := stop_x_6) (dH stop_P 1239 2442 [0x5d35ececd2eecdacd1eac55335d2d224e5f0eec2e5ac24e0f29292e22e9292e2533531e5ecec0e3535e53355338e55e92d59d552e293e5d2d2e2455ac24ebf4e21ad2a22dd6b660ea30e2660ca354e7f24c8f2e54e6f224e5f53e2d3e2d660ffe304e1f4b1a30010e2d5316a323223d0e52e32f3f2e5338e21e61e21e6a8fe1e24e4f50e24e3f222e61eea1e31e2664e2d1e201e204b6608fe22660b6690e61eea336e0ad1e20e08fe0e21e0c2e8a0e90e0c4e39e5a3e0c2e8a1e36e5a991e00e8a0e95e0d8a2e5a66990e0c0e7a0c0c7a7a2e5a991e8a1e93e5a3e1556a6a2e13e1a3e20e17e505ee105ee5a09ee7b0e10e33e20e13e50e6a2e21e190e10e22e18e1a0e21e00fe1e21e02e23e02e8b01ee11e1a5e15e1a3ccf0a0a5a117e1a6e6a8e11e1a1e11a1a1e0a6a6a4dff1126a0e14e8a0e11e32e6a4e1f0e66e6ad21ad0e4b0e21e11a1a4dff0e13e1a0a0a1e18e1a1e4b0e9d447f0a0a4b4b6b6b6600e6b9e2a3e6a0e66e50e01e26e4a1e2a0e6a55dd0e8a0e0dd01e0c5e20e0c4e39e5a3e0c2e8a1e31e5aae4a1e0221e02a2a1e0220e5a2e21e022000e90e40e24e0d21e5a2e20e0c0e7a0c0c0e7a5e0c1e91e5a6e4ad2533228a8a1a2e12fe0e312fe12fe4e5a33aaaa330e235eaa9972c2caaaa1220e1222c2c1eaafc253326a6a224d4f1ae2d4ad2e0a291e21e4a8a8a006e21e08fe1e200e21e0991e33e2,0x5513f33512f0e1511f11330e83312e56118833253328112e20edcebeb2e588110e80edc3e29e3266884e21e11e6a4eca1e32c2c332e1d131e16e81e31e150ff11508f334110e32e1d133e14e30e150ef11507f3309e10e32e1d130e10dbf2eea2e36e10e30e150df1131506f3303e121e63e56a6a11dc7e255330e0ffe336efe1e905fe05fe1e388000c0c112e933d60e0ffe0e30e10fe060662a62a3e63e96600e6b9e0a1122008e22e6330e64eaf667e9b220e9b5b5b22eeb3e9b0dafd0daf664dd66a6a66a0662a66123e1504f6606a4fe4e60e11e1a5e0a503f6601e16621155313e650bf60e21e31e22edc2234e6d600e30e0a5532e64e7f0e62e100e60e33e20a0a05e22e9bd3e6d4e64e8f622dd08fe08fedd6b6b2208fe504f3308fe08fe336603300e08fe0e44faf34f7f34eff8a8a000cfe0cfe0e0b6608fe08fe5508fe08fe1e50e08fe1e588002e56690e53ef1fed2e517fe17fe08fe08fe4e7f17fe3308fe08fe336640e94f5f0e91e08fe0e17fe880090e22fe0e92a000c0c4f2f4eaf2dd6b66011444f0f0dfe0dfe23533e240e50e1a0e2d22d0e32e253f1fe30e51e34e544e92e5a221e09fe08fe08fe34d44f5fd3408fe08fe09fe09fe0d02a02ad2ad08fe10104e6f09fe08fe08fe669959d6b2990224f9f4ecf2d0e292e591e542d1e28a8a1a1a4e2ec5523531e202d1e2ecec552a004e20eecdecec3d,0x14e1a6a5e23e11e1a111e1a3e0a532f1126a0e11a1a1e0a1e6ad0a0a4b4b6b6b530f1eaea30e0a02b530f320fe310e39dd0a0e21252ff2caca2295fe328a8a115e20a440a7e2eaea3d02900a0a234a0e395fe333e20e0a20a4e30a004e251e352ef54e21252df2ca0e52f5f558a8a1124c4e23d032ef23fe52bf0dfe1a52af4b22539e251cf0e20eea3d0011e2eaea0e32f5f553e2d2d4e5ac2d6e2dd525f524fdd00fe00fe0a0a03300522f4cbf44338a8a002a1c1c2b2b337ffcfe3302fed04a4caf00e02fe88000e4a1e02fe1e596e02fe4a4a0e24fed2e9521f900e24fe88002a36fe36fe0e24fe99b6fe332a02d4a9299090022d4ad5e291e21e4a0e8a20e08e234a35e202d005e32a006e20a334a302e02fe0e30e4a33ae4a51ef2e0a0351ef133033dd02fe02fe120a25338a8a117e20a0a6e251e351df444b4e21251bf2e56a6a2251af1220b3e203d04feaefe81537e2d0e20eead04fe04fe10e23e1d553e20e10e24e1a4e2344330e21e61e31e250bf60e22e11e0ffe5e2ea4e52a006e22e61e53e0ffe2e5666e53e91e6222e62e2003e9002e201e61e26634e6518f60e11e631ee05fe660e0a2e3113e0a517f6600e8660e0a2e31e80e11e6516f66515f1e08fe7a7a50cf7a08fe08fe1e3660e08fe1e7a440e9d998a8a004b4b110e9ddd660ea30d6697e0a01e62e11eea2e35e0a4e9f6601e150cf660115531d,0xe2c2e5111e253df2c2e50a1e58a8a115e24edc110dcfddd0a6a6a0a6a2e10a0a17df5b5b61e10dcf0dcf0a0c0c002a0e0a357f0a02230a0a52c2c54cf0a10a0a6a0a6a1e0a2c2c01fe01fe1154bf0a0a20a17cf0e1eefe2c0e0a1e01fe3e1d1a1a2e0a44ef2e10e61e1a0e0a356f0a01e1d44df2eaea31e0a0022e2c3e13350e2ceefe2c2e581121e2c53328112e29b533f2c70e55c5c549f82548f10e82e21bee5c1e0ad553e0a111e2114e21e64e566203e22dee5c3e8d24e4a84e5114e23e1d24e4a14e5885e2205f4a90e7a292e22e9003e20e7a3e4a2c2c1e50e2c533f2c3e58114e20a2e56a6a22547f12885e21e66e51e624edc3e1d553e20e10e24e1a4e20e150bf6633d8e6d611330e1d3d0e30a0aead0e1d112a0a0a881330e8331e19b9b0e0a33ea0a118833153bf0a0a537fea33ea81183cef0a0a17bf533f2c2cd1a0a0a01fe01fe2e2c110a0a82e1811e81e2c53df1e2c0a23fe0a01fe0a11853af0a0a536f1e2c01fedd01fe81183cdf0a0a17af1e0ad553e0a111e2116e21e04fe7a7a4e04fe2e7a440e9d998a8a004b4b90e01e97add0a0a01d23fed0dfe10dd0a0a91d3e31e80a0a0e30e12e30a1130e0a30a1e30a0a52c2c10a0a6a3e0a01fe01fe534f0a0a20e1533f2c22c2c23fe23fe0a23fe0a1180e0a52ef0a51dfd2eaea320e0a00121e0ad24e4a114e210e311556a6a4e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1582 [0x4e77d024537142e0245372c1024537081024cb76710276086091047661038476620d12476620d1024767d810247671692476616902476792d1024767eb1024767102476b87d7e10247677b10247671024769a7102576087091045767103845767d8102457608169024577eb1024576081024576b808e5d10252837e5d1025283708102528382d77b10228367b102283771022876685d1025283708a4d102528370810252802d3708a910528367ba9104537a9104539a7a9104766a91045767a91052837710584657b1058453710584539a7105847661058457671058528377aa10252877aaa9104577aa10584577102454cd7739102528371024589d37102bb53639102bb5377b3910245308391024539a0839102476739102457608391025283708a939104537a939104537083910584537391058453708aa39102457081024589d3708102bb537739102bb5370834d102476734d1058453734d390245371024fed37710286d5377102476b67a9104536b710584536b77b9c102453089c1024539a089c10247679c1024576089c10252837089c105845379c10584537089c024536b7102457cd37088810236087880910436788103843678820d1024378892d10243788102329087b1d102532971025329163f7f88810236881023086881022830878810228fbe37a4d881022837881022802d378810228d5d3788102283fc7,0xeb102283671022836b8785d1025308785d102283671025283c3d785d1025283c3d0885d10214e2837118e025283707d102528371025d5d308710228d5d367eee10228d5d3785d1025d5d37a1e10252837a4d10253087a4d10228367a4d1025d5d37102528343d71cdd0252837100ed25283744d10252837102502d30871022802d3675bd102528371f8d025283785d102502d373a1026086d83a1024673a102469a73a10246b87105d2f24537492f1024537572f10245374a2f1024537aa10252802d308b1d10252837102528bbe37d8aa1022837952f102453710245bbe37892f1024537aa1024533f37aa102613f53784dc7e024537aa1023cd537ba177d02537177d0252837ffd10245376fe10245371024713f537b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1639) (nx := stop_x_6) (dH stop_P 1360 3978 [0xd668a660a0a0e00e68b8b669a6618df60572f482f130a0a7a7a1000cfe667a2d4d0d00570f56df0dd2e0d0663e46010184f0da1e42e0da0e062e0224571f56ff0481f0a0a056bf0e0d2d5a56ef0e0a94400d0d0e7cd2e0480f7c7c0cfe0cfe660e011056af2e7c0e0cfe1e9a0e0d00e69a00220a0a3e43e0ad6066311232d40d1cc4eca33569f1e1568f1e13311331e154ff13311e31e2c1e33e1543f134e143528f41e1d331e131154ef134e12e32e1542f12e30e1a03527f05e1d337e131154df130e12e32e1541f13e33e103526f05e1d32e6dd2e19b0a0a1e1331e1d316630e14411000e10a4eca331338363320fe3320fed320fe3320fe20fe5e32e20fe111eea0e20fe2e923fe23fe0e32a2a30e033cb2e935c5c30e20fe3e320fe20fe0330c0c0e37fe320fe3e94e2c881150e2c88118527ff1def52e2c88111e8531f551ff52c06eecad133d2e8dd33dd0e2c88118d33d0e2c881183cff27ef1ddf17efdb0e320fe20fe2e2c88111e8530f351ef351e2c2ecad31336a36a1338d30a33d32caca330ecad332ca33cadb1e30e20fe2c2cca1e32eca3e18e8a113e8a112118a1e34e8aca3caca0e3220e1a0e253ff442e212d0e36a112d0e2d2e230fe0e2d0e21d31ca0e31336ad30a33d32332eca33caca1a1a55353ef71e341e32eca1535530e5338a8a1e5ca0e53322550a75e5110e1a7e81121a1a81188110e81e1a,0x2e7a6a6a119440e11e92e1ffe1eea334335bcf331e7a332a37a7a33034e7a9e3b3d3d332efa337afa331b1e3b7a337a433d1bfafa1b1e41e7a0e92efa94941e3b7a7a3b7a7a0e9281f0e90e3b2e7a0e41bfafa9440e3b1e95b2f486f1eaea31e0a00309a662ea317adc6feddd5aaf9a5a9f5a0f9add1e0dd6060c6fec6fe28bf606013dcf3dbf1001ec6fe59bfc6fe591f0c0c002a0e02eda667a7ac6fe5b1f5a8f4c3f485f0a0a493f59ef01fe01fe59af01d7ad5aff5a6f0e0a201fe597f411e0dd0e0484f0d0061e01148ef59df0e1add596fd58ff1a4e0663e0d66007b595f000e9ad9ad9a9add59ff2e9a4c2f483fdd9a9a60600e9a1148af59cf0e8add594fd58ef8a1e9a002e9a6659ffd00e600c593f0cfe0cfed65592f0dada011037ad4597fdd592f3b37a37a3b3bd3bd40e25fe2fcf3bd3b3bddddfa1bfadd1e1bd3b3bfafa9490e4dddd588f928af0e43b2d4d0d00589f606d0e06600e61e09b9b0025af283f1e6db0e4584f0e42a003a3a0e0bbbb2e0d00a000a0a00e626cf006a0e0a586f0a0a8a8a0e7c583f0e7c57bf2bfe664e00a0a4d5e0585f1e0a582f42e656cfd0223e0a25af00a3e40a0a2e0d601e61e0d63e061e0223e0ad00a3e40a0a2e0d601e61e0d63e061e011e2f616d000ddfd0ddf664dd3a60662a62a6657af68b6d3e066da0e606618ef60661e0a00d661a002e0a060e0d60663e0ad60a,0xa6a5bef881810e8eefed0a1d0e10a0a5e0f0a01fe0a1e188dd15b1f0a0a571f01fe5dff5dcf01fe81183d9f28df0a0a195f182f5332d1a8a1bfe086f1a332d1a8a944d0a0a21dabfe30a0aaa31a31ad441a8a0ad97194f7e10e1a3e12e1a54cf5e15e1a3d8f0a0a5a09ee15d1f1d0e0a48cf3e10e0ad0a1a2e0a48ef0a01e10e60e1d661a113e0ad6600e8115d5f6110e59fed3e59fe11d62e11e59fe10d05aaf6601e59fe3d7f06600d2e3a2a2ade3a0a0a1e10a0a10e0a1e11e59fe5d0f159fe0e0a15e0a048bf0e01e84e10a1d0a0a1a11d0a5e1d117b2e0a10e0a5aff0a0a0eba880e10e27fed27fe27fe65fe5e2a885c8f5c1f81e27fe2e2a88dd81e27fe1e2a3d6f282f1e0f181f0a0a5c2f3e85bff0ad881e0a0e8488f0a193f880a0e81e0ad0a8a1e82e0a48af0a0661e0a5c1f88d668a1e80e12e60e8d6606192f88d5c5f5c1f6880e27fed7e27fed2e2a3a2e2a0e8d62e81e27fe2e2a88dd85a9f5a0f589f657af6570f56df1e27fe1e2a3d0f28cf66fffe180f880a3e8d0a1e8d63e85e27fe5bef0a27fe0a0e11e2a0e0a13e0a0e85a8f0a0a56ff0a4c4f487f0a0a190f0a8d0a0a8a88d0a5e8d880c0c0e11e0a10a0a0e85a6f0a0a56ef0a18ff0a554e0a11220e1eefe3e20a0a1e063e3a0a0e60a0a0dff1e0a2e2a59ff66fdfe0e2a0a5e68e0a11221e0bfe4454bf7a0bfe990e7a0a0e91e0bfe1a0e95bcf3,0x14d0d005cef5c4f04e10e05b4f0e03def1e0fb04b7fd00bffe63e42a003a3a0e0dd00d63e0edfed63dcf645ffdd15feffcfcd4e90fed43ad02a02ad2add5d4f85cdf5c3f8dd63dcf6ddd1d1d4e10105b3f573f113ddf0defe185f04e1ae82e411d660db0e4d43e0d0e062e0110e8f5f8f5f4f5f0f0a0a5c2f0a82e10a0addfe5b5b1e9b0e8f0e8f0a0c0c002a2e0a493f0a065b11e60e9b2e0e7f5f7f3a60662a62a5f3f5eff665c1f6881e6161e1d6606dbfedbdb0eca5edf0e12edbd0e1d0e180e15e8dd15edf2e154ff50ff1e14c6f491f128ff199f15ecf2e1d0e1d1e11e4efe5e6f14efe115ecf2e154ef50ef110490f0e011dd9e15ebf2e1d0e1d110e3afe12e3afe5e5f13afe0e1d8e15ebf2e154df50df0e15eaf114c5f48ff0e128ef7ffe0e5dc7fe5e4fdd1e862a111e0a5e3f555e0a5b5b222a2a7e245e2fd8009fe0afb2a1d0a245ef10190fe90fe5e1f1880addcfe1e21fe0e01fe3301fe990e21fe0e305fe336a1130e1bfe2e90a3301fe5e7f5d2f5c0f5095f553310fe10fe2dfe0e0a0e3131336a36a3e0a3e92e2c3e13381e2c0a3301fe0a1181e2c01fe3301fe81183daf0a0a183f3e2c70e32dfe2dfe0a110e80e2c0a0a30a30a2c30a0a01fe2c2c5d1f0a10a0a5bff0a81e0a2c2c115b2f0a0a572f0ab7fe0e1eefe2c0e0adbdb0a0a11eefe5e4f1e9b112e16fed1a0a0a01fe01fed0e1d15d0f16a0a,0xe4e2eaea0e3d24e4a020a3e38a8a006e21e44e21e44e32a006e23e40e34a4a0e30e4a662a2e47e4a1e0220e02e2d220add90a0a220a01e0a2e9002a5e0a33518f7a5f9f5d7f5c9f0e601144d02e12e9b5b0e163af16e73fed173fe2e13e83a1e12a1e1662e15b5b3e1609f5baf58df581f578f10d0292fb9fe0edbcad635f634fdd11623f622f5f7f0afe0afed1d181d862df0e162af15d6f18815cff5c7f88dddddd11623f622f5f7f161bf2e81e18dddd1612f608f15b9f58cf580f577f81183e3f291f288fe6feb8fe18bf11621f5f3f110e4efed3e4efe11621f5f3f2e11e4efe10605f05b8f057ff01e4efe3e2f001e4f000e2add06ee3a11620f5eff110e3afed3e3afe0e3adae2a0e1620f5eff2e11e3afe2e2a11611f604f15b7f58bf57ef576f1e3afe3e2a3e1f290f287f1e3f19cf18af161ff5e13e4bfe4e1ae85b6f66575f1e4bfe4e12a00ee1d04e1665e11e861ff163e11e4bfe1e13e0f66189f0e10e60e11e4bfed4bfe2e10e6d011dd112661c7fec7feddc7fedd5d5f85c8f5c5f8d1662e1618f5fef286ffefe660e11ec7fe2a2ad0e3ad1e803dcfd05e13e3bfe4e19e85b01ee15b5f58af57df574f1e3bfe2e101e12660e1d13bfe0e16e86111e3bfe3e15b5b11e3bfed3bfe3e15b115fdf3dff285f1e1f186f10d01618f0e10eadfe2e12e8d4e1011adfeadfe1e0d6611eadfedadfe3e1dd11d611fb0e,0xe21e7aaaa65ff12fe0eaa65ef12fe30e4656faa552f2eaa4afe4afe3ecfaa31eaa1e12fe1e41e12fe811820a0a2eaa1a1a0e42e12fed12fe30e12fe0e412fe12fe41e313382265cf33659f3ca1e90e1a991a1f1a1a1e42e12fed12fe31e12fe1e5efe0eca4e38a8a13383d12fe5dcf65bf33658f3ca331a1a33caca1a1a3ebfa5feaad0adaaaa647f0a30e0a551f0a0a1eaa50eaa10ad0eaa77aaaa1a1a0a0a770a0a88110a0a0eaa1a1a0eaa5d2d0e55dbf55550f1e212d3e540e21228116e2d321e32e21e1a0e2d71e30f0f5e28a0e18e8dddd164ef5e1dbadba5e13e7fba1f9fba1de87e1d10eff1e164cf11648f2e81164cf0e0eff40e84e103e5fd00e82e164cf10e0eef41e18e8d11d0befe0115e81e6002e0edf141e15e8d3e5fbefedd1e12e03e6f0e08e80e07e18e1a222e8b1e25e13e1a661e18e1a1e4b0e95e1992e12e0a8e1a00e07fe9e11e4a0e16e54b4b0e05e244d55aa330e231a0e21fe334e223fe0e5d228820e15e22e10fe0e310fe10fe5c2e5336e53e90e2c220e122eefe2c2e58114e253df2c2e53e11e0ffe5e21e0ffe4eea006e22e60e3662e5336e53e91e08fe3e20e08fe1e2440e5d558a8a004e21e02203e2662e01e22e4abe02203e4a662e01e22e4abe0222e02e2643f221e3b224222efa3b6e51bfafa4e23e42e7a1126e44e20e424e41e13fe1e4a1e13fe2e9644f0e210e7a111e23e13f,0xf433fcfc2e30e82e1d4d1e415fe15fe30e145e1afed131e17e8d33d3115e1f11331e13eff1a2f553caca1e30a0e3ca9912e31e21fe674f21fe3399fe338118a8a2e9220e30eca2e38a8a33d3221fe5e0fcaca3caca31e21fe05fe332e21fe672f21fe1e38110e8a43670f422e21fed1e01fed21fe2e01fe05fed1e01fed21fe0e01fe18184fe84fe21fe0e1bfe0e201fe66cf23fe01fe92929901fe655f53323312266cf671f5323e34e20ffe2d0e51e8a1a1a8a8a3e202fe92d0e4a7a7a2921e92e7a110e21e02fe3e25566ff10fe0e566ef10fe6e5668f531e52e10fe5c551e10fe8111e522992550e32e10fed10fe510fe10fe0e310fe10fe4dfe1e313380e321a1a3ca3e9510fe10fe5c332e10fed10fe50e10fe1e30eca4e38a8a133833d350a0a1a1a33caca66bf3343ca3535530e5338a8a3e52e9550a16e50a0a1e33e2d1a1a4e2595d3e54d9f0e93e515d1e5ec3e588111e50e931e40e3d33ca31e499411e32e4667f0e45efe5efe2eba664f4661f0e421e40eca2e38a8a2245dffca1e32eba3eef410e31afe33110e4666f40e32eba663f4660f0e4d321e30e21e91a1a0e2665fec1e30f0f7e21e11fe41e11fed42e11fe1afe41e11fed40e11fe4eba20a445ddf11fed556f11fe7eba3edf45d2d3e5555f1e212d1e5ec1e530fe0e21228118e202fed2d0e420a22e02fe553f2202fe02fe0e0a11233554f4e21e7,0x22e4d12e3d1e12115e2f12eba3f0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1580 [0x674910253608081890253608083c1025360808e0d102536080809105308610385308627d20d12453727d20d1024530820d124c0d53791d20d1024530820d1024a85308102b3d5361024b3d5370c02453610c024537d810253087d809104537d81038453716c02453608102539a08709104539a710384539a72c102453608169024283727d1692453716924c0d53710204d536102404d537108ad24537ba92d1023691d92d02453792d024a853710233d536102433d537e3d102453710bbd24537eb10253087eb10384537161d0245360810b5d245360810253b80870910453b871038453b87c910245360813b024536084c105329087106a532908749102532974910253290808189025329718902532908083c102532970bd102530870bd10252ce2971025f3e329711b2f0253297cfd10252965d7c5e102532971025365d08796e10532965d71059e532965d70bd1025365d7c92f10253297fad10253087fad1025365d710235d3296102535d32971ddd02532971098e253297102539cd0870bd102539cd74c1053086106a530864910253087b1d10253087102530882d718902530873c1025308753d10253087102530890d7e0d102530874c10528364c105283087106a528308749102528374910252830808189025283718902528308083c10252837f810265091028366103828366d81022836710228369a7169022836,0xe0d10236087091036086103836086102b3d366f1e0243660c02436610c024367d81023086d810236087d809104367d810384367d820d102437d81024f967d81066d4367d81076d4367d89bd1024360816c024367d816c024360842d102469a7102369a087a8d104369a71019d4369a709104369a710384369a7d8102439a72c10243672c1024369a087dd1024369a0816902308616902439a710204d366108ad24367d892d10243710233d366e3d102436710bbd24367eb10236087eb10384367161d02436710b5d243671c10246b8710236b808731d10436b8710ec436b870910436b871038436b87c91024367c9102436b80813b02436713b02436b808d810243b871690243b87102cae36651e1024367106d2f243]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1639) (nx := stop_x_6) (dH stop_P 1662 3584 [0xfe1cfe1bfe1bfedd697f33d1bfe1bfe55ef355df6cfe6cfe3cd0e1bfe110e1cfe1e6cfe811833696f68df949474fe74fe0e45ffe5ffe0e9d55cf85fe1e95ffe5ffe30e90e5ffe113388119d9d0e931e40e3d339afe31e499433667f44d338baba110ebad4d2e465ff312fe11fe11fe3e412fe12fe1313383833d33d3d364fe3e94afe991a7f92e499d955bf0f7f0e91e4991e411332eba9490e47e10e1a3e12e1a55af5e15e1a95a95a05ee131e12e1a7b7b111e2afe68af33687f1a331a315e9882e131e82e8a0c0c881e26fe112e8689f33686f8a338a384e90e8a0e43fe0e3c43fe0a30e0a559f1e0a669f35fe22e35fe0e10a1e35fedbdb0a0a88110e0a770a0ad90a0a35fe38fe38fedd2e31e1bfe1a1a3d90e1bfe0ecb1bfe1bfe1e5558f1e20e1bfe0e5111e540e21228116e251cfecbdd2e30a1a0e1bfe410e5ffe1eab974fe557f7a5ffe992e7a21a1a0e40e12e7a8811920a0a0e9685f0e1684f11683f67ff88118867df679f881183f3f294f1fff1a4fdeca0e10e7b3e1d11a3e1682f4e15e6f111a331a5e11a331a3f2fba1fefba09ee10e0c3e1d18a04ee1681f4e15e5f118a338a2e167cf5e18a338a3e13f1f293f1fdf1a3f0e13e5cd10e3d1e1d3e131e15e4f1332339b9b2e30e84e143d45c3dcdc30e15e3d131e19e8330e10a0ad33402ee15e3f155676f266df555e16a1e11a8e15c3e15265df20e16e2,0x51e3dbdb1e91e6afe2e30c7b7b0e0c2e90e0ffe2e34e0ffe69cf36efe6efe0e30332a36efe0ffe310e0ffe36efe0ffe39330990e496e4113388002a4e49947e36b0f37b336aff30c0c1e6dbdb3e94e6afe1e20fe69bf337fe37fe3320fe63320fe91e34e20fe0e32a00880e20fe09900e31e37fe01fe01fe30edb69bf34e37fe0e3131338380e3d44337fe3e933d30e7b3e33e67b7b3e90e0c33d30e0c3e3660e7b1e60c0c3e95534e6991edb0e34e494494e43341e93b991e41133880090e40e931e40e3d339afe31e499411e30e41e3692f3388baba110eba6a8f46a6f0e44a4a3340e34431e49943b1e30fbf1e46acf1e36a7f8e4d4401ee00e4d3e4d33d07ee03f8f2e00e42e36e4692f0e3be043633d9afe339afe9e03f7f00e4d2e4d2e43b3b318f1e411331be00e4d3e42e63311e043e63e060e00e364fe64fe0e34e43e64fe0e313343d4334364fe33e4990e4330e4661e499441e30fbf40e342e90e1a7b5e16a4f3369af2e1562f1e11e95e19ba9ba801ee10e8a0c3e80e17e86a3f33699f2e8561f5e81e9be89298f91a8f35fe35fe38fe38fe43fe43fedd369df3697f43fe43fe560f355ff53fe53fe693f68cf1bfe697f1e43fe0e53fe0edbd8811833d4d9d9d45536efe6efe1e3d0e36efe1e9674f21fe3d338830e1331bfe2e93366ff310fe01fe01fed1e310fe10fe131338380e33c0e3698f337fe3e9551c,0x3003305e301fe01fe31332c3110e3113e83311319334313112e33e1316cbf330d34e1313112e311d1e3d34e1316caf33030e17ad9d67efdd1e3033003344367eecb10ee16e58e12e4a0e12e21beecbae12e4a0e12e2111e27ceeab8e11e405ee1564f1e1d33d9e10e92eba949423eeabde11e4a0e16e50e80e05e27e10e0a110e0a3341e11e62e10e9660993441e12e83132eba400f40e3440e30e82e16c7f46c5f0e43e167cf332e15eaf1300113fff004e36c2f106c6f06c4f0e055d467bf0d335e9f331331109fe09fe331a1a324d467af0d13320a0a133120a0a33001e311fe11fe311e4110e3113e86bff336bbf312e911991aaf31e02e300d1e36bdf336b9f3110e03fef0d36e0310112e311d1e3002e16bcf336b8f30e100e13fdf1a9f0addd678fdd30a0a333fcf2000a0a11001a1a3155dd677fdd335e8f331001145ef10011e1a4e7b3e16b6f336b4f7b337b315e9882e11e8a4e0c3e8112e86b5f336b3f0c330c384e90e0c3c3c53fe53fe0e38fe2e630e66aef0e38fe0e13e653fe53fe1e38fe88000e60066d96635fe38fedd2e31cfe1cfe1e53fe449556cfe6cfe2e1cfe6b1f1bfe1bfe331cfe1cfe1e6cfe1e1cfe1e38fe88002a331cfe6a5f909051cfedd2e31e53fe0e1cfe1e485fe85fe0e494563f85fe4e40e91e85fe5e488009d660e931edb1e360e36efe9913e316fe16fe1e369cf3388110c0c2e95,0x49af30e12e55fe331e16edf336e6f311605f0e10e041ef0d36e100499f30e12e54fe331e1004e16ecf336e5f311604f11331e141df1b5f0a0a46fed66dd64af632e6603f663341cf6417f66160e00e6edfe0e60661e46fed368a8a000e6060e166d46fedd0e3602f41bfcc1060cf443012275fedccccdd649fcc33cccc601fcc5fff3310011ecc45ffccd00e75fe8a8a002a3340ff203f1010275fedd0e3600f601160bf41af10220eea0e3648f33fe363333fe5fef1e1419f1b4f01e333fe2e31100e322dd0e10e8660e15fdf33d11fcfc114411eaea2e1418f1b3f1017ee15fbf3e407ee0ae15faf0e14e45e19b9bd2e47e0be15e43e1665e035fe35fe38fe53fe6dbf6d8f335f6f3310e3c1a11331dd551cfe6cfe6daf6d7f335f5f330e3c11caca33174fe74fe485fe6d9f6d6f1e313311331aaaa40f7fba6d5f1e30eab113310e1a7b5e1d33d2e1569f1e1d33ba5e1402fba202fba26fe26fe05ee10e8a0c5e12afe2afe9e1d33d2e1568f5e1d33d2e14c7f7e1401f29af201f1aff43ee3c12ee1567f0e10a0a333c9e11e91e19661adf1dee3c12ee1566f0e10a0a99d9e11e91e19661acf3e1565f6e11e90e19a9a6605e11e91e19661acf115533e14e83315edf133113311e310e30e84e149943e1682f3315ecf13134e14e311036d2f06cef133e1681f332e15ebf13130e14e36d0f1311036d1f024a9d680fdd03,0x512f30e11e33e1330e15f3f71bf330d34e133511f30e12e61fe331e1d36e1330e15eff71af33030e12232e664cf2e6716f30e160e3117a7add08fe08fedd64bf08fe716f705f08fe5f9f3308fe08fe336603300e08fe0e4d3d3d8a8a000cfe0cfe11033dddd330ea320d3308fed0e18e8dddddcb2e161bf3e13c3e10afe5e15c11dddd5e1429f29ff20af1bcf1e122d1e6884e633d6119b9b1e133d66e0fe15ee161af11cfe1cfe3cbcb9e1d33d1e1428f29ef209f1baf00ee1443342e1619f030cc3e1404f1b9f2e1618f11331e1700f3166311d4480e1001d0e10e40bee1d4e1616f11d33d9e1ab332eba427f4206f4be1615f1614f3e1dd405f204f5e19b9bd443340e84e103205f09e160e13e63341e1662e1613f661e108fe660426f64467df30e11e36faf1e1311612f0e32eba425f43e34bdf440e82e16f9f46f4f0e41e1d336e130611f1000e1424f0334bcf02e36eff106f8f06f3f0e0244d0e0d00330060ff060ef4413311e04b7f0d2e4d4d4be0244d0e0d0663311e0bffe662e41e030e660df6641e63e063e02e28fe1e36f1f30336f0f38336eaf330e20e10e3011422f1b8f2e07a7a8860cfd1e32e4679f3149bf30e133117e86eef336e7f311608f3311331e1421fdffe00d30e12e66fe331e16e9f336e3f311607f0e10e0420f0884e100d30e82e60fe331e8002e86e8f336e2f388606f11331e841ff1b6f,0xf462ef43343344ab40eab6ebad4d0e40e7b685fd2e1d33d173df4e162df11d33ba5e142dfba214fba26fe26fe02ee10e0c684fd2e12afe2afe8e1d33d173cf4e162af3e1d33d16fafbe142cf2a1f213fa6fe7e1cacad05ee173bf4e1627f0e6333c9e1d33d1e142bf661c2f16ee1628f0626f3e40bee00fee173af4e1625f0e6d6d6e1d1e1dddd1e1413f66e1fe7e1739f11624f2e115fe15fed1e143340e19a9a6605e1dddd1e1413f66e1fe11d2c2cd133d8864ef1e2cdd33dd0e2c623f2c88118d33d0e2c8811842af2a0f20cf1bffab0e35c5c2c737f2c736f81734f11e8732f3725f0e3683f30e13373df1e173cf1e1331131e1622f13313e3543f130e84e14372ef41e1d331e1311621f132e10e3542f12e3110372bf071ef131e1d337e1311620f131133541f12e371ff13110372af03e161ff5e6d32e6dd10a0a80e1706f1d221e3d1e30e80a335b5b702f0e3112e3735f833733f131e8731f3724f31e8d335e838861ef80e3d82e32e1730f3723f31e1d335e131161df10e3d12e32e803722f0d31eaea3dd033205f22dddddd64dfdd61cf03300522f4cbf44338a8a008800133dd3340ef1bef33d133ddd07e3721f3133720f38330e10e32715f33201e60a0a88663e35c3367ff31513f30e133117e83311331e15f7f71cf33433d30e11e33e10e30e6714f330882e133d30e81e31e8114e80e30e6713f33712f33,0x44dd40f7fbabadba756fbabadd73ef708]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 101 [0xf810260864c1036086106a360864910236087b1d10236087102360882d718902360873c1023608753d10236087102360890d7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1639) (nx := stop_x_6) (dH stop_P 1894 450 [0xe1a794f793f118811792f791f8875ef0e175af1790f78ff786f3781f377ff77ef1746f33711f88118777f776f76ff3769f3765f764f13388118436f2a5f219f1c8f1e12eca885ecad3eca0e7bdd2e178ef3377df1745f4e1639f11775f33ba5e1435fba218fba805ee10e0cdd1e811be878df3377cf1744f4e8638f3e8774f33763fbe8434f2a4f217fbafe3c3cdd43fe53fe53fedd75df759f654f43fe3785f377af743f3742f3710f43fe43fe637f43fe636f76ef762fcb77af11710f1e3c11cacad1e43fe811833d4d216fddd433d321fe6efe6efe1e3653f21fe3d1e370ff370ef21fe635f773f0e305fe33d21fe38830e133cb343d435c5c1e3d310fed310fe37fe37fe131338381e3652f10fe33c0e377bf3370df370cf10fe634fd3343761fcbcbdd1bfe6cfe6cfedd75cf758f651f1bfe77af33d741f3740f3cb1bfe1bfe633f1bfe632f3cd14ecb1e1bfe63cf1bfed8811833772f766f42ef4d1e4dd5ffe85fe85fedd75bf757f650f5ffedd73ff70bf5ffe631f3434335ffe5ffe0e40eab0e5ffe88118d216fd42ef3344d349afe9afe1e3babad3370af4630f340e30eba433f4331afe33d448baba110ebad4d8e4d312fed312fe64fe64fe131338381e364ff12fed33d3d3709f12fe62ff3ab0e34334afe4afe432f1c6f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1210 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1677 [0x8102459830818e1d10245308181025b4530884d102453784d1810245308102453787181024537808bc1024537bc1810245308102457c3718102457c308102c853618102c853718173d024530880e181024530818102b2d453082ad181024530850d19102437191024367191024536081910253297191025283781d1910245308aa19124537aa19102453081912453771910245370888191024530819102457930819591024530819132d0245308191802453710245355d710247a36102457a371020a53650d1048243710482436710482453608104825329710482528373a104824530810482453fc0881d1048245308104824545d30875d102453775d10482453081024536b7104824536b08dc1024537dc104824530810245f1d371048245f1d3080ad104824530801d104824530810482f4d453081072d48245308aa104824530810482453708881048245308104824579308591048245308f2d1048245308104824a45308132d048245308104824532b08104824598308e1d1048245308104825b45308180482453718104824530850d68102437681024367681024536086810253297681025283781d6810245308aa68124537aa68102453086812453776810245370888681024530868102457930859681024530868132d024530868024532b7680245983768048245371024539b71024599d371a2f1045361029d4536,0x36e102459830810245980fd308aa1024598308102459837085a10245375a1024598308bc10245983081024598f1d30811a02453711a0245983088810249837f2d10245983081024a4598308102459832b08e1d104a45376a2f1024537107ad2453795d102528378895d1024530895d102457930895d02459837102455be371add024537103ed245371025b528372bd1024537881025b453081025b4579308b0d1024537151d02453759105b45375c025b4537025b4598371025b4598308592f1024537104d2f2453750d1810243718102436718102453608181025329718102528373a181024530818102453fc0881d1810245308181024545d308aa181024530818102453708881810245308181024579308591810245308f2d1810245308181024a4530818132d0245308e2d1802453718024532b7181024532b085c1802453718024598371]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1210) (nx := stop_x_7) (dH stop_P 303 7533 [0xe0d3e02a02a3e05500a1fe07e53e0553e4ccfe222a0e0b1fe07e52a000e3a0e51e06e57e0d220e7dada0dada550e0a1fe00d0dfed0dfe1e0d0dce4d441e0d00ee0d9e091fe9e4da03ee03a4e055d58bfe500d0d4e4d2e0dd1e0d05000dfed8fed4fe0dfe1e45e0cdfe62e0153f3e4cbfe60dada1e0110134f2e42a003a3a0e0da0e05d5d55d0e5d0e54b4b22d2fe5588fe54e4a15f6fe51e4c9efe4e56a6a55aefe13e205d4e54b000e570e2d220e70b0b553e4c05d55d0e5d4e54b055d1e50e4c4b2292fe5722b3fe222e51e215f5fe50b7e56a6a55c9fe13e21e04b4b004b4b1e5a4b4b004b4b3e5a9ffe62e00e4b2e5a0e4b3a3a0e070fe3e02e4b0e5a0e53e0d04b1e0551e02e53e05e50e4b1e03e5143f52e0d52e06e50e4b0e3a1e52a2a1e03a3a9e0f8fe06ee4d7704ee0cdfe5e05cfedd5cfe1e708ee03a1e0da770d2dd00e4cd4c4c3e7d9e72e4c2e04b02e4b0e744d5dd0d22b3fe0e2d0e4c2e54b0051e71c776ace77dfe10e70b770d5dd00e7d2e7d772e0d050e744d6d0e6d0ad0a0a3e7600016f0d5d6697fe0e597fe2e5d00df00d504ee7dd7751fe772e06a0137f4e0d0d007e77e4d7705ee0da02a1e0d1e0dddd1e713ee0d5dea000e4cd4c4c3e7dbe72e4c3e04b4b003e4b0e7445d04c4c0b52e4cd0e4c2e54b00012f0dee79e2a3e6a1e2a1e6a03ee703ee2a7e3a2e7d7700ee3a11dd11e75e3a2e7dde7,0xe05e2143f3e2000e7a6e47a7a4e0da994ebbd020e02e7a1e74e099ae0da0e91e702922d0e794e70e299202900e2b0b224e2bd220e2b3e9006ad1e2dae290b3e21e07a7a3e01e7a5e5a2e0efe1e03e94e02e7a5e5a0e0efe0e00e0efe0e099001e91e07a7a1e01e7a1e75e01e7a1e70e0efe3e02a992e02a2a2d0600d02d1e00e7a4e5a1e90e76d5dd50e51fed2e51fed556dd65dd51e51fe6d2d0e6d2d221e51fe0e92620e66e5656577665d2e50e51fed55d5d54e72d790e7a292e22e90020e76792e22e9700cf3e7002d2e21e7d0e4a0efe0020e707ee41e003ee4d0fe01ee42a2e03a2e0da3e00eee4c2e4d447e0d8e0dddd1e0a3fe0dafe3e44e0d05ee4cffe0010e0d0e02a2e0b2feae42a2e03a2e0da2e051e00e4c3e4180fd5e417ef4c442e0dd4e0d58bfe5007efe0fbfe4c78fed6fe4c1e0f8fed5e08afe4c3e414ef0111e0137fea1e02a0e013ff000e11e0affe4c5e42a003a3a0e0da0e03e4180f4401ee07e422fe168fd5fe22fe1e0ce4b4fe7e714df01ee410e7135f0e72a2e03a2e018fe2e74d5dd50e4cd4c2e44b5a454b5a2e4b417af5173fd9fe3e5167f0e4c4b4b5a5a50e793fe2e7d771e4c7e714cf7710e713ef0e7ca0e7d0e75e4c6a6a1e79dfe11e718fe2e71e03e4b1e04b4b1e5a14bf2e00e4b2e5a0e4b3a3a0e00b4e02e5a1e54bd53e01e4b101e4bce4d5504ee0d1fe0fee43a5e0a1fe05e56,0xa022be0fe274ad2d4a7200fe00fe0200a1e00fe023e2b0b21e2b2d4ad22d290a20a20e2be0fe23e4a0a20a4e2dcfe2e27a7a20a222e4a0a0000fe00fe7e206d2d6020e2bd2b2be0fe2b33dead96d276d6723e2b600fed6022a6062a21e2bea99ea1e6d1c2294fe0e2b0a0a99262626292d0b2e22e9292b7fe0e2b3fe23e62261e91e26621e61e2bd222b2b3e92621a7f3e21aef22b7fe3e21e60a0a1e61e0a1e91baf020e0efe0e6990e600e61e0a1e90e4a3e01adf991e0222e01e22e4ad02008e23e01e24e5a2a7e21e00a0a1e01e0a1e5a3e01e0a1e5a0e0efe1e01b9f021a5f1e61abf2e90e01e8b222e8b1e22e4a1e0efed020e8b1e21e4a0e0efe005ee21e6220e61e21e4a0c0c002a0e61e03e2ccfe2261e22e4a600207e23e0ad60a1e053f660a0ad6066d60efe3e04ebbd660ebb2e0a053f053f60c0c002a3e62e0d69667606da66cbfe602d4ad22d24a120a21e2bd22e4a8a8a11ce2020a222e4a0efe0021c5e23e622662661e26621e60e2b0224e2bd222b2b0e0a338a8a116e2d1e275e21e60a0a1e61e0a052f052f600ff00ff3a3a22e0efe2e60efe1a3f670fe669ffe600e62e0a7990e0efe771e0efe5e07766d9661e0222e01e22e4a4e05e23e01e24e5ad5e21e00a0a1e01e0a1e5a3e01e0a1e5a0e0efe3e07662e02a2a2e60e00e6d1e071e06060e01e8b222e8b1e22e4a4e0efe0e20e8b1e21e4a0e0ef,0x9942e61b2f624fe6008b8e49092e019ff18fe919ff90014df009d02fed902fe0e2bd2b2b0e713fe00fee6fe00fe02fe992e00fe191e3f2bcfe912ca9d2d9ca22b2b1d0f2b1c6f3e2b0e00fe121900fe00fe0a20a20a99221b1f0e2b0a0a20a20e797971e92e7a797b9fe18fe2b9fe27714cf7700d000fe0000fe00fe5e01e00fe0e055f43e0b8fe0b8fe1e02e00fe09971e00e8b0e00e8b006621e00e8b000e8b0e5a0e8b5ad6e8b3e03e8b111cdf1bef6a1e5a2e8b0023e019cf019cf0e01e8b0e2b4e8b0e2bcaca335a1e0efe00defe0bdefe014bf01e8b0e5a990e0efe121e0efe161e0efe26622994e00efe0efe000e5a5e00fe2e00e00fe3e04e00fe1e5a2e00fe0023e0ddfe0ddfe0e09ebb2d4dd22e08b0208b040ebb1b5f61e22e4a60020ebb1aaf01e21e42e0199f2022cefe00bbbbfe66a21ccf2d26a244d2d6448b8b1e08b8b1e03ebbda21ebb1e6220ebbbbfe62e22e4a6000e201e2199f3e261e22e4a6008b8b7e2bbfebbbbd0a6a6a6fe66a0a3ebbd944d6443ebb9d4d943ad008b8b002ad8b8b2e08b00a0990e42e62e0a9946008bdda91e00e7a1e42e07ffe9066cdfe00221e0a661e9660a0ad6066d62e8bd66bbbb2e0a2e9008b3e01b4f997ffe990e600e2bd2b2b3d4ad34a1e2bd2bd2b2bd00fed2e00fe4a334a0a20a20e2b1aff22e4a0a20a27a27a20e2b1a8f22e4a7a27a2dcfe0e2f7fe200ad2d0,0x11f220eca22203f328a8a112e21e00a0a00e0a0e5a0e60063e02e0a0e5a0e4a3e0d02e6880e0a21cf0a0a8a8a0e5a201f5a5a0c0c000e3a0e60e02a2a1e03a3a5e0221e0220e4a3e02e22e5a1e27e0880e221bf228a8a0e5a200f3e5a0e21acf1e20d2dd00e7d2e7d772e0d021e70e66e5600202d2e20e7d77d0023e7229f3e721af210f4e71fff5e751fe77142fd772e06a06a0226f0218f6e03e720bfbe4d7707ee02a0bb3e0d0e6d6d1e70dee0d3e0dddd00e7d2e7d772e0d0d0e744dd0deafed1c1e7d00dde7d2e700d2d30e00e1cd0e1c3e7d5e720afd7e7d1c1e73e02a3002a200d1c00e1c0e74420a01e1c2b21e1cd2d0e1c1e70a0020bee7d2e70dddd00e7d2e7d772e0d0d0e744dd0dddd1e7d00dde7d2e77ebb1ec1fe5ebb2ec1fe6448b8b1e08b8b2e626260027e42e01a2fda21a2f200d0fe00bb0eee2b0e29fed29fe29fe3ebbd08b0d8b8b1e6f1ebb1e29fe16ddd61d5ebb5e29fe8b8b1e08b8b6d6d0ebb1b8f661e29fe6008b0e0d0d5e42e01a1fdafffe1a1ffffe00cffe0021ebb2e2b1e29febdfed29fe29febbbb1e29fe1e9f2b29fe4dd08b0dd0e00fe08b02b1161ccf32a6fe361121ebb0e2ba7fe2b1c8fe2fe2b60e2b4330c0c002a62620a0a61b3f62b0090902b01a9f0a5fedaa5fe014ef00e7d49bdfe942ebb009942e08b08b44d9d6445ebb24fe24fee4febafee1fe624fe24fe8b8b1e08b8b4,0xe9a1e0258f020e0192f1e9a229a9a0e20e7a3e4a0e9a1e28a8a0e5d0e51e9ad02e20e9a2e270e5d557bfe7bfe20e0d220e007ee4de0237fbe0ca2e420ff49e02b3e009ee1cd02e1c2e4d447e0d8e06d6d1e0245f0240f3e403ee079fe3e0d11e0226fd9e01dfe2e420df49e0bb2e021e00e1c3e424afd5e4248f1c442e0dd4e0626200a8fe00a623cf61c5e0235f0e0111e0218f34e00e11e0217f1c1e01dfe0e420cf43e02b0e03e424af4401ee05e40e623bf636fe03ee0234f3e0db2e420bfae40afe0afe1e0224f216f9e0bb2e04daadd40e1cd1c2e407fe5a45a07fe5aaa0e1c0a0a246f2243f0a20a20a2223af0e1c0a0a5a5a2de7233f3e710e722df0e7caca1e720afd1e73e1c214f1c1e76a0e710e72b2e71e01c1c0e0200232f4e01e1c213f1c0caca0e5a209f3e5a8b8b4e03e5a0e26624e02a02a1010e0ce4d4427ee0ecfe00e22e4a8e0bb2e02200ecfe02e22e4a0e0226e0dc0e2220f0e23cfe0e4e9fe42e0221e01e22e4a7e0bb22ecfe001e0a1e0d0dce4d441e0dae0d06ee02a2a13ee0223e0ad00a3e40a0a2e0d61e0d0e62e0a1e41e0d63e062e02a2a1e0bbbb1e02a0e095fe0e09b0e0a8dfe0e0a3ffe0e4206f42e0660e02d4ad22d24a4a3e0a4e21222bf21e1ceafe22caca0e4a204f4a4a8a8a111e20a0a20a222e4a0a004e22b223e622662661e26623e61c0e0a2d1e201e23e63e1c2b224e1c2,0xf2e0dda20eda09fe2b8f2a3f09fe1e1efe26df1efe26cf49a009a0e0190f195f0e0bd0b0b0e30fed30fe30fe3e0b04fe6bd2e6b1e30fe04fe2d6e56b2d29292e22e9292e204fe04fed2dd04fe04fe0b2a2f23e30fed30fed0e30fe6b6b020d6b6b4cd22bd22d590e20e7a3e4a04fe2d20e0b2a2f0e230fe0e526bf0e56b225df2e202d0e270e5d0e59a002d22d220e0b1ffe1ffed2d31ffe1ffe0e0bd0b0b2a2f0b0b0e2efed5e2efe298fd1e2efe3e0b1ffe6bd6b026b6b030e6bd1e0b1e2efe1ffe2d20b0b022e0bd0e0b2e56b2d27a27a21e0b2b22e0bd221e2efe7a27a2e202d22d0e5d1e2efe27bf3e59a02d5e27a1e0bb7fe2e2d22551e21ffe2d21e0bd220e0b2efe0e526af0e56b225cf2e23bdecdd3b3bdddd3becddddec3bdd3becddecdddd3bdd3becddec7718fe18fedddd3b7d7ec7d718fe18fed7d7d718fe718ff73bd2dd3b3bd5d955d5d553bdd3b2dd559953b2d6e5d2d29d7d922d7d220e18fed0e9797230f77194f2773b3bd2dd3b2ececd2d2ec21e7269f268f267f225bf25af259f20e718ff194f21e9a6b6b21e9a2e6b0e7bfe1e59a00e9a6b6b7bfe7bfe9922ff0193f09092e9a0e6b6a1e7bfed7bfed5a266f021e9a2e08b193f1e022000e20e7a2e4a1e02e21e5ad0e5d02003e2da0e0d0e00b0e2d0e270e5d2e5ad22d000e9a1e05ad2e0d023e5a9a000e20e0d7e5a192f1e011dd11e5ad5ad5a,0x993e01e71e7a1e73e0990e03edabb994e02d7f03e7a1e7286f0e92e00e90e0bd0b0b0e7d773e0b0e02e6b0e7442d6e56b002022c9f03e0b0e7271f776b1e023e7d000bce7d77d779d2d920e0bd0b0b0e70e5dfed9e5dfe2e0b19fe6bd6b2992e6b1e5dfe19fe2d2dd22b7fe2d22d0e0b2e56b2d219fe22c8f22e0bb7fe23e0b2a4f0e0b5dfe55270f556b12125ef20e702922d0e794e70e2992d1e22b5f0e27a7a791e22e73e9791e2770022d6f03e0b2b224e0b2a9f0e21e7285f998a8a002e21e07a7a0e9a000e7a4e5a991e02e7a5e5a9900992e02e7a1e7283f0e90e9a3e00e90e9a3e00e9a1e07a7a1e01e7a0e72e4d0d00262f02d000e7a6e5a991e02e7a1e7282f0e92a993e00e9a2a2a93e00e97eda2e40fed552e09a021e40fe0eda6e59a0020e01e21e41e02202200da2c7fda6a22c1f2d26a23e40fed40fed0e40fe9a9a1e09a9a0e0bbd21eda0e20e7a3e4a0eda2c7fda3e240fe0e526ef0e59a00201e2da2e270e5d0e59a0020e0d220e02c7fdadadd09fe09fe2b2fd09fe09fe1edaddaddada3e1efe29cfd1e1efe1eda2e1efed1efe1efe3ad009a9a002ad0e9ad0eda009a09a0e1efe2e42edad1eda09fedd09fe1e1efe9a009a1edabbd2edad0009fe0d1e42e0da00190f0022d22a8f2dadaddad1e1efe27dfd1efe1efedada1efeddd09a0dd9adda00da222eda7ffed90edadda9dd1efe1efe231f0195,0x1e5addfe2e00e6b3e04e6b1e5a293f5a277f5e5addfe1eda220220e0dada223e4a1eda2dbfda3e23cfe0e528ef550c0c00201e2da6e59a000e270e22e6f224e03eda22d2311f2dadaddad1e71fedada71feddd09a0dd1e9a2dada0097607ffe690dada300f2f7f71fe71fe6061e00eda112c3f2acf0a1e71fe28df71fe276f0c0c002a0e0662d5d22d552e2304f222f3f24e4a122daf21e0b2abf22caca0e528cf558a8a112e202d4e59a000e270e22b4f0e20b0b4c4c223e0b02d22d0e5d4e59a05e2303f2722b7fe222e51e2622d9f24c2e2caca0e528bf558a8a112e21e9a0e6b21e9a6b6b70fe70fe9a2edf60601e9a1e6b1e70fe28af70fe275f8a8a3a3a21e9a00660e9a2e6b0e70fe0e50e0995e0222e021e0222e4a1e02e21e5a289f0e52a2a20e03e20e01e23e5a0e270e0261f0e09a9a1e0775e05ad2e0d021e5a1e09a9a0e020e02f2f7e5a61e0112c2f2aaf6a1e5a288f5a274f5ad3fe0d2e02a2a200661e9a222e9a20e9a5e59a9a220e9a224e4a722256f221e9a1e28a8a0e5287f0e50e9a0e3a225e07222a1e27eda2e7d772e09a021e70eda1e22e4a9a0022eda2e20e7273f779a1e020e0da2e7d00ee7d77d2e7d7a7a2fbf7a7a3eda3e58fe1eda2e58fed58fe58fe6e09a07a0e58fe44d097ffe9001eda7add7a1e58fe9a009a2eda7ffe93eda2cafdada2e7a58fe99272f999a1e092e00e7a6e47a7a4e,0xe14fe2e079fe001a1ffffe001ddddd1d3eda2e2fda2d4f0eda3e14fe2a0f14fe280f0e14fe9a9a1e09a9a0e0bb1a1ffffe21eda2e0b1e14fe328fd14fe14fedada1e14fe327f0b14fe14fedd09a0dd0e6b09a09ad2311f2da31bf0b315f310f0b97d02fbfd90dada0b302f0b02faf0b2f1f014fe14fe235f0a5fe011d2c1f322b2f32a8f1121eda2e1fda2d3f00e0b2c6f0b2b9f2b1f0b2a7f0e0b0e14fe329ff327ff8a8a002a002ba5fe0e7d49328f942eda009942e09a09a49941eda17fe314f30ff17fe9a009a4d0d443eda9301f02f9f92e0234f0019ff900dbdbd4d929cfd27df9445eda17fe17fe2c5f92b0f2a6f199a9a1e09a9a0e0bb19ff99d5d950e0bd0b0b0e70bfe6b320f6b5992e6b0bfe231af3e5313f0e0b6b6b230ef2930bf7306f975d7d991e0b0e7a797233f77b9fe2770bfe0bfe2ecf22dff2d1f12cacad5d2298fd27bf5ca23e0b1e6b121260f6b6b0e72bb9fe200d06b006b6b3e06b6b06ef06ef00b8fe2e02dcf02ccf01e6b1e06ef296f06ef27af44e0b8fe01e6b559970e09a023e00e9a0e04e9a000e9a0e5a0e9a5ad4e9a0024e02f8f1e5a19cf00e9a3e03e9a112c4f2aef6a1e5a295f5a279f5e5a19cf1e9a0e0b2e9a0b0b06df06df232f0defe01e9a1e0b2adf0b2a5f6a0e06df3294f3278f5a1e9a002bdefe1e9a0e5a991e59ad22990121e9a1d1e9a3e09a9a000e5a7e6b0022e00e6b,0x18e1a373f111e6a07ee12e1a372f1e136cf2e135ff16a8e13e1a5e6a1e11e6a9797de1d1a1a06ee136ff3e1a8e134ef7e1a7a07a04e3a05ee1a366f0e135af15e6a3e1d1a1a1e15e1a3e136ef6a36bf10a1135ef126a2e1350f6a34bf1a1a6a6a116a6a2e136ef1e1ad10a3e135af120e6a4e109903e136ef0e11e1a6e1366f61e1d211d116a6a3e1a8e1d6a6a36af161135df126a0e190901e1a6a6a116a6a8e3a11d5ad1a1ade3a0e6d0ad0e0addd65a6e3a11034af6e5a2eff2eef01a5f603e3a1e1d6d0a1e1ad6dd5a5a5e3a2e007fe07fe2ad008e3a55d5d5502ee3a22d2d0e5d2d55354fae3a1e1d2d21e1ad2d55a5a2a354f00ee3a22353f034ff255d0d3e5a262f221a4f224b4b002a2009e2a3e6ade3a1e6a1eeffe1e3ad4e3a3e6a1eeffe5a1e8a2edf01a3f0be2a3a2a2a1e02e2a24ee19e1ad06a9e104ee5a8e1003e17eaafe8e1a4e6a04ee12e6a00ee1d99d6ad9e1ad16a2e17e04e73e1ae6ad7a7a6a6a3e1a1e02e6a0e0d99dd6ad0026a5e18e5a2e1990909e2a3e6a00ee2a6e53e2a05ee75e2a5e6a5e75e2a8e79e2a3e6a03ee2a5e6a5e7ae2a1e22e4a3e2a12ee77eda1e68fe0eda2e59a0023eda2e68fe2e0237f001a2f2005eda3e68fe2a1f68fe281f5449a9a1e09a9a0e02b1a2f2da10ee0b0e14fed14fe14fe3edad09a0d9a9a321f1eda1e14fedddd0eda31cfdada1e14fe9a009add0dd03eda2,0x41fe41fe3e4ccc4bd2e4b1e41feccd2dd23e4c3e41fe4b2386f2ccccd2ddcccc5e4c5e41fe4b4b020d4b4b0b2bbf2cc2381f6eaa4b234cf22b5f221a6f20e4c021e4ccc2d22d0eaad2e41fe2eaa4bd22d22bbf22d22392f221eaa02d01c0e20224c4c2eaa8a8a007e2351f2f4f0e24c4c0e21e4c3d2d320ec2fed3ec2fe3333fe6ad6a23324a336a33fe2d2dd2294fe2d2e4a6a2385f233fe2380f20e6a1e4a6a37cf2350f34bf22f3f0e288fe233fed2dd277eafe2294fe20270e4acaca6a2d1e6a0d22d2027e04e5a7e12e2113e22e022e0d21e0d2ae1a1e210e00e17e04e5a6e1d91e0d200d116a6a3e1a5e062c2f6dd0e6a002e6a0e0d1e070e01e12f2f0e03e14efbd022e01e7a02ee40e96e0990d99dd7a2e01e91e099ae03e6a03ee01e6a0e5a0e8a16ee01e2ade03e6a02ee06e52a2a13ee02e6a8e5a74e01e2a05ee03e6a03ee04e6a5e5ace01e6a1e5a5e2a0eee07e10e1a01ee12e1a37ffbe1ae1a7e72e105ee1a37af0e7376f3e73e1d1a1a0e22e137cf20e4a6a6a3e11e6a37bf5e1a3e21e10e24e1a4e20e1379f22d226e120e16e1a2e21e11e21e1a6a6a3e1d21e1374f2ae1a4e28e1003e19e709ee13e2dce1a88ce1377f2e704ee3abe710ee1379f2374f1e1d9e1a0dee77e3a2e7d77ce3a6e59e3a1e1d2d2115e7ce3a2e7d09ee77e3a2e7d7701ee3a1e1d2d2115e78e3a1e22e4a3e3a12ee77e10e1a6e,0x7e02e5a2e1a0e6a1e0de20e1221e00e87e1a2e25e6a4e01e80034ef111e06e5a5e1a2e6ad0023b1f9939df34e6a1e09903efb00fbfb2e07df240e22a0880e23bbf1e23a7f1e2003e21122d1fe22fb2d222c1f22d223a4f0e2391f221edc7998a8a006e2dd93b9f62a6fe69dd21efbdd5e9bdfb9b001eabfefbfb2eabfe9b49b9bdd06a06ad6a02a01e82fbfb3baf3b0f62c3f63a6f39cf3a5f395f9b00dd9097d00e109b9b112f7f091fe153f00e1cd1c1c0e34fed34fe34fe3e1c607fed2e07fe1e34fe6d2d661c1c393f2e1c3e34fe626262382f6eaa07fe234df22f5f2f0f221a7f289fe206d2d6022e1c7721ef0e1c3e34fed34fed0e34fe07fe07fe020d07fe07fe2b1bdf2089fe25e1c62d22d0eaad2e34fe2eaa07fed22d3adf221bdf0e2394f228eaa352f2f6f1e202d04c220e1c7722caca0eaadaaaa8a8a000e27222e1c929221eea92e98fe330e2992d0e22bbf8e292202d02b222a9f2270e9d998a8a000e22b22029062920b0e231a8f2eea96e03fe330e29922990e21bdf0e239bf1e20b6e29220e4cd4c4c0e41fed]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1546 [0x87b10245377b10245370810245379a08102476610245767102528377a9104536a9104537710584536105845377aa10245773910245373910245370834d10245370810245376b089c102453708881024367881025329788102283688102453fc08aa881024530888102453708d81024537d88810245308102453f9788102453f90835e8810245308881021cd453088838d10245308bc8810245308160d02453788160d02453081bd881024530842d102453742d10245793081024539a7102457939a08102479367102579329710245793fc0846e10245793081024579abe308aa1024579308102457937088810247937da1024537da102457930845e10245793081024579f1d3085ad1024579308183d024537f2d1025283788f2d10245308f2d1024579308f2d59104537102455cd371d8d0245371024a52837d7d1024537881024a453081024a457930867d1024537132d04a45371048d24537e2d10252837e2d8810245308e2d10245793081024504e37104e2f4536100cd4536182e02453710a2e24537b5e10245371024532bb80810252832b73dd102453784d1024532b081024532b6b08188e024537881024532b08102457932b085c10243675c10253297aa5c102453085c102453708102453b7d7154d024537106ad245371c10245371c1024598308102453b8710245983b808102498367102598329710245983fc08,0x10236086091043661038436620d1024367d810243671024369a716902436792d1024367eb1024367102436b87d7e1024367102536087091045360910453671038453610384536720d1024537d810245360810245369a0816902453792d1024537eb1024536081024536b808f5d10253610253290870bd10253297102532965d7fad1025329710253299cd7f810253610253086102528308710228366102528fbe3785d10252837102528d5d37a4d1025283710252802d373a1024661025283fc716c2f024537101ed24537128e024537aa10252837d8aa10245308102454cd37aa102454cd308aac7e1024530884daa10245308177d024537aa177d0245308b4eaa1024530]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1210) (nx := stop_x_7) (dH stop_P 975 7462 [0xc005efcd0fcde43efc05ee03ebf03e3f4e01efc1e711ee02fff2e00e0bd0b0b0e7d773e0b0e02e6b0e7442d01e0b3e56b00200d2dd005e0b3e7d7d0e76b6b1e06b6b12ee70e2bd2b2b0e7d773e2b0e02e00fe0e70e4d2d6005e2b5e700fe00fe1e000fe00fe1e62e2b2e4a600202ee72fef7e72fef5e71efb3d7ffb15fe3efb3e42fe1e15fe6e11e42fe0efb22399f1e15fe1e42fe80020efb383f0220222e4000e1002fcf0e2b5fe0fb3daffb1e04e15fe5e42fe881e088d23b9f2d23a4f2003e15fe0efb3daffb1e23d6ffb20e0fbfb2e42fe2eaa80ce21122994e0fbfb2eaa8a8a006e23daffbfb0e03efb5e45fe1efb3e45fe2efc3ad0088002ad7e81e45fedd2c1f9a6fe9dd0efb11398f1efc1e45fe8001e80e01101efc2e90e1002fbf909f8fe022efbdfb20efb0e0fbfb03e3fbfb2e45fe1e3d90996a96a0998d9923b4f993a0f37a15e7a199158f0e6a2e05efbdfbd3efb2e5efed0e5efe1efb4e5efe344d0e1d116a0efb0e06a6a006a6a03388391f33d10efb3c5ffbfb3bef3b3f2c6f3e2fe33aaf39ff43346a000e803312e01e10e4000e1002faf2f1f01a9f8afe0770e4d9d9445efbd44e0afe2efb2e09943e088003e849941efb3bdf3b2f2c5f9e1fe93a9f39ef1397f0e0afe880084e43e100afe0afe0e00e1002f9f909b4fe02e83e0ae82e5a0e84e5aae80023bcf2c4f1bef3a8f396f10e01e82e02f8f0,0x9a1e09a9a10ee77ebb2e7d772e08b021e75ebb12d2d2125e78b8b1e08b8b2ebb1e22e4a600202ee7309f7e7309f4e79e03efcde01efc1e407ee0307f6e02efc4e48e0d0e0d8e00e1383f93e00e7a00ee40e92e02a92e0d99d0990400f7a117e09900e7d411fe11fed911fe11fe3e8c5efc2e8c1e4118811882e1992e8407f42ecf9bcfe9402f41e8c11fe9911fe13fff0efc88113e871e8c1e92e7a1e17306f97993fe7ce4d4401ee01e0a1e403ee0305fce06a6a1e0dd1e072e4d49e0bb4e03a4e00e7a6e47a7a4e097e0991e0bb992d7f02e7a1e4d0e93e0bb99da991aaf90e04e7aae47a7a2e02a97e090e0da95e0991e0ce4d4400ee06e59e010e0d5e48e0da0fee0221efc398fdfcfc5b5b1e081f5b5bfcfcdfc081f16a16a0a20a2fcfc3fcf1e125b5bfc380f11304fd2fe000a2c1f92d90a0020e5bebeb3fcf7990c0c000e8099022006d92a6fe960021eeb1efcebeb3fcffc3535ebeb9797fcfc16a16a02a02a62620e1dfcfc0e12ebebdd9090d011303f92fe6a2e4d447e0d7e0883310e03f5f3e40e08804ee0302f2e03a3a1e0fb6e03eff7e48e03eef0e03e6f3e00e73e0afe01ee05e41e0afe8e0119e0301f04ee4fb7e03edf0e03e5f7e0220221e12e024e0221e41e01e21e01e22e4aae03ebf22d220e0223e9bd09b3e49b9b2e06ad1e021e0dd3e012e0300f1e0dd1e03e3f64e0fbfb1e42e03ecf663e02ef,0x8af1e108e1a2e27e02e5ad5a5a00ee01e22e4ad8e00e10e038af00ee5a0e8b0e0704ee0261f5e07e10e1a6e18e1a42ef111e6a07ee12e1a42df3e6a1e10e6a2e15e1a42af2e1716a2e130ef0a0a5ade1d1a1a06ee142cf3e1a8e1387f7e1a30df0a0a04e19e1ace6a0e1389f0e1003e1d1a1a1e15e1a0e16e0a0e6a385f429f1126a1e10e61e1a4e6a0e0a2c2f0a04e60e11e1a3e1ae6ad116a6a5e1a2e6a1e18e0a6a6ad660428f1126a17e02e5ad5a5ace011dd11e5aae0384f00ee5a1abf9e0389f0e0102ee5a2a0e071e09e2a3e6a00ee3a6e5ce2ad3a2a4e3a1e25e5a2e20e2a424f229e2a3e6a05ee2a3e6a1e8ad2d95a5a8e2a1e22e4a0e2ad2a2a1e0723a23e2a1e6a0e7ad0d5a5a6e2a256f0e2a0fe08e8c1e42e1812e81e8caa2d2241ff0e15fe881188ce70e17730bf2e7fc771a0e7d0e75e15fe6a6a1e7418f11e7415f0e7410f3e71e5b22d24a0e2112e211220e5b221e4a0c0c004e2fc21e15fe419f23e4a6a6a22417f15e2414f22022d220223eeb22ebeb0e083f1e22a04e210e2d1e20221122fc2d2202240ef2202e2553326a6a22416f15e2aefb1e01efbbe71e15fe4e188003e81e71efbd2414f240ef2d22d1e15fe1e7800206ee70e10030af2e79e2a3e6ade2a1e6a1e71e2a9e71e2a3e77e3a2e7d77ce3a11dd11e71e3a03ee77eda2e7d772e09a021e72eda6e59a0025eda12d2d2123e7d7d0e79a,0x2cf0e0a0e1be1a3e6a5e0ad112441f6603e622664e566886e2113e2661e1456f22dcdc2e58a8a116e23e14eebd661eebd65e9bd60e0a1e086f66086f6640a0ad61666a66a0662a2e64e0a11d662450f6606d4fe6d2d660ec3fed3ec3fe5566ad6a26655336a1e66a6a2e56a262623fcf2443f2294fe22e4a6a236ef2e26d2d0a20e6a2e56a20a0e6a2e20e0bd0b08fe08fed5d953e0b08fe6bd1e6b5599508fe2d22443f0e0b2e56b242bf2941df23fbf921e0b0e7ad2d0e92922ebfe21aef2208fe08fe3fdf2dd08fe08fe5e0b77d5d2ddd5726b6b020d6b6b023e0b2b1bcf208fe2d22dd0e5d4e56bd5e23faf43ef221bcf222e50e62d202e2caca0e5d558a8a114e22e61eea1e31e2664e2d0e20223e62b22211f22ca0e3d338a8a1122b1e25e601e61aff2294fe0eea5e31e266226621c7e21bcf0e2439f1e202d22d0e5d4e54b05e23f9f2022d221e50e62d20b6e58a8a114e29e2a3e6ade2a0e6a8a8a995a9e2a3e6a1e8ad9d95a5a5e2a793a361f1e03e2a1e6a0e7ad0d5a5a3e2a9238f01adf900e2a7e10e1a04ee13e5433f3e6a6e18e1a2e22e104ee1a1e6a70e1430f6e1d551e10e2112e21e11e6a431f5e1a3e21e14e50e6a0e05e29e6a3e120e11e57e11e20e14e20e10e87e1a4e29e2a3e6a0e2a6e50e01e26e4aae2a5a5a3e2a8e3a8a8a2e3a42ff00427f2a3a3a04ee18e1ad1a1a0eee16e6ad5e1a7e1003,0x9d23fef9023e2b1e02fed2d902fe02fe00fe00fe02091e00fe021e2b92923e2b2e92922b4f0e2f9fe22baf0b22d4ad22d24a2e0a20a21e2b94fe22e4a8a8a114e238cf3e20a20a222e4a0a20a0e200e22baf2247bf0e2eaea0e3d553e202d4e54b000e200e2d2212d29efe3e56a6a22d1220b1e20b221eeb468febdc5eeb2edc7e18150eeb45ff0e645af0edc2e561120eeb1e2552d28112e2eb46bf60edcd4edc0ffe0ffed2d50ffe0ffe881e11e83edc023fdf2d2020eeb46bf2e6467f6245af22664e566ae2661e1456f22ebeb2e58a8a116e246bfebebd9b9b3eebd30ffe0ffed60ffe0ffe3eeb3e9b3ad1188112ad886e1330e83e6459f0e9b0a0a33ea6118dd06a6fe60d1eeb1e9bea33ea8118311f668bfe22eebd660eeb45ef0a0a66459f4eea4e3d61666a66a166885e0ad662445f6643cf6a1eeb5b456f35eebdebd3eeb0e99fed331eeb4e99fe6cacad0e1d116a0eeb0e16a6a116a6a1330e8456f331d10eeb45df661eca33ca6a11883311eeb454f444f06e2fe6043bfca33ca6a116a310f66d6fecaca0e0ffed3d60ffe0ffe5eeb3e0afe3eeb458f0afe0afe13383e188113e86330ffe0e63e1458f0e0afe881180ffe330ffe1eeb452f442f06e1fe6043af0e0afe8811830ff66d5fe2e83e1ae8457f1e1a0e81e1aae8111e8457f0e8112451f01bef03e120e14e1a0e6a1e1ce20e10e87e1a6e24e1881e64,0x1a1a4e8110e8457f881188396f0e83e15e8457f7e1a02c4f484f01e5b22d5513e20e11e21e5b49ef5b4e50c0c004e20a0a1edc4a3f3e58a8a114e20e16edc221e9b459f2e0ad5b0a1e08af5b5b0a0ad0a08afd0a10a0a6a0a6a1e0a11e0a0e1d0a0a20a395f0ad8fe1e14abf5b20e5b0e0a08af08af0a0c0c002a0e0a2c3f0a09e5b1edcddcd57e13350e5bd5b5b0edc456f3e581121e5b0edc391f22e4a8112e29b497f5bebd275d2d5722a2ad8113a3ad12e8022c1f2d2020e5b0e3d555e20e5b497f5b22456f3e58114e20a0ad3e56a6a22d12883e20e1497f5e5bd5e9bd5b0e9b5e23fe1e5b3e23fed9b23fe23fe0e188117e80e23fe2e82e5bd1e5b0e9b455f0a0a1e23fe0a118dd00a3fef0a0d1e5b0e9b390f9b9b1e23fe8118312f0a0ad7fe22e5b459f2e0ad5b0a1e23fe5b5b0a0ad0a23fe10a0a6a7e0ad0a0a20a38ff1e1d5b20e5b455f0a0a1e23fe0a1180e0a48df0a47cf3e1d553e20e14e50e6a005e21e1431f5e1a6a3e20e6a3e1d1a1a1e15e1a3e18e0a38efd1126a2e10a0a0e1a1e8a1e16a6a1e0a48cf0a02d4ad22d24a3e238df1e212d21e1ceafe22caca0e4ad4a4a8a8a113e20a0a20a222e4a0a000e248bf0e20222b0e2eaea0e3d553e204fe2d4e56b2d0e2d222baf0e212d22abf22ca0e5d558a8a1124c1e20220e2bd2b2b9d4ad94a3e2bd00fed1e00fe02fe02fe994a0a20a1e22e4a0a20a2,0xa1e25fe9a009a3eda93f3f03c1f7a7a2e25fe2e0923df001b4f9005eda17a3cbf9d7a193e25fed25fed0e25fe9a9a1e09a9a0e05edabb8cfe94d7fdad7ad7adadaddad1e25fedada25feddd09a0dd1e9addada004d1f608cfe690dada3f2f3c0f25fe25fe241f6061e00eda113cafd11e25fed25fed0c0c002a0e02eda66223e0ad00a3e40a0a2e0d601e61e0d62e061e0bb6695fe009b0e0ad0e0a3ffe0e4d0e42a003a3a0e0bbbb3e01b5f1e67e0ad60a06fe6649664660a0a3a60662a62ad6066d68b05e6066da8cfe6904c4f6066171f6022d2d200d0d4e4d2e0dd1e025e0d61e03bff2e460dada1e0110d1e42e0da0e02a2e00e6a1e4dfe4b9fd0e4dfe3e5bd0e1d116a1e5b0e4dfe88d15b459f3110e5b4b1f5b5b1e4dfe6a116ad13398f311e5b1e4dfe6a116a315f23cf1b3f78fe3e5beb459f35e5b4a0f5b49af0e5b2e4dfe3caca6a6a1e12e6a0493f2c6f3488f480f030eca1e0afe4b9fd0e0afe1e5b0e1336e820fe3320fe1e5b0e0afe458f30e811820fe3320fe1e5b0e0afe397f388118314f23bf1b2f168f43d3d3435e5beb458f3881e12e80492f2c5f3486f47ff032cdcadd2c2c6a4b3f6aca6ad6a2c4b2f4b0f2ccaca2ffe4b4fcaca6a433f42df6a2c41ff3fff2ccaddca6a37ff372f6a313f23af1b1f167f2c4adf4a4f49ff499f2c0e2ffedcaca6a496f495f1e6a491f48ef47ef47df5e10e1a2e8d,0x1e3a2adddd4def4d3f4cef4c9f1e16fe2a3a3a2a31cf245f240f1b8fa3fedafe114abf501f2e9b0e2ad2e9bd1e9b0e16fed9e16fe4f8f9b1e16fed0e1d14f0f12a0a0a6a4eaf2a2a3a3a2a2a3a0e9b0e16fe0e84abfd0a1d1e19b9b4b1f0a45df0e9b1e16fe2a1e188dd14ddf0a0a4c8f9b9b3f5f9b3c5f0e9b0e16fedb2a112a31bfa8fe0a0a7efefbfe4e8f8c8cdd01fe01fed0a01fe01fe3e8cddbe9bd8c9b9b1edb4f4f4eff1188116a4e9f882e1817e84e8f1e8c0ad0a01fe01fe4b0f0e9b0a0a1e184e4f4dcf70abcfe0a74c7f1e8c01fedd01fe0e9b8811831af243f0a0a173fd9fe7e3a2e3efed1a1a0e3a114aff45cf11e3efe0e01103c4f2e5a319f0dffe003ee3a4e7f3a3ad0a11d6111e3ad3ad115e3efe1e3a2e3efed3efe3e14e7f1e3a1e0a1e3efe4dbf4daf004cdf62e01103c3f00e3efe0318f066002a2a07ee3a1e2ad2a6a5e2a3e6ade2a1e6a1e3dfe7e2a1e6a1e3dfe1e2a317f23ff1b6ffafe4e6f2a2ad0a88d6881e2ad2ad2a2a5e3dfe1e2a2e3dfed3dfe3dfe3a3a02ee2a4e6f1e2a1e0a1e3dfe3e2a4d9f4d8f4d2f64ccf64c6f4c5f0e2a883f4f3c2f0a0e3dfe0c1e2a316f242f66172f16bf1e0a3e6afe5d55d3a66d2a22a3a552a3a1e2a5e52a1e3a24d7f661e22e4a2a3a3a22ecfe22a1fe20e2a664abf2d3e52a3a3a0e2a2e27eda2e25fed25fe25fe2e09a09a1e25fe1eda7a4aef45bf7,0xef5b4e52a2a20e3a2883e20e1beebbffedcdc3eebd20ffe0ffed50ffe0ffe2edc4e18811882e13350eeb4e5f62e12edc4a3f0edc2e561121eebd2023ccf201e2553328112e23e622664e56627e6113e24e5f661e1bffe22dc3e56114e21e02201e21e65e0dc0e2d0e23cfe0e4d42e02200e23e01e22e4a3e051df221e0bb221eda220222e0da6e59a000e2d222e8f0e22dbfda2e23cfe0e5d550c0c00201e20e09ebb2d4d922e08b0209940e61e22e4a60025ebb12d23ccf21244d2d6448b8b1e08b8b2e08ebb1e21e42e02e6f2022b6fe002e8fda21e62201e21e61e21e4a0c0c0021e0bbbb3e6fcfe1e261e22e4a60023e02e8f22516f221e0220223e06e57e0d22b1fe06e52a003a3a0e0da1e2da227e5b3e2dfe4faf9b2dfe2dfe6e11e2dfe1e5b0e9b45ef0a0a1e2dfe0a1181e5b0e9b3c7f9b9b1e2dfe811831df0a0aa2fe1e5b2e9b473f0a5e2dfe881e11e83e5b00a3cbf3d0a030a5b0e9b473f2e0a506f5b0a1e2dfe5b5b0a0a4f9f0a2dfe4f3f0a10a0a4edf0a81e0a10e0a114e0f0a0a4cbf0a3c6f0a177f1e14abf5b0a0e5b0e0a2dfe2dfe0a0c0c002a2e0a3caf0a00e145ff1e60a0a473f64e9b505f60a095f664366ea660a0a3a60662a62a4f2f61664ecf6887e611d6604dff664caf6a4fe9b9b50df505fbcd0e16fed3e16fed3a2a3ad2a4f1f3a2a2a3a4eef4ebf2a2a1e16feddd505fdd0e2a1e16fe2a,0xf9e18a1e1ce8a95a95a0ecad2ecad1eca1a1a8a1a6e8a21fe24f7f20eca53cf1eca2ffe0eca8a8a1a1a292920eca52ff2eca8a8a1a1a2e221fe21fe525f2dd12ca53cf548fe48fed28a8a1e1a2e8a72323f2d27210fe10fed54fbf910fe10fe0ecadcaca53cf2ecadcaca2ffed1eca1a1a8a1a8a1a1a8a8a1a1a6e8a0a0a50a52e1ad2eca4b4f0eca0a0a1a1a59421f910fed5791e7f9755538f4eca8a8a1a1a8a50a0a50ecad2ecad32e48a1a6e8a424f6f20ecad0eca4b6f0eca8a8a1a1a21e71a8e70e1a77326f2e710e7d0e7ca7747fe47fe778a8a0e1a0e7d0e7d3e712fe12fedaa408f912fe12fe0ecadcaca72ecadcaca4e71a1a8a1a8a1a1a8a8a1a1a7e8a12fe526f4f5f12fedaa323f91e7f9daaaad2eca4b5f0eca8a8a1a1a8a97972e1a71eca2e7a1e1a7325f97917df70e8ffed8ffe8ffe3a5e2a88dd11e8ffe0e2a880d00e8ffe2e0321f01e6f03abe2a5e3a113e1a04ee80e1a04ee81e14e82e1a4b3f6e81e14e89e1a320f5ae6fe5a13ee19e1a8e102ee1ace2a8e1a2e21102d17ee1de1ace19e1aae2a9e1ad2e10131ff6617bf11ee15e1a8e10aee1ad0e1d4e101ee1a90900e2a8e8c1edb2e1812e80e8c4e8f8c8c3e54b2f0edc881e121e8c52d1e2881122246f2217af29b4e8f8c1a5d2d51a2114adfdc523f3edc0e81e12e8722ecf251af2721e5b22d5512e2111e24abf5b20edcbffe4e58114e249,0xe0afebedb2eca7edb0e0afe7edb3ad1188112ad881188117e8dd4bcf9461f9dddbdb573f956df3edb114bdf0e0afe88118d9443d0f944dbdb568f4562f4edb0e0afe8811494943edbd4edb7e7b330c0edb56af4edb6efe336efe0c7b7b0c0edb561f3e4933497b7b49494db56af93ffe3ffeddb134bcf9d3190c0c1e7b0c0c2e432bf9d94456afdbdb3cfed2edbd337fe37fe461f637fe37fe0edbd5edb3ad7b7b0c0c7b7b2ad0c0c6e7b333e0cd1edb2e63337fe67b7b0cd9441ecf60e4567f5edb933497b7b49664e4d4401ee00e4d3e49afe339afe0e00c0c03ee032ef5e450fe0e00afe0afe1e0dd1e02a2e03a2e0d0e0d3e01e75e464fe64fe3d0f3e4d7e40c0c00e46e7b330c4432bf41ecf1e4d5e464fe3364fe0c000c02ee40e7b0032df2e41eca54ef8cca7e10e8c114baf0eca881181e8c0eca88118329f24bf1ebf181f8c08eeca0edb3e8cd181d6e8dddd0e8c114b9f0e0afe88118dddd1e8c0e0afe88118328f24afbdfe180f1a3e8c4eca2edb2e8c2edbdd1188116ad883e18814ecadd525f94fbf9dd1e8ccaca546f953ff1eca4b8f0eca88118d979408f9791e8ccaca53af9533f3eca881189249f9fdfe0e6a1edb2e8cd8cca2e8cd0e1d116a0e8c116a1884adfddd10e8c4f8f8c8cca545f53efca6a1188dd11e8cca539f532fca6a116a327f248f1e9f17ef9e11e1a4e17afe01ee1a7e18a1e15e8a4b7,0x24ef1f3f186f9e3a3e65fe1e3a1e65fe1e2afe1e00e65fe2e5a337f01f2f009ee3a4e165fe65fe3e13e2afed12afe4e15e2afe54df12afe2e1597f1593f3e1503f1e14c1f1465f111a1a331a110057ef6e1003d4f111a1a330336f01f1f02a0eee19e2a3e6a03ee2a1e6a1e26fe5e2a1e6a1e26fe3e2a335f24df1f0f185f4e15e6a3e26fed126fe4e15e26fe54cf126fe0e13a08ee1596f1592f3e1502f1e14c0f1464f118a8a338a3e1582f157df6e13f7f13d3f118a8a338a3e1334f24cfe8fe184f15ee14bff1e10a0addd638fe9e138fedd38fe1e1333f66183fae12a2e1771e1dd9e1eb11771e1dd6e12edc1e5cd330e15c5c3354bf0e3d1e1d8e131e1501f133113311331eb339b9b3eb3e30e84e103d05b3dcdc30e15b2e32e9b5e05fed330e105fe05fe33eefe330e13e8d1e1dae131e19b9b331d330133113300ee1549f1d02ee1500f4e1463f0e5d2d556e16a7e12a2e1771e1dd9e15b6e13d2f22e4a0e12e21102dde1d1405ee14bef1e149949e100e10e4d0d42e09090ae12a2e1771e1dd9e1d0e1d0e1fb4e10e15fe3e4d15e4548f0e32e0d6e133114fff1330e18e0332f0fb33fc00fb3e30e82e1d0d2e015fe15fe30e13e02efc5e1afed330e11afe1afe33547f330e13e8d1e1d5e1d33d133114fef1333e101e1330e1331f182f1edb7e11edb0e0afe881181e40e0afe3cff0afe8811432ff4e7fe40eca1,0xee3a0e6a0e26fed26fe26fe2e2a3a3aae2a115d4f5c7f10e2a510f2a2a1e26fe0e2a115b9f5b1f11e2a1e26fe3e2a347f253f1fcf18df0fee15d3f6e150ff150ef113e3c9e11e3c1e1346f6618cf2e16a2e12a0e13e3cd3c9e1eb11d01e1dd1e10edc1e5cdd0e5c3e5bd0e1d1152df1e5b0e5c88d15c6f3110e5b50df5b5b1e5c81185bef135acf311e5b1e5c8118345f252fbefe18bfeb5c6f34a0f5bd5b5e5c2a2ad8113a3ad12e80d33df3dd035c6f5b3468fdebeb0e9b8e05fed333eeb3ad1188112ad88d0e1d1152cf1eeb0e05fe3e8d315c1f10eeb505f661e05fe6118dd061f9f60d13311eeb1e05fe8118344f6618af4e1d1cb0cee1d2e150cf150bf113ecb4e12a2e1bc2e13ecbdcb9e15b2e15abf3e11ecb1e1343f251f1f6f189f1101d3e11eab0bee1d4e150af111eab2e108e12eab2e0342f01f5f08e13eabdab9e1d0e1d0e1fb1115fe2e4d447e0d7e0883310e0509f3e40e08803ee0341f2e0fb003eff8e42a2e03a2e0d0e0d6e03d7fdfbfb0efcae1afed0e1afe3efb3ad0088002ad88d0e1d1152bf1efb1e1afedd33df31f9f3dd1d33d10efb508ffbfb1e1afe8003e80016e4000e100340f33ff01f4ffefe015ee1507f3e46e105ee48e1db2e4d49e0d0e0d3e08eca5edb0afe0afe4e12e85a3f4e15a2f00ee1d33d11598f1594f3e1504f1e14c2f1466f4e1d33d11583f157ff6e13f8f13d5f4e1338f,0xedb54efd8c8c0e0afed181d85ddf0e15dcf1152ef1e8cdddd15d7f5d6f5cbf5c2f10e8c512f8c88118dddd15baf5b5f10e8c88118349f254f1fef18ef0e65fe0e2afed2afe2afe2e3a115d5f5c8f10e3a511f3a3a1e2afe105b2f2e01e2afe348f01fdf02a05]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 297 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 263 [0x50d10243610243661024536710253296102528363a1024537102453fc781d10245371024545d37aa102453710245377881024537102457937591024537f2d10245371024a4537132d024537e2d10245371024532b75c1024537102459837e1d102453795d10245371025b453702e1024537181024537191024537104824537681024537]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 297) (nx := stop_x_8) (dH stop_P 303 1749 [0xa6a3ad3e6a1e47fefbddfbdd183fd8afeddd6ad1ebc0e47fe76add6afb7d72e6a7bcbc3e76a94fe71a4f1a3f718bf18af7f7fe134f79e2a3e6a01ee2a1e6a1ec0fe0e2ad3e2a0e6a2e73a72e2a189f7b3fe72e2a8e6a2ec0fe3e2ad0e2ad0e2aae3a2e7d77ce3a11dd6a1e75e3a2e7d5e73a7e75e3a6a0e7d5e73e3ad0e7d3e77e3a2e57fed57fe57fe7e3ad0e3a6a6a4e57fe04ee3a11dd6a1e57fed2e67fed67fed7e3a11d7dd71e57fe772a2a3e67fe77fefe7ccfe79e2a3e6ade2a1e6a1e71e5bfe9e72e5bfe3e72e2a5e6a5e73e5bfed0e7d3e7dad0bdd0b0e18fed2e18fed18fe18fedaddda0bdd0b1e18fedaddda0bdd0b1e18fedddddad7dd70bd7dd73e18fed7d716bf77cbfe9ffe77dadadddddada0b0bdddd0b0b3e18fed18fed0e18fe5bfed67fed67fed5bfed0e744fecbfe9ffe0d1cdd00e7d2e7d772e0d01c0e744dddd01cdd1c1e7d00dde7d3e7bb0e7d0e7bcbc1e7dd1e744fe2e7d2e75bfe0e767fe0e744fe2e7bbd2bdd2b0e44fed2e44fed44fe44febbddbb2bdd2b1e44febbbbddddbbbb2b2bdddd2b2b5e44fe5bfed67fed67fed5bfedbbddbb2bdd2b0e44fe7dddd0e7bb7d72b7d2e7d7d7cbfe18fe9ffedd779efe770d4cdd00e7d2e7d772e0d010f4c0e744dddd00ef4cdd4c1e7d010f010fd0e7d2e7dde7d4cfe4cfe6c0e4cfed0e4cfebc0e4cfed8e7d5bfe1e4cfed67fe1e4cfe18fe2e4cfe,0xbc3e2ffecaca6a6a3ad3ad2e6a7d183fddd7debebddddebeb0ebcdbcbcbefebcbc0e48fed7e48fe3ebceb6ad6a3ad6a6a3ad3e6a1e48feebddeb2e6ad1ebc1e48fe6ae7fe1e7f6aeb1e1fa7feebdd7d8afed7d1ebc0e48feca6a1b1f1a9f6a194ffbfe14eff4fe9e2a3e6ade2a1e6a1e80fe3a1edf6e2a1e6a1e80fe0e2a1a6f2a2a193fd9fe14df137f2e2a8e6a2e80fe3e2a0e3a70e2ad0e2a7e3a2e6dfed6dfe6dfe02ee3a11dd6a1e6dfe3ad5e3a1101b9f6e5a192f014cf05e3a6a0e3ad0e3a2e6dfe3e3a0e2a70e3adae3a2e69fed69fe69fe7e3ad0e3a6a6a4e69fe04ee3a11dd6a0e69fe5a2a2a3e3ae6fe1e3a1101b8f2e5ad2e3a73a1b6f2e3afffe014bf09e2a3e6a01ee2a1e6a1e8efe2e2ad3e2a8e6a2e8efe3e2a3a3e2a1e6a0e8efe00ff1e2a190ffafecefeaffe2a2a72ad0e2a7e6c2e7d772e3a2a3a2a1e71e6c15fedd15fe1e72a3a3a2a2ace70e3a7718ff2e76c776a0e7d8e7d2a1e7d3a1e7d0e7d6e7d0fcfc1c9fdfcfc3e6c5e50fe1e6c2e50fed50fe50fe3a3a2a2a3a3a2a3e02a3a2a1e50fed0dbfed92fedd01e6cfcddfc0e50fe72a3a3a3e2a71e6cfc7dffe1e7000e3a0018ef18df7cdfe135f70ebcdbcbc0e7d773ebc0e02e6a0e744dd01ebc1e76a006a1e76aae71a5f7718cf2e73a0e7d0e7bc7e72a0e73a0e7d0e7d3e7fbfbddddfbfb0ebcdbcbc0e70e47fedbe47fe2ebcfb6ad6a3ad6,0xca6ad2e6a8c95fe21ef8ccaddcaca211f0ebc6a6a1f0fbdfe6a8c1e3f1d9f8ccaddca0ebc6a6a1b3f1acf6a19cfa3fed6fe13ff1e2ad2a6a5e2a3e6a02ee2a1e6a1e044f5e2a1e6a0e044f2e0defe0d5fe02a6e6a3a3a2a2a3a3a2a2a2e3a2a2a3a3a2a2a3a3a2a2a3a3a4e2a1e3a6e2a2e6ffe4e2a2e6ffed6ffe6ffe02ee2a1e3a3e2a11210f1fcf6a0e6ffe5a2e2a1e3a3e2a1101c5f6e5addfe0d4fe09e2a8e6abe2a1e6a1e7afe5e2a1e6a1e7afe1e2a199f7efed3fe13ef2e2a3e6a2e7afe3e2ad0e2ad0e2a70e2ad0e2a9e3a1e6a2e3a4ea9fe04ee6a7e3a6a1e3a4e6a0ea9fe5a5e3a6a1e3a3e6a6e5a7ffe0a0fe07e6c2e3cfed3cfe3cfe2e3a2a3a2a1e3cfe0e6c219f0e6cdc20ff1f9fdc1e3cfe2a1e3a2a1e6cdc1d0f1c2fdc1e3cfe2a3a3a2adcfe173f172f88feb1fe13cf6c219f6cdcdc20dfddddcdc3e3cfedbdb2a2a1e3a2e2a7ddbfeddd7d219f6c6cdd9b9b200fd9b9b1e6cd6cd6c6c5e3ffe1e6c2e3ffed3ffe3ffedd3a3a2a2a3a3add2a2a2e3a2a3a2a0e3ffe3e2ad1e6c9b20ef1f8f9b1e3ffe2a1e3a2add7d92fed7d1e6c9b1cffe1fe9b0e3ffedb2a3a3a2ab7fe171fa2fed0fef6fef5fe0ebcdbcbc0e2ffed3e2ffedbc0e2ffe5b6ad2e6a1e2ffe5bdd5b0ebcbefe0ebc1e2ffe6ae8fe1e8f6a5b1e2fbbfe5b0ebc1bafbcbc1e2ffe6a1b2f1aaf6a195fdafecffeb0fe5b5bdddd5b5bbcbefe,0x7e6c1e96fe1e6c1e96fe2a3a3a2a1e6c0e96feca2a3a3a2aa5fefcfed8fe143f6c06eebc0e1dfed1dfe1dfe3e6cd3a2a3ad2a2a231f1e6c1e1dfedddd0e6c220f6c6c1e1dfe2a3a3a2adddd1e6c1e1dfe2a3a3a2a19ffb6fed7fe142f6a3e6c5ebc3e1dfeebfed1e1dfe1e6c5e1dfe237fbc1e1dfedd3a3a2a2a3a3add0e2a6a0e6c0e3a2a2a3a0ebc1e1dfed120dfd200fdd10e6c8dfe6c6cbcbc213fbc1fef0ebc1e1dfe2a3a3a2ad17d1c9fd711e6cbcbc1d2fbcbafe0ebc0e1dfeca2a3a3a2ab9fe177ff9fecafe0e18feddb0afeebfeddb2e6c3a3a2a3a2a2e3a2a3a2adbdddb1e6c0afeeafe1fdf0afe2a3a3a2adbdddb1e6c0afee4fe1c6f0afe2a3a3a2ab8fea4fe8bfeb2fe8cdcaddca0ebcdbcbc0e18fe8c6a230f6a]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x1024536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (dH stop_P 303 56 [0x6cdbcdd6c0e56fed2e56fed56fe56fe6cdd6cbcddbc1e56fe6cdd6cbcddbc1e56fedddd6cdd6cbcddbc1e56fedddddddd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 506381210675052390
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 7]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 11) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127230__k13

theorem PEqualNP.Outside.V_meta_127230__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506381210675052390 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506381210675052390 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127230__k13.upper, PEqualNP.Outside.V_meta_127230__k13.lower⟩
