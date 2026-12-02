import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127223__k13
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
def WT : Nat := 0xffffffffffff4040fffffffff0f0f0f0fffffffff0f0c0c0ffffffffd0ffd0d0ffffffffc0d5c0c0ffffffffc000c0c0ffffffffbfbf0000ffffffff99990000ffffffff91910000ffffffff6e6e0000ffffffff2f2f0000ffffffff1f1f0000ffffffff00d5c0c0ffffffff00c00000ffffffff00770000ffffff30ffffff30fffff000fffff000ffffeeeeffffeeeeffffeeeeffff0000ffffeaeaffffeaeaffffcc00ffffcc00ffffb3a0ffffb3a0ffffaa00ffffaa00ffff8080ffff8080ffff3f3feeee0000ffff3030ffff3030ffff2200ffff2200ffff0000ffffaaaafffcfffcfffcfffcfffcffccfffcffccfffc0000fffc0000fff0f0f0fff0f0f0ffcfffccffcfffccffcfff00ffcfff00ffafffafffafff00ff6eff6eff6e0000ff6eff00ff6eff00ff660000ff660000ff4cff4cff4cff4cff44ffeeff44ffeeff44ffccff44ffccff44ff44ff44ffccff44ff44ff44ff00ff44ff00ff44ff00ff3fff3fff3fff00ff3f0000ff3f0000ff30cc00ff30cc00ff2aff3fd500c000ff2a3f3fff000000ff22ff22ff220000ff22ff00ff22ff00ff20ff20ff20ff20ff0cfffcff0cfffcff0cffccff0cffccff0affaaff0affaaff00ffffd500c0c0ff00ffffc000c0c0ff00ffff00000000ff00ffa0ff00ffa0ff00ff88ff00ff88ff00ff6eff00ff6eff00ff50ff00ff50ff00ff44ff00ff44ff00ff30ff00ff30ff00ff2eff00ff2eff00ff22ff00ff22ff00ff00ff6eff6eff00ff00ff2eff2eff00ff00d500c000ff00ff00d100d100ff002200ff002200fcfcfcccfcfcfcccfcf0fcf0fcf0fcf0fcccfcfcfcccfcfcfc00fc00fc00fc00fafaaaaafafaaaaafaaafafafaaafafaf3f3f300f3f3f300f0fcf0fcf0fcf0fcf0fcf0f0f0fcf0f0f0f3f0f0f0f3f0f0f0f0fafaf0f0fafaf0f0f0f000000000f0f0e0e0f0f0e0e0f0f0d0d0f0f0d0d0f0f0a0a0f0f0a0a0f050f0f0f050f0f0f030f0f0f030f0f0efefefefefefccccefefefefefef0000efefaaaaefefaaaaeeeeeeeeaaeeaaaaeeee2222eeee2222eeee0000eeeeeeeeeecceecceecceecceeaaeeeeeeaaeeeee0ffe0e0e0ffe0e0e0e0f0f0e0e0f0f0e0e0e0e0e0e0c0c0e0e0e0e0e0e00000e0c0e0e0e0c0e0e0e0a0e0e0e0a0e0e0dddddddd00dd0000dddddd00dddddd00dddd5555dddd0000ddccddccddccddccd5d5f5f5d5d5f0f0d5d5d5d5d5d50000d5d5d5d5c0d5c0c0d500d500d500c000d0ffd0d0d0ffd0d0d0d0f0f0d0d0f0f0d0d0d0d0d0d0f0f0d0d0d0d050d05050d0c0d0d0d0c0d0d0cfcfcfcccfcfcfcccfcfcf00cfcfcf00cfcccf00cfcccf00cf00cf00cf00cf00cf00cc00cf00cc00cf000000cf000000ccfcccfcccfcccfccccfcccccccfccccccccffccccccffccccccdcdcccccdcdccccccccc44444444cccccccc00000000ccccc0c0ccccc0c0ccccaaaaccccaaaacccc8c8ccccc8c8ccccc0000cccceeeecc88cccccc88cccccc55cccccc55cccccc33cccccc33ccccc3c3f0f0c3c3f0f0c0f0c0f0c0f0c0f0c0e0c0c0c0e0c0c0c0d0c0c0c0d0c0c0c0c0c0c0ffeeffeec0c0c0c000c00000c080c0c0c080c0c0c000c0c0c000c0c0bbbbbbbbaabbaaaabbbbbbbb00bb0000bbbbaaaabbbb0000bbbbaaaa00000000bbaabbaabbaabbaabb00bb00bb00aa00bb00aaaabb00aaaabb00aa00bb00aa00b3b3b3a0b3b3b3a0b300a000b300a000b0b0f0f0b0b0f0f0b0b0b0b0f0b0f0f0afaf8c8cafaf8c8caeffaeaeaeffaeaeaeeeaeaeaeeeaeaeaeaeeeeeaeaeeeeeaafaaaaaaafaaaaaaabfaaaaaabfaaaaaaaaffff00000000aaaaeeee00000000aaaaccccaaaaccccaaaaaaaaaeaeaeaeaaaaaaaa80808080aaaaaaaa00000000aaaaa0a0aaaaa0a0aaaa0000ffaa0000aaaa0000aaaaeeeeaaa0aaa0aaa0aaa0a0ffa0a0a0ffa0a0a0f0a0a0a0f0a0a0a0aaa0aaa0aaa0aaa0a0a0aaa0a0a0aaa0a00000a0a00000999999999999cccc8caf8c8c8caf8c8c88ff888888ff888888dd888888dd888888bb888888bb888888888888cc88cccc88888888aa88aaaa888888880088000088880000888800008080f0f08080f0f08080a2a28080a2a280808080f080f0f080808080c080c0c07f7f3f3f555500007f7f0c0c7f7f0c0c7f7f00007f7f00007777777700770000777755557777000077772222777722226eff6e6e6eff6e6e6e6e6e6e6e6e40406e6e6e6e6e6e00006e6e00006e6e00005f5f4c4c5f5f4c4c5f5f0f0f5f5f00005555101055551010550055005500550050f0505050f0505050500000505000004c5f4c4c4c5f4c4c4c5f00004c5f00004c4c4c4c0c4c0c0c44ee444444ee444444dd444444dd444444774444447744444444444400440000444400004444000040ff404040ff4040404040406e6e6e6e3fff3f3f00ff00003f3fffff3f3fc0c03f3fc0c03f3fc0c03f3f3f3f001500003f3f3f003f3f3f003f3f30303f3f30303f3f0f0f3f3f00003f2a3f3f000000003b3b2a2a3b3b2a2a30f0303030f03030303330003033300030003000300030002fff2f2f00ff00002f2f00002f2f00002aff3fff00d500c02aff3f3f00ff00002aff2aff2aff00002aff2a2a2aff2a2a2a2a08082a2a0808232323232323000022aa222222aa22222222ff222222ff222222eeee2222eeee222233222222332222222222aa22aaaa2222222222220000222200002222000022002200220022001f1f1f1f1f1f00001f1f00001f1f0000151500001515000011115555111100001111444411114444101010101010f0f00f0f3f3f000000000eee0e0e0eee0e0e0c4c0c0c0c4c0c0c0c0cfcfc0c0cfcfc0a0aaaaa0a0aaaaa0a0a0e0e0a0a0e0e00ffffff00d5c0c000ffaaaa00ffaaaa00ff00ff00d500c000ff00ee00ff00ee00ff00ea00ff00ea00ff00e000ff00e000ff008000ff008000ff006e00ff006e00ff006600ff006600ff003000ff003000ff002f00ff000000ff002e00ff002e00ff002a00ff002a00ff00006eff6e6e00fc00cc00fc00cc00f300c000f300c000dd00dd00dd000000d5d5d500d5c0c000d500d500d500c000d5000000d5000000cfcccc00cfcccc00cccccc00cccccc00bf00aa00bf00aa00bbbbbb00bbaaaa00b300a000b300a000af00af00af000000aa00aa00aa00aa00990000009900000091000000910000003f003f003f000000030000000300000000ffff000050500000ff300000ff300000ddcc0000ddcc0000dd000000dd000000c0c00000eeee0000aa000000aa000000a0a00000a0a0000088880000888800005500000055000000505000005050000044440000444400003300000033000000303000003030000022220000222200000000ffff6e6e00000000ffff2e2e00000000ffff000000000000ff6eff6e00000000ff2eff2e00000000bbbbaaaa0000000000006e6effffffffdddd0000ffffffffd0d0d0d0ffffffffc0c00000ffffffffafaf0000ffffffff80808080ffffffff77770000ffffffff40404040ffffffff00ff00c0ffffffff00f00000ffffffff00cc0000ffffffff003f0000ffffffff0000c0c0ffffffa0ffffffa0ffff5f00ffff5f00ffff2a2affff2a2affff0f00ffff0f00ffff0000ffff6e6efffcff00fffcff00fffcccccfffcccccffdcffdcffdcffdcffaeaeaeffaeaeaeff6e0000ff6e0000ff44ff44ff440000ff30ff00ff30ff00ff2eff2eff2e0000ff22ffaaff22ffaaff22ff22ff22ffaaff0cff0cff0cff0cff0c0c0cff0c0c0cff00ff00ff000000ff000000ff2e2e2efcccfcccfcccfcccf0f0fcfcf0f0fcfcf0f05050f0f05050f0f03030f0f03030f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0eeeeeeee00ee0000eeee4040eeee4040eeee2e2eeeee0000eecceeeeeecceeeeee00ee00ee00ee00e0e0e0e0e0e0f0f0dddd4444dddd4444d5d5c4c4d5d5c4c4d100d100ff2eff2ed0d0d0d0d0d0c0c0d0d0d0d0d0d05050ccfcccccccfccccccceecccccceecccccc00cc00cc00cc00c4c4c4c4c4c4c4c4c0f3c0c0c0f3c0c0c0f0c0c0c0f0c0c0c0c0c0c0c0c0eeeec0c0c0c0c0c00000bfbfbfbf00bf0000b0b0a0a0b0b0a0a0afafafafafafaaaaafa0afa0afa0afa0aaafaaaaaaafaaaaaaaaffaaaaaaffaaaaaa00aaaaaa00aaaa55aaaaaa55aaaaa0b3a0a0a0b3a0a0a0a0a0a0f0a0f0f0999900009999000088aa888888aa8888888888aa888888aa8888888888880000888844448888444480808080aeaeaeae7f7f7f7f507f50507f7f7f7f407f40407f7f7f7f007f00007f7f40407f7f404066ff666666ff66665f505f505f505f505555cccc5555cccc50ff505050ff505050735050507350504444eeee4444eeee444488884444888844444444cc44cccc40554040405540403f3f3f3f2e2e00003b3b3f3f00000000333333330033000033333030333330302f2f2f2f002f00002f2f2f2f000000002e3f2e2e2e3f2e2e2e2e00002e2e00002222888822228888222222222222eeee0f0f0f0f0f0f00000f0f0f000f0f0f000c3f0c0c0c3f0c0c0c0ccccc0c0ccccc0aaa0a0a0aaa0a0a00ff00f000ff00f000ff004000ff004000fc000000fc000000f000f000f000f000c0000000c0000000bf00bf00bf000000bf000000bf000000bb00bb00bb00aa00770000007700000000bbbb0000aaaa00006e6e00006e6e00005c5c00005c5c00000000ff2e2e2e00000000aaaaeeee0000000000002e2effffffffc4c4c0c0ffffffff00aa0000ffffe0e0ffffe0e0ffff3300ffff3300ff5cff5cff5cff5cff440000ff440000ff40ff40ff40ff40ff2eff00ff2eff00ff220000ff220000ff00fffcff00fffcff00ffc0ff00ffc0fcfcf0f0fcfcf0f0f5f5f5f5f5f5f0f0f3f3c0c0f3f3c0c0eeeeaeaeeeeeaeaee2e2e2e2e2e2e2e2e0e0c0c0e0e0c0c0dddd8888dddd8888dd00dd00dd00dd00d5d50000d5d50000d500c000d500c000cc44cccccc44cccccc0ccccccc0cccccc0c0e0e0c0c0e0e0c0c0ccccc0c0ccccc0c0c0c0f0c0f0f0c0c0c0c0eeeeeeeebbbb8888bbbb8888aaeeaaaaaaeeaaaaaaaafafaaaaafafaaaa0aaaaaaa0aaaaaa33aaaaaa33aaaaaa0aaaaaaa0aaaaa919100009191000088cc888888cc888888aa88aa88aa88aa808080808080f0f0808080808080c0c0777777777777444477774444777744447070505070705050323232323232323230300000303000002eff2e2e00ff00002a3f2a2a2a3f2a2a20202020202020201515151515150000111100001111000010101010101010100cdd0c0c0cdd0c0c0ccc0c0c0ccc0c0c0c5d0c0c0c5d0c0c00ff00d000ff00d000ff005000ff005000ee00ee00ee00ee00dd00dd00dd00cc00d1000000d1000000af000000af0000005f0000005f00000000ffff0000c0c000000000f0f0f0f0ffffffffffffd0d0ffffffffaaaaaaaaffffffff00bb0000fffff0f0fffff0f0ffff2f2fffff0000fff00000fff00000ff2e0c0cff2e0c0cff2e0000ff2e0000fcfcfc00fcfcfc00fafafafafafafafaf5f5f0f0f5f5f0f0f3f30000f3f30000eeeeeeeeeeeeccccdddd0c0cdddd0c0cccccfcfcccccfcfccccccccc44440000cccccc00cccccc00b0b0b0b0b0b0f0f0afafafaf00af0000afafaaaaafafaaaaaaaaaaaa00aa0000aa88aaaaaa88aaaaaa22aaaaaa22aaaa5f5f5f005f5f5f005f5f50505f5f50505f5c5f5c5f5c5f5c5050f0f05050f0f044ff44ff44ff444444cc444444cc44443f3f00003f3f2e2e3333aaaa3333aaaa3030f0f03030f0f02a2a3f3f00000000222222222222aaaa111111111111000000ff00a000ff00a000ff008800ff008800f3000000f3000000bf00bf00bf00aaffffffff00550000ffffffff00330000ffff8888ffff8888ff66ff66ff66ff66ff444444ff444444ff00ffffff000000f3f0f3f0f3f0f3f0f0f0f000f0f0f000eeeeeeeeeeeec0c0d100d100d100d100d0d0c0c0d0d0c0c0ccddccccccddcccccccccccc00cc0000c0c0d0d0c0c0d0d0babababababababaa0a0e0e0a0a0e0e08a8a8a8a8a8a8a8a888888888888aaaa7350735073507350707070707070707055555555005500004c4c4c4c4c4c0c0c3f3f3f3f15150000333333003333330000ff002200ff002200ddcccc00ddcccc00bb00bb00bb0000ffffffffc0ffc0c0ffffd0d0ffffd0d0ffffa0a0ffffa0a0ffff6e6effff6e6effff6666ffff6666ffff0c0cffff0c0cff2aff2aff2aff2aeeee0e0eeeee0e0eececececececececddddddddddddccccd1d10000d1d10000c0c00000c0c00000b3a0b3a0b3a0b3a0aa00aa00aa00aa00a0a0aaaaa0a0aaaa8080c0c08080c0c07f7f7f7f7f7f50505f005f005f005f005454545454545454444444444444cccc44444444444400002a2a0a0a2a2a0a0a0f0f0c0c0f0f0c0c030300000303000000f300f000f300f000d5c0c000d5c0c000cf000000cf0000003f0000003f0000000000006e6e6e6efffffffff0f00000ffff2e2effff0000ffa0ffa0ffa0ffa0ff300000ff300000f000f000f000f000bfbf0000bfbf0000b0b0b0b0b0b0b0b0aaaa0a0aaaaa0a0a7f7f7f7f7f7f0000777700007777000073735050737350504c4c0c0c4c4c0c0c3f3f2a2a3f3f2a2a33303330333033302f2f2f2f2f2f00002eff2e2e2eff2e2e22332222223322220a0a0a0a0a0a0a0a0000c0c00000c0c000002e2e00002e2e00000000aaaaaaaaffffffffeeee0000ffff4040ffff4040ff00fff0ff00fff0fcfcccccfcfcccccf000f0f0f000f0f0eeeec0c0eeeec0c0cfcf0000cfcf0000cc00cccccc00ccccbfbfbfbfbfbfaaaabfbfbfbfbfbf0000aabbaaaaaabbaaaaaaaa2222aaaa2222888888888888cccc445544444455444400ffffff00ff000000ff00002eff2e2e00dd00cc00dd00cc00cc00cc00cc00cc00000000cccccccc000000000000eeeeffffffff3f3f0000ffff0000ffff2e2ef2f2f2f2f2f2f2f2bfbfaaaabfbfaaaaaaaa8888aaaa88888888cccc8888cccc5f5f00005f5f00003333cccc3333cccc2e2e2e2e2e2e00002e2e2e2e0000000000aa000000aa0000ffffffffbbbb0000ff30ff30ff30ff30ff2e2e2eff2e2e2eeeeeeeeeeeeeaaaaeeee4444eeee4444dddddddddddd0000cfcccfcccfcccfcccccceeeecccceeeec4c4c0c0c4c4c0c0c0d5c0c0c0d5c0c07f7f7f7f7f7f404077777777777700005d5d0c0c5d5d0c0c4c4c4c4c4c4c4c4c00f0000000f00000ffffffffcccc0000fff0fff0fff0fff0cccc8888cccc8888c0ffc0c0c0ffc0c0bbbbbbbbbbbb0000b3b3a0a0b3b3a0a0a0a0a0a0a0a0f0f022ff222222ff22220f000f000f000f0000cf00cc00cf00cc00bbaaaa00bbaaaa0000fcfc0000fcfcff6eff6eff6eff6ef0f0c0c0f0f0c0c0eeeecccceeeeccccdcdcdcdcdcdcdcdccccc0c0ccccc0c0cbbbbbbbbbbbbaaaa4444cccc4444cccc00ff004400ff004400d500c000d500c000cc000000cc0000000f0000000f0000ffffffffaaaa0000ffff5050ffff5050ffff3f3fffff0000ffccffccffccffccff00ffccff00ffccc0c0c0c0c0c0f0f0a8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a200dd000000dd0000ff00ffaaff00ffaad5d5d5d5d5d5c0c0ccffccccccffccccaaaaeeeeaaaaeeeeaa00aaaaaa00aaaa5c5c5c5c5c5c5c5c0f0c0f0c0f0c0f0c0000ff000000ff00f3f3f0f0f3f3f0f0cccc4444cccc4444afafafafafaf0000ffffffffd5d5c0c0ffff2222ffff222255554040555540403f3f0c0c3f3f0c0cffff2e2effff2e2ecfcfcccccfcfcccc5555aaaa5555aaaa333322223333222233003300330033002222aaaa2222aaaa0e0e0e0e0e0e0e0e0055000000550000ffffffff50505050eeeeaaaaeeeeaaaaafaf0000afaf00003f3f3f3f003f00008888aaaa8888aaaaa0a0f0f0a0a0f0f0333333333333000000bb00aa00bb00aaffff0000ffffeeeef0f00000f0f00000ffffffff33330000c0c0f0f0c0c0f0f0ff00ffeeff00ffee44ff444444ff44440f0f00000f0f0000aaffaaaaaaffaaaa3f3f3f3f00000000fcfc0000fcfc00008c8c8c8c8c8c8c8c00330000003300000000ffff00000000eaeaeaeaeaeaeaea00bb000000bb000000ff00c000ff00c00000f0f00000f0f055554444555544443f3f00003f3f000000ff00cc00ff00ccddddccccddddcccc00ff00aa00ff00aaffffffffffffc0c0dddd0000dddd0000aaaaaaaaaaaa00000000cccc0000ccccffffffff55550000cccccccccccc000000ff00ff00ff0000ff22ff22ff22ff22ff2eff2eff2eff2ebbbb0000bbbb0000aeaeaeaeaeaeaeae5555555555550000aaaa0000aaaa00004040404040404040ff44ff44ff44ff44ffffccccffffcccc0000eeee0000eeee000000002e2e2e2e2a2a2a2a2a2a2a2acccc0000cccc0000ffff4444ffff4444e0e0e0e0e0e0e0e0fcfcfcfcfcfcfcfc3030303030303030bbbbaaaabbbbaaaa66666666666666660000aaaa0000aaaad5d5c0c0d5d5c0c0eeeeeeeeeeee00006e6e6e6e6e6e6e6eff000000ff000000ffffaaaaffffaaaad0d0d0d0d0d0d0d0ffffff00ffffff0000000000eeeeeeee8080808080808080ffffffffc0c0c0c0ffffc0c0ffffc0c03f3f3f3f3f3f00002222222222222222ffffffff00ff0000555500005555000033330000333300008888888888888888eeee0000eeee00005050505050505050a0a0a0a0a0a0a0a00c0c0c0c0c0c0c0c2e2e2e2e2e2e2e2e4444444444444444eeeeeeeeeeeeeeeeffffffffffff0000c0c0c0c0c0c0c0c000ff000000ff0000ffffffff00000000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaaffff0000ffff0000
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
def s0_T : Nat := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_1 := dS 9 [0xcb32157d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 19 [0xc913317332813311833]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 2 [0xdd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x1233]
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
def s1_d_1 := dS 4 [0x1832]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 24 [0x28133c823318322183311833]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (dH s1_P 0 2 [0xd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 5 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x1233]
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
def s2_d_2 := dS 4 [0x1233]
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
def s3_d_1 := dS 10 [0xa1d22175e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 20 [0x481231723a6d12358123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x1233]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 10995706271387654296
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,128]
def s4_QM : List Nat := [1,2,4,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_1 := dS 10 [0x68d22eed12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 21 [0xc912312d9368123121dd3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 2 [0xdd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x1233]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (dH s4_P 0 4 [0xdddd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 11140386617063807642
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,128]
def s5_QM : List Nat := [1,4,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_1 := dS 4 [0xc912]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 23 [0xc912c9133c912312d931733]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (dH s5_P 0 2 [0xd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 5 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x1233]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 5) (nx := s5_x_2) (dH s5_P 0 5 [0xddddd]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 13744632839234567870
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,128]
def s6_QM : List Nat := [1,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_1 := dS 11 [0x281dd268182]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := by decide +kernel
def s6_d_2 := dS 21 [0x68123121dd32813311833]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (dH s6_P 0 4 [0x1dd]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x1233]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (dH s6_P 0 4 [0xdddd]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 119910169762726314
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,128,256]
def s7_QM : List Nat := [1,4,16,64,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 1 [0xbe]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 163820936154710598
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(71777214294589695,4,[1,2,0],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,64,512]
def s8_QM : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 1 [0x6e]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 619254397835675800
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s9_B s6_B s6_L (by decide +kernel)
def s9_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(17361641481138401520,4,[3,0,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,7,11],[0,1,2,5,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128,2048]
def s9_QM : List Nat := [1,2,4,32,64,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2]]
def s9_d_3 := dS 32 [0x1235a4157d244123ca41239448818344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 2 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 5 = s9_d_3.length := by decide +kernel
def s9_d_4 := dS 28 [0x2812345c81234512183458812345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 5) (nx := s9_x_3) (dH s9_P 2 10 [0xdd10dd12d]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := by decide +kernel
def s9_d_5 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (dH s9_P 2 14 [0x115e01e11e01e1dddd]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 696379718293391786
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[2,0,1],true)]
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
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,7,8,11],[0,2,4,6,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,128,256,2048]
def s10_QM : List Nat := [1,4,16,64,512,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,0,1]]
def s10_d_5 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 3 10 [0x9e03e11e01e11e2]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 9272490169774014638
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,3,[3,2,0],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,7,15],[0,4,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,128,32768]
def s11_QM : List Nat := [1,16,64,256,512,1024,2048,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 1 1 [0xe]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 9475718203972813696
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [128,256,512,32768]
def s12_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 4095 4 12 4096 68736258049 281474976710655 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x6e]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9501614296973214684
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[3,0,2],false),(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[1,2,0],true),(17361641481138401520,3,[3,0,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,1,2)]),(3,[(0,1,2)]),(0,[(3,1,2)]),(3,[(2,1,2)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(2,[(0,1,2)]),(2,[(3,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,6,7,8,9,15],[0,1,5,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,64,128,256,512,32768]
def s13_QM : List Nat := [1,2,32,1024,2048,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 13 13 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[4,2,1,0,3,11,10,12,9,8,6,5,7,25,13,14],[15,16,17,18,19,20,21,22,23,27,28]]
def s13_d_3 := dS 14 [0x1ad2344c8d2344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 13 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 2 = s13_d_3.length := by decide +kernel
def s13_d_4 := dS 181 [0x1214d345123b6e451d82f234550d4fd234550d282f234503dc91245c91277d4512e92f345bde12345123ac2f451277dd94503d6824468277d4468277d34550d682345c968234558277d34550d582345c958244c9582345582d944]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 2) (nx := s13_x_3) (dH s13_P 13 39 [0x1212632151e75070e03e501d692d1e60011001a8800e8]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 21 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 50 [0x3d123451277d34550d12345c912345123d945682344582344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 21) (nx := s13_x_4) (dH s13_P 13 155 [0x40e00b077da070040e030d02200e10e0440e044faea3a3d3caba558a12120e43aa7a33d003a4422d0e1d2dd33039a66a5a6d44d33002112044d0d0e0300e310100202004a0883d099ddd992ad002a1e125e100a0add0a0a1add0d01a3e213e2]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 7 = s13_d_5.length := by decide +kernel
def s13_d_6 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 7) (nx := s13_x_5) (dH s13_P 13 26 [0xd44dd443d3d31442d121d23213]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 9870352142957185274
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s14_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 0 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 10014469530089851642
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s15_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 0 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 10996269229931141274
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(3689348814741910323,4,[2,3,0],false),(18374966859414961920,4,[0,1,2],false)]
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
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(1,0,2)]),(2,[(3,0,2)]),(0,[(3,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,7,11,12,15],[0,2,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,128,2048,4096,32768]
def s16_QM : List Nat := [1,4,32,64,256,512,1024,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 6 6 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,2,0,3,4,5]]
def s16_d_2 := dS 8 [0xeed173d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 6 1 [0x5]) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 1 = s16_d_2.length := by decide +kernel
def s16_d_3 := dS 7 [0xeed1344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 1) (nx := s16_x_2) (dH s16_P 6 1 [0xd]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := by decide +kernel
def s16_d_4 := dS 30 [0x6812345a6d123451231dd455812345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (dH s16_P 6 12 [0x42112123d021]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 4 = s16_d_4.length := by decide +kernel
def s16_d_5 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 4) (nx := s16_x_4) (dH s16_P 6 15 [0x22e19e0111e2dddd1e0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 12609708415564820222
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s17_QM : List Nat := [1,256,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 15 12 4 16 18764998447377 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 0 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 13762647512626151166
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,15],[0,8,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s18_QM : List Nat := [1,256,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 7 13 3 8 78536544841 549755813887 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 := dS 5 [0x12344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 1 [0x8e]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 638017391969350
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (281470681808895,5,[1,3,2,0],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
def s19_Z : List SliceD := [(281470681808895,5,[1,3,2,0],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,6,10,14,17],[0,3,4,5,7,8,9,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,64,1024,16384,131072]
def s19_QM : List Nat := [1,8,16,32,128,256,512,2048,4096,8192,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 := dS 6 [0x123405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0x1ee]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 36173382806438784
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s20_B s9_B s9_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[7,8,9,15,23],[0,1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [128,256,512,32768,8388608]
def s20_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808,0]) (ofL [1152921504606846975,1152921504606846975,32767]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 := dS 6 [0x123405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x1eee]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 37116059408653532
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (14355442858917939,4,[4,0,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (71776119077928960,4,[1,2,0],true) := mkSlice (w := 16) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (12297641735351828480,4,[3,1,2],true) := mkSlice (w := 17) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (67555025218437360,3,[4,0,1],true) := mkSlice (w := 4) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false),(12297829382473034410,6,[1,2,3,4],false),(17361641481138401520,4,[4,3,0,1],true),(14355442858917939,4,[4,0,2],false),(23925738098196565,4,[1,2,4],false),(47851476196393130,4,[1,2,4],false),(71776119077928960,4,[1,2,0],true),(361700864190383365,4,[1,3,4],false),(723401728380766730,4,[1,3,4],false),(1229782938247303441,4,[2,3,4],false),(12297641735351828480,4,[3,1,2],true),(67555025218437360,3,[4,0,1],true)]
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(7,[(3,1,2)]),(9,[(3,1,2)]),(0,[(0,0,2),(1,1,2)]),(0,[(3,1,2),(0,0,2)]),(0,[(0,0,2),(1,1,3)]),(0,[(0,0,2),(3,1,3)]),(6,[(0,1,2)]),(8,[(3,1,2)]),(0,[(3,0,2),(0,1,3)]),(0,[(3,0,2),(3,1,3)]),(0,[(3,0,2),(0,2,3)]),(0,[(3,0,2),(3,2,3)]),(6,[(2,1,2)]),(0,[(1,1,2),(0,2,3)]),(7,[(1,0,1)]),(0,[(3,1,2),(3,2,3)]),(0,[(3,1,3),(1,0,4)]),(0,[(3,1,3),(2,0,4)]),(1,[(3,2,3),(3,1,4)]),(0,[(0,0,2),(0,1,3)]),(0,[(0,0,2),(0,2,3)]),(7,[(0,1,2)]),(8,[(0,1,2)]),(0,[(3,1,2),(0,2,3)]),(3,[(1,0,1)]),(3,[(3,0,1)]),(9,[(0,1,2)]),(7,[(0,1,2),(1,0,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,6,7,10,11,12,14,15,16,17,23],[0,1,5,8,9,13,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,64,128,1024,2048,4096,16384,32768,65536,131072,8388608]
def s21_QM : List Nat := [1,2,32,256,512,8192,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 47 47 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[7,9,10,6,3,11,4,19,20,8,1,16,18,0,14,15],[29,12,13,17,31,2,30,33,37,5,22,40,80,23,25,27],[28,34,48,64,81,21,24,32,36,55,60,69,74,76,77,86],[101,102,111,114,35,49,52,54,56,59,61,63,67,68,70,72],[87,92,95,96,97,98,99,115,119,26,46,50,53,57,58,65],[66,71,73,75,82,83,84,88,93,94,120,121,133,134,135,146],[152,162,169,38,39,41,42,43,44,45,47,62,78,85,89,90],[91,100,103,109,110,113,116,117,118,122,123,126,127,141,142,143],[144,148,149,150,151,153,154,155,157,158,160,161,164,166,168,170],[176,177,178,179,180,181,191,193,198]]
def s21_d_3 := dS 36 [0x8dfed204f2d2cd204631d20c492dd931e04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 47 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 4 = s21_d_3.length := by decide +kernel
def s21_d_4 := dS 528 [0x69fd235dd56e4e235dd5aae12305f2da8d2305f2d7cd23051e82f24051201d37e0508ddc2305fed201d40508db9230515e201d405612387d508dc912051287d5f2f059ae1387d051387d87e05e7d12387d51364d87e051201d64d051236e2f0561236f2f5f2d1230561230c512d90e2f056b1230c5668d230c5d2d6b1d235b1d23e0e056b1d230c522d66825dd5eb93d682056a3e230522d32d68205f2d3c682052cd280d405f2d68230532e17d240517d2473d055bd682305668230c56a4e2305f2d582305633d230533d2359056ae33d2305d72f33d2305d2d6582d95582d9e0e0565820cd95631d2d90531d20c40531d2d931e0531d92dd9405658230c5631d230531d2331e05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 4) (nx := s21_x_3) (dH s21_P 47 20 [0x6a6a11fed66310fe10fe4bbcd82ffe0ed30fed0da]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 56 = s21_d_4.length := by decide +kernel
def s21_d_5_0 := dS 1429 [0x18db923406b92301d40610a80d3406610a28c3610a336d4066123c0e06128cc0e40622d6c91206e7d61230663cc912063c1ee12406c91201d4066bc91230628dc91240661206d3061206d35906e7d123406e7d1206d30612343f2f0612c92f06d306981206d3461206d344a6e7d12305e7d12364d06e9e12364d0612364d0503f612387d0512387d64d069812364d0612364d04a612364d8f2f065bd6123066123fcd065bd123fcd065bd123056a1d23050ae61230642e61230622d612d90693d612d906618d123061280d3406d2d6123d96123d9e0e061230c40661230c561230c0661230c461230c42961230c590642e123406123497e0661230cd9663c12d9066128cd9061ce12d9406981230c466b123d9061230c44a6668d23d90668d230c4066b1d23056b1d23d906d2db1d23406b1d230c406d7d61230667b1230622d66820522d668230693d668205eb668230632d66823063c68ffd24063c68280d4063c2cd240568280d340617d234059817d234066486823066823fcd4066823f6e0566823d90668230c40622d6582306eb6582306ddd658230663c58230658280d340662e58230523e58234062cd2340569858230633d234059833d234066b5823056c9582056582d905d2d582d94065820cd940631d2d940565823d90658230c40631d234056c4d5823067bd582305ddd61230691d6123066122b35e1e612306,0x65cd2305eb65cd2306eb6c5d230622d32d1230661235c2f0661280d3061280d35906f2d12305f2d123406f2d1280d30612344f2f0612d92f80d30655d180d3406180d34e1d06f2d3c123066a8d230563ca8d2306a8d280d34067cdffd234067cd280d3406612336d0612336d59060be12340612347f2f0655d1336d4061336d4e1d0618d16c240698180d3406612301d0608d12305128c01d40608d9812306ded1201d4069812337e06981336d4066dc2305698dc230698fed2340618ddc23406dc2301d4069815e23406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 56) (nx := s21_x_4) (dH s21_P 47 444 [0x70e62efe22dfe604fe728837d302fe00fe1b73abab331c0cfe0bfe8822e622d500e5d52b00afe0263435fe0e544208fe1efe09fed0d090e070e6201ffe229d620d007fe110dfafa1d2b22b288232cfe7d73d01cfe8ab3037731b1b0e70e9771b5c5c1b77b99075c1bddd1b2bfe1b1bd044d090d09abd4904e49b81e420e6d6253ea3db0e830ffe52b62d323cec2b219fefb2b01febc1e32bd24c2cdc220e822d0232fe288d24c88d5020e63c2c28d55d1d46262eaea0eaa04feeaea6a6adea4b0e76a4b776a6a05feaa77caca77aaaa7d5b2dd6b5d5503fe0e21e5d00d0e51e2dd22001e28b9baa9b550d55da55113eda201fe88d50ca72afeaa29fe6dea6622d0b0b5751e2502e20e5051e260cdd1e1dd0011881e20e80e70b0b77ecdc7712fe0e855d55ddccd55d55005d0e0d2bc778bd1d55055000e5d0e10e0268822e6ea1e622e6]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_1 := dS 80 [0x22d61235dd6612a92f30669fd230522d69fd230622d6e4e2306612a5e306eb93d1230661234c2f06]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 56) (nx := s21_x_4) (dH s21_P 101 22 [0x18fe337c6c78822e6aad2aad605fe4288]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5 : List (List Nat) := (s21_d_5_0 ++ s21_d_5_1)
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append s21_l_5_0 s21_l_5_1)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 158 = s21_d_5.length := by decide +kernel
def s21_d_6 := dS 825 [0x22d61230693d612306eb61230632d61230684d61230663c123063c1ffd234071280d34063c1280d3407a8d234053ca8d234063c7cd2340612346d0512ccd340662e1230523e123406e62f234056128c30612336d406698123063c9812340798128c34079816c2340718d9812340712301d4069812301d407ded98123407dc2340598dc2340698b923406123d1d051286e40512a6e405123a6e406b5d234056b1230528d123406610a23063c10a2340710a28c3407123c0e4066c9123063cc912406c998123407c9123404a71206d340612364d0564812306123fcd406123f6e05a1d234056123d90618d123406d2d123d94071230c4061230cd94073c12d9406128cd940698123d9407123d9404a768d23d9406b1d23405b1d23d940661723067b12340612381d051296e405123c2f40566823053c6824053c68234066828c405986823406680a234064868234066823d94066a6d1230665823053c58234065823407dd69858234065823404a6c9582405582d94055823d9406c4d582340658234069d665812306c4d1234066c812306122b34066881230627d123406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 158) (nx := s21_x_5) (dH s21_P 47 1569 [0x7443d3dddd0e58c4e5d50050e255d0e5207fe14fe4dd01ddddd0e5dd1e50100cfe0afe0102202018fedcd55255008fe36fe13fed5220e500252550e00e510e50e1550e10e5ddb2255dbdbd0e010e94e02d21105500509d552202d501211d5522d2e590e50e9551e91e13e9d2e65e05e105ee0d55d5d2e500e51e00e11e93e10e7434fe2277443e71e4d34d4001e1003e41e04e12e905ee305ee0be39e15e32e28e105ee305ee07e274c2c71e27a4e20efaaaaaddaad7aadaadde21ecace21e01eca55d5d52d3e2001e500555e04e515d115fe054e2003e6a1e21e6a0bee01e26b6b0e212210e2110e6b605503e2d2d01e25b5b11e210e5b105511e214e2d5500e5114e0d2218a0e5d1e50e112fe01d5522d2e500e50e0551e01e11e0881e72e22e87a2e60ffe361c2279b2280c78fcfb7cc2260e20e80e64b4bd4b78d4b88d4b6d505500520e04e515d10e200d1e565520e50e20e5d22105d20e0dcb1120e120e10ecb60550221e1d1d0e1d23e3b2252202120e13b3b3e122d2e0b5e107ee015e0d1ebb55d5d1e55e107e1d5e1d5522d2e50ba02e52e02e1dba2e0d1e6003e121220e13e61e01e12211d23e621e63e05e12122e600e1882e21e72e82e21e83e62266d3621e6001e13e22e13e61e04e11e27720e720e68b260e23e722e6266d36d20e6003e61e03e15e077221e72e21e7443e624d3420e40e20e05e41e04e11e2,0x25afe2e25e35021bfe559c158fedd01103dddd33d022028fe4bfedd1e52b03fe2020d7b7b551afe15559fe57fed2e65e09e105ee0d505500522e04e515d15e29950e22e94e5d5d50e005ee305ee0be31e0225e95e05e275575e202fe2e209ee355216fe4e3445503e205ee305ee071e270e226fe76c7456fe425e75e3dd5118c3dd31e027fe4afedd9e00e2429b4470dfe54fe72251fe250fe2e25e320502128fe1201152127fe2053fe0510022155fe0509d54ffe4dfe0cfed120d550044d0e530e5d1e5255046fe52525505055d3210552fe4efe4cfe0d0924fe3dd125d2e65e05e105ee0deb1121d0e10eeb60dd07e210e2d110eacfa9dd9220e17e2de46e26e105ee305ee07e2de46e26e1be3be4222e10e23e105ee305ee05e245fe40bfe45e200fe2e201ee31e244fe50e2557e3059c0e053e226fe41e247449fe42e22e85e320521d050112d1d048fe018c02d55008c2e5d7e4253e151e125fe7741e70c7743fe220e74a2e744d7722fe7d3737d7b220052e07b7b110e00e9d110d0924fe3342fe5220d4d019c22023fe3341fedd1e0422feddd44d1e0dd519c15e0dddddd5e0d4d45a5ad405ee070e44c0e840fe2244a0e420fe880e22e421fe4d3434d1e421fe4d1e40e50509e13c1d1e455da5da1e405ee119fe6e1d2e41e0de403ee00dfe223bfe23afe39fe38fe7c6c440e7474209fe2621ffe1efe62c8fcfb87,0x3347fe3dfe1dfe06feeaea05fe2e3735dfe779a9ad3340efed4d6d0e2d0e73373cfe5c1e73377335efe32a2a0e747d2e7373333fe17fe0e3d0e30e80e470efed733d6d0e2d0e8331cfe833d344331a1a474d4e8340e20e833770e80e2fafa1e74e82e2725fe7c1e21c772240dfe5cfe45bfe]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 93 = s21_d_6.length := by decide +kernel
def s21_d_7 := dS 165 [0x6123053c1234069b123406123407dd6128c3406981234060b123406123404a610a23406c912340648123406123d94061723406991234067a1234066823405a6d123406582340558123406c812340688123406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 93) (nx := s21_x_6) (dH s21_P 47 698 [0x31fecc211fe28b1a1a33d3d3d3d322dd1e2a3300e2001e2a0efe226c1e2a0afe0ba1bfeba01e21e2a04fe1c2002200fe99021e03e2a2e31d06febadd1bad1d0220a0ad2004e2002ee300ee05e21a2e3d34e010e0dbe0d4e31a7e32a3e204e3d2e216e30baba00a4e2dce20c2e2d2e9a000e23e02a002e9a3e03efe2237fe0e9a30e01afe1e010d8e003fe03ee0d2e1ad22d0e1a3310e23e409fe1ab11e21e1a02fe212fc5e15e1a0d06feddd0d0e2d1d1220a0ad211ce3de46e21e15e23a2e4d2e4d01e1dd4e1d2e10a5e1d4e33a6e3d2e207e31a3e214e308fe12b103ee214fe2e1d2e4d22d3e40e27e11a7e400e1dbe116fe00ee1d2e5ad2e03e5ad1d2e40101ee013fe4e0d0e020e03e5ad5a4e04a7e0d1e4550ba09e40be115fe8e1d0e120e13a2e4d2e44a2e1d2e10a2e1d2e4adba2d2badd5e4adba0bad01e4aba1e4d1d2e42e011019919141910ad991199dd119b0100ecfb0e101100d2e41e09e42e011d0e125e41e00e10bee0be39e10a5e12e0a7e11e0a3a2e6d2e6d2e0d0ce13e25e09e12e2be02e0a4e65e0be1d2e8add22d03e8ad22d0e8afa0dd07e0a7a5e0ad2e65e09e106ee90e25e61e07e17a0e1d2e7ad0d01e7ad1d10e7a1d01dd1d1d2e60e0a1e1d2e65e09e10e9110a0a7e60a0a3e07e1d10e25e61e0ae1d2e65e05e13e00a4e12e0a9e1d10e25e65e06e1d2e41e09e45e06e0a9e1d10e25e45e06e1,0x23fe223ffe20fe227c0bfe07fe1dfe3c1e217fe201fe2]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 21 = s21_d_7.length := by decide +kernel
def s21_d_8 := dS 6 [0x123405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 21) (nx := s21_x_7) (dH s21_P 47 35 [0xd2e3adddd1e3adddd1e3adddd0ad0ad1e3ad0ad0add0ad0ad]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 39012364779690378
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (56294136361779,4,[3,2,0],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (1080880403494997760,4,[4,0,1],true) := mkSlice (w := 8) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (17294086455919964160,4,[4,0,1],true) := mkSlice (w := 12) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(281470681808895,6,[0,1,3,2],false),(1085102592571150095,6,[0,1,4,3],false),(17361641481138401520,6,[0,1,3,4],false),(3689348814741910323,5,[0,3,2,4],false),(12297829382473034410,4,[3,4,2,1],true),(16557098929935,4,[0,1,3],false),(56294136361779,4,[3,2,0],false),(264913582878960,4,[0,1,3],false),(217020518514230019,4,[0,4,3],false),(1080880403494997760,4,[4,0,1],true),(17294086455919964160,4,[4,0,1],true)]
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
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(2,[(1,0,1)]),(2,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(1,[(2,0,1),(1,2,4)]),(2,[(2,0,1),(1,3,4)]),(9,[(3,0,1)]),(9,[(1,0,1)]),(1,[(3,2,3),(3,1,4)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,7,8,11,12,15,17,19,23],[0,2,4,5,6,9,10,13,14,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,128,256,2048,4096,32768,131072,524288,8388608]
def s22_QM : List Nat := [1,4,16,32,64,512,1024,8192,16384,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 20 20 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[9,10,8,6,4,0,2,1,12,13,16,5,7,14,15,22],[18,26,27,3,11,17,19,20,21,29,30]]
def s22_d_3 := dS 9 [0xe6d150e04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 20 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := by decide +kernel
def s22_d_4 := dS 96 [0x11dfce1345d9e1234511db8dc4e23511db8dd4e2351de12345123ec2f451250e73d05c9e123451234af2f511d1216e35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (dH s22_P 20 2 [0x6ad]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 10 = s22_d_4.length := by decide +kernel
def s22_d_5 := dS 192 [0x49e11d1234611d12992f34611dc4e1234679e11d1234611d1d4e2346a9e11d123464fd12340612ba2f340611db8d123550db8d12306126b2f340611dc812346c850d134061234c0d5c81234c0d61250e3406bce12340611d12183461216e3406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 10) (nx := s22_x_4) (dH s22_P 20 88 [0xca33010138a02a2a06a90102a2a0d37aba3a0110d1a1a10110010e01dd330201105ad34005ad0a4a4a0a30a0a4a30a4add1a1a13d010da10d01]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 19 = s22_d_5.length := by decide +kernel
def s22_d_6 := dS 51 [0x11d1234550d1234063fe123406b8d123406c812340612183406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 19) (nx := s22_x_5) (dH s22_P 20 155 [0x8e06e10b0e11e038aea0e3002e13dd3dddd00333e020e00e1fa127a2e32e24e1d445a2e0112e40e3a9940e01e1224d0e4d92e0d00141e100e95440e01e1225ad200d32833d228822442e3d3d5d00d1e81e24422d32aa1e3400d26643e2423e422]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 6 = s22_d_6.length := by decide +kernel
def s22_d_7 := dS 6 [0x123405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 6) (nx := s22_x_6) (dH s22_P 20 32 [0x5d1e53e71e61e5d00272e61e5d00d660e722dd9a]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 9475718599109805020
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (71777214294589695,5,[1,2,0,4],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (56294136361779,4,[3,0,2],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (280375465148160,4,[1,2,0],true) := mkSlice (w := 8) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (361700864190383365,4,[3,4,1],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (723401728380766730,4,[3,4,1],false) := mkSlice (w := 1) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (1229782938247303441,4,[3,4,2],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (18374686483949813760,4,[1,2,0],true) := mkSlice (w := 24) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (264913582878960,3,[3,0,1],true) := mkSlice (w := 4) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_13 : SliceProp true s23_R s23_T (67555025218437360,3,[4,0,1],true) := mkSlice (w := 4) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false),(12297829382473034410,6,[1,2,3,4],false),(71777214294589695,5,[1,2,0,4],false),(56294136361779,4,[3,0,2],false),(93823560602965,4,[1,2,3],false),(187647121205930,4,[1,2,3],false),(280375465148160,4,[1,2,0],true),(361700864190383365,4,[3,4,1],false),(723401728380766730,4,[3,4,1],false),(1229782938247303441,4,[3,4,2],false),(12297641735351828480,4,[1,2,3],false),(18374686483949813760,4,[1,2,0],true),(264913582878960,3,[3,0,1],true),(67555025218437360,3,[4,0,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_13
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(0,[(3,1,3)]),(0,[(3,2,3)]),(7,[(1,0,1)]),(9,[(1,0,1)]),(6,[(0,1,2)]),(0,[(0,0,2),(1,1,2)]),(0,[(3,1,2),(0,0,2)]),(0,[(3,1,3),(0,0,2)]),(1,[(0,0,2)]),(6,[(2,1,2)]),(1,[(2,0,2)]),(0,[(3,1,3),(3,0,2)]),(7,[(3,1,2)]),(9,[(3,1,2)]),(1,[(1,0,2),(1,2,3)]),(1,[(3,0,2),(1,2,3)]),(1,[(1,1,2),(1,2,3)]),(0,[(0,2,3)]),(1,[(3,1,2),(1,2,3)]),(0,[(0,0,2),(0,1,3)]),(11,[(2,1,2)]),(0,[(0,0,2),(0,2,3)]),(10,[(3,0,2)]),(0,[(3,0,2),(0,2,3)]),(6,[(0,0,2)]),(0,[(0,0,2),(1,1,2),(3,4,5)]),(9,[(3,0,1)]),(1,[(1,1,2),(2,3,4)]),(4,[(1,0,1)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,6,7,8,9,15,23,24,25,31],[0,1,5,10,11,12,13,14,16,17,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,64,128,256,512,32768,8388608,16777216,33554432,2147483648]
def s23_QM : List Nat := [1,2,32,1024,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 49 49 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[7,9,13,6,2,10,22,4,11,23,3,12,24,8,1,29],[0,14,33,5,16,18,19,42,20,34,25,26,21,28,30,32],[49,35,51,17,38,67,68,69,70,72,73,53,58,59,62,63],[64,65,74,77,78,79,89,96,36,52,56,57,60,61,66,71],[75,76,80,81,83,84,85,87,90,99,101,106,111,15,27,31],[37,39,40,41,43,44,45,46,47,48,50,54,55,82,88,91],[92,93,95,97,98,103,104,105,108,109,110]]
def s23_d_2 := dS 9 [0x1cd92d293]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 49 1 [0x1ffe]) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 1 = s23_d_2.length := by decide +kernel
def s23_d_3 := dS 59 [0x21d192d2941ad377e29421d68fb29421d6892d294681cd22941cd92d404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 1) (nx := s23_x_2) (dH s23_P 49 4 [0x6b76bd]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 6 = s23_d_3.length := by decide +kernel
def s23_d_4 := dS 314 [0xcde12329512f92f3295c9d114d32951acd14d329512caddad29521d681229521d192d405c912dad29521dc9122951232dd97e51232dde1d568214d3295e6d68232951ad232941ad3477e0521d68229421d68fb40521d6892d405681cd2405e72f23429558214d3295f4e23294e6d5823295d3e23294c8d23294c8d230295feec8d2345c8d234ff2f5b1e31d2d94531d92dd9405b1e31d23453cd2397d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 6) (nx := s23_x_3) (dH s23_P 49 37 [0x221fed0220eda1cdfc8b5a5a20fe2dd6bdd21efe622a2a991dfe0e98a1cfe01e9]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 32 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 670 [0x121a2f34296762f234295123dc2f429664e234295c9d64e2342961acd2cad34603dc9d12329603d1acd232961214d32951214d30296e6d12329550d12cad3296123dad29521d12329521d6812406a2ec9124296120a2f34296c950d123296c9123441e6c912dad406c9123e1d29621dc9124061237c2f4296a1d2342951232dd451232dd429612cadd94296123d9e1d296b1d234295d2db1d23452ee123429603d682329568214d3406682373d295e6d682340650d68232951ad234056823e1d29521d682405c9d582342963cd5823453cd5823429603d582329558234b7e558214d3406f4e23405582373d295e6d5823406d3e2340550d58232955823441e5c8d234055823e1d295c95824295582d94295d2d582d94531d2d9405d2d58234531d2340578d5823d7e578d582329558234d7e5582397de7e558234e7e5582397d29578d2397d053cd1234512da2f345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 32) (nx := s23_x_4) (dH s23_P 49 498 [0x3221e1a1e95e62237766991e61bfe7950e325626abac08fe29c2bcdd22dd1e2db02fe2e322cb2c331e2da07fe20e0a2d22330c2e233fb27c206fe221e34422dd0363290c23923d0fb942d00a0a1e1a1e91e620e3d0e2eb0e20e353d0e29fa991e1a991e61e236652622e61afe1e2db01fe62d221e5a22cb23c22e6ddada21eda0e25a0e2bb7b0e2dda2e2cad1e5a7c5a21e5a22fafa90efa22d5a5addd22a2a99d663e96b2a7550e91e75572a2a5772a2a621e619fe1e202fe3c6226623e6d00e2d5a5a0e1a18fe1e01e2a222c2626601fe20e6d2022d2a2a3e01e97b7b17fe0e290e200fe9224e95522dd21e1dd11007721e2a4e9fafa1b1b995e620e61a2e29922e920e90e20e8a20e8a20e1a8a8a3e200d1a0e0d221e8a0e51a1a0e8a2e20e1d1a0e10e0990e6770e20e92990e6770e2992a2a52e21e93e677661e96b2a72a660e977661e951e60e9771e61e9d2a70e2a660e92a2a0e00e21e011662e90e52e92e756630e966]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 68 = s23_d_5.length := by decide +kernel
def s23_d_6 := dS 617 [0xa2e123429612cad34296c9d12342961acd23429603d1232951234b7e51214d3406862f2340512b92f340612373d295e6d123406b62f234051234403f5123b6e40650d123295123441e5123dad4064fd234051236c2f406123e1d29521d1234061234003f5123cc2f406c91234296c950d123407c91234e1d07481234296a1d23405123d94296d2d12345d2d123d946123d94e1d0768d23d9406b1d23405b1d23d9406172342961234ef2f56823429503d68234066823473d0650d682340655d682340668234e1d066885e234064868234066823d9406a6d12342965823429503d58234065823473d0650d582340658234e1d06c9582405582d94055823d94065823469d578d58230578d5823406582397d055823497d06581234296123469d578d1230512397d05c812342961234c0d5881234296]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 68) (nx := s23_x_5) (dH s23_P 49 1266 [0xb0e20a525220dfe25b2203fe28a5b5b220e0ad83233034201ba110e250e1a9a9a3e20e3a0e22e13e3a0e7d775e05e105ee00e2d0e1a773e21e00e11e3a3e10a0a660a0a0e60ad330a440a0e30e60a0a4e605ee805ee09a9a4e50cfe220afe221e509fe25abc5a262267e57a5e522d1a21a1a2e24e09a1a1a0e53e212d1cb023e1ad1a6e2d22105fe24e022d15fe2210e20eca9a9a20e55e25a5a1ecadca220e5a1e10e4b3e5a0220e10e4b13e5ad1e5ad5a25a5a05a00e21211eba10eba2e219a9a10e54e21e13e3b12e2112e00e1a3e20e12c010e250e1a9a9a3e20e00e22e11e01e1a1e91e60e53e22e97a2e725568c22eb22d559bb22a6c2a25c624c26dd71c5700fe27fc2a70e51e922d1a201e20023e070e1ad53e212d1d023e2ad2a6e2d2210200d22e022d14fe21124e1caca7722d55e22a2a1e1d1223e2ad1e2a22a2a00e2ae1baba0e1bd1b1b5e109ee015e00e0bd0e0bd0e0b1a1e25e10be1d5e10e2d0e1a772e21e1a2e22e06e1d22e00e71c775e0be176e05e11e05e16e06e7d72e22e18b11e7d73e27e18b20e02e7d75e21e12a2a0e7d775e003ee18b0e05e11e7d2a2a2e7d2a2a77e09e122d22e00e177661e92e575751e62e9d572e54470e30e64e9be89e18e58e15e701ee003ee405ee36e3a3e08e17766996650e60a0e7d572e54332e650e705ee8ae08e177660a0a6655751e63e54470e30e6220a0a0e7,0xe31e2330e2310fe22e5220e62e2b1e20a2d2d522e533233661e3224465e312fe2dfe360efe60ad0a55e63330fe1e30aea1e359c0e0a4eea622633d5d2e50e3d2ffe30a330a0a2e30a440a2e36220a2e52e92336d33d6226ab3360cfe0e68c6ab6ab616fe4432e42efe5e405ee862269e50c2e544dd435530e4003303e20bfefb50503e45e05e107ee03e80e38e25e3a5e09e3442e311fe2e362267e30afe0e6eb6ec6ec633d3e32223fedb4e31122133155105ee309ee03e42e0ae805ee04435531e41e0229e0233dea330a0ffe220a7b33909fe7b22bb1e90a0a2e42cfe2235e405ee82afe220a9e504fe2e522d1a21e1a5e2322129fe252522121223e45e05e105ee03e89e35e1523e121e17e32bfe8e30e4dc0acc0a5e3bcfa9fa6c2e922d3e328fe2ac2d227e31440e120e522be8be16e56e1221e0a3e25e1523e121e10a0ad0e60ffedc20a1e65c66d3364460e31e622e6d110ad0d13a232330dd014334431e1a0a0a20a0e20e9d332422331e20e0a27fe99550e90e7d775e09e105ee00a223322dd2422331e2d2e2cc660e20a5252224fe27224c29665e85b220a5e53c2e501ee83e25b5]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 67 = s23_d_6.length := by decide +kernel
def s23_d_7 := dS 175 [0x123429503d12340632e123406123473d061277d340650d12340655d1234061234e1d06185e23406c912340648123406123d940617234064ae123406b8d1234066823405a6d123406582340558123406c812340688123406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 67) (nx := s23_x_6) (dH s23_P 49 723 [0x22fe58b56b1e4d2b441e1a3302e438831e40223a3a8800e43a449c0e0bb3a3a03a06a6a1e4d54e40e310e4d0e4d11e44a4a1e48e30ae305ee06e32e010e0d8e09e3d8e3443e302e3d2e312e302201e34a34a2e3d3003a2e307fe0e004fe3a3a03a03e41e02e4006a6a1e0d54e41e38831e43e010d0cee01e4dea40e38831e40e0a3312e425fe220a0a8811e406feca227c2e16a6a1e4d54e400e4d0e40e3d11e44a4a1e402ee301ee18c6e18e300e1dbe19e3d8e3d2e306e3443e3110efe10bfe11e34a2e312e30cba1ba6c2e11e43e0a1e41e12e43e16a2e0ad0a4e400e1dbe1fb00ee10e9bd9b0a5e01e0ad1d10101ee05c3e00a0a0e050e040e033e0aa7e00e0ad3e0a1e25e10be105fe4e19e0a40e130e1aa2e1d2e14a2e10eaad1eaad5d3eaa0a423232421e1a1e24e0a21d12e01100e0a13a13a13a14ad3a3a113a3add11eb01004c03fe0e1011000e0ad0a0a5e05e12e07e0a40e131e00e10bee0be39e12e4a4e08e16e34e0be13e45e0de12e49e06a2e7d72e44e0be113fe9a5d59a9a550d0d09a559adddd0dd05e4a7a5e4a0e7d775e09e18e000ee73a3a113a3a1e07e17a0e10e7ad3e7ad0d01e7ad1d1d01dd17a77d77dd1dd10e4a1e10e7d775e0be14e74a4a114a4a114a4a3e07e16a2e7d2e7d41e1d32e0ae10e7d775e05e1ce09e16a2e7d2e740e135e06e10e7d775e05e13e05e72e4a7e17e740e135e06e1,0xe6ad33d12fe4311fe34d33d10fe43dc3426fecc0dfe08fe2e5334ac5db5cb]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 21 = s23_d_7.length := by decide +kernel
def s23_d_8 := dS 6 [0x123405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 21) (nx := s23_x_7) (dH s23_P 49 35 [0xe6ad3e6adddd1e6adddddddd1e6a4ad4add4ad4add4ad4ad]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 9870482984840921082
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(1229782938247303441,3,[2,3,4],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728,2147483648]
def s24_QM : List Nat := [1,4,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[3,2,0,1,4]]
def s24_d_3 := dS 8 [0x125973d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 4 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := by decide +kernel
def s24_d_4 := dS 15 [0x123594512473d05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (dH s24_P 4 2 [0x4d]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 2 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 6 [0x123405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 2) (nx := s24_x_4) (dH s24_P 4 9 [0x1d2d1132e0]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def stop_T : Nat := 40955158876761774
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,16,24),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,9,[2,0,1,3,4],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,9,[2,0,1,4,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,1,5,4,3],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,7,[2,1,0,4,3],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (16711935,7,[2,0,1,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,4,2,5,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14757395258967641292,6,[4,3,5,2,0],true) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (67555025218437360,6,[0,1,4,5],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641477096079360,6,[1,0,4,3],false) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1431655765,5,[1,4,2,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1095216660735,5,[0,1,2,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (280375465148160,5,[0,1,2,5],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (23925738098196565,5,[4,5,2,1],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (71777214277877760,5,[2,0,1,4],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (217020518514230019,5,[4,0,3,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3472328296227680304,5,[4,0,3,5],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (18446462598732840960,5,[3,1,0,2],true) := mkSlice (w := 48) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3435973836,4,[4,3,2,0],true) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (9838263505978427528,4,[4,3,5,2],true) := mkSlice (w := 3) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (11574427654092267680,4,[4,3,5,1],true) := mkSlice (w := 5) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (983055,4,[0,1,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (5570645,4,[4,2,1],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (15728880,4,[0,1,4],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (16711680,4,[0,1,2],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4042260480,4,[3,0,1],true) := mkSlice (w := 20) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (844437815230467,4,[4,5,0],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1407396358717445,4,[4,5,1],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (13511005043687472,4,[4,5,0],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (67555025202708480,4,[0,1,4],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (71776119061217280,4,[0,1,2],true) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (17361376563513262080,4,[3,0,1],true) := mkSlice (w := 52) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (13369548,3,[4,2,0],true) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (876173328588,3,[5,2,0],true) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (224300372118528,3,[5,2,0],true) := mkSlice (w := 10) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,9,[2,0,1,3,4],false),(71777214294589695,9,[2,0,1,4,5],false),(17361641481138401520,8,[0,1,5,4,3],false),(18446744069414584320,7,[2,1,0,4,3],false),(16711935,7,[2,0,1,4],false),(6148914691236517205,6,[1,4,2,5,3],false),(14757395258967641292,6,[4,3,5,2,0],true),(4042322160,6,[0,1,3,4],false),(67555025218437360,6,[0,1,4,5],false),(17361641477096079360,6,[1,0,4,3],false),(1431655765,5,[1,4,2,3],false),(1095216660735,5,[0,1,2,5],false),(280375465148160,5,[0,1,2,5],false),(23925738098196565,5,[4,5,2,1],false),(71777214277877760,5,[2,0,1,4],false),(217020518514230019,5,[4,0,3,5],false),(3472328296227680304,5,[4,0,3,5],false),(18446462598732840960,5,[3,1,0,2],true),(3435973836,4,[4,3,2,0],true),(9838263505978427528,4,[4,3,5,2],true),(11574427654092267680,4,[4,3,5,1],true),(983055,4,[0,1,4],false),(5570645,4,[4,2,1],false),(15728880,4,[0,1,4],false),(16711680,4,[0,1,2],true),(50529027,4,[0,3,4],false),(84215045,4,[1,3,4],false),(808464432,4,[0,3,4],false),(4042260480,4,[3,0,1],true),(844437815230467,4,[4,5,0],false),(1407396358717445,4,[4,5,1],false),(13511005043687472,4,[4,5,0],false),(67555025202708480,4,[0,1,4],false),(71776119061217280,4,[0,1,2],true),(17361376563513262080,4,[3,0,1],true),(13369548,3,[4,2,0],true),(876173328588,3,[5,2,0],true),(224300372118528,3,[5,2,0],true)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(0,[(2,1,2)]),(0,[(3,1,2)]),(1,[(0,1,2)]),(0,[(0,1,2)]),(2,[(1,0,1)]),(1,[(1,1,2)]),(0,[(1,1,2)]),(1,[(2,1,2)]),(2,[(2,0,1)]),(1,[(3,1,2)]),(1,[(0,0,1)]),(0,[(0,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(0,[(2,1,4)]),(1,[(0,1,3)]),(0,[(3,1,4)]),(0,[(0,1,4)]),(2,[(0,0,3)]),(1,[(1,1,3)]),(0,[(1,1,4)]),(1,[(2,1,3)]),(2,[(3,0,3)]),(1,[(3,1,3)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(1,[(3,0,2)]),(0,[(3,0,2)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(1,[(0,2,3)]),(0,[(3,2,4)]),(1,[(1,2,3)]),(0,[(1,2,4)]),(1,[(2,2,3)]),(2,[(3,1,3)]),(1,[(3,2,3)]),(1,[(0,0,3)]),(0,[(0,0,4)]),(1,[(2,0,3)]),(0,[(2,0,4)]),(2,[(2,3,4)]),(0,[(3,3,4)]),(1,[(1,3,4)]),(0,[(0,0,2),(3,1,2)]),(0,[(0,1,2),(3,3,4)]),(3,[(0,1,2)]),(1,[(0,1,2),(1,3,4)]),(1,[(1,1,2),(1,1,3)]),(0,[(1,1,2),(1,1,4)]),(0,[(1,1,2),(3,1,4)]),(0,[(1,1,2),(0,0,2)]),(1,[(0,0,2),(1,1,2)]),(0,[(3,0,2),(1,1,2)]),(1,[(3,0,2),(1,1,2)]),(1,[(1,1,2),(0,0,5)]),(0,[(1,1,2),(0,0,5)]),(0,[(1,1,2),(3,0,5)]),(1,[(1,1,2),(3,0,5)]),(0,[(1,1,2),(0,4,5)]),(2,[(1,0,1),(0,3,5)]),(0,[(1,1,2),(3,4,5)]),(3,[(1,1,2)]),(1,[(1,1,2),(3,4,5)]),(2,[(1,0,1),(2,3,4)]),(0,[(1,1,2),(3,3,4)]),(2,[(1,0,1),(1,2,3)]),(9,[(1,0,1)]),(1,[(1,1,2),(1,3,4)]),(1,[(2,1,2),(2,0,5)]),(1,[(3,0,2),(2,1,2)]),(0,[(3,0,2),(2,1,2)]),(2,[(2,0,1),(2,3,4)]),(0,[(2,1,2),(3,3,4)]),(1,[(1,3,4),(2,1,2)]),(3,[(3,1,2)]),(2,[(2,0,1),(1,2,3)]),(1,[(3,1,2),(1,1,3)]),(0,[(3,1,2),(1,1,4)]),(1,[(3,1,2),(3,1,3)]),(0,[(3,1,2),(3,1,4)]),(1,[(0,0,2),(3,1,2)]),(0,[(3,1,2),(3,3,4)]),(1,[(1,3,4),(3,1,2)]),(3,[(2,1,2)]),(0,[(0,0,1),(3,3,4)]),(1,[(0,0,1),(1,3,4)]),(0,[(2,0,1),(2,4,5)]),(0,[(2,0,1),(3,3,4)]),(1,[(2,0,1),(1,3,4)]),(0,[(0,1,4),(1,2,5)]),(0,[(0,0,2),(3,1,4)]),(1,[(3,0,2),(0,1,3)]),(0,[(3,0,2),(0,1,4)]),(2,[(2,3,4),(0,0,3)]),(0,[(3,3,4),(0,1,4)]),(1,[(0,0,2),(1,1,3)]),(0,[(1,1,4),(0,0,2)]),(1,[(3,0,2),(1,1,3)]),(1,[(1,1,3),(3,2,5)]),(1,[(1,1,3),(1,3,4)]),(1,[(2,1,3),(1,2,5)]),(1,[(3,0,2),(2,1,3)]),(2,[(3,0,3),(1,1,5)]),(0,[(3,1,4),(1,2,5)]),(0,[(3,1,4),(2,2,5)]),(0,[(3,1,4),(2,0,5)]),(1,[(0,0,2),(3,1,3)]),(1,[(3,0,2),(3,1,3)]),(0,[(3,0,2),(3,1,4)]),(1,[(3,1,3),(1,3,4)]),(0,[(0,0,2),(1,4,5)]),(0,[(0,0,2),(2,4,5)]),(0,[(0,0,2),(3,3,4)]),(1,[(0,0,2),(1,3,4)]),(1,[(0,0,2),(1,3,5)]),(1,[(0,0,2),(2,3,5)]),(1,[(0,0,2),(1,4,5)]),(0,[(1,2,4),(0,0,2)]),(1,[(0,0,2),(1,2,3)]),(1,[(0,0,2),(3,2,3)]),(0,[(3,2,4),(0,0,2)]),(1,[(3,0,2),(1,2,3)]),(1,[(3,0,2),(3,2,3)]),(0,[(3,0,2),(3,2,4)]),(0,[(3,0,2),(3,3,4)]),(1,[(3,0,2),(1,3,4)]),(0,[(2,0,2),(3,3,4)]),(1,[(2,0,2),(1,3,4)]),(0,[(0,2,4),(1,1,5)]),(0,[(3,3,4),(0,2,4)]),(1,[(1,2,3),(3,1,5)]),(1,[(1,2,3),(0,0,5)]),(1,[(1,2,3),(1,3,4)]),(1,[(2,2,3),(1,1,5)]),(0,[(3,2,4),(1,1,5)]),(2,[(3,1,3),(2,0,5)]),(0,[(3,2,4),(2,1,5)]),(0,[(3,2,4),(2,0,5)]),(1,[(3,2,3),(1,3,4)]),(2,[(2,3,4),(0,0,5)]),(2,[(2,3,4),(1,0,5)]),(2,[(2,3,4),(3,0,5)]),(2,[(2,3,4),(2,0,5)]),(2,[(2,3,4),(1,1,5)]),(2,[(2,3,4),(3,1,5)]),(1,[(1,3,4),(0,1,5)]),(1,[(1,3,4),(3,1,5)]),(1,[(1,3,4),(0,2,5)]),(1,[(1,3,4),(3,2,5)]),(9,[(0,0,1)]),(3,[(0,1,2),(1,1,2)]),(24,[(0,1,2)]),(0,[(0,1,2),(0,0,2),(3,3,4)]),(1,[(0,1,2),(0,0,2),(1,3,4)]),(24,[(2,1,2)]),(0,[(3,0,2),(0,1,2),(3,3,4)]),(1,[(3,0,2),(0,1,2),(1,3,4)]),(25,[(3,1,2)]),(1,[(0,1,2),(1,2,3),(1,3,4)]),(29,[(1,0,1)]),(29,[(3,1,2)]),(1,[(1,1,2),(1,1,3),(1,3,4)]),(6,[(1,2,3)]),(9,[(3,0,1)]),(0,[(3,3,4),(1,1,2),(0,0,2)]),(1,[(0,0,2),(1,1,2),(3,4,6)]),(1,[(0,0,2),(1,1,2),(1,3,4)]),(6,[(0,3,4)]),(0,[(1,1,2),(0,0,2),(2,5,6)]),(0,[(1,1,2),(0,4,5),(0,0,2)]),(0,[(1,1,2),(3,4,5),(0,0,2)]),(0,[(3,3,4),(1,1,2),(0,0,6)]),(2,[(2,3,4),(1,0,1),(0,3,6)]),(0,[(3,3,4),(1,1,2),(0,4,6)]),(0,[(1,1,2),(0,3,4)]),(1,[(1,1,2),(1,3,4),(0,2,6)]),(1,[(1,3,4),(2,1,2),(2,0,6)]),(3,[(3,1,2),(1,4,5)]),(25,[(1,0,1)]),(26,[(3,1,2)]),(3,[(3,1,2),(2,3,5)]),(0,[(2,1,2),(2,4,5)]),(1,[(1,3,4),(2,1,2),(2,5,6)]),(9,[(2,0,1)]),(3,[(2,1,2),(1,4,5)]),(25,[(0,1,2)]),(3,[(2,1,2),(2,3,5)]),(0,[(3,1,2),(2,4,5)]),(1,[(3,1,2),(1,1,3),(1,3,4)]),(1,[(3,1,2),(3,1,3),(1,3,4)]),(0,[(3,1,2),(0,0,2),(3,3,4)]),(1,[(0,0,2),(1,3,4),(3,1,2)]),(1,[(3,1,2),(3,3,4)]),(0,[(3,1,2),(0,3,4)]),(1,[(1,3,4),(3,1,2),(2,5,6)]),(1,[(1,3,4),(3,2,5),(3,1,2)]),(24,[(0,0,2)]),(0,[(3,3,4),(2,0,1),(2,4,6)]),(1,[(2,0,1),(3,1,3),(1,3,4)]),(0,[(3,3,4),(2,0,1),(2,5,6)]),(30,[(1,0,1)]),(0,[(3,3,4),(3,1,4)]),(0,[(0,2,4),(3,1,4)]),(1,[(0,0,2),(1,1,3),(1,3,4)]),(0,[(3,1,4),(0,0,2),(1,5,6)]),(0,[(3,3,4),(3,1,4),(0,0,2)]),(1,[(3,1,3),(0,0,2),(1,3,4)]),(1,[(3,0,2),(3,1,3),(1,3,4)]),(0,[(0,2,4),(0,1,4)]),(1,[(3,1,3),(1,3,4),(0,2,6)]),(2,[(2,0,1),(3,1,3)]),(0,[(3,3,4),(0,0,2),(2,5,6)]),(0,[(0,0,2),(1,4,5),(3,3,6)]),(1,[(0,0,2),(1,3,5),(1,3,4)]),(1,[(0,0,2),(1,3,5),(1,4,6)]),(1,[(0,0,2),(2,3,5),(1,4,6)]),(0,[(3,3,4),(0,0,2),(2,4,6)]),(1,[(0,0,2),(2,3,5),(1,3,4)]),(33,[(0,1,2)]),(1,[(0,0,2),(1,2,3),(1,3,4)]),(0,[(3,3,4),(3,2,4),(0,0,2)]),(1,[(3,2,3),(0,0,2),(1,3,4)]),(0,[(3,3,4),(3,1,5),(0,0,2)]),(0,[(3,3,4),(3,2,5),(0,0,2)]),(1,[(0,0,2),(3,3,4)]),(0,[(0,0,2),(0,3,4)]),(1,[(0,0,2),(1,3,4),(3,1,6)]),(1,[(0,0,2),(1,3,4),(3,5,6)]),(1,[(3,0,2),(3,2,3),(1,3,4)]),(1,[(3,0,2),(3,3,4)]),(0,[(0,2,4),(0,3,4)]),(0,[(3,3,4),(3,2,4)]),(0,[(0,1,4),(3,2,4)]),(0,[(3,1,4),(3,2,4)]),(2,[(3,1,3),(0,0,5)]),(1,[(3,2,3),(1,3,4),(0,1,6)]),(1,[(3,2,3),(1,3,4),(3,1,6)]),(0,[(3,1,4),(0,3,4)]),(0,[(3,2,4),(0,3,4)]),(1,[(1,3,4),(3,1,5),(2,0,6)]),(2,[(2,0,1),(1,4,5)]),(26,[(1,0,1)]),(0,[(0,0,2),(1,1,2),(0,3,4)]),(6,[(0,3,4),(1,2,3)]),(3,[(1,1,2),(0,0,1),(0,2,6)]),(30,[(3,1,2)]),(2,[(2,0,1),(2,3,5)]),(0,[(0,2,4),(1,1,2),(0,3,4)]),(3,[(0,0,1),(2,1,2),(1,4,6)]),(3,[(0,0,1),(2,1,2),(2,3,6)]),(1,[(3,1,2),(0,0,2),(3,3,4)]),(0,[(3,1,2),(0,0,2),(0,3,4)]),(0,[(3,2,4),(3,1,2),(0,3,4)]),(0,[(0,1,4),(0,0,2),(0,3,4)]),(33,[(2,1,2)]),(0,[(3,1,4),(0,0,2),(0,3,4)]),(0,[(3,1,4),(2,0,5),(0,3,4)]),(9,[(3,0,1),(1,3,4)]),(21,[(1,0,1)]),(2,[(1,2,3),(2,0,1),(2,3,6)]),(9,[(3,0,1),(2,2,4)]),(24,[(2,1,2),(2,0,3)]),(26,[(0,1,2)]),(9,[(1,0,1),(0,0,1)]),(30,[(3,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,7,9,10,11,13,15,16,20,23,39,47,48,52,55],[0,4,6,8,12,14,17,18,19,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40,41,42,43,44,45,46,49,50,51,53,54,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,32,128,512,1024,2048,8192,32768,65536,1048576,8388608,549755813888,140737488355328,281474976710656,4503599627370496,36028797018963968]
def stop_QM : List Nat := [1,16,64,256,4096,16384,131072,262144,524288,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 306 306 70368744177663 18 46 70368744177664 (ofL [70368744177665,4294967296,262144,1125899906842640,68719476736,4194304,18014398509482240,1099511627776,67108864,288230376151715840,17592186044416,1073741824,65536,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[29,28,30,36,26,11,24,27,19,6,9,34,200,37,25,12],[21,20,220,107,192,31,198,22,241,17,33,204,2,224,190,35],[42,81,60,75,209,153,46,63,195,201,155,32,146,178,62,175],[156,109,91,104,172,56,157,281,154,228,206,237,268,152,169,171],[245,222,205,174,7,99,259,8,112,100,54,44,71,43,124,85],[203,136,96,122,57,72,144,226,131,286,15,123,181,143,287,105],[182,217,68,38,55,159,212,151,185,285,161,213,39,82,92,113],[214,219,103,139,184,231,0,52,61,76,83,87,59,74,110,138],[298,45,84,128,149,176,125,167,188,207,208,225,114,187,299,1],[133,145,177,180,232,308,310,47,69,79,130,142,183,306,4,64],[93,97,115,127,137,160,210,253,307,309,394,18,148,163,53,147],[165,284,311,382,469,140,173,218,252,282,40,51,78,95,129,141],[158,166,255,381,383,386,387,412,453,466,49,70,132,162,327,371],[380,385,392,410,415,462,5,48,50,66,77,86,101,317,324,329],[332,345,351,357,366,384,389,391,395,404,420,471,478,515,684,687],[796,58,73,102,108,117,120,121,227,280,312,313,318,343,354,355],[364,365,390,399,401,409,411,416,421,437,456,464,465,477,513,692],[88,90,94,98,106,126,135,170,186,221,223,235,238,320,322,331],[334,336,344,349,353,369,372,373,374,375,377,379,388,393,403,407],[413,425,427,429,447,454,467,480,514,661]]
def stop_d_2 := dS 8 [0x75d09783]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 306 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := by decide +kernel
def stop_d_3 := dS 217 [0x4bdd89a0438ced178475d3817849a18baa7d4173dd15d41727e90d4638136e475d17784614e1804abd3d18046d3d180475d0918042a60978434e18ba041be69704694a7ee846971f2f046957ee8547c2d59d084c2d59de8543a669f8469bad4049fe18404688d1804624e1804]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (dH stop_P 306 4 [0x1ed00]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 25 = stop_d_3.length := by decide +kernel
def stop_d_4_0 := dS 1415 [0x4056381c1785638178f85381bad40575d1718052a617785381dfdba05199a7ba051c9a18ba05d8d3d18405dad86a18056d86a18056ec6a18056a45e184051966a778553e6a18405a4d6a184053a6386a55387ee18405dbd091840519609778560918089d53a60918f8509185c0f856097818f8509bad18405d3d18404d3d1840e85ab091803b56091803b5190916d405380979405c6d09180556380978552a60918052a097840509184015d53834e184050918490d0852a0918ba05da69700858fe6974056697008566970b8566953d05569afe70556940e83b56940e8085ab690e8556690e855c7d669705c7d6940e8569740a7e5c7d6972d2f05696fd74085696fd4e85569740c03f5b8e6974056978d2f05519e697405697459d0857be69705569459de85569740b03f56970f2f055697c2d0085e8e697c2d052ae69705569757e05569c2d0e855c7d697c2d05c1e7c2d0557c2d059d556977940519669705697409c53a66975535d6974056975c055669778556974066d5669180f853a6940f856918403b5196940e856916d40553a694e85519697c2d056918c2d0f8563812a7d538ced1205a1e1254d0575d3812052a1254d053812c6e053812baa7d53812d5e0563812f1d5dbe12793588d18404d888d184056d86818056ec681805196687785a4d68184051965877853858794056385878552a3815a05130bd49d085,0x381784a7d538136e40575d38118052a11854d0538118c6e052a638178538178415d538179490d538118baa7d5381d5e1805389a7b2f405389a79405a4d9a184059a1854d0556389a7855389a184a7d594d9a18ba0538d8e5d405638d8105638ec105c6d9a705575d3817052a38f4d405387b1415d538d81e8d4581e17e8d4538d81490d52a1701e059a701e055381727e0538d81ba05381a82fba05fdd9a70559a73dd0552afdd17052a173dd0517ba015d517ba90d085638118f1d56381dfd0538dbd1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 25) (nx := stop_x_3) (dH stop_P 306 120 [0xa4fe148f13ff54fefbc2fed94fe130f130f94fe1d46fea3fe11a1a77fe12df145f0e46fe146f54fe54feddd143f13ffc2fed0e46fea3fe130f130f1e3fe1ae4fe130f130f2ffe5bfec2fed5cfec2fe6ffe5bfee3fe2a2ffe5bfe141f2a2add1dfec2fec2fedd44a3fed46ffe54fe54fe054fe54fe2a0e0dfb13bfd04c0fe078fedc0fec1fe0d78fe54fed0d6ffe5cfe8a5cfed4d5bfefb00e37fe6efe2a2ffed1d1ad130f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 := dS 564 [0xe2d8a23085e2d1b230856f2e9a055e2d48120851b92e6e08585d1271d05dae1200856de1271d051271dead0561e3d2f1d56ee1e3d205e2d172085ac172f1d5614e1205abd3d12056d3d12054bd48d8105ac123f1d57de12890585d128908512894e2f05f7d12084f7d120803f5f7d12890851289dd2f05ebe128905f7d120d0d512895e2f058de12890561289f1d542d1289f1d5a9d1ea3085688d1205624e12056d8fb1056ecfb105dad828cb056d828cb056ec28cb05a9d281308515b3fad08560d13fad085fbd1aa70854c1aa708599d17f9085bb17f90856eda1d205524dd67e0559a24dd055b9e61718561718cf2f5617dfd785d8b0d18405638118a7d538ced11805a1e11854d051854d67e05538c6d17855694d381785]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 25) (nx := stop_x_3) (dH stop_P 329 28 [0x1e3e4fe141fe3fed8a8a131f0e8a12ff8a12ff6efe63fe11a1dfe0eaeaa4fea5fe54fe0a4fed]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 209 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1468 [0x4015d63812490d0862a3812aad062a3812ba0694d3812ba0638d812406a4d1724066381c1206638120f86381c12ba063812ba0f862a172ba06612783f861891840d0d699612793661234d3086127935949619668278366877918406d8681840566871800866687180b86196687180668718409c63a66871856687185c056668778185619687784063868184008663868180562a386818406386818ba05661278310d661246e356fb17934066fb1783561965827836587791840665871800866587180b86196587180658718409c63a65871856587185c0566587781856195877840638581840086638581805638587840562a385818406385818ba0564c12783562817794064c17180561962817062817409c63a628175628175c05662817785638281400866382810562a3828140638281ba056127934f9617184f908619175a053815a05585dc3d12306e9dc3d14008663fd1200866a52f120b86a9e3e23056a923449d086196881783630d88179406630d8817856daa91300866a91300866a9130b86a9e3e13056a984e134086a91340d03f6a913449d0866bea913056a9130bd00863aea913056a913fe2f056130bd049d56a91793406196a91306a913409c63a6a9135635da913406a9135c0566a9178356a9134066d630da9140086630da910564888179406648881785648a9140086648a91056637d12306604e12306,0x638091805638097840562a09184052a38091840686d0918405609184090d56380918ba0566974008566970556940e855c7d697405696fd74056c1e69740566974059d567fe6974056697c2d0556971840086669718056196974053a6974056697784056691840f85691840e856c7d6971840669718c2d056d8e5d1834066d81183066ec118306196177836381793406a4d1183406638178356dbd17240645d617785661c172786617278f86172bad406a4d3812406694d38120638c6d120561254d055381254d0562a63812062a381259062a3810a4062a55d3814063812]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 209) (nx := stop_x_4) (dH stop_P 306 326 [0x79fe89fedd96fe0dfb77fedfb77fe77fe42ffed2ffe2ffe0e42ffefb178f4d2ffe2ffed0d44d2aedfe1e2a170f166fd169fc5fe2a15ef8ad0e0aafec7fe8a8ad0e0d15cfd4d4d00d0d1e0c6fe4168feafe015afdfbfbdfba7fe166fdfbd1e4dd4d15cf0050fee8fed40dd4dd0dc3fe4d0d014af37fedd37fedd0e0dd37fedd00152fda6fe155f8a153fe7fee6fedfbfbe5fefb148f152fd1e4d14dfa5fed40d0d4d014af4a6fed077fe77fe0e4d0e77fe44094fe00d0d4dd477fed37fed4113af1ac1fec0fe5cfe6ffe78fe5bfe1a1b4dd33d5b33220e00e2e4fe5b2200ddd443a13ff1ffefb5b37fedd0e71d00efb6a4a3fe8adc0fe78fe9a13af2a9a9a0e49a78fe44d4dd11dfed1c0fe1a40e1c0fe31fed4d0e737fe5cfe6ffe1dfe5cfe45cfe5bfed4d5bfed4433a33a3a36efe421e3a773e3ad722002a16a3ada63fe63fe0d011]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1547 [0x89aaad18056389a18ba05638d81405a4d3817406638170086638170b8638c6d1705638f4d40552a63817062a387b140638174015d63817e8d40862a17e8d40686d17e8d45638174d2f0563817490d0863be3817056387b1490d562ae2e17406381701e0563817ba0086d8e3817ba06fdd381705638173dd0562a17ba052a3817ba0686d17ba05617ba090d5638177940638d8118406a4d17184066381c11806c6d17180561963817063817409c63a638175638175c056638177856381c1784066381180f863817840f8638118403b638116d40562a61718062a177840617184015d61718490d0861917ba05193817ba06381c118ba0638118ba0f862a1718ba06381c9a18406389a1840f869a718ba056da6a71800866a77918406d86a18405d86a184008666a718008666a7180b861966a718066a718409c63a66a7185635d6a7184066a7185c05666a7781856196a7784066a7184066d6386a18400866386a180563a386a40562a386a18406386a18ba056da097180086097791840660971800866097180b8660953d18056196097180609718409c63a6097185635d09718406097185c05660977818561909778406097184066d6609180f853a091840f8609781840f860918403b5091840e83b6091840e8086ab09180e856609180e85619091840e860916d1840563a09184e8560978184e856f3e1840e85638091840086,0x1961778553e171840661718089d63a61718f8617185c0f866177818f8617bad18406d811840e86ab171803b66171803b6191716d4061917784e86b0d718400866b0d718056b0d718403b6abb0d718056381794053817940086a4d38118406694d381180638c6d11805611854d0553811854d0566381785594d381784062a638118062a3811859062a381784062a1ed381406381184015d62a38118fc2f062a381181d2f062a38072f184062a38172f1840681e3811840609e3811840638118490d08638178490d562a381aad18062a38118ba0694d38118ba06db389a18406389a18400866389a18056389a1859056389a7840561ed389a40562a389a1840694d389a184063]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 209) (nx := stop_x_4) (dH stop_P 384 457 [0x33aabfe1bcf3a31bbf41bd0fedcdfed1c9f8afe33d5b1e30e2d001c4f5b001baf331c2fd0fe79fe1b9f0e3dddd1c2f89fe8addfbd54fed96fe1c1f4fb4df1fe54fe54fe2ffe7ffe1e42ffe8dfe2ffe4d3af0fe3a54fe54fe1bef1ffe178f5b7ffe1b7fddcbfe1ddd11b9f0d0d1e41b7f1d1b17af0d0cffeeaead1afff9feeaf7fe42e1b48dfed3154fed1d1e31e81b1f423a50fe81acefecdfed1ffed1b0f9afe9afed41a3f1d12df12cfcefe1aefd14d1a2f1101acf77dddd46fe1a2f46fe46fed1ffecefed3b0fe0dddfbfb46fed54fe54fe1ffe0e46fefb46fe54fecbfe0e46fed03a8dfeabfe9a1b9ac9fe419efdcdfe8afe1a3dd43a118ef13119eff6fe79fe99fe31fed8af6fe0dd499fe89fedd96fe44f1fe4f0fe33fbfb0e3a0e1ffefb46fecbfe1ffedf5fe7ffe7ffefb178f5b1b17aff5fe01e4d37fed195f1c9fe9aaffe2e2a9a9a4192fc9feacfe4dd2a12ffed11dfed1cafe1a4118ef11d1cafe31fed4d0ad18efd77fe4d37fe2ffeeffeabfec8fe156f8bfe2aedfe1dfe70feecfe70fe95fe0aefe155f89fe4d154ff3fe153f152f2ffe98fe151faefeadfe79fee7fed97fe496fe2ffe14ff8a8bfe89fe8af3feadfe8a8ae6fe8a8ad00d77fe14df2ffe40dd96fe42ffe442ffe2ffe8bfe2a2ffedd2ffe4a6fe448cfe2a2adebfe2a2a170fd16ff0daafe00fb97fee5fe2ffed2ffe14afa5fe040d2ffef0fe,0xcafeaefe3399fed33190f70fef3fe98fe99fef6feadfe8dfec8feea9bfe8cfe5b8bfe54fe97fe43a8ea9bfeead440e31c0f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1540 [0x7086bb2817074d64c1aa230864c1aa7056da2817f9086143d74f908652d2817008652d2817f908662817f90861aa74f90861b12347e061fd135a008699d28170086bb28170086bb281708dd6bb4c1705699d123f9086bc135af9086bb123f9086175af9085175a0f9086bb170f95612e1d5d230661d5d23066125e230613d9a230564813da1d20564813d9a2056c8135af90864ca913056a91aa34086a9134074d6a9134f908652da913056a9135a0086bba91305605e22b34086122bb0e4086481ea2b40864812dcd408648a1d22b4086489a22b408612dcd340869a22b3408612f5e3408605e23ca008612b0eca0086481eaca00864812ca39d08648a1d2ca0086489a2ca008691d48a1d205691d489a2056486ed12056124dd05548124dd056489a2f0e056123ca39d0869a23ca008691d9a230566ed123056cee123056123caf9086dad6d1239066d6d123906613e1239066ade1239064be123906dd6612396dd56123906dd6612390113f6d6d124079d63ed12390add6612390add6da28139008662813900866281390b866d6d12306613e123061279359203f619cd279406c2e179340623d1279406a5d179340612793ead069b612793661219d3086d8e5d718406dad8171806e5d71840086171d18400866d81718066ec171806663e718056dbd17184063a61c171861745e184061c17185c0619617785661c1778186,0x6ec28170662817008e66281703bd66281e3d056bb28170b866281708dd6284c170086284c170b8662817089d662817025d6d828140e86ab28170086ab2817038e6ab281703b66281703b6da1a287008661a287008661a2870b8661a2853d0561a2840e83b61a2840e8086ab1a280e85661a280e856da287cb0086d828cb405d828cb400866287cb00866287cb0b866d82813066ec2813066281702bd66281707c66b2817008628189400866281890562818940d0d642d28189056123fad0fa6628170fa62815b359086a9d281305615b3fad05660d28135908660d13fad0564b28170086fbd1aa230861fd1aa34086da281aa70866281aa708662817074d6bb281aa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 209) (nx := stop_x_4) (dH stop_P 464 145 [0x1dcf1a2a2b1fe1a2a1dfe11dfe11dfeeffe2aedfe1dfeecfe95fe042aebfe2a170f16ff0aafe00b2fed3fe2e2ad2ad1dfed11aeaea2422ea1dbf1dafdd01d9fd01d8fdb1fe1dfe7afe1dfeb1fe1dfeb1fed1d6f1d6f0e7afe1d6f7afe1dfe1d6f2a7afe1dfed2a7afe3e2a7afed06212ef22a0e12cf4430e46fe41d4f2d330e2d228ffed2421e2a111eda0e6ada1136fe8a2a1b6f41b195fcffeaffe8a1b4ff4fe8a9afe18cf4d1b192f19ef1cffd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 1514 [0x7206abd817206d8b0d12406d8d3d12406dad86a120612e1d5d7206da1d5d72066d86a120661d5d72066ec6a12066125e7206d812456d561a12089d61ab9240f866b1a120f861a8b240f8612e5e40f86ab1a1203b661a1203b61229d0e83b6d8e5d2cb406dad812cb066d812cb066ec12cb06da37d17206637d17206604e1720660912089d6d3d12405d3d1240e8637d1240e86ab091203b66091203b64bdd8123066d81c1d2066ec1efd206648bed1056d8182d40561782d085ac1c12306ac1230f86b3d12590856abd1289061289590851289595086abd12895906f7d12055f7d1289056cbe12890d0d612890d2f0d0d6612890d0d61289590d0d642dabd12890642d12890d0d6abd1230e89061230e890d0d6d8128940661c12890642d1720d0d642d1c128906612890f8642d12890f861289403b642d1230d0d66d9d17206d9d1289406a81f3d24f1d6852f1f3d240612894071e685d125b30861ea5b359086a9d12308565d1792f305665d175e305643e1f3d5b4061f3d5b4071e6617f0d0851f0d5b340864bd8172064b172f1d5cbd1724086662d1708588d12405d888d124066d868120661e0d72066ec681206618cd720661fc8cd236d8fb14056fb1700866fb170b866a3d1700866a3d170b866281c1d0086143d23ead06619cd200866281efd0b8661b72f20b8628fbd170086dad828170628171d400866d8281706,0x64ed972f20564ed41d12056648b6da1d056648b6d9a056648f2e1056488fd1205648b4e12056481b9259086e2d48120561b92e6e05664840d120864bdd8172061271d5900861240e71d4086cae1271d0086127a2f71d0086d81271d40662fd12008661271d0086658d1700866952f120b866128a2f0b86673e170b861c5d7f5d056153d27e2f5563ee172066fde1e3d20661e3d20013f661c1e3d2068fd1720561b97259086e2d1720561b9724f1d645dac17056ac1c172060b1b9740866bd8172066b172f1d5a0d1259085a0dd812406a0d124f1d58b172590868b1724f1d661e3d20f86ac1720f86d85ee12406d81259e85abec1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 209) (nx := stop_x_4) (dH stop_P 479 261 [0x12ef12ef200fd31fff331fefd3d33eb1f2fdd8aead6ad1dfe30e0cfe2211f9f1f8f8add1f7f3d31f6f5bd3a110e2a5b117eaa0e2a3eaa35b8a18eea1a1a11ea9bfe44196f195f14b4baaaffe1fdfe1f3faa6af4fe1a1dff1f5faa10eea1a00116a4ea1b2fe1d3fe1a1dcf1170fed1f3f0e2aacfe741f4f2a2af2fe2a8cfed8bfed6ad111a1a10eea11e8a0e6ad13113e3111e5fdd312ffea1edf31ebf5eea8a8aead33d8a30e8ad22d8a1e8f22eadeadd1e4f12ff1e6f1e7feaeaddeaead6ad22ea61448a1e3f3d331dbf3dada1e32a0eaa0e10e8a112a2a1dfe0e31e2f0e2a13cf2a413bf13af1fdfedc1fe1a1dffdfdfe2a2a1e4bd16ad16a1dfe6a1d8fb2fe1d3fe12a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 := dS 338 [0x85d1c1d20585d172d23067ae1230086d1ef1e123086481ea07e008685d1244d3060ed12b0e00860ed23d120086e9d1f8d40086562f1340086172d23ead06612b5e00861244d3ead066e9d1200866123a2f0b866eee120b8695d7fd2305695d4cd23056ebd18ad30566b6d9a305612aa2f4008685d1b9230861482f23590868ab923590861bb92359086e2d123085e2d1235086e2d1b923086640d8a23086612ca2f308640d8b234086]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 209) (nx := stop_x_4) (dH stop_P 513 26 [0x12e8a336a6a0cacafefed4fe1fff1f7fdd331dfeca5532a66]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 631 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1578 [0x124d183400871391840086613918056c3d1235900873fd1240086c3d3fd12400876c3d1230087654e12300876dfe1230b876e52f1230b8768812302bd76162f1230576bee12305768812303bd76262f1230576881230603f768812307c71cfd234008761cfd230576b8812300870fd1234008760fd1230576488812008764888120b87eb64888105748988814008764898881057da881720087c3d1724008768817200876881720b876881230fa71260e34008761260e30574b8812300878871840086688718056a923400866a923056a9234049d57a9230bd056da881183008788179183407c3d1183400876881183008768811830b876882c18305719688118307881183409c73a68811835735d8811834078811835c05768817818357198817834078811834066d730d8811840087630d8811805730d88178405788183404908768818304957a913400866a913056a984e134057a9134049d57a9130bd056a91183400876a9118305719a9134063aa9134057a91783405730da9140568812793407196881230788123409c73a68812357881235c05768812783574888118400876488811805748881784057a9123400876a912305748a914056ffe124056688123058e76bd1720566bd88123008760ad123008760ad1230b8737d12340660912300876091230b87da288813008728c3d13400876288813008762888130b87,0x19682783407687184008666871805619687184063a68718405768778184057386818405668127934071e0d21834076681278357612183010d7127834010d761218302d571246e34057fb1183400876fb1183057fb17834057582791834076582183008765821830b8719658218307582183409c73a6582183575821835c0576582781835719582783407587184008665871805619587184063a58718405758778184057385818405658127934076581278357287184008662871805628127934074c12183057196281230728123409c73a62812357281235c05762812783572817184008762817180571928174063a281740572817784057382814056121834f9087127834f957171840f957191235a0617185a056]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 631) (nx := stop_x_5) (dH stop_P 306 659 [0xe711effe31443b3b36fef0fe11eefe316a1f0fe12200d411a11178f12200d11a1ad4eefe0d09aecfe2a195feda1172fedfe1aebfe41170f116ff1aafeedfe31fec7fedc6fe0e49a9a95fe2a9ad4416bf41e7cadebfeca16ffc7fe0016af0ba1ecad00dfb7ac6fefb7a7a41e79ad1e4d7a9a40ddd49a169f4dd00e7ad00e7ad40d0e0843a3a2e37732e71e43e300301e2331e0a9fe315af33a0b66166fba0164f0c5fe30bc4fe33aeafe36160f22a8fe3d3bd15ef3a7fe33ac5fecaeafea8fee9fe3ddfb331efb30e7e8fe1efb333bd441e3bd0e3a3b40d33d43b024dd22830e0c3fe00e8d40d00221d14aa7fe75a1ad3a2231e3ae8fe70e83e3ad72e3a1e0d803a3a3e043a3a2e344331e4a3e322331e01e3d12a2a1444b4b154f0eea3e4ad131d11eda31d10022a5a5a3004e2a1dfe02a73a3b4b4b32a2a3bfe1dfe33bfeda5a5a322dada43a3a2e3443430e43e3003030e01e343a3a3e3151f33a6e3dd3a06e3a0014df14ff141f44daa6fedae5fee7fee3fe413ffc2fea3fe13cfe7fee6fe13bfd7713afdc1fee6fec0fed0da244ddaa6fedaa5fe94feda145fdaddad00a4fedd4da4fe0dd0e4fedaddd8d00a3fedc1fe4e3fedac2fe13bfc0fe2dda88a3feddddadadd4d04dd220e83e778fe5cfed6ffe5cfe5bfed06ffe43665a5bfe2364dd220e83e05e32a2a110e02e22a2a316a6efe2a2a775e472ad10e6ad6141da1,0xd79fe0e49a9aacfe2a9add9a0e489fe440e9a4e4cad8cfeca97fe8afe0096fe2e09c9c5ecad00dfb879fefb8849a9a4e49ad3e4d819a40ddd49a0ffe4dd03e8d40d1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1498 [0x71840576a778184057386a184056097184008660971805619097184063a09718405709778184057091840f85091840e856380918405669740556971840561779183407d8118340661718300876171830b87196171830717183409c73a61718357171835c0576177818357191778340738118340087638118305738178340572a381183407381183ba05717279406172794008717ea1840087d817218407196172061917259061955d17406172409c63a6172561725c0566172785645d177840571c172784071718d1d05619170a40617184083d66172180f871727840f8717218403b717216d4057172784e857db3812406381240086638120563812590563810a405655d38140562a381240694d381240686d3812405738124090d573812aad0563812ba0563817240087638172057381c12406381240f86381240e8572a38172407172ba05638172ba057172793407d8121834076172783576121830f871278340f871216d34057127834e85718918405612e940fa6171840fa619cc124069912793407996121830871234d34008761234d3057481234d4057191234d340730d1234d4057127934049712e940490874b12e9056612e904957163d183400876163d183057171840490874b17180566171804957682791834076682183008766821830b8719668218307682183409c73a6682183576821835c05766827818357,0xab1718056ab17180e857617180e85719171840e871716d1840573a17184e8571778184e857b0d7184056b0d71840e857381184008663811805638118590563817840561ed38140562a3811840686d381184057381184090d57381aad1805638118ba056389a18405638174008663817056387b140562a38174063817e8d405786d3817405738174090d57e2e381740573817ba0563817184008763817180571938174063a3817405738177840573811840f863811840e8572a17184062a38171840786d1718405717184090d571718ba056381718ba057389a71840576a7184008666a718056196a7184063a6a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 631) (nx := stop_x_5) (dH stop_P 393 1431 [0xa4a449a9af7fe4d8a8a1dacfe95fe11bf1df2fe172ff8fe1a8cfeebfe418bfe170f197fe16ff1abfeaafef8fe31fe1a8f8afec7fed379fec6fe4d489fe16bfd31a8f296fe16af2d0169f4f1fe168f0e4217af167f7ffe23e39a3f4fe1a3f9a9aa9fe33a39a9a1b1baffe9a0e70af4fe1e1ac5fe36e0cfe08fe331dee00fe9eaad0e1c4fe310e1aeafe8e34eaa0e1a160f0e3d0e3db0fe31fe31fea8fe4e33e6cfe2e30e732e00e34efb881e3434772e30e732e01a6a1ab0fecafe0e0d10a21d1b0e710a23a09eeab43a3a0e31b1b2e315ef331bd3198f33a0eab771b2e3e9fe33f6fed223000efe4e3dae30e28dfe0e5bd0d0e20e07e388ccfe703a22000e30e299fe5b5b3a001e31e2dd16fedd16fe16fe15cf16fe16fef5fe196f0eab0e70e1bd3e1b440eeeab3a1b5b5b3a02201b4d3a3303a8e30e2d5b3a3a0e20e08e3a15bf3a3add3a3a1e23a00dcd1b1e71d3aaaa3a0e9adcafe1e01a10e9c3aa0beeab41bd04416fe0e00e70e21eab0c9fe0e22e041b3a000fbf0fbf8203a3a2efb18ef0e9a5b5b3e3a00e3a1e22e3a0e2dd1e0d37fe22009a1b9a149a44a4a1b1b31fe36fe18df1a1118df12200d10a10a05a5e34d3a24e829e3443430e43e3aefe133a1d10e8a70fe0caf70fe14d3224423a3d3aeaea3e3a2110e1a3aeaea3e3a228283e2adfe9aacfe11dfef2fe198fe8cfe1a48bfe197fe1abfe198fe8afe31fe,0xffedd7ffedd221e3a1e2d7ffed7ffe7ffedd003a3a01edc1bddb3fe71e7fd0fe9ad31fef33a49a20bf8a209f207fd205f01e6f1c7fd4fe8a8a9c3dd1ffe34e1ffe331ffe1ffe1fdf3a1fcf3342e1bd6eabd31e5f3a3a11b40d0e3d41bd204f3fefe0fbfe200f00ffe4b3fed21eab16fe16fed221e71eab21faf2e01f7f24d3a223d8203a3a0d1ffe16fed1ffe1ffeabab70e48efe449ad9a9a0e40e9a71e4f1c4f1ffe1f9f49a0eab1c3f9a5b5b3a209a4d3a0031c2f3e3ad7ffe2e3a1e22e3a21e0d7ffedd01e3f1c1fd7ffe001f6f1b4dd0e09a40d044d2a1f1f2a1ecfddd0e41e7f4e49a9a0e4cad1effca1edf1eaf001e6f2e09c9c1ecad1e0dfb81e9ffb882e49a9a0e41ecfd3e4d81e5f1d40ddd4d0ffe4dd088d6e8d40d0e050fe44d2afdfe2a1dafd448ffe2ffe44d1fed0fe0e41c0f1b7f0e4cadd3feca1dbf1d8f007afe0eca9bfe1c7f0e0fafe1b6f1ecad0e0ddfb50feb1fe0efb1cdf50fe4cffe50fe0e41dafd448efe42ffe1e4d50fe1d4f1cbf1b4fd40d1c3f0dd4dfcfe1caffbfe01ccf1b3f0e48ffe3e4d2e048efe1e477fed77fed1e08e41b2f0044d4d4d00d0d1e0d41c3fddd00d0e01bef1b1f04dd00e50fed1e050fe0d4d44dd0d00880e4d3e4dbe0d4e4d1e4dddd0e0d3e04dd04d450fe0e450fe50fed50fed3e0d0e4d50fe0d40d0050fe50fe009a1aaff7feadfeecfef9feeaea1e9a44c8fe0e44,0x3e3a223a21e03e3a8ad24ef21cff008ad250f29bfe003a1ffe1ffe3253f252f841cdf9a5bd49afefe021ccf3a881cbf003ad81caf4dd21e822821e80e00e84dd1e243a3a2e3dd3e315ef23bfd3239f33a44d0fe233f3e3246f0e3e9fe244fd221c7f232f4e3dbe300243f0e5bd2d0e0231f33d7e31e8242fd3238f33a22fbfe230f0e30e2241f5b5b3a022ff1e31e2dd16fedd16fe16fe15cf237f236f448efe41c4f22ef423bfddd0e4dd443a1c3fd5b5b3afefe28d4d3a332d3a1c2f9e300d5b003a3a022cfae3a15bfdd3a3a1e21c1f22bfdddd0e8dd2e8dddd2e0441b1b228fead1b0e434eea1bd221f21dfea218f3341e1b8ad2232e2224f8a3301e0efe8ad0033216fd0e32e26e3d23223f4321bf23a00fbf99d1ffed4e1ffe220f21af1ffe1ffe214f1ffe213fabab42e1bd1b1babab0e1b44d41b216f00e3d21ff24fed212f11b40d3201b4dd090d211f1d113f41b0dfefe207]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1535 [0x1239400861206e400861279359065ce12793407121b2f79340748d12793407127944d3407da127930612793d6e06127935900871c1d18400862ad183400861ea79183407c2e1183400871ea27934078a1279340723d121840087a5d1183400871b127934071b1ea18340761279306612793008761ea183008761256e30661256e30b87617ad1830b8763ce1230576dee12305765fd11830579b127934079b6121830871219d34008761219d3057191219d34071961278361278349c612bb2f340630d1279406630d127856da12e9008612e9d6e008612e9590086ace12e9400878a12e940087612e90086612e90b86612e94b2f057612c2e905712e940903f612e94051e0879be12e9056612e9051e57612e930087612e930b8712e97940612e979400871eae9184008719612e9061912e9590612e9409c63a612e95635d12e940612e95c056612e9785612e94066d612e979340719612e930712e93409c73a612e935712e935c057612e9783574812794066481278561280e4008661280e056da1718008617791840617791840087d81718406d81718400878a171840087617180086617180b8661753d18057612c7180571961718061718409c63a617185635d171840617185c05661778185619177840617184066d6617180f863a171840f8717781840f8717184025d6f4d71840561718403b6171840e83b7171840e8087,0x28123ca008791d28123057123ca0f9571224d3ca0087123cac0d086da12390086d6d1239406d6d1239400878a123940087da1239056db6123906612390086612390508761239bd2f06612390b866123905b87612396a2f057612c239057603e1239061239406dd661239098e6123940a03f6123940add612394079dadd712394079d0873ed12390563ed1239079d5761239079d57123940fa6123940490874b123905661239049572813940086628139056d6d12340661239300876123930b87123924d4008713d123905612392b4086123940a8e612394c0d086b9d12390561239ca008691d123905613d1205d056122b05d40861205dca008691d1205d056]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 631) (nx := stop_x_5) (dH stop_P 598 841 [0xf336fe36fe3e3aefe2e30e36fed0e1120f5e30e1a2011200b0bba26cf133a1d18a8a2a26bf126bf1144ad3320344a3325dff8fe398feedfe0e3e7fe3e30e5bbe39a314ff0e9a3a3a2e9a0e3e6fe32e31fe1e331fe31fe6a0e3a1e36a6a3a2e36a6a2cfe2cfe337e2a2eea110e6a2e38a8a2e6a1e31e6a03e33a2a2a3e3a02e6a3e33a39a9a05ee39a3a3a01ee32e9a0aee39a378fe0e9a3a3a0e9a0e35cfe30e31fe1e331fe31fe43a3a1e30e42e30e23e39a0e3a269f9a3a1b3a3b1f5f1e2f7e39a9a24df3210f20ef257f3a9fe1f4f1e1f3a39a24cf266feaea256f22af20ff4771f3f3e4261f20ef9a9a4ddea9a1b1f2f4d4d8a2e3d254f8a33228f8a333bfe1f1ffdfe11bf11bf6e3d25bf3227f33bfe1f0f1dff8a0e38a25bfd2b2fe0e23325df0e320bf3c5fe1effd3fe3e38a8ad4fe08fe339a3a3a1e3445b4e3d5b5b20af3c4fe1eef1dcf33d25af3209f3eafe1edf1dbf00ee31b33b1ecf1daf39a9a3a3a9a9ad5e3d259f3208f3160f1ebf1d9f25dfd4e3d258f246f3207f3a8fe1eaf1d8f3e3d6e3252f3253f1e81e9fb1fe0e35b330e6cfe200f6cfe3e3d9a31b33b1e8f1d6f8a254fd4fe8a25af258f8a8a205f20eca0e27afe0e8ad00d16fe1d4f9a40dd200f49a204ffcfe3e344341e75e322225f321e81e0449a9a254fea9ad9a4b3fe49a9a70e48ffe1e4255feaea256f24ff4d2fe443aeaead251f4d1fe,0x43283f33a23dd3a20edae0fee0fe43a3a1e30e430e46a6a282f0e1b277f3a1e3281f2a2a27af4a4e41b1bd2a1b41b3a3a2eca2e3a0eca1e32e6a27fe27fe0e6ad278f2a2e3dada276f34e6a333eca2eda0e3d27bf33275f33e6a27bf02e8a27df27cf3e6ad44d2add7e2a2e46a278f0eca3e8ad000e31e2a2e41b1b278f2a1b4a4a4e4279f2a27af443a3d3a3a2e02e3a6ad06ad00e30eea1e83adada3a3a2213e244d2a276f4e2a33dad0e2cacad1e0274f2a2a1b1b5e41b2a2ad10e6ad643a3a0e32232e23adada330eea30e40e3a33eaea1b1b1e43a3a330eea10e4332212e243a3a330eea30e433223225e32e23adada1e31e43a3a1e30e40e30e21e39e27fe43a3a7e30e1d6e3f3fe339a330bfe33ad9a26ef5e3a5e336fe3143a3a2e34430e41e4a43a3a330eea0e30e4349a9a270fd9a26ff9a9a26ef1d744d43b3b26c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1618 [0x143d235a0087bb281230087bb2812308dd7bb4c12305728175a0086bb281705628123de2f057281235a012d71234d35a0571235af90861235a0f9087bb1230f957175a0f9566157d2300876157d230b871d5d2340666a123008766a1230b87eae1224d30087124a2f4008661224d30087612ea2f30b874813d1230574813d1205617224d4008713d1720566c8682300876c868230b876c8582300876c858230b87dac82813008728124d3400876c8281300876c828130b87c8284c13057c8281aa34087c828134074d7c828134f908752dc82813057c828135a0087bbc82813057c8135a0f95728a91340087628a913057a91aa34057a91340f957a9135a056c84c12305713d2812305748c828140087648c8281057c81234f908748c815a056b2e122b340871ea22b340878a122b3408748122b408648122b4508748122b439d574812dcd405748a1d22b4057489a22b405748122b34087122b3439d5712dcd340579a22b340571722b408628122b34087122b34f95712f5e340571724c0d086b9d172056281234c0d087b9d281230571224d34c0d0871233e2f0086b2e123ca00871ea23ca00878a123ca008745d91d123057db4812ca064812ca00864812ca0508791d48120564812f0e0564812ca039d574812ba05648a1d2ca056489a2ca05648123ca008791d48123057123ca039d579a23ca056172ca008691d172056,0x60d281359057281740490874b281705662817049576287a1230872870d234057628123012d78a1aa2340871b1aa234087481aa240861aa724086da281aa23087bc281aa340876281aa23087281aa74086281aa7400876281aa7057628123074d728174074d6281aa74074d7bb281aa23087bb281aa7057bb28123074d74c1aa230571724f908652d172056da28123f9087bc28134f9087143d234f908752d28123008752d28123f9087628123f908728174f9086281740f908752d281705652d28170f957628170f9571aa234f90871aa740f95712347e00868a1235a00871b1235a008748125a0086bb48120561725a0086bb172056175a04a5676dbb12305776d12321e0571235a09f2f57bb123059dd712321e059dd79948125a05799d281230087bc28135a0087]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 631) (nx := stop_x_5) (dH stop_P 645 695 [0xb0e06e15e2aa7fe112e00e3a2bdf52b1f662b0f4a772bcf772b1f662bbf3a1362baf3ab5fe62b9f3b5fe644d2a2baf2e2ad72b8f0e72aef1e2aa7fe72bbf2a2b9f2a2b8f2adfcad3e03a2e0d0b4fed0b4fe3a32b8f7b5fe6d00b4fe51fe1e5a0e2a51fe2b7f4a773ad73a3a2a0e3a73a6e70e32e0331e073a3a2a32a2a0e3a4e2a3a3300e32e04e373e3a000e3a0e08088751fe3a02032b5f3a2b1f62b0f4ad2a77e1fee1fed5fe3b5fe1dfe62b3f0b2b2f60b077d2ad5fe2e2a121f121f772aef2adf2e2a3a3acad4ecab4fe003cacad0e0d2e277d2ab5fe2ad0e72aef0e72a5f7732ab5fe2a2adfdb4fe001e7d7d00b4fe1e0d6e01e8001e6a2aaf2a3e7d2ad1316a36d63136da3a3343a3a331e2a0e413dada3dada322d365e322dd3eb13a3a0e32232e21da12a1da1277f14df276fa6feda275fe5fe02a4f4a2a3f4a2a2f2a5f4a2a1f02a0f2a5f4a29ff029efd002a3f2a1fda29ff29efdd4d29ef0dd07dd0220ba284f62363a3a6ffe15ef5bfee9fe3fffe66283f4a15e3a3e0c3fe204d29bf4d3a341e3d33a3ad44dd5b5b05ee24feeaea3a3ad4d0a7e24fe3a34330eea30e4eaea3a3afffe1ad3a02e1eaea110e40e11a1a2e243663a236443a3a3da1e5a0eea1e3eaead3292f4d333e37fe31e43a3a1e3d3d33a44dd43a3303322dd2e3d9e3d2d0e2d1deedc43d33a4d22d3d00eedc43a3a330eea30e433223222e3,0xdd02c7feaea8ad3e288008828a70fe36223a2364a7733a33771e36e73a3122f122f2e72e3732c4f13ad14ad2c3f132bffd2a1e72c1f0e2a122f122f1e72b8f7332c3f2a7d5fe2a2a2b8fdca2c2f0e02bef2c2fda30b40e3bd6e2a33772c0f2a2a2c1fb5fe1dfe2bffdca2c0f0b4fe002befdda0bdd60]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1573 [0xd143d2300878a143d2340748d1b12340719cd2400866bc281300876281ea300876143d230087648d1230087633e28130b8762817ad30b8761582f230b876aee1230b8762812302bd720d2841d2305762812303bd762818ad30576b6d2813057628123061e7bb281230b8762812308dd7284c1230087284c1230b8762812307c76b2812300876c9281300876c928130b876482812008764828120b87484c12056da28170086d82817406d8281740087288a174008728143d740087628170086628170b86d7d628170576281753d05720d6281705762812c7057bb62817057284c170566284c17057628170f867b28174008767b281705728174025d67b28174025d72817403b6281740e83b7281740e8087ab2817056ab28170e857628170e8577b28140e8571a2874008661a2870561a2840e856287cb400866287cb056d8281340662817300876281730b87da281720087bc281740087143d724008762817200876281720b87eb628170576281761d0574c1720569828174008769828170572817407c62817404a0876b28170566281704a5728a81740087628a8170572818940566281230fa728123590fa7281740fa6db2815b34072815b34008762815b30572815b359057996281230879928a823408799628a823572812381d008748281281d057db4b28123074b281230087db60d281340760d281340087660d2813057,0x981e0d2340717d12340087617d123057d868124061e0d7240666817200876681720b87a81e0d234076172010d6edd6123010d761fc72566681fc23b876b3e1fc23576681fc230876681fc2378e761fc2310d62ed172056617202d56edd612302d576fb12300876fb1230b87eb6fb1305798fb1340087698fb13057fb17400866fb170566a4e12305760fe1230579b65812086133d23400876133d23057133d23407c765817200876581720b87658120f8665d581230577bd1720566685812008766858120b8765812010d66581202d566a3d12300876a3d1230b87a3d17400866a3d170561709d4008661709d05628fbd1230087281c1d40086bc281c1d40087281fd1340087281f8d340087281b1ea340799]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 631) (nx := stop_x_5) (dH stop_P 714 836 [0x2e32f7f2c6f63a443b3b2fcf6e2a3312c5f2b6f343a3a9aca3a2a2a0e719a9a443b3b2faf0e2a1d125f6111dfe613d6331d11dfe36d0e6caca331d1312d5f36262f1f3603062362eff62eef30b2edf2bff632ecf32d4f362d3f313a33bfe1dfe3bfe313bfe1dfe3eb3bfe30eeb5e0caca2f6f3b2e4f2dcf2c4f2bdf113a3a1e5afe2b5fd2f4f2a2a2e9f442dbf441e70e3b0e40e73b3bd2a3b2daf144d772b5f2a2a2bcfcacad2e5f1e8a2e3f2d9f2c3f2b9f1133124f124f123f2a2ad5fe2edf3bfe3bfed2ebf2e2f2d8f1a1a33caca2a2a2eff2ecf0cad0ca2ebf2e1f3afe008a8ad22dcad02b2fcad0cad3e02bef0e0164f02b2f0cad2b2fca2e5f4e8a1a1a002cacad1e02a4ca2eaf044d8e2a332a0e43b3b2e5f2a3b0e44e71e3b47442e6f2a2a2e9f2e0f1442e8f2a2ad2dff1cad4e2cacad3e0cad2def100cad2ddf11e044d2a2e3f1e2a2dff1e73e41c0f74cad0e02ddf22fafe08a8ad0e0d00224d4d00d0d5e03e21bef0244d2a2d9f2add1e46e7cad0e23ecad1e02d7f2a2a742e70e3b0e44a4a72a2ad111dfed113a3a13aaa1773a3a1e2a3311dfe3aa33aaaacad030eaa3e0164f1eaa2a17ca2d4faa44d6e2a332d3f2a2a3a3acad3e033e03ea0e42d2f8a8a2cdf02d1f4dd24dd21e488224e82cdf3136ea366d44d1eea2e8443343a2ccf43a3a03dd0d8a5630e5f43a12456632328a532c7f515342c9f1406,0x2a2a10e70e10e1a306f0e2ac8fe4a411301f74e4d4d305f2a2a4e4dacfed131300f36adf2fed1a31a2fff30eea2e10e02e21e0cfe6a6a62e03302e3d1a1a11a0e0e2fe11e2fe110eca10e8a1a00112e02e3a110e02e21eaa6a6a1a02a300f2a2a116a2fff11002a4a4a0444b4b300f2ad4b5e41e4b6ad4e00e1cacad001000e01fe2a2a12a2a0e8a0e01fe2a2a4e01fe2a2a3a3a331003a331195fe2a2a2fef336a1a172f2fdf33111eca1eba01fe01fe00110e02e20e16a0e1a110e00e201fe01fe00110e00e21e01fe2a2fef30e16a362fdf1136443b3b2fef6e2a2e476ad6e2cacad1e043a3a331e2a0e4332e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1551 [0x71e71f3d289405798d1240086698d12056d4d1bcd340fa798d1240fa61ea5b340087125b359086a9d1230569b125b34087182d5b34057bdd65d12305765d12305313f776d65d12305765da6d123057129ad400866129ad056129ad40fa61bcd5b340fa707d15b4056128940561f3d5b4056991b92340879961200d35799617208699981724087996170a25770d1234fa670d120dd456996d4d1235799125b3408717281d008661f0d2308617f0d40086617f0d056a81f0d2340871f0d5b340571292f23406100e2400866100e20561704d4008661704d05660d1235908616ad240086616ad20564b16ad2056cbd1234086d817240497db4b172064b17200864b1c17206170a2449087cbd17240574b1720f86f6d172400876f6d172057f6d1240f864bf6d172057abe17205667a1ea2308768a7a1230878b7a1234087c3e12340866487a1208667a17208670d72405670d44e23405783e70d2340574870d1245670d44e12345783e70d1234574b70d1235667a163d235770d1234086670d123566172012d660cd123086662d12308662d1740086662d1705662d1234490871eaa2d3400871592fa2d340571270e4008661270e05617a2d40086617a2d05661e0d234071e0d2359065ae1e0d234071e0d2342f2f073de1e0d234071e0d2cb2f340761e0d23066681e0d2307618cd230666818cd23076a3e1230576462f123057,0x1a8b234057481229d056612cb30087612cb30b87a8182d234087dbb3d12406b3d12400866b3d12056b3d1259056b3d98d124057b3d1472f2406d8a81724076a81720f87a8172403b712894008661289056128959056128940d0d642d12890561230e8905617289400876172890571728940d0d742d17205642d17289057128940f86128940e857a8128940d0d7a8128940f87d8a812340712893400876128930571289340d0d742d1289305761720fa6172590fa6d9d172406b3d1240fa6d9da8172407a817240d0d7128940fa61728940fa7d9da81234071289340fa75fecc124008707d1240086607d1205607d12405fa7cc1bcd240fa707d1240fa643ea81f3d2407a81f3d24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 631) (nx := stop_x_5) (dH stop_P 777 845 [0x1c1c48ad3a0e21131af0e1a8a8a2cdf7e34eea0e32eeadea0a0e41e1a2e31e80e7a4319f2e406fe1e306fe06fe3a33e8443a3d06fe40a0e1443a0e343a3a1e3736e70e32e0331e01e30e7a3a3a0e7a0310f44d1d70a030ff0316f10a3a023fe23fe4d43a3a330eea1e733221e01e310e32eea7a7a314f1d0e3dada313f4e3d5e3112ccf0e3d5b2e32cbf4e35a3297f0d3d3a3a343a3a331e2a0e4332e05e30eea1e84e31e7a3a3a0e7abe06fe1e30a2e3dd1e7a5a5538a1e10e8a3eaa30ef2a4e8a0f4faaaa12a2a30af1a388118815a13fffe30df2e1eaea110e41e130ef2a2a115e8a3e61e130ef12e2a7e411d115e21eaa430dffffed03e1440e31e45e15e30e12e34110e43e321a1a222e35e6112e32c9f314e3552e11e2a2e4114e02e30e11a1a4e20e130af3e630cfeaea2e18a8a1e3a4e8a10e3ad18a8a118a8a2c7f3a3eaa12e8ad18a8a0e13a30afd02e14e2ea1e12e1a2e23e71a1a0e11a1a2e210e2a18a11da3e11e32e10e31333e12e3118a8a10e8a0f6f3309f34e8a126f2e32e10e1a23a110e25a881e142e123e51e321a1a222e30e10e8a12e2a0e12e530e2a309f2a2adada30e2a2eda2e363343a3a3309f36eea1e31e433dca34e04e33a3a43511243a3a332e2a33003e343a3a330eea30e41e3223222e30e6a15e2a6a6a4eea41141e2a1305f1ee2fe1eea66e2fe111a303f112a2a11302f1a1a11a00e1,0x9edc1336a34297f3e39e1331f331133110e3133113e3113e311d1ce30e11a004e30e7aea14322f0e46a1a031efea44b6fe43a3a0e332ff334b6fe43a3a2e3442d2f0e3d328f00222d1f0e30e20e3dd2e3d327f22d2d3e33e24b6fedddd44325f323f0a0a1e42d0f18cf3a3add1e3a222cff0e3a20e3a2e3dd220e3a0e33e2ea443a3a3db6fe4411ad31ef221320fea319f3a3a220e3a226e3a8add31df224b6fed21e06fed2003e24d3a223a1e406fe22ea1410e4ea1e43a3a0e311a1a0e2131bf]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1494 [0x566172088e6da6a1720087d86a12406d86a12400871d5d724061d5d724008766a172008766a1720b878ee1720566172048e6167d724e03f602e167d7256167d7240866167d7256172456d413f652e17256d56172456d08652e172056617256d5617211e008602e172056da1a17200871729a2f4008761a172008761a1720b8761a153d20575de1720561a172407c71a12a0e40571ab9724057ede17240576b1a1720571aa0d1240571a8b724057172e5e405761a120f861a981240f871a12404af871a12403b61a1240e83b71a1240e8087ab1a120e85761a120e8571ab0d240e85717240e40861724c7e0862be17205617229d0086bae1720561229d0e856da172cb00879ed17240087d812cb406d812cb400876172cb00876172cb0b87da09172008737d17240637d1724008760917200876091720b87609153d2057609120f860912403b6091240e83b7091240e8087ab09120e857609120e857f3e1240e8576172068e68be1720566d8123407d812359061aed8123407d812348e2f07d81c1d24069edd8123407d81e5d234076d8123066d81723076ec123066ec17230765ed170566172028e661710e05661e3d230576bed1230579bd8124069b617208617246d00861782d4008661782d05661728c08661720b7d698d8123407ac17230571b92340f87d7d61230f8761a123008761a1230b871ab92340576b1a123057,0x8b1724008768b1720578b1725905755d8b1740571c8b1724076170a2086b4d1740568b170a40576172083d617200d40087617200d057cdd6172066172cd2f066172089d6eb61720f87d7d61720f8720d61720f876981720f871b97240f876b1720f86a0d1240f868b17240f8767b1720f876172025d61f4d724008761f4d720578ae1720561f4d724025d796dd81240696d617208661720f7e6172d0e0086d81240e86d817240e87ab1720086ab172038e6ab17203b6617203b698172403b7ab1720f867b1259e8567b172403b7b0d172400876b0d172057b0d172403b7abb0d17205761d8d720864ee124]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 631) (nx := stop_x_5) (dH stop_P 818 1057 [0x21eaa43a3a2a31e2a0e4332e02e31b2e4f3a113a3aaa13a3a31b348f8a2e3f31136a3aa34ef2e2f1a33aa34ef2e1f3afe303aaaa22eb2e21b2a2a3a9a9a1b003a3a034df7a03a3a0e1a34cf003a3a303a1134bf033a0034af8a348f0eca2e8a1a1a3e8ad1e241b2d0e1ad0d20d20441b1b348fea1b1b70e41b2e4113e4349f0eea2e0fb6fe347f1eaea2dff3a3a1d2def3a103ad2ddf31003423a34330eea0e30e42e1eaea110e40e11a1a2e243a3aea30eea0e3a0e433220e3224e34d3a3a03a3a33223e3a1e29a9a345f2dcf1b344fea110e9a1e42dbf70e40a0a4ddea112daf448a8a13d2d9f6a13d2d8f4b1e2f342f3b3b341f2a2a33cf76e44b4bd2a0e4b33af2afdfed12a2a2fef6a33ff1dffd1a2fdf33ffb2fe006a33af007afe020eca1e8ad00444b4b33af0e2a8ffe74d4b771e433bf2a2ad2fed2a2ad1fedd1cff0d9bfe006a6a1c9f110e00e21e0cfe112e04e3a1bee02fe338f2a1e14e41e19a413b44d2a2a11aef0e10e2a1e102fe8a8a306f12d7ff9fe2a1e1d12a2a1eaa2a2a12a2a0e13e1a02fe304f1a2d6f1acf2a1e1ad1a2a2a1eaa1e1aaaaa5e2aaaa3e200112e04e32e04e31e211a1a1e2d0e210eea1e1335f73e4711e2a2e8a3eaa334f2a5e8a0eaa2e11e2a0e41e1334f12e2ad1ae411d117e21eaa0e18e2a2e8a12e3112e02e32a14a4a117ad332fdbaba00e6a6008a31316a3631367a3a003a3,0x360f137730d30335b0d11105f7e2a38a8a1dfe2e30e14e01e80e11e1a303e373300eca2e8a0eaa2e6a88feaaaa112eca2e8a1eaacaca1e8a0e1a02fe1a1a2ebf25bf34ef33ff1e6a0eca1a0127f0e6a1a08a8a1a22d6a11d001a016fe34df112eca16fe34cf0e00e1a0e03e416fe34bf0034af0e6a101e302fe12a2a118a8a2eaf2e3ea3a3a1e3223a3a2282e2ea3a3a3310eea1e1335f70e4d111e2a2e8a1eaabb1e1334f2a2e8a0fefaaaa110e02e21eaa2e11e2a0e43e1d12e2a358f1442e9f256f0a0a41359f1e2a1e11eca359f12a2a118a8a2e8f3a6a5eaa11d0e1a2e7f3a3eaa1eca1d2a2a118a8a2e6f255f349f33bf6a3eaa1eca102fe2a2a118a8a2e5f254f348f33af2e6a2a773e12e23e0cfe2eaa5e00e33e0220e6aea358f1251f0e43250f11a1a3ead124ff0e4b6fe24ef11a1a3a1e2a101f3113e8a6a6a8e30e40e1a112e02e3356f1f5f354f13a14b3aaa353f0e2a1f3f70e434ff10e4301f70e433ef4dd2a1f2f114b4b352f2a3e7d2eea4d6a6a3a3a3d1f1fd131300f6a3aad1f0fd1a31a2fff30eaa0e02e23eaa110e02e21e0cfe3a32e7330eea1e03302e33a32e7330eea1e03304e33e134ff11e72e4110e02e21eaa5e1d11e72e4112e04e3a110e02e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1560 [0x566485fd105632d4812c205784d4812c205748dc1240087648dc12057db481b92407481b92400876481b92057481b9259057ac481205664810a20864840d124008764840d12057481217e056481200d400876481200d057172d724008717244d400879edd8172407d81e5d72407dad817206bcd81724071e5d7240087d88a1724072fd12400868a2fd12400871271d4008617271d400878a1271d400871b17ea240758d174008617ecd40086617ea200876d8172066d817200876135e72008768a172008761b17200876177ad20b876ec172066ec1720b8761982f720b876f9d1720b8766cd1720b87eb17f5d056617202bd66165e205661765e205761c5d72057692e12056692e172057695d1720576172018e661bfd7205761720f03f66172008e661572f72057663e17205722e153d205661720703f66ebd1705661726e056eb41d172057617203bd661882f205661e3d2056617e3d20576bed17205732d12c720576172061e661720e05661795e05698d8172407617207c61725907c6fae172056db1b9724071b9724008761b9720571b9725905745d1b9740571c1b972407ac1720560b61720860b981740860b1b974057172d1d0086d8172404a7db6b172066b17200866b1c17206dba0d12406a0d12400866a0d12056a0d1259056a0db52f1240574dea0d124057a0d172400876a0d172057a0d1c12406db8b172407,0xac122c2f305745dac123057ac1692f2305776dac123057acf62f123057c8eac123057ac1382f2305738db96c2405738db92340570b6dc123570b1b92340876b5d123086c62f123406151df3d40564ad124008664ad1205691e4ad124068b1235908668a10a2308761b10a230876ceb4d134057d2eb4d134057d2eb4d123457b4d12340866b4d123568b10a2340876e4d10a23576bbd12308640d8a2340087640d12308640d12344a08740d8b2340577ce123400878a200d3400871b200d34008763ad123008763ad1230b87615ad230087615ad230b876485cd120576481c5d205764895d1205764874e120576484cd120576481bfd2057eb4841d1205720d4841d1205764ed12056648b6d1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 631) (nx := stop_x_5) (dH stop_P 865 744 [0xeb1e03d3d3a0e3382f3a3a2e320dd0e3d3a3a0e80e7a007a7a0e11e32a37ff333e12e31137ff333ad3eb1e3a3e07730013a3a2a2a0e379a379f3b44d2a2a126af346f2e12f6f269f356f345f1e102fe02fe1eaa11443a3a3268f1379f0e44b4b378f0eea1e71b441b1b377fd41b4ddd11442f5f267f113a3a3d1b4413443b3b376f4e2a2e43a3a2e34430e40e2a11dfe2a2a12a12a0e18a8a2f4f266f353f344f2a1e101f112a2a1eaa0e1316a1102fe2a2a16a131dd128f0e8ad3126f3e1a2f3f265f351f343f2a1e7efe1a1a2a2a1eaa1a1a31a1a02fe1a31addd0e3003e3033372f0e108f0e1a2d5f2e30eeb127f1e32e03eb311a1aeb127f2e03d07e3aa33aaaa0cfe1e030aaaa112e02e320110e02e21eaa0e7efe0e1a2f2f4e3264f11a223221eaa1e2d1e3aa0e2112e02e3aaaa3e2aaaa3e2003e3223222e30eb36cf11d0e1a2f1f4e32e04e3dd002f0f4e3232211ad35ef0e20cfe336f22d1121a1a224e32e04e31e233223222e32a2a17111e3105f0e12d4f7e3be2a34e10e1a0e09e3a123f123f336bf366f3a3a2a2a30320dd003368f8367f005bd3a3ad0e3ad35df0e7a2e3a13e2a32eaa0e2a1e8a104f33111e70e2a33366f1e3d1e3a2e13e2a3365f2a2a362f110eca1e38ecad12a2a0e132d3f33eaa0e00e5bd1caca0e11e39e1363f1eaa331330e17e311d2eaabe03a032ad11e711a1a0e13e00e5bd5e134,0x368f0e3a366f3a3a51e31e2a111e2a5e61e31e11e32e10e1a2e300e31e00e102ee35e61360f1e6331e61e338cf2a12a3338bf0e8a03a03a0e12e75e338affffe0e10e8a11e2a8a8a6a6a2e538cf437ff8adda1e2adda0e2a1eda2e568a55a38affffe3d4110e4a1336a18a8a6a0e3ebeb300384faa383f388f3e326fed3e3d1e326fe33dd3d2eeb1e30eeb0e00e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 1216 [0x78bda5d13400878a1206e4008712c5e400860ed8a12300878a12c5e4008723d12f8d4008748d1f8d3400878a123ae2f00878a19cd2400871b1ea2359079bd1bea234071bea244d34071b1244d3407a5d1b12340758d1b1ea34071b123be2f0087122b2f400861b1eaecd340761c1d2008662ad12300876172d23008769bd123008761244d30087623d12008668a23d1200876a5d123008761b1ea230768a1b12307658d123008761efd20b866f52f1230b8761682f230b876ece1230b876129b2f30b876f9dd62f123b87694e120b866f9d94e120b876062f1230b8766cd17ad23076f9d6cd12307673e1230b8761872f23057612fa2f056eb72e1230571c5d226d30571c5df5d2305793d95d1230577fd1261d305732d95d1230571f82f230564cd1261d30576120b2f05641d1c5d2305720d5ed12305720debd12305762ce1205661b82f2056128ad26d305741d128ad3057648b6d130576122a2f05612c10e230578fd12305684d95d1230571092f23056b4e12305612c20e2305761c82f20566182d230861290e34008761290e3057647d1230869823d124008798a5d13400879847d12340870ee16c2400878a16c24008738d16c2407c738d123407c78adc2340087cfe123400878ab923400871bb923400871082fb9230571b923590861b923595087e2d123056e2d1b9230579b1b923408747db9234057bddac123057,0x1c1d2590086bcd81c1d2407172d23590087d1e172d2340871aa72d234087f1e172d2300871182f72d230087172dc1d2400872ad1ea2340712b5e400861ea2307e00871244d3590087c4d23d1240087e9d1240086e9d8a12400878bd23d124008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 631) (nx := stop_x_5) (dH stop_P 909 411 [0x11d0eaa9e2a6eea11d13d333a5f633a31d3a3633a13a3a2a2a34b4b441b1b39df1e2a0e43dd3316a6a443b3b39bf2a3b3b47e73a0f1126ff726ef39ff1143a3a331e2a0e43a1fd41b14d2a4b4bd3a3ad4a773a3e131b9a3b12b7f43a3a332e2a11eca338f12a2a1e18a8a2fcf32e6a33133da133d6331d11da36313d1eca1e8ad378f2e6a18a11129f0e2a1378f1dfe0e131e1376f31da3633337f2e1a2f9f31e6a3363d1a1a363ea1e1ad375f1e6aea1a1a1375f1a30e1a373f3621a11330e05e3baba372f0e3398fbadbaba397f284f5e3d284f05e302285f2396f284f0e32e0331e0332e02e3285f6284fd0deb36334e02e320e31e5384f36cf1e3667e355383f21e322e3003e33e1334f2a2a12e2a0e12a1e8a5e610bfe140e4a1a113320e018a1e11e2a5e62a4a4a72a774d33a1a333a4a4a41391f1390f0d2e5382f36bf1dfed38ff538df5511dd551e3138ef55dd5381f36af1e31e5d335a57]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1307 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1662 [0x8658121830508581278340508282183400876282183057287184056281218340080862812183050819281234073a2812340508281278340508281718405799282183405081218340f9508121835a057c81183400876c81183057139184056da881230087bc881234008088a88123400808c3d12340087c3d8812340080854e1234008768812300876881230b87eb68812305086881261d3050820d688123050868812c230508e1e6881230508688362f1230508988812340080869888123050888123407c71cfd23405788123404a08086b8812305768812304a5080fd1234057488812400876488812057489888140578817240087688172057a8881234008086a88812305088812340fa71260e3405788123404908084b88123057688123049508bfe1234057882183400876882183057887184056a9234056881183400876881183057198811834073a88118340508881781834050830d88118405788183404957a9134056a911834057881218340080868812183050819881234073a881234050888127834050848881184057a912340574827d12405727d1724057c52f12405627d88123400808627d881230508881234058e71239d2f0566bd123056172401bd5788123401bd08086bd8812305768812301bd5080ad1234008760ad1230570912340087609123057288813400876288813057c88823400876c88823057,0x1727840570b17184057170a1840571721840f871721840e85083812405638172405717218340080861721830508172783405081218340f871218340e850819a81234073aa8123457a812e94057a8171840571218340fa7cc12184057151d234057d4d11834057991218340080899612183050819991218340089930d12184050899481218405081218381d0571234d340571234d1834050812183404908084b121830576121830495081200d34057127834495712e9404957163d18340571718404957197a123407121834012d793e1234057682183400876682183057196821834073a6821834050868278183405086871840566812183400808668121830508681278340508121834010d7121834002d508fb11834057582183400876582183057195821834073a582183405085827818340508587184056581218340080]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1307) (nx := stop_x_6) (dH stop_P 306 2484 [0x2e3aafe4330e7c6fe30e74e3002e3c7fe0330e016bf30e03e30e4d3e4d2e07e901ee09be095e00e7d3e7d2e011ee738d30e0d7e044ddaa9fedaa8fed15af40bff0bff4c3fe1e4ad0e4155fe7fe0e4dadc4feda160fe9fea7fe20eda156f0e00e2154f14ff1edad0e2ddda915cfda99444e7ae6fe1e8a8fed0e74d8814dfddadad02dde8fe4d820a6fe4dd20e9d220e40e8e5fe1e85e7a0e4d2288d28e7a0e2880e4d3e4d2e20fee4d8d80e2d7e24dddadad490e499d9d2e2d7a7a4e40e7a1e804e84bd74a4fe474141fa5feda94fe145fba0143f202e3fedda9770e90e3a3e8fafa1eda2e41e84bd5e4bd1e84bdadad200880d44be4fe2e80804dd00e9d000e40e813ff1e85e7a4dd2eda9093e0d005e43286e22e84e451150e00e5a81e000ee81e31e80e70e0a4e36e87e0d3000e33e05e40e0a33be0113e88e5ae09e20dee0da1e4710edaa3fe0ba144dda3e81e4b5fafa1eda2e41e88e10eee007ee209ee113cfae11e805ee65e1d13e01be06e213bfdada544dad2e02eda8113e03e288050e0444b4b13af6a4b4b0e71e4a41e4b5111e6a3e4a2e46ad0eba1e021e6a5113e01e26a6ad0e0baba0444b4b78fe6a4b4b470e4a1e74d4b40e1445111e6a1e70e46ad0e6aba0e01eba216a6afafa0e6a5111e01edad0e0baba56044dda6efedad1e42e747177dad2e20100dad1e043a3a0e33e75e3144333e01e315fe15fe4e3,0x203ad3a0fa151121d10d902e3ad780e72e3a5eba3e0d02e3a1e03e843a3a3e30e434d2e4190f1e48c8c0e44e30e232c9fe1e213fe13fe224e30e4d3e4d2e27e901ee29de2005e2dada4beefe6ffe3a3a168f1e4b51151e4b19fe6ffe3a3a1e41fe65a65a4b4b14fe4714fe44768fe444b4baefed1e74bedfe445bfe166f0e411555a5a5d4d3e4b0e14fe40e68fe445bfe44b4b444b4b70fe2a2a0e44b45117e2a0e43ecaf1feecfedada6efe33a9fed11d511da155da13af1178fe19fe6efe332eda656515fe15fe17af95fe63fe33164fd66d5115c1fe115cfe19fe63fe331eda6565f0fe1ecad00badba03d001edad22badc5fe3220edad00ba65002a2a178f1e4a7abfe0effeda97fe0ba8afe44d2a3e81e4b511555a5a2e71e87dd05e72e05a5a85e07e979fe0c7f0c7f74389fe77cad4e8fafa05112e00e81e0880ba0396fe07dd07e78e06e8444b4bf1fe0c5f4b4b178f70c5f0c5f0e7a4fe1e4b311333a3a0e73ae70c4fdeffe1e0143f1e0c4f3110e036e00c4fd00d003eb0e07dd00e12e81e01e82e088044d0c2fecfe0c2f3e7aafe70e4d114311333a3a448fe48fe4e40c1fd3e0c7fe00e21e0c1f3110bdfebdfe4e20c1fd0e03aa0da2e47ebfedada172f0ba170f44dda3e81e4b5111eda2e41e84dd7eda5a5a85e2be816ffdadac3fe344dad2e82eda5112e283e2882156f322e36e48e20e17e843a3a3e34a4a,0x5e83e2820e31e2880e22e32e1a4e31e42e35efa8c4fafa1e31e9a0e46e31e9a1e21e9a4e23230e23e35e40a0a30e42e30e25a5a33ae2449a9a9bfe2a0e9ad9a9a4a4a1e9afbfe4a4a42e4a9a9a4e4acad1ccfca1cafd0fe9c9c1e08efe0024e09c9c5ecad00dfb81c7ffb4e7a1c4f4880e4a0a5e89ad1e4ad81c3f19a40ddd49a1c2f0ffe0e4d3e4d2e04d1e48d8d01ee0dde06b6bce01d1444a44d0e9a771b9f31a111bef12202225fe1bdf31bbf9c9cbaba1b8f3d10a00bfe1bcf10101b7f949ad01e9a0e48811d1e01e9a3e06e43e01e249a3a0dfa1711d811227004dd00e8d1eba3e47e7a4e8449a9acffe2a9a9a4a9a9ad0e9a4a4a1e9af9fe4a4a40e4a72e4acad0eca9c1b3fca1b1f1aff0e9c1e01acf0020e0ba3ecad0e09cdfbfb7a7a1aeffbfb0a3e7af8fe4a4a440e7a2e4a9ad7a0e4ad7a11aaf9adadad70dd0ffe49a07f7fe0e4d3e4d2e04d1e47ad7ad01ee0dae0baba5e01d1444a447441a111a6f122022ba22d10a02e7a07073a3a5e30e7cefe7334e78c8c0e77e3b0fe0330e013fe13fe0e0331e00e7d3e7d2e07e901ee09ce0225e014fed74a8dfe4373196f33a41a1f19fe9afef6feba0ccfe23023ddfb7799fe770e3a2e83fafa70b0b77f4fe3a2e72e814fed3e14fedcbfe33663a14fedadad00220d414fe198f05195f55a11204dd04d490e499d9d3e0d92e43281e26e430affe01e2192f4e023a2,0xa5e3d4e32e9dfefe31fff30200f00ffe0ffe0e8202198f95e33e095e70e5b20e0d1e31e0228801e3d72e340e7d76e32e01faf95e0280e04d4fed040a0a16fe0e416fe16fe1a1ad1e01e416fe016fe2e01e41eff16fe6e74e20e04d3a001a1911d1d9090e01eef820e0d43d1b2e5bd0e3d05e9d00d1e91e43281e200f5fe1e90e7d1b1bd43dd3d03ad3a0e21e91e01ecb4dd01e49092e0d0e4d0e430d6e00e21e01e21e70a0ad1e431131e0d0d6e2994e01d411449a9ad9a074f3e4a1a111e8f011229c9c25fe1e7f0efe3e0d10a01100ffe20bfe1e6f51e4f501e5f049ad03e9a0e416fe16fe11d5eba5e4a6e43e01e249a3a0e0fa1511d1d100282002e32e7a5e3fdfe7a7a0e0a3e35efa11fafa33117e33e10e87e3882e41e2f4337e2125e85e3223221e84e41e1f49e31e2d21e81e32e9a79a6e32e9ad1e7ad40e37a7a3e82e3d430e49e34e8774e03e219ee09feae34e7a224e8b2fe1d5110e433ad3fedfa11510e21dcfd6fe1a0e433a1daf11a1e433a1d9f1a1e403a1dbf2e3afafa3a0e47e3a113a0e20e3a4e23a23a0e24dd1eda5b5b0056e2dce2d4d1e2023a0caf0caf1d5115151b1fe31d4f8ffec3fe0e3afafa88118810e3a5a0e3a10e7a1d6f1e7ad2fe20e87a7a3e83e3afa151151517afe3fcfed1fe156f213ee04fe5a5a2e5855e82e4d22d83e2d2e26e82e27dd0fafa0e80e13e7a883e7a2e4d22d83e2d2,0x33d1e34430e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1541 [0x2394056da1218300878bd1234008712793406127934008712791834071279183400808bc1183400871ea183400871ea21834008088a121834008081b1218340080861218300876121830b876121826d30508641d121830508612c218305089b121834008089b61218305081218346d0571219d340571219d183405081218340b7d719612306123409c61961218307199b12183400812183409c7bdd8ed1234050876d8ed12340508123b2f40561b92340573a6123561235c0563a6121835735d12183407121835c057bbe123056121c2f40568b12340576127835661278183571912783407121834066d77ed1234008767ed12305730d121840087630d121805730d1278405712e940086612e90569ce12e9405712e94051e5712e9340087612e9305712e91840087612e9180571912e94063a12e9405712e978405712e9183400808612e918305081912e934073a12e934050812e97834050812183d1d057128b2f340571910a23407121834083d70de1234057c91183400876c9118305748121840087648121805748127840571280e4056171840086617180561917184063a171840571778184057171840f867b17184057171840e8573811840563817405638171840576a7184056097184056171834008761718305719171834073a171834050817781834050838118340571721840087617218057191724063a1724057,0x120c2f40561234c0d086b9d12305617240c0d572812340c0d508c81234c0d087b9dc81230571232e2f056125a2f4056db123ca06123ca0086123ca0508791d123056123f0e056123ca07dd5745d123ca0570b123ca0574812ca05648123ca057172ca056123ca0495728123ca057c8123ca008791dc8123057123ca0c0d57db1239406f8e1239405712394008612394050876123905603e123940612394098e69de1239405712394079d57a81239405712394049572813940561239340087612393057c81239400876c8123905712392b4057123940c0d571239ca056c81205d400876c81205d057122b05d40571205dca056aed123400876aed1230571231e2f0561]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1307) (nx := stop_x_6) (dH stop_P 522 3535 [0x889198f028222ef228f0e4260f3e4d2e24239f1e416fed16fed1e28e423bfce4004e2227f0e20e3223e31e233247f322334e4d49e3231e2d2331e4d4d44d00dd3e2d1e2d49237f9ddd220e32e223af2dd5e200e2226f220eabd3eabd0e3d27e9d99d1e91e43282e29f5fe94d1eab3dd3d23ad3a1e2225f28d820e4d3e4d8e2d6e206ee4d1e4dddd0e2d22990e24ecb4dd24d490e499d9d1e2ab0e4d0e432d2e20e022df1e2225f0e4d4d1e43dd31e2d2d1e00e6bd20e4d3e4d2e04d1e48d8d01ee0d03ee06b6b2e00e4d3e4d2e04d1e450fed50fed5e0d4e4d3e0dde0dd2e0449a9a220f4ffe2e9a49a333a3a49ad42e9a4d9a2e4218f4fbfe1e4f9fe4472e408fed1e08fe329c221ef08fe21cf21af22e9c2e2217f28efe1e21acf2202e208fed0e29c9c2d00fe347a41e00fe9219f00fe990a0a4e941c4f1e4f8fe0e7a2e49ad0e9a2e4d911c3f1aaf9a40d0770dd0ffe49a0770216f1c2ff7fe4dd21e4327a2e20e9d22e90e21c1f1e21a8f1e7ad42d2e93e27a7a43a3a1e30a0a33dd7e39a9ad7e3dd4fe1fdf31f2f9a9a77cefe78dfe4aafe74770e320ff1a30e08fe3320bf0e3209f331e08fe3e308feb3fe1fcf31f1f9c9c00b0fe0ccfe2c7fe02009e3d0e3d31e9205f99d990e31a1a1efb1e1c31a1a333a3a499fe1e92e40e0adce0a8c3e0a11d1e30e92eaa1a30e188cbfe330a0e141e100e3d2e3221e31322002,0x1e37a7a02e300233d1e34433d9a5e30e7a07a6e30e82029ad40e9a1e41e4a280f6a27ef27cf00e9c1e21e0dfb347a1efb33fafabefb3e41e9ad5e9ad7a7a9a6a6ad07700e0ffe0d49a07707a7a110ffe0ffe2e3fafa30e72e35eba3e0206f0332e033001e30e72e307ee05e3205f7335efb1e3774845efa8c7fafa1e31e9a0e72e35eba5e4a204f0332e033001e36e70a0a30e72e30e05a5a33ae043a3a2e310e31e4a9a9a8c449a9a4e43e320e31e008fe229c9c1e24e373a3a0e32e9ad9a6e39a9a33770e3a4fe1e9a279f39a8c8c0e9a0e31a1a33113310e327af1e3000e3143f278f39c08fe08fe0e9c5e39c9c33d1e31130e0abe30e82033e4fe4e0ffe330e0ffe0e4d3e4d00ee2be905ee23e90e4d2e4ffe271f1e4ffe3326af9a9add5e3dd4260f9a43425ef41e4ffe254f249f240fd9a9a4348ffe41e4ffecefe48fe8dfe232f0e422cf40e08fed0e08fe26df1e08fe326bf33268f30e08fe265f08fe08fe3225bf2253f248f23ff1e08fe32d1fe2b0febdfeccfe231f0e222bf20e08fed08fe08fe222e323d223d2d2e00fe1e9267f91e00fe0e3425af41e00fe923ef934841e00fe999fe9230f0e422af4326af9ad5b31e5b1e4239f9a1e8c88c8c33d1e30e93e30d3f264f3258f923df889cbfe22ff229f4d9a33440e320e3d3e3237f32288233d1e3d6cfe4e31e6cfed9a7e36cfe263f3257f251f923cf30259f,0x11e905ee68e10eee007ee211ee05fe1e36fe7e51e36fe327af31fe31fe209f1e8f1e51e36fe1bef31fe31fe1a6f1e5f6fe33145f07ee532a0f36fe30e36fe3329cf31fe33283f27cf0e311e3268f21af0e3d0fe1aff3f6fe0e3e9fe5e3d6e3fbfb772e3267f219f2e3881c7f1aef3481e315cf33d35ba2fea2fe30a1e0bfe1e31e9a0e0bfe6e32e9a282f9a31e9a266f9a0e39a9a314fe0e315bf43a3a2e3d9a40e17e318fe0e4a0e41e316a6afafa0e6a533110e32cfe0e0226e373a3a0e32e9ad9a6e39a9a33770e315af1e9a18fe18fe9a8c8c2e9a0e31a1a33113310e329cf1e3baba0e3a7fe2cfe2cfe9c08fe08fe2e9c5e39c9c33d1e31130e0abe30e82733e8fe4e0ffe332e0ffe0e4d3a9a9ad3296f0e3d3d9a9a434291f1e6a339a9a4a6e314a4a0a4d9a9a434b1fe333a3a1e44a4a3340e2cfed3e2cfe3028ff2eca2e31007b01e2cfe327afe1e2003300e2cfed2cfe2e6a3d2e323d22e31e7a4e4d435e6a1e32e7a2e4d00d7a3e0d00e37e06e2449a9a28ef6a2e9a49a2e6a1e9a511be2a6e46ad1e6a309c2e6a5117e05e26a6ad0e09c9c0056043a3a1e3285f9a33dd6e30e9a3d1e38c431e4a0e340e3289f2cfe32cfe2cfe6a33286f0e3283f330e9c1e308fe231e00e325e3d0e3d3347a2efbbe9348333a3a2e41e93285f9ad5b32e5b7a18fe18fe0e90e4a18fe18fe33d1e37a7a1e3884d9a33440e300e3d,0x1e9a0e31e10e39a9a314fe9a3d430e9a1e3d40e3779a9ab4fe0d8f1e9ad111e9a28af3344d68fe9ab5fe1e4a441d14a39a211f68fe71d1297f272fd0e9a14fe14fed31d14d414fe4408fe08fe2a4f331133dd3310e350e31133296f28ef33d1e3271f220f0e3b2fe39bfecffe319fe0e3a9fe0d7f0d7f7e36633dd3360e350e31a1a33fffe28df33d33270f21ff0e31cdf1b4f319fe0e3164f08fe4e31a115100d3220560b66562fe0e2d560b66522fe293f26ef03353dc5fe6532a4f1d511444a33a2a3f331dfa11512202a2f330ba2e3afafa3a0e46e3a1e9c3e01e23e00e24dd01e3a0e45b5b0e0ffe1e01e0ffe2e06e205e22a1f40ffe030e201e31e9a0e46e31e9a5e4a1e23e00e29e1a20ff6e1a1a1f33a5fe16ee0b16ee61e120cf19e61e1cdfe33148f3fa0e32a0f0e31a1a33289f280f0e326df21ef0e31ccf1b3f31a1f0e3c4fe5e30e08fe330a444a33ad33449a3a3a1e310e5b8c0e5b10e329ff4e31133287f27ff0e326cf21df0e31cbf1b2f3cdfe0e3eafe10a01101010a215c8e50eee007ee215ee5c9e120bf6e19afe3394fe40ee61e120af19e61e119ef33146f1fafa3311331133286f27ef0e326bf21cf0e31caf1b1f39afe0e3160f5e35be32e9a285f9a0e326af9a0e39a9a314fe0e3a8fe30e9a0bfe0bfe0e9a4e3fafa33117e31133284f27df0e3269f21bf0e31c9f1b0f319ef0e315efbe1ae9ae,0xe34e4d435e6a2e31e21e4d4d44d00dd3e0d0e00e37e06e20e30e20e3884e4d4336e20ecb5e82e4d22d83e2d4e26e84e20e4d3e4d0aee209ee00e9441b1b2d0f6a2e1b41b2e6ad1b42e1b511be2a8e46ad1e6a300efe016a6afafa0e6a5117e08e26ad0e00efe0efe0056043a3a0e344330e4a0e4d1b1b42ccf0e32caf0e327fe0e32c8f0e30e1b190f30e43322330e03eda2e30e0efec9fe3223e32c7f33d0e344d4332edad42e32c7f338e25e36e23e4d40e3d31e20e36e24e36e20e4d3e4d02ee2be909ee243a3a1e30e430e41e1b2c5f33110e31c0e32c4f0e32c2f4330e40e30e233eda2e37c233223e32c3f33d0e344d40e32e40e0a2e32c3f334e26e35e20e4d3e4d00ee2be909ee243a3a1e30e41e1b533113355335a5a0e3d0e4a0e41e32eda2e37c0e0223e353360e38e5a0eee007ee235ee7c08fe08fe2e9a2bbf9a2e3a2e9a29bf9a3a1e9a277f9a0e3a9a9a3a19fe0e3a168f34e3a9a3a3a2e30bfe0bfe6e3d430e11e35c32aef0e3d332a5f9a333a3a331e0bfe333a3a3d9a9ad6e327bf9a9a213f1eaf39a3d5fe31dff1d8f333a3a31c0f9a9a1a7fd9ad2b0f1a3f3314af0bfe0bfed9a3a9a9ad9a32adfd1e9a0e311555a5a51e9a39a9ad5fe9a212f40e9a2b3f9a9a2b0f70e9a8e329df9a3328cf281f0e30e9a33276f222f1e32b6f1cff1b6f31a3f0e3167f3a330e9a28bf132b6f275f49a9a3a3a0e3,0x2caf440e10e30e40e30e233eda2e32c9f220e10e33e253360e38e500ee2be907ee28e50eee007ee2ae5a7e3302f03ee45a04ee43e5ad4e5ad7dfe7dfe44e5a337dfe7dfed6e3301f2f9f32f5f4d7dfe7dfe44e5a2e42f3f33432e43e5a2eda4e5a5e437dfe7dfe047dfe7dfe4300f6e42e51e8a20e533303f3da2e32fff2f8f32f4f21eda0e52e22f2f33211ee57e27eda1e54e22fef09ee21e45a5a00e5a2e23e5a1e23eba4e247dfe33d3e5b441e5b05b01eda7e47e30e030e37fe0e5b2330e5a3e00e3880d43dd2e5bd0e3d29e91e43282e20e91e37fe030d00e44fed3a1e2d20d804dd21e430ba1e21e08e430d00e20e5a1e03e2d2000e4d3e4d2e25e901ee2907ee21e45a5a20e5a2e25a5a2e26e84e2884dddada00990e03e48000e92e430d00e20e5a2e02e843a3a1e30e430e4d7dfe7dfe45a0e32eff0e30e52fe2c8f0e42c4f40e30e40e30e233eda2e32c7f0e22c3f20e3222e36333e4d40e3531e20e34e25e36e230e22e9f2e6a01ee4a05ee427fe08ee42e30e4a0e427fe27fe4e35e4a4e4d2e27fe2e8f2e27fedd42ddf1b4342dbf1e6a331b1b4a6e314a4a0a4d1b1b4342d6f1eda2e42d3f4a4190f3433e4344d1b7e6a2e7f6a00ee4a8e4d6a3dd32e1f6a6a2dff6a6a302d8f2eca2e31007b01eda322d4f2e22d2f02c9fe30d6a3dd2e6a3d2e323d2d06ee008ee4d03ee42ddf3e4d2e008ee4a0bee20e32e,0x8e110ee007ee219ee61e130cf18e62e430af33409ee130bfae1309f33205ee63e1d1e1d11e27e34e2116e2dd092331133663a43a3a1e30e430e4d11453360e32eff0e3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1622 [0x4957281aa234087281aa234008086281aa230508281aa74057281234074d7281aa234074d08bb281aa2305081236d2f0561234f908652d12305617240f957a81234f957281234f90872812340f9080852d2812305752d281230f95086281230f9508281740f9571aa2340f95081239e2f0561c72f24056db1235a061235a00861235a05087bb12305612321e0561235a04a5748125a0561725a05676d1235a0571235a059dd7991235a0571235a04957281235a0087bb2812305728175a05699281235a0508287a1235a05081235a0f957157d23400876157d230576a1234008766a123057167d23456123456d5612311e056dac81230087c81ea23400808c88a1234008081224d340087c81224d3400808dce123400876c812300876c81230b876c812c23050813d123056c813d123057c8123d1d057c81234083d748c81240087648c81205748c810a4057c8172400876c8172057c812340fa7c8123404908084bc81230576c8123049508c86823400876c86823057c85823400876c85823057c82823400876c82823057c82813400876c82813057c8281aa340508c8281340f9508c828135a05728a9134057c8281234008086c828123050848c82814057c812340f9508c81235a057122b34086122b34508745d122b34050848122b405748122b3405081722b405728122b340508c8122b34087c812340a8e71233d2f056,0x284c1230576284c1230508982812340080869828123050828123407c728123404a08086b2812305762812304a508c92813400876c9281305748281240087648281205728174008662817056281740f867b28174057281740e8571a2874056287cb40562817340087628173057281724008762817205798281740572817404a5728a8123400808628a8123050828a81740572812340fa72815b34057992812340080899628123050899482812405089928a8234579928a823405082812381d0572893e1234050828123404908084b2812305762812304950860d281340572817404957287a1234008086287a123050848287a1240508287a234049508281234012d7281234d3405081aa2340861aa2345087481aa240571aa72405776d1aa23405081aa234059dd081aa234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1307) (nx := stop_x_6) (dH stop_P 781 2883 [0x114310f0e330cf0e3ec0e32f5f334ffe4ffe33279f1e433220efe0efe05e8a2e308fe33278f0e23e32f4f33d5e30e41e80e1b1e355335a5a0e32d7f440e0a3e83adadaebfe5665a2d6f10e3a0e283eda2e3a2d5f220e10e83e25a3a3a60e3a170f2d4f1256441b1b338f2a1b5e4a3e41e1b4a0e4cad8e01e0efe01e8ad1e2441b1b336fda1b1b41b2e4a8e44a441e1bdad0eca0efe2e04e2022110edad0e00efe2243a3a338e2a5e3c6fe70e33e01e316bf00e31e03344dda332fda32ff32dfda32bf33d2e42d3f3e4155f328f4dad332d2f3e2154f327fdadad0032afd22d4d32af0e0326fdd0329f0325f7dd00e7d1e01e803e2324f884dd0887e7d0d01e2d3e02e8321f434331ff33a30ff30af2a2f3f4a7141f320f2300bae3fe3d2f2fd4dd22830e031ef04e813ff883e0f5fe20d3a00330df11230ef662f1f010e3a002e3ad02e3a2e03eda2e3a0e05a5a3a3a1e00e73e85a2e5ddffedffe40e5448e533dffedffed2e331af314f3310f41e5ddffedffe1eda2e41e530ff3341fee07fe33dd0e31130e0a2e32fff0e305e32330133d33a3a0d022ddd10a2f8f0011225d25a5a0d02d44d40e30e40e0a2e32f4f33225e34e2336e2d414fe2f2f229225d25a5a0d03adada1e30e430e407fedffedffe45335a5a0e32ccf0e42c5f0e410e30e40e3a1e30e430e40e1b1e355335a5a0e32cbf440e0a0e30e40bee1be907ee2,0x60d0e7d3e7d2e001ee782821e0ce7346f8e0192f002823a0d3a27d2d3e7d7d005347f3e0d01ee0d00823a3a880329f00443b3b345f6a3b3b40e71e3b3119e2a0e71e46ad0e6aba3eca3115e00eba2e8ad0e0ba0baba0443b3b342f6a3b3b0e70e4ad3b40e1445540e14556a6a5a5a3e2a0e46ad0eba0e016a6afafa0e6a5500e12e01e8ad0e05036060aee003ee503ee28e10eee009ee28e5a0eee007ee2da0e3a1b1b3a334f3a3a1e1b5a3a3a110e3a2eef1b3a0e11e3a4b3a31e3a5a3a3a60e3a1b33b6fe66305f4a0e9a41b31bf66304f2ebf4b4b441b1b33efe0fe0e44e07fe35a5ad1ee0fe1e1b31b1b33af30e1b441b1b4b4b333fcafe43a3a0e307fe308fe0fe2f0f2cef1b1bcafe43a3a0e3440e30e41b4533113355335a5a0e3d440e10e30e40e8a2e3dada338f336f3332f33d113533110e32e8f2d0f30e11e315fe3dada1e353364e3337f335f3331f33d662e32e5f2cff30e1a1e315fe3da1e353360e32e2f22fe8cfe2502ee62e333bfd3339f24e62e2322f33205ee60e30e235eda2e32cdf0e22c6f20e30e252e34e031e72e30e05a5a331e00e11e3000e34e031e72e30e05a5a331e00e71e30043a3a0e31b1b2e3321f331e1b31af33110e31c0e3301f2e3770e1b3a3a0e1b1fdf31b2e3320f3caca1a1a4e30330e0efe1fcf30efe4e32fff33d0e30efe0efe7e38814e37e01faf3043a3a0e3441b1b32e4d,0x4fed2a1e3bd0e732ef771e14fe5fafa552a2a5a5a6e2a337d4373f2a2a555afaddcad00347f00d8e111ee06e19e01bee61e1371f19e60e14a4a31ff196f709ee1370f9e1003a3a005ee63e1d1e1d11e02eaa3e01ce09233880affe112e82efa880e12e877d2a36bf2ad0e7369f0e732df77d1175364f760e2a349f6e2a196f736cf2a36af2a368f5364f776348fcad00367f0e032cf3eca5a114e03a1e0505a6060d366f5a0e0347f6d365f50e0347f63e7d7d00dd3e0d6e082928800363f0363f2e0346f1e0affe0d05a0d1fa00347f0de511ee71e59e08e50dee008ee23e5a05ee75e5a5e75a04ee73e5ad4e5a751fe51fe4a5e5a3a51fe51fe76e3a35ff7735df7d51fe51fed4e5a2a2a774a4a3a3a75a2e76e5a051fe4e5a01ee7851fe51fe2751fe51fe72e52eca0e52eca2e335ef0035cfcaca35af357fca1e50baba0033011ee512ee01dfe1dfe359f356f1dfe1e5be01e70e3a0e5a1e00e3a0eba3e07e3a35bf04e80e7d3e7d2e0de78355f83a2e031ef0aee00e7d3e7d2e06e7d0e009ee782824e0192f3e0751fefbfbdd3e73eda5a2d205a5a07e70eda88dada51fe5a880dd7e73eda1e5ad25a222e3a1eda880020e5a2e200880e2751fe51fe75a5a23e5a550e5a1e7a7e85a5a1e3a77d2a351f2ad0e734ef0e732bf77d51fe51fe75a5a77349f348f7755e2a3a3acad0034df0e032af3eca30347f4e03cacad00,0xa35df6e2a33cad1eca3a2f039ef3e02b0fe0ccfe4eca3114e03cacad0e0dd0035cf03d0aa07dd2e01e1a1e032e7d7994e04e82e7d00d93e0d0e0901e800e830e035bf1e0330e6f39df392f44a77396f5665a5a11539cf391fca39af0baba395f515115564dd23e4884e4398f4887e2d25e8223e877dd88d42e81e14fe5580efa80e580e5a2e7a2e8dddd1e9000e85880e5a2e8393f4392f5665a2a390f3d2391f15563bbfe822355f2038ff38822ae82282334dd225665a1384f4d022d2e23a2e451150e20e5a34cf4e23a3a2314fedada34cf333a2238df0e5f0e5f38bf7388f51155665add88387f21e8dadafafa15111e7a2e80065a85a686538af0386f511551256dddd1efa3e7a004e82e4d22d83e2d4e20e83e26e82288385f4bcfe5665ad3fed2ca383f151dcf5673b23a1dbf22d5665a77d21e3b2e232e451150e20e5a34bf4e23320234af225a2e57befebefe1e2a33befebefe3e2a380f7737ff77de5dbefebefed0e52a2a774a4a3371e516eefc33d70e32e70e0a2e335ef335e0883032929e033d70e30e70e37e70e0a2e335cf332e02e32e08803329205eefcbefe1e7a2e85580e51e8d2ad0e737bf1e7375f2a2a32ff77fcbefebefe752a2a5a5a6e2a1364f73337cf2a37af7351f2a2a364f555a1d379fca378f001005372f77d7dd05e7377f7376f40e034df0374f5e0880092822e7363f2e0363f03340e1,0xcad003c1f0e0330f0e02eca372f664e01a2f0534ff03c0f5cad034ff02a3a3f5665a4a4a789fe3a2fca3d4f0ba96fe5677d2a1e3b3a1f72e81e3b511552a2a5a5a3e2a2e83d3f2a2a74a3a0fabfe5665acad0039ff00e93eca5111e01e81e05a05a6030ba039ef8afe056443b3b3d2f4e2a333b3b48fe0e40e4acad00333bfe0e21ecad1e0773b3b3d0f2a3b77321f771e3b380f370e1771c0e2a35ff2e2a32e748fe5e7cad0320f3eca3110e0333bfe6ecad0e035ef03d0eb0e00e4d2e5afe3c8f2e5afedd43baf3b43bef43b8f2e2ad3b3b439df4388f40e5afe443b3f43b0f44d3b3b737bf37af7369f368f75afe2a2a34ef0e2a3b3b0a778ccefe8dfe0e3bfed2e3bfe3bffcaca3bdf03b5f2e8a39cf2386f223b2f23aff22eca379f0365f00107b0008feb0feccfe0e3bfed3bfeca1e0dd22dd2034dfddd00e43baf3e4d2e009ee406ee00a000e2004dd5e03b4f0e23e00e22e7d4d44e03b4f1e21e01e4d4d44d00dd3e0d3e03b4f0d8e23b1f228e01100200e4d3e4dbe0d01ee006ee2224f0220e4d3e4d0fee20bee0443b3b3adf2a2e3b472e2ad3b8e44e713e71e3b47cad1ecaba0babe213e011002cacad0e0baba0e044d2a3a8f2ad3b3b73a3f73a0f7e2a4cefe38dfe0e7d11737ff377371f177ec0e2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1629 [0x34010d71724010d6a81234010d7668123010d761fc23561fc2344a571fc7240571fc2344957681fc234008086681fc23576681fc230508681fc234078e081fc234010d71237d2f0561392f340561892f340562ed123056612302d5698123402d571724002d57a8123402d572ed6812305766812302d57fb123400876fb12305798fb134057fb1740561292d34008761292d305765812300876581230b876581226d057eb65812305086581261d3050820d658123050865812c230508ddd6581230508658a62f12305089b5812400879b6581205798581234008086985812305089858123407c08133d23405798133d23405086b581230576fe12340575817240087658172057581240f86581240e857a8581234008086a858123050858125b3405084b5812305760d5812340508c4d1724057cc124056c4d581234008086c4d581230508123ad2f0567bd1230561724069d577bd5812305768581240087668581205758124010d658124002d57a3d123400876a3d123057a3d174056123ee2f0561209d34008761209d30571709d4056da281230087bc281340087bc28123400808281ea340087288a123400808281b123400808143d234008728143d2340080848d1234008762812300876281230b87eb62812305086281261d3050862841d123050820d628123050862812c23050884d6281230508bb62812305084c123056,0x6487a120577a1724008767a1720577a7240495770d2340564b7a1234957487a124495770d12345670d123449577a12344908767a12349577a163d234050870d12340576123012d612359012d61724012d6487a124012d748a87a124570cd1234008760cd12305762d12340087662d12305762d17405662d1234049508123ce2f05662d1234012d712a2d340087612a2d305712a2d35905712a2d3407dd5081270e405617a2d405612a2d34012d71e0d23406681e0d2340766812300876681230b87eb66812305086681261d3050820d668123050866812c230508edd6681230508668b3e1230508986812340080869868123050817d12340576b681230571a72f234057681724008766817205768a8123400808668a812305084b68123057f9e1234066123010d612359010d69812]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1307) (nx := stop_x_6) (dH stop_P 983 2494 [0xb3b3f6f2a3b3b4a2e3b3f4f0e4a774771e3b5570e17552a2a5a5a0e2a3b3b4e71e3b377cad0eca0eba3f3f0e0baba23eca5110014e0110030ecad0e0baba50560600e4d3e4d0aee205ee0ae20e08e5a6e04e5a0aee4a1e5a9e043a3a0e31e9a5e32e9a18fe4a4a1e9a3f2f2e4a330e4331eca1e32e9c2cfe1e03f1f2e0330e25e30e4d3e4d0fee007ee2caca1e3b3cdf3b3abf3a334f3a6ffe1e3b5a5a37ef0e136ff51e3b4b6ffe3a3a1e21fe65a354f5a6d65a773b3b3e6f0ecf1e3b37df0e136ef0ecf353f113377d4d3b0e4d4b73b3aaf33663a4a74b773b3b3e5f2a3b70e3b3ebf740e711770e13e71e3b9a73caf3b4a77d3e9f1382f66361f30e3bd0e413e8f381f66360f9a773b3b3e4fe1fe1e73b3a9f0e74efc55a5ad1ee1fe2e3b0e4bd3b30e3b73c9f77354f2a3b0e7fc36dfe1fe352f1773b3b3e3f0e2a3bd3b75570e17552a2a5a5a0e2ad77112e79a71ecadd2a2a3d2f3d0f3c8f3adf3a8f393f385f3332f36efed11d5537cf0e136af5345f11342f15fe6efe330eaf0eaf0e9f2a2a65351f563d6f6519fe19fedd3d1f3cff3c7f3acf3a7f3331f363fed66d5115344f11341f15fe63fe33caca2a2a653d8f563d5f653a6f56cad00baacfeba03a5fc8fe056233ddf563c4fd56cad20babad05603c3fd0566556256cad077f2a7f3c2fcad034ffcacad005ee6003cef003a4f05e60baba00323f1a2f005ee6,0x1b4a4a0e31eca1e32e0efe7c7c334e00e0efe008e31e1403f0e10e2a13fffdada3faf0e1336fcffe6e1556a13faf3f6f3378fe112e6a0e01fe5654e1a3fef3f9f0e1a335f1b4f6e1a3f9f3f5f335cfe111e6a0e01fe5653e01fe02e2000e01fe550e00e23e01fe000e20e01fe1eca1a00105d010d331e02e8a1a2222fe22fe026fe26fe0e21e6a1a0001fe01fe026fe26fe0e01e1403f12e2a444a4a0e14e2a2e11e4a4e454411d110011e00e26e01fe004e25000e0dfe2a2e4a145402f411a0105401f04a4a0a4a5400f54add00e4a7a3e4a2e05a5a7a3e0117a7a2e08802e7a5a554ad07a03e10e00e1004e13e0baba1e05a305e100883e4a5e01e13e02e7a440a0a3fff6a6a1e0a111e4af9fe4a2e41e0a3112e6a3f4f0e4a3f2f3e4a18fe2e46ad003fdf6a6a111e01acf06e8a31103f3f0e03f1f3e02cfe3e8ad0001fe01fe03aa046e0adae0de204ee4a5e210a0a6e15e01e200100e12e01e7da3e40e11a011dbaba007a7a3307a7a4e13e27a5e10e7a882e20e01fe7a7a21e7a00e77a7a00e30e00e15e40e0a33ce032e231ee2c3e6a111e6a1a0ae10eee007ee209ee13fbf6e12e7a3a3a005ee65e1d11e00eaa9e06e24e12e2004e13e02e20e01fe7a7a0440a0a3faf0e2a0a4a4a1e41e0a114a4a2e16ad0e02e23f8f1e6a3f7f10e00e10e6ad0001fe01fe46e0adae09e206ee05e210a0a5e1d12e03e84e00e2443,0x3e4a0e0a887e00e17e8110e02e80e12e1a5a5a03e13e81e05a302e10e03e4a5e03e1ae8440a0a41af6ad0a4e4afbfe4a2e4d0a42e0a3112e6a407f6e4a27fe2e46ad3e08efe02e2bb0e6a417f0e6a415f30040ef100406f6e07c3e8ad0e03aa00eff0e41d153e11a011fa55e1222e80e12e1a5a5a23e11e83e25a623e101ee4a05ee404ee109ee1a417fae1a3f8f0021bdf011ee0b0fee00bee22efa3e81e4a2efa6e00e0a5e846e0ad0fee009ee21efa880efa3e42efa6e20e0a5e80e1a0e21e00e1410f1a02e1a3f8f2e01e8a1a0e0d0b05eca1e086f415f0be54e8a003300bee55a2e31e07e31e833d1e38e4a0e0a9e39e25a5a2e21e855221e8412f469fe14410eca411f221e0e2fe0e6a410f6eca111e8ad0e05d06ad11a10e1a01d69fe69fe144141e1ad1a0e06e4a2e1abe05e28e10eee007ee28e10eee009ee28e10eee007ee209ee140ff9e1003a3a007ee609ee140efae13f7f0021bbf004ee62e16e83e04e80e40a0a4e1d13e0d101ee08e21e15e83e24e80e10e21e00e15e1a3e01e8a1a0e05a600e10e21e00e12e1a5103f7f2e01e8a1a0e0d60444b4b40cf2a1e4b409f2e2a407f0e71e4a1b9f1e4b5112e2a4b4b2e70e472e4bcad408f0e0406f0eba1e01b8f1eca5110012e00e200e10ecad00d005607ddbaba006e83e04e80e4d3e4d0aee20fee00a0a0e043a3a0e31e1b5e32e1b27fe4a4a1b1b36e2a0e,0x127e6d11311a0808801e4d0e1d16e25511512e4550e18e2384f332e4ce2003305e103ee1a0e52e1a437fae1a383f33204ee514ee0b5e1c0bee246e0ad2e21e41e300ee21c1c07ee22e30e1a117e31e23a3a4e1a0e20e30e10e33a3a2e7a1e1436f552e13e2a2e44e17e2a2e411d4e14e8a2e54e02e27e545a5a3435f2e375e3434f433432f44311752e31e55a5a3e2a1e473133dca2e3433f0332eca0e31e01e20307e560e30e4d3e4d0cee203ee0be2d5a33023110555a2de5a11ee71e5a9e00e30eda3e38e44e51e5a8e245a5a1e3110bfe6e3113342ff433d3e342df40e37330e40e3fafa10e3550e3113342ef04e342cf20e30330e2ce54eda6e31130e24e3ae25a33001e5f103d20e4d3e4d10ee007ee20e4d3e4d2e25e901ee2907ee20e52eda6e30a0a33e43e38e2425fd11d6a5e0a41ff112e2a1e0a41bf442e69fe6add6a0e0a4a4add4a418f111eea1e44a4a4fafe41e0a424f6a1e4a0a0e41e4a69fe118e2a6e11e2a141af8a8a0e13faf338f9bfed1d2e155412f3e13faf40cf33342f112e6a65652e1a419f0e1a3f9f337f1cdfd1ad2e1a55414f3e1a3f9f40bf33341f111e6a656560b5640af33611a00105d01060b56d3305660b5625611a2222fe22fe0e26fe1060b560e22fe5560f0f416f540df0e6a1a0611a0060b413f01fe01fe5002ad151409f34a4a14541ef41fa51408f311a010541df04add00e8,0x11d11e33e10e1a5e30e1333e18e31143a3a3442f3e31e4110e30e41efe1efe4e3434f0e342df35e433d8a0e31e2110e30e2bb0e8a437f1a1e3433f0e342cf34e28e36e11a1a0e2441f14e317ee61e1d29e61e1d33d0e12e81e5a43bf12e22e10e243ef121e122de42e2d07ee45e2d88d1e21e1d17e23e81e55e15a1e63114113314439f12eea432f0e42e143af121e5438f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1563 [0x876cc12305707da8124057cc1240fa6cc12340fa7a81f3d24057d4d123400876d4d12305798d124056a898d124057d4d12340fa7125b3400876125b3057125b3590579b125b34050865d123056129ad4056a8129ad4057125b340fa7cc125b4057cc125b340508125b0dd405799612308699981234087991b9234050899610a2357991200d340508991724008799617205799981724050899170a24050899a87240579948a81245799a81234fa799a8120dd457a870d12345799a81234087996a81235799d4d1234050899125b340508db12381d0612381d0086481281d05617281d0561f0d234008761f0d2305717f0d4056a81f0d23405081f0d2381d057db1204d34071204d34008761204d3057100e240561704d40561204d381d0571f0d204d340508db4b123064b1230086db60d12340760d12340087660d12305716ad240564b60d12305716ad2404957163d23400876163d230574b163d230571492f23405716c240495710a23449087cbd12340574bc91230574b48120564860d1405648163d405617240490874b1720564b17204957617204957170a240495081724049f87f6d1724057f6d172404950817240103f577b17240495084b1723057f6d1234057a872404957cc124049577a1ea234008088a7a12340080867a1230860b67a123571272f2340577a12344a0878b7a12340508c3e1234057487a1240087,0x7b17234025d08123d0e056ab12305612359e85612b2d4056b0d1234057ab1723057c9172400876c91720571a1234008761a1230571a98123405081a123404a50812329d05612cb340087612cb3057a81ea23400808a81b1234008089ba81234087a8182d23405080ba81234087a812b2d405748a81240087648a812057b3d124056a8b3d124057a8172400876a8172057a817240f87a817240e85088ce172405712894056172894057a812894057a81728940508a817234008086a817230508a812340f87128934057a8128934050861230fa6123590fa617240fa6a81bcd2340fa0848a81240fa7a817240fa7a8172340fa08cc12400866cc12056cc1259056cc12404a5707d124056cc123400]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1307) (nx := stop_x_6) (dH stop_P 1092 2742 [0x7f134e145545e10e338af35e1456f034e10558e30e4d3e4d0fee00cee25e12e85e1455f280e14e86e3a5e1d11e21eaa1e83e2112e84e28e11e74e19e2a1d4f33544e11e0ce143af0fcfe33507e65e10e89e17e85e62e10e89e65e15e54e10e5a5e51e81e22e82e21e15a1e631144ff15454f10e53e11e54411d4e144efde65e11e50e12e85e117fe17fe3e84e3a05ee11e85e117fe00ee12e3a45fe845fe45fe0cee1333a3a3de903ee19ae100ee05e111ee07e1451f11e0f4f0eaa0f4f0f4faaaa3117144ffd144cf110e41e1330e143a3a388f8ffed11d0e11a1a11e3ad8a8a44df8a8a3a1120e11e8a8112387f88d2fe82e21eaa0e217fe17fe2e3a23aaa22817fe17fe5e11e811a449f11211880e10e803eaa5e1311011a44bf11011330e12386fd1feaaaa23eaad3a00e11ad5e1ad1a3e21a1a16fe1a1a01144af1a3e20e1a21a6e24dd0e2d441e18e44e20031e12e2d21e1a05e1d11e21eaa1e821a1a2115e823a2211a26e1225e15e1a0e21be211225a628e19e48e25e11e26e10e1a33224e34e10e5a5e54e83e23e7a0e2447f11310f3f7431f740bfe44446f12c10e43e1311d3443f11442f8ad112e8a385f33da0f2f55436f2e5435f2e511dada05ee50e30e1a0e3ae63311ce39e62e1002e37e15a5e63e3445f113444f333e2a11d111a1a2011d16e3be61e11e35e1443f331e10e30e14afe4afe8e32e13a3a4e1,0x23fed23fe4e3d23fe8e89e146af8e1393fdab2feda00ee69e1462f2e10e57bfe0e60e1469f2e61e5115546cf1150e62e2a33454f51d25a0e50e5a1468f14e1a5546bf7e6335130e6d2550e5a1e146af1eaa469f10e43e14eea3e1ec0eaa463f0eaa461f71145af35e411d0e1468f0e21e12e29eaa460f022459f35e217feaaaad111a1a03a0344efd11a333a0383e320e1a5e33e1441f32883e7a20e7a1e243ef820e82eda3e81e4467f54113e80e22e81e2466f521e80e52e4d4555e2d23e84e1412eea392f443e5464f1e153eea45ff0e4439f5112e8a391fdada0e1a551e1465f526e5438f50e6d53212335a030330d5a5a212135a30df33045ef305ee61103ee404ee116ee61e1463f5e16eea390f3a3a403ee15e3a4e12e238ff3a3a2ae1225e10e4d3e47b2e21e41e3a01ee2107ee21e1462f2e6772e1461f772e170e19e2a45ff147743311d5e1460f008e11e2002337e60e4d3e4dae01fee2d21441a077d0330df07e6110e25e1de27e31e10e42e38e41e1d302ee1776e32e145cf133e145af10e37330e43e1a3e12e32e145bf03113e3459f20e30330e27e30e4d3e4d0dee008ee20e4d3e4d2e27e901ee2107ee25e1a9e61e13e43e3a8e21a112e29e1452f6e138ef3a3ada16ee602ee10e5a2e1451f4e10e5a2e138df3a3a16ff09ee63e10e338cf5e30e6a34e14554de1d332e11e3110e31338bf30e10e36e645,0xf881e1f32e47485f0a47ef470f132c3e30e8117e31e7a3a3a4e1ad0e7a1e3dd0e1a2e8448e347df433dd1e81ad1a440a0a443d440e5a7e533114a5e32c1144e52a2a334d1145e5488f0e4a480f2e42e52eca1e31e8a1e50332eca1e5487f0e047ff2e211ee57e0be211ee04e10e5a1e08e32e88b15e00e7d3e7d2e0de732822e020aee0ae15e2a2e44e17e2a2e46e11e02e24e13e02e29e52e32e87733484fd4e3000e346ff32e7a3a3a1e7a07a7a8b0e7ace5331a1ad5e381a1a45e51e87a1a1a45e5d7a3347df2e48e1a3eea1a1a2e41e1a5e50e7a332e41e31e1add0e12e87730e0a4e3000e346df330e03346efd1e875a5a1e3733e2a331146e310e7480f41e31143e3465f3031eca2e310e047ff01e31107e30e4d3e4dae003ee206ee02e3882e232e447df44e34e846ef23e3d0e32e857fe57fe1cfe1cfe6e30a0a33d44e85b5a5a0e347bf33479f331107fe0e35e5a550e31133473f433d7e3464f31334396f1e31a1a12e31133472f04e31330395f2e3035e533d5b1e34e5b2e3d33550e31133008e31330394f3d5ababa035a312f330d32e5a5b5bdd5b1e5abe98d85b1e5a8d83fcf1e805ee5a0e4d3e4d10ee009ee20e30e20e3884e4471f4337e246ef25e81e357fe57fe1cfe1cfe5e5a550e30a0a33d433d0e3ae82e31a1a15e5a8e54e88b37a33030d37a335a0011023fe23fe777a7a2e5a330a0a15e5a1e52e,0xfe3dada2e40e12e6111e41e50e155479f1e153eea4b1f0e451d212811a077478f03312f01e11e314e31e1552e13344444f333e1330e11e42e1a6e20e15e82e10f8f0f8f331133113356fe56fe8e32e13a3a4e14aff33e1330e10e1a5e31334e14aef318e311d11d0e11a1a1d0e3d331a1a15e311a1a131e1333a3a31e811a1a1311333a3a30d3307a0e8b0e12e31e80e7ad133490f1a9e33e143a3a330f7f0f7f1e3d4a8f440e143339df3448e3480f4334a7f4a1f3311330f6f4a9f0e123339cf3bbbb33493f1a5e347ff0334a6f4a0f3318e344a8fd2441a0e21a5e40e0a48ef42e20016fe16fe01e249cf2499f01a1a4d3a2211a0e249bf0e30e235e40e0a9e306fe06fe0e80e06fed3e06fed0e3d20e06fed06fe0e449bf33d3a3ad21e06fe6e323fe23fe30481f2e06fe2283e2828239bf881e3f884dd20e40e0ad12e2d2d1e230301e06fed0e432d1e20e323feae21e306fed3a1e32e81e06fe48df06fe3442e30e24e8448ef3a206fed448cf0e2330eea1d11e411443497f4111a11a011003496f04e1a20e1a3e42e1a6e21e1a0016fe16fe0114dd21e43223fe1e21e40e0ad12e25a5ad3e22e23fe1e223fe23fe230e23fe9e211a5a334448af2223fe23fe2209ee1a493f4e1a0e52e1a39af33172f04ee514ee0b7e1c492f6e1a7e1c399f33da46e0ad0e3d31e0a5e3d2e0a31a1a2eea3e0a1efe1efe1a1a2eea398,0xe6a1a03fe11e47749e10eee007ee209ee10c9e1003a3a009ee63aee0c33eeac2e11e44e80e12e1aae20e15e86e1005e15e1a1e09e8a1a2e011005a0c0c43a3a331e2a0e40e0a5e31e1c3e4330e03e8a2e30e12e26e3441b1b4b9fda1b1b41b1b1e44a4a0e41e1b5540e1455dada5a5adada27fe27fe444e1b331e4dad0e8a0efe0efe1e2004eda31127c224e0efe332edad0e20efe252362620fbf41b072d05a003112dbaba0d2023fe11205a008e5a6e21e5a7e46e3ad07ee2449a9a4b3fea3e9a3116eea18fe449a449a9a2e41e78ad1e8a3112e22cfe229c229c9c2e20e08a8ad0e23620faf110f3f0f3f0f9f4a7747cf4307]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1477 [0x172056617204a57a0d124056a0d17240578b1724057170a2400876170a2057170a404a571724083d617200d4057cdd17240661720f869817240f87172404af877b1724008767b1720577b17240f871724025d67b1724025d71f4d7240577b1f4d724050896d1724008796d617205796d7b12405717240f7e6172d0e056172403b617240e83b717240e8087ab172056ab1720e85761720e8579817240e850817240e8f877b1240e8577b17240e8508b0d1724057b0d17240e85081d8d724008761d8d720571d8d240e8571724088e66a1724008766a1720571724048e6167d72456167d724057172456d561724056d5717211e0561a1724008761a1720571a98172405081a172404a5081a1240f861a1240e85717240e405717240c7e5717229d056172cb400876172cb0570917240087609172057091240f86091240e8571724068e6efe172405717240df2f57d8123406d81723407617230087617230b87617226d05793d6172057eb617230508617261d30508d7d61723050861753d23050820d617230508612c72305089b172400879b617205717246d0561782d40561728c4008761728c05717240b7d682e174056981723400808698172305081b9723405086b17230578b172340508cdd12340661230f86123590f869812340f87617230f877b123595616c240561f4d2340577b172340080867b172305087b12340f87,0x48dc124057481b9240574812d1d05648b5d12405748151d240576b4812056488b12405748e4d1240574810a24008764810a20574840d124057481200d4057da1720086bc1724008717ea240087d8172406d817240087135e72400878a172400871b172400876172008661720b86617f5d2057eb6172057617261d05732d617205761782f72057d7d617205761753d205722e6172057641d17205720d6172057612c7205784d61720579817240087698172057172407c612a0e4056172a0e40571b97240570b172400870b61720570b98174057172d1d056151d724057172404a0876b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1307) (nx := stop_x_6) (dH stop_P 1210 3634 [0xa03fe03fe498f112eea41cf2e0a3aef74221f1e9f442e03fe6add6ad6e0a4dd44ccf6a7473e6a2e0a03fe114e6a11be47747e14c3f0e14bff10e2a32e1d1d7e1556a33118a8a41af113fff3adf220f342f4b9f4b3f78fe2e6aaa11363636e1a332e1ad1ad5e1a0e311419f1a1a3fef3acf21ff341f4b8f4b2f5cfe1e6aaa1a1a363638eaad4e02e351e06e23eaa0e031e23300110e06e360322bb0e6ad0e6a0ebad6e063e20e32efe60b3eca1a001103afe01103afe60b2efe1e02efe7efe4baf3e6a1a0011063afe11a011060b32e026fe60b2e8a1a2211003d022fe60b01100d62e21e14c3f12e2ad140e13e2a4e43e1ec0e6a4c2f0e6a4c1f6e4a54e411d0e11a1a1e02e29eaa4c0f6e054e20eba0e4d3e47b0fee007ee20e4d3e4dae021ee21e14bff1e3777e314e4a0e3440e11e4a6e411d11bb0e14bef12e314e00e3000e11e03e28e346e0ad0fee007ee28e10cee203ee0be20e2a11d11e4a1140e11a11a011017a5c4bbfd00110e011094b7f86e1005e15e1a3e01100904b6f81e011005a2bfe2bfe111a94b5f80110e0823fe03e101ee705ee404ee10bee1accae1a3fdf0021e7f004ee0b3aeecc6e1a1e71e4a2e1a6e04e1a216fed26e1a002e1a0e10e1a1e09e8a1a0e01a1a00d0b03bee6c31ee3c1e585e45e5a5e22e80e23e3a0e6a103fe11e4114100111a0e6a1a01101042e1a4e6a3e75e41e1a7e6a5e71e2,0x34450bf144ec0e6a508f0e6a407f72e46ad3e0231f02e2bb0e6a512f0e6a50ef300509f100406f03e8ad0e0507f03d0aa046e0ad0fee009ee20bee7d0e6ad5e009ee21e4d433d33e0ce70e0a2e3507f335e0be20e4d3e4d0fee009ee20e40a0a112e4d2e1d13e0d108ee0ae20e4d3e4d0fee007ee244dea504f0eea4f5f1b444f3f1b1b3b3f74e4d1144eff3444eef144ec0eea4ecf0eea0a0a448c8c3e48ad224f8f0e8a4f1f0efe0efe3b2f08e8a31127b7b2208fe08fe4e8ad0e2d24ebf23d2aa24f7f0fbf77dd2d03a0332d2d04f6fdd20d11203a030e44f5f3e4d2e21e4d0d2e0ae40006ee40a0a7e244d4d4d00d2d0e22e0d2e23b1f00e206fe49bf22332e24eaf22112e244d40e30e40e0a2e34ebf33223e3220e31e206fe32336e23e1d1e1d11e21eaa31104e2116e20e4d3e4d2e21e41e3aae2d3e24b4f07ee244dea4e5fead1143113eea0e9a8c434dd2e49a0e43b0f74e48ad1e8a311220e9c08fe232e29c0e23aff05e8ad0e23aa244d6a4e0f0e6a4dcf4b444daf1e722cf72e4dd40e0a443112e6a3f4f72e46ad004ddf0e6a4d8f1e022bf02e2bb0e6a4d6f0e6a31103f3f03e8ad0e0d03aa00e44dcf3e4dae003ee2227f02be72e244d4d4d00d0d5e03e2226f00e2d033e00e246e0ad0fee007ee20e37e00e35e40e0a33ce032e20e40a0a4e1d11e00eaa02ee06e24cdfd11d1c1c4c4f5e0a4bdf112e2a4e0,0x1e1a43530f44dd0e282e45e2d280e22e81e234e2261f3220e8223a3a0e34d2331e152ef12e2ad140e13e2a4e4db110a0a2e1ec0e6a52cf0e6a4c1f74e411d0e11a1a1e02e23eaabb0e152df2e14c0f04e20caaaa0e11e06e3220e12e051cf3046e0ad0fee009ee20e4d3e47b0fee007ee2444e0a526f2e88fe1e0a525f112e2a0a03fe0a522f112e6a4e0a4a8f112eea3baf74260fd4fe444f5f444dcf2e43e1527f11e88fe0eaa88fe88feaaaa525f110e752bf152af1522f0e14aaaa1151ff110e43b9f25ff4f4f4dbf0e40a0a6e1529f11e0fef0eaa0fef0fefaaaa3110e7d1d11330e143a3a11521f110e43b8f25ef4f3f4daf0e6dfed3e6dfe1e3a0e6dfe524f6a6a3a1100e11e8a3a1123b7f0225df3a2e20e6dfed1a2e6a0e0c1e3a003aaa223aaa26dfe0e1d4e13a110e011a3a3a0e101151ef110e23b6f25cf4f2f4d9faaaa1e03eaabb0e1d4e13110e011a330e1011520f110e23b5f25bf4f1f4d8faaaa1e01eaa7d3a002e11a0011e40e2dfe443e1ad1a3e01a1e05e71a01a3e08e27e1d3e3223b4f0e3004e3224d03a0011a00111a04dd0e22e1a2e8256f85e40e0a887e22e80e206fe06fe1e84dd220e1255f4f0f11a1e249bf43a3a351df34e2a0e30e703fe03fe4e3118e433d6a3000e30e0bb0e6a51bf1a1e3115e28e34e16e3d13e34e246e0ad0fee007ee244d6a515f6add4e7232f72e4dd40e0a4450ff,0xa5e3d1554f154ff771154bf114133a0f3d11d115e9dcaca538fcaca31101e11a1a1311339ff0e90e84fcf801eaa0e02bfe2bfe3e33a2bfe2bfe3883a1e17e311a553f154ef1154af11239ef0e303e3d11d3eaad0e3d07e92e5b1a1a1311333a3a00e8771a1a7711333a3a03e9d88d7dd092e0d0e7537f0e73115e0904fbf82e75e0993e12882dddd8544fd8d536f2e1a881e94faf810a0a4400223a3a2e8088084f9f0e873a3a3546f31e2a2e330fe30fe33de2a3344ff7334542f433dca302e3bb0eca543f1a0e3ae0468f30332541f8e318e3d0e31e01a1a2e0d18846e0ad2e010ee731a1a34e0204f3e07dd00e75b5b2231e00e71e8287e0332e00e80e0540f2e6a02ee705ee40a07ee4d1a1a526f1a2eca53af1a1a00ebb535f1a1a00e1a1e8a4a9f1a1a23bff02265fb3fe004f8f224ddf0d0cfe0cfed0cfe0cfe1e0d0cfe00d0cfe22d0cfe27525fd00e716fe16fe3e716fe4f7f1e70e0a16fe16fe3e02e1a216fed25e1ad1a3e01a1a0e16fe2e011d1a0e0d1a1a2016fe4f6f043a3a33102f102f1e303fe522f143311443bef3446e31e143533f41e3101f535f103311223bdf3bbbb33534f1a3e31e123532f0e305e30e4522f4d1e03e71a007e40e0a522f45e01e1a1e246e0ad2e100f1e0a5e303fe1e0a03fe03fe1a1a2e6a4e0a31a1a2eea3bcf74262f32e40e3100f100f1e303fe522f34331a1a443bbf3446e3,0xaa0e31e0cfe2e06e300356cfbb0ecad0eca6bfe6bfe3e0220d0e30eaa0cfe0cfe0e0bb0e6ad4eaa4c9f07e20eaa2e02eaa22337efe53cf332efe2efe3c6f0e33e0330e21e7efed1a36a6a3e3aaaa23d0e2aaaabb0eaa53ef5eaa330aa0e0cfe3afe3afe333c5f26ffdaaaa2502f4defaaaa2e01eaa576f03223300330e06e3d0322bb0e6ad0e6a6c334c7f03e20e3aaaa2262fe62fe30e25eaad022d34e22eaadaa0e22eaa33107f53bf26fe26fe333c4f4e30e20e3bbbb33d1a3323e3d033dd33aa0e30eaa0cfe22fe22fe6eaa3300daa0333c3f26ef332eaad221eaa20e32259fe59fe3324e32e23bb0e8ad0e8a75fe33d0e3d34e20e373a3a33106f106f331155cf1e3d525f7711469f33a3f3774e32e143563f4331a2e3105f53af113a2f3bbbb33567f1a1e32e123562f8e346e0ad0e3d39e930fe2e0a31a1a2e2a4e0a31a1a333a3a33a1f0e90e8500f870fee102ee95e1333a3a01e11e81e10e70a0a5e1d010e01e11e95e15e1a1e0330e081120904fff80ddddd855bf8d539f7a7a10a0a772200d3a8800804e84fdf100e3a881e94fef0e81e155df3eaa55cf18e2a31733e1ec0e355af5e2a44130e1d0e13e01e13038eaa3e0220302bfe3311d0e11e0110e32e033d0e12e088545f330e7d3e77b2e010ee731134e0206f3e05e32e70a0a30e78e3221e3cbcb30e00e300e82e07e1557f11e104f0e3104f104f1ea,0x7e313775a5f5a2fae711d110eca3e10e1a1e30e133005a4f5a1f8e06e30e04dd01e3a3e732881e0d2200ee07dd00e75b5b1131e083e00e3a2e8ae0bbbb2e0a1e3a59cf2e0a3a113a4e0a3a113a3cdf3abf3a277f3aeefe51af506f4e9f4e3f2eec0ebb2e3aaa3aaa3aaa3aaa3a73a3a0e312e359bf1e0a3aaf375e33e1c43d3770a0a590f2a2a0e0a11330e30fe5e2a6e0a593f7211f74d458ff2e02fe568f7559f2e2a03fe52ff452bf52af2e6a1e0a4aaf4453f2eea3ccf74274f210f4519f444e7f0e42e03fe0e02fe2a2a59bf2e0a4dd0e4d0a3e02fe58ef02fed0a0a72e0a42e1599f0a0a43cbf273f518f4e6f0e411333a3a33e0a44e8fd0e40a0a58df6a6a0e0a2e103fe03fe40e03fe1e6a0e1cae40a0a58cf10bfd3e0a4113caf272f0e411333a3a2a2a337d4d4e8fddd411440a0a58bfea0ad40a0a440e0a11440a40e1efe2eead744d35e40ebb311d355df11546f3dd1526f1d352ef1151df30e1d11d346af11442f33c8f3a8f3271f3ecfe515f504f4e5f4e0f10af10af109faaecec2e3aa3aa3aa3aa3bbbb0eec331a1ad1e3dd1a53ef1ad31a1a30e1ad1a1ad31a1a33c7f3a7f3270f395fe514f503f4e4f4dff0ebbecec2e3aa3aa3aa3aa38eaa9e030332eaa584f3e3003aa331e0cfe108f53df2efe2efe3a6f2e3d0e30e0572f3bbbb33d1a3301e3dd323d0e33eaa5e3aa0cfed3d3afe3afed3323a5f8e3,0x4dd23e3a0e477112e23e84bfe4bfe24e4bfedddd10a0a771100d3a88008992e81e3a994e7a84e7a8e100ee05e10eee09e35e103ee05e1a0e1ce35e0235e005ee11e85e1900ee13e3883aae10e84e1333a3a1e82e7a8ae1220e10e84e12e21e81e128e15a6f331e11e30a4f0a4f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1577 [0xd40571b9234008761b9230571b923590579b1b92340508ac123056ac1b9230571f72fb9230571b923407c71b96c240571b96c23405081b9201d40570b61230860b9812340870b698123570bdc123405080b1b92340508db123d1d06123d1d0086b5d123400876b5d123057b5d123d1d057db151d23407151d23400876151d2305791e151d234071372f51d23407fbe151d240574ad1240564ad151d24057151d23d1d057db6b123066b12300866b28d12056db12b2d40612b2d40086612b2d0564ce12b2d40612b2d40213f66b12b2d056db8b1234078b1234008768b1230576b8b12305728d8b1240578b12b2d4057e4d123400876e4d1230576be4d12305728de4d1240578a10a234008081b10a23400808610a23086b4d134056b4d12345610a2344a087610a234a57b4d12340578b10a2340508e4d10a23405086123083d612359083d6bbd123400876bbd12305740d12340087640d12305740d123404a50812317e05640d1234083d71200d34008761200d30571200d3590571200d34083d740d1200d3405086c912300876c91230b876c912c23050812ab2f340571235d2f0565be1230564fe12340573ad1234008763ad12305715ad2340087615ad23057648120086648120b866481f5d2057eb648120576481261d05732d6481205764841d1205720d6481205764812c205784d64812057489812400876489812057,0x612303bd661266e05661266e305761192f230576128ad30576962f1230576b6d12305765fd12305793d12c2305732d12c2305784d1261d305784d12c230576123061e6612eb2f30576120e2305761295e30579b6123086db12346d0612346d0086182d23400876182d230571290e3405712ccd340087612ccd305747d12340087647d1230571afd234008761afd230576128c308661230b7d6123590b7d6123fd2f0561772f234057123ed2f056981ea23400808988a123400808981b1234008089b9812340879847d12340508612307c61235907c616c240086616c205616c25905616c2340087616c2305738d9816c24050816c2407c638d981234050816c23407c7dc123400876dc123057dc123407c7dc1201]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1307) (nx := stop_x_6) (dH stop_P 1454 2604 [0x3f07ee21e53e71e55e74e51e5a8e075a5a0e5d110bfe4e56a6a1145a2f542f3131dd1e53e4a5511a1a15546bf1e501105a1f541f2030346bf553e001ee511a1a11e5de0335e01e51e75e59e7337e00e5a3eca10e38a8a3d2f31e15332e1bbbb0e35bef35bcf36a6a4e30e10e33d1f35e1abbbb0e35bdf35bbf314e3aaba660561e55e4beba3e58e10eee007ee21e106ee76e15e705ee63e32e12e1a8e28e7444b4b5befda4e741e4b3111eda4e70e11e4dad4eba2eda3114eba0e12edad0e2362443b3b5bcfea771e3b3112eea7e71e38adba2e8a31129eba0e8ad0e2baba2ae15a6f6e1443f13d0f33f1fe7e1bb5e110ef110ef11c1c2e3eb3eb33e107ee1a3cff3317af5e1abb4e1a1e11c1c2e3eb3eb33e1a8eeb1e0336e08e3eb0033ebeb0e3f0fe30e2efe5e35b4f32efe2efe1130e1a3301e3d3d357ff2efe0e33eeb5e3d33d582f33afe30e3afe6e3ebeb33afe3afe33caca0e32e06e35aff001caca1a1a0eca73fe1e3d0d1e00e38eeb003303323e62fe2eebdeb5b3f2eeb62fe62fe2e30e26fe3e3d0e326fe26fe1130e1a3392fe3e3ebeb1e26fed26fe1e38eebd3ebebd0eb1e3aa4e22fe2eebd1eeb5aef322fe22fe2e30e59fe5e3d359fe59fe1130e1a3372fe3e3ebeb0e59fe0e32e110df10df33111e3133178f776e35adf35aaf30e13a3a0e1554f32e12e3effe0e10e1a3e35acf35a9f330e1553f317e311,0xe4d3e4dae09e20dee02e3d4a30e4ace34e71e7a3e31e1a5e15eba0e04e35e09e1558f5e1caca33ca16ee602ee10e5a2e1557f4e10e5a2e13d3f3379fe09ee605ee11e85e196e105ee63e101ee4a03ee418ee108ee61e10a5e15eea4a4a3340bee17b9e10033004ee6106ee003ee214ee108ee4a09ee2de1ae9ae11e805ee60e154cf11335e60e14433401ee1d662e15c8f154bf3e1445f332e1445f6e60e1443372e154af1e1338e1003309e611880e10e88e12e87e64e10e88e65e89e11e0b0e82e10e89e60e14e84e141e1334e15eea4a4a330e40e15c7f121e1338e1003309e6111e80e10e89e11e804ee60e89e64e84e15cff112f15c5f5c0f0f3f0f3f4a77335c1f07fe35cef111f145bff37740bfe31e13112a2a5a6f11546f2a110f555c6f2e50e1d11d2a112a2a332a2a5c4f1e510ff05ee517ee61e19e61e13d3d0dee71e09e75e02e388d1e15a5e61e35b5b5caf14e2a5c8f15c3f316e35c9f2e35c7f5e31e7d0e1d13e05e19e32e1545f0331130332e7de06e3882d544f11a1a5c2f8033830df0d111a2883328009ee1a543f4e1a0e51e1a0033011ee514ee06e1abe01e15c6f552e13e2a2e44e17e2a2e411d2e10e24e13e02e27e545a5a55c4f2e55c3f5a5f4d432eda1e4a07fe1142e541e55a5a3eea4a4a330e455dda55a4f2330e02eda0e51e2003309e56255d5ababa0d230df112335a0de5ade46e3a5a,0xef0113f25d9f05a00331128e1a6e2a4e1a9e2a1a1a4a4ad84a45a5a0e55adf4d43e3ad1140e55eea4a4a110e4555d8f55acf21e31eda0e51e200110de5885b5b3e3a58fe58fe5c5c4e52a2a114a3e81e54bfe4bfe221e54bfe4bfe0e80a0a15e51e4bfe3e85c5a5a0e55e8f555e4f55d7f55aaf563f711fc5546cf5e5a1e54114a4a114dd346cf553e3a555a9f562f11a1a11e5011001101e33e52d7e5dd6e55a8f561f11a1a12e5d5d1e5011001101e51e3d5ababa055a7880d83e5a7ad7ad0e5a3a3ad8d2e3a5a7f7a7a55ef4bcf8d8d1e5a1e7a1e807ee5a0e8d8d1e5a1e7a1e81e3a3e50e5a550e80b0b61e51e7a1e82e5a1e35e51e858fe58fe5c5c5e5a0e588114a1e85b5b5e3a2e51e81a1a15e5a0e53e89b9b03e3ad0e85a0011000e4bfed81e57a7a0e80a0a15e5a0e52e7a1e80e50e7a1e3be155df5e12a2a332a00ee69e10e55d6f2e17cfe0e60e12e2a55cf133775e35d7f1153e2a0e315caf3301e3caca0e1a2e35d8f6e35c9f1e3d1e325a0e3880d55bf5a5a3355a3880333e105ee75e65e704ee116ee61e155af19e60e14a4a3371e15d6f6e30e11e4a0e10e30e16eea1e30e411d12e31e08e12e39e65e33e05e1be09e31e10e4a4e31e73e1d3be1332e1446e32e15d3f14e33e4a1e31e1a3e12e32e15d2f02e311331e09e69e32e1a5d1f4a4e31e4a4e19e31e15e4a4e1a3e75e1a0e1ce33e7d0e7001e7a,0x25faf2d60e209ee1a56bfae1a3d9f33207ee52e6a0e55e04e26e50e0223e356af3eca0e31e01e2003304e30e53e3d0e31a1a12e31133d02e3569f20e30330e27e3be14c3f6e1403f2a2a8a2a4f2a00ee66e15f8f2e15f5f5e63e101ee4a03ee404ee116ee61e14c2f5e15eea4a4a3a3a41e15f8f8e6772e14c1f772e176e6114e74b1f114a47745f7f411d7e14c0f007e15eba020025f6f09e64dd010a0a80e4881133eba4e7a5e20e82e23e01e201ee62e154a4a1e14e4a330e4ce15001e14e0330e27e31e15f5f1e65f2f11447e140e16eea4a4a330e411d2e12ce1003309e66e144e16eea5447334113e40e129e15220330111e29e601ee14bff0e10e58e10e52a2a332a105ee509ee14bef9e10033011ee50fee009ee205ee10aeeba6e19e03e10e21e1a5e15eba0e04e33e011ee15e5a1107ee272a111e4a0e1115f1111f111fd1d30f3f5f0f15edf5ebf735ecf3114f1111f111f0f9f4145eaf43fc30e12e2a14a4a1e52e1555e4f1155e2a5f2f177d0311a0125e3f237203ee1a0e52e1a567fae1a3d4f3397fe04ee514ee0b7e1c566f6e1a6e1c2a2a332a40e5a7e533114a5e3d1145e510e4a0a4d1144e52a2a332e42e52eca0e32eca1e510e07b2e8a1e50332e211ee510ee00aee2ae16e2a4e17e2a6e46e12e04e13e06e29e545eff113f25daf05a0339b9b2de55e92e5b1a1a4a5e53e981a1a5b5e52e8d84a45e,0x9ee1a571fae1a3dcf33f2fe09ee52e6a0e52eca2e3d00570f2e8a0e51e20033006ee51e6a0e52e6a0e57e06e29e50e34eca2e310e0570f2e030330ae31a1a12e31133d04e363303dbf2e3d331e53e3d32e622fe22fe0e24e63e02e2de65b1fd0e33daf35e6d030e11e305522e6361e360e38e65b0f2e02a6f4e64e025507e60e522fe22fe2e2334e50e2d260e21e55aff56cf1e35e52266d6522be3d2e300d1e366555aef25e32e50e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 759 [0x1c1d240086bc1c1d2400872ad12340087bc2ad123400808172d2340087bc172d23400808bc1ea234079bd123400879bd1ea234008081244d3400871ea244d340080823d12400868a23d1240087a5d123400878aa5d1234008088bd8a12340080812f8d3400878a12f8d340080848d8a1234008081b1ea234078a1b12340758d1234008758d1b12340080812ecd3400871b12ecd34008086bc123008761ea23008768a123008761b1230087633e1230b87617ad230b876f9d1230b8766cd1230b8765ed1230576123bc2f057672e12305761238c2f0576123028e66110e23057612a5e305767fd12305761672f230576dde12305762de1230576125b2f3057eb1226d3057eb1f5d23057612302bd661276e05661276e305765cd12305761c5d230576155e20566155e23057695d123057674e12305793d1261d305732d1261d30576123018e6612db2f305764cd12305761bfd2305762fe1230576ebd12305761226e3057eb41d12305720d1226d305720d1f5d2305720d41d123057]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1307) (nx := stop_x_6) (dH stop_P 1542 1457 [0x2be62e250e203026fe2663e27e609ee1a4c8f9e1a0033004ee55e34c7f3eca2e315e03306e30e53e35fff331eca1e32e3afe66335e03307e30e562fe62fe234e8a0e51e2003306e560df5522e521e522fe2e8a0e51e20033030e29e53e34e63e01e27e32e63e31e04e61e21e3006e3660e32e63e0b6e620e31133d06e31e09e37e51e02efe0d02e51e2efebaba055610f3e3584f0330e00e30305e360bf0e360ff09ee1a583fae1a3def33adfe09ee52e6a0e52eca2e31007b2e8a0e51e20033006ee51e6a0e52e6a0e57e06e2be55baf21e31eda0e51e200330be55b9f580f11a1a11e5011003301e33e5d5d5608f3e5608f0e5ce66e0b10e07b05e60332e20dee62e00e65e0b3e06e2be65b8f57df1e6335e6011003304e660ef660cf1e65fdf05fdf4e65b7f21e6334e61e2003309e61e31e0dfe6e3d0e3baba002e3d09e3d301e30e0d1e360af009ee1a57cf9e1a0033007ee52e6a0e55e04e26e50e022555b6f2330e02eda0e51e2003304e5d5522e521e55b5f57bf11a1a11e501100330331e09e52e662fe62fe0e20e61e0b0e017f00e14e02e23e60028e600574f00224e61e01e2033661e00e6606f6002e63e0b6e600e31133d03661e3573f20e30330e27e31e55b4f572f0e32e05e5655d5fef66e526fe2d0e61e22e51e26fe255603f664e30e21e3225e35fcf3366555b3f230e23ddf230e2d26e5602f665fbf25,0xa5f4f112e2a1e0a2c111eea2a2a42b2f41e0ad112e2ad0e4a598f4e40a0a624fbffe0e0a411d597f0e40e2c0ebffe2a2a63df637f4a2e1774b4b623f2a4b4b5f3f2e2a4b62ff72b1f1e4b3112e2a2e4b598f1e730e4b1597f62ff4a763cf73d9ad32b3fd0e3b1b3a3a0e31e1b310e350e35a0e35332e1bd431b1b5e31b1b4b4b3ecf3131bfd1c1cdd1b73636f3e8f4a77d3e9f382f66dd0e9a622fd111e0a593f5e13ebfb5fe3e8fddd1162ef3362bf3e8f30bfed5fe2b0f11621fda0a41e12e41e0ad3e8f2e1443b3b620f2a1e3b592f77441e3b5570e17552a2a5a5a6e2a3b3b9a9ad0e413e8f381f66d343a3a0e33e9a0bfe0bfe6e32e9ad430e9a0e3591f40e37330e412b0f14d47444e10e311e3110e3133e6f3135332e1d134e1d3d3117f7e61e134e12a1e1590f0e34eddfe4e1622f1447f3e5fb4fe3e3fdd70fe10ff7e62e15cff158cf0e1621f1e1446f1621f55446f2e1d1d2e1d333e3f11116f7e64e1d15cef158bf621f4e1da1d14edcfe1e1d3370fe11da7e62e1a0e31e1a0e33e2f3635332e6d1a34e1ad3d39e636e1a58af338e1a616f3e1f2a9f3dffdd98fe7e60e1a586f0e6615f0e6615f55d2e6d1ad2e1ad333dff9e62e1ad1a585f615f3e6d5e1ad3398fe03ee6004c9f0eba0224e60012e00e20d02e60e066607f600ce62e2efe5001e64e0330e27e36659fe266002e63e59fe003303e6611f622662,0x444e0a62af0e3d31e0a5e34d0f2e0a3112e2a9e0a3112eea3eff4a32b8f32e40a3a3a0e312e3d3e0a3eef30a5e33e1c43645f3444b4b629fda0e4b644f4b44b4b32eda2b7f341e4b3115eea4a4a40e11e44b33b3b644f44b333b5c5c3b3b628fd3b5a0f1e3b311d155d35a5ad5a55d2e3b0e4b3b3b5e3a3b13a3a0ecf0ecf33d3b43e30a0a2e32e71e33e0ad3441b1b627fda1b41b1b0e4a0e41e1b5540e1455dada5a5a0edad445e1b331e41b632f0e713b6fe66d4a1e9a779a9a626fd1e9a0bfe0bfe2bcf311335a5a32e9a59ff33e9a630f3e4a1d5fe0e9a4631f0e7444e0a625f2ebffe1e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1119 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1575 [0x12340508992812340508281234049508287a123405081aa234057281aa234050859e123405712340f9572812340f95089ee12340571235a056281235a057157d2340576a1234057c8123400876c81230570bc812340508c810a234050848c8124057c81724057c8a812340508c81234049508c868234057c858234057c828234057c828134057c82812340508122b34057c8122b34050829e123405712340c0d57c812340c0d508cce1234057123ca056c8123ca05712394056123934057c812394057c81205d4057aed123405712183400876121830579b121834050812188c3405081912340619121834078ed12340573a12340573a121834050812340303f571278340571278183405087ed123405730d1218405712e9405612e93405712e918405712e9183405080b121834050810a218340508c91183405748121840571718405617183405717218405717218340508a812183405089912183405081218340495087a1218340508682183405768121834050858218340575812183405082821834057281218340508c811834057881234008768812305798881234050888123404a5084888124057881724057a888123405088812340495088821834057881183405788121834050827d123405727d881234050889e1234057123401bd5788123401bd508d52f12340570ad12340570912340572888134057c888234057,0x1234012d67a1234012d7a87a1234570cd123405762d123405762d7a1234050812a2d340577a12a2d340508997a234057681234008766812305798681234050868123404a50868172405768a8123405086812340495081234010d6681234010d71fc234057681fc234050869e12340571234002d57681234002d5081fe1234057fb12340571292d3405758123400876581230579b5812405798581234050858123404a508581724057a85812340508581234049508c4d1234057c4d581234050899e12340571234069d57581234069d508662f12340576858124057a3d12340571209d34057281234008762812305798281234050828123404a508c92813405748281240572817405628173405728172405728a8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1119) (nx := stop_x_7) (dH stop_P 306 6343 [0x5a45ada54c1fe4141478fe432fe6ffe729fe6efe40e15fed3e15feba0ba01e15fec7fe0168f00a9fe00c4fe01e15fe160f215bf2e25bfe063fe2e8fe154fe5fe5e15fe5141f10113af50c0fe010105cfe05dfe5bfe047fe63fe20e15fed15feda1e0baba00dd02dd2605d6d507dd01e70e8164f04e81e78116e00e82e7d7886e00e75e8d882e7d00d83e0d0eba3e00e81e05e81e91e7d0e8116e01e80e7d3e7d6e0d6e03e782826e094fe6e7145f0e01be0910ee00e4d3e4d0fee001ee2c3fe0de4a4fe0e2a3fe8e248fe0ae24dd282e43e82e45116e284e4d4886e20e75e8d882e4d22d83e2d2e26e84e214ff82e4d0e8116e21e80e7d3e7d00ee0de99e4aae9d20e903ee0d92e00e4d3e4d2e2ae4d1e48d8d2e2dae4d7e20e003ee2dd2e24dddadad480e488d8d5eba5e48083e0d007e482829e05e48286e2d3e8de51e44e52e4a50554e0d00d2e452557e21e8dbdb1e50a0ace5d21e52b2b550e00e510e520e510e54dd26e84e4889e04e4d4886e20e77e81888e10eee007ee28e14c2e2dbe02e204ee1d4e64c660eee192e102e13e01e1d2e452e122e17e21e82e4d22d83e2d2e200ee82e450e8be21e88e50eee007ee2db2e40a0a2e502ee02e20e4d3e4d0eee001ee26e028e7227702ee08e20e4d3e4dae6a05ee700ee27e70e2db2e40a2e450e21ce02e20e4d3e4d23ee2be04e2002b0e00e4d3e4d26ee007ee92b0e2,0x4430d2e0d9d90e6b1e48281e21e0f3fe08cfe0e9c3fe02000e2004dd02e7071e0440a0a90e49911d4e03e74e490904e26b6b3e911fe0e4d0e430d4e0cb91e01e24e0221e01e20e02e3dfa80ed7fe88d0e354e38b0e7ad1e7ad21e32e7a3e81ed7fedd7fe5e3d7a7a6b6b0e7ad88988188088d88992e84dddadafafad1e451152e211d2e2d2e234e28bfe28bfe5e48813fe0e2d4e2dd20880e22e059fd22d83ed6fedd6fe2e7afafa88118988088188d0e81188d5885a5a2210e7ad7a7a91e8d1e8d24e8323a4e7a14ff882e3d430e47e3bcbc30e20e3223e30e23230e211fe0e4d40e36e2d2e30e20e4ad3e4ad2e0ae4ad1e4a8d8d1e00e6b05ee0d002201ee00e6bce04dd040a0a80e48811d1e01e6b3e06e48284e24e03e211fe0e4d0e430d4e03e6b3e7d00992e80e4ad3e4ad2e05e4a6b6b4e4ad1e4a7ad7ad1e01e6b05ee0d002200ee077e04dd00e47a7a0a0a7a0e47a7a11d1e01e6b3e06e47a27a22e05e7a7e4307a4e01e720e02e20e7d3e7d00ee014ee9d00e905ee011fe11fe2e07dd04d780e788d8d5eba3e0d00222e78d835e00e94e730d013fe0e0d3e01e20e4d3e4d00ee2de905ee29de2d5e211fe11fe2e20e4d2e41feeefe2e41fe7a1fea1fe474741e41feda1fea1fe7aafe716af70e41fe77166f77c5fe4da1fea1fe4eafe4e9fe1eda2e46ffe76efe4a7fe155fa6fedd1ea1fed45e4fe14113cf545da,0x90e394e31faf0ffe991eff1eaf91e0bfed0bfe4e30077013e31daf1cdf4e9888dfe190f9f2fe0281e3151f0e4d3e4d0eee007ee2db2e40a2e450e018e018fe1e02e20e67fed3e67fed2ed9fe990a0a92e67fe1e910e9d90ed9fe0e9bade967fe67fe8781b0f8333a3a0eba3e9e7fe9be6b18fe18fe6b6b8c8cae6b0e18fed3e18fed1e83fe2e6ad0d1e02e4a9093e02b002b2e41b9f21a6f5e2009900e4d3e4d9e6a6b6b006b6b02ee6a50e0116ee012ee20e18fed3e18fed2e83fe44d18fe91e18fe41e9d0e9d90e83fe0e9001e4307a2e00e6b04ee98c292e48281e22e00e2002e9224dd01e4306b1e044d490e499d9d4e03e6b1e4307a4e00e72e95e20e6b0e01e23e01e21e00e22e3fafa90e72e35eba0e06e3fbfe0992e0993e70e71fe13fe0e0d4e0d2e38802e3d790e72e35eba3e4a3e38efe00e911fe0e7d70e36e0d94e0990e02820e4d3e4d00ee2be90e6b04ee20e0be28c220e6bce20e66fed3e66fed2ed8fe990a0a92e66fe1e910e9d90ed8fe0e90de966fe66fe8781aff8333a3a0e03e994fe0be6bd96b6b8c8c5e6b0e8cd3e8cd2e34fe4d1e8c9d9d1e34fe0e8cd44d2d2e2ddd1e41b8f2b0fe2e2f3fe48fe8cfed0e2d20e4d3e4d2e24e46b6b226b6b5e21e4d1e49d9d2e24e6b03ee2dbe2ccfe4e2c9fe22007e20e8cd3e8cd2e34fe44d0a92e8c1e9d0e9d95e34fe4e8c0e9d0e9d00e34fe0e92e28c44d,0xdf37b7b1fbf0e9c1f8f1f4f1f2f1edf1e25fe1e31e3f31e1f9c9cd3fed1fe1caffafe79fe47fe31e25fe31b2ff7fe39afecbfe9c9cf4fe18df70fe5dfeadfe70feadfe79fe3e8fe154fe5fe0e25fed25fe30e13fed9c9c363536352e3d3d34dd032e040a0a210f1e451151e01e6b3e04e23e03e40e713fe0e0d2e0dd1e0994e02e23e36b6b8c0e4d44e31e40a0a30e46e31e6b4e01339332e022e05e21e00e2d2e38fe5e0a9fafa1e7f1e38fe1e0a1c9f0a1bbffafa1a3f1e38fe1e0ac8fe9914af0e0ad01ee0ad1e38fe33d7a31e38fe99fa0e9200f90e38fe0e900ef0e90a0a1e91f1f1ecfce91dcf1cff1e9881b1f8333a3a319ef0e7a192f7a9c8fe3e9153f93207fb9fed71fe32e5b7a7ab9fe0e8c3e71fe811fe11fece55b5bd7a71fe5e501ee98d871fe5e51e7a1e9dbdb1e90a0ace5d01e92b2b4e9d997e1d07ee696e61e1d0fe2e11baf6e61e1acfe99a5fe110a111ea2fe3e14c2e6d69e1010e90e120e1cffe0e133d2e3fafa90ea2fe2e95e311991f0f1ebf2e91dbf9bfe0e988f6fecafe9acfe0e9152f4da2fe338c8c0e313fe0e3d1e377054e3882990a2e1dbde1d4e64cae62b4e1d8e103ee93e1d6e61e11e97e5d5e51e0bfe5e53e0bfe0a0ace5050e0ffe0e51e0bfe0e594e3fdfe0ffe0ffe1c7f1bef990390e51e0bfe0e51a7f3e5198f0ffe0ffe18cf55251a8f0e5f2fe99148f33d2e3d0bfe90e0bfe9,0xdd9d2990390e51e432557e2552210e5d99244d4332edad42e3246f334e26e34e2335e40e30e25225a5a0e2234f0e222ff0e210e30e20bee1be907ee28e14c2e2d2e2d2e22b2b2e92e29e1d8e1d4e64c660eee192e10196e61e1d2e452e122e17e2d9923e4d40e3d31e20e31e25e36e294e450e33e260e2245f0e2233f220e10e90e28e500ee2be907ee2db2e40a0a4e54c2e2d2e2d2e22b2b2e92e2d45add2edad0e5ad21e45a2d1e244d949d95a25a5a22dd9d2e45a2d6e2d9920e4d3e4d00ee2be905ee29be45a0e2d0e21e47fe232f2e222ef22e92e2d4ddd2e6ad2e7cd44d44d0d1e02e4a9093e02b002b2e4d2d6e2d0289fe900e4d3e4d9e6acbcb00cbcb8e0db2e40a2e450e0116ee014ee20e4d3e4d02ee2be903ee20e0be4d0e2d0e27c2e2d2e21ecb89fe92e20e4d3e4d00ee2be905ee29be4d0e210e20dfe2e2d2e222af20e92e20e4d3e4d0eee011ee450e010e04c2e0d2e0d1e02e20e8cd2ebafe21ef1ebafe31e9a3219fdafe333a3a3d30a0a207f0eb9fedddd53131353535a35a3531fef30a0a1fcf0edafe1f9f1f5f1f3f1eefd3b9feb9fedd5e31e4f31e2fdafedafeb2fed2fe1cbf1c0f8afe29fe3db9feb9fed31b3ff8fe333a3a3cdfe99fedafedafeaffe18efaefe32fe98feaefe98fe8afe3a7fe155fa6fe0e25fed3e25fe3218f9c325fe25fe213ffa211f4e25fe5320af1208f313fefe5d4fe31f,0x26cf8afe36efe4dd1e68fed4267f5260f31425cf1258f3540e52fe35a4253f5a247f354242f238f236f4140a0a231f422df411fe8afe341fe6efe40e35fed3e35fe320efe21e35fe2e3280f0efe0efe27df21eda32279f2277f0e2275f2273f271f26bf79fe363fe25e35fe53121352240f237f235f20efe0efe7b7b230f222cf213fe79fe315fe63fe20e35fed35fe31e20efe0efe2e323d262251f246f53dd63521e3998e091e72e31e024df331e00e11e92e70e71fe20e0d4e00e38821e5f2e3002e327ff1e040e7d70e3ce00e3281e72e30e05a5a331e00e71e91e8f33000e06ffd06ff2e5bd2e44fe5e9d03e44fe1e43281e20026af0e90e70e90a0e9264f0e910e93e44fe24cf44fe4e90e0aecb225ecb1c2f9cbcb0e4d3e4d2e25e901ee29ae20003ee4262f0e225af0e24c2e224af2e28c0e91dff3e24e3880e234e4d4336e20ecb5e80e41e355225a5a0e223bf220e8b3e815af332e4d22d83e2d2e26e84e284e415ef88511260e2249f0e223af220e13e80e4d3e4d24ee003ee23ecb0e02e20e4d3e4d2e25e4cbcb17ee00aee20e01e24ecb0e7d3e7d28ee007ee9156f0990e4d3e4d2e20fee4d0d00e2d3e299ce2239f8e2e6fed224dd2eda9093e0d005e43286e2995e430d01e2d005e22e7261f2259f21e0248f221e00e73e8146f881e5ddae51e45e5dbdb1e50a0a6e5251f2e54c55220e5150e4d940e594e3,0xfedbcfe80e40e077f007a7a777a7a000e8d2e84fafa455882b1f180e580e5a2e7a2e8988088b3fe880884dd22d0e2dd4e28bfe2e451151e229df2298f5e28bfe1e48800e2d3e200990e21a1fd22e076fd22d83ebbfedbbfe1e7ad1e801e8d22e82c6f2bbfe1e844fafa420bf880889880882bdf580e188668829cf5a2e7a2e84dd22d4e4d0e23270e4d0e485e200994e431130e20e5a297f4e233f9fe2d1e5ddae51e70e572e52e4a30334e0d00d0dbdb1e50a0a6e52a4f2e54c550e01e70e00e5930e7dd70e5d2e5007700330552520bf0e577d7dd4e0d3e7d7d40e029af0d9e0880270f0092824e72aaf0e05005a5a6e012aaf0338e111ee06e19e08e14c2e0dde0cffe009e1d8e1d4e64c6610ee192e102e13e01e1d2e1b3fe2e121d6e60e100269f97fe03e7d7d00dd3e0dce0d00829288026ff3e752aaf0d3e060e0296f6e097fe0de511ee71e59e0db2e70a0a4e54c2e0d2e0d2e02b5e01a8f00d75add7705a0d0e5ad02e7071e02e4a5a0d3e0d00d77dd75add5a05a5a007700268fabfe00e7d3e7d11ee0d4e78d8d6e026efae75a0e0d0e04cbe0abfe000e4d3e4dae6a12ee7227702ee0de26e77e20e4d3e4d0eee001ee27e0db2e40a2e4d51e2d11e24c2e2d6e02e20e4d2e52fe288f2e52fe074f68fe68fe434074f40e52fe3368fe68fed6e3281f074f327ef4d68fe68fe43427bf2eda278f0e4276f4274f272f,0xb1e091e00e4ad3e4ad2e002ee4a9900998e05e6b18fe03ee0d7e4a32827e02e6b0e91e00e7d2e21fe2fdf2e21fe714fe14fe4a74a74a1e21fedd14fe14fed72f1f72eef71e21fe2ebf72e9f772e7f2e0f2def7d14fe14fed2daf2d5f2cef2c9f1e21fe4a774a274f272f26cfaefe98fe6ffe7dd1e14fed72c3f52bcf2bbf17d5fe12b0fb5fe573e21fe2a6f5a29bf21fe57fffe71717293f741fe6ffe711feaefe98fe0e19fed3e19feba0ba01e19fe2f0f02ecf02eaf02e8f002e6f2dff2ddf01e19fe2d9f2d4f2ccf2c8f0baba0273f271f26bf70feadfe5bfe05e19fe52baf101b4fe50294f01010292f015fe5bfe013fe70feadfe0e19fed19fe19fe1e0baba00dd0dddd602a4f29af5ddd6d507dd00e72e92dcf00e93e731155005a5a3e01e82e7d7996e00e75e8167f882e7d00d93e0d0eba3e00e94e02dbf04e83e716bf88311060e02a2f3e02e80e4d3e4d08ee203ee06e2be048fe1e25e00e7d3e7d2e0de782d3f82c7f2e026afae72c1f0e010e044fe2e02a1f5e09de048fe00ee00e48fed3e48fed2ebdfe0e48fed44d0d1e02e42d8f22caf3e2d2d22e72b9f02abf0bdfe00299f0e02b02b008cf3fe8cfe0e4d3e4d2e06e7007722ee204ee02b9e02b000e2000e7d3e7d2e05e7d0e0d5e007ee782822e022f3fe08cfe00ee72c0f0e02b2f0e04c2e02a0fde00e9bcfedd077f88d28bcfebcfe2d2f2d1f4e81ebc,0xe4a1e0a322f2e0a31ef112eda311f3e0a4a276f4affe18ef45e0a5317f1e1541c1c5a45a6a1c1c0a311f430df4a22df4309f4a78fe40e10e4cfed1e4cfe2e7b32af1e7b1e4cfe328f1101e7b321f01eda31df112310f3e7b0275f2f4fe18df05e4cfe5316f1e1507b310f030cf022cf0308f05cfe00e14cfe11ad1a1e6ad1e7b00dd02dd2605d6d500e4d3e4dae09e2be05be0ae40afe0afe6e000ee2318f1e04add00e4a9b0011e00e9b3e4a5117e0771e4a0e0ad46e02e9b1127a7a20e0909d0d0e05e1d13e01e12b11e02e1014e07a11200e13e4ad102e11e00e17e00e70e4d3e4d04ee0d4e4d4e001ee2c9fe002ee4319f0e0313f8e030bf2e0307f7e018fe5e24dd20e47a7a1e47a7a3e27a1e45112e20e7a333e40e0a7a7a6e21e8b007ad0ae1d13e2113e42b2e1d110120e7a7e27a1e48b7a7a0e12e20e7a880e2ce52e6a556e8b2e4a5e51e8bd2e4525e52e7a330dbdb1e50a0ace5d053e8b0e00e590e51e8b1e14dd2e6a1e7a4e25e4a7a7a9e03e40e0a7a7e6a1e8b1e00e7ade10eee007ee28e14c2e0dae03e204ee1d4e64c6610ee192e106e61e1d2e452e122e13e22e7a27a05e1d13e014e6a2b10e00e13e08e23e4a50e7ace00e28e56e01e503ee007ee2db2e40a0a2e501ee03e20e4d3e4dae09e206ee09e2d4e4d9e04e2b0e7d3e7d2e05e4a08ee7d4e77a27a22e04e72ae750e010e04c2e0d4e02b8e02b2,0x9fe34df5348f347f11340f133bf1507b310f0339f01fdf0335f0292f00e149fe11ad1a1e6a0e7b00dd02dd2605d6d504add00881e02e812fe0e4a351f0e4a550033ff15e0338f00991e81e4a0e0a886e00e0a5e80e0988d880e05e1d13e0110a13e00e81e04e802e80e12e1ad882e11e034cf100e14e04e80e4d3e4d0fee001ee2ccfe08e2db2e4350f2e434bf0e033ef8e0337fce07c5e24dd281e41e7a2e80e40e0a886e20e0a5e810fe0e434ff0e4552233df14e22e85e13e8b5e1d13e2110a13e26e83e22e80e12e1a0a882e11e234af120e14e24e8d6e0ad0e0bd0de0adfafa2e01e0ad2e4dfafa2e21e0a30ff002f5fe046e0ad0eee001ee28e01e0afe345f00e1a8e030ff5e03e27e5d5e5aebc2e4a0e5d3e51ebcd03e69fe0a0ace53ebc0e00e590e51e40e5d15e2003301e11ebc4ddd0e06e4a0e0ad4be01e21e01e269fe0e4d3e41ae0de10eee009ee2db2e40a5e14c2e0d5e0d2e0d04e2db2e10a01ee1d4e64c0e6d660fee192e100d6e61e1d2e42b2e122d6e61e130ef002196f00e40a0a4e1d13e0d1de06e21e00e12e1a51017e030ef2e00e28e50eee007ee2db2e40a0ace5318f5e03e20e7d3e7d04ee0dde0d4e782823eba6e0195f7e750e01ae02b4e02e21e02b2b1e00e4ad3e4ad2e002ee4a9900998e05ecb7c7c4e96e000ee4a3282e26ecb1e02e9444e0a334f2edbfe4e0a32bf9e0a329f114a0edbf,0xdb6e0ad0e5d2de0a5fafa555a5a21e0ad2e45fafa6e22c5f21a2f2de5de46e3d5e22e5be22afe2afe0e501ee2370f0e2369f3e2de42e2d16ee205ee52550a0e50e4d3e4d2e02ebc08ee011ee42ebc02ee08e20e7d3e7d04ee05de0d4e752d26e029e750e010e04c2e0d8e03e20e090e07e3221e30e270e4d40e57e20e36e44e51e5a8e29330e60fed3e60fed0e5d21e452d2e24e60fe0e900e91e51e5a1e20a0a1e9d07e90e55a6e9d295e45286e202e922e9220e52eda6e3bcbc30e24e3223e34e260fe0e4d40e56e200e35e217ee6111e206ee504ee10a0e2444e0a366f2e84fe01ee0a35ef114a1e84fe1e0a359f2e0a357f1140e84fe42e0a311f4a4a278f4cdfe99fe4d0ad6e0a5349f1e1541c1c5a45a6a1c1c0a311f433af4a1fef4336f4a293f40e10e49fed7e11e49fe35df1101e7b358f01e49fe356f1122e7b310f00277f29afecbfe03e49fe353ffa34ef0e4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1524 [0xad2340574812400866481205648981240570b481240574812404a574810a240571724008661720569817240570b1724057172404a57170a2405717240f867b172405796d172405717240e8571d8d7240576a17240571a1724057172cb4057091724057172340087617230579b17240571728c4057981723405081723404a50812340f86172340f877b12340577b17234050896d123405712340e857172340e85081d8d234057c917240571a123405712cb34057a8123400876a81230579ba8123405080ba812340508a8123404a508c9a81234050848a8124057a81724057a817234050812340fa6a812340fa7cc124056cc1234057a8cc124057a8cc12340508a8120dd4057d4d1234057a8d4d12340508125b34057a8125b34050899123400879961230579998123405089910a2340508994812405799172405799a823405799a812345799a81234050812381d0569912381d0571296e340571f0d234057991f0d23405081204d34057991204d34050812340490874b1230564b1230495761230495712fb2f3405760d123405760d1234049508163d234057163d23404950898123404950810a234049508c91234049508481240495717240495717234049508a823404957a8123404950899123449577a1234008767a1230570b7a123405087a123404a508487a1240577a17240577a234049577a123449577a1234049508,0x981b923405080b123400870b61230570b981340570b981234570b9812340508123d1d0560b123d1d0571286e34057b5d12340570bb5d12340508151d2340570b151d2340508123404a0876b1230566b12304a57612304a5728d12404a5712b2d405612b2d404a5712b2d340579813404a570b12344a578b12340578b123404a508e4d1234057e4d123404a50810a2340087610a2305710a3404a5710a2344a5710a23404a5081234083d610a234083d79810a23457bbd12340570b10a3405740d123405740d10a23405081200d3405710a200d340508c9123400876c91230571206d3405739e123405712340bf2f57ded12340573ad123405715]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1119) (nx := stop_x_7) (dH stop_P 893 5835 [0x47882e11e20e11e20e17fe4e804ee1d16e45fe8e1d192e1d102e11e45fe2e18b3e1383f13e45fe1e805ee117fe5e18e6afed11e41e17fedd7e17fed2e17fe1e6afe98019108811d1e17fe6afe44d44dd22d122d112e20e11e4394f1efe8394f822386f221e17fe222caf88b0fe82e25e1d13e23e1711e271222e12e2911025e12e1ad122e11e20e14e20e121ce22cee61e1d13e51afe1afe04ee53e1220e5a3e53e13e84e14e51e11e80e11efa443e5d7a7a0e13e815ee6110e23e103ee21afe1afe02ee240e5a2e5390f5e51e14e53311d0e538df4e338af11388f4d1142e5380f1e52e42c9f33410fe10feae5377f40e10e5375f0e536ff0e50e11e5ddcfe53e10e5086f0e1fafa1538ff0e533389f11387f21eda2e537ff11e22c8f33215fe15fe1e537cffa4e5376f20e10e5374f0e536ef0e5110ee511d2e56e33e10efa5e50e12e35e10e50e5a3e10e3132d333e1d0e10e5a5e5bc1e121e17e3d11253e12efad5e30e12e3110e56fed3e56fed2e92fe1e56fe5e31e4378f30e1383f11e22c7f3320e56fe41a1a0a0a379f4118b378f32e92fe202039293020e1aebc22debc0e4d3e4d2e21e41e303ee2bc7e2386fde2db2e437af2e41efe7e2373f01e236af9ce22cee61e1d23e5d102ee55e4d2e2de41e82e2d5e2503ee2dd00ee25e4d1e10e5a3e2d1be2311d511512e41e59e22c6f3320e12efad1556e2372f880e2,0x4c8e23bbf0e23b5f3e20fee1db2e10a7e114ee010ee20e7d3e7d2e002ee70e18e0d8e7500e15e001ee7d1126e023e02290e07e10e29e64e18e23e100e2d7e23b4f0e293b4f0e2d11d3e6d2e85fe4e11e20e40a0a1e9dbdb1e91e1093e85fe1e20a0a1e9d03e91991ae9d295e48116e202e922e9225efa9e61e11e23e10e20e18e23e185fe0e2d4e203b4f2d5e203ee13b2f14e7bfe1e62e7bfe660aee13b0f2e13abf2e13a6f2e61e13a0f4e1553e1380f4e61e12cef27bff8fee9fed11d8e1fafa15a115a3a4f3a3f1139ff396f1fafa15a115a355f1131bf2cdf27af1aaf15cf1e64c661afe1afe66115a65a65a65a1afe1afe14ee13adf2e13a9f6e139ef2e15a5a3e1384f2e11e81e14c06ee614ee13aff2e13aaf6e139df2e1553e137ff2e12ccf279ff7fe15bf3e642fe03ee61cee114ee010ee2d11d3e6d2e39fe5e10e39fe33fa2e916e93a2f13e91fafa181131e39fe81131af2cbf2e9110efa0e9090e10e95e39fed01e90a0a4e900e920bf0e95e1d11e39fe669e10e81e12e80e1860e81e10885e6d280e15e80e7d3e7d2e002ee70e14e03a1fce7500e15e001ee781137ef8e0cefe1e0201a8f0e05e1d1e60664e1887e10e81e19885e61e11e80e1864e84e10e5a3e53e11e816e8552e62efad14e5d250e15e83e1d0e10e5a3e53e1911051e139cf0e12efad14e52e10e5112e52825e1d13e23e11e823e82e23e,0x5318f8b5570e53d6f0e50e10e7d3e7d04ee0500ee02e57fe3c5f858e01b4f7e750e01ae00a2e0d3e020e0cffe0e08e32e81e57fe6e38b8b88d24e81e57fed57fe4e50e050e70e50e801e89880e1cfed3e1cfed0e5d51e1cfe5d23fe555a5a54e1cfe0e900e91e5d5a1e94c4c1e90a0a1e9d07e90e55aae92e1cfe3c4f8555a5a5823fe23feb6feb3fe2e9092d6f2e91e51e1cfe5e5a550e38b8b88d27e36e81e1cfed1cfe5e5dd55d23fe5500e81e51e86e13d5f07ee63d4f6e61e13d0f5e13c7f7e62e42d5f41b3f48e121fe2e63c2f69e13bff0e13b9f0e10e51e1d05ee13d2f2e13cff3e13c6f6e12d4f21b2f206ee602ee13bef0e13b8f0e10e51afe0e611d6e15513cef554e60efa4e50e254e125d23e10e50e5a2e100990553a5f50e1d2e51e13cdf0e10efa5e52e11e511e52d23e10e50e5a2e1009903a8f515507ee11e61fe2e13cbf2e13e61fe2d3f21aff2ae12202ee13e61fe3c1f61fe1e100e190e1bc7e10e4d3e4d2e21e4d11d03ee213e23ccf7e203ee417fe224c2e23c0f2e23bdf01e23b6f9ce211ee15e51e1d208ee504ee1385f511de42e2dde22d2f5e4d444e2d22e81105ee2382fd221e4d0e1d16e255115123e19e22d1f331e42efa6e22e1d5d55e10e55a5a4e23bcf880e237df52d11d3e64c0e642fe42fe4e11e244fafa15a115a25a5a22d11d2e45a116e22d0f21aef217ee6110e23e103ee28e1,0xa6e21e10053ddf05e10e54e5ad882e2bc5211d18e30e1550e10efa4e50e050e13e35e10e50e5a3e10e388238bf334e10e5a5e58b1e1d114e34e810e80e12efa38ef5e33edf050e15e80e3221e3883e40e0a886e20e75e80e45e30e75fe4e8551e2781e20e4afed3e4afed2e72fe1e4afe5e30e4afe113cbf0e1378f31e72fe1e80e4afe11a1a0a0a3f3f1a11bc378f32e72fe308089898080e1be8b1efebe8bdd1e8b0e1efed3e1efed2e75fe1e1efe5e30e1efed4432d2e20e8b1e43ccf22394f83e22d8f881b8f82e23e1efe3f5f0a3f2f1efe2e42e75fe322089898083e3f03e2f2d8dddd2217fe394f84dd21e4328b3e22e8b1e1efed0e45114e210e21be40e0a3f1f16e23e8b0e209900e2525d2d0e211db6e0ad0e5d5de0a5fafa555a5a51e0ad1e0a10fe10fefafa555a5a51e0a2d7f27cf1b7fa8fede51e1a4e533fafad6e3d7a7add8fafa10fe53caf6e51e7a1e810fe10feae53e8f3e7f1e50a0a1e53e1f0e53d9f0e50efa0e2cd3e2cd0e5d01e4a50d2e02e2c2393f1e20021b6f2e4508b2e0d0e03e3f2e20e4d3e4d9e6a8b8b008b8b0bee012ee42e8b02ee08e2de51e2c5e51e4526e50e82e45e5d7a883e2f2e23e2cd2cce500e53d8f0e5393f551e8b1e51e40e53e27a7a227a7a6e45e50e7a886e4d45e52e8b1e5053d7f02e1de5ae8b331a1a15e51e8bd8b11a1a113c9f6e51e7a1e80afe0afe1e50a0ace,0xfe0e7427f0e75117e0770090414f81e70e0a996e02e71e92e129d25e1d13e0114e72e9002e12e00e93e05e12e1a9b100e16e0d1120110090413f80d6e0ad0e0bd001ee0adfafa2e01e0adb2e43faffafa2e21e0a320f0021bdf046e0ad2e06e7007707ee04e0a2e0afe420f00e1ace013ee2ce5d53e6a556e9b2e4a505e51e9b3e03fe52116e2003303e03fe0a0ace5d059e9b1e120e5d0e54dd1e02e700777e02e9b03fe0e4d3e417e0de40e0ad7e6a3e72e02e11e204ee108ee009ee2db2e10a5e14c2e0d6e07e23e2dfe0a01ee1d4e64c5e6d669e1d7e18e652e102e13e01e12dfe2e1d2e122e13e21e131ff0021bcf00e40a0a4e1d13e011e03e70e00e7000e100e1be05e12e1a5101ae000ee28e58e009ee7db2e40a0a2e5be00dee20e4d3e4d0fee001ee2ce700776e03e0dfe8e20e4d3e4d2e25e4cbcb7e4d0d2e0cbcb05ee20e0ce450e210e24c2e2d2e27c22becb94e20e4d3e4d2e203ee450e2101ee218fe4e48082e06b6b3e20e6b05ee22e02e210fe0e5a3e52e096f0e52e140df4e53311d540bf0e53e3409f11405f3fcf10fe11d13c7f6e5357f1131ef2daf33eafe2afe2afeae53f0f3ebf1e50a0a1e53e5f0e53e0f0e50e11e58e1fafa12e3408f11404f3fbf1fafa113c6f2e5356f1131df2d9f33160f15fe15fe1e53f7ffa4e53eff3eaf1e57b7b1e53e4f0e53dff0e5110ee511d2e11e21120e13e42ef,0x7f3e22e4f021d8f32e23e03fed0ad03fe2e42e6c31e09393002dfe465f464f22401f3dd220e4d3e4d06ee0dae009ee2db2e4d2e42dfe004c2e0d2e0434f0ae23e2dfed0ad3e2dfed15e6add7e0cd5e0c1e79467f009100d0113e00e2dfed44465f03fe464fdd0045ff001e0c000e11e4dd22398f122402f2113e22e3f02b1fe1c3f00450f22447f00e4d3e4d0aee0d6e0db2e4d2e403fe7e0430f012ee20e4d3e4d0fee001ee2fcfe07e2db2e4d2e4dd1e0dd1e04c2e0d2e0337f05e20e4d3e4d2e21e4d0d05e2d4e4d3e2cbbe22e2f005ee4d0e2d0e24c2e2d2e22b2b1e28c8c7e20e4d3e4d2e25e4401f0e2398f5e24e480803e21e6b8c2903ee26b00ee22e1f0be20e4d3e4d04ee0d4e4d4e001ee28ffe07e2db2e4d2e4d0e0d8e030bf05e2444e0a441f2eec7e0a437f0e0a433f14eec2e0a42ff1171eec418f5e0ad0ad6e0a5422f1e1545eec0a418f5e0a3fcf1140eec4359f2e0a322f42e0f74d2fe1c0f4293f4416f4411f478fe40ebbd6ebb0e7b436f0e7b432f01ebb42ef110417f5e7b3ebb429ffa426f0ebb5421f1e1507b417f1e7b1ebb3fbf112358f2e7b321f02dff02d1fefafe0292f0415f2410f25cfe0bb11ad1a1e6ad2e7bd00dd0605d6d522dd20e4d3e4d06ee05be00fee42e74c2e0d2e0dce0424fae20e4d3e4d2e0db2e4d0e40e707ee0dde00e19e041bf3e00fee27dd02e7071e01e4a1e92e9b12,0x1e90a0a992e72e73fe3e9d0e9d0e9be9b95e9b485f99b9b04ee19e05e108ee002ee10dfe2e0d5e0d0e0d8e004ee1d16e93fe4e13e93e10093fe93fe1e91e1d2e1d1e1333a3a00e92e7490fae195e10e7d3e7d2e05e70e13e00afe2e70a2e794e07e731132e027ff3e0d0d13ee00edbd2eec4a1f2eecd0a0ad493f48df488f482f1eecdd0a46df0ad479f472f46bf461f1eec0e0ad0a0ad405f3d0f3a0f388f1eec2e7f2def27efb2fe1cbfc5fe45df455f44cf44af0ebbd3ebb492f48cf486f481f0ebb47cfbbbb478f471f468f460f0e7b1ebb404f3cff39df387f2e6f2ddf27dfd3fe1cafc4fe45cf454f44bf449f0ebbdbbbb0e4cdddddddddddd0e30fed3e30fed2e6bfe3e30fe48bf7e90e30fe47bf7730467f2e00e9b30fe30fe8783cef831e6bfe2dcf0e90e8453f80dbdb1e9d0a992e72e6bfe3e9dd9920e9d0e90e7d3e7d6e0d7e008ee731134e0fbfebe70e94c2e0dde020e0d0e08e86fed11e71e2bfed97e2bfed2e2bfe8e9480f002bfe2bfe1e986fe7747af77d9d93112e01e11a1a1d2e928811333a3a02dbf0e90e8452f800e7d3e7d2e07e7d3e0db2e7d2e794e014ee733cdf39cf34e08efe1e020d4e0d40a46df0a2e6ad1ecc01e7d0d2e00edb477f0466f2e00e0a1e4403f239bf2e22e5f021d9f1c4f00451f22448f00e03fed3e03fed5e6c1e730333e00e03fed44470f00465f464f3e00e9b1e432239,0x3ee106ee59e19e000ee10a4e00e4d3e4d2e2de450d3e04abf5e25ce20e0ae450e210e24c2e2d8e20e00e293e24e50e040e7d70e57e00e56e04cdf4e74e51e5a6e004fe04fe4cdf000e04fed3e04fed0e5d02e7072e05e04fe5523d1f181e51e5a1e01e73e4a5083e04aaf0047ef0280098001e04fe553d1f80e51e5a000e7a3e00e8001e51e71e55e00e54e004fe0e7d70e56e024cdf000e58e0d0e0444e0a4ccf1e0a8f3de0a5e32e0a418f2e0a311333a3a2e42ebf741e4f345e0a571e1541c1c5a45a71c1cdbdb418f1e0a4c5f41fef44c3f422df40e4dfed7e11e4dfe1e32e7b417f01e4dfe3112e22eaf021e3f305e4dfe531e1504c4c417f1e7b4c4f21fdf04c2f222cf04dfe13d1a1e6a0e7b2e323d2605363508e502eebadb2e70a0a9e51aee71e57eba22d4e78e10eee007ee28e14c2e0d2e041bf1e07e204ee1d4e64c6e625ee7d2e122e19eba8e50eee007ee2db2e40a0ace5424f1e07e20e4d3e4d0eeeba9e2ceba8e450e2107eeba0a0a4e20e4d3e4d2e216ee722772205eeba8e2beba2e20afe0afe4e0a4c1f2e87fe3e0a4b7f114adf1e87fe1e0a409f1138af0e87fe1c2e9f281f1e2f166fde0adb5e0a0e76fed3e76fe4b6f114acf1e76fe408f11389f2e8f280f1e1fa9fe5e14c5e7b76fe11ad1a10e0dfedddddddd3e7b0a4f11d12e5bd2e73fe1e90e13e92e5b1a1a181131e73fe1e9164f00afe0afe,0x178e64eaf2e14e5f6e60e92e7ac8e196e1d11d3e6d2eacd11d2e11e02e4a9113e00a002b2e440af115e20099004ee1d14eac66ae10a8e13e93e100e66e92e14e9f2e126e61e11e90cee18e0db2e10a7e116ee012ee22eee61e13e51bfe1bfe04ee510ee1ae06e1de01bfe1bfe02ee0d11d3e6d2e05fe5e10e05fe66fafa19114dcf1e05fe94aff11483f42bf11efa181e138cf1e05fe2e7a0e988111efa11238cf1e1585e05fe07a1e108081e9088e1d11e05fe1e6d1e1d11990e1960e93e10e810e81e12885e60e14e80e4d3e4d2e2de49114dbf2e24aef8e40e18e20e97e4520e102ee2020e93e25e1d1e621e6d1e1211990e1960e91884e10e81e1b3fe885e61e13e970e5a2e54e2f5e51e14e5331172e54dff3e34adf11482f712fe12feae54d8f50e10e50e1d11d0e53a6f3e54a114a4a337554d6f54d1f4e5dddfe58e1fafa02e54def334acf00481f0bbbb1e54daffa4e54d7f00e10e51e1fafa153d2f1e501100330554d5f54d0f11ee516ee1be5d1ce5de61e11e55e797eba6e02e901ee0d900ee71e9de05e7d1e10e5a3e0d15ebabe4a1e55e02e1480f000e12efad0e38e0d11d5115099004d4f80db6e0ad0e5d0de0a5fafa2e01e0a47ff2e0a5fafa555a5a00e0a00282f1e6f08e504ee02e59e004fe04fe7e501ee71e5be04d2f04cef0e01eee7de002ee90a4e50e4d3e4d7eba08ee004ee2ce70e102ee08e20,0xe83e56e150af0aee6509f8e61e148df2e140bf6e60e14a4a3378e1ec2e6504f69e10e5503f0e14fff4e1d00ee1508f6e148cf6e138ff1e10033006ee602ee10e5502f0e14fef0e11bfe0e611ee15e51e108ee504ee14e1f5110dee75e0990e007ee904ee04e0f9001e7d0e1d13e07e15e02e148bf0331150991e72efa6e04e1d5d53e10e55a5a4e00e38804ddf33d11d3e67b0e643fe43fe4e11e02e4a5a113e04b3f0048af77fafa15a115a05a5a001100283f1e9f010ee100ee06e19e08e14cbe0501f0e04f8f0e01aee114ee00eee20e4d3e4d2e2de46e34b2f6e20e17e20e0ae4520e100ee20e00e293e2be31e05e19e05e120e0d8e0330e009fe33d11d3e6d2e09fe4e11e02e4a6e34b1f00489f0e70a0ad0efadbdbd1581e1233e09fe1e00a0ad0e1d0d0e028980e7fafa181e130e09fe000e7a0e00e82e09e31efa5e15eba0e04e31e05e109fe0e0d6e020e33e003ee14f6f14e7cfe1e62e7cfe4e60a4e14f3f02ee1553e14dff4e61e1488f2e14edf2e14e8f2e138df2e61e12eef3316afd11d8e1fafa19115a94b0f11487f42cf1fafa15a115a35bf11324f2edf99169f1e64c661bfe1bfe66115a691bfe1bfe65a65a04ee14f5f4e14eff4e13e93e14e92e14ebf2e14e6f6e11e91e14c06ee604ee17b4e14f2f8e1553e14def2e1486f2e14ecf2e14e7f6e12ecf33168f3e643fe03ee604ee1d4e60dfe6e63e93e,0x2e52e91e5c5e5a0e5881101e95e3a1e5cd5c5e5dd55d7a1e920]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 461 [0xda1230086bc123400871ea23400878a123400871b123400876123008661230b8661226d305793d612305761f5d23057eb612305761261d305732d6123057641d12305720d6123057612c2305784d61230579b123400879b612305712346d0569b12346d057182d23405712ccd3405747d12340571afd234057128c3400876128c305712340b7d6128c340b7d79b128c405782e123405712336d40570ce12340571239c2f405798123400876981230579b9812340508123407c698123407c716c2405616c2340579816c240579816c2340508981201d4057dc123405798dc123405081b9234057]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1119) (nx := stop_x_7) (dH stop_P 1295 2025 [0x7ee25c0e5a3e52e0b3f0e52e1526f4e53311d1509f1e53e34b7f11493f42ffd11d53d4f5e535ef11329f2f1f33aafe28fe28feae5522f51ff1e50a0a1e50e1519f0e5515f4e58e1fafa11508f1e5334b6f11492f42ef1fafa11e535df11328f2f0f33c7febbbb1e5524ffa4e5521f51ef1e57b7b1e50e1518f0e5514f11ee511d3e14e60e011e4a2efa6e04e125512f23e10e55a5a6e0d8800e7db6e0ad0e5d5ce0a12fe12fefafa555a5a51e0a491f2e0a5fafa555a5a51e0a2eff99c6fede51e1a4e52e5b5de98fafa5b5e581a1a327f1e95c5cae551cf51af1e50a0a4e9517f0e550ef0e50e3cd3e3cd0e5d02e3c091e02e4a509b2e00a0e02b2e4523a7f1e200992e20e4d3e4d9e6a9b9b009b9b5e00eee4a2e9b02ee012ee2ce52e5b56e92e4a5e53e91e3c5e52e8d803e3cd3c9e53e91e9b20e550df4e51e4a6e5996e4a0e59e09b9b00d82e4ad4a5e52e9b1e52e12550cf2de5ae9b1e5b11ce9771a1a15e51e9b1e90afe0afe1e50a0ace5424f9b2e9516f0e550bf0e50e4d3e4d00ee22e58fe507f952e24b5f5e25de20e97e450e2102ee2020e93e22e52e93e3a1e58fe4e5001103e91e58fed58fe4e50e255d4bfe2e90e80e55c880e5cd3e5cd0e5d51e5c5d7a555a5a52e5c506f9555a5a594b4f7a7a48ef42df5e5c5523d3f181e5d5ad0e5a4c4cd50817a1807a081e9081e5c553d3f80e51e5a52e7a0e9880e5,0x22fe32ef2f7f286f21afebfe55be6d2e6d5e6540f3e50e60b0b20e5330b0b62e34b8f59fe3494f21eda2e52e22f6f332de5d3e5d55bbbb1e5dfa1e53efe0e5d0e510e5d0e5d0e562e56e153bf66be1ce6526f6e61e1437f2e140df6e61e132bf4a4a4219f48e1ec2e6539f64e1538f0e1535f0e1533f0e1531f4e1d0aee1436fae132af002218f006ee6be1537f0e1534f0e1532f0e1530f0e11e0dfed11d3e60e7b0e0dfe8e7b2e4a5a112e01e7b435f2e45a115e2002217f004ee109ee011ee41e0dfe8e08e20e7d3e7d7eba4e08e70e18e0434f8e7500e1ae00ace740cf1123eba2e023e022d0e00e4ad3e6d2e003ee4a2e9b8e05e9b3c7e4a0e104ee4a31126e01e9000e91e00e4d3e4d2e2de4525f112e0bcbc6e20e107ee4520e100ee20e00e293e20e4d3e4d2e2de48112e08b8b9e42e8b01ee22c22000e295e20e104ee26e152ff5504ee10afe0afe9e55e150e13e51e1433f151e1552e150e12e52e451e1554a4a3341e1dce1bb2e152ef06ee1432f051e155ae151e155003300eee5db6e0ad0e5d0de0a5112e01e0a431f2e45115e2002214f00eee12e0afe13ee00eee206ee105ee009ee29e10dfe0dfeae012ee1de0430f006e19e0de14c2e0d4e00a4e02e20e0d0e00cee106ee00a4e0ac5e104ee06e12e01e18e014ee12e0110e23e104ee2de14c2e2d8e20e00e293e20cee17e20cee12e21e1220e10e23e10,0x11390f5366f11334f2fdf288f21efeefe3e64fe6611565656565bbbb40fe40fe7e1ad66d56654cbf4c0f1a1a4a0f440fd66d5665365f1a1a333f2fcf287f21dfedfe2e64fe661a1a5656565650dee60e57e61e7b43ff066d0d8e61e7b332f066d2d6600221cf03e61e0dfe7e6563f2e654ef1e61e53e11e50e11a1a01e51e7b43ef6a6a1a1a20e51e2003307e51e7b2e5558f2e5543f55bbbb1e5dfa1e51e0dfe0e6d0e5d0e5d0e5d3e506ee6004bff0049ff0de6d0e610e657e60baba0033066d6dde6562f7e654df1e61e50e60b0b60e5330b0b61e50e34bef2efe2efe49ef43df60b0b61e5364f2efe2efe331f2fbf33ecfe6e5d2e5d3e554ff2e5bbbb1e5dfa1e591fe0e5dd1e57b7b1e50e6d0e5d3e50fee67b7b1e6dd8e6334bdf3afe3afe49df43cf556e6363f3afe3afe330fd2e6d62faf3395feae6d5e6557f3e6541f2e50e60b0b00e5330b0b01e50e34bcf0049cf060b0b61e50baba0033000ee5d2e5542f55bbbb1e5dfa1e53ffe0e5d0e510e50e6d0e5d3e505ee624bbf62fe62fe497f26e62e22f9f221bf2de6d0e610e6d0e6d0e65de6d1e654cf6e61e50e60b0b60e5330b0b62e34baf26fe26fe496f439f60b0b63e5362f26fe26fe32ff2f8f33172f6e5d2e5d2e5d3e5bbbb1e5dfa1e574fe0e5dd1e57b7b1e5d0e5d0e562e505ee64caf4b9f22fe22fe495f438f01ee61e22fed0e6d0e6d8e6361f22fe,0xbbbbae0a5a115a1e0a4a9f2e0a5a115a1e0a306f28ef229f96fe2eec1e33fe2e1c5a65a65a65a12fe12fe4e0a577f1e0bdf602ee0a58af0a30e13e34e0a4a8f2e0a311333a3a61e0a305f304f3223f3f1fe0a58af0a533e12fe665a35a366d0ad9e0add228f3dd289f3774e0a576f2e4efe9e0a58af3e0a529f1e171e4efe4e0a4a7f0a0ad0a5529f3e28fe5e4efece0a57df0a40ff11392f0e4efe61e0a303f728df222f221f72fef7ddddeffe710fe10fe4e0a575f2e53fede0a528f114e4f1e53fe1e0a4a3f3e0a57cf0a10fe1e1391f1e53fe1e0a302f28cf220f17af0a57cf0a5391f3e10fe3e53fe66d0ad6e0add228fddd2fefd0e1444e0a574f2edefe01ee0ad0a527f114e3f0edefe61e0a4a2f457cf3e0a40ef1e11eda2e4301f421ff40ad0a540ef3e2afe665a45ada665e0add289f4ddeffe40e1bbbb3e153bf1152ff1d11d550af114e2f54ccf4c1f114a1f441fd11d53d5f]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 347 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 191 [0x1234008661230569b1234057128c340579812340570b1234057123404a5710a234057c9123405748124056172405617234057a812340579912340571234049577a1234057681234057581234057281234057c81234057121834057881234057]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 347) (nx := stop_x_8) (dH stop_P 306 1617 [0xfe8e2b2e4ad20fed2e01e2bd2e4d2d2e22e2b9afe20fe20fe89fe214dfa6fe20e81fe4a0a0ad0ad4a0afe0afeddd2ddd22e9efe20dfe0dfe2b9afe2d20fea8fe2d20fec8fe20e2b0e90fed3e90fed2e9dfe90fe90fe2e2bd4e2b2e4ad20fed2e01e2bd2e4d2d2e29afe3e2b20fe96fe2e5fe14af20afe0afe1e0a0afe0afeddd2ddd22e9dfe20dfe0dfe2bd2d20fec6fe2d20fe5bfe20e2b0e32fed3e32fed2e5dfe2e720fe71e02e4ad20fed2e0d20fed20fe20feddd20fe1e32fedddd0e5dfe007720fef1fe17aff0fea5fe148f6efe20fe5e32feddd20feddd20fe3e5dfed5dfed013fe20fed20fe2b20fe2b20fed20fe80fe6efe20fe11fea5fe148f0e29fed3e29fed2e47fe1e29fecb2cb2e21e29fe9d9d0e47fe22dcb9d2e4d2d2e2d0e2d2ddd94fe963fe25e29feddd2ddd23e47fed47fed213fe2ddd22b22b2bd2d211fe94fe980fe63fe20e11fed3e11fed2e13fe1e11fe6bd6bd1e13fe11fe11fed11fed4e11fed9ddd9dd5e13fed92b2bd0e6bdddd1e11fe9d9d1e13fed9d6b6bdddd94fe29fe91e11fedddd1e13fedd6b6bdda5fe32fe148fddd9c2fea3fe13cf0e029fd029f2edad2e80fe2e72010f1e22e4ad20fed3e0d20fe20fed2e4d9cfed6e26efe20fe63fe9cfeddd3cfe00af003f9cfe003f00af3cfe9cfeddd9cfeddd9cfe2e80fe00df55fe9cfed20fe2b9cfe2b20fed9cfe32fed20fe29fed9cfe,0xafe0a0a0afe200f1eef1d6f1ccf0e65fe0dfef5fe97fe156fe4febe2bdb5e2b0edbd3edbd2e4c1edbdddd1e4c0edbddbdbdddd1e4c0e2b1edb1fff1edf7afe1cbf1e4c196faffeabfe155f153f141fdddd0edbd3edbd2e4c4edb0e2bd0e2bd24e4c2e4ad20fed2e0209f5e2b0edb40a0ad0ad40afe0afeddd2ddd22e4c20dfe0dfe2bd1e2b1e41fef21d4f2e21baf2e2b1a8f2195f20fe2154f152f2c8fe2d2d25bfe20e10fed3e10fed2e3efe1e10fe5d8b51e3efe1e10fe5dd51e3efedd8b8bdd1e10fe1ecf1ebf1eaffcfe8ffe8efe51e3efe1b9f8b8b1a7ff4fe8afe151fe3fe3e10fed0ad0e10fe2afe8efe52e3efe513fe5dddd8b8b2b2bd8b1b0f5dda9fe5dd70fe51afefcfe8ffe0e3dfed3e3dfed2e42fe4e12e21e3dfed11d0e42fe22d11d2e4dddd2fe1fafe21e42fe3e2192f2e7fe25e3dfe1afed2fe13e42fed42fed213fe2d22b22b21a3f2ddeefe2ddc1fe22afefafe26eb7fe11d11d2fe3dfe2e6dd7e1afed2e1afe1e12b11b3f12b1d2e10e1afe66fafa1dd18df1c4fe1ddd11d1e1afedd11dd1fafa1fcfe10fe8ffeddd11caf1c9fd0fe2e1afe61b8f111a6fcafe79fe14ff13ff0e2afed3e2afed2e74fe1e452bc2e21e2afe5dd50e74fe22dbcbcd2e48efe5fafe2ddd5e2190f2e6fe20e2afe40a2d0ad411fe210fed52e74fe213fe2d22b22b2cdfe2dd95fe2dd5cfe23dfed20e81fed3e81fed2e9e,0xfe3e2b26ff5e2b0e82fe10a0ad0ad12e0afe2ea0fe20dfe0dfe2bd2e4a5112e01e2b214f222ff2d1d120af2e45116e21b0f2d2d2cdfe002168f20e12fed3e12fed2e3ffe1e12fe5d9b51e3ffe1e12fe25af259f258f248f923bf51e3ffe922af9b9b224f213f1e12fe51f0f1d9f51e3ffe1bcf9b9b1aaf99fe99a4fe3e12fed0ad0e12fe28fe23bf52e3ffe54c9dddd9b9b2b2bd9b22ff91bfe248f9dda9fe9dd95fe90e5efed3e6d2e43fe4e11e02e4addd247f1239f01e43fe0e0229f11223f01e5efeb3fe119bfe0e43fe0011008cfea7fe05e5efe1bfe247f13e43fed43fed04c1d12b12b120df128fe239f0dd18df1ddc1fe16eb8fe11d11247f5efe2e6dd7e1bfed2e1bfe1e12bd2b1231f12b1ddd2e10e1bfe66fafa1248f12fe9d9d1240f23ff23ef3e1bfe9228f11222f212f1fafa1ddeefe1c4fe1ddfefe111cdf0e1bfe61bbf11f7fecbfe99143f0e28fed3e28fed2e91fe2e7071e02e4a23bf5239f0ddd2e0227f00221f03e28fed0ad0e28fe12fed52e91fe04c0d02b02b020af05efed00e28fe4a51eff1d8f555a5a0077008bfee8fe070fe0dddd5cfe0043f40ad0a2e6ad2e9ffe8e2b2e4a9092e02e2b209f2e4d4fe2b1fe6e2198f20fe2c3fe920afe0afe1e0a0afe0afed7d2d7d22e9ffe20dfe0dfedbdb209f1e2bd2a8fe2d2c6fe2041f0afe0ad0a0afe1e65fed2e65fe0afe0a0a0afedddd1e65fe0,0xedbd2e40fe287f2e40fe2e0a27bf0a273f1e40fed0a0ad26af25cf250f242f1e40fe234f22cf0a0a226f217fd0a0ad206f1f2f1e2fd1fe0e40fe64fe1bef0a0af9fe8dfeacfe16bf146f0e33fed3e33fe7b27af7b272f1e33fe269f25bf24df241f233f22bf7b7b225f216f1e33fe205f1f1f1dff1cff1bdf7b7b1acfccfef2fe16af145f0e33fed33fe1e64fed7b7bddddddddd050f11d3e6d2e5ffe6e2b26ff22e5ffe2e4a268f112e01e2b215f2e4204f112e21e2bf8fe002169f20afe0afe1e0a2e0afe3e5ffed5ffed20dfe0dfe2b26ff2d0231f2d020df2d21b3f2d21a3f20e82fed3e82fed2ea]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 22 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x1234056]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (dH stop_P 306 46 [0xe3cfed3e3cfed2e55fe1e3cfe2bd2bd1e55fe1e3cfedddd1e55fedd2b2bdd1e3cfedddd1e55fed2b2bddddd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18405788914832789841
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [13, 0]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [17, 10]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 17) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127223__k13

theorem PEqualNP.Outside.V_meta_127223__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18405788914832789841 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18405788914832789841 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127223__k13.upper, PEqualNP.Outside.V_meta_127223__k13.lower⟩
