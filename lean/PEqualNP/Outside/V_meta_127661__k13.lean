import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127661__k13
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
def WT : Nat := 0xffffffffececececffffffffeaeaeaeaffffffffe0e0e0e0ffffffffe000ee00ffffffffc8c8c8c8ffffffffc4c0c4c0ffffffffc400c400ffffffffa8a8a8a8ffffffffa2a0a2a0ffffffffa200a200ffffffff8c8c8c8cffffffff8a8a8a8affffffff0ccc0cccffffffff0aaa0aaafffff0f0fef0f0f0fffff0f077ff70f0fffff0f077557050fffff0f077337030fffff0f077007000fffff0f066666060fffff0f00f0f0000ffff770077007700ffff666666666666ffff000055550000ffff000033330000ffff000011ff0000ffff00000fff0000ffcc0000ffcc0000ffaa0000ffaa0000ff78ff78ff78ff78ff66ff66ff66ff66ff330000ff330000ff00ff00f000f000ff00cc00ff00cc00ff00aa00ff00aa00ff003300ff003300fef00000fef00000fcfcfcfcf0f0f0f0fcfcfcfca8a8a8a8fcfcfcfc54545454fcfcfcccfcfcfcccfafafafaf0f0f0f0fafafafac8c8c8c8fafafafa32323232fafaaafafafaaafafaaafafafaaafafafaaaaaaafaaaaaaafaaa0000faaa0000fa00aa00fa00aa00f8f8ffff88888888f8f0f8f088008800f7f7f7f7c4c4c4c4f7f7f7f7a2a2a2a2f7f0f7f077007700f6f6f6f6f6f6f6f6f6f6f6f666666666f5f5f5f5f0f0f0f0f5f5f5f5c400c400f5f0f5f055005500f555f555c444c444f500f50055005500f4fcf4fcf4fcf4fcf4fcf4fc44cc44ccf4f4ffff44444444f4f4f4f474747474f4f4f4f444f444f4f3f3f3f3f0f0f0f0f3f3f3f3a200a200f3f0f3f033003300f333f333a222a222f300f30033003300f2faf2faf2faf2faf2faf2fa22aa22aaf2f2ffff22222222f2f2f2f272727272f2f2f2f222f222f2f1fff1fff0f0f0f0f1ff0000f1ff0000f0f0ffffe000ee00f0f0f0f0e000e000f0f0f0f0d8d8d8d8f0f0f0f0cc00cc00f0f0f0f0b8b8b8b8f0f0f0f0aa00aa00f0f0f0f088888888f0f0f0f074747474f0f0f0f072727272f0f0f0f05a5a5a5af0f0f0f03c3c3c3cf0f03030f0f03030f0a0a0a0f0a0a0a0f0a00000f0a00000f050f050f050f050f030f030f030f030f000f000f700f700f000f000f500f500f000f000f300f300f000a000f000a000ef0fee00ef0fee00ef0fee00ee00ee00ef0fe000ef0fe000eecceeccaa00aa00eeaaeeaacc00cc00ececececeeeceeecec00ee00ee00ee00eaeaeaeaeeeaeeeaeaeaeaaaeaeaeaaaea00ee00ee00ee00e6e6eeeee6e6eeeee0e0e0e0e6e6e6e6e000f0f0e000f0f0e000ee00ee00ee00e000ee00e000ee00e000e000f0f0f0f0dedededededededede00de00de00de00ddffddffccccccccddffddff00000000ddccddcc55005500dd55dd55cc00cc00dd00dd0055005500dcf0dcf0dcf0dcf0dcdcdcccdcdcdcccdcdcccccdcdcccccdcdc8c8cdcdc8c8cdcccdcccdcccdcccdc8cdc8cdc8cdc8cd8f0d8f0d8f0d8f0d850d850d850d850d700d700d700d700d5c0d5c0d5c0d5c0d500d500d500d500d0d0d0d0d8d8d8d8d050d050d050d050cfcfcfcf8a8a8a8acfcfcccccfcfcccccfcfcccccccccccccfcf00000f0f0000cf00cc00cf00cc00ce0ace0ace0ace0ace00ce00ce00ce00ccffff00ccffff00ccfcccfcccfcccfcccccfcfcccccfcfcccccccccc4c4c4c4ccccccccc0c0c0c0cccccccc4c4c4c4ccccccccc0ccc0ccccccccccc0c0c0c0ccccccc00cccccc00cccc0c0ccccc0c0ccc0ccc0ccc0ccc0ccacacacacacacacac8fac8fac8fac8fac8c8ccccc8c8ccccc8c0c8c0c8c0c8c0c800c800c800c800c4ccc4ccc4ccc4ccc4c4cccc44444444c4c0c4c0c4c0c4c0c0c0c0c0f0f0f0f0c0c0c000c0c0c000bebebebebebebebebe00be00be00be00bbffbbffaaaaaaaabbffbbff00000000bbaabbaa33003300bb33bb33aa00aa00bb00bb0033003300baf0baf0baf0baf0b8f0b8f0b8f0b8f0b830b830b830b830b700b700b700b700b3a0b3a0b3a0b3a0b300b300b300b300b0b0b0b0b8b8b8b8b030b030b030b030afffaaaaafffaaaaafff0000afff0000afafafaf8c8c8c8cafafaaaaafafaaaaafafaaaaaaaaaaaaafaf5050afaf5050afaf00000f0f0000afaaffaaafaaffaaafaaafaaafaaafaaaf50af50af50af50af00ff00af00ff00af00aa00af00aa00af000000af000000aeaeaeaeaeaeaeaeae0cae0cae0cae0cae00ae00ae00ae00acacacacacacacacaaffffaaaaffffaaaaffff00aaffff00aafafafaaafafafaaafaaaaaaafaaaaaaaaafafaaaaafafaaaaafaaaaaaafaaaaaaaaaaaa2a2a2a2aaaaaaaaa0a0a0a0aaaaaaaa2a2a2a2aaaaaaaaa0aaa0aaaaaaaaaaa0a0a0a0aaa0aaa0aaa0aaa0aa8fca8fca8fca8fca8a8aaaaa8a8aaaaa8a0a8a0a8a0a8a0a800a800a800a800a2aaa2aaa2aaa2aaa2a2aaaa22222222a2a0a2a0a2a0a2a0a0f0f0f0a0f0f0f0a0a0f0f0a0a0f0f0a0a0a0a0f0f0f0f0999099909990999090909090909090908cdc8cdc8cdc8cdc8ccc8ccc8ccc8ccc8c8cdcdc8c8cdcdc8c8ccccc8c8ccccc8c8c8ccc8c8c8ccc8c8c88888c8c88888c0c8c0c8c0c8c0c8a8a88888a8a88888a0a8a0a8a0a8a0a888800008888000088008800eeeeeeee88008800cccccccc88008800aaaaaaaa878788888787888880cc80cc88cc88cc80aa80aa88aa88aa7f7f7f7f4c4c4c4c7f7f7f7f2a2a2a2a7f7f70707f7f707077ff77ff7700770077ff77ff4444444477ff77ff2222222277f077f077f077f0775577553300330077337733550055007530753075307530750075007500750074f474f474f474f474f074f074f074f0743074307430743073737300737373007350735073507350730073007300730072f272f272f272f272f072f072f072f072507250725072506f6f6f6f666666666f6f00006f6f00006e6e66666e6e666666ff66ff666666665fff5fff000000005f5f00000f0f00005f000f005f000f005c5c5c5c5c5c5c5c5af05af05af05af0570057005700570055ff55ffaa00aa0055ff000055ff00005555555544444444550500005505000055005500f500f500550005005500050054fc54fc54fc54fc50ff505050ff505050ff000050ff000050f000f050f000f05050ff505050ff5050505050f0f0f0f050505050dcdcdcdc50500050505000505000ff005000ff005000f0f05000f0f05000505050005050500050005500550050000000500000004fcf4fcf44cc44cc4fcf00004fcf00004f4f4444444444444f4f00004f4f00004ece4ece4ece4ece4ccc4ccc4ccc4ccc4ccc4ccc44cc44cc4c4c4c4c4e4e4e4e4c444c444c444c444c0c4c0c4c0c4c0c4c004c004c004c004848484848484848450045004500450044444444cc44cc4444444444c4c4c4c4444444444c4c4c4c44004400cc00cc00440044005500550040404444444444443fff3fff000000003f3f00000f0f00003f0f00003f0f00003cf03cf03cf03cf03a3a3a3a3a3a3a3a370037003700370033ffff0033ffff0033ff33ffcc00cc003333333322222222333333003333330033003300f300f30032fa32fa32fa32fa30303030f0f0f0f030303030babababa303030003030300030003000330033002faf2faf22aa22aa2faf00002faf00002f2f2222222222222f2f00002f2f00002eae2eae2eae2eae2aaa2aaa2aaa2aaa2aaa2aaa22aa22aa2a2a2a2a2e2e2e2e2a222a222a222a222a0a2a0a2a0a2a0a2a002a002a002a002828282828282828230023002300230022222222aa22aa2222222222a2a2a2a2222222222a2a2a2a22002200aa00aa00220022003300330020202222222222221fff11ff000000001fff10f01fff10f01fff00000f0f00001f1f00001f1f00001ef01ef01ef01ef010f0f0f010f0f0f00ffff0000ffff0000fff0aaa0fff0aaa0ff0ff000ff0ff000f5f00000f5f00000f0f0f0f0e000e000f0f0f0f0c000c000f0f0f0f0a000a000f0f0000ef0f00000f0f0000777700000f0f00005f5f00000f0f00003f3f00000f0f00001fff00000f0f00000e0000000f0affaa0f0affaa0f005f000f005f000e0e0e0e6e6e6e6e0e0000000e0000000c0cff0c0c0cff0c0c0c0ccc0c0c0ccc0c0c0c0ccc0ccc0c0c0c0c0c4c4c4c4c0c000c00cc00cc000a0aaaaa0a0aaaaa0a0a0a0aaa0aaa0a0a0a0a0a2a2a2a2a0a000a00aa00aa0008ee08ee08ee08ee080800008888888805550000055500000505000005050000050055000500550003030000030300000202020202020202010f0000010f000000f600f600f600f600ee00ee00ee00ee00e600e600e600e600cc00cc00cc00cc00aa00aa00aa00aa00550000005500000000f0f0f0f0f0f00000eeeeeeeeeeee0000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa000055000000550000000000fcfcfcfc00000000fc00fc0000000000fafafafa00000000fa00fa0000000000f500f50000000000f300f30000000000f000f00000000000c8c8c8c800000000c4c4c4c400000000a8a8a8a800000000a2a2a2a2000000008c8c8c8c000000008a8a8a8a00000000550055000000000033003300ffffffffccc0ccc0ffffffffc4c4c4c4ffffffffc000c000ffffffffaaa0aaa0ffffffffa2a2a2a2ffffffffa000a000ffffffff80808888ffffffff50505050ffffffff4c4c4c4cffffffff30303030ffffffff2a2a2a2affffffff0c0c0c0cffffffff0a0a0a0afffff0f0ee00e000ffffccccffffccccffff00005f5f0000ffff00003f3f0000fff0fff0f0f0f0f0ffccffccffccffccffaaaaaaffaaaaaaff88ff8888888888ff44ff4444444444ff22ff2222222222ff0fff00ff00ff00ff0f00000f0f0000ff0aff0aff0aff0aff00ff0044004400ff00ff0022002200ff00ff0011001100fef0f0f0fef0f0f0fcf0fcf0cc00cc00fafafaaafafafaaafaf0faf0aa00aa00f8f8f8f888888888f7f7f7f7f0f0f0f0f700ff00f700ff00f5f0f5f0f5f0f5f0f4f4f4f4f4f4f4f4f3f0f3f0f3f0f3f0f1fff0f0f1fff0f0f0fff0fff0f0f0f0f0faf0faf0faf0faf0f0f0f0fef0fef0f0f0f0f0fcf0fcf0f0f0f0f0faf0faf0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f010f010f0f0f0a0a0f0f0a0a0f0a0f0a0f0a0f0a0ef0fef0fee00ee00ef0f0000ef0f0000eeaaaaaaeeaaaaaaee00ee0000000000ececeeeeeeeeeeeeeca0eca0eca0eca0ec00ec00ee00ee00eaeaeeeeeeeeeeeeeac0eac0eac0eac0ea00ea00ee00ee00e4ece4ece4ece4ece2eae2eae2eae2eae0e0eeeeeeeeeeeee0e0e0e0e0e0e0e0e000e000ee00ee00dc50dc50dc50dc50d8d0d8d0d8d0d8d0d0d0d0d0ddd0ddd0d0d0d0d0d0d0d0d0cececececececececcffccff88aa88aacccccccc66666666cccccccc44004400cccccccc00cc00cccc44cc4444444444cc00cc00eeaaeeaacc00cc00ee00ee00cc00cc00cccccccccc00cc0044004400cc00cc0000000000c4c4c4c444444444c444c444c444c444c400c400c400c400c0f0f0f0c0f0f0f0c0ccc0ccc0ccc0ccc0c0c0c0eaeaeaeac0c0c0c0c8c8c8c8c0c0c0c0c4c4c4c4ba30ba30ba30ba30b8b0b8b0b8b0b8b0b0b0b0b0bbb0bbb0b0b0b0b0b0b0b0b0aaffaaff88cc88ccaafaaafaaafaaafaaaaaaaaa66666666aaaaaaaa22002200aaaaaaaa00aa00aaaaaa0000aaaa0000aa22aa2222222222aa00aa00eecceeccaa00aa00ee00ee00aa00aa00aaaaaaaaaa00aa0022002200aa00aa0000000000a2a2a2a222222222a222a222a222a222a200a200a200a200a0a0a0a0ececececa0a0a0a0a8a8a8a8a0a0a0a0a2a2a2a28f8f8888888888888f0f8f0f880088008f0088008f0088008c008c008c008c008a008a008a008a008484848484848484828282828282828280808080f0f0f0f07f7f7777000000007f7f00000f0f000077777777888888887700770055005500770077003300330070f070f077f077f066e066e066e066e066666666eeeeeeee5f0f00005f0f00005f005f00550055005d0c5d0c5d0c5d0c5d005d005d005d0055005500ddccddcc550055007700770050505000505050004c4c4c4c444c444c4c4c44444444444444444444eeeeeeee40404040444444443f003f00330033003b0a3b0a3b0a3b0a3b003b003b003b0033003300bbaabbaa330033007700770033000000330000002a2a2a2a222a222a2a2a22222222222222222222eeeeeeee20202020222222221fff1fff000000001fff00001fff00001414141414141414121212121212121211ff11ff000000000e0e0e0eee0eee0e0e0e0e0e0e0e0e0e0e0e0000eeeeeeee0c0c0c0c8c8c8c8c0a0a0a0a8a8a8a8a080808088888888800f000f0f0f0f0f000f0000000f0000000880088888888880000f0000000f0000000000077007700fffffffff000f000ffffffffe000e000ffffffffdd00dd00ffffffffc0c0ccccffffffffbb00bb00ffffffffa0a0aaaaffffffff88cc88ccffffffff88aa88aaffffffff44004400ffffffff22002200ffffffff0f000f00fffff000fffff000ffff0000ee000000ffff00000f000000fff0ff00fff0ff00ff00ff0088008800ff00ff0077007700ff00ff000f000f00ff000f00ff000f00fc00fc00fc00fc00fa00fa00fa00fa00f5f5f5f5c4c4c4c4f3f3f3f3a2a2a2a2f2f2f2f2f2f2f2f2f0f0f0f080808080eeeeeeee66666666e6e0e6e0e6e0e6e0ddddddddcccccccccf0fcf0fcc00cc00ccffccccccffccccccff0000ccff0000ccccffccccccffcccccccccc88008800cccccccc44cc44cccc00ff00cc00ff00cc00cc0088008800cc000000cc000000c4c4ccccc4c4ccccc0c0ccccc0c0ccccc000c000c000c000bbbbbbbbaaaaaaaaafafaf00afafaf00af0faf0faa00aa00aaff0000aaff0000aaaaaaaa88008800aaaaaaaa22aa22aaaa00ff00aa00ff00aa00aa0088008800a2a2aaaaa2a2aaaaa0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa000a000a000a00088888888eeeeeeee88008800cc00cc0088008800aa00aa0077ff77ff44cc44cc77ff77ff22aa22aa7777777744444444777777772222222266cc66cc66cc66cc66aa66aa66aa66aa5fff00005fff00005f5f5f5f4c4c4c4c5f5f5555000000005f005f005f005f0055005500ff00ff0055005500dd00dd004c4c44444c4c44443fff00003fff00003f3f3f3f2a2a2a2a3f3f3333000000003f003f003f003f003300ff003300ff0033003300ff00ff0033003300bb00bb002a2a22222a2a222211ff000011ff00000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f080808080f0f00008f8f88880f0f00008f8f00000f0f00007f7f00000c0c0c0caeaeaeae0c0c0000cccccccc0c0c00000c0c00000a0a0a0acececece0a0a0000aaaaaaaa0a0a00000a0a00000808000008080000070700000707000000ffff0000ffff0000cc00cc88cc88cc00cc00cc44cc44cc00aa00aa88aa88aa00aa00aa22aa22aa00000000dd00dd0000000000c0c0c0c000000000bb00bb0000000000a0a0a0a00000000088cc88cc0000000088aa88aa00000000880088000000000066666666000000004c4c4c4c0000000044cc44cc000000002a2a2a2a0000000022aa22aa000000000f000f00ffffffff77007700fffff0f0fff0f0f0fffff0f0ff00f000ffff0000f0f00000ff0f0000ff0f0000fef0fef0fef0fef0f0f0f0f0f8f8f8f8eeeeaaaaeeeeaaaaee000000ee000000ececececececececeaeaeaeaeaeaeaeacfcfcfcfccccccccc0f0c0f0c0f0c0f0c000c000cc00cc00afafafafaaaaaaaaa000a000aa00aa008f8f8f8f888888888f8f88888f8f88888f0f00008f0f000088008800ff00ff0080f080f080f080f080808888808088887f7f7f7f000000007f0f00007f0f000077ff77ff000000004f4f4f4f444444444c4c4c4c4444444433ff000033ff00002f2f2f2f222222222a2a2a2a222222220fffff000fffff000f0f0f0f0f000f000f0f00000f0000000f0f0000070700000f000f00ff00ff000e000e000e000e000ccc0ccc0ccc0ccc00ee00eeeeeeeeee00500050005000500000505000005050000000000c0c0c0c000000000a0a0a0affffffffeeeeeeeeffffffff44cc44ccffffffff22aa22aafffff0f0f7f7f0f0ffff5050ffff5050fff0fff0fff0fff0ff50ff50ff50ff50ff0fff0fff00ff00f4f4f4f444444444f2f2f2f222222222f0f0f0f070707070ececececeeeeeeeeeaeaeaeaeeeeeeeedcdcdc00dcdcdc00cfcf0000cfcf00008f8f00008f8f00008f008f008f008f007f0f7f0f7700770078787878787878786e6e6e6e6e6e6e6e5f0f5f0f5500550055000000550000003f0f3f0f3300330010f010f010f010f00aaa0aaa0aaa0aaa00ff00ff00000000ffffffff88008800ffffffff66666666f0f000f0f0f000f0f000ff00ff00ff00f000f0f0f000f0f0cccc0000cccc00008a8a8a8a8a8a8a8a88888888000000008080888888888888555555550000000033333333000000000c000c000c000c000a000a000a000a0000cc00cccccccccc00aa00aaaaaaaaaa00000000ee00ee00ffffffff80808080ffffffff0f0f0000ffff000000ff0000f7f0f7f0f7f0f7f0f0ff0000f0ff0000f0f0ffff00000000e6e6e6e6e6e6e6e6e000e000e000e000c8c8c8c8c8c8c8c8aaffaaaaaaffaaaaaaaaffaaaaaaffaaa8a8a8a8a8a8a8a85a5a5a5a5a5a5a5a55ff55ff0000000055555500555555003c3c3c3c3c3c3c3c33ff33ff0000000033330000333300000f0f0f0ff0f0f0f00f0f0000ff0f00000f0f0000cfcf00000f0f0000afaf000000f0f0f000f0f0f00000f0f00000f0f000000000444444440000000022222222fffff0f0f0f0f0f0ffff000077770000f8f0f8f0f8f0f8f0f300f300f300f300cf0f0000cf0f0000cc00cc00ff00ff00c0c0c0c0ccc0ccc0af0f0000af0f0000aa00aa00ff00ff00a0a0a0a0aaa0aaa088888888cccccccc88888888aaaaaaaa55ff55ff44cc44cc44444444cccccccc33ff33ff22aa22aa22222222aaaaaaaa00000000ffff0000ffffaaaaffffaaaaff00ff00cc00cc00ff00ff00aa00aa00f500f500f500f500f0f0f0f050505050f0f0f0f030303030eecceecceecceecccccccccceeeeeeeecccccccc88888888aaaaaaaaeeeeeeeeaaaaaaaa88888888440044004400440022002200220022000e0e0e0eeeeeeeee00f000f000f000f0ffffffff55005500ffffffff33003300ffaaffaaffaaffaafafaaaaafafaaaaafaaafaaafaaafaaaf000ff00f000ff00e0e0e0e0eeeeeeeee0e0e0e0eee0eee00c0c0c0ccccccccc0a0a0a0aaaaaaaaaffff0000ff0000007f7f00007f7f0000ffffffffee00ee00ff00ff0055005500ff00ff0033003300808080808888888850f050f050f050f05050000050500000500050005000500030f030f030f030f0f8f8f8f8f8f8f8f8eeaaeeaaeeaaeeaa0f00ff000f00ff00ff00ff0000000000fcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0faf0faf0faf0faf0f0f0f0f000f000f0afaf0000afaf00005f5f5f5f000000003f3f3f3f000000000f0f0000000000000808080808080808000000000f0f0000ffffffffff00ff00f0f0f0f0fcfcfcfcf0f0f0f0fafafafacccccccc00000000c0c0ccccccccccccaaaaaaaa00000000a0a0aaaaaaaaaaaa777777770000000070f070f070f070f0f700f700f700f700cf00cf00cf00cf00f0f0f000f0f0f000ffff00000f0f000070707070707070700f0000000f00000000000000cc00cc0000000000aa00aa00808080808080808088cc88cc88cc88cc88aa88aa88aa88aafafafafafafafafa4c4c4c4c4c4c4c4c2a2a2a2a2a2a2a2af000f000ff00ff00af00af00af00af008c8c8c8c8c8c8c8cf0000000f000000066ee66ee66ee66ee5f5f00005f5f00003f3f00003f3f0000c4c4c4c4c4c4c4c4a2a2a2a2a2a2a2a2555500005555000000ff000000ff0000dd00dd00dd00dd00bb00bb00bb00bb0066666666666666660f0f0000ffff00000000ff000000ff00ffffffffc0c0c0c0ffffffffa0a0a0a0cccccccc44444444aaaaaaaa22222222dcdcdcdcdcdcdcdc303030303030303000000000f0f0f0f00000000088888888f0f0f0f0fff0fff0c0c0c0c0cccccccca0a0a0a0aaaaaaaaffffff00ffffff00f0f0f0f000000000ffffffffcc00cc00ffffffffaa00aa000fff00000fff00000c0c0c0c0c0c0c0cffff000000000000a0a0a0a0a0a0a0a000000000eeeeeeee5050505050505050c0c0c0c0c0c0c0c044cc44cc44cc44cc22aa22aa22aa22aafffffffff0f0f0f00a0a0a0a0a0a0a0a3300330033003300770077007700770000000000ff00ff00ffffffff44444444ffffffff22222222f0f00000f0f00000ffffffff8888888855005500550055000f000f000f000f000f0f0f0f00000000ff000000ff000000f000f000f000f000ffffffffccccccccffffffffaaaaaaaa22222222222222224444444444444444ee00ee00ee00ee00880088008800880000000000cccccccc00000000aaaaaaaafffff0f0fffff0f0eeeeeeeeeeeeeeeeaa00aa00aa00aa00cc00cc00cc00cc0088888888888888880f0f00000f0f0000ffff0000ffff0000ffffffff00000000ccccccccccccccccaaaaaaaaaaaaaaaaff00ff00ff00ff00f0f0f0f0f0f0f0f0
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
def s0_T : Nat := 2893606913523066920
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,32]
def s0_QM : List Nat := [1,2,4,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1]]
def s0_d_1 := dS 9 [0x899827f92]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 19 [0x89233f9233982037203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 4 [0x10dd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x2303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (dH s0_P 0 4 [0xdddd]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 := dS 4 [0x2303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_1 := dS 10 [0x48e023f0e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := by decide +kernel
def s2_d_2 := dS 20 [0x89303304c39830332803]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (dH s2_P 0 2 [0xdd]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x2303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (dH s2_P 0 4 [0xdddd]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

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
def s3_d_1 := dS 8 [0x9b322ab2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 20 [0x1a2332c93389233f9233]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x2303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 13744632839234567870
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,128]
def s4_QM : List Nat := [1,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 6 2 4 1365 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1]]
def s4_d_1 := dS 10 [0x884c2d9282]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 20 [0xd9233234c38820322803]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 4 [0x1dd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x2303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (dH s4_P 0 4 [0xdddd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 612498895313832064
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[7,11],[0,1,2,3,4,5,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [128,2048]
def s5_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 16383 2 14 16384 16385 268435455 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 := dS 5 [0x23014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 1 1 [0xbe]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 646276407923050744
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,32,64,128,2048]
def s6_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 := dS 5 [0x23014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 1 1 [0x0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 786453085251308266
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,64,128,512,2048]
def s7_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 := dS 5 [0x23014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3377751260921868000
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,3,1],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(0,1,2)]),(1,[(2,1,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [32,64,128,512,1024,2048,8192]
def s8_QM : List Nat := [1,2,4,8,16,256,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 8 8 511 7 9 512 18049651735527937 9223372036854775807 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,3,2,4,5,6,7]]
def s8_d_2 := dS 13 [0xcad2813ec2803]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 8 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := by decide +kernel
def s8_d_3 := dS 13 [0x2cad31423ec04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (dH s8_P 8 2 [0xdd]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := by decide +kernel
def s8_d_4 := dS 35 [0x23c801579230152083015ca230152c93015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (dH s8_P 8 13 [0x27d36015d2401]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 5 = s8_d_4.length := by decide +kernel
def s8_d_5 := dS 5 [0x23014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 5) (nx := s8_x_4) (dH s8_P 8 16 [0x322dd22dd33d7e01e1]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 3381691970726276846
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s9_QM : List Nat := [1,16,256,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 := dS 5 [0x23014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 1 [0x0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 3386195639074172670
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s10_QM : List Nat := [1,256,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_3 := dS 12 [0x23c804328014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 2 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 := dS 5 [0x23014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (dH s10_P 2 4 [0x1d0d]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 3457128415553531898
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(1,[(2,0,1)]),(0,[(3,0,1)]),(1,[(1,0,2)]),(0,[(1,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,13],[0,2,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,8192]
def s11_QM : List Nat := [1,4,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 10 10 31 11 5 32 1162219258676257 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,3,7,2,4,5,6,8,9,14]]
def s11_d_2 := dS 14 [0x980ae139800be3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 10 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := by decide +kernel
def s11_d_3 := dS 67 [0x4fd3014cf2f30148e2f3014c6e301423c898d423953f14230ae1423063d42300be4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (dH s11_P 10 2 [0xdd]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 9 = s11_d_3.length := by decide +kernel
def s11_d_4 := dS 88 [0xf823015b2d23015230198d523c801509230150ee23015230182d51823015d92301589230152304c15f923015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 9) (nx := s11_x_3) (dH s11_P 10 42 [0x1dd01dd0a10d109018dd011337106015dd01122410]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 12 = s11_d_4.length := by decide +kernel
def s11_d_5 := dS 5 [0x23014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 12) (nx := s11_x_4) (dH s11_P 10 22 [0xdddd11e0112e0dddddddd112e]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 4539134736135503614
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s12_QM : List Nat := [1,256,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 12 4 16 18764998447377 281474976710655 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x23014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x6e]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9991388229806885544
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,7,9,11,15],[0,1,2,4,6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,512,2048,32768]
def s13_QM : List Nat := [1,2,4,16,64,256,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 := dS 5 [0x23014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 1 [0x8e]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 16918030148870662856
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s14_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 := dS 5 [0x23014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 0 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 646542489737034488
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false),(3689348814741910323,4,[2,0,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(2459565876494606882,3,[2,3,4],false),(12297641735351828480,3,[1,2,3],false),(14699973487531969536,3,[0,2,4],false),(14757170082422194176,3,[0,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(1,0,1)]),(0,[(0,2,3)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,19,20,21,22,23,27],[0,1,2,8,10,16,17,18,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,64,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,134217728]
def s15_QM : List Nat := [1,2,4,256,1024,65536,131072,262144,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 9 9 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,5,6,3,8,1,7,4,2,11,12,13,14,15,16,18],[19]]
def s15_d_3 := dS 7 [0x5fe2014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 9 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := by decide +kernel
def s15_d_4 := dS 107 [0x2352d0550fe30155f8230d852b23c80567d301552b1a20151a20d8152b8930158930d815891a015589021d1556ee890155a0d890155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (dH s15_P 9 3 [0xd36]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 13 = s15_d_4.length := by decide +kernel
def s15_d_5 := dS 75 [0x2b23015230d815230d8156623015623290156f823015623c801561a201552021d1558930155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 13) (nx := s15_x_4) (dH s15_P 9 57 [0x15a4a12a0e712e26a0e13a1441a0e42d131d0dd31d0dd0a2e310e311556696dddd00dd]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 10 = s15_d_5.length := by decide +kernel
def s15_d_6 := dS 6 [0x230155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 10) (nx := s15_x_5) (dH s15_P 9 27 [0x1d22ddd22dd11d1e22e1d5d856e0d8e]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 647105233532156616
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(217020518514230019,4,[0,3,4],false),(1229782938247303441,4,[2,3,4],false),(5787213827046133840,4,[1,3,4],false),(14699973487531969536,3,[0,2,4],false),(14757170082422194176,3,[0,2,3],false)]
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
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,3),(1,2,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,6,7,9,11,12,13,14,15,17,19,20,21,22,23,27],[0,1,2,4,5,8,10,16,18,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728]
def s16_QM : List Nat := [1,2,4,16,32,256,1024,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 11 11 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,5,4,3,2,0,6,7,11,12,13,8,9,10,14,15]]
def s16_d_4 := dS 54 [0x90e04c15570e04c155acd230d858990e01558970e01558930d86a5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 11 1 [0x1]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 6 = s16_d_4.length := by decide +kernel
def s16_d_5 := dS 60 [0x290e0155270e0155230d86a57b89301562b89301568930156a68930d8156]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 6) (nx := s16_x_4) (dH s16_P 11 22 [0x220ad119d1d1183a0d0d8d03]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 7 = s16_d_5.length := by decide +kernel
def s16_d_6 := dS 74 [0x7b2301562b230156230156a6230d815635d23015623015bbe67923015623017be568930155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 7) (nx := s16_x_5) (dH s16_P 11 157 [0x12e24a2a60e2033000e2d2244552121e10a1a1161033000e1d1144550e11e25a1231101e11e79721d10e2113030220e10101e686220e02e20e02e20e00e11e4003e23e04e10e01e40044110e01e20e01e12e00e11e43e15e02e12e01e40044ddddde002ee3]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 9 = s16_d_6.length := by decide +kernel
def s16_d_7 := dS 6 [0x230155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 9) (nx := s16_x_6) (dH s16_P 11 25 [0xdddd30303030d0d0d0d2e06e5d6e]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 786698370833639936
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[9,11,13,14,15,17,19,21,22,23,25,27],[0,1,2,3,4,5,6,7,8,10,12,16,18,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [512,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728]
def s17_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,4096,65536,262144,1048576,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 := dS 6 [0x230155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 1 [0x1cee]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 3386423976715550378
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (14757395258967641292,5,[0,3,4,2],false) := mkSlice (w := 2) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (4919131752989213764,4,[3,4,2],false) := mkSlice (w := 2) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (6148820867675914240,3,[1,2,3],false) := mkSlice (w := 16) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (18374686483949813760,3,[0,1,2],false) := mkSlice (w := 24) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(14757395258967641292,5,[0,3,4,2],false),(18374966859414961920,5,[0,1,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(1229782938247303441,4,[2,3,4],false),(3472328296227680304,4,[0,3,4],false),(4919131752989213764,4,[3,4,2],false),(13889313184910721216,4,[0,3,4],false),(6124988953138320640,3,[1,2,4],false),(6148820867675914240,3,[1,2,3],false),(18374686483949813760,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(8,[(1,0,1)]),(3,[(1,0,1)]),(4,[(1,0,1)]),(8,[(1,0,2)]),(0,[(3,1,2)]),(5,[(0,0,1)]),(1,[(0,0,2)]),(0,[(3,1,3)]),(5,[(0,0,2)]),(1,[(0,0,3)]),(7,[(0,0,2)]),(1,[(2,0,2)]),(4,[(0,2,3)]),(3,[(0,2,3)]),(5,[(2,0,1)]),(7,[(0,1,2)]),(1,[(2,0,3)]),(5,[(2,0,2)]),(1,[(0,2,3),(1,2,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,29],[0,2,4,6,8,16,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s18_QM : List Nat := [1,4,16,64,256,65536,16777216,268435456,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 42 42 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[5,7,3,8,4,6,11,9,10,0,1,18,35,19,36,17],[16,21,22,38,20,33,13,15,14,12,25,27,30,42,23,26],[41,86,24,28,31,49,73,82,43,44,45,57,67,76,2,29],[32,37,40,47,51,70,71,72,88,97,108,126,46,48,50,52],[55,56,62,63,68,69,74,78,83,90,92,96,101,110,111,114],[115,116,117,121,133,141,143,149,153,154,156,168,173,180,182,187],[210,213,214,53,54,59,60,61,64,65,66,75,77,79,80,81],[87,89,91,94,95,104,106,107,109,112,113,119,122,124,125,127],[128,129,136,138,144,145,147,148,150,157,158,160,162,166,169,170],[171,172,174,175,184,185,188,189,195,196,198,203,205,217,222,227],[235,239,34,39,58,84,85,93,102,103,105,118,120,131,132,134],[137,139,140,142,146,151,152,155,163,164,165,167,176,177,178,179],[181,183,186,190,191,192,193,194,197,199,200,201,202,204,206,207],[209,211,215,218,219,220,223,224,225,226,228,229,230,232,233,236],[237,240,241,242,243,245,247,249,250,252,253]]
def s18_d_2 := dS 7 [0x218deb3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 42 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := by decide +kernel
def s18_d_3 := dS 32 [0x218d0d84218d2914218dc8542daeb6a4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 1) (nx := s18_x_2) (dH s18_P 42 2 [0x1ed]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 4 = s18_d_3.length := by decide +kernel
def s18_d_4 := dS 492 [0x3b43fdc1557d2f2dc1552b33fdc15523f2f30d85e4d65d2305a9d230d8523823f0d85267e3d86a5acd220e305182f230d85359e0d86a522f2f30d85b5d3294c15a9d232905c52f23055a5d3c84c5565d23c8295a9d23eb0565d23eb05a9d23c805e52f23015ca23eb6a5e4d2c936a58b32962d15093c872d552dfd329152dfd3c855d923eb6a52ff2f30152bf2f3055fb2dc155db2f20155fb20d86a52da07d1552da27d1552dadc155218d01552da0d86a57b2da29152da2916a541d2da155da2972d1552b2dac8552dac856a52a2da1552daeb155dac862d1552e0dda29152933f01559d2f2015520cdac8552733f0155bd2f20155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 4) (nx := s18_x_3) (dH s18_P 42 15 [0x3b0cfbeb3bd33bd333bd3d]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 53 = s18_d_4.length := by decide +kernel
def s18_d_5_0 := dS 1496 [0x4bd560923c829562a09230560923eb056093c8062d56d4d2bfd30162bfd329016e92f23015609a5d301560e2f230156b4e230156093062d1569fe2301562389e29156b52f23015623a53f015623c82982d562a23082d5623eb082d56d92307d156d92f2301566a2f230156d92327d1560a2f2301563a2f230156d923dc1562dfd3015654e230156d9230d86a67bd9232916d9232916a641dd923156d932972d1562bd923c856d923c856a62ad923156d923eb156d93c862d1562e0d3c8156f92f230156d92e0d3291619d2e0d3016d923291a8d691d23c81562af2f3015691d8d2f2015691d2a33f015691d3072d15691d2e0d301691d2301a8d620c3291565a2f23015628f2f30156d920c3c85629d20c3056d923c888d5681d23291562303f30156b92f23015681dad2f2015681d2833f015681d3062d15681d20c305681d23088d567bfb201562bfb20156fb20156a6fb20d8156d9fb229156d9fb2c8156fb2e0d015619dfb20156fb2015a8d691dfb20156fb20c015629dfb20156fb20188d5681dfb201567b2da01562b2da01562da0156a62da0d81562da291552dac8155d92da29156d92dac81562e0dda015619d2da01562da015a8d691d2da015620cda015629d2da01562da0188d5681d2da01568823dc15688230d86a6b5d3280156a5d32801562328dc15623280d86a6328016be563280d8193d63280d882d56,0xca2327d156ca23dc156ca230d86a67bca232916ca232916a641dca231562bca23c856ca23c856a62aca23156ca23eb1562c93dc1562c930d86a6e4d2c931568b2327d016e4d8b230168b23041e1641d8b230168b329072d162bb2d8b23068b23014bd6aa2f2301562b8b23c8068b23c829168b23eb0168b3062d156aee230156b2d8fd230568fd23c80564a2f2301568bb5d301561b2f2301568b3072d1568fe23015641d230193d623c899e15623c829193d6d52f23015623453f015623eb0193d6092307d056e4d0923056d4d7b0923060923041e568a2f2301567b09232906093072d1568ee2301560923]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 53) (nx := s18_x_4) (dH s18_P 42 216 [0xcb55cb55355cb553d01dcd1160660e2cc4a4a0d4330104034a4a22e2a600e4bc2366d2a2a03010200e4a231e2a02dfe0102cfe0102efe2bfe0bfe0afe330012c08fe1c07fe32c5d06fe2afe329fe05fe32c5dac04fe3d0bb03fe29c30fe23100e5b0d4fb2ffe4301100e4b0d08fe3dd0d03030c002fe3b0eb07fed305fed31c3d06feac1dd3bbdd33dbb6e9addddd336ebad9c0fb0d39ad30d5bd3bad30d4b000b00b00b0]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 := dS 744 [0x230883f156b5d304c156230983f156a5d304c156972f23dc1564fe23dc15623dcd83f1562413f3dc15654e23dc15623dcaae156230aae156acd230d8565d230d85e4d2306a521f2f3015623eb0d86a6b3e230d86a6267e3d8156220e30d86a6359e0d815697d230d86a623b53f0156d4d2b5d30162b5d32901665d23290167b41d2305641d230d8562df2f301567b41d232906a2e41d230562307d291560f2f329015623eb2906a623eb081e56230583f156b2d2a5d30562a5d3c805665d23c805623c8296a541d23c8295623c82981e5623c872d1562b2a230162a230d8162403f301562b2a23c8062a23c8291682e2a2301623c827d156ee2f3c8015623c8291b1e623eb06a541d23eb056230783f15623ebc806a62a23eb01623eb01b1e6230683f156232962d1567b240e3056240e30d8567bddd23056ddd230d8567b31bd015631bd0d8156791bd01552b2380e0162380e0d8162bd9d23016d9d230d8162b351d0156351d0d815635d51d0155ca2307d156]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 53) (nx := s18_x_4) (dH s18_P 74 115 [0xdb233fe44aa2aa7ddd267b0e6d0ffe3c7e66bdcd0e62a1e6dd36fe6bddd76bfeddd0dfe3c32a2235fe34fe2a2ad62add0dfe3c32a7a2a8a2a552a5d0e2abc4a2231fe2a0cfe3e2ad662a2acb6bd2a2c6b2a2ad60e2adcc1e2010b1e51e2018b1e50]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := (s18_d_5_0 ++ s18_d_5_1)
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append s18_l_5_0 s18_l_5_1)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 224 = s18_d_5.length := by decide +kernel
def s18_d_6_0 := dS 1466 [0x623c8062d1577b35d23015735d230d8157240e30156230293f15623c53f155230493f1567b2f6d301572f6d30d8157ddd23015631bd01552b7923015779230d8157792f6d01562380e01562301693f5623853f1552301a93f562b2083015720830d815735d2080156d9d230156351d01557bca2301572bca230157ca230156a7ca230d8157ca2329156ca23c81567b2c9301572b2c9301572c930156a72c930d81577b8b2301572b8b230168b230d8168b230d8157d4d8b230168b23290168b23290157b2d8b2301578b23c801578fd230156fde8b23015797d8b230157fd2f23015691d8b230157230393f156230d8193d62399e015623290193d623c801593d77b09230562b0923015709230d85609230d8157d4d092301570923290157b2d09230560923c80560923c801572bfd301569de0923015797d23015697d092301575fd23015681d092301572301993f56230d882d5623290182d572389e015623c8082d567bd92301572bd9230157d9230156a7d9230d8157d92329156d923c81562e0d30156d92e0d3015719dd9230157d923015a8d791d23015691dd923015720c30156d920c3015729dd9230157d9230188d5781d23015681dd9230157fb20155d9fb201562da0155d92da01567b882301572b8823015788230156a788230d81577b232801572b2328015723280156a723280d815732801593d63280182d56,0x23dc0156e72f201552023f015565d230156230d86a5e4d23015623eb0d8157b3e230d8157220e30d815797d230d815723016be56d4d7b2301623041e1562f13f01552623f01552fe2f301567b23290167b232901572329016a623290d815741d23015641d23290157a2e2329015723290181e5723eb29015791d2329015723072d1562329072d1572bb2d2305623014bd562e13f01552723f01552c6e301562b23c80562b23c8015723c8056a623c80d815723c8291562a2301562a23c8015782e23c8015723c8015b1e723eb015623ebc8015781d23c8015723062d15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 224) (nx := s18_x_5) (dH s18_P 42 1962 [0x422d1bfe001e1a6770e47880e1a1e20e677881a1ad77fe4d201d774d1cfe21bfe0d49fe43ec7d77b661e522d26a2004e7caddd22baba001e6ad02a2a733771eca552e201afe0e70eca77dd1a2e7d3370116e71ad1a7788d337b01106677866777c7c77d441e76a6a70114e71b01d34e23a3a6647fe16603e1a2444e601fe001a661e1a3b0e4a373fe46fed2247fe201fefad22d44d3e29b9b0eba0103e6a2a2fad30e2dd268fe2255bafa0022e6a4b4b16fe34fe30fed3d2d214fe33fe2ffed3d4d417fe3d15fe13fe10d22d0dfe2efed300fe10fe667b32fe09fedd33d00fe1e51e5ad03bfe446efe39feec880e5a3c308fe32cfe33dddd3e51e6ad03cfe12fe38fe2237fe770e6a31fe32dfe32bfe330e6cdda11fed2210fe033001103e2bd2b2b6ffe11fe0cfe6afe4d4cb1c5a01dada2b2bd2b43afedc07fedadabab2b11fed227b8800d0e1d05adddcc06fe801eaea5cd5c5cd44dcadb022001103e1bd1b1b0ffedbbc2afe2d20bfe29fe6a01caca1b1bd1b235fe0afe05fecad9b9bd44d1bdb7700d0e1d06addd2cac701fafadddd5e50bee05d5d0e50e0dddddddd002e3dddd1e3d2e3d311ee13d3d6e30dddddddd002e5010110010110bb3d101220d1016608b0110011d0b0110011d0c3d1220100b0bd166010eb3b0d008b0b0bd5b5b10e0110e00e0b110e011010e00b8b8bd004b4b10e01100110100110e0110e0,0xa32d8a496fe4a2ad2a4a8a26fe7ad6624fe3a101021fe1efe1bfe01fe00fe3a7b0d0ddd7a666a0efe5c775353fe44d1b1b0efad1efa9b9b101081fe6a1afe6a0efe6afafa4b4b3226a6a78fe3dfe0efe6a94fe201100146662fe20221dd3e302203e39e13e43e54ce01e45e50dee03e45e3449e1493fe7792fe01011046661fe212201a91fedd3e51e012213e55e0d0b0bd7e5de090feae08ffe401100126660fe404411e322331e0d00442e50e1dd1e302204e3ae15e27e526e01e25e50dee05e29e3223e128efe885efe0101102665ffe414401a8dfe33441e31e08cfe1e0220e50e1dd3e53e012211e55e08bd8bd7e59e0d00ee05cfed335515bfed335515dfe3d25fe5afe155221d324fe5661dd33d24fe0e56e9a0e5330e42e9adddd2e54eba50e30e50e22eba0330033023fe3d103220dd33660881a1a52fe0e1a222fe55fe1e61a4d402e844d21fe001e1a6880e28770e1a1e40e688771a1a661e544d45a4004e8da54fed21fe449a9a001e5ad04a4a833881eda552e4051fe0e80edad80fe2d401d882dd4d0d7ffe2312fe8d87b88dd2e81a1a8d3380114e81ad1a88766888c8c3e8d2285a80114e82b01d35e43661ffe16603e1a2444e61efe0043e1aeb4eaea4ffe1e4d221ffe44abab0e9a0103e5a4a4a340eea20fe469fed1efe44559aea0042e5a5b5b0e2a3ddd44d4d4efe4cfe1e61a2d204e71a1a48fe0e1a,0x6acfe5dfe6b6b23fed2e2abfe66717fe6b6b7bb70c766d3e63a85fe83fe67bfe6e63a60060e16006d0d4a2a6664fe67fe3d6660fe62fe0d3ad665ffe61fe11add667885e6366d16600e61a61a1afb4efe0e60e566d664a3e6441e66e43e3a166082fe41dfe64dfe6601e45e50dee06e42e30dee1448c8c1e44dfe2281eda01101e6da0e80e4aa6fe4a4a445cfe8a4cfe4a16fe8a0e4a334a4a1e8a54a4ad44a7fe266fe3a3a0e8a4a4a0eaa1e4a65fe4aaa47a4a4a28fe4aa4fe0e4554525feaad415feaa48a6667fe28a8a3a3ad4a4ad7a7a88fe7a59fe50fe40fe2e7a4a4a3a3a27fe1e7a011004bfed0d9ffea5fe27fe0eaa664ad23ad3a535ad0e4a349efe7a2a3fed27fed8a665afc6c885330e5a4bfe22dea9dfe1eeaabab101051fe5a7afe5afc5aeaea5b5b3445a5a58fe3ffefc5a22fe0e62a2e20e566d3e622e67e3a22166057fe656fe6604afe2e25e50dee01e21e33e20dee1227c7c56fe442e71eca01101e6ca0e70e2a9bfe2a2a225bfe7a55fe2a14fe7a0e2a332a2a1e7a52a2ad229cfe463fe3a3a0e7a2a2a0eaa1e2a65fe2aaa28a2a2a28fe2a97fe0e255255afeaad213feaa22a6664fe47a7a3a3a4a2ad2a4a33d22d9afe4498fe3320e421e51e354fe20fe1cfe46fe12fedec95fe2ad2ad8a8a87fe8a79fe45fe3efe8a3a26fe1e8a2a2a2e8a0110053fed0dd99fe26fe0eaa662ad43ad3a536ad0e2,0x1e41e21e43e289feaaaa86fe101041feaaaa718fe0d01e25e30bee11e29e50dee022b0fe424a8fe2a0fe1e61e42e73318fe01100e2d4e26baffe6628feaefe3e2adfe6]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 := dS 51 [0x2307d01562b5d30156230d81562327d01562a5d3015623dc155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 224) (nx := s18_x_5) (dH s18_P 256 137 [0x2a2a8a66fe28a8a0e3a3e28bfe8a10107cfe244fe8a43fe0d022aafea9fe0e1a2e743fe337011052fe1e7d703fe0e2443e61e3a16605e1a4a447a7a63fe440e7a0e3a448afe7a101084fe442fe7a19fe0d044a2fea1fe0e41e1a819fe3380110e848fe88d89c7e41e21e41e2dddd0e42e7d7d704fe702fe7]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := (s18_d_6_0 ++ s18_d_6_1)
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append s18_l_6_0 s18_l_6_1)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 156 = s18_d_6.length := by decide +kernel
def s18_d_7 := dS 210 [0x7b2301562b230156230156a6230d8156d4d23015623290156b2d23015623c8015635d230156bde23015623015bbe62f6d30156792301561ee23015623017be5620830156ca2301562c9301568b2301562301593d609230156230182d56d92301568823015623280156]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 156) (nx := s18_x_6) (dH s18_P 42 1066 [0x353571fe0e0a1e35533553dfe3cfe43afe45aec5a3c5a0bfe2e0a09fed5a5add5a5a53352d1e23e0a2e236651e23e570fe66736fe2e21e0a5335d0e240e21e0a22d01e2d11e200e2d1e2ddd2d1e0ad0e0a21e0add4d4ddd0e30e2353535225518fe0e0a1e35533553bfe6a39fe6a7b6cfe20cfe26a0afe2e0a1cd6a6add6a6a5335d44d5e347e144fe0e303ee12e0d0e125e3be11e47e540aee05e1d0e020e0d2e50a0a01ee022e1d2e401ee33e411ee1d44d9e50e40074fe6e52e3d0e025e50bee090e0d2e02d2d9e3d025e305ee1d0e140e104e3be11e2be520bee0d0e043e2d2e50a0ace01140e1d4e206ee33e20dee12d2d7e5d4e00e25e5d0e040e014e50bee090e0d2e0dddd1e3d2e3d7e305ee10e51155115511551e3ae1dddd07ee30033003300331e510ee0dd44dddad44dddaddad10440010101dada0994401ee9d82d28dbdd8dada5809fed001e1000e40e022e4d2e4d452e4d2e4d4ea66d12e402e40016601010494400ee9eb00d2d2ddcadcadcad22dd10101022001caca03e9228e9d74d47dd0e0d7caca571cd001e1002e240e2d2e2d1e2fa66d52e2d2e2d2166012e202e20010101e92922ae93b00dddd1e0ad2e0ad0a101010101e0a005e91e0a4e9dd4d4ddddd2d2ddd0e0d0d011d1d12e5dddd5e511e0117e504ee10011001100115e56e0dddd6e3003300330033007e31e04c4c1e04c4c8e0d2e0dde0,0x43e28a23fe4459fe58fe1e24afe4449fe1e242fe8a8a17fe3ffe4476dfe2e2cb8a8a7ac79c75efe2e2d0e230e200e210e200e2d0e2426e47a7efe2250fe4ffe1e475fe2245fe19fe7a7a16fe14fe2e410fe228dc7a7a804fe802fe80e2d44d0e430e400e410e400e4d2e45e225fe4220a232e2d2d2e422fe41e220fe2d212e2d202e41e272feaaaa15fed2e201e42e7ccaaaa7bb70c72244d42e20e43a4457fe3a227dfe3a3ad63a3a1dfed1cfe4476fe1afe2201fe1d06160d41fe3a3a40fe13fe3efe4fc41a38fe0ffe232fe21adbd1a1ad61a1abc3a3a1a03fe1afb1ad2e40a0a1e42e0a1e4553662e500fe2e437fe6681e0a5331e5d0e420e40a44d01e4d11e400e4d0e4dd4d4d3345e0a1ffe1e0add2d2d1dfed0e4354455]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 25 = s18_d_7.length := by decide +kernel
def s18_d_8 := dS 6 [0x230155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 25) (nx := s18_x_7) (dH s18_P 42 40 [0xdddd0ad0ad0ad0adddddddddd0a0add9d9d9d9d0a0a9d9d9]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 9847305889607362696
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,7,11,13,15,19,21,23,27,31],[0,1,2,4,5,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,128,2048,8192,32768,524288,2097152,8388608,134217728,2147483648]
def s19_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 := dS 6 [0x230155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0x2ee]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 17213016027611327200
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[5,6,7,9,11,13,14,15,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,10,12,16,17,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,64,128,512,2048,8192,16384,32768,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s20_QM : List Nat := [1,2,4,8,16,256,1024,4096,65536,131072,262144,524288,1048576,16777216,268435456]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_4 := dS 6 [0x230155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 0 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def stop_T : Nat := 9223214739698508000
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,7,15),(4,9,25),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,9,[5,2,3,0,1],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374966859414961920,8,[4,5,2,0,1],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,7,[2,4,3,0,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (12297829382473034410,7,[4,5,2,3,1],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (14757395258967641292,7,[4,5,2,3,0],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592571150095,6,[4,5,3,0,1],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294901760,6,[2,3,0,1],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18374686483949813760,6,[5,2,0,1],false) := mkSlice (w := 24) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689348814741910323,5,[2,4,5,0,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6148914691236517205,5,[2,4,5,1,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (252645135,5,[3,4,0,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (264913582878960,5,[5,1,0,3],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1080880403494997760,5,[4,5,0,1],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12297641735351828480,5,[5,2,3,1],false) := mkSlice (w := 17) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14757170082422194176,5,[5,2,3,0],false) := mkSlice (w := 18) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (2863311530,4,[2,4,3,1],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3435973836,4,[2,4,3,0],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14355442858917939,4,[5,2,0,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (23925738098196565,4,[5,2,1,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (9838263505978427528,4,[4,5,2,3],false) := mkSlice (w := 3) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18374966855136706560,4,[4,2,0,1],false) := mkSlice (w := 40) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (61680,4,[0,1,3],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (65280,4,[2,0,1],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (251662080,4,[4,0,1],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (252641280,4,[3,0,1],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4042260480,4,[0,1,3],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (263882790727680,4,[5,0,1],false) := mkSlice (w := 12) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1080863910820577280,4,[5,0,1],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (17293822573129236480,4,[5,0,1],false) := mkSlice (w := 28) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (2863267840,3,[2,3,1],false) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (3435921408,3,[2,3,0],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (9838113388281462784,3,[5,2,3],false) := mkSlice (w := 19) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (9838263503687778304,3,[4,2,3],false) := mkSlice (w := 35) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (12249977903424471040,3,[4,2,1],false) := mkSlice (w := 41) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (14699973484109365248,3,[4,2,0],false) := mkSlice (w := 42) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,9,[5,2,3,0,1],false),(18374966859414961920,8,[4,5,2,0,1],false),(4294967295,7,[2,4,3,0,1],false),(12297829382473034410,7,[4,5,2,3,1],false),(14757395258967641292,7,[4,5,2,3,0],false),(1085102592571150095,6,[4,5,3,0,1],false),(4294901760,6,[2,3,0,1],false),(18374686483949813760,6,[5,2,0,1],false),(3689348814741910323,5,[2,4,5,0,3],false),(6148914691236517205,5,[2,4,5,1,3],false),(252645135,5,[3,4,0,1],false),(264913582878960,5,[5,1,0,3],false),(1080880403494997760,5,[4,5,0,1],false),(12297641735351828480,5,[5,2,3,1],false),(14757170082422194176,5,[5,2,3,0],false),(2863311530,4,[2,4,3,1],false),(3435973836,4,[2,4,3,0],false),(14355442858917939,4,[5,2,0,4],false),(23925738098196565,4,[5,2,1,4],false),(9838263505978427528,4,[4,5,2,3],false),(18374966855136706560,4,[4,2,0,1],false),(61680,4,[0,1,3],false),(65280,4,[2,0,1],false),(251662080,4,[4,0,1],false),(252641280,4,[3,0,1],false),(4042260480,4,[0,1,3],false),(263882790727680,4,[5,0,1],false),(1080863910820577280,4,[5,0,1],false),(17293822573129236480,4,[5,0,1],false),(2863267840,3,[2,3,1],false),(3435921408,3,[2,3,0],false),(9838113388281462784,3,[5,2,3],false),(9838263503687778304,3,[4,2,3],false),(12249977903424471040,3,[4,2,1],false),(14699973484109365248,3,[4,2,0],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(1,[(0,3,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(1,[(1,3,4)]),(0,[(2,3,4)]),(1,[(2,3,4)]),(0,[(3,3,4)]),(1,[(3,3,4)]),(0,[(3,1,3)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(3,0,3)]),(1,[(1,1,3)]),(0,[(1,0,3)]),(1,[(3,1,3)]),(0,[(0,1,4)]),(0,[(3,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(0,[(3,0,4)]),(1,[(1,1,4)]),(0,[(1,0,4)]),(1,[(3,1,4)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[(2,0,2)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(0,[(3,0,2)]),(0,[(0,3,4),(0,1,5)]),(2,[(0,3,4)]),(3,[(0,2,4)]),(0,[(0,3,4),(3,1,5)]),(3,[(3,2,4)]),(0,[(0,3,4),(0,2,5)]),(4,[(0,3,4)]),(3,[(0,3,4)]),(4,[(2,3,4)]),(3,[(2,3,4)]),(0,[(0,3,4),(0,0,5)]),(0,[(0,3,4),(3,0,5)]),(1,[(1,3,4),(0,3,4)]),(0,[(1,3,4),(0,3,4)]),(0,[(0,3,4),(0,1,3)]),(0,[(0,3,4),(3,1,3)]),(0,[(0,3,4),(0,2,3)]),(0,[(0,3,4),(3,0,3)]),(0,[(0,3,4),(0,0,3)]),(0,[(0,3,4),(1,0,3)]),(0,[(0,3,4),(0,1,4)]),(0,[(0,3,4),(3,1,4)]),(0,[(0,3,4),(0,2,4)]),(0,[(0,3,4),(3,0,4)]),(0,[(0,3,4),(0,0,4)]),(0,[(0,3,4),(1,0,4)]),(0,[(0,3,4),(0,1,2)]),(0,[(0,3,4),(3,1,2)]),(3,[(2,0,2)]),(4,[(2,0,2)]),(1,[(0,3,4),(2,0,2)]),(0,[(0,3,4),(0,0,1)]),(0,[(0,3,4),(1,0,1)]),(0,[(0,3,4),(3,0,1)]),(0,[(0,3,4),(2,0,1)]),(3,[(2,1,2)]),(4,[(2,1,2)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,3,4),(3,0,2)]),(0,[(0,2,3),(1,3,4)]),(0,[(0,2,4),(1,3,4)]),(3,[(0,2,3)]),(4,[(0,2,3)]),(0,[(1,3,4),(0,1,2)]),(3,[(3,2,3)]),(4,[(3,2,3)]),(0,[(1,3,4),(3,1,2)]),(1,[(1,3,4),(2,0,2)]),(3,[(1,1,2)]),(0,[(1,3,4),(1,0,1)]),(0,[(1,3,4),(3,0,1)]),(0,[(1,3,4),(3,0,2)]),(4,[(0,2,4)]),(0,[(2,3,4),(0,1,3)]),(4,[(3,2,4)]),(0,[(2,3,4),(3,1,3)]),(0,[(2,3,4),(0,2,3)]),(0,[(2,3,4),(2,2,3)]),(0,[(2,3,4),(3,0,3)]),(0,[(3,0,4),(2,3,4)]),(0,[(2,3,4),(0,1,2)]),(0,[(2,3,4),(3,1,2)]),(1,[(2,3,4),(2,0,2)]),(4,[(1,1,2)]),(0,[(2,3,4),(1,0,1)]),(0,[(2,3,4),(3,0,1)]),(0,[(2,3,4),(3,0,2)]),(0,[(3,0,3),(3,3,4)]),(0,[(3,3,4),(0,1,4)]),(0,[(3,3,4),(3,1,4)]),(0,[(3,3,4),(0,2,4)]),(0,[(2,2,4),(3,3,4)]),(0,[(3,3,4),(3,0,4)]),(0,[(3,3,4),(0,1,2)]),(0,[(3,3,4),(3,1,2)]),(1,[(3,3,4),(2,0,2)]),(0,[(3,3,4),(1,0,1)]),(0,[(3,3,4),(3,0,1)]),(0,[(3,3,4),(3,0,2)]),(0,[(0,1,3),(2,4,5)]),(0,[(0,1,3),(1,0,5)]),(0,[(3,1,4),(0,1,3)]),(0,[(3,1,3),(0,1,4)]),(0,[(0,2,3),(0,4,5)]),(0,[(0,2,3),(1,4,5)]),(0,[(0,2,3),(3,4,5)]),(0,[(0,2,3),(2,4,5)]),(0,[(0,2,3),(1,0,5)]),(0,[(0,2,3),(3,0,5)]),(0,[(0,2,3),(1,0,3)]),(0,[(3,0,3),(0,2,3)]),(0,[(0,2,4),(0,2,3)]),(0,[(0,2,3),(1,0,4)]),(0,[(3,0,4),(0,2,3)]),(0,[(0,2,3),(3,1,2)]),(0,[(0,2,3),(3,0,2)]),(0,[(3,0,3),(2,2,3)]),(0,[(3,0,4),(2,2,3)]),(0,[(0,2,4),(1,0,3)]),(0,[(1,0,3),(1,0,1)]),(0,[(3,0,3),(0,4,5)]),(0,[(3,0,3),(3,4,5)]),(0,[(3,0,3),(0,2,5)]),(0,[(3,0,3),(0,2,4)]),(0,[(3,0,3),(2,2,4)]),(0,[(0,1,4),(2,3,5)]),(0,[(0,1,4),(1,0,5)]),(0,[(0,2,4),(0,3,5)]),(0,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(2,3,5)]),(0,[(0,2,4),(3,3,5)]),(0,[(0,2,4),(1,0,5)]),(0,[(0,2,4),(3,0,5)]),(0,[(0,2,4),(1,0,4)]),(0,[(3,0,4),(0,2,4)]),(0,[(0,2,4),(3,1,2)]),(0,[(0,2,4),(3,0,2)]),(0,[(3,0,4),(2,2,4)]),(0,[(1,0,4),(1,0,1)]),(0,[(3,0,4),(0,3,5)]),(0,[(3,0,4),(3,3,5)]),(0,[(3,0,4),(0,2,5)]),(6,[(0,2,3)]),(0,[(0,3,4),(1,3,4),(0,1,5)]),(0,[(0,3,4),(1,3,4),(3,1,5)]),(0,[(0,3,4),(1,3,4),(0,2,5)]),(4,[(2,0,2),(0,3,4)]),(3,[(2,0,2),(0,3,4)]),(4,[(2,0,2),(2,3,4)]),(3,[(2,0,2),(2,3,4)]),(1,[(0,3,4),(1,0,2)]),(0,[(0,3,4),(1,3,4),(3,0,5)]),(0,[(0,3,4),(1,3,4),(0,1,2)]),(0,[(0,3,4),(1,3,4),(3,1,2)]),(1,[(0,3,4),(1,3,4),(2,0,2)]),(0,[(0,3,4),(1,3,4),(1,0,1)]),(0,[(0,3,4),(1,3,4),(3,0,1)]),(0,[(0,3,4),(1,3,4),(3,0,2)]),(0,[(0,3,4),(1,0,3),(1,0,1)]),(0,[(0,3,4),(1,0,4),(1,0,1)]),(0,[(0,3,4),(1,1,2)]),(0,[(0,2,3),(0,4,5),(1,3,4)]),(0,[(0,2,3),(0,2,4),(1,3,4)]),(0,[(0,2,3),(1,3,4),(3,1,2)]),(0,[(0,2,3),(1,3,4),(3,0,2)]),(0,[(0,2,4),(0,3,5),(1,3,4)]),(0,[(0,2,4),(1,3,4),(3,1,2)]),(0,[(0,2,4),(1,3,4),(3,0,2)]),(1,[(1,3,4),(1,0,2)]),(7,[(1,2,3)]),(3,[(2,0,2),(0,1,5)]),(3,[(2,0,2),(3,1,5)]),(3,[(2,0,2),(1,1,2)]),(3,[(2,0,2),(2,1,2)]),(3,[(0,3,4),(1,0,2)]),(1,[(2,3,4),(1,0,2)]),(7,[(2,2,3)]),(0,[(2,3,4),(0,2,3),(2,4,6)]),(0,[(3,0,4),(2,3,4),(0,2,3)]),(0,[(2,3,4),(0,2,3),(3,1,2)]),(4,[(3,2,3),(0,3,4)]),(4,[(2,1,2),(0,3,4)]),(0,[(2,3,4),(0,2,3),(3,0,2)]),(0,[(3,0,4),(2,3,4),(2,2,3)]),(4,[(2,1,2),(2,3,4)]),(4,[(2,0,2),(0,1,5)]),(4,[(2,0,2),(3,1,5)]),(4,[(2,0,2),(1,1,2)]),(4,[(2,0,2),(2,1,2)]),(4,[(0,3,4),(1,0,2)]),(1,[(3,3,4),(1,0,2)]),(7,[(3,2,3)]),(0,[(3,0,3),(3,3,4),(0,2,4)]),(0,[(3,0,3),(2,2,4),(3,3,4)]),(0,[(3,3,4),(0,2,4),(2,3,6)]),(0,[(3,3,4),(0,2,4),(3,1,2)]),(3,[(3,2,3),(0,3,4)]),(3,[(2,1,2),(0,3,4)]),(0,[(3,3,4),(0,2,4),(3,0,2)]),(3,[(2,1,2),(2,3,4)]),(21,[(0,1,2)]),(0,[(0,2,3),(0,2,4),(1,4,5)]),(0,[(0,2,3),(2,4,5),(0,2,4)]),(26,[(1,0,1)]),(0,[(3,0,3),(0,2,3),(1,0,6)]),(0,[(0,2,3),(1,0,5),(3,0,2)]),(21,[(0,0,2)]),(0,[(0,2,3),(0,2,4),(1,0,3)]),(0,[(3,0,3),(0,2,3),(0,2,4)]),(0,[(0,2,3),(0,2,4),(1,3,6)]),(0,[(0,2,3),(0,2,4),(2,3,6)]),(0,[(0,2,3),(0,2,4),(1,0,4)]),(0,[(3,0,4),(0,2,3),(0,2,4)]),(26,[(1,0,2)]),(0,[(3,0,4),(0,2,4),(1,0,6)]),(0,[(0,2,4),(1,0,5),(3,0,2)]),(3,[(0,3,4),(0,0,3)]),(3,[(0,3,4),(0,0,1)]),(7,[(0,2,3)]),(3,[(2,3,4),(0,2,3)]),(1,[(0,3,4),(1,3,4),(1,0,2)]),(0,[(0,3,4),(1,3,4),(1,1,2)]),(3,[(1,0,2),(1,1,2)]),(4,[(1,0,2),(1,1,2)]),(4,[(0,3,4),(0,0,3)]),(4,[(0,3,4),(0,0,1)]),(7,[(0,2,3),(1,2,3)]),(3,[(0,3,4),(0,0,3),(0,0,1)]),(4,[(0,3,4),(0,0,3),(0,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,6,7,13,14,21,22,23,25,26,29,30,36,37,38,39,44,45,46,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62],[0,1,2,3,4,8,9,10,11,12,15,16,17,18,19,20,24,27,28,31,32,33,34,35,40,41,42,43,47,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,64,128,8192,16384,2097152,4194304,8388608,33554432,67108864,536870912,1073741824,68719476736,137438953472,274877906944,549755813888,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,256,512,1024,2048,4096,32768,65536,131072,262144,524288,1048576,16777216,134217728,268435456,2147483648,4294967296,8589934592,17179869184,34359738368,1099511627776,2199023255552,4398046511104,8796093022208,140737488355328,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 278 278 1073741823 34 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[23,21,32,26,17,27,33,18,24,34,22,3,6,29,4,30],[97,31,98,76,13,75,70,1,35,14,191,117,73,52,249,62],[132,71,40,104,42,16,28,105,255,123,121,78,80,113,50,38],[60,9,262,77,15,114,36,195,252,65,110,99,131,111,155,144],[148,174,74,196,57,81,116,44,194,86,92,53,178,2,66,156],[180,198,47,160,125,139,49,59,51,61,46,56,159,183,7,54],[63,157,163,181,184,43,164,197,203,0,149,175,185,37,64,68],[199,88,94,222,39,41,67,158,168,182,187,219,82,229,221,230],[237,45,69,108,109,234,48,58,220,223,128,136,345,211,218,236],[245,344,55,279,343,428,10,19,72,246,289,310,338,378,475,508],[102,112,115,119,126,140,161,167,299,340,346,349,368,507,510,5],[134,146,192,294,309,347,350,375,376,380,381,389,420,434,449,456],[469,495,496,225,233,235,238,240,278,288,290,307,317,373,377,385],[390,397,399,429,435,442,448,468,486,509,525,526,551,611,12,25],[96,101,103,107,118,120,130,133,135,143,145,147,204,265,266,283],[295,298,314,332,341,342,348,351,355,364,371,372,374,379,387,394],[398,401,404,421,422,433,436,438,440,441,445,447,454,459,467,471],[473,480,487,497,505,545,547,553,556,557,559,561,564,568,574,576],[705,715,1167,1192,84,90,124,127,138,141,205,276,291,292,293,296],[300,305,306,308,313,315,316,318,319,322]]
def stop_d_3 := dS 9 [0x6832d3844]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 278 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 221 [0x20807bd49589d208049520806bd49518307bd39589d183039518306bd39520832d384518332d3845732d138457012a3f45d7d015e8d568289a38456832d0545e4e280545db68002d45db8c2f0545db5c2f0545d4e6805456db00d145d4e7054568c0e0545600d6928454b9c2f0145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (dH stop_P 278 6 [0x2ed227a2]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 23 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1501 [0x11962301b8d19679d23011966c4e70146615e23016d7d2015b86d7d3015a86dde69015466942d01546d7d28015463b69280146c2d69015466692852d04666928c80466928c803846e96690146e969013846e969c8054623013a3f46691ad28014669c0e015461ad72801467c0e0154668239a3846e4e2305466820d80ab866830d80aa86596828038466828026d546682809a5466842d01546a5e28015463b68280146c2d68015465966828046ac66828046f866828046f86828038466828006d546e9680d8546e96680146e968013846e9f8680546db6805480d67bdb6805466db680146db68013846db68098d546e90ad680156db0ad01546681d2f0154623016a3f46600d6828146db00d01546686ad2801466682884d1467bdb705466db70146db7013846db7098d546db10d01546681fd0154666968280466828016d546600d728146600d69234600d6928054600d2316d54676ad280146672884d14664bbc0146dbbc0154668f7d28014667e7d2804667e5d01467e5d0138462ee7e5d0546bce5d0154667280fc467280fc3846e970fc54670fc54e8d6cee72805464b280fc546bc280fc54664b7c01464b7c0138467c015437d66b7d70146b7d7013846ebd7c01546e97c015196c7d23893f5466c7d23146c7d280154662ad72801667280146d6728013846d6e9f1d70146f1d7014e8d63eef1d7280464bf1d280146,0x6b5e280146635e7280166728013ce665b2f701466795e28046672806ae4667943f01462a7014e8d62a4b280146e92a701467015f93f464b2f7015464b7078d5467b2f7015463b4b7014670e73f154664b3ad014664b7ad01464b7014bd467dd2f015467010a537d6e8701537d66701437d670138437d64b6b2f701464ee4b70546e9610d7016671fd014665ad72804625e72801462348d1b8d465dd728014667d0e01467d0e01384672801b8d464dd728014679d7280146efe2301196628a0119667a3011966240d01196620d3011966231a4d1967843f015463dd72801467fe701546742d015196ebd670146e967]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 23) (nx := stop_x_4) (dH stop_P 278 53 [0x662d0ed10df2efe7a2118f7a2118f60fe11fff1fef1fe60feddd113fdd211afdd4659fe11afd42d4659fe7ad60ed68efe0e47ad3a4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1486 [0x49662302be4966240d014966231a4d49623016bd49623c8002d49687d2015496208002d495208002d549699d208054962080d80a496620804980d62080384980d625b39a384698a7d015b86981839a384618368e054623017bd396646e30139689d2301396623078d39667a30139662302be396620d3013966231a4d39623016bd39623c8002d396a7d3015396183002d395183002d539699d183053961830d80a396618303980d61830383980d6236b9a384613e23138462332d1384625d237805662398e04662379e046628a7804667a378046623643f046623253f0466240d78046620d3780466462f2378066237802b3f662378a4d46237801a3f46262f23780462378a9e3846ffe23780462378f9e3846237807a3f46bfe237804623780763f46afe237804623780cbe46623782ae4662378cae462378153f046362f237804623d5d0a1e46062f230546663e23780662378052e6237803852e615d23780462378f0d384623789a38462301cbe46208289a384620832d05466db080146db08013846183289a384618332d0546180842d05463b180828046c2d18080546e961808046e91808038466db180146db18013846ec2f230146728f0d1384615d72801467289a13846732d0154625d728015639d67014667281c0466742d01466b1d28014668ad280146c2d670146f2e670146672817d04667b8e01466c6d280146,0xa3e20159ce644e30156ce6628ae8e0466b1d28d014667a319e0466b1d38d01466240da43f0466c6d09e0146620d3d43f0466c6d39e01466b6e3014620839a384a6a9239a3846a920d80ab8669ed301469ed301384643e55e0154655d2213f054655d2433f054623015a3f466228e0146c3d230d80a623014a3f46e3d230d80a648618304a6481830384a658620803a6582080383a618239a383a6b9239a3846b930d80aa866aed20146aed201384633e65e0154685d3243f054685d903f3054687d88015a86882089a38462f6e08054623017bd49662c7e0149689d2301496623078d496628a01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 23) (nx := stop_x_4) (dH stop_P 292 48 [0x4700ef1fe115f0115f00f6fe6efeb7fe6efed226efe2dd0129ff5feb6fef5fed22f5fe2dd79fef4fef3fe79fe60fed8ffef4fe60fed8ffef3fe60fed8ffe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 294 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1561 [0x15475968280546e868280154768285a01547668280146f868280546e96801546db68015460ad682801547fbd6230147fbd2301384723010a547d7e82301547d762301447d7230138447d7600d682314700d682801547686ad2301476682384d1476828084d15476b96820147b96820138476a96830147a9683013847ced68201547eed7201547bed68301547ded73015476687280147e968701547db70154610d682801547669682304769682805466823016d547600d72314700d7280154700d6923054776ad230147672384d147728084d15476b9720147b9720138476a9730147a9730138476bc72801474bbc01546bc6828015477f7d28014668f7d23014767e7d230477e7d28054623280fc547720283f1547730183f1547a0d67280147e9a0d7015477e5d01546a0d6bc23147a0dbc280154767230fc477230fc3847720fc54b87730fc54a877280fc546230fc54197bc230fc547672ab014772ab0138472ab0154197679b3014779b30138479b301541976728061d1476828061d1547f1d23280147bc2f7201547ac2f730154767c7280147e97c7015474b7c01546b7d7015467c280154197c7d23154667c2361d1477c28061d1547c7d230154762ad7230172ad728015667230146d7723013846d772801546d6f1d72014b87f1d73014a87f1d7280146f1d2301419763c7201473c7201384762c7301472c73013847,0xa1d692305476928010a547e869280154769285a0154766928014666928015476928013846692829015476928c80546e9690154672e62301476230148bd723013848bd723c80548bd7694ad2801547691ad2301476928016d154766972801474ad728015471ad7230147728016d1547596823038476823026d547682309a547a5e2301547682301cc473b68230147230383f15475966823047ac66823047f866823047f86823038476823006d547586682014758682013847682010a5b876820d854b87e8682015b876682014b8768201384b87f8682054b87eed68201547486683014748683013847683010a5a876830d854a87e8683015a876683014a8768301384a87f8683054a87ded6830]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 294) (nx := stop_x_5) (dH stop_P 278 564 [0xa17fe10df16df16bf6e7a0efe2e7a17fedd446616af10cf10cf2e40bfe4dd6d60e2511d17a4168f7a64d647a42dfcfe92fe7a166f7a7ad47a7adfcfe2160f164f0bdfed7cfed0bcfe0e067bfe0152fe0057fe010bf55afe00bbfe0bafe009fe04ffe0162fb4fedb3fe45fe0dc04ffe43fe0990dc08cfe0161fb4fedb3fe45fe0dc04ffe43fe06652fed22422422d22d20e445fe46d64dd0efe46d6d2efe5afe2efe153f0edc17fe92fe147f144fdc14ef2efed0efe0efedd151f43fe4443fe422d46643fe0e40e6dddd614bf6222e6149f4dd4dd4d14af0e4146f4669a4664dd42d60115d551447147fb8fe1d4fafed145f0efe46d144f026d4dcdc0efe0efedcdc0efe0efe1e91e692fefbfe61fefffe623a2fdfe23a22d4dd4dfefe2e4f9fe4229a21e9ad46d692feb8fe0d7a22fafe424220e7afcfe20e47adea138ffbfeb8fe0dfafe137f3a44dddead61fed46a6a3a3a6a6a3a3a7afef8fe2efe78fed2e7a44e2d91fe0efe461e26a7a7a91fe22df8fed7a4e244220e43442212df2efef7fe3a26efe663add22d0e412ef0e42b0e4011ef4b6fed11df12dff6feb7feb7feddddd0e4b6fe4d4d1cb436a6a3a3a6a6a3a3a20442279fe11cfb5fef2fe7a8ffe3a2119f3a60fe23add1e42260fed42bdd3e2dd3a4d11ef11dfd7ad4011cfd3a3a0e43a43e3ab5fe11afdd3e622118f118fddd0e4d4aaaa6a6a3a3a6a6a3a3a,0x6ea7ad28afe46d22dd7ad22efe16efbffe0e17fedc92fe17fe17fed2efe0e7a462e7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1547 [0x10d73017610d7280147e910d7015671fd0154665ad7230475ad728054645e7280154725e723014772807ae1547aa5dd230147aa2301b8d47623061e14723061e13847aa4dd2301472348d0194d47aa79d23014762fa30147aa62fa01476ea230147aa6ea301475dd7230147aa672801477d0e01546aa610d2301772301b8d477280194d464dd723014772848d0154779d723014772802bd1547672fa014767ea3014723015a4d197230d810a19723753f054197227e0154197c5e301541973dd2301419723163f01519728a0151967a301519623015bd5197623071e1476e82301197623011999790d62301197b0d62301197a3d62301197623010a19723071e13847230138199976230141972a23014197586230119723070d151976250d301197bb23014197486230119723060d15197630d2301197cb230141973dd7230147586720119748673011976dd72801547728e0e01547e87280151976728014197ebd701546e97015196aa62301197230194d1962302bd151976d6d7280147c4e7015466d6d230119715e2301566d3d7201476b3d730147230150a3f47d7d23015473b69230147230083f15476692352d04766923c80476923c803847586692014758692013847e8692015b876692014b87692c8054b87669208304771d69230547486693014748693013847e8693015a876693014a87693c8054a876691823047,0x742d01546b1d28015468ad2801546bae8728015772801cc467285a0159973b7280146c2d70154659672801476728031d1476e87280147ba67280147672801499767285a014767280f5d14790d67280147672801436d7b0d67280147672852d0147ac6728014763ad7280147bcd67280147677ad280147ccd67280147f8672801476728c801472a7280146e970d81547e9670146e96701547e97013846e972901547e9f8701547e97c801547e92d2f7015474b7010a54757d4b7015477b4b701547e84b7015474b75a0154764b7014664b7015474b70138464b72901547b2d4b7015474b70198d5477015437d64b701793f5474b7cd2f015474b70f73f154758610d72017486]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 294) (nx := stop_x_5) (dH stop_P 373 388 [0x9afe5e3a80fec0fe71fe3a23a3a83fe1e3a4e43a4cbfe4e3a441e2cdfeaaaa3e622d21e3a171f7bfe3a19dfaaaa1b0f3a72fe70fe1e252fed6a39fed2efed6add3a44fed6af0fed6a4efe3a41fed2efeb2fed6add16ff57fe10ef19bfddd0c1f2efed19afd2efe7ad5afe16ef10df1a2fd2efe0e4d4aaaa6ffec7fec3febffe153f1eaa7ffe190f3e3a6a7a7a3a3a16bf62fe1e3a7a7a6a151fd3a16af1e7a197f2d6422d196f4d422dd7a7ad7afe79fe7ffe195f1eaadd7a422e7a6a0e7af4fe7ac8fe1e7a6ad7a24d3e2d66d2dd2e2f3fed7a7a7b7bd47b7b2c7fe98fe2efe190f6ad3a3e2d3a4e2fdfe2298fed3a4e20e43a3ac6fe3ad3a163fe0b0b97fe115d10b94fe50018cf18bf187fddd2e20e47dfe1189f163fe187fd0e22e42422188fd3a187f194fed3a3a1e6a095fed81fe0e0b184f0e0bdd050b95fedd0b0bd0040717ff46d0e2d3ad23ad47ffe6ac3fed7a7a60fe1e2d0e7a6628ffe1e2094fe94fedd7efed3a1e41e27dfed7a1e6a1c2fe93fe172f511171f16ff116ef136fe01fe16df1117fe07a8afed17fe10cf2dfe2dfe9ea2dfe07a8afed17fe10cf17fe17fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1550 [0x18328047f8618328047e91830d8547e961830147e9183013847e9f81830547e818082805471808285a05476180828046e91808054666818280147db1801546723f0d1384715d72301477239a13847723011be4725d723015776d672014766d673014792e6230147623015be4767231c0476728a0147677a301476b1d23014768ad23014722d672014712d6730147c2e623014762308ae1471dd6720147ecd6730147bee62301476230483f147672317d04767240d01476720d301476c6d2301476b5e2301476fdd72301767230132e766ed72301767230112e7635e7230176723013ce762ed7201476add730147bcd3ad2301476795e23047ccd7ad230147672306ae4767210e0147676fd301475805d7201475867ea0147586703d014705d72301476e87201b8767201b899790d67201b87b0d67201b872a72014b876ced72014772364d01476c0d7230176723011b772301381b748586701474867014b872dd730154748bb730147747e30154748f4d7301474867fa0147486723d0147f4d72301476e87301a8767301a899790d67301a87b0d67301a872a73014a875867014a8767014a8b8773001e15470ed7301547bb73014a876bed7301477234d30147fcd720154772011e15477e5e2015477ed72015476d0d7230176723010b772301380b758cb720147cb72014b87728f0d0154772809a154739d7015467281c0546,0x9dd23d5d054723d5d03bd54763e237805623780552e653e237804653e237805472378026d5472378f0d0547237809a54723780d80a473b23780147596237804762378031d476237852d047ac62378047623780d84759237803847f862378047f82378038472378006d54762378c80472378c8038472a23780462a2378054756d623014756d2301384723010a5e1d7e823015e1d7623014e1d72301384e1d723c8054e1d72082809a54720842d015473b208280147c2d2080154759620828047ac620828047f8620828047e92080d8547e962080147e9208013847e9f8208054766808280147db08015461832809a54718342d015473b183280147c2d1830154759618328047ac6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 294) (nx := stop_x_5) (dH stop_P 439 322 [0x3add4e3addaaaad3fed3a1caf5a5a427206a154fe50e54fedd0e0154fe0cfe1aaaa0154476a511d3a13add077cfe01c2f71fe084fe7bfe9cfe70fe052fe057fe54fe55afe06ffe2d1fe153f01bef62fe0151f02dfed2fe0e94dd43e94949a9add047cfe01c2f71fe084fe7bfe9cfe70fe052fe057fe54fe55afe06ffe2d1fe153f01bef62fe0151f045fe0d64946d53fe0d6d1fedc00dc02fedc05fe53fe53fe55dd92e600e96617fed0fe0e64dd43e64649a9a9bfecffecefe0164f6cdfe6a6a8a8accfe6a81fe08a184f083fe115cbfe006a6a8a8a6a6a8a8a51aef6ac4fe888a182f885bfe111abf004bfe158bfe41fe154efe1aaf151a9f1e6a11bbf1a7fdcafe1e6a5a5a6a5a39fe44fe4efe0b41fe80d0f82fe6a946fe55fe110f01e8a28a8a23a3a8a3a39fe44fe4efe0b41fe80cff82fe0e6a0e28a6a62e239fe44fe10ff0e6add3a4d2d7cfe24221b5f3a2e60e2ccfe1e3a0e43a4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1622 [0x2f236b0547236b001d5472328f0d1384715d2328014713e230154723289a138472332d01547244d280154714d3280154725d2328015739d6230147623281c04762342d0147628a28014767a3280147c2d6230147f2e62301476232817d047623b8e01476240d280147620d32801472a23014e8d72a237828047e92a2301476230dae147ede23780547237805a4d472398e05462379e054628a7805467a3780546ba237800a57bae8237805723780cc4623780cc547237805bd54723785a059973b23780466e82378047ba623780476237804997623785a047623780f5d4790d62378047623780436d7b0d62378047623543f780475ee6237804762378353f0476fe62378047a3d623780476237800a47ba237803847237803849976237829047623e237804723443f78054723780963f54756d6237804756d23780384723780c93f5472378a9e054723780f9e54723780a1e4623780a1e547237800a5e1d7a52f237805472378663f0547e8237805e1d76237804e1d723780384e1d762349e7804769dd237804723743f780547237802ae547230bd7800a476230bd78047f52f2378054723780cae547677d237804777d23780384777d230bd0547237869e046237869e054759d6237804759d23780384759d77d23054723780863f54723780193f5476237803bd47237803bd3847623d5d7804723d5d780384723d5d054e1d7,0x230102d539799d23015397230d810a39723078d53967a301539623015bd53976230eae14757d62301397623013980d76e82301397623013999790d62301397b0d62301397a3d62301397623010a3972301383980d72301383999723c8053980d72a230143974862301397482301383972301e93f539723060d15397630d2301397093010a5397e8093015397609301439709301384397183010a5397183053980d61830d854397e8183015397618301439718301384397f81830543972ab0154397cb23014397236b026d547236b09a547236b0d80a473b236b0147596236b047ac6236b0476236b0d84759236b03847f86236b047f8236b03847236b006d5475cd62301475cd2301384762301442e7230138442e758626b01475826b013847618236b04718236b03847ca]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 294) (nx := stop_x_5) (dH stop_P 465 304 [0x1f3f1f2f9ffe62d9fe6665fe5a1e973fe5a008a8ad8a88fedd8ad055ad1f8f8ad55ad5ad87fe0d00799dd9fe622d2dd288fe87fe6622d2996dd221eef272fa089fe589fe89fed1e01dcdc4ffe4ffe70d3fe1edf09bfe01ccfcffed01caf01ecf85fe1c4fcefed3a3a1c7f01c3f01b7f00e400e701ebfcdfe1b5f001eafccfe001eaf009afe01e8f83fe0d8fe83fe1b0f1aff09efe1aef009efe0099fe01e4f5bfe01e3f5bfe041082fe51041a2f20e3ad7fe1eaf3a441e9f3a661e8f3a1e4d8fe3a1e73a1ebfaaaadaaaaddd8ad6a3a1dff3ad7feddd8ad6add86fe0cfe8a0cfe6a9dfe3a3ad2d20cfe8a0cfe6a3a3ad3a3a1ddf64fedd3ad5a5a427d5fed61d1f1e23a3ad5fe62d3a447dd3ad86fe443a3ad629dfe663a3ad5a5a4271d2fd4fe3aaaaa1d0f8a0cfe6a0cfe5a54fe3a54fe1cff1cefd3a1cdfdd3a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1613 [0x4979b30154497bb2301449725b3026d54725b309a54725b30d80a473b25b3014759625b3047ac625b3047625b30d8475925b303847f8625b3047f825b30384725b3006d547625b08304725b08303847d9d25b3054725b3011d5473cd62301473cd2301384762301422e7230138422e74865b30147485b30138479823f0d1384715d98230147230a63f154798239a1384798244d015472368e0154725d9823015723058d1599776d69820147623013be47698231c04769828a01476987a301476c9d23014722d69820147623058d1471dd698201476230c63f1476982317d047698240d014769820d301476572f2301476986ed23017698230112e76982ed20147698210e01472a982014b87582a982014758683e20147f4d98230147230b63f154723133f015476982fa0147698d3d2014798a7d301547c9d093015473b980930147093058d1547586980901479818309a54798cfd301547c9d183015473b981830147183058d154759698183047ac698183047f8698183047586981801476c2f18301547981834d3014718378e01547698b918014798234d30147ab2f23015472378e01547698b92014798b920138476982ab0147982ab0138472abe5d01547698d0d2301769823010b7982301380b75898cb2014798cb2014b876983c20147983c20138473cb7d20154723015a4d3972301ae1539746e3015396230102d396,0xa98830138476889b30147889b30138479b3e5d015476c0d882301768823011b7882301381b7bb883014a8762c88301472c8830138472cb7d301547482a8830147486798801474868808014748bb883014748624e3014723015a4d4972301ae154972c7e015496230102d496230102d549799d23015497230d810a49723078d549628a01549623015bd54976230fae14757d62301497623014980d76e82301497623014999790d62301497b0d62301497a3d62301497623010a4972301384980d72301384999723c8054980d72a230144975862301497582301384972301d93f549723070d154976250d301497792010a5497e8792015497679201449779201384497208010a5497208054980d62080d854497e8208015497620801449720801384497f8208054]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 294) (nx := stop_x_5) (dH stop_P 511 172 [0xf3f0e40100a0fe3a213f3a212fd620bf22209f62e2208f207f212f62206f66211f3a1e6210f3a006ad6a6a205fddd6a053ada0fed6a53ad3ad204f0d00466d206f622d2dd2205f204f9922d2996dd22203f422aa08dfe58dfe8dfed0e0dcdc4ffe4ffe401201f1eef040200f073fe046fe00dafe04bfe0e015d1f5f8afed4d06645fe1e089fe500600d0fe09fe4ffe0e401001f8f5a74fe5a9ffed61f6f1e21f4f60e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1631 [0xb2f2301547668233d014768233d013847aed20154618388e05468b2f18301547183533f0154758f3e201547fcd20801547208011e1547230c73f154789231381b6692f2301547792063d54b8723063d5492d723063d543a72ab015492d72ab01544a7e3e20154b87277e0154b8723015fa3f6dbd7ed23015748392f30154718329e0546183d8e0154723d8e0154785d65e30154733e85d30154785d3343f01547f82f85d301547b9d0d2301571a231380b618083050b68dd23150b62360d150b658cb2301b87cb2fa30147cb2323d0147b9cb230147cb2333d01478ed232801472ab30150b78823f0d1384715d88230147230473f154788239a138478814d3015472f6e30154725d8823015723068d1599766d68830147623014be47688231c04768828a01476887a301476f9d23014712d68830147623068d147ecd688301476230673f1476882317d047688240d014768820d301476892f2301476fdd8823017688230132e76add88301476886fd301472a883014a8705d88230147230573f15472603f301547688ea301476b3d883014779f9d20154787d882015473b798820147792068d15478820809a547882a0e01547f9d208015473b882080147208068d154759688208047ac688208047f86882080477c2f208015478820864d0147207e08015476a988080147882364d01470c2f2301547207e3015476a98830147,0xe82083053a762083043a7208303843a758208053a6230273f15479b301543a748623013a7182309a53a7596182303a7486183013a78c623013a78c2301383a7da2f2301561823c33f054718234d083047fa2f23154659b92303847b923026d547b92309a547b97a301547a92f23015473bb923014712db9301547230773f1547596b923047ac6b923047f86b923047f8b92303847b923006d54748b930d8547486b93014748b9301384748f8b930547b93010a5a87b930d854a87e8b93015a876b93014a87b9301384a87f8b93054a87cbd6230147cbd2301384723010a5d8d7e823015d8d7623014d8d72301384d8d7b9992f2301476b918208047d2d234d301476d2db920147d2db920138476182301d1e718230138d1e761820833d047ded1830154768234d3014723633f015479]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 294) (nx := stop_x_5) (dH stop_P 533 155 [0x477dbfe220fdd44002e20d40ecec002e6021ef0d4e08dfe0e021df112f0d111f045fe45fedcdc8cfe8cfe43fe43fe00640dc0621cf21bfdc66dc21cf0efe21bfdd67447e01e60e02be5008c8c225e0660721afd0dd077be55e01e53e65e00e707044216f203f07215f00210f039fe00a1fe041fe0e0150f8fd20afd7d0995ffe1e08dfe500900d2fedc]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1604 [0x4a87bbd0ed2301577dd23151b648bb2301a87609ea3014709ea3013847674e230147a7d23015b8762d6e30147093074d54a874894e3015476218e30147254d305a2d662301a2db8723074d54a2d79b30154a2d7230150b3f6ade6c3015476c7a3015473b6c23014712d6c3015475866c20147586c2013847e86c2015b8766c2014b874866c30147486c30138471cd62301471cd23013847e82301502e762301402e718239a384618244d05461823091e46618ea3014718ea3013847636e230147666e2301471823083d384761823083d47e3d23010a57e3d230d8547e8e3d2301576e3d230147e3d23013847f8e3d23054767fd2301477fd230138471823a0e05472cfd08305471820830cc473b18208304718230bae547208309ae54758618208047e81820805b8761820804b879c618230479c182303847182300a54a7e81823054a761823044a7182303844a718208364d0472c03f08305476a91808304761808351d047217e08054623015ca3f618208051b6208f8e05464861808304748183054a62dd183015474861830d1d47e81808305a8761808304a87183001e1547f5e30154a878c620830478c2083038478c6230d1d478c23d9e138476250e30147250e3013847618230d1d4723653f0543a723263f0153a7231c053a628a0153a67a30153a66260e30147260e301384758623013a7582301383a7208300a53a7,0x48623014a7482301384a7abd6230147abd2301384762e7e301479cd62301479cd2301384723e53f15465862fa014762fa014b876792fa0147792fa0138476208fa0147208fa0138476bdd230147bdd2301384762b7e30147b4df4d230147b4d62fa0147486f2d301474862d7e3047aaf4d23014723563f0154723f53f01547aa6223d0147228e01546486ea301478cd230138478cd623014767a301a86620d301a862af72f230147230073f154706e30154a876c3e230147586213d01476ea3014a876213d014b876f2d3014a8787d23015a8762338e01476230192da87e85c3015a8765c3014a872083073d384762083073d47c3d23010a57c3d230d8547e8c3d2301576c3d230147c3d23013847f8c3d2305476230e30147230e301384784e3015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 294) (nx := stop_x_5) (dH stop_P 546 226 [0xdcfe6a222f3a008a4e016aa2fe8a8a1515a2fed3a3a70e05e106a6a5a217f708a5a78a3a6a226fb4feb4fedb3feb3fe5ffe5ffe70e09fe0e4ffe56fe56fe4e03a202f406a1e06a113e61e23a3a226a6a0e3a46a2dfe2dfe3a3a335d334beeb201f1c4f021ff1e321ef164f1e0441e01e4005eeb2200221e08a6a03a6a224f112f112fd111f111f45fe45fe40edc0e8cfe43fe43fe991e684fe3adbfe09fe45fedc6a33a7477dcfe222f2e9dcdc001e91e090e6ecec223e01e91e51e9001e900dcfedcdd003e6045fedc08a33a0ec1e0441e01e42e00e7dbfe8a220f5a4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1623 [0x5c2015475865c20147585c2013847e823015f1e7623014f1e720839a384614d08305462083091e465862080c1d479c6230c1d479c23e9e1384769fd2301479fd23013847620830c1d4723553f0544a723463f0154a7231c054a628a0154a67a30154a658623014a76afd230147afd23013847208309a54a7596208304a7586208014a79c623014a79c2301384a7082f230156482f231546e2d2364d01476208301e1e720830138e1e759a92303847a923026d547a92309a547a928a01547772f23015473ba923014722da9201547230d63f1547596a923047ac6a923047f86a923047f8a92303847a923006d54758a920d8547586a92014758a9201384758f8a920547a92010a5b87a920d854b87e8a92015b876a92014b87a9201384b87f8a92054b8723010a5c8d7e823015c8d7623014c8d72301384c8d7a9672f2301476a9e2d30147a9e2d3013847eed20801547682364d01472b03f301547fb2f2301547668351d014768351d0138479ed301546eb2f208015472a03f0801547372f230154723074d544a758072f201547208c8e0154723c8e0154755d55e20154743e55d20154755d2313f01547c62f55d201547a9c0d2301572370d151b6bbea230147bb203d30147a9bb230147bb2351d01471ed232801479b230151b724d230592d62a2323d01474865c30147485c30138470cd62301470cd230138476d3e230147,0x9ad338d01547b1d38d01546676e23014762f7e30147614e28a01476b9d28a0147628a28d01476b1d28a01476b9d2301476e9d7a30147673e7a3014767a338d01476b1d7a301476e9d230147616e2301476297e3014762e2f23014762713f301476882f240d0147693e240d01476240d09e01476c6d240d0147693e230147634e20d301476562f20d30147620d339e01476c6d20d30147634e2301472a203d301477cd62301477cd2301384723d53f154663ed2301473ed23013847c4d05d230147c4d6ea3014758656e23047aa05d23014723363f0154723063f01547aa603d30147b6e3015466cd230138476cd6230147628a01b866240d01b862aba2f230147230a73f1547287e0154b87664e2301476a6e23014723015da3f6cde5c2015475c28a015473b5c23014722d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 294) (nx := stop_x_5) (dH stop_P 552 209 [0x77236f1e3a4e73a70210f0de3fed081fe180073fe0d236fd0184f1800a1fe0de2fed0c4fe1800dafe0d232fd0182f18000e40e01e1fe1515e1fed5a5a4005e108a113e91e25a5a2217fe17fe5a5a78e4b230f7e3216f85fee0fe164f3e07702e71e05e31e208c3e0772e041e01e70d708c8c0e090e0fe0d4e089fe0e022efb4feb4fedb3feb3fe5ffe5ffe09fe09fe4ffe4ffe56fe56fe670dffedefe99dcdffe0efedefedd94771e0422bfd0dd0440e00e4040442e00e78a8a5a5a335d33]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 163 [0x244d0159ce6a3e244d01547244dc43f0154714d30156ce644e14d30154714d3e43f01547cc2f28a01547172f28a0154728ae8e05462bad28d01547b1d28d01546dc2f7a301547492f7a3015477a319e0546]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 294) (nx := stop_x_5) (dH stop_P 570 46 [0x4e0423bf4d400e40e071e023af77d00e75a5a0239f3a1e4044e3fe1e3a4e43a43a3a0237f3a1e7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1214 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1614 [0x301540869235a0154086692301476692301540869230138476923290154086923c8054758692015476920154b87692083054748693015476930154a87691823054769280154672e23015472301548bd7694ad230154086923016d154086697230140869728015474ad723015408723016d154085968230547e86823015408ba682301540868230154990868235a015408668230147f86823054758682015476820154b8748683015476830154a876828015460ad6823015408fbd230154723015447d76823015447d0800d68230154086823084d15408b968201547a9683015476687230140868720154b80868730154a808687280154710d6823015408682301541908696823054700d723015408723084d15408b97201547a973015471abc23154789bc231547f7d230146e7d2305466bc72301408bc72801547bc68230154087f7d2301477e7d230547230fc5462ab3015479b2301547a0d672301408a0d720154b808a0d730154a808a0d72801547a0d2301541908a0dbc231547a0dbc230154087230fc54772ab0154779b3015472c9361d1547f92361d15476723061d1408728061d15476823061d154082301546d6f1d2301463c23015472c230154767c723014087c720154b8087c730154a8087c728015477c23015419087c2361d15477c23061d154082ad723015772301546d7f1d72301473c72015472c7301547,0x230194d46aa230194d4723061e1547aa2348d015408aa2302bd154082fa301547aa2fa01547ea2301547aaea301547aa672301408aa72801547aa10d2301577230194d4772348d01540872302bd1540872fa015477ea301547a3d2301519723010a519723071e1547230d815419086dd230154190823e0e01541908e8230151972301519997623014197623015419082301384197232901541908f8230154190823c8015419085823015197250d30151971a23015419082c9301541908482301519730d23015197892301541908f923015419086dd723015408723e0e015408e8723015190867230141908587201519748730151977280154197aa230151976d6d72301408d6d72801547d6d23015197d3d7201547b3d7301547aa23015476923010a5408e8692]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1214) (nx := stop_x_6) (dH stop_P 278 2128 [0x4151f4d9a0e4d4ea4baba99220e61e90d7a3e2d226ffe440e7220e7ad0eeaddd044d7a44033dd0110e40e64dd40e63e70e61a1a1e60eba0e94dd40e93e40e91a1a1e90e9a3e01e40e247e20e0713ee01e205ee119ee81e203ee0b9fefefe0147f01fe148fed7a4e21e7a14affdfe0e2d3e2149f7a7aaaaa0e7a146f420e0bfe2444e2d148f08fe4ea33e2d22cccc2e200d01105e7ad7a3e2d3e22e7a42444e70dee15e35e19e347d41e11e33e1be33e7b1e13e3441e16e33e0c0e4fffefefe192fe01fe61fe91fe02bdfbfe60c0c2bdb8fe97b7bd0c1fd2b2b0e4fdfe0e42b43a2240c1f3a3a4fafe440bfe0bfe0e422d2b0e4044138f6f9fef7fe1e20e40e779fe24d7ad1cb43137f0f2fedd4d7d44d4714d11cbcb2e4d11440e7dd2277b447b7b77d11e4110e42efbdd40c2240e1a77d11e4112e40e2b2e47a7a0e4222e77a7a720e7130f01f4fe1e22e7a664d7a448e212ff1e2f3fe2e2d011ee89e09e51e213ee047d405ee10fee06fe0fee07fe6efe0f4fe90fe8ffe119f59fe17a7b0dca211df7afb7b0dca211cf7a2bd78fed7b7b44b6fe78fe2e4f3fe2d7b460fe3a4411ef244b5fe78fe40eaa3e422d7b0e40407d1ca211af7a1e4d2440e7d7ad1217add0b44d471552e4011440e77ecadd3e2d4e2552e404201e24d7d44d4704d2e4011440e72e48fe1dd72b4402e72240e1a441e2bdd4fb4402e42240e1a771efb,0x9d21c1c7e20e9200e2d7a2e20e70e1cd442e7221e3226eea7a22d5e0bfed22ddd7ad7ad1e0bfed42d01ee1c0e22e7a9a57fe419df219bf23e1cd7a642e21e7a0e40118e2525221213e61220dd6dde27a4dd7aea0e41ea47a42427d5afe02219af01fe52fe17fe2dfe0d7a0bfe45e20e7a1e457fe4224242e21e7a0e4199f2197f4e27ad22d5efe5efe22047a7a7b7b7d35afe21002298fed3e27efe0e24400440e722d22d2204496fe80fe7dfe016df014ea4ba79a40d06d08fe4ea101022699011002d08fe4ea4ba79ac2fe0114d0d01fe97fe01fec5fe81fe95fe7ffe09fedc93fedc09fe072febffe001fe52fe0016af0e1167f004fe165f12febefe01fed08fe08fe5151dd4c4fe763fe44c1fe4701e40e722d4ea0e40440e64dd41e62e400990e69a9a1e60440e6d0e6dd6ddd66baba2e6d0022002e97dd71e92e700660e9baba1e90770e9d0e9dd9ddd999a9a2e9d002200661e0efe6d1e0bfe3e0efed66dd2e0efed2e0bfe6d01ee9a171f6641e0efe1c57fe4169f4166f49ad9a447d0e4246799dd221120e51e40020e15e252212d3e61220d2ddce20e61e9044d4d6ffe44d08fe4ea12ead4d0440e64dd40e61e71e63eba0e94dd40e91e41e93e9a71fe52fe01fe09fedcbbfe62fe150f14ef09ad229d99ad226d6220efe0efed0efe40bfed0e9a70fe6641e0efe57fe2e414af412ff49a43a2240efe3a3a0e4bafe,0xe202cad6d2d1e21ca2d7a001e3f2e0bd2e0b22d40ecad70eca2200e2dcaca0e201e2f1dcf5e285fe2c01a1f0d1010dd06a06ad6fed5fe08a08a86fed4fe5151dd7a7a5151dd7a52212ca7a4e0b07a7ad7a7a17a7a00bd7a64fede7acb220ca2d040221433220ca2d7ad7a4e94220eca0e7a22d3e2d1e7a1e0b2e20220e4f7fe2041220ca2d7ad7a4e67220eca0e7a22d3e2d1e7a1e0b2e20220e7f9fe2071220ca2d7a1cef224ea40c0c7b7b2212d7a4fbfb21cdf221120caca1ccf040e76a8a1d0f8a6a1cffd3fe085fe1c3fd1e7a0e4245e2d1e7a0e7277e23e7a1e6d22dd2d7a7ad221a0e2d9e2662b6fe22d7a0ecad7a1e2d1e21c5f01c3f84fe9cfe2cd5e3a0e4222e3a2e42424d1e2d7ad21e0b2e2d1e0b2e4002e21a1a1e20ecad1e0b2e4002e21a1a1e20eca07ee2c7a47a7a721aaf2112d0cdfe1aff1a9f4ea427220d0d7a42721a8f02d001fe9bfecefe1b5f01fe9afecbfe1aef01fe5bfe17fe2dfe1a7f2dfe17fe01a1f1a0f008fe52fe01106a0e05fe8a0e02fed01fe7a7a51517acafe15514ea21512e7a01fe36fecffe1b7f2e7a1b0f4e7ac9fe7a7a07a19ff2e7a08fe7a007a0e17e7a01fe82fe0cbcb0dd44ea44ccfe47799fe1e71a3f47719ef14411441144dd642e20e403e21c1c3e21e7ad2d7a6d29c9c7e20e6200e2d7a0e24d0e40e20e9c772e21e32e23e9cdd972e20e703e29c9c3e21e7ad2d7a,0x3ee101ee0a5e19e31e21fffd1c7f222c2c2e4200f112e24e6550e4dd644663e44e7d2cd5221d2cd2fe1cb022d3a1e95e3a2e91105e2d3a3e601e2d5a1e67e5a2e61103e2d5a5e9022dafe1f7f85fe88fe87fe01f2fdd0c8f2e22e4241e21f5f0c8f20eaa3e41f3f2d9fe2d1e2d4e7a11220e11e21c2f221f2fd3e2d2210e21c7f0e20e2c2e421141e2d7ad400411d7ad1d2fe0110e4d4e3a1a2e22e401e2d3e5a1a1a2e24e40221e7a001dff5e0b0e7a220b1e22e7a1e0b1edf001def0b0bd5e7a0e642e6550e41e4f1ddf461661e42e751d045221]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1623 [0xd672301408672301436d08b0d672301408672352d01408ac67230140867200e3014080dd672301408673fd2301408dcd67230140863ad72301408bcd672301408677ad2301408ccd672301408f86723014086723c8014082a7230147586720147587243d0154085872070d15408587ea0154758703d015475867230140872343d015408723070d15408e872015b8772015b8997672014b87f8720154b80872c80154b808ced720154767250d3014086720830140871d723015408723011d154081a672301408672c9301408c0d72301577230151b7bb723014748673014748587015474870154b87481a73015408487c93015408487353d0154084873060d15408487fa0154748723d015474867230140872353d015408723060d15408e873015a8773015a8997673014a87f8730154a80873c80154a8085870154a8770154a8b871a730154a8087c930154a808bed73015476730d230140867182301408a1d723015408723001d154088967230140858897201540889720154b80867f92301408587f920154087f920154b808d0d72301577230150b7cb72301475972801547728031d1547e872801547ba7280154772801549977285a0154767280146f872801547728c801547e97015464b701546610d723014085810d7201574810d73015710d728015475ad723054745e72301540872307ae15408aa6230147230154197,0x23785a015408623780147623780154082378013847237829015408f8237805472378c8054756d2301547230154e1d703e231384623a8e13846230153b3f6162f23014659208280547e820828015408208285a0154086208280147f8208280547e9208015476808280154759183280547e818328015408183285a0154086183280147f8183280547e918301547180828054668182801547723f0d01540872309a15408b2e723015408723018be540876d720154766d730154792e230154723015be5477231c0547728a0154777a301547b1d23015478ad2301547bae87230150872301cc477235a01599083b723014722d720154712d7301547c2e23015472308ae1547596723014086723031d14086e872301408ba6723014086723014990867235a0140867230f5d140890]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1214) (nx := stop_x_6) (dH stop_P 517 2366 [0x52e701101e2dd76a770e6a071d2f2e701106a0e72c2c51511e6239f0cef643e27efe42e20cef3a3a0e4d2d6e21e62e3a0e4e3fe3a3a663e3ad661a663e43a3a42e4fe3a3a237f0e3a9b4e3a1ccf1a9f7dfe3a21bf3e3ad43a0e0bfe3a3a22d3a3a2e9bd43a3ad23a3af0fef0fe2d22236ff0fe3e61e2df0fe20eaa3e63a8e21eb2fe1e63a3a0e223cf235fb2fe3e21b6e20e6222e3ade2fe0e3ad3a3aaaaa0e3a466425e3ad3a3a1a0e3a1a8fc2fe2423a3a21af2efed2efedddddddfe2efe2efe228f6a225fbe6aa0fedafed3fe1c5f1a7f19af2efe2efe93fe71feb9fefffe130f6efe6a219f6addddd2efe2efed0eaa1e6addddd0caf0bfe0bfe44dbfe3c3c0e4c1fe443c43a2240caf3a3a0e4660e3c3e40bfe0c9f0c9fd0c9f40e0bfe3a224d0c9f40eaa1e466220f4e00fe1a3f5e400fe41e3a2e63a3ad3a223add3ad3add66d20cf221c9f0e23a3ad1a2f266c0febcfe2141f2b7fe1a1a1e3a2e63a23a221caf220bf227a22dd224d7a7a4d22ddd7ad7ad4dd41e20e7a2e414bf242129f421caf2d22e7a42d2d2d20e1a20ffa1fea0fe1f7f020af01fe6a8a8a6a64fed7abe2d7abe20e3a2d3ad8e270fe223e3a209f420e0bfe22208f2206f2d221a1a2e2d7a3e2d3e22e7a11444e77ad224d5efe5efe2207ad0110222c2c64fe85fe203f0072fe011074fe9ffe65fe73fe111fff0e5d124e0b1e61220ca264feae7a,0xe26600228a10fedd6a1e8a262f254f8a268f001b5f81fe008a8add7a7a883cc4fe00ca2d7a00feccfe000e3a2d3a2e2161f1e24e4a10fe8a9cfe6a0d5fe02c6a08a14ef6a9afe0e05fe0e01fe983fe0d7a442204920048a0191fe6a06a6a1266f265f8a59fe6a0101107ad0b41edb0e0b2e40110e45a5a7ecadd0e21e41e26b6b4e2552e401101e248a260f251f41e8a041d6f2e40110e48a8a2c2c5151a3fe262f0a1fe1cff0cbfe95fe006a6a0b0b886a6a25df0e8a25cf00e8a0d0e0b1e6000e21a1a2e24a4a0e24a4a0e20e0b66ca2d0b1e21e60024a4a3e20eca0e04a4a2dca2d0b0e04a2d0d0b1e3a279b3a3ad0e3a1e71e24a1e2d1e3a2e7222e3a2e73a23a4e20e6a086fe88fe8a08a8a2cd0b0b3a3a4209b73a3a9dfe200425af0b5a0e9b0e5a1aff80fe000e9b2e0b22eca220cff0cffcaca22259f0cff21b1b3e29900226a0ffedd8a1e6a255f254f6a250f001aef7ffe006a6add7a7a883c63fe00ca2d7a00fe99fe0020e0b66ca2d0b1e21e60021a1a3e20eca24a4a2e21e0b2d7a5e266004a0d0e7b4ad2ca2d7a0e00e5a2d7a2e2bdfe1e24e1a6a84fe8a0ffe0d4fe02c8a06a150f8a5bfe0e02fe0e01fe61abf0d7a442207620046a0161fe8a08a8a10e01a1a2d1a0d0e0c6a24af249f119f8a0101107aca2247f0b0e01a2d01ad2ca2246f7a0e0d0b770e9b0e0b2e701103a0e77ecadd2e21e70e21b4e25,0x20ecad8feca41e0b2e40110e42eca5a5a28ff3e0b770e4a70eca9efeca71e0b2e701103a0e72eca28ef2e0b44e5fe472eca40e140e53e4011440e728df7a3e223ff3e22e7a004011022002e22ecae4fe01296f2c2c3e223df4e2551200192f01101e2d2223cf221eca3a5a23bf5a3a1ecad0fe00c7fe01103a3a5a5a6a2e0b28cf1e0b0e4005a5a2240e1a0e40eca28bf1e0b0e7003a3a2270e4a0e70eca28af5e0b2e4011440e73e0b2e7a004ca2289f7a12205e2239f098fe01a1f072fed8ad6ae3fe0dd026df25af237f01e3fd01fed8ad6ad0d0236f10100b26cf259f235f011001e2fd8ad6ae2fe0dd066fed8ad6a233f0dd11526bf258f232f01e1f0b8181e1fe155126af257f230f0d7fe15d01fea7fed8ad6ad0d0e0fe1bbf5533522ef0c6fe0d1f5151dd8a278f6a6a115158a157a272f6a56a6a16add279f8a8a115156a157a273f8a58a8a1dffedddd1277f5defed15efe522bf01fed15275f22af1dd01fe7add5ddfe097fe0101228f9bfe0033036fe4269f7256f44a2fe47041daf2e4011440e72c2c5151a3fe255f020ff1d0f0cefec5fe008a8a0b0b888a8a270f0e6a26ff00e6a0d0b1e5a24db5a5ad0e5a1e41e21a1e2d1e5a2e4222e5a2e45a25a4e20e8a0d6fe87fe6a06a6a2cd0b0b5a5a420db45a5a1d8f200426df0b3a0edb0e3acdfe96fe000edb2e0b22eca220d0f0d0fcaca2226cf0d0f26b6b3,0x107efa7eaa6a46640cbcb0dd0442e03a224d3a3a460e45ebc2e7dd3a224dd40eaa446442b9f144111e44e03fe2e722dd643e21550e40118e2525221212d1e61a3e61220d2dd6dde27e103eefa01eeaa05ee116ee8be08e56eaa13ee8be06e56e1b07ee0de6a07ee12b4f0d8f22001e91e27efe40e20d8f22d024e7db002a0f7dfe76d4a7976dfa7600d4a29ffc2fed0cfe2b2f0cfe2b0f8a000e8a000e8a02fe0cfe0cfe29ef0cfe2e09fe93fe2adf09fe0cfedfafa55d0d7f2aefbc0077bc740e7c1fe77220d7f7660bc4e70e6dddd2e91e629df1e6c0fe90e601e600e966990d6f0d6fd0d6f47e90efe0efe40e9494999c44d90e42a7f0d5f2200223e67efe20e60d5f22d024e49b002a0f7dfe46d1a4946daa4600d1a29ffc2fed0cfe2a5f0cfe2a3f6a000e6a00dcdc29ef0cfe0edc0e6a05fedcdc93fedc29cf0cfedaaaa55d0d4f2a1f3c0070e43c0e4c1fe44220d4f46603c4e40e6dddd2e929df993e6c0fe90e601e600e9661e53fed66dd2e53fe6d9e9a09a2e949494949a8b92e646464649aab61e4660d2f0d2fd0d2f47e60efe0efe40e6464661c44d60e4dd7a245f0e24204d2427244f0c8fe2004226d7a12206011022295f0b3e600e70e61a1a1e60eca22294f0b3e900e40e94a4a1e90eca22293f5e0b2e4011440e64e0b2e4292f7a12205e2291f2e0b44242f475e0b0113e40e7290f0e0bdbdbcaca441a4,0xdaa4663a3a4600cfed0cfed2c6f0cfe0cfe2c3f02bff2bbf06a6a01105e8a5e6ad0cfe0cfedaaaa51510cfeaaaadaa155146644661aaaa3ad0d9f3a2eaa6a2c5f0d9f0d9f2c2f02bef2baf03eaa01]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1699 [0x7232901543908f8230154390823c801543908482301539730d2301539786e230154390809301543971830154397892301543908f92301543908236b010a540859236b0547236b0d8547e8236b015408236b5a0154086236b01476236b015408236b013847236b29015408f8236b05475cd230154723015442e75826b0154718236b0547472f230146892358e1547f923f0e15472328f0d015408232809a1540839d230154723281c054723281c0154082342d0154728a28015477a32801547bae8232801508232801cc4723285a01599083b2328014769d2328015408c2d230154759623280140862328031d14086e8232801408ba6232801408623280149908623285a01408623280f5d140890d62328014086232801436d08b0d62328014086232852d01408ac6232801408f86232801408592328c80540862328c8014082a232801472a2328c801408f82328c805408e9230d815408e96230147e9623015408e923013847e92329015408e9f823015408e923c8015408230dae1547a3d23780547237800a547e823780547ba23780547237805499723785a054762378046623780547237803846237829054723e2378054756d237805472378054e1d72349e7805479dd23780547230bd78054777d2378054759d23780547237803bd54723d5d7805472378010a540859237805472378031d54723780d8547e82378015408,0x90d69823014086982301436d08b0d69823014086982352d01408ac69823014086983fd2301408dcd6982301408f8698230140869823c8014082a98230147586982014758f898201540858982c80154085883e201547486982301408982353d0154089823060d15408982fa0154769830d230140898d3d201547e898093015408980935a01540869809301475898090154759981830547e898183015408981835a0154086981830147f8981830547589818015479875d18301540898a1d18301540898183001d1540898b9180154769818230140898a1d230154089823001d1540898b92015478969823014085889982015408982ab01547698f923014085898f9201540898d0d23015798230150b798cb230147983c201547a3d2301539723010a5397230eae154757d23015397230153980d7230d81543908e823015397230153999762301439762301543908230138439]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1214) (nx := stop_x_6) (dH stop_P 718 2211 [0x3a6a2e5a2aff2e3a2a2f3a3adcfe5a5e3a002bef01101e5a1e3a6a222f0cbcb02aef2a1fdbfe1001d3a220f0443306e3a0e4d3a3a661e42e73a3a0e23a303f3a1e94e3a23a1e66e25e3a316f3a302f3a3add3a3a2f4f3a2eaf6463e5a4e3a2315f3a3a30ff3a3a2f1f5a5a5e3a22d43a3ad63a3ad5a5a2edbd3a3a2e9b2d2d2230ef301f22dd20eaa223a1e68e23a22d3a3a0e2311f30df300f2e6ae22e3ad30cf0e3ad3a3aaaaa0e3a0e6461e5a2e3adddd2fef2fbf2f0f2eef2e6f2e1f2dcf2daf9e8ade6adddd0eaadddd1e8a1e6aaadaad2eaa2fff2edfaaaa2e9f1e8a1e6a3a223aaa2fff3a3a46641e8a1e6a2eaa3a3add3aaa6aaa3a2faf2eff3a3eaa2e5f2e0f2dbf2d9f01eefa05eeaa2fff0eaa3a223a6a6ad3a3a64641efa1eaa0e3a6d3a2e66e3ad6d0e65c994a4a995c5c661a1a0e6dd2e643e2d3a3a2d2d448e2aa23a22d2d2dd22dd2dd4e62d8fde2d3a1e63e3a6463e42e7daaaa1e62d7f333e644d6d3e92e6aaddaa40eaa2e4f43a22466d4d5e44e7dd0e6d2dff4e6dd60eaa6643e92e6ddd0e41e33a224d3a3a463e42e72e63a3addd441e62d6f44a1e95c1e91a1e65c1e6dd4dd0e4d4d3a44d244dd40eaa4463e42e73a2cef6463a3a2bdf5114602ccf2c7f0e60e03e2d3a3a2d2d0e40e1a7e23e3ae7fe3a3a6644e61a3e42e7aad3a224662c8faa454fe54fe447eaa03e44e702bcf4664466444a71a,0x9009e6dd221e30e6779a9a3e71eba22d44d0e8b2e40e713ee01e8a05ee11e03e2003e71e211dd3a02d0f100d20245f3ad02cff200d102b8f2d2abf2d244f2232bf3a3e6243f47e3a01e63a3a111e92e632af7e3a1104003a3a31af43a1e7441e3a242f4740044002e72e4329f3a08e3a003a3a31af43a222edb2b7f1e5a05a5a0e3a2aaf1e3a01e3a241f5a3a328f7e3a003a3a318f43a3a1105a5a775a5a441e3ae5fe47327f7e3a003a3a317f73a3a1101e73a3a441e3ae5fe470315fe4fe3a3a32cfaaaa2e2551200e6314f0e61101e93e623df22d0311f2223cf2e3a003a3a310f2cdf3a3a1105a2b6f5a5a3a2a9f1e3a23bf5a3a6a2e3a077440224326f5a5a2b5f3a2a8f3a3a23af5a7e3a00401221e5a1e3a02ccf2b4f2a7f239f06a6a2bff0e7fe0d6a0e3fe39fe39fe030ff10237fd0cfed6a6a0d8ad6a030ef236f16a6a03a011044fe44fe030df235f030cf100d6a0e2fe69fe030bf0d6a0233f514efe4efe030af232f3a86a6a11550a0a309fe1fe41fe41fe0308f230f51d0cfeaafed6a6a0d8ad6a02caf5335e0fe02c9f2b3f2a6f22ef54fe56a6a102c6f2b2f2a5fddfe06a6a13443a0402c3f0330228f0d9f031efd02e0cfee6fe4d01101e72e47a2fe47aaaa515104433443a3442012b1f2a4f226f1515510e8a2b0f0e6a2a3f6a6a225f8a6a1eaa31df002bff01101e8a0e6a115513a224f155115512e,0x8f374f8a0101107a5a2376f5a0e01a25ad5a779b9b8e5a2e701100e9b2e5add1e95e21552e70112e2dd776a0e7fafa07349f2e701106a0e71551dd221e700e7d71e5a00360f5a5a2e65efa1e65a1e24e5a36bf660035ff5a5ad3e7a77355f351f5a5a3e64a4a3e5a0e4367f5a5a663e42e744366f5a662e5a1e6d64a4a99d1e624a4a1e2d2d3e6d2365f35ef635cf7e2350f60e251d5225a5a234ff00364f5a1e9b354f34ef5e5ad65a25a5a1edbd70e5a04a4a0e2d665a5a0e20363f35df4e22e98a8a033df0ddd1010dd3e8a02c065fe35af356f353f34df8a8a5151dd5a5a5151dd5a5a22127e5a33cf05a5ad0e5a015a5ad5a8a5e5a0e0b5a359f0e5a352f34cf0e5a225a5a28a34bf0225a5a2d3225a5a2d5add4e672201e2d1e6d3e2d5a2e21e72e20e0b0e70e2d1e600d2dd0e23e60e20e6d3e6d0e6d00d6ddd4e93e6990220e7d2071225a5a2d5a346f499490fa44a344f341f0e90e07e2d22d00e4a2e2fad1e9342ffa489fe45efa0441efa4e7db49499444a79adfa49949444ad02fe340f02fe033df33bf08a8a0110339f1e8a1e02fe337f02fe02fe01fe01fe09fe09fe02fedfafa515102fedfa1551944991fafad0e0f0efa8a33ff0e0f033cf33af03efa0110338f8efa0e0f336f012fe36fe36fe4ffefa8a499cbcb0dd01e4bcbc2e722d49443ebc7744dd1e21550e40118e252213e61220dd7e20e64dd42e,0x8bfe0362f5a818115514bfe0361fd02feadfed8ad6a8a0d05335388f343f089fe51516addd8a511515157ad8a8a151387f340f0010103300e0f39afd0e40e70735bf2e701100cfe0e7fafa515138ff386f00339f8a0010fe8a5a5a888a8a6a6a8a399f4400d5a00d3a3e6002e62e2035af0ffe395f8a8a2c08ad7a02d070357fd002d1e3a771e92e2394f8a0356f08a65fe0d5a7e602e28afe354f49422d2dd7a422d38ff2dfe02fe6a0e2dfe353f1e00e6a2dfe7a7a55d0e8f4404e2389f0e7f221e41e201e23e8b0e7f22d24e745fe34ef049494d7dd1afe49499d0d02fe387f02fe386f0edc6a6adc382f0edc34dfdc0e02fe01edc2e02fed1afe1afe55d0e4f443fe0e41e734bf004771e8b220e4f494e4077220e3f0e3fd0e3f42e6990994e6994664249667d46d1afe490e0294d70660e2f0e2fd0e2f43e641e63eba29bf476a6a37ef8a337f01fe01fe0e02fed7a7702d07334f0d0020e67dd73e673e61e49a670137cf8a8a1010e025add22447b741e734af10e711d0e76a379f37]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1695 [0xb3d88301547e879882015408798825a015408679882014759882080547e888208015408882085a0154086882080147f888208054745d8820801540871d8820801540888208011d15408a988080154768820830140871d88230154088823011d15408a9883015471a6882301408889b3015476882c9301408c0d8823015788230151b7bb882301472c88301547486883014748f888301540848883c80154084879880154748880801547481a8830154084888c930154084824e301547a3d2301549723010a5497230fae154757d23015497230154980d7230d81544908e8230154972301549997623014497623015449082301384497232901544908f8230154490823c8015449085823015497250d30154972f6d301544908792015449720801544971a23015449082c930154490825b3010a54085925b3054725b30d8547e825b301540825b35a015408625b30147625b301540825b301384725b329015408f825b3054725b08305473cd230154723015422e7485b3015471a2e6e31547792f2301462c934ae15479823f0d015408982309a1540876d9820154723013be54798231c05479828a01547987a301547c9d2301547bae8982301508982301cc4798235a01599083b9823014722d9820154723058d154759698230140869823031d14086e8982301408ba6982301408698230149908698235a01408698230f5d1408,0x8ed230146592f230154763c230147793c2015473c20801547483c301547483c230154083c30154a87dbd23015472301541ce73c2301541ce082703f301547092f23015473c9b230154083cd0d2301573c230150b73ccb230147d0d23fad015723fad0150b7cb23fad014789230150b7893c23015408f92ab30154088823f0d015408882309a1540866d8830154723014be54788231c05478828a01547887a301547f9d2301547bae8882301508882301cc4788235a01599083b8823014712d8830154723068d154759688230140868823031d14086e8882301408ba6882301408688230149908688235a01408688230f5d140890d68823014086882301436d08b0d68823014086882352d01408ac6882301408688200e3014080dd6882301408f8688230140868823c8014082a88230147586882301408882343d0154088823070d1540888ea301547688250d301408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1214) (nx := stop_x_6) (dH stop_P 932 1897 [0xa3a2d3add4e942201e2d1e4d3e2d3a2e21e42e20e0b0e40e2d1e600d2dd0e23e90e20e6d3e6d0e6d00d6ddd4e95e60220e4d2041223a3a2d3a3c8f466460aa71a3c6f3c3f0e60e07e2d22d0e21a1a1e6aad1e63c4faa48dfe0e45eaa04477aa0e70eaa9b464ba466771adaa46646771ad05fe3c2f05fe05fe3bff03bbf3b9f06a6a011004fe0e01fe3b7f0e6a0edc1e05fedaaaa515105fedaa1551644661aaaad0eff0eaa6a3c1f0effaaaa0eff3bef03baf3b8f03eaa011004fe0e36fe3b6f2eaa8cfe2eaa6a466cbcb0dd01e4773c40e3c22d461e43e3cdd4baba422d44d44221e34eab0e79a9a0eba4e744dd1e21550e40118e252213e61220dd7e20e67dd70e91e6007e900111e01e207ee0de6a05ee12e4cbcb0e422dd5a02d07d2d38ef27347f0d000e23adf5a3e60770e91e3a5e5a5e63acf5a5a661e5a2e71e43abf0e5a0e477e5a0111e75a5a0e73aaf2e5a0e427e5a40040110e5a443a9f0e5a770e472e5a369f3e5a2e70115a5a0e7000e73a8f0e5a0edb392f38cf5a3a7e5a4004011002e5a445a0e05a5a013afffafa1e94e211552e90112e2d203aef5a5a391f38bf5a3a3e5a345f005a0110e5aca5a6a2e5a3a7f5a4400440040e5a1e3a7e5a4005a5ad3a6f5a2212e5a390f38af0eca0e5a389f344f0033df08ad8a08ad046fe0364fd02fed8ad6a8a0d010105a55fe01100363fd8a08ad076fed8a08ad0,0xe17fe8a7a7a5540ef0f7f440e92e20220e02e20f7f22d443e25ffe3d0f0464d766dd1bfe46766d0d05fe40cf05fe8a8a3f6f0e09fe408f1e09fe3cff09fe0e05fe009fe09fe0e00e09fe05fed1bfe1bfe55d0f4f0e756fe770e43cdf0441eabbcbc220f4f464e700e41e942766d499d1bfe4600264d40990f3f0f3fd0f3f43e91e44e92acf478a8a404f6a3bff01fe01fe0e05fed3a0e40d043bcf0d0020e94dd43e92e43e9baba901402f6a6a101dd440c4222b2b0e43ccf10e41144d43fff3fef8a3fbf6a0101107ad3a0e43e3a2e401144ae3add447e21552e40112e2443f5fd8a8a44043cbf2e40110e48a8aaaaa5151dd4400e4220e4d3f7f3f6f003b7f6a000ffe6a3a3a886a6a8a8a6a3f4f7700d3a00d0f2f0666e20f1f0f1fd0f1f72e9660664e9660e023a3a2d3a0e04a23ad3a3e6002e92e21e3a003e2f3a1e97eaa1e63a1e24e3a3edf66003e1f3a3ad00443d7f3d3f3e3a3e61a1a3e3a0e43e9f3a3a661e44e7443e8f3a662e3a1e6dd2e91a1a6621a1a1e2d2d3e6d23e7f3e0f63def3e23d2f64e251d5223a3a23d1f003e6f3a003d6f3d0f7e3ad63a22d41e3a1e9b01a1a0e2d663a3a0e203e5f3dff0e26e66a6a03bbf0ddd1010dd02c074fe3dcf3d8f3d5f3cff5e6a5151dd3a3a5151dd3a3a22127e3a3baf03a3ad0e3a013a3ad3a6a0e0b3a3dbf0e3a3d4f3cef8e3a223a3a26a3cdf0223a3a2d3223,0x70047e066be02b2b3a3a2b773a3a13a12b4e82b2b1e0117e0221e01e21e84e05e23e8ae02e22e03e2020e04e5443e00e50e47e03e73e0771e00e50e42e04e70e423e0773e09e50e73a3a1be03e5771e09e50e72213e0771e59e00e76a6a109ee53a5a5a0e77e07e801ee03e203ee06a16a0e75e54e00e71b71e04e50e1438f220e7140e0c2b2b771d1cb40efb7b7bdd3a02d04d413f242d3c9f0d000e242ff3a3e60440e61e5a5e3a5e642ef3a3a662e45e642df3a443a3a48e3a0113e40e3a42cf3a1e43a3a43e3a3ebf3e3a2e40110e40e01e3a42bf3a771e3a28e3a7007011070e3a42af3a417f411f3a3a0e9b5a8e3a4004011443a0e03a3a03e3a01431faaaa666e211552e60112e2d20430f415f410f3a3a5a4e3a3c7f003a0110ca0e3a6a2e3a429f3a7700770070e3a1e5a7e3a4003a3ad428f3a2210414f40ff0eca4e3a40ef3c6f003bbf06ad6a06ad039fe03e6fd05fed8ad6a6a0d010103a44fe011003e5fd6a06ad077fed6a06ad04efe03e4f3a8181155141fe03e3fd05feb0fed8ad6a6a0d0533540df3c5f08dfe5151dd8ad6a511515157ad6a6a15140cf3c2f0010103300eff443f8fd4744043ddf2e40110e40cfe4aaaa415103dcf10fe419f6a6a2c06ad3a02d0403d9fd002d5a5a40e21e62e2418f6a03d8f06a74fe0d3a3e906e20f8f3d6f46722d2dd7a722d3f7f17fe17fe3d5f0e00e17fe05fe8a,0x13ee047d405ee11e87e0771e09e50e72233e0374f119fbe016a6a15e57e01e70770e404e5441e01e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1620 [0xd23154789b9230154082523f3015474823015dbe75923063d5474de230154723063d154b8087923063d5471823063d54786d208305472813f30154762ab301472ab3013847582ab015472ab0154b87792ab015472ab08015470de23015472301548ce72ab301548ce08e3e2301547277e301547482ab30154082c2ab30154088923923f05475923021e5475de2301547230a83f1547230b83f15472c13f3015472083021e547c72f230154762c5d301472c5d3013847582c5d015472c5d0154b87792c5d015472c5d08015471de23015472301541b3f7282f23015472913f30154723ec04c5472d13f3015472304c151b7382f2301547e5e23015478ddf92315477ed23015472803f3015472329e0154724f2f3015470b2f230154748f9360d154748f9fa301540848f9323d015408f92360d1547f92fa3015408f9180830547f918301d1547b9f9183015408f918333d015408f92301d1547b9f92301540885d3015466d0d2301679d0d230157d0d20830157d0d182301572301abe462323f301547623010b6dbd230150b7230150b5b3f779230150b720830150b71a230150b723021d150b7f8d230150b70930150b61830150b618230150b758230150b7230150bb8748230150b758cb230147cb23014b8779cb230147cb2083014748cb230147cb18230147cbd0d23016cb23010b65ed208305475ed18230547230154ce6,0x75d6823015408682301543a08a1d68230154086823001d1540868233d015471a2f23015472203f301547cb2f23015472388e01547d9180830547d2dd9183015408d968183015408230152ceb87582e0d301472e0d3014b87792e0d301472e0d0830147620c304620c3038465820c3054720c3054b8735d20c3054720cf6d305471a20c3054720c3021d547b62f20c3054785e20c30547480c305467920c3054720c08305476fb230147fb2301384758fb201547fb20154b8748fb301547dce2301547230154ba3f7bb2f230154785e2301547fcd23015478923c9e154723011e154758897920154088923015492d08f3e23015475889208015408892080154b808892301544a0823a23f015478923ec054789230151b7892353d1547892fa3015408892301543a0889a1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1214) (nx := stop_x_6) (dH stop_P 1082 1799 [0x5a24cf07e5aae00e5a222e11e0440f1e0221e11e23e80c4e00c24bf00d5e87e03e0c0efb000c0c3e01e5be03e73e003ee544af3e79e1be07e35e15e0ae54e2b1e0223a3a1e03a773a07d778e3a43ff0e03a3a2e73a243df3a3a226e0333e02e54e7441f4e00eba0e0d0e7dada7703e30e74e0330e07766077d00e71e6076e01ecb1e7443f643bf04fe46004d011ee19e09e3dddd03ee039fe379f39fe24af18ee10e00e5a0077e5a0e72e01e72e5a3e575e50e72e06e77e04e5771e0779b0e50e71e0d5a5a79e011ee19e09e31e29e09e55e215ee044fe378f44fe249f02ee5000e22e03e61e84e05e23e82e0440f27e01e23e05e6003e91e03e20e50e70e04e203e51e96e00e50e75e0441f5e71e0d0e1224e04e50e10072211e05e51e11e21e01e22e12e00e21e12e643ff04e20dee01e59e02e57e1b3e06e504ee05e5d6e01e51b1b2e0699705e571e01e50e1b4e069971e00e50e71e06220e7000e22e01e602e22e84e05e28e82e0d26e01e23e05e6000e22e0223e1b2e84e0d05e20043ef2e0376f247f2e143ef7e076a6a71e143efbe0d3e06a76a7375f246f7e11e07700772e00e72e02e71e33e075e00e72e06e75e30e6a2e06a70e10e6a5e0d7d73e12e0776a6a1e0776a0e00e71e0d7d79e303ee039fe739fe71bee115ee044fe744fe705ee59e02e72e52e44a4a1e73e04401e41e73e53e71e3c11ee89e09e51e2,0x140042e11efb458f3efb0c0cfb24df49945af25a5a225a5a2453f0451f233dfb0220ce32e7044904d0d64b4b44ef9d220e7450f273e32e95e34a771e34e94e73e08e4b2e70efb0e71e0d2e5222e04e50e14221004e3a0e74221e00e7452f001e83e62e03040d01e11e33e19e35e2113e6002200e211222e10e31e00e43e06e1447700221e36e16e243322402454f244ef334d1e40e01e7d1444e30e725e37700fe00fe2e30e4d144110e4110e4001e4b2e00e72e4b3e44a4a1e71e11e33e19e30e74402011333e17e337cf61fe6a06a0ae11e30e11e33e1de337bf7afe3a078fe78fe0e12e41e0fbfb10e44e17742e1447e144ff44ef00770033221e42efbd10e40e30e744e34d10e4116647e33e7113e60e12e40e15e24e13e65e13e27e6114044334d4402200e30e44e32e744e34d440044d2440e30e42e35e72774403a0440e720e4bfb30e75a223e32e70efb0e70e31e00e43e06e11e200221e36e16e25e11e63e1665e27e11e65e1667e2335e29e38e24e36622e3221445e30e9a2e724e30e62e9de31e9a11333e15e35e6ade11e33e19e39e7a0e12e4001e210e42e12e22e1445e11e6001e233221e01e210e4112e24e32210e4116624e36e9a111e60e10e53e40e15e24e11e64e14e7a5e61e38e21e7a0e40e37e24e36602200e30e42e34e71e04e32e07e2003e15e0de37e05e50e10e05e2003e17e0de32e00e5a5e0,0x660e424ba799220e60e95a4461abfd08fe4eadea776d0e64dd47e6770eba0e7d40e700e5a3e05e84e06e29e85e09e2001e23e03e22e528e06e200e55e01e5226e00e99e045df04e9a5e0333e01e31e66e090e0d903369069ad62ead28e82e7a3e03e60e24e05e66e13e27e02e21e06e14e7a0e00e20e02e7a2e020e08e7a3e026e022de35e9a09ee09e6a06ee513ee88e005eeaa000e20e05e66e86e62be82e7a1e0be632e7a4e80e36e52e20e35e80e37e582e7a0e0229e84e41e2b1e05e31e23e03e25e07e26e54e74e02e5440e02e9a1e06e54e705ee803ee01a1a5e81e22e65e07e24e52e46e1c7e01e54e02e53e43e06e9a2e00e6a9e03e6a5e5ae84e7a1e09e53e7a002e22e01e200e22e026e85e22e00e0c9e05e2002200221e84e05e23e89e03e7a0e01e2001e2004e21e7a0e40e06e200e53e021e02e9a1e00e50e42e02e715a5a459f5a24ef6e5a0041e12e5a2205e55e2007e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1698 [0x7d62f230154723f8e0154748591830547486183014748f8183054748180830547481a183015408481830d1d54748183060d1540848618230140859183054a87e8183015a87183015a89976183014a87f8183054a8718083054a871a1830154a8085975d182305775d182083054084875d18301570d2f18201547182143f015478c62301478c208305478c230d1d5478c230d9e15408250e3015478c61823014088c75d23015718230d1d547852f2301543a08e8230153a7230153a9976230143a7260e30154758230153a7250d30153a720830543a71a2301543a0848230153a730d230153a7591823053a7e818230153a08618230143a08f818230543a081820830543a08481830153a78c230153a726e230153a74ed18230547234d301465d2f2301547f8a1d1823547a1d1820830540818234d3014786d1830154a80886d2301543a0886da1d2315472083001d5472a13f301547f8182301d547182083001d54082fd2301d15473b2f1823015718230154ce78ed1823014759b9230547e8b923015408b9235a0154086b9230147f8b923054748b9301547b930154a87cbd2301547230154d8d7b92503f3015408b9230873f154086b9182301408b91820805476d2d182301408d2da1d23015408d2d23001d15408d2db92015471823043f01571823015d1e76182333d014081820833d0547668182301408681830154a808,0xdee23015472309ae15475961823047ac61823047f8618230479bd182305471823054c1e718257e3054718254d30547f3d18301547fed23015472e03f30154758618230140818ea30154736e230154766e23015471823083d547e81823015b80861823014b808f81823054b808e3d23015477fd2301547cdd18230547b3d18301547762f230154723053f01547e818208305408ba1820830540818208305499081820835a0540861820830475818208054718208054b8745d182083054089c1823054718230544a71820830544a0871d182083054081823011d547182083011d5408a91808305471808351d0547ca182080547182308d01471823ec054775e2301547217e30154796d182305479b18301547f5e230154726f2f3015471823031e54795d183015477a2f23015474e2f2301547182c9080547c0d1823015718230151b7bb18230147edd182305472c1830154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1214) (nx := stop_x_6) (dH stop_P 1124 2390 [0x20a2e6ecec1e2002e23e0a2e2491f0fef0e2771e6442e70fef22d3e200440e76a0d00490f0e8fe0e071e23e61e9440e6220fdf0fdfd0fdf70e91e6005e9dd22001e0a0e4ecec1e20044d63e0a660e72e0773e6441e72e35e202ee009ee39e06381f624ff1e1be8661e0be571140045e65e06648bf19fe044d0332e0d1e30e62e0384f634e61e0646af6463f3e3000fe00fe044452f2e01e748af037e4b4a321e391e3dada370e37661e11e33e19e32e67040e6771e66e7ba433077630e65e0d30e73e50e42e0440e50e40e02e4ae04e5444e6772e60e50e40e01e40e71e0440042e0440e00e40e02e47e3481fd3e20e00e403e6d22d00476f046ff0464bad660d0d04fe46d604d00d05fe47ff0e05fe47bf475fdc37efdc150f0472f46ef01e05fe011008fe165f1e05fedcdc05fe05fed04fe04fe5151dd479f473f474400e4000e422d460e40e6dddd4e600771e94e6d0e6dd6ddd6ba3e905e60096dd3e61552e40110e205e252212d3e61220d2dd3e25e6d04fe40e610044346bf382f469f165f06a0e0cfed0fbf0e6771e644642e602e42ebadc469f8a0467f337f01fe01fed7a7a06461f706334f462fdd673e63e745ef440a0a3e0440022e01e90e0a0e44e01e40e70e64dd46444e6773e65a5a40e6461e40e706a465f0edc04fe8a460fd0faf0e60e40e6770eba771e644662e729cf165f460f5bfe0302fe02fe0e6d2,0x1e73e54e71e00e53e01e400e4001e71eba6e0443e00e50e40e01e40e73e0be5d3e45e00e60e01e21eeb0e21a1a1e600e20e03e62e04b2f00490f06a6a0047bf95fe0a0a00e0a6a6a4aff2e0dcdc4e0a007700e7479f71eeb0e00e70e03c3c0043fe43fe3e7d101f660077d990eeb993e70e90770eba4e7077606d1e3ad3a3a662e72e3a0e96670e09b006a6a00493f4a4f2e00e24e023e60e05e21eeb1e20e03a6eec45fe45fe04aef003a3a00476f80fe9b8eec660e00a0a0e23eec3e02e93e600996a006a7e0dcdc04adf1e06a6a00475f7ffe3e0a00e0a76eeb43fe43fe1e0ebeb473f63fe0222eeb0e0ebeb1e3c77100f100f00d9d100f99a9a1e9003e91eeb1e01e60d6ebebd60e0775e60e0a0e04e6477664ba420e4c0a0a2e07be61e0a0e01e62e04e0a0e42e06e43e0a3e01eba0e62e0995e0a221e01eba0e04aaf0e01e0ae8fe0e9fe1e04a6f8a8a72fe3e0add0e20e41e01e21e32e24a4a1e7d3a2200222e0d0e0ec022dd6e95512e91105e20e8fe4a4f1e04e0a0e40040e648df661e3ad3a3a665e3a772e64e3b0e20ececd4e05a5a0499f1e0d0e0ad3e0d40e0d70e0220e04eec2e05e23e0e8feae08a472f8a49ef49cf00498f1e0493f0e02e0a000e0add4e25512e91105e2dd3e2496f441e0224a1e20a0e4ecec3e2002e23e0a220e01e2332d33d2dd1e2d1e2003e91e20022d220e4d2d0fdf223e6002201e,0xe00e94e01e20e02e21e0a0e40e04e2005e0a4e04e43e04c2f4bdf4aef2a0f499f3a4ba4d79a4d66d19fe00ebeb004b4b001e6003e9d19fe4ba4d79a29ff4d3a4c3f4c1f004c0f4bcf1e34b2f4adf0009fedc29efdc09fe09fe4b8f4b7f6a4aaf498f3346bf8a8a465f6a0e8a6a1e24fe55335533d105f40e6001e4496f661e4b22e601e49a9a3e644104f104f00d6d104f006baba1e60094e61e4b1e941e90e6c79a42dd000e2774e61e34e21a1a4422332d33d2dd1e2001e24b1f1e20026e60e47e9099d19fe033077d6eebdada340e34991a321e39960e300e49a73e9d103f0e940e94492e40e90770eba2e7d102f99000e9449a9a2e9441e94e71e0333e01e91e34a4a5e031e060e04b6f6004e3baba0024e3991e0225e31eba2e00e50e00eba0e02e7441e04e50e45eba0e700e52e00eba0020e0441e00e50e40e01e40e706e5d0ba1e01e5226e01eba0e60e0994e05eeb44002eeb443e71a1a0e44e30e4494f10e41144661e71e1a2e345e3774abf770044d2440e30e40e31e40e744e3441e65e31a440e32e45e624e344009922e31e91443e31e924e3baba2210e7111e91e71e02e324e30e92e69e30eba2e624e31e902200e30e40e31e40e71e02e50e44b4f4e00eda2e01e49a06001e31e44b3f44003e50e42e0440e50e40e02e4ae06e5d440e62e042e60e50e40e02e43e0440042e0440e00e40e02e47e35e044044,0x44004e0a0e40e01e40e73e0a00ee54c4f26647e0389f2a7f00491f0e0481f98fe0e02e0a2e04c0f06a0e06a2e0a1eeb388f2a6f00480fc6fe005eeb50e0a24fe0e5336a6a0e32e51e0387f2a5f003347ff97fe5e32e0336a6a0e32e52e0771e6440e72eeb6e24e0d7e50e24e02660e0223e0331e02e32e01e41a00e64e02e3441e00e48e0a0e04e44e01e0a2e00eba4e0a0e71e01eba0022e0994e01e0a2e00eba0022e0444e0a0e40e01e40e73e0a3e01eba5e0a226e01eba0e62e0994e04c3f386f049cf8ac5fe04c0f4d7f6a4d5f472f4d4f72fe0e64dd46444e6771e64e406622d4e5a4a4a4e5a0e6111e40e722d5a1e41e64e5a2e41a0e6112e4002e622334d2fd3344004e6771e6441eba4b4b1e94c2f45fe45fe4cff5a5a96fe40d4c1f0edc4cef8a8a4cbf8a81fe0e43fe4ccf4c4fe03006d0e6dd6ddd6441e6baba3e611552e60110463eba6e64dd460e93e65510e6111e40e75e00e24400441e72e35e20e01e0a0e03e92e4002e91]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1630 [0x3f23f01547230150cea872308d014a8723ec054a87e6d30154a871a23b9e154723001e154723074d154a8089b30154a87230f83f154795d30154a877dd2c9315470ed230154723015a81b7bb23014a872f03f30154730d230154a723f43f015474ed208305472ef2f301466d3d23014779d3d201547d3d208015472d03f301547a82f230154709231c05470928a01547092dad01547097a301547a7d2301547092301cc473b0923014712d09301547230b73f154709254d3054709f3d3015473c2f230154758609230140809ea30154774e2301547e80923015b80860923014b8082d6e301547b3d0930154723f33f01547092308d01470923ec05472c2f23015470923074d547099b30154794e23015470995d3015477e2f2301547c0d0923015709230151b7bb092301472c0930154723333f015474860930147481a093015408623014a2d72301384a2d7218e301547a6d23015a2d723015a2db871a230154a2d085fd2313846b4e230146192f2301547235ae138462613f3015476c23010a5408e86c230154086c235a01540866c23014766c230154086c230138476c2329015408586c2015476c20154b87486c3015471cd230154723015402e7182309a54718208e3054718231c05471828a01547182dad015477a183015479ad23015472cfd301547182301cc471823051e5473b1823014769d1823054712d18301547,0x4862fa301408b4d4862301408b4d2353d015408b4d23060d15408b4d2fa0154748f2d3015474862323d01408482d7e30547aa4862301408aa2353d015408aa23060d15408aa223d0154748230194d4748ea301547230d873d54723073d138478cd23015475923073d547227e301547dfe2301462fe23015477a3015a862301cc4a87623073d1476e82301a8762301a899790d62301a87b0d62301a87f823073d54723015a862e72a23014a8749d230154a8086213d301476213d3015408213d3013847213d329015408c3e230154758623014a80858213d01547ea30154a87623014a8b808213d0154b87f2d30154a87e87923015a80867923014a8082338e015472301592da875c30154a872083073d547e82083015a80862083014a808f82083054a808c3d2301547230e3015472]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1214) (nx := stop_x_6) (dH stop_P 1241 2165 [0x5e6a001e0a00e0a4e3a3e00e3a1e00a0a3a4ddf5a3a7a7a9e3a00d3a3e21a1a4e3a2e91105e2110e02e7a0022d4e91a1a0e21a1a22114411d7a5e9001e200223a223a3a2d0d209ee83e001eeaa02ee507ee0de6a07ee17e0be51e2b11ee1be3ceaa3e32eaa1e11e33e1d144be35e7b7a47a7adaaaa7a7a0e242004e2f9b3a3a4dcf04ea42d24220d7a42d23a3a42004e4f4e1f01fe01fe4e0f1e6a2dfe0e6a04def4dbf01e01fe01106a6a2dfe2dfe2e6a7a7a5151aaaa1551552212e7a6a4e3f0e7a36fe36fe4dff4e7aaa0e7a4ddf7a01e7a1e36fe01101e7a2eaa6aaa0cbcb00dd2e22e400224e61a1a0e21a1a1e27a7a44d2d7a7a9c9c9e266001e2dd5e9002e29c9c0e29c9c22dd24e61120e53e40112e2002e23e7a1e61220d2d4e7a5e65e0ad3e3d04001a021e038ef2abf0492f061e0487fc8fe1e04e0a222e01e21a221e42e02e3440e02e7440e04a1f0444e30e4003e40e704e31e40042e0441e04a0f041e0a0e40e02e40e04e3baba0022e0995e0a221e01eba0e05e370e049ff071e0a0e71e0486f5a5a70e0772e0995e04e3440042e0442e041e0a0e40e01e40e705e34c8f5e0a665e0442240e62e038df65e05e34c7f0e0a662e0995e0a221e0622192f005eeb444e6771e62e0440e72e04c6f003a2e038bf2a9f0e00e3a1e0484f5a5ac7fe7e33e0440e0441e73e54e71e05e571e3a00483f70071e00e92e0,0x8a48a40e0d3e03fcf251f7e100e5a005e0a5e09e21e02e23e0a2e2005e0a7e07e24e0442e04e22e32e24a4a1e7de009ee39e01e21e15e0394f84febe065fe6a6a2c5e16e01e20e402e21e0a2e02e4006e66e00e60e00e5a004e0a0e45e03e61e01e202e21e0a0e40e04e22e03e72e3a4e30e4003e40e700440e00e3a0045e3a0e40e01e40e3a2e00e200226e0a20e04e22e0771e3a775e3a0e71e04e7f5a5a0e70e04f2f000e9b00e3a00393f3a6e0a3a5e0442246e00e0a2e600224e0a0e60e04e20e00e3a00391f3a2e03a1e04e6f5a5a3a5e30e00e7004e5f72e0220e3a1e0ae53a3a420e3abe00e43e24edf4e3a0e04e4be01e2775e3a0e70e04e24e00e200226e0a25e02e24e038ff4e4f8a4f5f6a6a4def4f3f6add2e6771e62e2d5a1e46e5a2e40116e28afe8afe4e2f5a40d0e2dfe4f1f8a8a6a04ecf4e1f8ad7a3e61e7a2e61108e23e9c2e00e400e22e02e206e3a5e07e28e00e2001e7a2e020e08e7a6e06e24e50e40e05e23e01e2003e22e525e02e24e01e37d1e7000e44ebf1443e340e733221e72e2b4eaf10e41140e7334eff2b02208e3004e2b33221e01e210e7111e2337e29e35e20e00e3a0041e3a0e40e01e4ae3a005e6003e20e50e40e04e21e04400440e00e40e02e45e31e04400e41e01e9c5e01e57e01e41e7b6e06a004e0f6a00e0a6a6a1e02dfe2dfe1e0a766d23a6a8e08a4def8a4eef04ecf,0xe00e10e055fe0e44fe5e044fe259f5e1008bfe0e4efe1eec4efe258f80e13e80e12a0e82e1004bfe4bfe3e041fe257f4eec41fe41fe0e03efe1e0d41fe2e11e00e4776eeb3e02e7220e07eec1e25e02278e0d4320f40e073e041df256f7e1d223d250cf50af02c64fe050df004fbf01105e6a7a7a51517a155142212e7a6a5e0b2e7a004faf01107e7a6a0cbcb0d7a948e21e7a0e40116e28a50cf255f8a6a6a2c50bf6ad0b3e9002e21a1a0e21a1a221e6d0e5a3e61e06a8a8a64fe8a50af6a509f254f21e0b2d7a3e9002e21e0b2d7a7a4e600220f8f0f8f505f3a70d0e17fe507f6a6a8a0506f504f6ad7a1e21e7a2e91102e20e1c2e94e24a4a22114411d2e7a005e6001e27a7a44d2d7a7a1c1c9e299003e233502fd34e9000e9441a1a0e40e90e9a2e7db4fff3a4aef5ffe5ffe80fe70d09fe09fe4fef6a6a4fbf4adf09fe09fe7ffe56fe56fe4fcf456fe63fe03009d0e9dd9ddd0e977990e9a2e911552e901103e9a4492e9a0e94dd45e95510e911444e77e85e05e23e028e87a7a4e63e0223e9ae16e7a3e00e23e8ae07e21e01e926e85e22e00e7b3e522001e200227e140042e12e2b7b7b2b4acf2e2b253f433224ecec4f0f24abf72e1443e1441e1d4abf1e07e11e95e15e91e122e1772e12e7a1e91e1a1e11e04f7f0e00ecb2e20e15e87b2e07b252f00d5e85e010e2b4e00e27e83e0d24e05e95e0224f6f8e,0x25df6a051df9ffe8a51df8a35af51cf2cd7a518f7357f519fd3a3a71e6516f1e2d0b3e6002e24a4a1e20eca051bf6a025cf74fe8a517fd1e3a3e271e94e3a23a1e24e79ffe517f86fe515f188ad0b15d79dfe18dd0e3a2e675e9d1e2113e6111e25e0a0e14e2d5a3e6009e90222e0a2e61eaa4eeb0e42e700aa0e0aaaa1e04eaa4e0aaaa0503f7a514f7a4faf0eaa4e00e64513fd45e611552e40110e406e61e00e44e00e22e03e21e11e34e144be33e7b07ee0de6a05ee13e02b2b1e0be51e2b5e9b1e2a1e9b512f0e2a3eec1e9b1e2a700701103e2a2e7019b9b3a73a723e1ae05e23e0223e06a6a4e0502f8ad8a4fbf6a4e03e0a00e0a0046fe46fe3e039fe25af39fe4e0d39feae1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1617 [0x20830147bbc0d23016bb23011b6edd20830547230157ce61ed230146272f23015471a230151b79b2c9301540862c230147582c201547582c230154082c20154b87230154fbe72c230154fbe0823233f015472cc0d2301572c230151b72cbb2301471a2c23015408c0d23ead015723ead0151b7bb23ead0147b6d2301592d74c2f230154723e33f01547624d23046662f24d2305470fd24d2305477924d23054724d208305472b2f230146604d20146f4e04d2015470fd04d201547604d2301477904d20154704d20801547f4e23015470fd23015472b0e01599662b0e0146482301cc47482a2301474849d2301540848586230140848623014b808486792301408485c3015470cd2301547d3e230154748620830140848230154a7abd23015472e7e301547482308d01474823ec054748e6d301547cce2301547a72f2301547489b301547ece23015472dd23015474895d301547230e83f1547fce230154748230151b748bb230147bbd2301547247e30154759230d1d5476230d1d147230d1d138479cd2301547486230d1d14088c4862301408f4d230146e2e230154748f4d23014748e2e23015408f8d2353d1547237e30154748237e30154088c23060d154082cd2360d1547482301abe4762fa3014762fa30154082fa30138472fa329015408582fa015472fa0154b87792fa01547208fa01547bdd23015472b7e301547,0x75e23ec05476e6d230147e6d2301384758e6d201547230154aa3f71c2f23015471a2343d15471aea230154081a2301544a081a71d2315471aa923015408de2f23015475823015ebe75923074d5473de23015472083074d5473e2f230154769b2301479b23013847589b230154082301545ce79b2301545ce0884e23015471a25f2f305475923031e5477de2301547695d23014795d23013847230154ea3f7ea2f2301547582c970d154758ea2c901540858203dc90154082c9370d1547ea2c930154082c90811d1547a92c9080154082c90851d0154082c9311d1547a92c9301540855d2015466c0d23016c0d2083015723019be46be2f2301547623011b609d230151b77920151b62080151b620830151b7bbd230151b7230151b4b3f758230151b758bb230147bb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1214) (nx := stop_x_6) (dH stop_P 1311 1848 [0xa22dd223e61120e53e60110e2002e2d0e3a1e74e3a2e70116e2052ff4b2f3f6f6a95fe04aaf523f8a51ff52df52bf72fedd003e24b1f6600221a1e20a0e68c8c3e2dd3e91552e6011007e2d7e3a2e74a0e91104e93a3a2e7077000e22e05e94e14e2002e20e03e91e84e04e2002e22e01e200e24e02200221e84e04e23e0227e84e06e20e12e71e02b2b10e711444e13e90e12e60e14e213a3a4b0f3a261f6e3a0040e1002204e12e7001e210e71122ae11e93e13e93e11e60e10e53e60e14e2002e62e02202e22e84e04e2004f6f2e03f5f260f2e14f6f5e048a8a43e100221e01e21e84e04e24e07e3a5e012213a3a1e03a25ff4e00e61e00e41e02e3b3e64e0e9fe1e08a52af8a51ff04a4f3e01e0a00e0abe3a03a3a1e01e3a529f7a2e3a3e022dd4e611552e4011440e6000e64aff0e0e9fe0e9fe0493f15ee03a398f3a25bf05ee15e0be572240e3a2e03a25ef02e3a5e03a51ef3a51af3e171e3a21200ea5fe528f00e21e11e34e141e1aecb2e3a7040210e3a70e3a20200ec0e043ff1e0d10e2000e22e01e21e14e04e2527f526f525f523f06a6a0521f0051ff01102c9ffe395f88fe6a06a03a3a51513a155142212e3a74fe1e3a524f522f5e3a520f003a01100b6e3a74fe0cbcb0d3a3e9005e603e21e4d3a4e92e3add2e9441e92e20e94dd44e9005e9024e7dd4e211550e40118e2d2e3a1a1a4e3a0e911444e7,0x3e6b2e84e0d05e20e8a2e08a40e10e8a7e0d4d41e12e08a8a5e00e44e0448a4dd47e303ee0446fe46fe41bee115ee0455fe55fe405ee54e01e43e72e52e44a4a1e711ee89e09e51e213ee047d405ee11e87e0441e09e53220e44e00e46b40e07e8c0e4537f2211d1cb472b000e0c3e03fbf59fe9e016a6a17e5be0fbfb5a5afb445a5a23a2fb4e8fbfb1e0115e023e8ae06e22e022020e00e55e00e50e43e02e40e79e0443e09e515a5a13e03e87e0441e09e54220e43e0441e59e018a8a13e5170e7bfbfbde55a3a3a11e01e4de0be51e23e01e2be08a18a11e01e45e5110e00e5a001e2536f2e04a4a1e22e00e2001e26e0a27e07e23e0a2e06e0a226e00e95e0be9abe09e6ade002ee13e01e21e41e0536f4e5a2e04e74e00e9a001e4b0e40e75e0a2e04e73e01e2002e2d4e5a2e04e78e05e0a5e04e72e34e43e9a07ee0de6a07ee115ee01e6a02ee14e01e2445e5a0e40e04e21e0a2e00e9a0022e0664e0a0e41e00e9a0e4ae02e6a9e03e6a7e14e01e2445e5a0e40e04e21e0a0e05e0a0e42e04e9a0025e03e9a1e01e4000e25e5a0e42e07e21e0a3e023e02e9a4e0a0e42e02e70aee1de6b03ee1b09ee0de6a04ee1000e22e01e21e14e04e20772e03f8f72e175e047d43e173a3a23a2a3fe515f6a527f8a6a8a8a2c6a51cf262f6a8a8a2c526f8a3f7f534f6a525f8a8a532f530f8add2e22e700224e94a4a0e24a4,0xe00e50e00eba0e02e7441e04e53e40e73e08a8a9e01e8a7e54e81e7a4e85a5a1e09e53e7a9e06e23e89e07e7a2e03e2002e21e7a0e40e06e24e5a0e47221e00e4546f001e83e92e03070d01e12e34e29e33e2113e9002200e211222e10e36e077001e13e00e700221e36e17e24e3403fe03fe1e344d144110e41e34e71e13e3441e18e300220e4111e3402f91fe1e14e3006a6a0ce11e32e13e3401ff8fe1e18e3005a78fe78fe1142447703a024e13e65e19e21e91170773374f9f7702200e30e40e31e42e70e32aeeb4e41e2b0e36e01e26e11e21e01e26e16e2111e38a8a1e15e31e8ade11e7a112e30e7a1e19e33e7a24e11e64e14e7a5e61e38e21e7a0e40e36e21e0225a5a1e00e5a404d03a47e5a53df0e05a5a0e45a253cf5a0e472000e31e94e0331e049944044d041e6446e01ecb00e3453ef953af12fe790e47d011ee19e09e3dddd03ee03fff46fe46fe266f18ee13e545e50e44e044db4d3a47e011ee19e09e31e25e03e29e53e215ee03fef55fe55fe265f02ee51e03e8c0e26e8c53df04e20dee01e59e02e57e6b3e06e504ee01e56b6b6e05e54b4f2e0499400e55e01e50e6b8e00e50e44e0449944994002e62e01e21e84e05e23e82e04f7f27e01e23e63e022000e22e022]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1655 [0x7230bae15475962083047ac62083047f8620830479bd208305472083054c1e74fd2083054758592080547586208014758f82080547582080c1d54758208070d1540858620830140859208054b87e8208015b87208015b89976208014b87f8208054b875945d20830575845d2080157fc2f08301547113f083015479c62301479c230c1d5479c230e9e154089fd23015479c62083014089c45d23015720830c1d547952f2301544a08e8230154a7230154a9976230144a758230154a7250d30154a7afd2301547592083054a7e820830154a08620830144a08f820830544a08582080154a79c230154a72a7e30154a7cdd208305472364d01463d2f2301547f871d2083547208364d014796d2080154b80896d2301544a0896d71d2315475e2f2301547f8208311d5472ffd311d1547782f2083015720830157ce71ed208301476e2d20830140871de2d23015408e2d23011d154082013f08301572083015e1e759a9230547e8a923015408a9235a0154086a9230147f8a923054758a9201547a920154b87230154c8d7a923033f015408a9230e63f154086a9208301408a9e2d3015476208351d01408668208301408682080154b80845d6823015408682301544a0871d68230154086823011d1540868351d01547cae2d208015408ca68208015408623ec04623ec03846582ec05468b23ec054786e23ec0547e82f23ec0547,0x28a015b862301cc4b87623083d1476e82301b8762301b899790d62301b87b0d62301b87f823083d54723015b862e72a23014b8767d230154b8086f2d2301476f2d23015408f2d23013847f2d232901540864e230154723c23f01466b3d23014723d33f0154779231c05477928a01547797a30154779aad30154787d2301547792301cc473b7923014722d79201547230173f1547586792014762301492d7230138492d7a6e23015472cad313846582f230146e62f2301547233ae138461e2f23015475c23010a5408e85c230154085c235a01540865c23014765c230154085c230138475c2329015408585c201547230154f1e7208309a54796e2083054720831c054728a08015472bad30154723a0e015477a08301547aad08301547208301cc472083051e5473b2083014769d2083054722d208015471fe230154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1214) (nx := stop_x_6) (dH stop_P 1352 2069 [0xe0a4e2dd6e25512e61103e2577f108f224e04e7108f22d3e200440e78a0d00576f0575f0e043e2107f107fd107f42e9007e6dd00221e0a0e48c8c1e200d93e0a992e73e00e91e03e72e32e24a4a1e711ee09e19e3407f99267fbe8991e08e544110e7000e43e95e04e30e93e34e98e34baf40af9571f9954ff003fe03fe044546f2e01e4572f031e13e3991e19e34000e74e98e75e0d30e43e545e50e42e06e78e03e51e96e00e50e42e06e73e045e00e42e06e75e309fe552f6a0570f3bff01fe01fe09d7a7a54df4093bcf54ef0a0a1e022e00e0a0e4ae06e7000e94dd45e942e93a3a40e949446e7566fd3e23e01e70e9d22d0055bf0556f079d979a70d0d12fe79d907d00d02fe564f02fe560f55af02fe02fe404f09fe09fe14ef052df555f01e02fe01101e02fe09fe09fe01fe01febefe02fed12fe12fe5151dd55ef558f40e71e02e722d790e70e6dddd4e600441e61e90e6d0e6dd6ddd69a3e605e900692252212d3e61220d2dd7e21e9d12fe70e91007734b8f408f552fbefe08a0e0cfedd94e43e954af7708a0cfe0cfe02fe4b7f09fe09fe54cf2adfbefe54cf9afe0305fe05fe0e9d2990e4eaea679a0e2661e93a44983fed08fe4eadea449d0e94dd47e9440e9a0e4d70e4909ba6d92ead15ee01e8a02ee516ee89e0be51e7a11ee85e04a4a2e84e02e23e87e4b4e54e20e82e7a5e4b5e53e7a6e06e26e54e2,0x10f2b6f3a569f3ac7fe5e38e03e72e32e44a4a1e704e51e5a0e04568f40047e0661e0774e0a0e42e02e73e0a06ee54c5f29973e0577f2e040ef2b4f566f98fe02e0a2e08a0e08a1e04aaf330a0a3e040df2b3f565fc6fe5e4b50e0a24fe0e38a8a0e31e50e33e01e340cf2b2f564f97fe8e4b8a8a0e31e00e32e00e40e02e72e4b3e24a4a1e71e0d7e51e22e4b2e03e27e01e377002e50e4a2e7000e90e01e22e4b0e4a2e23e04e23e0576f08a8a0e04c3f560fc5fe0a0a00e0a8a8a586f7e009fe09fe55004400e455ef45e4b1e04bcbc1e056fe56fe1e41e5ad5a5a3e93e5a0e46640e0db008a8a0057bf581f2e00e24e02e90e07e22e4b0e4a0e25a0e0a5e05a5a005ffe5ffe04c2f55bf96fedb8e8c660e00a0a0e23e8c3e04e9003e68a008abe08a8a0009fe09fe04c1f55af81fe3e0a00e0a44b4b8e04b4b56fe56fe558fc4fe0226e4b1e04b0e01e41e92e0a4e00e90a0a0e01e949e91e0a0e01e92e04e0a0e72e06e73e0a2e01e92e05e0a223e07e9a0e04c0f01e0a575f0585f3e0583f6a6a72fe1e0ad5a001e22e0d0e08c022dd1e64e25512e61103e20575f581f1e04e0a0e40e00e7573f991e5ad5a5a2e91e01e93e5b2e70e208c8cd8e03a3a04bdfd0e0ad3e0d40e0d70e0220e03e8c0e22e8c3e03e2575f00ee057bf0e06a52df6a57af52ff004bcf2e0a000e0ad107f3e9001e201e20a2e48c8c1e2000e23,0x590f3a3a42e00e5a000e75e5a0e72e02e72e00e200226e0a20e04e21e00edb00e5a0e0508f416f5a6e0a5ade07227000e0a2e900224e0a0e90e04e20e00e5a00415f5a2e05a3e058ff3a3a5a3e30e00e40058ef42e0220e5a1e0ae50e5a3e027270e08a0058df8a00e0a8a8a1e017fe17fe1e0a8a8e05e8a006a532f6a593f0506f1e0a00e0a4e5a3e00e5a1e00a0a7e5a003a531f3a5a7a7a5a5ad5a5e24a4a4e5a2e61103e201ee8befa02ee87e51e7a17ee01e8a07ee17e08e51efb0e70dee1defa7e1be31e7a110c0c113e30c0c1e1d2776e33e0c0e77ad7a7a725a7a7a0e27200db505f5a5a58bf07ead2727220d7ad2725a5a720058df0e8a534f504f01fe01fe17fe1e8a0532f58af01e01fe011017fe17fe2e8a1efa5151fafa1551552212e7a8a58cf2e7a533f0e7a36fe36fe7afafa0e7a531f7a01e7a1e36fe01107a7a4efa8afa0cbcb00dd5e6002e21c1c0e21c1c1e23e7a1e61220d2d4e7a5e65e0ad3e4b4a022e0578f095e0d07413f2b8f56cfc8fe3e077004e21e00e4a2e7001e0a2e0443e057ef0444e30e43e06e71e0a4e057df041e0a0e44e044ae04456bf3a4661e0a3e047e041e0a0e42e06e703e36e0a996e00e9ae04c9f2997412f91e0a3e076e057cf071e0a0e72e08e71e0a3e022e05e0a223e05e9a03e31e0a992e05e0a224e04c7f0e699192f4e4b4e92e4b4e04e73e05a5e00e5a4e04c6f4,0x5edb1e2a1edb599f0e2a3e8c3e2a2e4013edb1e2a4004011045a5a423e1ae01e23e03e23e08a8a3e08a5e04d2f6ad6a4cbf3e0a00e0a5e039fe46fe46fe26df46fe2e0d46fece12e00e55fe0e15e044fe55fe55fe26cf5e11e01e8c4efe8bfe8bfe26bf80e13e80e12a0e82e15e041fe4bfe4bfe26af4e8c4bfe4bfe0e040fe00d4bfe4e10e04b4b2e0773e4b1e01e40e7220e09e8c5e01e24be043e0d7320f739bf269f7e1d223d251cf509f8a8a02c64fe0594f004cbf01101e8a1efa51517a155152212e7a8a0e0b2e7a1e0b2e7a004caf01103e7a8a0cbcb0d7a648e21e7a0e40116e211ee09e19e31e25e0418f9cfe9e074fe6a6a2c7e10e05e3a0e41e02e90e78e03e42e5a4e30e43e02e72e0441e5a445e5a0e43e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1528 [0x146628a3014762dad014667a3014667a2301476aad3014622d623014712d62301471dd6230147ecd623014762317d0466240d01466240d3014762d23f0146620d30146620d2301476003f301466fdd230166230132e66add23014766e2f230147623b23f04664d2f23014766fd23014766ed230166230112e662ed23014762b13f30147629f2f304666d2f2301476210e30147230191e46f62f2301547292f23015472301b93f462223f301547ae2f23015475949d2305472301549a3f706e23015475967d2305472301548a3f7287e3015476254d3046982f254d30547fed254d30547682f2301466f3d3014605ef3d301547fedf3d3015476f3d23014705e2301547efd30159966efd30146582301cc47582a2301475867d2301540859230c1d5476230c1d147230c1d138477cd2301547586230c1d14089c586230140805d230146d2e23015475805d23014758d2e2301540809d2343d1547d5e230154758d5e230154089c23070d154084cd2370d15475823019be476ea2301476ea23015408ea23013847ea23290154083ed2301547586ea2301408c4d5862301408c4d2343d015408c4d23070d15408c4dea301547586203d3014085856e230547aa5862301408aa2343d015408aa23070d15408aa03d30154758230194d47230d883d54723083d138476cd23015475923083d547c5e2301547cfe230146eee2301547,0x23f0d1384615d2301463fe2301547fee2301547239a13846244d01546244d30154714d30154614d2301547a62f2301547d82f230154723011be4676e23015472f7e301547872f231c05472bad31c0547c92f231c05479ad231c054704e28a015472bad8a0154714e28a01547b9d28a0154728a28d01547b1d28a0154704e2301547b9d2301547a4e7a3015479ad7a301547e9d7a30154773e7a3015477a338d01547b1d7a301547a4e2301547e9d2301547d72f2301547962f23015479a2f2301547c82f2301547862f2301547b82f230154725d230156230f63f154716e2301547230973f1547297e30154776d623014766d62301476231c046628a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1214) (nx := stop_x_6) (dH stop_P 1435 1910 [0xe42e713ee01e8a07ee115ee01e8a02ee14e01e2775e3a0e70e04e21e0a2e00eba0022e0994e0a0e71e00eba0e7be01e8a9e01e8a9e14e01e2775e3a0e40e02e24e00aee1de6b03ee1b09ee0de6a04ee1000e22e01e21e14e04e20442e039af42e147e074d41e145a5a25a20e66e0222e5b3e44e0585f2e0581f3e06a5a8f6a4d5f1e0a00e0abe5a05a5a1e02e5a3e00e5a5a7f3a5a22dd4e911552e60110e90e01e6586f0e0585f0585f057bf15ee041cf5a5a26ef05ee15e08e544220e70e5a2e05a271f02e5a5e00e5a5a3f5a5a0f1e141e5a21200ea5fe5a6f00e21e13e35a5a2e171e1aecb4000e75a5a218840e5a202008c0e053df1e0d10e2000e22e01e21e14e04e2515f50bf4f5f4d7f419f87fe08a8a05a5f004d5f011006a6a02c73fe5a5a51515a155152212e5a65fe3e5a4f4f4d6f7e5a5a4f005a0111e5a0b0b5a65fe0cbcb0dd4e211550e40116e2270f8a05a2f73fe6a5a2f6a3dcf50cf2cd3a59ef43d9f59ffd5a5a43e959cf2205a1f8a026ff65fe6a59dfd3e5a45e64e5a25a226e673fe59dfd6fe527f186ad0b15d41d8f18dd5a2e941e25e9d22113e9111e25e0a0e14e22e0a2e61efa4e4b1e4001e7fa0e0fafa1e04efa4e00efa4e0fafa04d3f3a59bf3a4caf0e6759afd75e911552e6011001e94e66e0220e00e22e03e21e13e30c0c2e1776e33e0c0e713ee01e8a05ee13e0fbfb1e08e51efb0e7,0xe0512f7e0dddd02ee10e0512f039fe6e042bf3a9f327f28ff1e039fe39fe6e0d8a8a28ef9e107ee0de6a02ee13e03a7f28cf1e1be0d6a6a28af1e13e0429f28bf1e19e0d8a8a28af3e13e03a5f288f1e1be0d6a6a286f1e13e0427f287f1e19e0d8a8a286f3e113ee0425f3a3f324f284f02ee1ce0598f05ee0dddd02ee10e0598f04bfeae04bfe4bfe8e0424f3a2f322f283f6ad6a281f7e113ee01e8a02ee10aee0511f7e0dddd02ee10e0511f041fe6e0423f3a1f321f282f1e041fe41fe6e0d8a8a281f9e107ee0de6a02ee103ee0421f4bfe4bfe27ff18ee1de83e55e85e5420f8bfe8bfe27ef02ee5881e541ff278f1e85e516a6a17e5111e38a8a1e15e31e8a7e1be89e8a1e85e51e8a02ee53e88a8a1e85e51e8a7e5111e341ef272f1e14e3556a6a57e103ee041fe39ff41fe27df18ee1de81e55e87e54efe39ef4efe27cf04ee51e839df279f1e87e516a6a15e51e0a3e15e35e6a5e15e8de5889e6a06ee52e80e6a1e85e53e6a5e51e0a3e17e339cf273f6a56a55e10aee0ae0a587f2e09e0a4d8f2e01e25e0441e09e51220e45e0771e09e50e72212ee19e09e31e29e09e53e29e09e53e25e00e72e31e003ee32e22e01e274e3750ef3e34402208e300220e45e00e42e31e003ee36e22e044e34595f3e302209e30e7440212ee01e8a1e002ee15e0221e71e04edf4e3a0e01e22e73e01eeb441e00e48e0a0e01,0xef0444e31e46e72e03e72e3a4e33e40e70e02e3440e02e7441e04a1f0444e33e40e72e0441e5a445e5a0e43e0d3a3a41e0a4e0446e057df041e0a0e44e0445caf4d3a45c1f3a1e43a3a40e3a00e3a3ebf3e3a2e4011440e3a5c0f2e5a0e43a7e5a40040110e5a445bff7e3a003a3ad43a3a1100e5ad5a5a441e3a5c9f43a5bef1e0b4caca44d43a1ecad8feca40e140e83e40110e45a5a2e01e5a445e5a0e46e03e75bdf0e5a0e476e5a2e7011001e5a1e72e0771e3a775e3a0e71e0d5a5a0e705e370e0771e0775c5f1e049ff071e0a0e71e0d5a5a0e75bcf3a771e3a5a8e3a7007011070e3a5bbf0e5a1e75a0e700e5a369f3e5a2e70115a5a0e75baf7e3a003a3ad73a3a1101e70e3ad1e3a5c4f5a75b9f3e0b0e7d5a71eca9efeca70e170e83e701103a0e72e01e3a775e3a0e40e02e44e05b8f3a443a3a47e3a2e40110e403e3a001e2ce16e2113e94e12e70e14e2001e2ce16e2113e64e12e40e14e25e0225e84e04e23e01e25e84e04e215ee3431f3aff32cf296f03ee06e0a0e42e00e43e01e75b7f0e5a446e5a2e70111e5a0e46e0a0e42e01e40e73e05b6f0e3a444e3a2e4011444e3a5e03adf295f1e1be0d6a6a293f1e15e042ff294f1e19e0d8a8a293f3e113ee042df3abf32af291f02ee1ce0599f05ee0dddd02ee10e0599f046feae046fe46fe8e042cf3aaf328f290f6ad6a28ef7e113ee01e8a02ee10ae,0x14ee89e0be5437f3b5f333f29af13ee0436f3b4f332f299f07ee15e0be572245e08e544220e713ee17e3589f8e07e34daf4e0434f3b2f330f298f0cee0d009e39e0a4d9f2e04dd47e1ae044ce3443b1f32ef4472403ee001ee0a588f5e0d009e3d7d70e071e09e3433f732df72e0779e34220e77e0225e0a4e04e25e01e25e0a4e04e211ee19e09e3699297f225c3f5a1e67e5a2e6111e5a0e4225c2f3a1e95e3a2e911444e3a2e03e42e5a4e31e42e7001e0a2e0444e057]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1495 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1621 [0x888235a015408688230147f888230154088823c801540858882301540888250d3015408798820154788208015478820830154081a8823015408882c93015408488830154723015449725b3015472e6e3015472304ae15475998230154089823031d15408e89823015408ba982301540898230154990898235a015408698230147f898230154089823c801540858982015474898230154089830d230154089809301547981830154798182301540889982301540898f923015408230154397236b015472358e01547230f0e15475923280154082328031d15408e82328015408ba232801540823280154990823285a015408623280147f823280154082328c8015408e923015472378054623780154703e230154723a8e015472082801547183280154759723015408723031d15408e8723015408ba723015408723015499087235a01540867230147f8723015408723c801540858720154758723015408720154b877250d3015408720830154081a72301540872c9301540848730154748723015408730154a87730d2301540871823015408897230154087f9230154087280154610d723015408aa2301547aa72301540823015419772301541908d6d7230154086923015476972301540868230154768723015408bc2301547bc723015408a0d2301547a0d72301540823061d1547723061d154087c23015477c723015408,0x48892301540889182301540889d9301547f8d2301547230154dbe723063d154786d23015472ab301547892ab3015408892348e015408592304c154086de230154723021e154762304c147582304c154082304c154b808792304c15408208304c154082c5d301547ca2304c154082c9304c154086f923014758f923015408f9230154b80879f923015408f920830154081af923015408f923021d1540848f930154748f923015408f930154a8709f9301547f918301547f91823015408f9304c1547d0d230156d0df92301572cd2301547230150b62301540b7f9230150b7cb230146cbf92301475ed23015472fd23015473c23015473cf923015408f923fad01540889f930154789f9230154085988230154088823031d15408e88823015408ba88230154088823015499]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1495) (nx := stop_x_7) (dH stop_P 278 7314 [0x2e24a221a0e2d3e2d221ecad2263fe23e7a014f014f146f2130f211df1e2d04ff3e2d221ecad0e22a2a2e401104e2cccc2e42424d22d22d227a22d5eead22ddd7ad7ad1eead42d2d221e7a1eead424242d2d221e7a1eead427271c1c9c9cd9c1c222a2d2d22a217a2a22a7a12ea145f40d121d023eea1c1c3eea9c9cd7aea47e2d3e21e7a1eea145f4224241c449c2e21e7a0e4d4d6e20eea1e08feead1eea3e08feddddd2e08fed2eeabad4dba40e08fe2e4ba4ba49ad7cd9a7c0e08fe2e79a7c9a7c9a9ababadba9a9a42add4dd2a45e08feea145f40d141d04abd48bd7c2208fe08fed08fe4ea4d7cd44d47cd4d41e08fed441eeab8fe479fe49a44ba7c7cca22408fecccc0e4d4d4d44d7c7c0eea0fee06e5d7e06e5d1e01e25e0d2e82a2e8d2e0da5e01a0e04a0e04a0e01a0e0d7a7e2d3e22e7a00d12ff12ef22006e2d7a7acccc0e7ad420eea2446e21220dee15e35e19e347c2b4de1d2e3da5e3d11d11d5efe4d7cd44d47c14d10e5efe2e4dd4110e40e7cca2245efecccc4d44eaea0e422d44d7c7c04402ee1de305ee15e34a2e11a2e1d2e15e31a2e14a2e1d15e22e7aeaea4d7a4401ee2d3e22e7a33d00e5dfe11411cfb5fe2e5dfe13ee8be09e547c7b42a2e0d2e0d551e48fede5d00d00d48fe4d7cd44d47c04d00e48fe2e40044dd440e7cdca44d244d48fe40ecc3e45dfe5dfed008f008fd7c7c1008f008f,0x7a2e9d2d1ad1a2a0e2caca1e7a16af299bafe149f02f8fe2011ff0e1ad057f5e21a2e27a7a2e727c27c94fe224a4a0e20ffe1a2eca187f1e22a2a2e701101e20eca2c224a220eca22055f055fd055f4ea664771a440e1a0e7c0e1aca224055f7a7a0e4d4d4fffe440e4a1e7c0660a0a554169f442eea0330e43eba6eeadeafedd7c1a1a2e7c0e1a07c96fe00eeafe2e7fefe020e17c7c1a0e7cca227ceafe7a7a2e71a1af6fe47c0e4a1e7c07c7c4a7c7c4a7c7c17c7cd053fdd7c1a1a2e71a0e7c0e1adca7c7cd27c7cd053f7c0ecc3e71a1a59fe47c0e4a1e7c07c81fe11552e7007c7c129f17c7c1a0e7c4a7c7c17c7c4a7c7c07c7c1e42fe0bfed0bfed1e42feddddd2e42fed0bfe0bfed1ad01ee1acbfe1a1f17efc3fe1e42fe168f162f0bfe0bfe6ffe148ffbfef7feb6fe11ef1ad1a2caca2d7ad1e2d3e2d221a0f220eca3e7a00147f01102e22e7ad420eea22d2d21a224a4a0e24a221a1a0e25bfe221e2c1e61e2cca22cad2e2c46641e21e2c2e94241e21e2c2e67c27c1e2d80fe2d1d6e2cd4020462fe20d121d02dd2dd2d2c3e2d22d2280fe0e20e2c2e424243e2d2c20ecc3e4d2d2d22d220eca80fe7dfe22a7a122a217a7ad22dca06167f202d3e67a7ad1d02120ddca2d2cadd7ad7add66dcaca1a22a21a22d22d21e7a2e9d2dcaca4a22a24a22d22d21e7a2e6d2d3e23e7aea224d22dd2d7a7a1a224a0e2d,0xca1e10fe16ef0e457fe40242043e4a0e10fe2e4d2d2d21a21a1ad22caca1a21a1a2a22d10fe0e4a0e20e10fe2e424240e23e4a2a0e218cf0e20e10fe2e421103e20e10fe2e4d2d0e219bf221a1a0e20eca1a221a222c224a10fe27e38fe5e61e38fe1e4adca2d2cad2e38fed66d1a3e4a0e2d7fe21d0f221e7a2e6d2fe21c3f4ad22a0e2caca1e7a16df2665afe14af0291fe208ffe0e4ad05df4e27a7a2e4242410fe2e24a4a0e27efe221a222eca18bf1e22a2a2e42110e40eca2c221a222a3e205bf05bfd05bf4ea44a440e4a4ca22405bf7a7a0e4d4d0e4990e70e4a77141f771a0e70990a0a554bffe442eea03303e9a4eea1e7debfe44a4a0e41dff1cff41e4a04c5fe00eebfe2e4140f020e11e44a4aca224ebfe7a7a2e44a0e46efe7c40e1a440440e2b1a44144d059f44a4a2e44a4adca44d244d059f40ecc3e44a0e41def1cef40e4a7b7b8efe47c1a41a404189f11552e40044b7fe1442e7b1441a440444a4a1e0ffe1e91e0ffeca22cad2e0ffe79972d2d221e0ffe2e9d2d2a83fe2217ff2caca1e0ffe16bf0e7bbfe7c027c207c3e1a0e0ffe2e7d2d2d24a24a4ad22caca4a24a4a2a22d0ffe220e1a0e20e0ffe2e71a7c1a7c1a0e20e1a2a0e2188f0e20e0ffe2e701103e20e0ffe2e7d2d219cf224a4a0e22eca4a222a222c221a0ffe1a7e37fe5e91e37fe1e1adca2d2cad2e37fed99d4a3e1a0e2d2d221e,0xeca011440e72218fcacaa1fea8fecacad9fecadbcaca1d6fca9bacbbd0febbac1ecac8feca182f2a1ea8fe93fe007cfe0110acacbbbbcacaa8fe7a7acad4ca0eeacaca22d4ca0e4acacad7ca0e1acacad41ecad21eca66fe66fe2d22a0fe66fe3e21bcf3e21e66fe20071fe21103e2d66fe20ecc224eaea2ca6e212202212201e21ea7feea224caca0e2216f20cfa7fe3e288fe5e286fe1e21bbf220221221220222a0e2193f1e22a2a1200bcfe21101e2064f1ecad20bf064fcacad064fca0ecccaca4eaea421ecadca44aca21ecadca71aca27acbb9bfebbac0eca112a2a1c1fe007bfe01100ecadca4dca20ecaacacbbbb01fed01feddddd65fe01fe01fe73fe8adafe1f4f87fe8a1ebf8a01fe01fe1eaf8ad8fe8a9efe6a1e2fd6fe9dfe6a1ccf6a01fe01fed3fe6a85fe6a1c5f6a6a8a8acffe8a6a6a2accfe99fe1a2f192f95fe2a7ffec0febefe1e01fe70fe14bf0fcfe1f9fe1f5fe060fe0e6a0e8addddd01fe01fed0eccd8a8add6a6ad5d1d5d1dda6feeaea0e41eef477d4fe1e7cefe4704c6fe01ea6fe2eea52fe44011440e7ca224a6fe7a7a0e4ea1e42e704414404410e4ea05ff05ffd05ff40eeaca224d05ff40ecc1e4ea441edf0e4771d2f3e71b7f470497fe1155116ff442eea011004434434400e40e71e10fe1e61e10feca22cad2e10fe466421e1f21d1f221e10fe2e61c7f21c4f2a9afe22180f2ca,0x6f6a6a261f0e6a2a0e6afcfc1e6a254fe5fe1e6a10e6a06e8ae1fe4e8a6e6a22af9e6acffe8a6a6addddd0cfe0cfed0eaa52e6a12e8a1e6ad68fe0e5ca3fe025df3c01e68fe2e5c23cf43c3c1105c5c230f70ebc5c5cddfe42e3ccefe47ac22ac1e68fe5ca3fe6603c03e3c13c41ebc1e3cd5c67fe67fed67fea3fe0e5cac22acd67fed2e67fe5cd66025cf00fe115512e5c23bf400fe00fe1100e00fe331e00fe0000fe771e03fe77441e00fe0e471b7f471e3a2e6aaaadac22acddaadaadd66dbe4ae0fe2e4abe1a228f7e1acdfe4a2e1a1ac1eaa12d6020623af20ac121ac025e4a5e1aaadaadddddddaadaaddddddaaaadddddde4a03ee1aaa66d5c5cd0e5cd0e5c1eaad4d66dddaadaadd2e5cd42a6d4d62a4161eaa140e1a061416040bee4a0fee1a05ee1d5e101ee4a05ee1a2e102ee38e4a5e1a05ee0d5e52a2e0d2e0d2e52a2a02ee06e59e4a4e06e502ee1a1e4afe6d1e5c3e4afed66dd2e4afed2e5c4ad5e4a0e5c7e4a04a2e9fafa74a4a997974a8bbe9aa2fe5cbe9a6ffed9a9a1e49fe6d1e5c3e49fed66dd2e49fed2e5c1ad5e1a0e5c7e1a0bebad5c6eba2e6aaaa41a1a664641aab3eba6ffebad420e4210fa9feea47e2d1fe3e21ea9fe2eeabdfe4221103e2a9fe7a7a0e4d2d6e2022167f2202262fe22441eea0e06af0e420ff06af4dd1ecad444a441ecad771a2e71bef470eca112a2a2e40ecad44d44,0x4a77d07afd0c71a1a2e71e1a0e7dbb77d277d07af70efa3e722d0c70e4a1e707294f11552e70077283f1771a0e70774a777afe774a772efa12fafa1bbbbd22dbb06289f202d6d66d0e6fafad1bb02120bbdbb2d2bbddfadfadd66d09ee4a1a22c21a282fe22d22d22fafadd0e6d66d2d3e4afa99d9d5e8bd4d99dddfadfadd2e8b09d4d904191efa140e4a091419044ad09ee4a9a9979afafa71e8bd49a79a73e8bea49a2e4a11ee0d2e52a2a00ee006ee4a4e08e5d3e090fe01a0e01e4a02ee10eee307ee4a6e15e31a2e17afe2e1d11e4a1e6274fabfe6267f1e21eabfe2e5c245f0e611022e2fe3e9dffe3e6d1fe1e2abfe7a7a0e6d2d20221a221a2223af7e21e63e3a22273f3a3a666e3a2e5c244f661a66d661a6600e61105e97e61bef47227afacac272f3a00eac9b5e3a00acac258f242facac11acac001ebb233fbbbb0eacdefe1eacd0febb4e3addac0e5cacac22dacac3e9b0acacdbbbb2edbdacac2e9b69fe69fe2d22271f69fe1e21e69fe200e6257f0e61101e93e61bcf1e2d69fe20eaa3e6acac1221a221a2209e21eaafe1e6acac0e2278f270faafe0e1b111e1b001b1b0e21b1e22a2a1200e6256f0e61107e99e61bbf222e3ad26ff0e3ad3a3aaaaa0e3ad66ac27e3a00acac255f241facac11acac00ac1aacacdacac1aacac2a0ebb232f3ebbac22bf5eac9bfebbac0cfed0cfeddddd268f0cfe0cfe26,0xfed02feddddd2d0f02fe02fe2cff8a2cdf9e8a6a2c9f6a2c5fe6fe6a02fe02fe2bcf2b5f6a2b1f6a2aef8a6a2e8a00e8a2a0f0e8a28ef8a0e02fe0e8a00e8a13e8acc8a8addddd02fe02fed0efa1e8ad6a6ad8a8a18a50e8adacfe8b8b772ccfbcbc0e72bbf7740e70729cf01eacfe28af772e8b011bcbc0e7bb227acfe7a7a0e7990ebc2e70ebc1770770ebc78b081f081fd081f70e8bbb227d081f70efa1e799e7fe1e03fe4e740e70729bf11552e70110e01e03fe332e03fe0e71e5a1e61e50febb22bbd2e50fed66d1e21e50fe2c0f0e62baf662b0f22adf06e4a287f2e4a02e4a10fe1e4a1e5a2e6bb2bb221a21a224ad2dedfe0e22e7271e22a0e229af0e20eedfe2e70110e20ffe1e2edfe7a7a2e7d2d2d224a4a2e24a222c222a224a22d3e5a0e7224e5a2e72727d224a4a2e200e2299f3e5a2e70112e20224a2282fe224a221e6afe5e8bd22dd2e6afe1e8b2dde9c5e1aba3e1a6e9c297f3e9c3e8b02e9c1e1a9c9c1e1afe9d1e8b3e1afed99dd2e1afed2e8bbad01eebad9941e1afe0e1ad4d4bad6eba296f4eba4e8b07eba4e8b221afe1afed1afe78b60eba1a9971e1afe1a0e70e1a71a71a1a1ebabb2271afe7a7a0e7d7d7dba70e4a1e70660a0a557286f772e8b033baba0e7ea776e8bdecfedfb771a0e71a0e707295f00eecfe2e7284f070e10efb0e7bb227ecfe7a7a2e722dfb70e4a1e74a7717790fe77,0x44a4adac44d244d089f40eaa3e420e4314f7b4a4a1e7bd42e7b042fef11552e400442edf11e4001e7b61fe43e7b1e3a1e61e51feac22acd2e51fed66d1e21e51fed0e9d99d2d06e1a2f0f2e1a02e1a0ffe1e1a1e3a2e6ac2ac224a24a221ad22eaa12aaaa1acacd22dac062f2f202d6d66d0e63a3ad1ac02120acdac2d2acdd3ad3add66d4a22c24a2cafe22d22d223a3add0e9d99d2d0fee1aaa66d6d5eabd4d66dddaadaadd2eabba664baaaaa41eabd4ba4ba406d4d604161eaa140e1a061416043eabea41ad02ee1aba9e1a0dee08e5d9e0d2e52ade5f2fe00e0c2e00dee1a02ee1de305ee15e34a2e161fe2e1d10dee1a1e92defaefe973e22bff46e21eaefe292f772e8b0114e2aefe7a7a0e7d2d6e24a22289f220224a221e92e5a0e72ddf5a5a991ebbd994a993e7bbbb76e5a2e70774a77d774a77011990e722e4fbbbb2dcf0e5a0edb9b9b2c3f2befbbacbbbb00ebb2a2f4e5a290f00bb0110ebbca4e5ad7bb0e8bbbbb22dbbbb2edbd7bb0e1abbbb0edb0bbbbdbbbb0edb76fe76fe2d222dbf76fe1e95e20e76fe2e90114e2d76fe20efa3e9bb6e24a220221224a1e21eadfe1e9bbbb0e22e2f2dafadfe3e26b4e20e91e20224a221224a2200e22a1f22112a2a2e90112e22e5ad2d9f0e5ad5a5afafa0e5a799721ebbdbbbb4a0ebb2c2f2bdf272bbbbac7e5a28ff00bb01100bbbb4abbbbdbbbb4a1ebbcabb02,0x43f0e3ad3a3aaaaa0e3a466422330f32cf2421e3ad3a3a1a0e3abb8e3a2f9f003a011003a3a1a3a3ad3a3a1a3a3aca0e3a05fed05feddddd33af05fe05fe339f8a337f8a333f32ff8a05fe05fe32bf325f8a321f8a31ff6a31af9e6a8a3e6a00e6a30af0e6a2f8f6a0e05fe0e6a00e6a10e6acc2e6addddd05fe05fed0eaad8a8ad3e6a16a50e6adaffeabab1e432af44319f3c3c440e3c04306f01eaffe2f4f442eab011440e3c3a224affe7a7a0e462e44e3c1440440e3c4ab08ef08efd08ef40eab3a224d08ef40eaa1e464e4318f1e00fe440e00fe04305f11552e40110e01e00fe3300fe00fe0e40e00fedeffe22e4243e22a0e2304f0e20eeffe2e4011210fe3e2effe7a7a2e4d2d0e2d221a1a0e21a222c222a221a22d1e3a0e42e3a2e424246e2d221a0e200e2303f3e3a2e40110e20221a22cafe221a1e21e6bfe5eabd22dd2e6bfe1eab2317f02ee1c301f3e1c3eab02e1c8e4a9a3e4a4e1c4a4a1e1bfe6d1eab3e1bfed66dd2e1bfed2eabd6641e1bfe0e4ad4d46316f02ee9ad6e9a300f4e9a4eab04e9a1eab3e9a221bfe1bfed1bfe4ab4a6641e1bfe4a0e40e4a44a4ac2241bfe7a7a0e4d4d0e499a9a443e9ad42e9a0990a0a5542f3f442eab0330e4ea442eab3e9adeefe444a0e4315f2b4a0e2b042fff00eeefe2e42eff040e10e40e2bac224eefe7a7a2e420e4d2b45e2b144f2fe440e2bd089f44a4a2e,0xe85e01e11a2e0d21b4e87e01e211ee8be000ee50e1b71b72a0e0371f551e30fede535ef0e035bf0e0359fce0dd0d00d01100d6a06a00d01106a2aaf6a9cfe5e0a1e0dfe0e51510e0dfe118ee00e6a76a7d2e0dde035df0e035af0e0109ee51e0dfe0fee05e5d8e05e5d2e0473c44e005ee54a0e0361f0e03c3c1e317ee8be09e54700fe42a2e0d2e0d2e52a8e5d0e04a0e00e30e82e01e51e0d1e06fe3e040c01e06fed0e4d40040c0e0ddd2b01e06fe40040358f2b042a9f0c0c59fe400d4dd005e06fed41e0d4004a40c0c2e07afed1e2b145e04e52b77d0e0d0e0d5506fe06fe9e50c0e0358f2e09e50e71a1a10e0c7e8de04e521a0c0c0e7d0e0d0e0d55fafa6e5f2fe0c00c3e0fb011ee112ee004ee31e1a3e05e34e1a71a71e1d001e16ecb0e1adfbfb1e06e30e1ad0c0c11e6348fb1fe60e432ef4ae21eb1fe2fcf442eab0114e2b1fe3a3a0e4d2d6e21a222f2f220221a221e62e3a0e4347f3a3a663e41e3ad661a66447e3a2e40441a44d441a44011440e6234ef3a3a346f3adbdb331f32df3a3a0e9bbb0e3a00e3a30cf4e3a2faf003a0110ca6e3ad43a0eab3a3a22d43a0e4a3a3ad3a3a5e9b03a3ad3a3a0e9b77fe77fe2d22345f77fe667e20e77fe2e60114e2d77fe20eaa3e63a6e21a220221221a1e21eb0fe1e63a3a0e234cf344fb0fe2e26e61b3e2001e1b111e1b00e230bf22112a2a2e60112e22e3ad3,0x82e0d0c7e01e0c3e01a0c0c71e82e020c1c3fd0c02e0c1e02a0e037af0e0377f880e2a5e02e0c0e0112e00e0c1e04e50e738bf0e0383f0e0376f55fafa6e536af400e4a0e72e00e50e72e02e7001e0cd01e0c00e53e076e00e50e75e01e5393f770e04e738af0e0382f0e0375f550afe0afe0e5370f00dada2e0369f400e4a00361f41e0d7001e70e0096f096f1e51e12e54e1381f001e125fe25fe6e544a4a02e18e30071a1a1d011e09e31e0c1e01e51a11704e1380f001e16ecbd10e01e0c1111ee80eee0368f2e01a1a4e88e0d00d7d71e02a02a1e02e1a2e85e00e1a71a72a0e0379f0e0374f880e2a5e0367f220e71a1a1e85e0d077d0c0c75e12a770e01a7e817ee01e1a5e85e00e12a06ee0366f12ee0de537ef05ee09c5e04e51a2e03e1a0e33e06e504ee05e5d8e03e51a1a3e0d00d7d71e037df07ee0ba3e0dada1e05e571e01e50e1a4e00e1a71a71e00e50e71e0d077d0c0c0e7389f0e037cf0e0373f5518fe18fe0e536ff00dada2e04baba05e3dada01ee0ce305ee19e303ee0d1a6e01e2ad0e2a3e51e2ad00d01101e2a9b00d01109b2acf9b1c2f09ee2a1aee50e9b79b7372f2e52ade535ff0e035cf0e010bee030fe0e011ee89e0be51e230fe0e0d2e52ade5d0e04a0e00e10e82e01e51e0d1e30fe3e0dd01e30fed00d0dd00d1b01e30fed1b00dd0359f1b01b2abf1b84fede822ee0365f24a2e0d2d4,0x5e3d41a0e30e04e34700fe40dee15e3d45e1be3473c42e100ee3d0e14a0e10e02e14310e32e1d11d3e31d4dfb0e1cbcb11d0e4d4fb1e1411d4dd1e11ecb11d41e3d4fbfb1e1041e1d7b11cbcb143347b11357f42afffbfbf6fe47b7b90fed7b7b041e11e33e1ce37b11771a71a00e1be3fb0e10efb357f4e16e3d3fb3e16e32111afbfb0e70e18e361fefb1fb3e10c10e06e12e03b4f5e39e2003e32e03e13b3f21e06e215ee11e91e1be1a2e12e1aae11e03b3f8e14a0e13a7f25e1a2e1d9e3d0e3011ee30e06605e33aff44a2e33a4f2e304ee1a3e32e1a8e15e3de11e38a2e13adf2e17e6a3e13e6a14ee11e63e11e64a1e23abf221e00e12e20e12e6d223e13a7f220e15e24e11e60e14a4a1e1d26e11e67e13e2664a1e23aaf22003e20e14e29e30e60e24a1e23a9f221e00e34e22e32d223e34a220e35e21e39902e3da0e3d5e36620e34a34a333a8f340e02201e322d393e33a4f343e31e9a0e34e9a2e12210e32e1d11d3e32d2d2110e7a11d0e4d421e1411d2d21e11eaa11d21e3d4021e10410ee1a1e05e53e11e51e204e2004e12ecbd002e3d2004e21e05e53e11e54a11404e1d001e16ecbd10e010e00e12e7b18ee00e6a2aef6a1c5f38cf2e0386fde036bf0e08a0e0106ee520fe0e50e00c0c0e03e82e022adf1c4f2a0e037bf0e0378f880e2a5e040e020e0110c0c1e87e071a1a70e0365f02d0bb0e00c3e,0xe12e700e71a72a0e13caf3e11e70e13b7f2210e01a1a0e12e7d072e1dfbfb75e02a770e175e3771a1a1e31e71a07d00e30e7d072e3dfbfb70e0662e33c5f33dada2e34baba36e0dada1e311ee112ee004ee338df00fee15e34e11b22be31e2104ee3d0e14a0e10e002ee13c8f2014ee13bcf24a8e11e90e12e01a1e1d5e11e63e11e22e1d9e3d0e3011ee30e04d01e3d2e34a2e33b8f1e300700fe]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1703 [0x230154a80820830154a808ca230154a8081a230154a80823021d154a8082c930154a808630d2301477930d2301540830d20830154084ed23015472a2f2301547230c83f1547d3d2301547e80923015408ba092301540809230154990809235a015408609230147a6d092301540858092301540809230154b80809250d3015408ca09230154081a09230154080923021d15408092c930154084809301547230154a2d75fd23015472305ae15476c23015475918230547e81823015408ba182301540818230154990818235a015408618230147f818230547a6d182301540858182301540818230154b80818250d30154081820830547ca18230154081a18230154081823021d15408182c9301540848183015474818230154081830154a871830d2301540875d18230154088c23015478c18230154082301543a7182301543a0826e1823015408a1d2301547a1d182301540886d182301540823001d15471823001d154082fd1823015408b92301547b91823015408d2d1823015408182333d0154086818230154086d923014758d923015408d9230154b80879d923015408d920830154081ad923015408d923021d1540848d9301547d9183015472301542ce72e0d3014620c3054620c301547fb230154759892301540889623014758892301540889230154b80889792301540889208301540889ca23015408892c93015408,0xedd23015472ffd3015471a2c9015471a2c930154082c23015472c2c930154082c93ead015408b6d230159976b6d23014779b6d23015408b6d208301540824d23054624d2301547ed2f2301547230d73f154704d20154604d23015472b0e0154648592301540848ba2301540848230154990848623014748f8230154084823c801540848582301540848230154b80848792301540848208301540848ca23015408481a230154084823021d15408482c93015408230d1d154748230d1d154088c48230154082353d01547482353d015408f8d482301540823060d15474823060d154082cd48230154082fa301547482fa3015408b4d4823015408482323d015408aa482301540823073d154759230154a8087dd230154723b9e01547e823015a87ba230154a80823015a8997230154a89908623014a87f8230154a80823c80154a808213d30154758230154a808230154a8b80879]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1495) (nx := stop_x_7) (dH stop_P 977 7055 [0xa1e03f3f550afe0afe0e53e6f00dada2e040e04a0e03ddf41e0d93e9a1e01e12e30e2b4e12ecb3ecf00332e044a4a02e18e3001e2b399f011e09e31e21e01e31e200e24e12ecb3ebf002e339af1004e211ee803ee03e8f8e03e1f4e1a4e88e02e20e13e06e504ee05e5d8e03e51a1a4e06d6dde0da7e0ba000e35e820ee03e0f04a3e0d3e85e001ee1a2e06e1aae0dd0d00d01105e0a1e20fe0e515103ee1a5e8d55d0e8dd0d55d0dd2e06e5d0d0d03ee1a8e05e506ee01e5d2e0d9e005ee54a0e03ddf0e00fee1a0e82e01e51e0d55d53e0d2d220e7a2e400420e0d05ee1a00d2d200121e514d21e0d4001412008e1a6e00e7007e13c9f33002e3422774e34e0fbfb2e70e03c8f11e002ee11e35e12e36a2e16a2b1f6a85fe09ee1be33c2f0e18a0e10ae1fbfb03d9f3d6f0e02112b0f1c7f5e14000e13c0f410e4a1100fbfb1e170073e171a1a70e13bcf12d1bb0e1fb4e10fbfb72e1dfb2e11efb0fbfb3d5f001afbfb70211fbd2fedfb12efb9e13c7f000e13bfffb12efb0033dfb00efb0e02e707d00e30e72e32e70222e33c6f33dada2e33bef430e4a1e74a4a1e3d71e374e3dd70e30e07d00e30e72e30e706e70993e3da0e33c4f1e33bdf430e4a333b8f41e3d7331e71e03e31e06e12ecbd003e30efb71a1a1e08e31efb003a0f010e0097f097f1e12e54e1d001e1cbcb6e50e17b7b0071a1e08e344a4a13a2f0100,0x4e138ff062b3f61c9f60e31e61e31a33dada2e3d4e3dba3343e601e6da1e6392f072b7f2e61e3660e01e341ef06640bf6400f0e04e5440042e0441e00e50e41e0d01e40e7d0e0d0e0d5504fe04fe0e536ff0e02e43e31e04fe6d1eab3e04fed66dd2e04fed2eabba6641e04fe3eabba4ba46d6d661e04fe2e63ccf638ef4ba2b2f0ebafffe406d4d6045e04fe5eab0d141d04ea14df43eab0ebaabab6604fe04fed04fe40e6d444e6391f2b6f45e64640e646440af0e414df43e60a0a5532eab1a440330e40eab1a1a0e60eba2209af09afd09af48b40eba991e73f9f771ebabb22409af7a7a0e4d4d4d444a4a1e7d044d640a0a553286f440330e4ea77ea4422099f099fd099f43e65532e5c1a0e6330e4d1e44e6390f1a4e5cbaba5e67a7a40e6464ab441eba3fff40e64ea098f098fd098f4ea66477d1e73f8f0e7226f47d4d4098f08fe08fe0e4d4d414df0e4d40e70660a0a553169f440330e48b770eba14ee07e6a5e03f2f2e0fc5e03e5f0e08a1e6a06ee50dfe0e51e01e63e80e06e23f6f882a2a0e83f0f005b5b2e03e3f224a4a4e21e84e04e20e03e0f22d220e023e89e02e7a3e01e21e80e02e2d21e04a4a1e02a0e03f7f0e03f5f882a2a0e83eff006c6c2e03e2f224a4a2e22e00e21e02e56e23f4f55fafa0e53e7f00dada1e02200e205e22e523e04e1c4a22d221e00e53e026e01e5225e01e53faf09a06e9,0x2271e6355343ff772e3b03304baba42e06e3b1a3b1a6e3dfe001a1a3e4cd1e4c3e3dfe1e1a00d00d00d0e3dfeaa0d2e4cba0e1a4e9aaaa0a1e4cd99d92e00e60e0aaaaa0a0e1a00425f600414f699bafe404f1e0a2e076e6771a3e0a42bf00dada4e04baba03b3b2e0434f661e0a0e71e062271e03b3b03b3b770e00a0ad3e0a2e06600dd2e62e02b9f6440f665e0a661e06bbbb403f5e0a1a00dada4e0d400dba00da661a1a664c4c669e0a1e0d1e27fe2e01e21e27fe1e3bd994201e20e27fe2e70072001e24c42df25e27fe3bd400121d00d24a24a262fe20e02227fe27fed27fe46443e60044d6642df1e64640e6462e41e63553d440332e43e042df3b2be15fe01ee4c1d001200d00d00d1e15fe2e04a2413f24a2d22d22d01e15fe1e4cd99d20e02e4c22d22d01e15fe1e6003cef2001e2443e15fe01a22e4cd1e615fe15fe3660d6d15fed6ba660e46d04e4cd5e600991e0d6642cf6615fe15fe60a0e6424f60622402f001e0a1e0440e62e0441e0d660e0a0e40e02e45e0ad2e02e43b773b443e004ee5ce8be06e53cdf1e062b4f61caf5e0d2e52a2e51aae0d0e04a0e0da0e01e302e5d2e0d5e60e02b8f2e61e566423f040e06640cf6401f3e0d5504fe04fe0e51a00dada001e4baba660e04e345e377d42e34404d00e30e4d04113e40e0662e33c5f0e32e43e002ee10fee35e15e3d34a2e1d6e15e3002e1da1da,0xe62a0e6439f1e62a2a10e611444a0e457fe42e635532e5b477f440330e0d661a1a0e6d44413f44d4462fe1e43e6cfe2e6cd1e66cfe6cfe3660d6d6cfed6000e60eba479f6ba001a1eba6e600baba0e6d663ebad4e62a2a10e61102eba5afeba0e61e0a4e00e43e0ad00dada3e0440e022e00e4d071a01a2e0438f041e0a0e40e02e40e0d44d442e01e19feddddd2e19febad4dba41e19fe46ffba4ba462f4dd4dd43e19fed46af4dd40eda9a457f744df9a71e19fe3faf9a79a393f79a9ababaa2feba9a9a49a9ad7d1a7744af445f4437f42ff42e19fe4427f3c4f4422f41ff440ef40eba406f449a9ababa4a4a1a440eda00e53e01e5d0ba041e022e0991e01e5221e01eba3e0d5504fe04fe0e5d00dada1e00eba70e01a0e0d41e0d61e044e34400e4456f44cf42e34404436f00e30e40e32e40e0663e3da0e3d0e30e4d730e1a33d41e3d41e321e36602e3da0e3d5e31eba0e349920e31a31a33d37009902201e322d363e3d341e31eba0e00e53e01e5d440e04d0e0d0e0d5504fe04fe0e5d00dada1e0440e042e00e4d071a01a2e00e50e40e02e40e0d44d442e02e0ad1e3b3e22fe1e0d2e22fed2e3b1e91e22fe1e3bd99d900449f6642ef6001e22fe0e1a007600415f699bbfe70e1a1e22fed4e3b007d099ba7ba99004e3b2222fe22fed22fe76670e1a1e671a71a0e71e1a71a01a9972a0e6435f1e62a2a10e61106,0x45eea021412040e1a9c9c6e1a0e0a2e0497f2e2cfe1e21e2cfe0420045af2452f221e2cfe00720022bff2dffe22044bf66433f2001e2cfe00460041af0e4bdfe43eda2e2cfe0a0a494f0d00d0e2477f2001a21a022001a21a1a0441e0a6e0488f047ff00451f09b9b2e02befdefe1e043df0432f2e0a3a3a1e0419fbbbb7cfe5e0ad00dada2e0d400dba00d700e1a00d41e0d61e03000e56e047ef0e62e092e61e5221e062271fe1e0d5504fe04fe0e5d00dada2e04baba6600e60e0141e0163e02e3494f00da1e00e38e033006647df01e62e0450f0e62e0990e03e34e043cf0e61e3221e0622bcfe003e0a7e0d5504fe04fe0e5d00dada3e047cf04ba0e03a3e0d071a01a02bdf22bf5e0a3a3a4e0d04d060e0418fbbbb7bfe0e0dfcfc3e0495f0efc0e048df487f01efc47bffc03300459f453f44ff6a06a2efc0e033006a2bcf2b5f22af6ad3fe00446f441f43bf431f000e6a001e300417f40ff8a40df8a407f70fe405f4e0a1efcd304fe04fe55353553553553355330e28fe2e0d1e28fe004486f01e28fe03300458f744ef3c01e28fe00330042bbf7ddfe3c404430f01e28fe0428f03420f300416f0e452fe41e0d0d002e28fe30edad0e446af3000e3c077003c3c1a1a0443e0a4e02eba0022e0995e0a221e01eba5e0ad00dada3e00ebad700e1a00d41e0d61e0220a2f0a2fd0a2f4662e447af44003e6002baf40,0x3aae04d4f4d0f01efc033004bff0e6a007e6a06a6ae6fe1e6a00e6a4bdf0e6a18fe6a6a000e30e6a4aff0e6a8a0e6a8e0aaaaa5535354e6a3350e6a22e0222e00e200221e04baf223e0a20e01e26e3ad00dada3e00e2d221a1a0e21a1a1e0d21e0d0a6f02e4003e6002c0f4e2112a2a0e401104abf224a4a4e23552e40330e0d221a1a0e21a22e9fe22d221a1e23e7a1e63220d2d7a3e2660021e9c6e6009c1e2d223e9c1a222a0e24b9f22e7a0e601104aaf224a4a2e2001e22e3a5e0441e00e2000e2d221a7e3a0e40e02e20e01a22d226e02e522e00e2003e22e520e08e2d55aaaa0e5d00dada1e01e200e20e01a1a1e0d21e00e30e44bef2b00e2b0044044b8f00e30e40e32e40e0222e3d33dada1e30e4d734e2b1e3d41e31e29e3000e320e90e21a1e2d22003e22e32d223e31a220e34e21e04e52d0e0d0e0d55aaaa5e5441e00e7b000e4d01e7b2e00e50e40e02e4001e7bd03e7b9e0a1e0d0e0a5f3a2e02e23a3a0a2e9d2006e1a3b1a1a02e1a4a9f4e1a2e3a3e3b0023a0229c29c220e02eaa0a0aaaaa3e0a01ee3b13a00123e0d0a0d3a2e04a2e9fe24a2d2d22d0e23a3a0a2e9d200bee1a02e1a03ee0d2e5ae87e005ee1a5e0d2e52ade5d0e04a0e05e1a02ee108ee3d6e35e15e34a2e1d2e100ee1a3e11e1a2e12e1a7a22d5eead22ddd7ad7ad1eea2d2d221e7a3eea24242d03ee1a9c3e1a02d2d202121eaa1,0x6dfed991e9a6e900d993e9ad4e92a2a10e9112e00e90e9a44df99a000e9a992e9abafe99a23e89e02e7a1e80e04e23e022d21e01a1a1e02a0e0d0e0d882a2a0e8d004c4c1e00e2d221a1a0e22b4e102b2b42e1d2b2e14a2b2b402111e2b02b2b44cf002b1cffd2b12e2b9e1d000e100d2b12e2b24e11e90e11a1a1e1d26e11e97e13e20e14e2991a1e2d2200227b3e82e0d7b7e04a7b7b41e82e02d7b02e7b1e02a0e0d0e0d880e2a5e0111e7b3e07b1cef2e7b0fee06a6e06a2c5f6a1ccf02ee04e5f0e08a0e01cfe0cee12e00e2002e23e5a6e04e4f224a4a1e25e0a0e70e04e20e04a22d220e01e0a3e026e0d071e0a0e76e06e73e0a4e7f00dada4e04e3f400e4a004e1f41e0d7001e70cee0ae0ad2e0be0a42bf2e01e2ce2abe04a0e04e1f0e01a0e03b013ee1be05e5111e01e25e0d111e2a9e52e100110011001105ee0be30dee82e01e17e01b3e12e01e1000e11e01e2de2ad1e2a2e07e2ad0e4d40011007e2a2e611022c4f2294fe2de2ad41e0d2001e12e082fe21a21a22c24e04d1f000e9b00e3a002c3f3a6e0a3a1e04b1fbbbb6e3ad00dada2e0d400d200d3a3a4e9b1e0d3a1e024e03e6003e20e50e60e06e2d55aaaa5e53e200e20e01a1a1e0123e00e3ae03e22e1b2e01b3e600220e03e34e00e30e60e04e236e0d55aaaa7e5421e00e3a0e0d3a3a1a0e3a2c2f3a6e0a3a4e01a3a3ad3a3a0e04b0fbbbb0e,0x5ee3d0e14a0e1006e1a14ee830fe2e0d2e52a2a02ee06e54f4f3e0d04a4e06e502ee1a5e9b1e2a1e9b00517f1e2a2e0db2e9b1e2a504f004fef01108e9b451f2e9b02e9b1d6f9b9bbe2a1b5e2ad9b4e2a23e12e0119e05e23e022110e00e11e01b00d110e2a4e02e20e11a1a0e22e1b30fe01b1b7e3efe5e61e3efe0e2a3e1b00516f0e3efe12e01e26b0e1b0e22a2a12e91102e1b0ae1b450f2e1b02e1b86fe20e03e102e29e19e02e13e02a4e09e22e1b004e1b3e0226a1cfe6a02e6ad6a0e0112e6a00d00d3e08a2e6a50ff6a050af507f0503f004fdf01104e6a03e6a44ff2e6a02e6a9dfe6a52e6a0e1d11d2e0a2a2a8818182e6a73e13e0d3cae0bc3c3c404fcf1e3c1e044ef03c003cd4fe0e02e3c9e12e02210e02e3c73e82e01e89e0300fe02e00fe1e02a0e0d0e0d880e2a3e003fe00fe00fe40d201e00fe3e02e00fe0000fe00fe1d2f7a22ca2e97a7a4ca22cadd7ad7ad49942509f2506f221e7a2e9424caca2c25bfe2caca121eaa14d204024faf40214120410ee1a24e2a3e612202a2d2a4a1e2d5e9005e600221d1f224a221a221a222c1e20e2a2e60110e0d221a1a0e21a224a221a225bfe2e28e2a5e6122012202a2d0e2a4a1e2d5e9001a1e2d7e600221d0f1e23e7a1e93220d2d7a7a1e1c6e9003e299001c1e2d223e1c4a222a0e2d22e7a0e90110e0d222e1c773e6dfe2e4cd1e96dfe6dfe3990d9d,0xe20a27fe27fe2444f661e3b0253cf4e2435f2212a2a0e60112e219ee0d2e52a2a02ee0be5d04a4e08e53d0f3e02a00e13a3a2c8f3a1d8f5e0d880e2a6e0d21e3a0e03a3a1e00e3a110e3a1ddf3e3a1e053ff021e010e3a52df3a526f00113e600220e1b0e12e6d02115e23caf2e11e6112e23e002ee1de307ee15e34a2e1d5e19b115e3002e12a12a4e1395f03a2c7f3ad5fe6e10071e10e211d2e3a454f01e3a2a1e3a398f03a3a1dcf9b4e3a00d0e01e153bf03a3a52cf3a525f1e00e22e01e21e85e0d04e2379f00d880e2a4e02e23e11e3a2e93a3a43a223add3ad3ad49942d2d0e23a3a4d0e4d99424021a21a20212545214d20402d4021412042cc9fe26e3a99423cff2394f22c6f2219cf21a22a21a202d3a1e95e3a2e91101e21e92397f2264fe221a1e204e3a2e93a23a252bf0e2c9fe224a1e2d0aaf4e671e20aaf7a7a2e6d2d2d224a2e229af2212a2a2e60110e2d222c22d7e3a3b0e9d0e91101e91e21e92396f1a1e22a1e21daf23e3a2e93a23a2cafe0e24a22524f1e2d0a9f4e671e20a9f2c2c2e6d2d2c9fe0e2d1e2188f22d120e2a3e60110e2d224a222e0a51ef5e4cd0e0a3b44c4c1e0a1eaa0a0a0e1a1e0518f0a0daa0513f2e4c140016002e9aaaa41e4c4fff44a4d44a44faf9949009ee1a02e1a29e0ad2ce0be2452f6600225e4c3b3b24e0a2e02e20e01a1a0e20fee19e34eef0be1a2e12e1a2e1,0x39f52ff8a52ef8a529f99fe527f2e11e8114e0702e7458f7700319f75e12e02210e01a1a0e73c3c1e15e04bcbc42e13e00e11e87e0d880e2a4e0d200773e01e70e0318f700fe00fe1e88e03773770e0403fe03fe0e7d2a3e9003e600221e1f1e20e2a2e60110e0522f221a1a2e20e2a2e60110535f224a4a2e21a224a221a222c0e24e2a3e612202a2d2a5e9001a1e252af5e60022d7fe221a224a221a222c1e20e2a2e60110534f224a4a2e2d0adf3e90e02e700317f4e2112a2a0e70110e0d221a1a2e23552e70330533f224a4a2e24a22d22d224a1e20acf0acfd0acf74e9002a0e9d1e92a2a10e9111e02e7457f7700316f90e71a1e7bbfe779935532e3b445f770330532f994a4a0e9530f77d77d7762fe1e73e80e03e22e03e2d882a2a0e8d003b3b1e00e2d221a1a2e21e84e02e22e0d22d220e00e120e12b2b04bef456f00315f1dff5e17000e100d710e1a112b2b1e140041e144a4a42e1d12d13a8e11e91e1000e10e21e91a1e2d22001e20e12e9d223e1d220e14e23e82e022a0e0d0e0d880e2a5e00e17b7b2e0314f1def0e0720e07b7b1e85e044a4a40e0d02d03a2e02e3ad7e3b1a43b3b1e0a54560a0a3b444f41e0d0a0d3a2e0140016002e93a3a2e44a4d44a4530f994905e3a1e3b43ff2e3b3e0760049946e3a0e7d3a3a6600e94e3a455f661e3b3e0993e3a1e3b444f661e063a1e90e6d0abf223e6001,0x7007057cffb0077b01e07fe4c1f0e745df70077b0031bf7bfbfb8efe70054bf7dd005e07fed71e045cf700177b7b0061fe3b6f1efb174e04e5fbd0e0d0e0d5507fe07fe6e5d2e044007b7b4e09e544a4a10e7b007e87e04e524a7b7b4d0e0d0e0d55aaaa6e590fe7b02b2e01e41e7b0e012ee15e005ee1b06ee0567f6b3e1b0aee001ee6a0e0575f2e0fcae056ff56cf1e0566f8a2e6a0eee125e00e2002e24e5a572f00dada4e056bf224a4a1e22e0d223e0a23e04e1c4a22d220e03e0a5e022e05e0a224e08e9a3e0a571f00dada4e056af400e4a00568f41e0d93e9a5e1dae2a01102a2ade1a5e2a2e0d0d1e1a02ee2a01ee06e0ad2e0d4e007ee1ace2abe04a0e0568f05e1a06ee11e2ade17e005ee1a2a7e0d111e2a9e52e100110e05e1a08ee101ee01e2a02ee12e01e14e00dee1ade2ad1e2a2e02a2ade1a5e2ad00d01101e1ade2ad1e2a2e0de2ad21e0d4001e1002a2a07ee1ade2ad21e0d4001e1008e1a00ee2ad00d1e2a2e0de4a03ee1a5e05e245af6600223e0a2e02e20e01a1a2e21e2a549f665e04e21a226e3b5e10e22e01e2d110e2a4e02e20e11a1a2e21e14e00e13e22e03e10e02e1ae03e201e202e22e0220e03e10e00e1b1e14e00e15e2ae0562f561f0560f0055cf011001e6a004bff6a00459f453f00110031af6a2c9f6a1e2fd6fe5e0a2a2a881818818810e6a548f545f1e0446f544f001e1005,0x11ee05e5d6e05e545ef2e04bcbc44e005ee5bcbc0e30e01a0e045cf015ee89e52a2e0d2e0d2e52a8e533e09e5403fe03fe400d01a0e024ee8de0be32e4a3e13e08e54e1d001e16ecb4a4a444a4a4457cf2b1e06e30e4ad7b7b10e82e01e51e0d1e07fe3e0dddfb01e07fe]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1597 [0x3083d154759230154b8088dd230154723c9e01547e823015b87ba230154b80823015b8997230154b89908623014b87f8230154b80823c80154b808f2d23015476250d30147cdd2301547b72f2301547230093f1547b3d2301547e87923015408ba792301540879230154990879235a015408679230147587920154723015492d72cad3015472303ae15475c23015475920830547e82083015408ba208301540820830154990820835a015408620830147f82083054758208015475820830154082080154b8720850d301540845d20830154089c23015479c20830154082301544a7208301544a082a7e08301540871d230154771d208301540896d208301540823011d15472083011d154082ffd083015408e2d2083015408a92301547a92083015408208351d0154086820830154086ca23014758ca201547ca208015472301540ce72308d014623ec054623ec01547e6d2301547591a230154081a6230147581a230154081a20830154081aca20154709d2301547230154ebe723074d154796d23015479b23015471a9b230154081a27f2f30154085923021d154088de230154723031e1547623021d14795d230154762c930147582c901547582c930154082c90154b87792c9015472c908015472c90830154082c9021d1547c0d230156c0d2c9301574cd2301547230151b62301541b72c930151b7bb230146bb2c930147,0xb0d623014762352d0147ac62301476200e301477ee6230147623e23f01470dd623014763fd2301479ee623014762103f30147dcd6230147f862301479bd2301547230154c1e7257e3015474fd23015475923c80547623c801472de230154723015462e72a2301462a23c80147f823c8054749d230154767d2301547a6d230159976a6d230147254d30546254d3015472513f301547230373f1547f3d301546f3d2301547efd30154658592301540858ba2301540858230154990858623014758f8230154085823c8015408230c1d154758230c1d154089c58230154082343d01547582343d01540809d582301540823070d15475823070d154084cd5823015408ea230154758ea23015408c4d582301540858203d3015408aa58230154082]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1495) (nx := stop_x_7) (dH stop_P 1421 5991 [0xd11d3e3de4a2550f24eff2110e7a114c6f0e7465f721e173e4a1154ef2d21e11ecb11d21e3463f7021e1078e4a0cee08a8a59cf2e0598fde01be031ff8a8a9efe00586f06a03ee521fe4e518ee0de86e0585f1e04a4a4e88e0d3e02a02a00d4d4002e4a2e85e04a4a2a0e0591f0e0590f880e2a4e01e44a4a44584f204a4a1e85e0d0445e12a440e0d7b7b44a7e817ee00e12a03ee04e4a5e86e0583f11ee0596f06ee0ce51c5e04e54a5e03e4a3e06e506ee03e54a4a3e0d3e0595f08ee0dada4e05e5462f2e04dd40e09a0e00e55e01e50e4a4e04a4a1e00e50e41e0d01e459bf0e0594f0e058ff550afe0afe0e558cf00dada2e05e3dada2e0444a4a44d7b4479ace00eee301ee0d16e09e35e01e5d0e2a3e51e2adb00d01101e2a4c4f00461f011031efdbdb1e5f09ee2a0eee5dbdb58ef2e52ade51be54dbdb40057ff057bf06ee031fe6e011ee8be09e51e231fe0e0d2e52ade50e1d0e01a0e00e82e01e51e0d1e31fe3e0d6b01e31fed6b00dd0588f6b00dd01e31fe4c3f00460f03d1f3a1f031df6b6b1e4fde820ee01e12a2e0d06b4e89e054bf01a2e054df04ecf4e85e01e20fee000ee56b6b2a0e058df551e31fede5588f3e09e546b6b40057ef057afde0d8a08a00d0110054cf4ebf04c2f0045ff011031cf8a8a1e3f5e0a1e11fe110e11fe151510cee08a8ad2e0dde01be048a8a40057df0579f06ee52a4e5,0x1e51e0d55d53e0dce4a00556f24f5f220e7a2e70072003e4a00555f2d200121e517d21e046cf7001712008e4a4e00e4000e345e15b8f333e00e47220e36e12e402b2b40e05b7f11e002ee12e38a6e15e3321f8a8ad8fe09ee1be30e05b4f0e16abe12e400e44a42a0e15b9f3e11e40e10e05b2f2214a4a0e12e4d044e1d2b2b43e02a440e144e344a442e4a004d00e30e4d045e3444a4d2b40992e35b6f33dada2e36e0dada1e379a9a311ee112ee004ee359df00eee16b115e37e19e31e2104ee30e0d0e11a05ee15b7f100dee16e04a1e1d5e11e95e1552f11a8e11e61e11e22e1d9e3d0e3011ee30e0403fe05e3d34a0e30e02e30e074f2f01e34c9f2e31a2e3468f2e3403fe03fe40dee15e37e15e346af2e34bcbc42e100ee30e0d0e11a5e17310e32e1d11d3e31d0c11cbcb173370c11587f1553f74f1f2b0e1cbcb114c8f0e7469f72b1e17320f2b0c0c6efe711552f7dd1e11ecb11d71e3468f72b2b1e10706fe360f1e0c073e10c1e13e3441e19e344a4a02e18e3587f1e12b0e10e2b0e123e16e3d32b0e1004a4a4113e3442e18e37b17afe2b12b3e10e06e12e05adf5e31e20e14e23e32e03e15acf11e06e20dee1be4abe11e61e11e2ae11e05acf6e14e4a0e11a0e154ef3e1d9e3d0e3013ee309ee4a0e09905e3466f31a2e3463f2e31e4a8e102ee38e8a3e18a2e11e36a2e15abf2e11e8a11ee12210e32e1,0x3dada2e3d3e33e901e9da1e95a2f02e91e3990e01e35eaf01e9472f9a337327f95e4f995cff00e53e046e00e50e41e0d00e4d0e0d0e0d550afe0afe0e558cf1e01e3be7220b3f0b3fd0b3f4ab661e45cdf43a2240b3f3a3a0e4d4d0e4991e70e9a5d6f42e9ad044d940a0a5532f3f440330ea44ea1e71e12fe9d1e8b3e12fed99dd2e12fed2e8b9d9d991e12fe2e95bbf959ef9a9971e12fe3e8b9a79a7322f9a9a79a9a141f70955af7d9075e12fe5e8b0d171d073e8b0e9a8b8beab9fe79912fe12fed12fe75e95a1f2e97970e97971e9471f77326f40e7d0e7b9fe770e90a0a5532e8b4a7703301e8b0e9a5c5c1e7220b1f0b1fd0b1f73e95532e5c4a0e93304e95a0f4a1e9a5e93a3a70e97978b3e9470f42e9a0e71e9a5cef774ea0b0f0b0fd0b0f4ea4d1e45ccf4d4d40b0f08fe08fe0e4d4d0e4991e722ef477b9fe77d770990a0a553bffe440330ab441a1e708ee08a00ee01e8a5e05cbf2e0fc3e02e8a5c4f0e06a07ee511fe0e511ee803ee05c9f8e05c2f4e4a4e88e02e20e13e06e506ee03e54a4a8e05e546ff2e0d99dde0da4e032e09a005e81eee001ee4a9e0555f01a3e04f8f3e85e01e29e05e0a1e21fe11ce4a11558f4f7f04ccf0046ef011015511e4a5e8d55d52e01e52e0dde4a0557f4f6f0d55d03d2f3a3f0d00d1e4a8e05e509ee05e5be00aee4a2e01e54cbf2e046df2e01a2e046cf01e4a0e82e,0x79a9a44a5b4a6e3ffe004a4a3e6cd1e6c3e3ffe1e4a00d00d00d0e3ffefa0d0e6c3e00e90e0afafa0a0e4a005eff9009a0e4a4e6fafa0a1e6c479f663d5f6065dbf995afe5d3f1e0a0e03e92e03e0a5f4f00dada4e05b5b2e05fdf991e0a0e45e05b5b05b5b441e0444a099449940a0ad3e0a3e0d2e92e0604f995e0a991e00e900478f329f93a995d2f3e0a4a00dada4e0da994a4a996c6c99d700d9a009e0a1e0d1e29fe2e01e20e29fe2e40042001e21e29fe1e5b477f667201e26c5f6f25e29fe5bd400121d2e0d21a21a262fe0e229fe29fed29fe44e900d995f6f1e94940e949006e7993553d440332e03e75f6f5b2be16fe01ee6c1d001200d00d00d1e16fe4e02e6c22d22d01e16fe1e9005bdf2001a255af21a2d2255bf224e9f01e16fe1e6c476f663d4f201e2443e16fe04a22e6cd1e916fe16fe3990d9d16fed994e6cd5e93e0d995f5f9916fe16fe90a0e95eef90e09a990e79475f0e6995d1f1e0a0e01e96e0d990e0a0e41e05e0ad3e05b445bbe7ce808ee06e55bcf5e09e5324f991e9f5e0d2e52a2e54aae0da0e01e3d0e01a1e02e5d007e94e01e5995edf044e0474f328f95e5f995d0f1e0d550afe0afe0e54a00dada001e40e04e379a9a044e34d1e40e04d00e30e4d042e36e70992e35b6f1e31e03e702ee10fee35e15e3002e1da1da4e159ff2e15e3473f31a2e1d2e1323f991e8f90e31e91e34a3,0x2fe0e25e1f77bdfe40eda2e32fe0a0a61bf0d1e04a24a022004a24a4a044d0e2445f21e0a7e0611f0dbdb6e0601f05faf2e0abbbb4e04fef047ff32df233f3a5e0f3a7cfe3e0ad00dada2e0d400e4a00d41e0d91e0d700d9a003000e54e01e96e01e5224e047ef0e69971fe00d550afe0afe0e5d00dada1e09900e90e0141e0191e079a9a0e02e361bf00da1e00e38e01e92e0610f0e95e03e34e0600f0e91e3224e033009947df0e699bcfe3e0a7e0d550afe0afe0e5d00dada4e0bb3e0d044a04a6e0abbbb4e0d04d093e047cf079a032cf232f3a5dff3a7bfe0dfcfc3e061cf0efc0e0617f613f60ff8a08a2efc0e0331e0609f605f5fff5f9f000e8a001e33e055cf4fdf01efc47bffc033032bf325f8ae1fe8a1eaf6a5e6f5def5d7f6a5d5f70fe5d4f1e0a1efcd30afe0afe0e535535533553353530e2afe2e0d1e2afe00616f460efbc01e2afe00330e045f8f01e2afe05f1f035ebf33e074fcf01e2afe033032af47230fbc445ddf7752fe40d0d002e2afe3dada0e00ebc04400bcbc4a4a044d0e73c4f32e0ad1e5b3e23fe1e0d2e23fed0e5b0e060cf995f7f6001e23fe0e4a0049001e61e23fe1e5b47af663d6f6045dcf9957fe40e4a1e23fed4e5b004d1e03e5b669a49a662223fe23fed23fe490e4a1e944a44a0e41e4a44a02a0e95fef1e92a2a10e91100e9444a4a449944a4a3553603f442e5b0333e06e5b,0xf12ee05e5115e09e51e25e0d111e2a9e52e10011001100110e008ee110ee06b3e12e01e1000e19e82e01e14e01e2de2ad1e2a2e07e2a2e91107e2a4cef0e7482f7001100332f0e27efe2de2ad71e0481f2001e100cafe21a21a22c28e00edb00ebb0e0504f331fbb6e0abb3e0635f3a3a4e5ad00dada2e0dbbbb2edbd700d2004a4a1e0dbb1e024e03e9003e20e50e90e06e2d55fafa5e52200e203e24a4a1e0123e00e3ae02e6b2e06b3e9005e20e03e34e00e30e90e04e236e0d550efa8e00ebb0e0dbbbb4a1ebb720330fbb6e0abb4e04abbbbdbbbb2e0634f3a3abbae063ff0e8a007e8a0e0560f503f01efc033032ff2e8a00e8a63ef0e8afc8a8a000e33e8a633f0e8a6a0e8a5e0afafa552e8a5353553350e8a9e0a1e0d0e0baf5a2e02e25a5a0a2e63d9f2006e4a5b4a4a02e4a62ff4e4a2e5a3e5b002bb0221c21c220e02efa0a0afafa3e0a01ee5b1bb00123e0d0a0d5a2e00bee4a001a255ef21a2d2578f22501f0e25a5a0a2e63d8f201e203ee0d58e0de4a7e0d2e52aae55e4a4e09e51e4a00d01a0e002ee108ee3d7e303ee4a3e11e4a7e15e31a2e1d2e11e4a7a22d5eead22ddd7ad7ad1eea2d01ee4a255ff2500f221e7a3eea27271c5e4a0255ef2d202121efa175eea021712071c1c9e4a0e0a2e061ef1e32fe00618f2612f221e32fe00420e060df995fbf2001e32fe00492e01e21e32fe072032ef22e,0xa0a0e4a1e0659f0a0dfa0654f2e6c1400160009ee4a002e6fafa71e6c489f41a4d61a6484f667601e4a29e0ad2ce05e2612f99005e25e6c5b5b24e0a6e04a4a4e20bee1be4a7e19e339ef01e4a2e105ee3006e4ad0e11a0e114ee831fe2e0d2e52a2a02ee06e59e4a4e06e53dbf3e0d01a0e01e4a5edb1e2a1edb00658f1e2a2e08edb611f2edb009b2edb1e2a4d1f00488f01101edbd9fedbdbbe2a6b2a2addbae2a23e12e0119e01e23e03e2110e00e11e06b00d110e2a3e02e14a4a4e22e6b31fe06b6b7e40fe5e61e40fe0e2a3e6b00657f0e40fe12e02e6b0ae6b610f2e6b001e21b0e6b0e22a2a12e61101e6b88fe20e03e102e29e19e02e13e02a4e02e6b004e6b3e0be28a1dfe8a02e8ad8a0e0112e8a00d00d3e04e8a03e8a60ff2e8a006a2e8a650f8a0561f507f04d0f00487f01101e8a87fe8a52e8a0e1d11d2e0a2a2a882e8a818143e13e0dbcae01ebc1e060ef0bc003cbcbc70486fbc1eef0e02ebc9e14e02ebc022143e82e01e89e0303fe02e03fe1e02a0e0d0e0d880e2a3e01e03fe3e02e03fe0e000fe03fe03fe70d2003fe1edf7a22ca2e67a7a7ca22cadd7ad7ad7667de4a252af2505f221e7a2e67273e4acaca2c25bfe2caca121efa17d20602484f6021712078e4a00ee08a0bee01dfebe0333f8a8a1ebf0064af06a0dee10cee0ce0a5f4f2e09e0a483f2e01e2ce2abe04a0e05b0e01a0e0481,0x14001606e5a1e5b603f2e5b3e049002e65a5a2e71a4d61a648bf6676049946e5a0e4d5a5a664e5a615f441e5b3e03e63e5a1e5b608f441e045a002e6d0bef3e9003e20a29fe29fe2608f441e5b02676f4e25fef2212a2a0e4011003e216ee0d2e52a2a02ee08e55bff3e02a014e0be5d01a0e0336f5a5a1f3f5e0d880e2a4e01e5a0e05a5a1e01e5a1e0d25a5a1f8f3e5a1e0679f021e012e5a66cf5a666f113e900220e6b0e12e4d02115e25b9f2e11e40e103e20e002ee1de306ee1db115e3002e12a12a4e15a4f2e15e31a2e1d2e1335f5a5a1f2f6e10043e12e5a614f01e5a2a1e5a5a7f04211d5a1f7fdb4e5a00d0e01e1675f01e5a66bf5a665f000e22e01e21e85e0d04e2591f00d880e2a5e013e20e11e5a2e65a5a75a225add5ad5ad76676e5a66725bef25a3f2522f2508f0e25a5a74d3f0e648cf66727334f0e219bf2024a24a20212575217d2060248bf6021712072a21a21a2022c1a3f2d0e5a1e625a6f3e61f6f225e5a2e611bbbb4a0e200e23e5a2e6bb2bb0e266af0e21a3f221a22d0bdf4e941e20bdf3a3a2e4d2d0e2d221a0e2304f2212a2a2e40110509f1e22c22d0e5a1e625a5f6e5a5b0e6d0e611004a0e22a2a4e61f5f1e22e5a2e6bb2bb0e282fe0e21a22664f22d0bcf4e941e20bcf2c2c2e4d2d0e21a3f0e2d2218cf22d120e2a3e40110535f1e21a222e0a65ff5e6cd0e0a5b46c6c1e0a1efa,0x403fe0be30e0563f510f09e3403fe03fe400e3d08ee32e0d0e31a5e3d07ee30e0684f651f08e300700fe0de300fe700fe700e3d0aee3d0e34a0e30e00aee1be6b9e15e01e2be09e6b688f1b01ee08a08ee01e8a0e0691f2e0fc7e03e8a68df68af1e0687f6a18ee1d4e2a9e4a5e2a1e01e4a5e2a01101e4ad00d02ee2a04ee003ee4ace2a9e04e4a6e0a4d7f2e0491f2e01e4a1a2e0e8fe006ee11e2a7e101ee4a2a7e0d111e2aae55e4a4e09e51e4a01e10e008ee101ee01e2a5e107ee4aae12e01e14e01e4ade2ad1e2a2e02a2ade4a5e2ad00d01101e4ade2ad1e2a2e02a2ade4ade2a4d6f21e0490f7001e1005e4ade2ad21e0e8fe7001e1008e4a00ee2ad00d1e2a2e0de4a03ee1a5e03e2618f44001e23e0a6e04a4a6e21e2a683f445e04e24a226e5b5e10e22e01e2d110e2a3e02e14a4a6e21e14e00e15e20e03e10e02e1be01e202e22e05e20e03e10e00e6b1e14e00e15e2ae01e8a0063ff8a00617f613f00110e0562f50af04d4f0048df0110337f2cdf8a8adafe1f4f5e0a2a2a0e8188181810e8a682f67ff1e0609f67ef001e12e0673f66ef6a66df6a669f99fe667f111e8114e02e4616f440e042ccf45e14e04a4a0e40221bcbc1e17e073c3c40e13e00e11e87e0d880e2a4e0443e01e41e0d20e7fe403fe03fe1e88e03443442e0700fe00fe42e0ad7e5b4a45b5b1e0a54560a0a5b608f41e0d0a0d5a2e0,0x5f0ae304ee0a24fe1e51155115511553e101ee89e5d2e8d803ee513e85e533cf8a8a204f55d56abe58aae503ee0a7e15e31e8a8e18a09ee0a25fe25fe2e8ad0e16a3e105ee8fc2e5d5de85e53e8a2e85e56a2e5d2e8aae53e8a3e503ee0a7e15e333bf8a8a203fae10e8a05ee0a58fe0e10e5d0e16a3e1de81e57e89e56a2d2f6a202fd2e8d803ee5d0e58a0e5100ee56a6e503ee0a5e16e32e6ace16a05ee0a2bfe0e1d0e18a1e6a2e1de81e5be8fc2e5dae58a0e5d4e85e57e6a01ee53e6a1103ee0a5e17e36a2d1f6a201f00ee10e6a01ee0a47fe0e1d0e18a0e152e106ee061cfae0495f2e033af2d0f268f65fe04ee1ce01100110011008e10fee05e361bf6e05e3494f2e01e27e15e01100110011000e10e02a4e1d02ee512ee11e04e15e561af02e11e04e15e5493f2e01e20fee03e500ee00aee513e05e5492f2e04bcbc400d01a10ee05e5619f8e001ee53c73c72e00aee5d0e04a0e00e11bee8697f00ee8694f0e0447267f4003e8ae02a27ee01e3de01e30e0339f2cff266f73fe7e31e24fe8e311ee89e09e51e20e0d2e52a8e5d0e04a0e0d0e01a0e05e821ee01e33e0653f3e86e01e33e0512f009e31e2ae0685f652f01efc01100564f511f01efc0110338f2cef265f1faf5e0a1e26fe0e515151511bee01e3de01e300447264f4ae31e24fe8e30eee07e35e07e30e0447a3fe49e11eda8e02e3d07ee30e0,0xee0655fae0514f7e033ff2d5f26bf207f5e802ee1d2e0fc2e03cfe0e0dd1e0d8a1e0dd1e0d6a4e18e8be0abe86e51e34e86e51e30e533ef2d4f26af206f009ee3ae16e0a61df2e35e0a496f2e333df2d3f269f2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 434 [0x23f0d015472309a1547208e301547ace59230154089c592301540896e2301547bce59230154088c5923015408b2e230154723018be54776d230154766d2301547231c0546231c0154728a0154628a3015472dad015467a3015467a2301547aad301546bae82301572301cc46ba2301cc4723051e15472123f3015479e2f2301547230593f1547ba230159972423f301547ce2f2301547235a0159973b23014669d230154722d230154712d2301547596230147623031d1476e8230147ba62301476230149976235a01476230f5d14790d623014762301436d7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1495) (nx := stop_x_7) (dH stop_P 1715 1404 [0x14a0e10e006ee87e311ee82e01e3ce82e01e34e049942aee31e21a01ee0111e01e10eee06b5e800ee031fe7e802ee017e85e01e200d01a0e011ee8ae01b5e89e01e22e030fe7e802ee0d0e04a0e00dee1d03ee0ce56b3e0ce51b0034cf2e2f278f216f9e01e2a642f00623f01101e2a4daf0049cf011034bf2e1f277f215f6e2acc9e2a0cee0ae0a622f2e09e0a49bf2e047276f44e005ee54a0e0620f0e01a0e0499f0de2a6b6f0e2a3e57e2a641f0e4621f40011005e2a4004011042e0f5a5a214f4de2ad41e0620f4001e12e0d5a1a41a5a212f4de2a6b5f0e2a3e55e2a700701107e2a4d9f0e749af700110034af3a73a213f7de2ad71e0499f7001e100d3a4a74a3a212f70bee061efae0497f2e0348f2def274f210f2e83e07e0ade08a0e0609f0e06a0e0446f6e0a16ee0d08a00ee0d06a4e0347f2ddf273f20ff0aee101ee0658fae0517f7e0346f2dcf272fa1fe0e0d2e0fc5e0dd1e0d8a1e0dd1e0d6a10ee116ee0345f2dbf271fa0fe04ee17e02e10011001100110e01e2a0dee01e13e0657f8e01e13e0516f7e0344f2daf270f20cf0cee11aee0d08a00ee0d06a0e0343f2d9f26ff20bfae114fe8e11aee0d08a00ee0d06a4e0342f2d8f26ef20af009ee500ee1656f3e0a4e1515f115e3341f2d7f26df209f9e104ee0a2a1e81188118811883e15e0a09ee11e58e0a2e11e54e15e5340f2d6f26cf208f08ee1,0x2a3e5b0011005e2a2e611042eaf99dbfe4de2a5e5b001e12e0d61a41a621ff401ee2a6bef1e2a2e05e2a2e91107e2a3e3b001100354f699220f7de2a5e3b001e100d94a64a921ff60e05e16bdf6e2a5e35e2a0110d00d5e2a0110d00d352f2e8f27ff21df02ee2a09ee002ee36e0a648f2e062bf2e04a2e0629f6e0a4e0f2e04a4f2e01a2e04a0f44727ef4de2a6bcf0e2a3e30e2a65bf3e2ad00d01105e2a4dff004a3f0110ddddde2a6bbf0e2a3e32e2a65bf2adb8e2a647f41e062af4001e1003e2adbdb8e2ad41e0629f4001e1008e2a40040110351f42e7f5a27cf5a21cf41a4d5a1a5a21af4de2a6baf0e2a3e3de4a5e2a4def004a2f01101e4ade2a6b9f0e2a3e35e2a646f00627f01100e2a51af3e2ad00d0110ddddde2a6b8f0e2a3e35e2a700701102e2a51af2a9b8e2a4ddf71e04a1f7001e100350f3a2e6f727bf3a21bf73e2a9b9b8e2ad71e04a0f7001e100d3a4a74a3a21af70e0de2a6b7f0e2a3e35e2a645f00626f011003ee1a15ee334ef2e4f27af218f19ee8111e01e16c4f0e08e0a2e12e14fe3e0686f65af11551643f00625f01100565f519f115514dbf0049ef011034df2e3f279f217f16ee19e09e51e20e02a7e52e10011001100110e00cee10fee05e5624f011e08e15e549df011e04e1499412ee12e405ee1d10e06e10e07e120041e11e211d11a14ee12007ae12e73e11e2de1d10e08e1d0e,0x5ee0d500ee0d2e52a2a02ee0be5d04a4e0be5d01a0e0356f2ecf282f225f12ee0a2aae0dbe3ae0a62df04a04a2e0d0d2e09e0a4a6f01a01a2e0d0d2e0355f2ebf281f224f03ee0de0a7e0ae0a02ee05bbe0a4a5f2e01e200d01a7e00e400223e0a7e04e25b221e0a65ff440e04e25b224e00e400223e0a4e00e203e26c221e0a683f440e04e24a2203ee001ee0a62cf2e07e0a7e01e2ae0a02ee0d0e04a0e03b7e01e2003e0a2e02e21e00e23b221e0a51ef440e04e23b225e01e2003e0a2e02e200e20e04c221e0a549f440e04e21a220aee0ae89e09e5699dcfe5e0d111e2a9e52e10011001100110e000ee112ee0be81e14e0ae81e18e0699222f01ee2a6bff1e2a2e07e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 494 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 300 [0x59230154723031d1547e82301547ba2301547230154997235a015476230146f8230154723c801547a6d2301547582301547230154b87250d301547792301547208301547ca23015471a230154723021d15472c9301547b6d2301547482301547230154a8730d2301547092301547182301547d923015478923015472304c1547f9230154788230154798230154723280154772301547]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 494) (nx := stop_x_8) (dH stop_P 278 2334 [0xe1acccc1e1add1e1adada1e1a0dfe1a1ad0e1a4a3e1a2e1d310e32e1d0e2bfe3e31dd11e2bfed33dd11d1ad1a11e2bfe1a33dd1e1ac3fe63fe1abafe1ab7fe13fe1d1d113fe15e2bfed3ea1ea3d10e1add4a14adb5fe10dfec3fe63fe2e1d311e47fe1a1ad0e1a13fe1a4e47fe0e1aea0e1ad1a1e1d0e47fe3e31a2bfe11dd11aaaa00bfd33d4a2e1ad1ad00bf00bfd02ee1a189f3e1a0e0dfe2e01e0dfe1e5cfed1e0dfe3e0dd5cfe1e0dfeda4fea4fed75fedd5cfe5cfeddd1a5cfe3e0dfed1aa4fea4fedd1a1ac3fe63fed0e1a6ffe1a129fd13fed5cfed75feddd5cfe13fe75fed0dfed5e0dfe75feda4feea75feeaa4fed75fe0e1add4a75fe4ad59fe75fe2bfedd1e3bfeabdabd1e3bfeddddd2e3bfedababd4ad4ad1e3bfed4aab4add4ad4ad1adde1a4a3e1a13fe0e1ad0e1a3bfe0e1acc0e1ad0e1aea0e1ad0e1ad0e1acc2e1a1e3afe8bd8bd1e3afeddddd2e3afed8b8bd4adde4a1ad1ad1e3afed1a8b1add1ad1ad4a1a2e4a13fe0e4ad0e4a3afe0e4acc0e4ad0e4aea0e4ad0e4ad3e4acc4a4a1e33fe5cd5cd1e33feddddd2e33fed5c5cd1a1ad0e1a13fe1a4e33fe0e1adada1e1add1e1ad0e1adae4ad4e4aae1ad9e1af5fe4a1a1a1ecceadead1eccddddd2eccdeaead4addd4ad1ecc4aeaead4ad4ad1addd1ad1ecc1aeaead1ad1ad1a1a4a4ad4a1a1a13feddddd13fed5eccdd1eeadddddddddd0e1a0e4a,0xa4a23ffe4fed4a4ad2ad0d0ddd02a0d11fed6e11fed0da0da0d00e4a25fedd0222f200f01e11fe1ecf00d5fe05bfe197f016af4a4a130f1a0dd1ad59fe000ee2ad2a2ad1e2a2e05e2ad00d01102a05ee1a8e2add1e1adada1e1ad0e1ad0e1add1e1ad4a4e1a2e2ad3b2a1e1cfe2add2ad2e1cfed3b3bd2add2a1e1cfed3b3bddddd2a1e1a2a2a1e1cfe1ebf1a3b3b1d6f86fe9bfe1a1abf1a98fec6fe169f1a70fe1a12ff12ef0e1a5e1cfedd1e3b1d1fddd1a8fddd96feddd4ad4ad79fed0e2a1a1cfe1abe1efeda2e1ad1a2ad4c2a1e1efed2e1ad1ad2addd2ad2e1efed4c4cd4a2e1ad1a2add2a1e1efed4c4cddddd4e1a2a7e1a9dfe2e1a97fe2e1a12df1ade2ad1e2a2e05e2ad00d01102e13fe1a2e2a1a00d4fe1a1101a52fe1af6fe8e2ad0e13feda0e13fed0e13fed0e13fed0e13fe4a0e13fe1cfe13fe13fe1e4cfe5edaddddd2e4cfe1edadddd1e4cfe1edadddd1ad5e1ada7e1a18cf1a1a57fe1e1a13fe0e1ad0e1a4cfe1a0e24fe0e1ada1a1ad0e1ad0e1ad0e1a4a3e1a1e18fedad1eda3e18feddddd2e18fed2edadddd1e18fe1edaddadddd1addd1ad1e18fe1a3edacffe1a1aaf1a18bfc5fe1a5afebbfe140f1a6efe13feddddd13fed5e18fe0e1addc9feddd17ffddd4ad4ad11ffd0eea0e20fe2e01e20fe1e0d1e20fe3e0dd01e20fed00d0dd00d1e1a2e20fe2e1ad1a1a9f7e1a13fe0e1ad0e1ad20fe1,0x6c6cd4e4a2a7e4a27df2e4a24ef4a1a2e4ad4a2a228f206f2a1e1ffed9fe6c6c1ddfd1fe1b0f19cfc8fe1e4af9fe4ade2ad1e2a2e02e2a4a2e2a4a0027cf4a1108e2ad0e2ada0e2ad0e2ad0e2a1dfe7e2a88fe001dcf011016ff4a4a91fe2a2ad2a1a0e2a1e4dfe5edaddddd2e4dfe1eda4ad5e4ada7e4a24df4ae3fea2fe205f74fe1e4dfe1eda1bef1aff19bf193f16ef2e4a2a0e4ad0e4a4dfe4a0e24fe0e4ada4a4ad0e4ad3e4ad0e4a1a0e4a1e0afedad1eda3e0afeddddd2e0afed2eda4addd4ad1e0afe4a3eda268f4a25ff4a24cf24bf2addddd2ad5e0afe0e4add25afddde5fed0eda237f226f204f9ffe1e0afe1eda64fedad0fe1aef19af192f16dfbffe4a141f4af8fe1addd1ad11ffd0e21fe2e01e21fe1e0d1e21fe3e0d1e4a2e21fe2e4ad4a25ef2e4a00225f203f01e21fe87fe001daf099fe198f01e4a2a0e4ad0e4ad21fe1e4acccc1e4add1e4adada1e4a11fe2e4ad0e4a1a0e4a2e1d310e32e1d0e25fe3e34ad4a11e25fe4a33dd1e4a23ffe4fe1224f202f11e25fe1eef33d6fe1bcf11c7fe16bf4a4af7fe2a1d1d12a15e25fed3da1da3d10e4a11fe23ffe4fedd1a11adb5fe3e1d311e34a4ad0e4a2a4a4e58fe0e4ada0e4ad4a1e1d0e58fe3e34a25fe03ee4a24af4a4a1dcfe201f11fafa11edf331d8f1a2e4ad4a1bbf11190f1e4a0e11fe2e01e11fe1e0d1e11fe3e0ddd4a03e11fed4a00dd4,0xef00283f01101a01a8f11a1d023af2adffea0fe20cf112a2a11f6f001e3f011093fe160f14bffbfe02ee2ad2a2dbf0e2a3e50e2ad2e2acc2e2ad0e2ada0e2a14fe7e2a28df00282f01102a2ad2a4a8e2a1f5f001e2f01102a2ad2a1a0e2ac1febdfe14afb8fefcdfcddddd2ccffcfc2c6f2bdf2b2f299f295f28cffcfc281f26af261f253f251f239fdefe20bf1fff1f4ffcfc1e1f84fe83fe19ef196fc0fe7cfe149ffafedddddfcfcd0eccdddddddd1e14eda2e1d2e34fe2edae6fe002b1f298f01e34fe1eda280fda0110022bf20af01e34fe1edad7feda0110172f71fe148f138f2a0d0d02a04e34fe1dae6fe1edad04a14a025af1d01a11a0c9fe12e8d1eda3e26fe1e0d2e26fee6fe3eda2a0d0d02a0d26fed5e26fe0dad0eda002b0f297f0324fe24fe31eda03304a0d34a3e5fe0022af209f0324fe24fe31eda03301a0d31a317ff0171fbcfe147f137f00ee2ad2a2ad1e2a2e02a01ee4a5e2a1f3f001dff01101e4a8e2add1e4adada1e4ad0e4ad3e4add1e4ad1a1e4a2e2ad5b2a1e1dfe2add2ad2e1dfed5b5bd2a1e4a2a2a1e1dfe28bf4a5b5b27ff27ef269f4a260f4a250f24ff2addfe207f2a1e1dfe1f2f5b5b1def9cfecbfe19df195f72fe7bfe4a4a61fe7afe0e4a5e1dfedd1e5b27afddd25dfddd247fd0e2add1ad1ad79fed4a1dfe4abe1ffeda2e4ad4a2ad6c2a1e1ffed2e4ad4ad2addd2ad2e1ffed,0x1e2a2eda2a2eda1e02e0f2e35fe1eda2c7f002b5f2a0f2a1e35fe1eda286fda0262f256f00e0fe212f2a1e35fe1eda9efeda09afe1a1f094fe164f14fffefe0eda4e35fe0a0e2ad0e7fe0d02c5f0d04ad4a027afdd01ad1a01d1fd4e2a0edade2ada3e2a2dff1e2a2e02a2ad2ad8e2a1eda2a2ad2a4a2a2a001105e2a1eda2a2ad2a1a2a2a001107efebefe14effdfeae2a2eff2e2a2def0e2a3e30e2a29df3e2a290f00285f01100e2a20ff3e2a1f8f001e5f01107dfe162f14df92fe8e2add1e2adada1e2a3cfe2a2add1e2ad4a1e2add1e2ad1a1e2a2e14fe2e01e14fe2ad2a2e8f02a2a2ddf1e14fe3e02b4f29cf2a1e14fe28ff00284f0110022efa1fe2a1e14fe1f7f001e4f0110c2fe161fb9fefcfe3cfe2e8f0d14fed6e14fed0da0da02c5f00e2ad14a04a1247f0d11a01a196fe02e8f14fe09e3cfeda0e7fe0da0d2e01e32e2ad02a2e5f2a2dcf0e3cfe3e34a025df14a1d02bef2a2b3f29bf29af112a2a128]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 33 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x2301546]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 33) (nx := stop_x_9) (dH stop_P 278 51 [0x1e2ffedaddad1e2ffeddddd2e2ffeddadaddddd1e2ffeddadaddddddddd1e2ffeddadaddddddddd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 9223214739698508000
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 25) (p1 := 27) (p2 := 59) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127661__k13

theorem PEqualNP.Outside.V_meta_127661__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223214739698508000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223214739698508000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127661__k13.upper, PEqualNP.Outside.V_meta_127661__k13.lower⟩
