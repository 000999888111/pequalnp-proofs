import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127666__k13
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
def w1 : Nat := 17361641481138401520
def w2 : Nat := 18374966859414961920
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18446744069414584320
def w5 : Nat := 14757395258967641292
def w6 : Nat := 2459565876494606882
def w7 : Nat := 9838263505978427528
def w8 : Nat := 71777214277877760
def w9 : Nat := 14699973487531969536
def w10 : Nat := 2497847057451721386
def w11 : Nat := 12297829379609722880
def w12 : Nat := 18446744073692839680
def w13 : Nat := 3746770585305219072
def w14 : Nat := 5787390436101386480
def w15 : Nat := 6872211557990727680
def w16 : Nat := 18374966855136706560
def w17 : Nat := 17361376567555522560
def w18 : Nat := 14699973488387620608
def w19 : Nat := 5787213827046133840
def w20 : Nat := 6148820867675914240
def w21 : Nat := 3689348813882916864
def w22 : Nat := 3674993371882992384
def w23 : Nat := 18229723555195321596
def w24 : Nat := 11574427654092267680
def w25 : Nat := 281470681743360
def w26 : Nat := 1085102592318504960
def w27 : Nat := 18446687779573189836
def w28 : Nat := 9799982327017832192
def w29 : Nat := 18389322302270537472
def w30 : Nat := 4278255360
def w31 : Nat := 12297641735351828480
def w32 : Nat := 18408462892744638208
def w33 : Nat := 57421771435671756
def w34 : Nat := 14757395255531667456
def w35 : Nat := 15914838024376868060
def w36 : Nat := 15987159432502824140
def w37 : Nat := 17940362863843014904
def w38 : Nat := 18446612720724707464
def w39 : Nat := 3617008641903833650
def w40 : Nat := 12153149036796881064
def w41 : Nat := 15924971278159633664
def w42 : Nat := 18432388630850633676
def w43 : Nat := 18446727516610621680
def w44 : Nat := 3689330050029789730
def w45 : Nat := 12249977906276641280
def w46 : Nat := 12297791853048793224
def w47 : Nat := 17361553176610775200
def w48 : Nat := 18084767257870336000
def w49 : Nat := 723401728380766730
def w50 : Nat := 8574984534393648896
def w51 : Nat := 18085032171453214960
def w52 : Nat := 18085043205308416000
def w53 : Nat := 18446639212082995360
def w54 : Nat := 18446650245854003200
def w55 : Nat := 18374686483949813760
def w56 : Nat := 18085043209519168250
def w57 : Nat := 275951648832250
def w58 : Nat := 868082074056920076
def w59 : Nat := 1085097073538173450
def w60 : Nat := 264913582878960
def w61 : Nat := 1085086035472220160
def w62 : Nat := 12297829382461893120
def w63 : Nat := 15987178193492639744
def w64 : Nat := 18446650250148948650
def w65 : Nat := 67555025218437360
def w66 : Nat := 67818908009165040
def w67 : Nat := 18229723550950883328
def w68 : Nat := 18446687775278235648
def w69 : Nat := 3435973836
def w70 : Nat := 280375465148160
def w71 : Nat := 2459565875921944576
def w72 : Nat := 18446744072837188608
def w73 : Nat := 56294136348672
def w74 : Nat := 47851476196393130
def w75 : Nat := 217020518463700992
def w76 : Nat := 14771750698387243008
def w77 : Nat := 1080880403494997760
def w78 : Nat := 2521772794962771968
def w79 : Nat := 11574427654260697770
def w80 : Nat := 12297641735351872170
def w81 : Nat := 187647121205930
def w82 : Nat := 3674993375305596672
def w83 : Nat := 17216961135462248174
def w84 : Nat := 37529424241186
def w85 : Nat := 144680345676153346
def w86 : Nat := 14757395258954271744
def w87 : Nat := 2497847056870146048
def w88 : Nat := 3038287259199220266
def w89 : Nat := 5497853135693827148
def w90 : Nat := 12153149036830567082
def w91 : Nat := 12297791853048801962
def w92 : Nat := 13889313184910721216
def w93 : Nat := 15875430926332779600
def w94 : Nat := 15948877959487933440
def w95 : Nat := 17361654726817545468
def w96 : Nat := 17506321826814554866
def w97 : Nat := 18422818335611355050
def w98 : Nat := 18446475848706886668
def w99 : Nat := 267121196069618
def w100 : Nat := 1085088243085410818
def w101 : Nat := 3472328296227680304
def w102 : Nat := 6196766165990113280
def w103 : Nat := 15924971278730067712
def w104 : Nat := 15987178196928613580
def w105 : Nat := 17072280789786094828
def w106 : Nat := 17216961134889585868
def w107 : Nat := 18085041001905977592
def w108 : Nat := 18446500132451983906
def w109 : Nat := 18446648042535757992
def w110 : Nat := 225176545447116
def w111 : Nat := 2449995581255328256
def w112 : Nat := 6148914689804861440
def w113 : Nat := 8608480565726806016
def w114 : Nat := 9847833801217706154
def w115 : Nat := 11577242446809702570
def w116 : Nat := 12297642465496268970
def w117 : Nat := 12297923203170304000
def w118 : Nat := 12659530243715891200
def w119 : Nat := 14757451553103989964
def w120 : Nat := 14974415777431342284
def w121 : Nat := 17294086455919964160
def w122 : Nat := 17361641477096079360
def w123 : Nat := 18085032171453217530
def w124 : Nat := 18446462598732840960
def w125 : Nat := 18446639212082997930
def w126 : Nat := 16557098926080
def w127 : Nat := 275951648829680
def w128 : Nat := 71777218556133120
def w129 : Nat := 71833289370894336
def w130 : Nat := 287953294926544896
def w131 : Nat := 1085097073538170880
def w132 : Nat := 2497847056881287338
def w133 : Nat := 6124988955990490880
def w134 : Nat := 6149102336926023680
def w135 : Nat := 6872316418017198080
def w136 : Nat := 11719107999768421026
def w137 : Nat := 12249977903424471040
def w138 : Nat := 12297679264776069666
def w139 : Nat := 14757448241684217084
def w140 : Nat := 14974412466062085324
def w141 : Nat := 17216923606038006988
def w142 : Nat := 17294086456171626240
def w143 : Nat := 17365863666171248640
def w144 : Nat := 17506321822738546688
def w145 : Nat := 17940362859665948672
def w146 : Nat := 18084954904991541930
def w147 : Nat := 18158790778715962368
def w148 : Nat := 18229670572478745804
def w149 : Nat := 18374686483949879040
def w150 : Nat := 18374910784321932288
def w151 : Nat := 18374966855992357632
def w152 : Nat := 18374966859428331468
def w153 : Nat := 18389322297992282112
def w154 : Nat := 18442521884633399280
def w155 : Nat := 18446463693949501440
def w156 : Nat := 18446500128157073408
def w157 : Nat := 18446612716429770752
def w158 : Nat := 18446736347063384312
def w159 : Nat := 18446740762289765628
def w160 : Nat := 18446744072850558156
def w161 : Nat := 187647121162240
def w162 : Nat := 273744035641592
def w163 : Nat := 723401728212336640
def w164 : Nat := 1085094865924982792
def w165 : Nat := 1085367505901322240
def w166 : Nat := 3689292520605548544
def w167 : Nat := 4919131752989213764
def w168 : Nat := 9838263503687778304
def w169 : Nat := 9838263506551089834
def w170 : Nat := 9838338564826909900
def w171 : Nat := 9838394858963241096
def w172 : Nat := 10127624197330734220
def w173 : Nat := 10344644715727063176
def w174 : Nat := 11577242444114165760
def w175 : Nat := 12259548201515919906
def w176 : Nat := 12288259087233755784
def w177 : Nat := 12297642462633000960
def w178 : Nat := 14468034567615334600
def w179 : Nat := 17339123139398922400
def w180 : Nat := 17348130476094714048
def w181 : Nat := 17361658034195005440
def w182 : Nat := 17361658038237327600
def w183 : Nat := 17365019232399323388
def w184 : Nat := 17578661995559780352
def w185 : Nat := 18014673391583296000
def w186 : Nat := 18085043209350738160
def w187 : Nat := 18226345803934399728
def w188 : Nat := 18229723554386857164
def w189 : Nat := 18229723554993205488
def w190 : Nat := 18374873400926579200
def w191 : Nat := 18384537154654240546
def w192 : Nat := 18446463479201071308
def w193 : Nat := 18446479155831767040
def w194 : Nat := 18446479160126668800
def w195 : Nat := 18446518892869189632
def w196 : Nat := 18446650250148904960
def w197 : Nat := 18446686903399861248
def w198 : Nat := 18446687778714209484
def w199 : Nat := 18446687779573137408
def w200 : Nat := 18446742978492890880
def w201 : Nat := 57170309677056
def w202 : Nat := 131352984813568
def w203 : Nat := 278159262022908
def w204 : Nat := 281470681808640
def w205 : Nat := 70369817935872250
def w206 : Nat := 70932776479359228
def w207 : Nat := 71777214291247308
def w208 : Nat := 72057589742960640
def w209 : Nat := 220398269723836416
def w210 : Nat := 506381209748635648
def w211 : Nat := 723578337436019370
def w212 : Nat := 1085099281151364108
def w213 : Nat := 1085102592570167040
def w214 : Nat := 1152657617521213440
def w215 : Nat := 2459565878785256106
def w216 : Nat := 2521791486660444160
def w217 : Nat := 2593831488512327680
def w218 : Nat := 3526372315597111536
def w219 : Nat := 3684563667122271010
def w220 : Nat := 3689348814738567936
def w221 : Nat := 3732415143318664140
def w222 : Nat := 3746713415012253696
def w223 : Nat := 4919131755279862988
def w224 : Nat := 5787125522518507520
def w225 : Nat := 6076574518398440532
def w226 : Nat := 6124988953138320640
def w227 : Nat := 8102099357864587376
def w228 : Nat := 8246691399013114402
def w229 : Nat := 8246779703540740722
def w230 : Nat := 8608349214746279936
def w231 : Nat := 8608386744170521122
def w232 : Nat := 9838301035402659976
def w233 : Nat := 9982943851620894856
def w234 : Nat := 11574251045037015040
def w235 : Nat := 11574515958619894000
def w236 : Nat := 11719107997039853568
def w237 : Nat := 12249977906287782570
def w238 : Nat := 12249977907702726400
def w239 : Nat := 12297679261912793088
def w240 : Nat := 12297829380182385186
def w241 : Nat := 12321755117702348800
def w242 : Nat := 12659337080509235200
def w243 : Nat := 14757414020243783680
def w244 : Nat := 14757451549668016128
def w245 : Nat := 14770906264011328764
def w246 : Nat := 14771750482783227084
def w247 : Nat := 14829735428352901120
def w248 : Nat := 14974415773995368448
def w249 : Nat := 15625477333024561368
def w250 : Nat := 15914838020671406080
def w251 : Nat := 15982393049595305420
def w252 : Nat := 15987084373654341768
def w253 : Nat := 15987159428780523520
def w254 : Nat := 15996748488729690112
def w255 : Nat := 16204198715729174752
def w256 : Nat := 16927600444109941482
def w257 : Nat := 17197820545268907946
def w258 : Nat := 17216961131453612032
def w259 : Nat := 17361654722775220224
def w260 : Nat := 17361657973812822000
def w261 : Nat := 17510262536618963712
def w262 : Nat := 17940362863708270832
def w263 : Nat := 18046673724026956288
def w264 : Nat := 18082228416801733360
def w265 : Nat := 18302063723772116992
def w266 : Nat := 18374742559042843392
def w267 : Nat := 18374966858559310848
def w268 : Nat := 18377781652132396810
def w269 : Nat := 18378344610675883788
def w270 : Nat := 18432388626559008768
def w271 : Nat := 18432388630837264128
def w272 : Nat := 18446475844411981824
def w273 : Nat := 18446479095702163200
def w274 : Nat := 18446612720724672512
def w275 : Nat := 18446649520004508160
def w276 : Nat := 18446706539990351872
def w277 : Nat := 18446736342768418816
def w278 : Nat := 18446740757994799104
def w279 : Nat := 3705461980
def w280 : Nat := 3722300620
def w281 : Nat := 16492674420480
def w282 : Nat := 37532287543978
def w283 : Nat := 56075093029632
def w284 : Nat := 75062284438732
def w285 : Nat := 93462766616320
def w286 : Nat := 186916976765440
def w287 : Nat := 268225002664176
def w288 : Nat := 280375465082880
def w289 : Nat := 280379743338240
def w290 : Nat := 281251638476748
def w291 : Nat := 281406257299440
def w292 : Nat := 281449206972160
def w293 : Nat := 9570295239278626
def w294 : Nat := 47888859591746218
def w295 : Nat := 48038393173115050
def w296 : Nat := 57685860384829692
def w297 : Nat := 61925439783567580
def w298 : Nat := 62206846040867020
def w299 : Nat := 70369817919488000
def w300 : Nat := 71776119077928960
def w301 : Nat := 71776849205657600
def w302 : Nat := 71776849222369450
def w303 : Nat := 71776995251257548
def w304 : Nat := 71814597673222144
def w305 : Nat := 144680348505778858
def w306 : Nat := 191968863329059498
def w307 : Nat := 215894601376989184
def w308 : Nat := 216176080698999552
def w309 : Nat := 289360694720908492
def w310 : Nat := 360293472026033920
def w311 : Nat := 361976815838887680
def w312 : Nat := 720586935663331840
def w313 : Nat := 768438411691950250
def w314 : Nat := 868350299059522572
def w315 : Nat := 1080880403243335680
def w316 : Nat := 1080880407521591040
def w317 : Nat := 1081144286285725440
def w318 : Nat := 1081145381502324480
def w319 : Nat := 1084258154755919628
def w320 : Nat := 1085089346892005376
def w321 : Nat := 1085102528146640640
def w322 : Nat := 1085102571095330560
def w323 : Nat := 1085190897097793280
def w324 : Nat := 1085314523184811212
def w325 : Nat := 1085366475109236480
def w326 : Nat := 1139130107186577612
def w327 : Nat := 1248923528435073024
def w328 : Nat := 2449995584963149568
def w329 : Nat := 2516987647930278638
def w330 : Nat := 2521772795535434274
def w331 : Nat := 3526372315581382656
def w332 : Nat := 3529750067663352060
def w333 : Nat := 3617008641870147632
def w334 : Nat := 3617008645272435450
def w335 : Nat := 3673304495397273600
def w336 : Nat := 3673304496252531450
def w337 : Nat := 3674711891755663360
def w338 : Nat := 3674993371027341312
def w339 : Nat := 3675217672255110912
def w340 : Nat := 3688504376926679856
def w341 : Nat := 3689330050029780992
def w342 : Nat := 3689330053465746090
def w343 : Nat := 3689348595698578176
def w344 : Nat := 3689573990428311552
def w345 : Nat := 3746713414995542016
def w346 : Nat := 3746714292041220300
def w347 : Nat := 3746751528535326720
def w348 : Nat := 3746751529407685290
def w349 : Nat := 3746751893607546880
def w350 : Nat := 4539697694678990592
def w351 : Nat := 4557430887737720832
def w352 : Nat := 5826620925090222300
def w353 : Nat := 6076574521228066044
def w354 : Nat := 6123863036051346684
def w355 : Nat := 6125175870115086080
def w356 : Nat := 6148895929387699404
def w357 : Nat := 6148952219229093888
def w358 : Nat := 6149064807501791232
def w359 : Nat := 6149101606781583360
def w360 : Nat := 6187102340690804940
def w361 : Nat := 6196747256691901644
def w362 : Nat := 6293595035447328768
def w363 : Nat := 6727636072374730752
def w364 : Nat := 6845575888801652480
def w365 : Nat := 6869501625300418560
def w366 : Nat := 7378697631201807564
def w367 : Nat := 8285060882585223418
def w368 : Nat := 8646667923131138218
def w369 : Nat := 9800020439131531946
def w370 : Nat := 9838263507123752140
def w371 : Nat := 9857404096456984780
def w372 : Nat := 9946914505408293386
def w373 : Nat := 11574436484545030312
def w374 : Nat := 11574532515708337920
def w375 : Nat := 11574990612635754658
def w376 : Nat := 11576679488266215592
def w377 : Nat := 11577242446809047200
def w378 : Nat := 11577242446977477290
def w379 : Nat := 11595820078744772844
def w380 : Nat := 11718545041224934048
def w381 : Nat := 11719107999734735008
def w382 : Nat := 12150897202622933152
def w383 : Nat := 12150897202657143466
def w384 : Nat := 12153149033967255552
def w385 : Nat := 12153149036662136992
def w386 : Nat := 12153711995340368042
def w387 : Nat := 12250071364765024000
def w388 : Nat := 12250072459981662720
def w389 : Nat := 12295014589755599520
def w390 : Nat := 12297641881380716578
def w391 : Nat := 12297642319467380872
def w392 : Nat := 12297642465496268800
def w393 : Nat := 12297642465496312490
def w394 : Nat := 12297650565804591112
def w395 : Nat := 12297679118747181568
def w396 : Nat := 12297679264776060928
def w397 : Nat := 12297791268933240832
def w398 : Nat := 12297791268933249706
def w399 : Nat := 12297791850185490432
def w400 : Nat := 12297791853048758272
def w401 : Nat := 12297791999077681322
def w402 : Nat := 12297818344407081120
def w403 : Nat := 12297828652328593920
def w404 : Nat := 12297866911897275596
def w405 : Nat := 12297904438458240204
def w406 : Nat := 12297922838098149120
def w407 : Nat := 12316782909945938124
def w408 : Nat := 12442509728149187756
def w409 : Nat := 12587190071096773644
def w410 : Nat := 12610271374108307200
def w411 : Nat := 12614493563099589120
def w412 : Nat := 12658122847609163520
def w413 : Nat := 12659353637596696320
def w414 : Nat := 12731870419501494448
def w415 : Nat := 13473286821005404922
def w416 : Nat := 13474975696904305408
def w417 : Nat := 13527612317570695168
def w418 : Nat := 13546733854143785642
def w419 : Nat := 14468034564246732800
def w420 : Nat := 14699974363705298124
def w421 : Nat := 14699992179229646080
def w422 : Nat := 14700027294882266352
def w423 : Nat := 14700029562624999168
def w424 : Nat := 14700030657841646592
def w425 : Nat := 14703351238792891404
def w426 : Nat := 14738254668489084040
def w427 : Nat := 14756269341867559936
def w428 : Nat := 14757170082422194176
def w429 : Nat := 14757320196683202560
def w430 : Nat := 14757320200119158920
def w431 : Nat := 14757394966896495616
def w432 : Nat := 14757414023666392320
def w433 : Nat := 14757448238248230912
def w434 : Nat := 14757448238248292592
def w435 : Nat := 14757451334060670924
def w436 : Nat := 14766965554206919918
def w437 : Nat := 14771750701823216844
def w438 : Nat := 14772032181098302720
def w439 : Nat := 14829735431792282880
def w440 : Nat := 14916149568230969088
def w441 : Nat := 14920368394347727872
def w442 : Nat := 14920371757255805952
def w443 : Nat := 14973571339666640844
def w444 : Nat := 14974412462575583232
def w445 : Nat := 14974412462828224512
def w446 : Nat := 15046755950319947984
def w447 : Nat := 15852912584593300480
def w448 : Nat := 15914838022018846800
def w449 : Nat := 15914838024362449920
def w450 : Nat := 15924952586461957120
def w451 : Nat := 15924971274451812352
def w452 : Nat := 15924971277874416640
def w453 : Nat := 15948897012544438272
def w454 : Nat := 15948897015967042560
def w455 : Nat := 15987159430212157440
def w456 : Nat := 15987159432488340480
def w457 : Nat := 17050888365133589664
def w458 : Nat := 17072280785811144704
def w459 : Nat := 17072280788506026144
def w460 : Nat := 17149969068787297792
def w461 : Nat := 17159539360031309824
def w462 : Nat := 17159539364026576418
def w463 : Nat := 17197782431443897344
def w464 : Nat := 17197820544402115584
def w465 : Nat := 17207390840222969548
def w466 : Nat := 17216923602029379584
def w467 : Nat := 17216923604892647424
def w468 : Nat := 17216961132026274338
def w469 : Nat := 17294102948594384640
def w470 : Nat := 17361429550272098352
def w471 : Nat := 17361644788515864576
def w472 : Nat := 17361657969770496000
def w473 : Nat := 17364456273855836410
def w474 : Nat := 17364755143450165452
def w475 : Nat := 17365863670213570800
def w476 : Nat := 17438203843052630528
def w477 : Nat := 17577817561837401072
def w478 : Nat := 17578393774649966592
def w479 : Nat := 17578661999602102512
def w480 : Nat := 17651002172490708212
def w481 : Nat := 17940362863876700922
def w482 : Nat := 18014673387388928000
def w483 : Nat := 18028747355170470450
def w484 : Nat := 18046762028554582528
def w485 : Nat := 18082228412591636480
def w486 : Nat := 18158790778766294784
def w487 : Nat := 18182435037542415444
def w488 : Nat := 18216212550151634124
def w489 : Nat := 18226291996584102912
def w490 : Nat := 18226345799690747904
def w491 : Nat := 18226345803113352192
def w492 : Nat := 18229670568234319872
def w493 : Nat := 18229670572276580352
def w494 : Nat := 18230849472282295552
def w495 : Nat := 18373277982929243136
def w496 : Nat := 18374702976624234240
def w497 : Nat := 18374723867345166848
def w498 : Nat := 18374873396648345600
def w499 : Nat := 18374910784321945344
def w500 : Nat := 18374929476019608832
def w501 : Nat := 18374966855707144960
def w502 : Nat := 18374966855723918080
def w503 : Nat := 18374966859429380060
def w504 : Nat := 18374966859429445580
def w505 : Nat := 18377512271783528970
def w506 : Nat := 18378077429350272012
def w507 : Nat := 18378908608601456640
def w508 : Nat := 18384537154652012288
def w509 : Nat := 18384537223388200960
def w510 : Nat := 18384818629645434880
def w511 : Nat := 18389040823002136370
def w512 : Nat := 18389228770771053090
def w513 : Nat := 18389322229259435810
def w514 : Nat := 18398836449405684804
def w515 : Nat := 18398892597507587840
def w516 : Nat := 18408369069184035328
def w517 : Nat := 18413248040372076424
def w518 : Nat := 18432332555757604044
def w519 : Nat := 18445336677334449920
def w520 : Nat := 18446463333172183210
def w521 : Nat := 18446463698244403200
def w522 : Nat := 18446465910152626176
def w523 : Nat := 18446479091407257600
def w524 : Nat := 18446518678120772352
def w525 : Nat := 18446518897164091392
def w526 : Nat := 18446612720724716202
def w527 : Nat := 18446649515709562880
def w528 : Nat := 18446686899104907264
def w529 : Nat := 18446686902527511552
def w530 : Nat := 18446725016067296256
def w531 : Nat := 18446743708620619520
def w532 : Nat := 18446744070256734770
def w533 : Nat := 18446744070273573410
def w534 : Nat := 18446744072837192960
def w535 : Nat := 18446744072853966080
def w536 : Nat := 18446744073105628160
def w537 : Nat := 18446744073122401280
def w538 : Nat := 18446744073122405632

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
def s0_d_2 : List (List Nat) := [[w7,w83,w1],[w0,w5,w96],[w0,w5,w446],[w0,w5,w480],[w0,w414,w5],[w0,w105,w1],[w89,w0,w1],[w0,w178,w1],[w39,w0,w1],[w49,w19,w5],[w5,w256,w1],[w88,w5,w1],[w40,w5,w1],[w225,w5,w1],[w58,w101,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w7,w0,w5,w1],[w0,w5,w83,w1],[w6,w0,w5,w1],[w167,w0,w5,w1],[w24,w0,w5,w1],[w0,w5,w1,w56],[w49,w0,w5,w1],[w19,w0,w5,w1],[w0,w92,w5,w1],[w0,w5,w1,w23],[w58,w0,w5,w1],[w101,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 17 [12734510242861429262,28423090]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 12 [204618808509216]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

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
def s1_d_2 : List (List Nat) := [[w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 16782920098433788136
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,128]
def s3_QM : List Nat := [1,2,4,16]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 180146733915832960
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[7,9],[0,1,2,3,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [128,512]
def s4_QM : List Nat := [1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 16383 2 14 16384 16385 268435455 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [3582]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 623758066183571624
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,128,2048]
def s5_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 4095 4 12 4096 68736258049 281474976710655 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 641772739575154920
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,6,7,11],[0,1,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,128,2048]
def s6_QM : List Nat := [1,2,4,16,256,512,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,4,2,3,6,8,5,7,10,9]]
def s6_d_2 : List (List Nat) := [[w65,w89,w0],[w65,w88,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w89,w0,w1,w2],[w65,w24,w0,w5],[w0,w5,w1,w268],[w65,w49,w0,w5],[w88,w5,w1,w2],[w65,w0,w92,w5],[w0,w5,w1,w269],[w65,w58,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [8772]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 8 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w7,w0,w5,w1,w2],[w24,w0,w5,w1,w2],[w49,w0,w5,w1,w2],[w0,w92,w5,w1,w2],[w58,w0,w5,w1,w2],[w65,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 8) (nx := s6_x_3) (decHints s6_P 19 [2308387726149755953,2405]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 6 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 6) (nx := s6_x_4) (decHints s6_P 20 [4050161101182210836,26080]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 646276407923050744
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,64,128,2048]
def s7_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 776882790012029640
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_3 : List (List Nat) := [[w49,w5,w1,w2],[w33,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12576]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 781386458359925464
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,5,[3,0,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,5,[3,0,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,64,128,512,2048]
def s9_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [3070]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1080317444951510782
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s10_QM : List Nat := [1,256,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 3381691970726276846
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s11_QM : List Nat := [1,16,256,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 9845019008500271264
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,128,2048,32768]
def s12_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 4095 4 12 4096 68736258049 281474976710655 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 12141889865927141504
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[7,11,13,15],[0,1,2,3,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [128,2048,8192,32768]
def s13_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [78]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 16783483056977275114
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,11,13,14,15],[0,2,4,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,2048,8192,16384,32768]
def s14_QM : List Nat := [1,4,16,256,512,1024,4096]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [78]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 17213583384201326306
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(71777214294589695,3,[2,0,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s15_QM : List Nat := [1,4,8,16,256,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 38459267481117312
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,6,[0,4,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[7,9,13,15,19,23],[0,1,2,3,4,5,6,8,10,11,12,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [128,512,8192,32768,524288,8388608]
def s16_QM : List Nat := [1,2,4,8,16,32,64,256,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_6 : List (List Nat) := [[w0,w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [9214]) s16_cfg (LevelN_nil true s16_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 38543964236214152
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,7,8,9,10,11,13,14,15,19,23],[0,1,2,4,5,6,12,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,128,256,512,1024,2048,8192,16384,32768,524288,8388608]
def s17_QM : List Nat := [1,2,4,16,32,64,4096,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 : List (List Nat) := [[w0,w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [8702]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 38545029388103808
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[7,12,13,14,15,19,23],[0,1,2,3,4,5,6,8,9,10,11,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [128,4096,8192,16384,32768,524288,8388608]
def s18_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w0,w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [158]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 48129644048350632
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,8,10,11,12,13,14,15,17,19,21,23],[0,1,2,4,6,9,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,128,256,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608]
def s19_QM : List Nat := [1,2,4,16,64,512,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_6 : List (List Nat) := [[w0,w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [9470]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 642036622365882600
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (12249977906276641280,3,[1,2,4],false) := mkSlice (w := 9) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false),(3689348814741910323,4,[2,0,3,4],false),(6148914691236517205,4,[2,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(1095216660735,4,[0,1,2],false),(71776119077928960,4,[0,1,2],false),(3472328296227680304,3,[0,3,4],false),(5787213827046133840,3,[1,3,4],false),(12249977906276641280,3,[1,2,4],false),(12297641735351828480,3,[1,2,3],false),(14699973487531969536,3,[0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(2,2,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,6,7,11,12,13,14,15,19,21,22,23,27],[0,1,2,4,8,9,10,16,17,18,20,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,64,128,2048,4096,8192,16384,32768,524288,2097152,4194304,8388608,134217728]
def s20_QM : List Nat := [1,2,4,16,256,512,1024,65536,131072,262144,1048576,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 18 18 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[7,5,11,8,0,2,9,1,17,22,19,18,21,30,6,20],[23,25,33,24,26,27,29,31,32,34,10,28,36,35,37,38],[39,41,42,44,45,47,3,4,12,13,14,15,16,40,43,46],[48]]
def s20_d_3 : List (List Nat) := [[w66,w89,w0,w2],[w66,w49,w5,w97],[w66,w0,w5,w179],[w66,w88,w5,w2],[w66,w58,w0,w42],[w66,w0,w5,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 6 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w5,w255,w121,w3],[w89,w0,w1,w55,w2],[w70,w89,w0,w1,w2],[w66,w24,w0,w5,w2],[w49,w5,w1,w55,w97],[w0,w5,w1,w2,w505],[w66,w49,w0,w5,w2],[w0,w5,w179,w1,w55],[w66,w0,w5,w1,w97],[w88,w5,w1,w55,w2],[w70,w88,w5,w1,w2],[w66,w0,w92,w5,w2],[w58,w0,w1,w55,w42],[w0,w5,w1,w2,w506],[w66,w58,w0,w5,w2],[w0,w5,w180,w1,w55],[w66,w0,w5,w1,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 6) (nx := s20_x_3) (decHints s20_P 23 [5450677581418377392,412461039936412443]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 17 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w7,w83,w1,w2,w3],[w7,w0,w5,w1,w55,w2],[w0,w5,w255,w1,w2,w3],[w0,w5,w83,w121,w1,w3],[w0,w5,w83,w17,w1,w2],[w0,w105,w1,w2,w3],[w89,w0,w1,w2,w3],[w24,w0,w5,w1,w55,w2],[w0,w178,w1,w2,w3],[w39,w0,w1,w2,w3],[w205,w0,w5,w1,w3],[w0,w5,w1,w268,w3],[w49,w5,w1,w2,w97,w3],[w49,w0,w5,w1,w55,w2],[w0,w5,w179,w1,w2,w3],[w0,w5,w1,w55,w97],[w5,w256,w1,w2,w3],[w88,w5,w1,w2,w3],[w0,w92,w5,w1,w55,w2],[w40,w5,w1,w2,w3],[w225,w5,w1,w2,w3],[w206,w0,w5,w1,w3],[w0,w5,w1,w269,w3],[w58,w0,w1,w2,w42,w3],[w58,w0,w5,w1,w55,w2],[w0,w5,w180,w1,w2,w3],[w0,w5,w1,w55,w42],[w65,w0,w5,w1,w55],[w65,w0,w5,w1,w507],[w65,w0,w5,w17,w1],[w66,w0,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 17) (nx := s20_x_4) (decHints s20_P 196 [2454710415429591072,16149909023876653062,3036756686802203184,2163524286606606769,1565302290781437986,2788362588190718226,149300051424909666,12349093043572719107,16150521800063892242,12876110459347927585,2598613504481759772,8929246159657117307,16314308483864486418,2166249088248520976,2215132963229342488,6174]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 31 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w7,w0,w5,w1,w2,w3],[w0,w5,w83,w1,w2,w3],[w6,w0,w5,w1,w2,w3],[w167,w0,w5,w1,w2,w3],[w24,w0,w5,w1,w2,w3],[w0,w5,w1,w56,w2,w3],[w49,w0,w5,w1,w2,w3],[w19,w0,w5,w1,w2,w3],[w0,w5,w1,w2,w97,w3],[w74,w0,w5,w1,w2,w3],[w0,w92,w5,w1,w2,w3],[w0,w5,w1,w23,w2,w3],[w58,w0,w5,w1,w2,w3],[w101,w0,w5,w1,w2,w3],[w0,w5,w1,w2,w42,w3],[w33,w0,w5,w1,w2,w3],[w0,w5,w121,w1,w3],[w0,w5,w1,w2,w154,w3],[w65,w0,w5,w1,w2,w3],[w65,w0,w5,w1,w3],[w0,w5,w17,w1,w2],[w0,w5,w1,w55,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 31) (nx := s20_x_5) (decHints s20_P 644 [4690441908097443671,8504856604738024724,4069341756432864,4904738929892864597,23177096028823985,3460828783619166739,8074517016464208098,2307909478840889872,2716329184482690818,5982520633297781,16163435309183488005,16189066312469930032,4899935086480195860,76574054374770272,372397020613182528,2401828316508900126,7053486960426631442,2314865679228690982,8867906503460313889,9044586429228001,2401300538899697955,13861710629744746721,16145475102172000258,13848572978677207493,414894190263156228,16163471985291034896,1225053865720687907,2315368915433958915,6773976927228138208,16213247565450520098,10092848493587610913,94018165570348001,2162059882257187856,16226473022510444561,9286705203712626945,1360139885560792545,292735144303793120,4693032359746884194,1225012153251144417,226905668653420859,2451314067917115426,1225592631335256112,224634868422914220,16213290715357241648,7737793335452361024,13987070037670849718,14042607703122239783,7705]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 22 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w0,w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 22) (nx := s20_x_6) (decHints s20_P 45 [12784465192624110091,14640000674251741881,14037351789109951921,1250893549482873793,20]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 16782921301024631296
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,5,[4,1,0,2],false) := mkSlice (w := 0) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (12297829382473034410,4,[3,4,1,2],false) := mkSlice (w := 1) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,5,[4,1,0,2],false),(1085102592571150095,4,[0,1,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(12297829382473034410,4,[3,4,1,2],false),(71776119077928960,4,[0,1,2],false),(723401728380766730,3,[1,3,4],false),(2459565876494606882,3,[2,3,4],false)]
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[9,11,13,14,15,19,21,22,23,27,29,30,31],[0,1,2,3,4,5,6,7,8,10,12,16,17,18,20,24,25,26,28])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [512,2048,8192,16384,32768,524288,2097152,4194304,8388608,134217728,536870912,1073741824,2147483648]
def s21_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,4096,65536,131072,262144,1048576,16777216,33554432,67108864,268435456]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 7 7 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,4,3,1,5,6,7]]
def s21_d_5 : List (List Nat) := [[w0,w5,w1,w23,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [1]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 1 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w0,w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 1) (nx := s21_x_5) (decHints s21_P 37 [3617006434341099057,2440987423669305713,235012126]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def stop_T : Nat := 8284970372340654592
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,24,28),(3,1,9),(4,12,28),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,8,[4,2,0,1,3],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,7,[0,5,2,3,1],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,5,4,3,1],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,4,2,3,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,7,[5,4,2,3,1],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[2,4,5,0,1],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14757395258967641292,6,[4,2,5,0,3],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (187647121205930,6,[5,2,3,1],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (723401728380766730,6,[5,4,3,1],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18374966855136706560,6,[2,4,0,1],false) := mkSlice (w := 40) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (14355442858917939,5,[5,2,0,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3674993371882992384,5,[0,2,4,5],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (13889313184910721216,5,[4,5,0,3],false) := mkSlice (w := 6) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (14757170082422194176,5,[2,5,0,3],false) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (11038065953290,5,[5,1,3],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4042322160,4,[3,4,0,1],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4278255360,4,[2,4,0,1],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4294901760,4,[3,2,0,1],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (56294136361779,4,[0,2,3,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (264913582878960,4,[0,5,3,1],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (217020518514230019,4,[0,4,3,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1085086035472220160,4,[0,5,3,1],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (2459565876494606882,4,[3,5,2,4],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12297829379609722880,4,[4,2,1,3],false) := mkSlice (w := 33) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (14757395255531667456,4,[4,2,0,3],false) := mkSlice (w := 34) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (17361376567555522560,4,[5,3,0,1],false) := mkSlice (w := 20) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17361641477096079360,4,[4,0,1,3],false) := mkSlice (w := 36) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,0,1,3],false) := mkSlice (w := 48) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14355442855575552,4,[0,2,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3674993371027341312,4,[0,2,4],false) := mkSlice (w := 40) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (4026593280,3,[4,0,1],false) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4278190080,3,[2,0,1],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (37529424241186,3,[2,3,5],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (176609055252640,3,[5,3,1],false) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (187647121162240,3,[2,1,3],false) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (144680345676153346,3,[4,3,5],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (723390690314813440,3,[5,3,1],false) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (723401728212336640,3,[4,1,3],false) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (11574251045037015040,3,[5,3,1],false) := mkSlice (w := 21) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (13889101254044418048,3,[5,3,0],false) := mkSlice (w := 22) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (13889313181676863488,3,[4,0,3],false) := mkSlice (w := 38) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (14757170078986272768,3,[2,0,3],false) := mkSlice (w := 50) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (17294086451893370880,3,[4,0,1],false) := mkSlice (w := 44) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (18374686479671623680,3,[2,0,1],false) := mkSlice (w := 56) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (16557098929935,6,[0,5,1,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,8,[4,2,0,1,3],false),(281470681808895,7,[0,5,2,3,1],false),(1085102592571150095,7,[0,5,4,3,1],false),(3689348814741910323,7,[0,4,2,3,5],false),(12297829382473034410,7,[5,4,2,3,1],false),(18374966859414961920,7,[2,4,5,0,1],false),(14757395258967641292,6,[4,2,5,0,3],false),(187647121205930,6,[5,2,3,1],false),(723401728380766730,6,[5,4,3,1],false),(18374966855136706560,6,[2,4,0,1],false),(14355442858917939,5,[5,2,0,4],false),(3674993371882992384,5,[0,2,4,5],false),(13889313184910721216,5,[4,5,0,3],false),(14757170082422194176,5,[2,5,0,3],false),(11038065953290,5,[5,1,3],false),(4042322160,4,[3,4,0,1],false),(4278255360,4,[2,4,0,1],false),(4294901760,4,[3,2,0,1],false),(56294136361779,4,[0,2,3,5],false),(264913582878960,4,[0,5,3,1],false),(217020518514230019,4,[0,4,3,5],false),(1085086035472220160,4,[0,5,3,1],false),(2459565876494606882,4,[3,5,2,4],false),(12297829379609722880,4,[4,2,1,3],false),(14757395255531667456,4,[4,2,0,3],false),(17361376567555522560,4,[5,3,0,1],false),(17361641477096079360,4,[4,0,1,3],false),(18446462598732840960,4,[2,0,1,3],false),(14355442855575552,4,[0,2,4],false),(3674993371027341312,4,[0,2,4],false),(4026593280,3,[4,0,1],false),(4278190080,3,[2,0,1],false),(37529424241186,3,[2,3,5],false),(176609055252640,3,[5,3,1],false),(187647121162240,3,[2,1,3],false),(144680345676153346,3,[4,3,5],false),(723390690314813440,3,[5,3,1],false),(723401728212336640,3,[4,1,3],false),(11574251045037015040,3,[5,3,1],false),(13889101254044418048,3,[5,3,0],false),(13889313181676863488,3,[4,0,3],false),(14757170078986272768,3,[2,0,3],false),(17294086451893370880,3,[4,0,1],false),(18374686479671623680,3,[2,0,1],false),(16557098929935,6,[0,5,1,3],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(0,[(0,2,4)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(2,0,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(0,3,4)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(2,0,1)]),(8,[(2,2,3)]),(7,[(2,2,3)]),(14,[(3,1,2)]),(8,[(2,0,3)]),(7,[(2,0,3)]),(5,[(2,3,4)]),(8,[(1,2,3)]),(7,[(1,2,3)]),(14,[(1,1,2)]),(14,[(2,0,1)]),(8,[(0,0,2)]),(7,[(0,0,2)]),(14,[(0,0,2)]),(8,[(2,0,2)]),(7,[(2,0,2)]),(14,[(2,0,2)]),(9,[(2,2,3)]),(0,[(2,2,3),(0,3,4)]),(6,[(2,2,4)]),(12,[(2,1,3)]),(13,[(2,1,3)]),(0,[(2,2,3),(2,4,5)]),(0,[(2,2,3),(0,2,4)]),(5,[(0,0,3)]),(44,[(0,2,3)]),(0,[(0,1,2),(0,3,4)]),(9,[(0,0,2)]),(0,[(2,1,2),(1,1,3)]),(5,[(2,0,3)]),(0,[(2,1,2),(0,3,4)]),(9,[(2,0,2)]),(5,[(0,1,3)]),(0,[(0,0,2),(0,3,4)]),(9,[(0,1,2)]),(5,[(2,1,3)]),(0,[(2,0,2),(0,3,4)]),(9,[(2,1,2)]),(0,[(2,0,2),(1,0,3)]),(0,[(0,3,4),(1,1,3)]),(44,[(0,1,2)]),(14,[(0,1,2)]),(0,[(0,3,4),(1,0,3)]),(5,[(0,0,1)]),(0,[(0,3,4),(0,0,1)]),(3,[(1,1,2)]),(9,[(0,0,1)]),(14,[(2,1,2)]),(0,[(0,0,1),(1,0,1)]),(44,[(3,1,3)]),(14,[(0,0,1)]),(14,[(1,0,1)]),(12,[(2,0,2)]),(5,[(2,3,4),(0,0,3)]),(0,[(2,1,2),(0,3,4),(1,1,3)]),(5,[(2,3,4),(2,0,3)]),(13,[(2,0,2)]),(5,[(2,3,4),(0,1,3)]),(5,[(2,3,4),(2,1,3)]),(0,[(2,0,2),(0,3,4),(1,0,3)]),(0,[(0,3,4),(2,2,5)]),(0,[(0,1,2),(1,0,5)]),(0,[(0,0,2),(1,1,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,13,25,28,29,30,35,37,39,45,49,51,52,53,54,55,57,60,61,62],[0,1,2,3,4,5,6,7,8,10,11,12,14,15,16,17,18,19,20,21,22,23,24,26,27,31,32,33,34,36,38,40,41,42,43,44,46,47,48,50,56,58,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,8192,33554432,268435456,536870912,1073741824,34359738368,137438953472,549755813888,35184372088832,562949953421312,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,2048,4096,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,134217728,2147483648,4294967296,8589934592,17179869184,68719476736,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,140737488355328,281474976710656,1125899906842624,72057594037927936,288230376151711744,576460752303423488,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 127 127 17592186044415 20 44 17592186044416 (ofL [17592186044417,268435456,72057594037932032,1099511627776,16777216,4503599627370752,68719476736,1048576,281474976710672,4294967296,65536,17592186044417,268435456,72057594037932032,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[12,8,28,7,10,13,35,14,15,3,37,5,32,11,78,40],[17,75,9,0,46,81,79,34,65,16,68,41,84,29,80,6],[76,30,71,66,22,69,67,116,31,120,33,21,36,85,114,47],[52,88,96,93,99,107,50,55,58,89,124,61,109,135,137,19],[24,44,48,53,56,59,72,136,25,39,77,105,138,139,145,149],[86,128,134,140,190,197,198,217,82,94,100,108,127,156,157,178],[191,192,205,214,215,218,453,4,49,54,63,64,90,97,129,151],[158,165,179,186,189,195,209,222,223,241,455,479,516,42,51,95],[101,130,131,132,133,141,142,144,146,147,148,150,154,169,173,183],[185,196,200,201,208,211,212,221,225,235,270,317,325,440,448,489],[519,143,152,153,155,159,160,162,164,166,170,172,180,181,182,184],[187,188,194,199,202,204,206,213,216,219,220,224,226,228,229,239],[243,255,256,257,258,266,269,271,276,282,283,306,322,323,330,333],[334,336,338,353,390,394,397,399,401,416,419,442,447,449,451,461],[462,476,500,518,26,38,43,62,161,163,167,168,176,177,193,203],[207,210,227,230,231,232,233,234,238,242,245,251,252,254,265,277],[278,279,281,290,291,296,308,311,315,324,335]]
def stop_d_3 : List (List Nat) := [[w228,w32,w43,w4],[w7,w263,w43,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w6,w15,w1,w32,w4],[w6,w14,w32,w3,w4],[w228,w1,w32,w3,w4],[w7,w146,w32,w43,w4],[w7,w1,w263,w3,w4],[w28,w7,w146,w43,w4],[w10,w15,w1,w29,w4],[w10,w21,w15,w1,w12],[w75,w10,w19,w3,w12],[w10,w14,w29,w3,w4],[w10,w21,w14,w3,w12],[w73,w10,w20,w1,w12],[w10,w90,w1,w3,w12],[w10,w91,w1,w3,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 4 [107709711184175]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 14 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w15,w28,w0,w5,w1,w4],[w28,w0,w35,w1,w3,w4],[w14,w28,w0,w5,w3,w4],[w28,w0,w36,w1,w3,w4],[w15,w7,w0,w1,w29,w4],[w14,w7,w0,w29,w3,w4],[w15,w7,w0,w18,w1,w4],[w14,w7,w0,w18,w3,w4],[w50,w0,w37,w2,w109,w4],[w50,w0,w107,w2,w38,w4],[w7,w0,w1,w32,w53,w4],[w15,w7,w0,w1,w32,w4],[w229,w0,w1,w32,w3,w4],[w7,w0,w1,w484,w3,w4],[w7,w0,w1,w48,w32,w4],[w57,w7,w0,w1,w32,w4],[w7,w0,w1,w52,w32,w3],[w0,w249,w1,w32,w3,w4],[w7,w0,w118,w1,w32,w3],[w7,w0,w51,w32,w3,w4],[w14,w7,w0,w32,w3,w4],[w231,w0,w1,w32,w3,w4],[w7,w0,w47,w32,w3,w4],[w59,w7,w0,w32,w3,w4],[w7,w0,w1,w516,w3,w4],[w7,w0,w1,w32,w3,w54],[w0,w252,w1,w32,w3,w4],[w7,w0,w117,w1,w32,w3],[w7,w1,w146,w32,w3,w4],[w211,w7,w1,w32,w3,w4],[w7,w0,w17,w32,w43,w4],[w28,w7,w0,w1,w53,w4],[w15,w28,w7,w0,w1,w4],[w367,w7,w0,w1,w3,w4],[w229,w28,w0,w1,w3,w4],[w28,w7,w0,w1,w48,w4],[w57,w28,w7,w0,w1,w4],[w28,w7,w0,w1,w52,w3],[w28,w0,w249,w1,w3,w4],[w28,w7,w0,w51,w3,w4],[w14,w28,w7,w0,w3,w4],[w368,w7,w0,w1,w3,w4],[w231,w28,w0,w1,w3,w4],[w28,w7,w0,w47,w3,w4],[w59,w28,w7,w0,w3,w4],[w28,w7,w0,w1,w3,w54],[w28,w0,w252,w1,w3,w4],[w28,w7,w1,w146,w3,w4],[w211,w28,w7,w1,w3,w4],[w28,w7,w0,w17,w43,w4],[w10,w15,w1,w2,w42,w4],[w10,w21,w15,w1,w2,w4],[w10,w15,w5,w1,w4,w12],[w30,w10,w15,w5,w1,w4],[w13,w15,w0,w5,w1,w12],[w13,w15,w0,w18,w5,w1],[w221,w15,w0,w1,w2,w4],[w15,w0,w9,w1,w29,w4],[w21,w15,w0,w9,w1,w12],[w15,w0,w18,w5,w1,w12],[w128,w15,w0,w5,w1,w2],[w10,w21,w24,w1,w3,w12],[w128,w0,w35,w1,w2,w3],[w75,w10,w19,w2,w3,w4],[w10,w19,w23,w3,w4,w12],[w30,w10,w19,w23,w3,w4],[w0,w93,w1,w29,w3,w4],[w21,w0,w93,w1,w3,w12],[w10,w21,w19,w1,w3,w12],[w26,w10,w19,w5,w3,w12],[w10,w14,w2,w42,w3,w4],[w10,w21,w14,w2,w3,w4],[w10,w14,w5,w3,w4,w12],[w30,w10,w14,w5,w3,w4],[w13,w14,w0,w5,w3,w12],[w13,w14,w0,w18,w5,w3],[w221,w14,w0,w2,w3,w4],[w14,w0,w9,w29,w3,w4],[w21,w14,w0,w9,w3,w12],[w14,w0,w18,w5,w3,w12],[w128,w14,w0,w5,w2,w3],[w10,w21,w31,w1,w3,w12],[w128,w0,w36,w1,w2,w3],[w0,w94,w1,w29,w3,w4],[w21,w0,w94,w1,w3,w12],[w10,w20,w1,w27,w4,w12],[w30,w10,w20,w1,w27,w4],[w73,w10,w20,w1,w2,w4],[w10,w21,w20,w1,w3,w12],[w25,w10,w20,w5,w1,w12],[w10,w40,w1,w3,w4,w12],[w30,w10,w40,w1,w3,w4],[w10,w90,w1,w2,w3,w4],[w75,w10,w0,w1,w3,w12],[w90,w0,w9,w1,w3,w12],[w10,w46,w1,w3,w4,w12],[w30,w10,w46,w1,w3,w4],[w73,w10,w0,w1,w3,w12],[w10,w91,w1,w2,w3,w4],[w10,w79,w5,w1,w3,w12],[w10,w80,w5,w1,w3,w12],[w91,w0,w9,w1,w3,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 44 [17820573246431555887,2265866207472668516,2373976935729435895,3527180254530445554,2386646063159245839,2454217645727281439,9363299743296528140,209842763]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 102 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w5,w37,w2,w109,w4],[w0,w5,w107,w2,w38,w4],[w6,w28,w0,w1,w3,w4],[w28,w24,w0,w5,w1,w3,w4],[w19,w28,w0,w5,w1,w3,w4],[w28,w31,w0,w5,w1,w3,w4],[w20,w28,w0,w5,w1,w3,w4],[w28,w0,w5,w17,w1,w3,w4],[w7,w24,w0,w1,w29,w3,w4],[w19,w7,w0,w1,w29,w3,w4],[w7,w31,w0,w1,w29,w3,w4],[w20,w7,w0,w1,w29,w3,w4],[w7,w0,w17,w1,w29,w3,w4],[w7,w24,w0,w18,w1,w3,w4],[w19,w7,w0,w18,w1,w3,w4],[w7,w31,w0,w18,w1,w3,w4],[w20,w7,w0,w18,w1,w3,w4],[w7,w0,w18,w17,w1,w3,w4],[w6,w78,w0,w1,w2,w3],[w173,w0,w37,w2,w3,w4],[w50,w40,w0,w37,w2,w3,w4],[w85,w50,w0,w37,w2,w3,w4],[w50,w0,w37,w2,w3,w158,w4],[w162,w50,w0,w37,w2,w3,w4],[w7,w0,w37,w2,w109,w4],[w7,w0,w37,w2,w3,w277,w4],[w50,w46,w0,w1,w2,w38,w4],[w84,w50,w0,w1,w2,w38,w4],[w50,w0,w1,w2,w38,w158,w4],[w164,w50,w0,w1,w2,w38,w4],[w171,w0,w1,w2,w38,w4],[w7,w0,w107,w2,w38,w4],[w7,w0,w1,w2,w38,w277,w4],[w7,w24,w0,w1,w32,w3,w4],[w7,w0,w1,w56,w32,w3,w4],[w49,w7,w0,w1,w32,w3,w4],[w19,w7,w0,w1,w32,w3,w4],[w7,w31,w0,w1,w32,w3,w4],[w7,w0,w1,w32,w3,w64,w4],[w81,w7,w0,w1,w32,w3,w4],[w20,w7,w0,w1,w32,w3,w4],[w7,w11,w0,w1,w32,w3],[w7,w0,w17,w1,w32,w3,w4],[w7,w0,w1,w32,w3,w43,w4],[w60,w7,w0,w1,w32,w3,w4],[w61,w7,w0,w1,w32,w3,w4],[w28,w7,w24,w0,w1,w3,w4],[w28,w7,w0,w1,w56,w3,w4],[w49,w28,w7,w0,w1,w3,w4],[w19,w28,w7,w0,w1,w3,w4],[w28,w7,w31,w0,w1,w3,w4],[w28,w7,w0,w1,w3,w64,w4],[w81,w28,w7,w0,w1,w3,w4],[w20,w28,w7,w0,w1,w3,w4],[w28,w7,w0,w17,w1,w3,w4],[w28,w7,w0,w1,w3,w43,w4],[w60,w28,w7,w0,w1,w3,w4],[w61,w28,w7,w0,w1,w3,w4],[w99,w0,w9,w1,w2,w4],[w100,w0,w9,w2,w3,w4],[w6,w11,w0,w262,w2,w3,w4],[w6,w11,w0,w1,w2,w274,w4],[w6,w13,w11,w0,w1,w2,w3],[w6,w11,w0,w76,w1,w2,w3],[w6,w40,w1,w16,w2,w3,w4],[w8,w6,w40,w1,w2,w3,w4],[w130,w6,w0,w1,w2,w3],[w6,w0,w461,w1,w2,w3,w4],[w6,w87,w13,w0,w1,w2,w3],[w6,w13,w0,w18,w1,w3],[w6,w46,w1,w16,w2,w3,w4],[w8,w6,w46,w1,w2,w3,w4],[w129,w6,w0,w1,w2,w3],[w6,w0,w18,w257,w1,w3,w4],[w6,w132,w0,w18,w1,w3,w4],[w99,w0,w41,w1,w2,w4],[w0,w41,w1,w144,w2,w3,w4],[w99,w6,w0,w1,w16,w2,w4],[w99,w8,w6,w0,w1,w2,w4],[w8,w6,w0,w1,w144,w2,w3],[w307,w6,w0,w1,w2,w3],[w6,w11,w0,w254,w1,w2,w3],[w111,w11,w0,w63,w1,w2,w3],[w100,w0,w41,w2,w3,w4],[w0,w41,w1,w2,w3,w156,w4],[w6,w78,w11,w0,w1,w2,w3],[w6,w87,w78,w0,w1,w2,w3],[w6,w78,w0,w103,w1,w3],[w100,w6,w0,w16,w2,w3,w4],[w8,w100,w6,w0,w2,w3,w4],[w8,w6,w0,w1,w2,w3,w156],[w304,w6,w0,w1,w2,w3],[w6,w132,w0,w103,w1,w3,w4],[w71,w6,w102,w0,w1,w2,w3],[w6,w45,w11,w63,w1,w2,w3],[w6,w174,w115,w1,w2,w3,w4],[w6,w177,w116,w1,w2,w3,w4],[w0,w5,w1,w2,w53,w72],[w13,w0,w5,w1,w2,w53],[w62,w5,w1,w2,w53,w4],[w0,w86,w1,w2,w53,w4],[w213,w0,w5,w2,w53,w4],[w10,w15,w5,w1,w2,w4],[w15,w0,w5,w1,w2,w72],[w13,w15,w0,w5,w1,w2,w4],[w13,w15,w0,w5,w1,w2],[w15,w0,w9,w1,w2,w42,w4],[w21,w15,w0,w9,w1,w2,w4],[w15,w0,w9,w5,w1,w4,w12],[w30,w15,w0,w9,w5,w1,w4],[w15,w0,w5,w1,w2,w270,w4],[w15,w0,w5,w1,w2,w153,w4],[w33,w22,w15,w0,w1,w2,w4],[w33,w15,w0,w5,w1,w4,w12],[w30,w33,w15,w0,w5,w1,w4],[w15,w0,w5,w76,w1,w2,w4],[w22,w15,w0,w34,w1,w2,w4],[w15,w0,w5,w1,w2,w271,w4],[w82,w15,w0,w5,w1,w2,w4],[w8,w15,w0,w5,w1,w2,w160],[w15,w0,w5,w1,w267,w2,w4],[w207,w15,w0,w5,w1,w2,w4],[w15,w240,w5,w1,w2,w4],[w15,w0,w5,w1,w2,w152,w4],[w15,w0,w5,w1,w151,w2,w4],[w15,w0,w5,w1,w2,w29,w4],[w15,w0,w5,w1,w29,w4],[w15,w0,w18,w5,w1,w2,w4],[w15,w0,w18,w5,w1,w4],[w21,w15,w0,w5,w1,w2,w12],[w8,w21,w15,w0,w5,w1,w2],[w8,w15,w0,w5,w1,w16,w2],[w15,w0,w5,w1,w16,w2,w12],[w374,w0,w5,w1,w2,w4],[w15,w62,w5,w1,w2,w4],[w15,w0,w86,w1,w2,w4],[w220,w15,w0,w1,w2,w4],[w213,w15,w0,w5,w2,w4],[w30,w8,w15,w0,w5,w1,w2],[w10,w21,w24,w1,w2,w3,w4],[w10,w24,w5,w1,w3,w4,w12],[w30,w10,w24,w5,w1,w3,w4],[w13,w24,w0,w18,w5,w1,w3],[w19,w24,w0,w5,w29,w3,w4],[w234,w0,w5,w1,w29,w3,w4],[w24,w0,w5,w1,w29,w53,w4],[w15,w24,w0,w5,w1,w29,w4],[w15,w0,w5,w1,w29,w3,w4],[w24,w0,w5,w17,w29,w3,w4],[w19,w24,w0,w18,w5,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 354 [8603580040101295334,3412354291464015643,17690813282170069489,5827937259676958836,1013275785964816719,7061681599684674018,3110798918101484047,2582583933218648806,8224050321077092595,16652944995976917692,15453569366997660081,17446683217088679411,14191518605356888705,5735068006881374706,4895517532012668157,8133243583444711154,3671048971777911594,15779327947469746991,16642558937377995887,1008647050297814959,16134723953932402618,13141510729554984864,3104304738553193652,12352857772637938178,7256060637894148582,13021700933858484736,16333195420451783348,3344680160857038945,3360163499440020330,13144497893580007115,17816032276887047777,9162558597616428567,11830753861019891299,14757264578995025247,9197167154065883519,9509012272795045796,6882612384553027919,14601204486211835493,4824886680353418444,9176955013165217407,64683087089167363,236]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w234,w0,w18,w5,w1,w3,w4],[w24,w0,w18,w5,w1,w53,w4],[w15,w24,w0,w18,w5,w1,w4],[w15,w0,w18,w5,w1,w3,w4],[w24,w0,w18,w5,w17,w3,w4],[w0,w9,w48,w23,w2,w4],[w0,w5,w48,w67,w2,w4],[w39,w0,w1,w2,w3,w72],[w39,w13,w0,w1,w2,w3],[w39,w0,w1,w2,w3,w535],[w39,w337,w0,w1,w2,w3],[w0,w439,w1,w2,w3,w4],[w39,w62,w1,w2,w3,w4],[w335,w0,w5,w1,w2,w3],[w13,w0,w5,w1,w48,w2],[w57,w13,w0,w5,w1,w2],[w0,w5,w1,w48,w2,w72],[w57,w0,w5,w1,w2,w72],[w0,w5,w1,w495,w2,w3],[w26,w0,w5,w48,w2,w12],[w8,w26,w0,w5,w48,w2],[w62,w5,w1,w48,w2,w4],[w0,w86,w1,w48,w2,w4],[w311,w0,w5,w1,w2,w4],[w57,w62,w5,w1,w2,w4],[w57,w0,w86,w1,w2,w4],[w0,w427,w1,w52,w2,w3],[w292,w0,w5,w1,w52,w2],[w0,w35,w1,w2,w3,w72],[w13,w0,w35,w1,w2,w3,w4],[w13,w0,w35,w1,w2,w3],[w0,w35,w1,w2,w153,w3,w4],[w0,w35,w1,w2,w152,w3,w4],[w0,w35,w1,w151,w2,w3,w4],[w0,w35,w1,w2,w3,w536],[w217,w0,w35,w1,w2,w3,w4],[w217,w0,w35,w1,w2,w3],[w0,w35,w1,w2,w510,w3,w4],[w0,w35,w1,w2,w503,w3,w4],[w0,w35,w1,w502,w2,w3,w4],[w8,w0,w35,w1,w16,w2,w3],[w0,w35,w1,w16,w2,w3,w12],[w62,w35,w1,w2,w3,w4],[w0,w449,w1,w2,w3,w4],[w30,w8,w0,w35,w1,w2,w3],[w10,w19,w23,w2,w3,w4],[w75,w19,w0,w9,w2,w3,w4],[w22,w19,w0,w67,w2,w3,w4],[w8,w75,w19,w0,w5,w2,w3],[w0,w93,w1,w2,w42,w3,w4],[w21,w0,w93,w1,w2,w3,w4],[w0,w5,w93,w1,w3,w4,w12],[w30,w0,w5,w93,w1,w3,w4],[w10,w21,w19,w1,w2,w3,w4],[w26,w10,w19,w5,w2,w3,w4],[w10,w19,w5,w1,w3,w4,w12],[w30,w10,w19,w5,w1,w3,w4],[w26,w13,w19,w0,w5,w2,w3],[w209,w13,w19,w0,w5,w2,w3],[w13,w19,w0,w18,w5,w1,w3],[w19,w172,w0,w1,w29,w3,w4],[w224,w0,w5,w1,w29,w3,w4],[w0,w242,w5,w1,w29,w3,w4],[w19,w172,w0,w18,w1,w3,w4],[w224,w0,w18,w5,w1,w3,w4],[w0,w242,w18,w5,w1,w3,w4],[w218,w19,w0,w18,w5,w3,w4],[w8,w19,w0,w5,w120,w2,w3],[w0,w5,w51,w2,w3,w72],[w13,w0,w5,w51,w2,w3],[w62,w5,w51,w2,w3,w4],[w0,w86,w51,w2,w3,w4],[w204,w0,w5,w51,w2,w4],[w10,w14,w5,w2,w3,w4],[w14,w0,w5,w2,w3,w72],[w13,w14,w0,w5,w2,w3,w4],[w13,w14,w0,w5,w2,w3],[w14,w0,w9,w2,w42,w3,w4],[w21,w14,w0,w9,w2,w3,w4],[w14,w0,w9,w5,w3,w4,w12],[w30,w14,w0,w9,w5,w3,w4],[w14,w0,w5,w2,w270,w3,w4],[w14,w0,w5,w2,w153,w3,w4],[w33,w22,w14,w0,w2,w3,w4],[w33,w14,w0,w5,w3,w4,w12],[w30,w33,w14,w0,w5,w3,w4],[w14,w0,w5,w76,w2,w3,w4],[w22,w14,w0,w34,w2,w3,w4],[w14,w0,w5,w2,w271,w3,w4],[w82,w14,w0,w5,w2,w3,w4],[w8,w14,w0,w5,w2,w3,w160],[w14,w0,w5,w267,w2,w3,w4],[w207,w14,w0,w5,w2,w3,w4],[w14,w240,w5,w2,w3,w4],[w14,w0,w5,w2,w152,w3,w4],[w14,w0,w5,w151,w2,w3,w4],[w14,w0,w5,w2,w29,w3,w4],[w14,w0,w5,w29,w3,w4],[w14,w0,w18,w5,w2,w3,w4],[w14,w0,w18,w5,w3,w4],[w21,w14,w0,w5,w2,w3,w12],[w8,w21,w14,w0,w5,w2,w3],[w8,w14,w0,w5,w16,w2,w3],[w14,w0,w5,w16,w2,w3,w12],[w0,w413,w5,w2,w3,w4],[w14,w62,w5,w2,w3,w4],[w14,w0,w86,w2,w3,w4],[w220,w14,w0,w2,w3,w4],[w204,w14,w0,w5,w2,w4],[w30,w8,w14,w0,w5,w2,w3],[w10,w21,w31,w1,w2,w3,w4],[w10,w31,w5,w1,w3,w4,w12],[w30,w10,w31,w5,w1,w3,w4],[w13,w31,w0,w18,w5,w1,w3],[w31,w0,w5,w51,w29,w3,w4],[w14,w31,w0,w5,w29,w3,w4],[w14,w0,w5,w1,w29,w3,w4],[w20,w31,w0,w5,w1,w29,w4],[w31,w0,w5,w17,w1,w29,w4],[w31,w0,w18,w5,w51,w3,w4],[w14,w31,w0,w18,w5,w3,w4],[w14,w0,w18,w5,w1,w3,w4],[w20,w31,w0,w18,w5,w1,w4],[w31,w0,w18,w5,w17,w1,w4],[w347,w0,w5,w1,w2,w3],[w44,w13,w0,w1,w2,w3],[w13,w0,w5,w47,w2,w3],[w59,w13,w0,w5,w2,w3],[w0,w9,w47,w2,w27,w4],[w44,w0,w1,w2,w3,w72],[w0,w5,w47,w2,w3,w72],[w59,w0,w5,w2,w3,w72],[w0,w5,w1,w2,w3,w530],[w0,w5,w47,w2,w68,w4],[w44,w0,w1,w2,w3,w534],[w44,w349,w0,w1,w2,w3],[w0,w432,w1,w2,w3,w4],[w44,w62,w1,w2,w3,w4],[w62,w5,w47,w2,w3,w4],[w0,w86,w47,w2,w3,w4],[w323,w0,w5,w2,w3,w4],[w25,w0,w5,w47,w2,w12],[w25,w8,w0,w5,w47,w2],[w59,w62,w5,w2,w3,w4],[w59,w0,w86,w2,w3,w4],[w0,w431,w1,w2,w3,w54],[w322,w0,w5,w2,w3,w54],[w0,w36,w1,w2,w3,w72],[w13,w0,w36,w1,w2,w3,w4],[w13,w0,w36,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 469 [6921576217416879340,6945875195031085280,11682344352826654750,9379422020602833510,6982847064260895272,7666845819291068478,16882768712171416078,13305904375393465525,2207805814733570499,11989063682729753163,12276358392680719546,153620142644176418,14174147504213386786,2471151432425800225,17753666596591891430,7425865273803354001,17951111135440616434,3397508049470977805,9506580041016309,1946378350432799938,12806132992210331163,1991922151908083297,5461492053191648795,9201406413230961126,9653571271185036792,2281060840179657087,17037953429482713003,11738329289928957932,17792780940558183039,13256767406371970999,11666045581974202159,17974111698976427722,17903490082379751345,14766178154427772055,6578389504468503552,16514251807918856974,2472952012410873184,11594141648541887082,6139341846395724006,5414077074872015628,12443658981768307291,12820282543251645982,16864868236640559308,4349120147868591537,11954429984185650779,2457922282147439146]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w36,w1,w2,w153,w3,w4],[w0,w36,w1,w2,w152,w3,w4],[w0,w36,w1,w151,w2,w3,w4],[w0,w36,w1,w2,w3,w537],[w216,w0,w36,w1,w2,w3,w4],[w216,w0,w36,w1,w2,w3],[w0,w36,w1,w2,w509,w3,w4],[w0,w36,w1,w2,w504,w3,w4],[w0,w36,w1,w501,w2,w3,w4],[w8,w0,w36,w1,w16,w2,w3],[w0,w36,w1,w16,w2,w3,w12],[w62,w36,w1,w2,w3,w4],[w0,w456,w1,w2,w3,w4],[w30,w8,w0,w36,w1,w2,w3],[w0,w94,w1,w2,w42,w3,w4],[w21,w0,w94,w1,w2,w3,w4],[w0,w5,w94,w1,w3,w4,w12],[w30,w0,w5,w94,w1,w3,w4],[w10,w20,w1,w2,w27,w4],[w10,w21,w20,w1,w2,w3,w4],[w10,w20,w5,w1,w3,w4,w12],[w30,w10,w20,w5,w1,w3,w4],[w25,w10,w20,w5,w1,w2,w4],[w25,w13,w20,w0,w5,w1,w2],[w13,w20,w0,w18,w5,w1,w3],[w201,w13,w20,w0,w5,w1,w2],[w73,w20,w0,w9,w1,w2,w4],[w22,w20,w0,w1,w2,w68,w4],[w73,w8,w20,w0,w5,w1,w2],[w20,w170,w0,w1,w29,w3,w4],[w235,w0,w5,w1,w29,w3,w4],[w20,w170,w0,w18,w1,w3,w4],[w235,w0,w18,w5,w1,w3,w4],[w222,w20,w0,w18,w5,w1,w4],[w8,w20,w0,w5,w119,w1,w2],[w366,w0,w1,w2,w3,w4],[w127,w0,w5,w1,w2,w12],[w127,w8,w0,w5,w1,w2],[w131,w0,w5,w2,w3,w12],[w8,w131,w0,w5,w2,w3],[w87,w0,w5,w1,w3,w12],[w10,w11,w0,w5,w1,w3,w12],[w13,w0,w104,w1,w2,w3],[w78,w0,w104,w1,w2,w3],[w0,w9,w1,w2,w109,w4],[w10,w40,w1,w2,w3,w4],[w40,w0,w9,w1,w3,w4,w12],[w30,w40,w0,w9,w1,w3,w4],[w40,w62,w5,w1,w2,w3,w4],[w75,w10,w0,w1,w2,w3,w4],[w10,w0,w1,w23,w3,w4,w12],[w30,w10,w0,w1,w23,w3,w4],[w0,w9,w17,w2,w159,w4],[w90,w0,w9,w1,w2,w3,w4],[w0,w5,w17,w2,w278,w4],[w130,w31,w0,w5,w1,w2,w3],[w90,w0,w5,w1,w2,w3,w12],[w8,w90,w0,w5,w1,w2,w3],[w87,w10,w0,w5,w1,w3,w12],[w10,w46,w1,w2,w3,w4],[w10,w0,w1,w3,w27,w4,w12],[w30,w10,w0,w1,w3,w27,w4],[w73,w10,w0,w1,w2,w3,w4],[w10,w21,w0,w1,w3,w12],[w10,w79,w5,w1,w2,w3,w4],[w26,w10,w0,w5,w1,w3,w12],[w25,w10,w0,w5,w1,w3,w12],[w10,w80,w5,w1,w2,w3,w4],[w13,w0,w1,w188,w2,w3],[w13,w79,w0,w5,w1,w2,w3],[w13,w0,w1,w2,w3,w198],[w13,w80,w0,w5,w1,w2,w3],[w13,w383,w0,w5,w1,w2,w3],[w13,w0,w18,w5,w17,w1,w3],[w13,w398,w0,w5,w1,w2,w3],[w13,w0,w5,w17,w2,w43],[w13,w402,w0,w5,w1,w2,w3],[w0,w9,w107,w2,w3,w4],[w46,w0,w9,w1,w3,w4,w12],[w30,w46,w0,w9,w1,w3,w4],[w91,w0,w9,w1,w2,w3,w4],[w46,w62,w5,w1,w2,w3,w4],[w129,w24,w0,w5,w1,w2,w3],[w8,w91,w0,w5,w1,w2,w3],[w91,w0,w5,w1,w2,w3,w12],[w0,w415,w18,w5,w1,w3,w4],[w372,w0,w18,w5,w1,w3,w4],[w0,w418,w18,w5,w1,w3,w4],[w369,w0,w18,w5,w1,w3,w4],[w126,w8,w0,w5,w17,w2],[w8,w79,w0,w5,w1,w2,w125],[w8,w0,w5,w1,w2,w125],[w8,w233,w0,w5,w1,w2,w3],[w8,w80,w0,w5,w123,w2,w3],[w8,w0,w5,w123,w2,w3],[w8,w232,w0,w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 365 [5425431182899569184,2644934779983634972,6892186105685163618,13582775070978533002,10590266918301762289,3442987449560577522,824404485309519864,5425534226599297228,5430956062936039914,2457906191750703691,2190687494677901864,1967616468268245477,14033777948996336671,9155462559847981808,18167330679146279614,436289403501293559,16714266057175138534,13279852871987086832,340167698936628932,12881971366059976320,1016518474609099205,18176446720391770342,9435812388570693384,3446065890270556303,10311840041512280829,17739628419054821329,12835740191287550587,7530499828687471073,7039608252612877954,12830274852251966982,6728132462990050302,1971185422334821007,10307696257809456168,155376738391032322,11594583795952289650,8837130847321332796,4333854556521882567,2198816280067487863,28]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 396 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w5,w1,w145,w2,w3,w4],[w6,w0,w37,w2,w3,w4],[w40,w0,w5,w37,w2,w3,w4],[w11,w0,w5,w37,w2,w3,w4],[w22,w0,w37,w2,w3,w4],[w162,w0,w5,w37,w2,w3,w4],[w0,w5,w145,w37,w2,w3,w4],[w25,w0,w5,w37,w2,w3,w4],[w6,w50,w0,w1,w2,w3,w4],[w50,w0,w1,w23,w2,w3,w4],[w50,w0,w1,w2,w3,w27,w4],[w0,w5,w1,w2,w3,w157,w4],[w6,w0,w1,w2,w38,w4],[w46,w0,w5,w1,w2,w38,w4],[w11,w0,w5,w1,w2,w38,w4],[w22,w0,w1,w2,w38,w4],[w164,w0,w5,w1,w2,w38,w4],[w26,w0,w5,w1,w2,w38,w4],[w0,w5,w1,w2,w157,w38,w4],[w28,w0,w5,w1,w3,w4],[w6,w113,w0,w1,w2,w3,w4],[w113,w11,w0,w5,w1,w2,w3],[w71,w7,w0,w1,w2,w3,w4],[w7,w0,w63,w1,w2,w3,w4],[w6,w7,w11,w1,w2,w3,w4],[w6,w7,w63,w1,w2,w3,w4],[w7,w0,w106,w1,w2,w3,w4],[w71,w7,w11,w0,w1,w2,w3,w4],[w7,w0,w1,w67,w2,w3,w4],[w75,w7,w0,w1,w2,w3,w4],[w7,w0,w1,w2,w3,w68,w4],[w73,w7,w0,w1,w2,w3,w4],[w7,w0,w1,w29,w3,w4],[w7,w0,w18,w1,w3,w4],[w173,w0,w5,w1,w2,w3,w4],[w7,w0,w120,w1,w2,w3,w4],[w171,w0,w5,w1,w2,w3,w4],[w7,w0,w119,w1,w2,w3,w4],[w6,w0,w41,w1,w2,w3,w4],[w50,w0,w1,w37,w2,w3,w4],[w26,w7,w0,w37,w2,w3,w4],[w7,w0,w1,w145,w2,w3,w4],[w210,w7,w0,w1,w2,w3,w4],[w50,w0,w37,w2,w3,w4],[w7,w40,w0,w37,w2,w3,w4],[w85,w7,w0,w37,w2,w3,w4],[w7,w11,w0,w37,w2,w3,w4],[w7,w0,w37,w2,w3,w158,w4],[w162,w7,w0,w37,w2,w3,w4],[w7,w0,w145,w37,w2,w3,w4],[w210,w7,w0,w37,w2,w3,w4],[w25,w7,w0,w37,w2,w3,w4],[w50,w0,w1,w2,w3,w38,w4],[w50,w0,w1,w2,w38,w4],[w25,w7,w0,w1,w2,w38,w4],[w7,w0,w1,w2,w3,w157,w4],[w202,w7,w0,w1,w2,w3,w4],[w7,w46,w0,w1,w2,w38,w4],[w84,w7,w0,w1,w2,w38,w4],[w7,w11,w0,w1,w2,w38,w4],[w7,w0,w1,w2,w38,w158,w4],[w164,w7,w0,w1,w2,w38,w4],[w26,w7,w0,w1,w2,w38,w4],[w7,w0,w1,w2,w157,w38,w4],[w202,w7,w0,w1,w2,w38,w4],[w7,w0,w1,w32,w3,w4],[w28,w7,w0,w1,w3,w4],[w113,w7,w11,w0,w1,w2,w3],[w8,w7,w11,w0,w1,w2,w3],[w7,w173,w0,w1,w2,w3,w4],[w8,w26,w7,w0,w1,w2,w3],[w25,w8,w7,w0,w1,w2,w3],[w7,w171,w0,w1,w2,w3,w4],[w8,w0,w5,w258,w1,w2,w3],[w0,w9,w1,w96,w2,w3,w4],[w99,w0,w5,w1,w2,w4],[w0,w5,w1,w144,w2,w3,w4],[w0,w5,w1,w265,w2,w3,w4],[w85,w0,w9,w1,w2,w3,w4],[w6,w78,w0,w5,w1,w2,w3],[w74,w0,w5,w41,w1,w3,w4],[w0,w41,w1,w23,w2,w3,w4],[w0,w41,w1,w2,w3,w27,w4],[w78,w0,w5,w1,w2,w3],[w0,w9,w1,w2,w3,w108,w4],[w100,w0,w5,w2,w3,w4],[w0,w5,w1,w2,w3,w156,w4],[w0,w5,w1,w2,w3,w276,w4],[w84,w0,w9,w1,w2,w3,w4],[w0,w5,w103,w1,w3,w4],[w71,w0,w9,w1,w2,w3,w4],[w8,w71,w0,w5,w1,w2,w3],[w11,w0,w5,w63,w1,w2,w3],[w0,w9,w63,w1,w2,w3,w4],[w22,w0,w63,w1,w2,w3,w4],[w6,w168,w11,w0,w1,w2,w3,w4],[w6,w11,w0,w9,w1,w2,w3,w4],[w6,w22,w11,w0,w1,w2,w3,w4],[w8,w6,w11,w0,w5,w1,w2,w3],[w6,w40,w1,w2,w3,w4],[w6,w0,w1,w147,w2,w3,w4],[w6,w0,w1,w67,w2,w3,w4],[w6,w0,w1,w23,w16,w2,w3,w4],[w8,w6,w0,w1,w23,w2,w3,w4],[w6,w0,w1,w261,w2,w3,w4],[w6,w0,w1,w2,w98,w4],[w6,w0,w1,w184,w2,w3,w4],[w6,w0,w462,w1,w2,w3,w4],[w6,w10,w0,w1,w2,w3,w4],[w6,w13,w0,w1,w2,w3,w4],[w6,w13,w0,w1,w2,w3],[w6,w176,w0,w1,w2,w3,w4],[w6,w176,w1,w2,w3,w4],[w6,w329,w0,w1,w2,w3,w4],[w6,w175,w0,w1,w2,w3,w4],[w6,w114,w0,w1,w2,w3,w4],[w6,w114,w1,w2,w3,w4],[w6,w0,w76,w1,w2,w3,w4],[w6,w46,w1,w2,w3,w4],[w6,w0,w1,w150,w2,w3,w4],[w6,w0,w1,w16,w2,w3,w27,w4],[w8,w6,w0,w1,w2,w3,w27,w4],[w6,w0,w1,w2,w3,w68,w4],[w6,w0,w95,w2,w3,w4],[w6,w0,w1,w266,w2,w3,w4],[w6,w0,w1,w2,w3,w195,w4],[w6,w0,w468,w1,w2,w3,w4],[w6,w82,w0,w1,w2,w3,w4],[w6,w169,w0,w1,w2,w3,w4],[w6,w169,w1,w2,w3,w4],[w6,w0,w1,w29,w3,w4],[w6,w0,w18,w1,w2,w3,w4],[w6,w0,w18,w1,w3,w4],[w8,w6,w21,w0,w1,w2,w3],[w0,w41,w1,w96,w2,w3,w4],[w6,w0,w1,w476,w2,w3,w4],[w99,w6,w0,w1,w2,w4],[w6,w0,w1,w144,w2,w3,w4],[w6,w0,w1,w96,w16,w2,w3,w4],[w8,w6,w0,w1,w96,w2,w3,w4],[w6,w0,w1,w494,w2,w3,w4],[w6,w0,w1,w265,w2,w3,w4],[w85,w0,w41,w1,w2,w3,w4],[w85,w6,w0,w1,w16,w2,w3,w4],[w8,w85,w6,w0,w1,w2,w3,w4],[w6,w0,w254,w1,w2,w3,w4],[w111,w0,w63,w1,w2,w3,w4],[w111,w6,w11,w0,w1,w2,w3,w4],[w6,w45,w0,w1,w191,w3,w4],[w0,w41,w1,w2,w3,w108,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 396) (nx := stop_x_6) (decHints stop_P 4396 [148636543468593154,2368999095106666766,5625013541086175808,5323498920219788000,5251486485017937735,2477515338676651563,506107470293241368,16663921566064575506,2747774193357692433,75999354814473998,15833771990936313920,8149015198850482658,2476984617027436816,16172672964824072312,72732700106041456,5437008308967841793,8148984310003794038,2819889040684630020,16317071994966380146,5105915687994474752,1154066371668904974,12989017131981226240,4689444447113716290,4953074776030703028,16376214300227583046,1061774791708718144,1969495960937738468,9376565071607569176,3757183249292464149,4908452191734391362,3850073153000916053,4991996584536798302,1979019041063453253,12912993496367325687,1960529653193355809,2602645325170963253,2369775088226868034,12890465077038363171,10141013734282452546,2180272314474859708,2171267540034920933,4806102030650471223,6157959282573843287,8302204978524644635,1969510382932476452,8482286291399897639,2427920899192345570,1977299186637616142,16452179759372322075,17820612217703493775,18006550372907965316,1297354476818380913,72093955332645348,5923147488339043344,3440673992648668227,2382652766126216238,1018983680216016818,2306124561533494011,2368928795874033707,1476654166697050286,4683762176960315970,298364643600315426,1301579917751935554,4747108608823730702,145014734098150434,1360651417177686530,152563101858939136,3467843181616381472,442129302717206608,16590734641445470882,4612765743160104464,18091243437332706338,2319442061086630368,2306441554516910304,1274815679223313470,3621527488155464219,120489990554985524,144682810998915088,4674773799497032206,2603716257534582816,4479972222553965122,2234351535116342031,2171935558274778370,585430844117500128,4747470161186890992,2314885739742553088,16145701536859754526,1459506385952968992,1017824519525539842,1873780719053832704,5854697452172493056,76649228147950112,3765259007061795856,279888041632118098,1160998389603762208,3467824628162895029,292175441087750208,72082064903635024,3599014485341455664,1244138149980143682,13608539155242867524,3155831898784316635,135459889704075842,16213265452409947198,63646360184888864,1590023822982070816,2323120872929493286,1162175223496320002,361484250418909105,18087295043274408451,16434808280389313024,5602284267330135056,2174600687382702878,13548503471153656292,1157440578505294306,7112325175401838094,2288433472898823796,4638723078310293761,17651328845206286448,16222038702432325750,2194416602485706272,10993080766173713,506497793447235335,12683295467875865063,1257649163063455858,1135511838669881575,17829755217048987504,7017701555244892330,7687490779410992737,5701559465743097863,4899963819087630605,12690616121821695936,8368322397518938159,2482086074256484113,8206309422668850983,4841620507357167842,10141187506476630836,4477776783783279804,2180602327084479204,8017165881844731068,13555344369700436168,3111496832064932207,3756621055556199140,4908400510378538270,5900374249006314035,16263099976196968930,72406255753304848,1018978183193830434,6057343337344684629,4478023140680802994,13057358310634343109,8194076382216526705,1959948413724161343,6003548404418026786,5886808564523804503,16381595366981333427,3522434063089411440,3617264978049769959,1221973150056002062,8434808299520463095,3108932303675929911,8302143137114648405,2099270574805267029,6292908716613638997,1963049589487610615,2454025163866839893,2531918153003805431,8218536270269981211,16309190377667787439,5896651393387668817,3325101643555087655,12334837240816315477,12666089933156405218,18086015628810862126,1008647050417540082,16006706877180182458,2017508041650205535,17429519858562953919,16252968234279730983,3612097054188311072,2453930608163695139,16301638820525314577,156424985959969717,1157885670980518430,2455399894581583874,16225945475157732001,1018855517299286304,12948942097251287594,13484395425498903075,3612799645089807547,5828286901739465138,1282151655383556690,2369770965105180688,1242469514886433586,4261304790040842752,64886244867867106,459368356010918146,6193872258665047310,6797585633460400363,16165093482987642992,13263683711285283725,1009088951395291167,7515100632225722546,16168205264151995904,5991488590093226000,6918943001211363381,5425436111743836174,1973053696495477730,1958544832840756774,7053247256959263154,2535826628490437137,78285666136238002,2666694272989847584,3521845029665050144,144645350284599299,12817840896543330274,7053347880226397025,3703422778272261390,5815651522767552614,4602782951107726348,17302392047276253296,16538542434487492739,242825803267726017,16936666772550014211,1737070158684368952,2310371760624337179,1949496673137897995,5828133250449539504,339089393282396166,2171268412412665346,2314328904633954272,12835264435750756384,3327349914105683978,2907955928423222822,7354395878179857051,7471787001908434465,9740995057050163,153128232284062178,3364787202235740204,9194944034875187712,12367555291656912661,12826764082172535474,1596842326791039758,16144859710394932258,3341608235791614233,16509651349152353127,2314382019641692913,72446915946348801,13766986950604116782,1009369335472456227,2368981434022060390,2679477951947548203,14007025736911691872,12831513039345877505,17490091230367762,8207009269183311362,2473006513604396834,1305955939613999621,3828937234741990139,77151769387344384,7072761606812205328,12805469931263118155,3842416075576779370,12370088219187225259,2385419210263257120,2464914854467604481,2237763182601054527,2747789702820728365,7040844903338862094,15127839758864493119,7070196410996907810,14278147111292875307,1301786768180386657,1306342963397320736,2184775912759898707,16286421432728027618,5791631328577494537,3463550688239392256,1649069166145745749,7073663343214465280,1301787320229999286,12385242617798688,2462120252441497601,3179068732330860588,2328325891714767650,16153042057082055467,16149998583123617065,16289521128325649075,72146526134227505,2097302055157751824,16149093848210879795,16407163974541319739,79693818563002881,1020541276129463809,12682877581530388607,2029750395861119009,1274829973741379616,3108242410220559131,16151843549713080915,3017537262676244265,2319391544301200677,16285299012300116517,2522584111363796992,4476595701988596421,1828496771099263491,1393074821651235090,3103299417739231488,12826850089182040065,144680341902066210,2473951882068754718,2442391503761379891,14852976987013709886,16189154240394832352,12331606876552833721,145560302339119584,5255301073408606,5917177122893668353,16149909237935432274,17430370928993722157,2473129434402464465,2675795550882901279,11190927968049357410,144368196783293154,459368356010918246,10949673473758225678,4521330515575999,148056945232784146,136548365733351950,16183675229791708446,3407900727792655989,18086539597953694471,3107730102557847841,195894145621242411,193771879225041067,3134350291033529376,99666408555741472,1020541276129472001,432363225233892799,16163436750941808142,6944797145038203680,1229025363175474688,433804939538818560,144709349294498306,2377921038456531774,3171957051209622302,2306603811669674672,10806998819192833362,14279557759030784544,3537202652782504807,3703419054353965603,6250802790225294181,11958494072568304309,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w84,w0,w41,w1,w2,w3,w4],[w71,w0,w41,w1,w2,w3,w4],[w0,w41,w63,w1,w2,w3,w4],[w6,w45,w0,w41,w1,w3,w4],[w74,w6,w0,w41,w1,w3,w4],[w6,w11,w0,w41,w1,w2,w3,w4],[w6,w0,w451,w1,w2,w3,w4],[w6,w0,w41,w1,w2,w3,w538],[w6,w78,w0,w41,w1,w2,w3],[w6,w78,w0,w1,w2,w3,w4],[w6,w78,w0,w1,w2,w3],[w100,w6,w0,w2,w3,w4],[w6,w0,w1,w497,w2,w3,w4],[w6,w0,w1,w16,w2,w3,w108,w4],[w8,w6,w0,w1,w2,w3,w108,w4],[w6,w0,w1,w2,w3,w156,w4],[w6,w0,w1,w500,w2,w3,w4],[w6,w0,w1,w2,w3,w276,w4],[w84,w6,w0,w1,w16,w2,w3,w4],[w84,w8,w6,w0,w1,w2,w3,w4],[w6,w0,w1,w508,w3,w4],[w6,w0,w103,w1,w2,w3,w4],[w6,w0,w103,w1,w3,w4],[w71,w6,w45,w0,w1,w2,w3,w4],[w8,w71,w6,w0,w1,w2,w3],[w6,w45,w0,w63,w1,w2,w3,w4],[w6,w11,w0,w63,w1,w2,w3],[w328,w6,w0,w1,w2,w3,w4],[w6,w45,w175,w0,w1,w2,w3,w4],[w6,w137,w0,w1,w2,w3,w4],[w6,w102,w0,w1,w2,w3,w4],[w6,w45,w11,w1,w2,w3,w4],[w6,w137,w11,w0,w1,w2,w3,w4],[w6,w133,w0,w1,w2,w3,w4],[w8,w6,w11,w0,w1,w2,w3],[w6,w115,w1,w2,w3,w4],[w6,w0,w1,w143,w2,w3,w4],[w6,w0,w142,w1,w2,w3,w4],[w8,w26,w6,w0,w1,w2,w3],[w6,w116,w1,w2,w3,w4],[w6,w0,w1,w2,w3,w155,w4],[w6,w330,w0,w1,w2,w3,w4],[w6,w237,w0,w1,w2,w3,w4],[w25,w8,w6,w0,w1,w2,w3],[w6,w0,w1,w149,w2,w3,w4],[w0,w9,w105,w1,w2,w3,w4],[w0,w5,w458,w1,w2,w3,w4],[w0,w5,w105,w1,w16,w2,w3,w4],[w8,w0,w5,w105,w1,w2,w3,w4],[w0,w9,w5,w1,w2,w53,w4],[w33,w0,w5,w1,w2,w53,w4],[w0,w34,w5,w1,w2,w53,w4],[w69,w0,w5,w1,w2,w53,w4],[w0,w5,w1,w16,w2,w53,w4],[w0,w5,w1,w2,w53,w4,w12],[w30,w0,w5,w1,w2,w53,w4],[w8,w0,w5,w1,w2,w53,w4],[w15,w0,w9,w5,w1,w2,w4],[w15,w0,w5,w1,w2,w42,w4],[w33,w15,w0,w5,w1,w2,w4],[w22,w15,w0,w5,w1,w2,w4],[w15,w0,w34,w5,w1,w2,w4],[w15,w0,w5,w1,w2,w4,w160],[w69,w15,w0,w5,w1,w2,w4],[w21,w15,w0,w5,w1,w2,w4],[w15,w0,w5,w1,w16,w2,w4],[w15,w0,w5,w1,w2,w4,w12],[w30,w15,w0,w5,w1,w2,w4],[w8,w15,w0,w5,w1,w2,w4],[w135,w0,w9,w5,w1,w2,w3,w4],[w22,w135,w0,w5,w1,w2,w3,w4],[w8,w135,w0,w5,w1,w2,w3],[w0,w5,w457,w1,w2,w3,w4],[w10,w24,w5,w1,w2,w3,w4],[w13,w24,w0,w5,w1,w2,w3,w4],[w13,w24,w0,w5,w1,w2,w3],[w21,w24,w0,w9,w1,w2,w3,w4],[w379,w0,w5,w1,w2,w3,w4],[w24,w0,w5,w76,w1,w2,w3,w4],[w22,w24,w0,w34,w1,w2,w3,w4],[w0,w5,w459,w1,w2,w3,w4],[w82,w24,w0,w5,w1,w2,w3,w4],[w24,w0,w5,w1,w29,w3,w4],[w24,w0,w18,w5,w1,w2,w3,w4],[w24,w0,w18,w5,w1,w3,w4],[w8,w21,w24,w0,w5,w1,w2,w3],[w0,w9,w56,w23,w2,w3,w4],[w0,w5,w48,w23,w2,w4],[w0,w5,w56,w67,w2,w3,w4],[w0,w5,w247,w1,w2,w3,w4],[w39,w0,w9,w1,w2,w3,w4],[w33,w39,w0,w1,w2,w3,w4],[w39,w0,w34,w1,w2,w3,w4],[w69,w39,w0,w1,w2,w3,w4],[w39,w0,w5,w1,w16,w2,w3,w4],[w8,w39,w0,w5,w1,w2,w3,w4],[w39,w0,w1,w2,w511,w3,w4],[w39,w0,w438,w1,w2,w3,w4],[w39,w0,w1,w2,w3,w4,w532],[w39,w0,w247,w1,w2,w3,w4],[w39,w0,w1,w16,w2,w3,w4],[w39,w0,w1,w2,w3,w4,w12],[w30,w39,w0,w1,w2,w3,w4],[w8,w39,w0,w1,w2,w3,w4],[w336,w0,w5,w1,w2,w3,w4],[w13,w0,w5,w1,w56,w2,w3],[w0,w9,w5,w1,w48,w2,w4],[w57,w0,w9,w5,w1,w2,w4],[w0,w9,w5,w1,w52,w2,w3,w4],[w0,w9,w5,w1,w52,w2,w3],[w0,w5,w1,w483,w2,w3,w4],[w33,w0,w5,w1,w48,w2,w4],[w57,w33,w0,w5,w1,w2,w4],[w33,w0,w5,w1,w52,w2,w3],[w334,w0,w5,w1,w2,w3,w4],[w0,w34,w5,w1,w48,w2,w4],[w57,w0,w34,w5,w1,w2,w4],[w0,w34,w5,w1,w52,w2,w3],[w26,w0,w5,w185,w3,w4],[w26,w0,w5,w48,w2,w4],[w8,w26,w0,w5,w56,w2,w3],[w69,w0,w5,w1,w48,w2,w4],[w0,w5,w1,w48,w16,w2,w4],[w0,w5,w1,w48,w2,w4,w12],[w30,w0,w5,w1,w48,w2,w4],[w8,w0,w5,w1,w48,w2,w4],[w69,w57,w0,w5,w1,w2,w4],[w57,w0,w5,w1,w16,w2,w4],[w57,w0,w5,w1,w2,w4,w12],[w30,w57,w0,w5,w1,w2,w4],[w57,w8,w0,w5,w1,w2,w4],[w0,w5,w1,w52,w16,w2,w3],[w8,w0,w5,w1,w52,w2,w3],[w0,w419,w5,w1,w52,w2,w3],[w309,w0,w5,w1,w52,w2,w3],[w0,w5,w1,w482,w52,w2,w3],[w0,w5,w1,w52,w2,w519,w3],[w299,w0,w5,w1,w52,w2,w3],[w310,w0,w5,w1,w52,w2,w3],[w8,w163,w0,w5,w1,w2,w3],[w49,w13,w0,w5,w1,w2,w3],[w0,w9,w35,w1,w2,w3,w4],[w33,w0,w35,w1,w2,w3,w4],[w0,w34,w35,w1,w2,w3,w4],[w69,w0,w35,w1,w2,w3,w4],[w0,w5,w250,w1,w2,w3,w4],[w0,w5,w35,w1,w16,w2,w3,w4],[w8,w0,w5,w35,w1,w2,w3,w4],[w0,w447,w35,w1,w2,w3,w4],[w297,w0,w35,w1,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 396) (nx := stop_x_6) (decHints stop_P 4073 [1946962598592971184,5404349356478326062,360476127877144651,16328682260228911648,7072446790236262897,5828326428973736603,1036497388061204485,2455061035072152091,2482906103187313185,3342201346368479275,1252482703696505627,12367555418013804083,2473034058562677426,3625646258399023654,2747871036549832482,2742171152298156470,16299074752966495782,11178527334454420071,12745858070104924386,13124083198078229281,2522048914383773978,2432548951809789477,2030316506610736910,1957577244755764770,16292939497316770230,7074347664617394672,12332574736024035870,16148547833318983206,2194907147653902415,5425591743726645733,1307486657923931519,3459013007769346347,12849494275102233058,15560977203474115370,11958653856993432242,1209991800271745072,270762171622432784,2385520485153760514,12745805223415578907,12689737347222146601,12804044978400878081,2680400626530127873,144679996172009701,193901191112630059,6535482524320181102,3146642136009452318,12327018492781210539,2675139278482942753,16308187489516863011,12334761382496063984,17448386546399981183,2473023911753801809,2452966813917382703,5827649094627230379,13380869740749069351,3252103272262807081,17376623155744989724,7727928926307265477,6874206487364769435,171193319170644844,226602891150012690,3099570193205174306,2377925556508885346,9160990283622720782,1288611135382170415,3324696816290779697,11729047069726518203,1020661401793929883,2531714643293053921,12745756536139918123,3625646258407936554,16223762333658324513,16328701679486702112,12951151529467032498,11385628989436178979,13699882086777648609,4468141624825901682,2381842357330977083,145171689903563538,5908740310310720062,1014121356026847538,2572595258045047314,16407108376351386126,2184494370437444128,3611452741460895058,2842366350246142755,2171634640604000739,2430577449963237923,2539506556031019953,13124164475066405458,2450239749870379617,2747231171562852912,2382405487579664398,2531953319458525714,12331915484465316291,15141984003473597131,2675226269037226930,5828221974448556818,6917782113508123186,454970079264641286,1179967386221759237,3630097081467536912,28710860483461973,7355801394967832610,6871197845230599761,13889353455138854493,11979101557739622752,6971786512214353334,892106441817940321,1589302338084819142,6606619875922237025,12767259840311875134,6587476625168160278,6605333950987851690,11583471141533579242,12446359847077651980,1057715409791883802,16886905786755492411,8555179722635911440,14604252252565579605,12948241824699464621,4484295894532336147,14581313344661838637,1612770466154109869,7018316749171811862,12392146296842643163,18329593243944874214,13911192695089647117,8943249170722715159,12955918098731788225,8962556956209406817,17356671697001641638,15785639205843231728,12307324159619333324,17783696702214557375,1591568486956896072,13791412801117753830,12944302618636122991,11650735727098007212,18061669673024223905,1015108037291446029,16096258789651570534,12410282757598440176,18157135664567530412,14757716395017686209,14699678498886200572,3874090701317121740,14730366281984142172,2158272673131206321,12944369849111390768,1513736547344703404,8717296581505653274,135016483033046950,17870810718058191527,12444306291565408285,13410208320517181859,14964023387135884966,14284029589238559651,13371092820282141900,10335495002397588406,9955836973261501368,9235476833265299490,12110526302743822986,13284256059880489912,6989875141395841971,6138424988099748134,1036406266461168227,1949603605697144320,7350426920602198927,13843496815063427727,4576262622645590049,7360688903242809953,7881118367206811234,6255536943265477046,1297335845655215295,2753198075409334561,17690457212860950146,73858110133601003,12830756761642280545,12761899595271058016,15057209076808204578,1031343967514841638,10227920087087649247,17324773760760346658,2500256601891418397,3368325284724354293,1032959618916610528,17880001421518960335,14967978618090807425,432599040139994631,1958505088688195118,18308457054889447055,8854332985136242694,5425572979347218542,6775121381632794728,2332871526674566973,436292905477407009,1009744416320131073,7018297413002462722,16115677534120640529,7256632784062934033,7157679963629818208,145439764814891114,6989605731599254022,1252106263839684171,3842455547876016150,434070012402082016,434628323776529952,12745204612293068302,432915826418726068,4892165323884046,7931366324500246529,1009374440830656390,7360271642831971846,6944656594601988972,5432667230369617408,7717023927502910803,9712156998501404689,11963260498462056974,1878319762302312927,12136086095295261210,12275215353047130344,6019078501164516960,7829695192543439413,12110180751207589384,16734111536998004051,1157532930071561921,6138424988099674369,7268922096444307555,10157455975690298880,7089337058493358690,13142108892463963638,16076556119085294258,73753067108328481,18043109189490906654,1049057912382968349,13020018674531042830,1180050173226865492,9684465293159563520,5425436799441052127,12829354571413750434,6989604627815687348,3461244489797066662,5431347807908804123,6989869608787379787,1215990592699371744,6995861858308076883,15229546380787974,7358325498470368934,1181651070528828592,12745292947036045568,1252528532422223028,16168031933526214310,76579207045756080,1153859602964680705,1586962575995044112,3537047547090961942,16168450751653623323,7016998903902240864,6918855362414121056,16145510635485028576,13135698295047328096,135396086640941876,4475419822959616414,8782023663179298272,1266107399099361374,2918829198097809960,2443218446625309314,1254403274794893954,7161201769733689446,436292836743509612,9325574395305944606,4071271752905655915,9124548397899481948,13022803847974363615,722277030353587108,720859209258953291,13987611768444828858,29855102058145900,9816381749558381078,14591920139799934442,3530846298786830470,4289694293928982715,2440703074143159224,1253464526155582393,10404044505878630,1759617955685860870,14450503160854241643,11791359896921509510,5425458875558125406,11574357566623999162,1047798025194314266,99086480803313066,9712721458025367568,6919282823945270581,14103087359992532993,1635236259048468097,828956004136846854,1745245162554723201,1014014703480890289,13989222451166554242,7017004435150868097,7256987924210651232,1252106661898859339,2663575027202396262,9707140524579971507,11594518344572999345,8139669775329756595,2440852103386735009,720859209210136079,12264331532493819576,28060740140261211,4267260951843110934,12131548674950150203,4074245834651232785,16972524057313032795,16725308582204149266,12950165855336040480,7090396865931389059,1591605643987937320,7364884025367922178,3683364637661928954,6995861856767205600,17772951610063847686,150332150200271548,3842497803000480006,1153209993636348416,3842523887415008758,1181651820851102208,2377918611519004688,145810635900528139,9375399448150017542,4504702997894678,3593704058225309011,12710565943702658552,3459046059229144244,1035944676729447253,78950624]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w250,w35,w1,w2,w3,w4],[w279,w0,w35,w1,w2,w3,w4],[w0,w35,w1,w16,w2,w3,w4],[w0,w35,w1,w2,w3,w4,w12],[w30,w0,w35,w1,w2,w3,w4],[w8,w0,w35,w1,w2,w3,w4],[w0,w118,w9,w5,w1,w2,w3,w4],[w22,w0,w118,w5,w1,w2,w3,w4],[w8,w0,w118,w5,w1,w2,w3],[w0,w408,w5,w23,w2,w3,w4],[w19,w0,w9,w23,w2,w3,w4],[w22,w19,w0,w23,w2,w3,w4],[w19,w0,w5,w67,w2,w3,w4],[w75,w19,w0,w5,w2,w3,w4],[w19,w0,w5,w23,w16,w2,w3,w4],[w8,w19,w0,w5,w23,w2,w3,w4],[w0,w5,w93,w1,w2,w3,w4],[w10,w19,w5,w1,w2,w3,w4],[w19,w0,w5,w187,w2,w3,w4],[w13,w19,w0,w5,w1,w2,w3,w4],[w13,w19,w0,w5,w1,w2,w3],[w21,w19,w0,w9,w1,w2,w3,w4],[w26,w19,w0,w9,w5,w2,w3,w4],[w352,w0,w5,w1,w2,w3,w4],[w19,w0,w5,w183,w2,w3,w4],[w19,w0,w5,w76,w1,w2,w3,w4],[w22,w19,w0,w34,w1,w2,w3,w4],[w0,w5,w448,w1,w2,w3,w4],[w19,w0,w5,w189,w2,w3,w4],[w82,w19,w0,w5,w1,w2,w3,w4],[w19,w0,w5,w1,w29,w3,w4],[w19,w0,w18,w5,w1,w2,w3,w4],[w19,w0,w18,w5,w1,w3,w4],[w8,w21,w19,w0,w5,w1,w2,w3],[w19,w0,w5,w120,w2,w3,w4],[w8,w26,w19,w0,w5,w2,w3],[w0,w5,w1,w485,w2,w3,w4],[w0,w5,w1,w2,w3,w527,w4],[w102,w11,w0,w5,w1,w2,w3],[w26,w102,w0,w5,w1,w2,w3],[w25,w102,w0,w5,w1,w2,w3],[w354,w0,w5,w1,w2,w3,w4],[w361,w0,w5,w1,w2,w3,w4],[w0,w411,w5,w1,w2,w3,w4],[w388,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w487,w2,w3,w4],[w74,w0,w5,w1,w147,w3,w4],[w0,w5,w1,w2,w514,w3,w4],[w74,w0,w5,w1,w150,w3,w4],[w0,w9,w141,w1,w2,w3,w4],[w0,w5,w466,w1,w2,w3,w4],[w0,w5,w141,w1,w16,w2,w3,w4],[w8,w0,w5,w141,w1,w2,w3,w4],[w0,w9,w5,w51,w2,w3,w4],[w33,w0,w5,w51,w2,w3,w4],[w0,w34,w5,w51,w2,w3,w4],[w69,w0,w5,w51,w2,w3,w4],[w0,w5,w51,w16,w2,w3,w4],[w0,w5,w51,w2,w3,w4,w12],[w30,w0,w5,w51,w2,w3,w4],[w8,w0,w5,w51,w2,w3,w4],[w14,w0,w9,w5,w2,w3,w4],[w14,w0,w5,w2,w42,w3,w4],[w33,w14,w0,w5,w2,w3,w4],[w22,w14,w0,w5,w2,w3,w4],[w14,w0,w34,w5,w2,w3,w4],[w14,w0,w5,w2,w3,w4,w160],[w69,w14,w0,w5,w2,w3,w4],[w21,w14,w0,w5,w2,w3,w4],[w14,w0,w5,w16,w2,w3,w4],[w14,w0,w5,w2,w3,w4,w12],[w30,w14,w0,w5,w2,w3,w4],[w8,w14,w0,w5,w2,w3,w4],[w134,w0,w9,w5,w1,w2,w3,w4],[w22,w134,w0,w5,w1,w2,w3,w4],[w8,w134,w0,w5,w1,w2,w3],[w0,w5,w463,w1,w2,w3,w4],[w10,w31,w5,w1,w2,w3,w4],[w13,w31,w0,w5,w1,w2,w3,w4],[w13,w31,w0,w5,w1,w2,w3],[w21,w31,w0,w9,w1,w2,w3,w4],[w0,w407,w5,w1,w2,w3,w4],[w31,w0,w5,w76,w1,w2,w3,w4],[w22,w31,w0,w34,w1,w2,w3,w4],[w0,w5,w467,w1,w2,w3,w4],[w82,w31,w0,w5,w1,w2,w3,w4],[w31,w0,w5,w1,w29,w3,w4],[w31,w0,w18,w5,w1,w2,w3,w4],[w31,w0,w18,w5,w1,w3,w4],[w8,w21,w31,w0,w5,w1,w2,w3],[w348,w0,w5,w1,w2,w3,w4],[w13,w0,w5,w1,w2,w3,w64],[w0,w9,w1,w2,w64,w27,w4],[w44,w0,w9,w1,w2,w3,w4],[w0,w9,w5,w47,w2,w3,w4],[w59,w0,w9,w5,w2,w3,w4],[w0,w9,w5,w1,w2,w3,w54,w4],[w0,w9,w5,w1,w2,w3,w54],[w0,w5,w1,w2,w512,w3,w4],[w33,w44,w0,w1,w2,w3,w4],[w33,w0,w5,w47,w2,w3,w4],[w33,w59,w0,w5,w2,w3,w4],[w33,w0,w5,w1,w2,w3,w54],[w0,w5,w47,w2,w27,w4],[w0,w5,w1,w2,w64,w68,w4],[w0,w5,w243,w1,w2,w3,w4],[w44,w0,w34,w1,w2,w3,w4],[w69,w44,w0,w1,w2,w3,w4],[w44,w0,w5,w1,w16,w2,w3,w4],[w8,w44,w0,w5,w1,w2,w3,w4],[w44,w0,w1,w2,w513,w3,w4],[w44,w0,w421,w1,w2,w3,w4],[w44,w0,w1,w2,w3,w4,w533],[w44,w0,w243,w1,w2,w3,w4],[w44,w0,w1,w16,w2,w3,w4],[w44,w0,w1,w2,w3,w4,w12],[w30,w44,w0,w1,w2,w3,w4],[w8,w44,w0,w1,w2,w3,w4],[w342,w0,w5,w1,w2,w3,w4],[w0,w34,w5,w47,w2,w3,w4],[w59,w0,w34,w5,w2,w3,w4],[w0,w34,w5,w1,w2,w3,w54],[w69,w0,w5,w47,w2,w3,w4],[w0,w5,w47,w16,w2,w3,w4],[w0,w5,w47,w2,w3,w4,w12],[w30,w0,w5,w47,w2,w3,w4],[w8,w0,w5,w47,w2,w3,w4],[w25,w0,w5,w47,w2,w4],[w69,w59,w0,w5,w2,w3,w4],[w59,w0,w5,w16,w2,w3,w4],[w59,w0,w5,w2,w3,w4,w12],[w30,w59,w0,w5,w2,w3,w4],[w8,w59,w0,w5,w2,w3,w4],[w25,w0,w5,w1,w190,w4],[w0,w5,w1,w16,w2,w3,w54],[w25,w8,w0,w5,w1,w2,w64],[w8,w0,w5,w1,w2,w3,w54],[w0,w429,w5,w1,w2,w3,w54],[w284,w0,w5,w1,w2,w3,w54],[w0,w5,w1,w498,w2,w3,w54],[w0,w5,w1,w2,w3,w54,w531],[w285,w0,w5,w1,w2,w3,w54],[w301,w0,w5,w1,w2,w3,w54],[w161,w8,w0,w5,w1,w2,w3],[w81,w13,w0,w5,w1,w2,w3],[w0,w9,w36,w1,w2,w3,w4],[w33,w0,w36,w1,w2,w3,w4],[w0,w34,w36,w1,w2,w3,w4],[w69,w0,w36,w1,w2,w3,w4],[w0,w5,w253,w1,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 396) (nx := stop_x_6) (decHints stop_P 3902 [13118986817901041174,436292811865934692,17788363176803721494,64741444561388317,73753138433827342,2158262638123133441,3593659893714758371,18042750839698364959,1160269131189060637,13448787435137659040,7642906147228564028,12264800881941157376,11619814436093274658,12254296098008142139,14101810737465734483,1449589562848555457,9953148838882294714,16222265099569204767,2034284674769490208,8537384007976357416,7039942115455275278,7357586566935584542,15782426048975467167,986294920257003563,16207605969119329499,1067178383395073632,15123363593520701648,1134854053333852160,2738776796339045023,1594662537983844719,4746624800137535334,2477917884915974167,6930592608213540344,17753671464929879584,11485898030744299033,18177055535733825971,7040852477148782665,1261588875907752032,2259107726948867840,7394877601977893486,2765815328639247910,7040786597741471275,4175527476603297538,12340389725042565626,6980968791591220639,2477917888926777362,310622226645585512,7521493379077768734,1302103680356520032,2388702363057326120,6373551449923873,13114781411093908257,470093311882173956,12763958934860337414,17438309251683592996,16092902953063076085,16210127145377366865,12755407919660206290,2261090872347197982,5899484626961506318,16092862430561497604,16201964250793674321,13898224990235729393,16150402423400227326,1011632297872105632,2384746023614468106,8035862030562155170,12836300968002046625,2888972849894372291,3607700923483165152,2888972871007208277,1307551193546949122,3324534077315424782,2387535796973503112,1755034425327583521,9489686638996889890,6784717378178003426,1594987556321828387,4785152465134177,1228108472720250161,76562439440806411,1202754799527191056,76562430783840930,1228112784650490640,1224998893259907595,2388704279070122274,6138424984073216289,3106923141251211875,12837425126804906466,4521329808187826,2892018093629026561,2166707381879353346,13137015622745137714,49786002926145025,12790252951927914930,4750006699537681,12691671730849581857,1950542569805033473,1953213000532230577,9345454463060220803,1953154979863351775,122073354520015072,1982064014220440398,1952393224731604576,5441676757619311025,1011073516755452339,1975984221027242267,7350349594231517775,13164404445479185928,3796789602753294470,13023478734748399708,2158557605863795900,12804266665711022517,11867067488754015732,7783540053044054859,5419153937352524984,1229003127021419699,12936713105441823691,14684914346485298364,1263378767171963818,12919568392019511483,13511840925931307915,16579466271910062108,12891024320383817233,7418868922456611645,7360603585697047007,16088579649983964699,7024509205872383329,15233123218935144927,7358541657125368016,11976790185328644449,16106594046422949366,15788984439324670305,4091735106416073489,17033156654748642028,14727298051224247798,7052406537266271774,8049680874609958765,1290872926772158943,18402235477871994394,14644071503502116637,2159019592567382374,5124522667603453479,18157135109330002355,2161392241110753201,8583296628884102999,13814338500280480223,8205460281950084607,12762756139228536313,3874718193300719126,16116913147955868127,8205464075176160113,16076190537914212013,12004096293876921441,17330378782849069535,4196434165013071645,1919001936795454266,12444408558995808538,12296548772327931555,1241607784770994655,4304231413467498043,17734599067003744735,2890742200230638047,12829350337725578170,2317325759619940236,14679539934729610019,6610082547579883137,172848816093628603,2887406608672882946,6152393945408235138,2158942875794742054,10884621613167682277,5196580452296498715,440781371807728095,11467275718560285224,17877991014336147897,3110624632633861405,2370612058274248290,14643487119551432656,10803464927007295,2486305929992142866,7052364484520169912,1953372695280531499,93197912735356181,153142320822268432,6189667674681946726,17357005034072514562,9036224134805162013,5985145539629382946,12852008757883477790,12838402611163890238,2306457355737703409,16121181189370148047,9378848064235503233,17987135004649347919,3058471397735336221,364792811416085009,7122997386881798481,6200988661650384418,11486531022663388172,7079203076676396589,2157758760757912162,12853944352643343929,6219003045198113634,14219568634151260390,145552615468585152,1252394322914315782,10511303000867209472,1606460332056098406,6004730285484561942,13143634427259336222,16072879044902329845,5886416671042000273,1010501858319405072,17899144530878674259,5425437116865726749,13982364036950819490,5865399089866301632,9685432863392224565,13890615164058099103,1303265311719499104,13890509730859778325,1587045761399543072,13161265591636459873,7354770393716883973,11976023471178212885,868178665075467702,3521927133415933211,13020153227401388885,16516196707338686820,16937570178213229409,6165954754857919467,16658342124777956126,2158731703699054162,5972253709809345961,6172497703421162254,72375492046822156,12830756463895254529,145806297128051296,13135699391075672066,6211555112998196,2368952037732179041,441359386865066208,6980685366854967302,5425445573573875296,1010497393975309651,72076704058724358,13144760327166186800,6980614930190376437,14297713860865824352,434041037162624317,3798306215718642016,7716555148467635029,14102374986817736721,6962741928016591533,16797850375152335456,13880111755857863073,6004322823344688813,1153380112731777626,11868306814226740922,1418937005945576478,12837147569699856640,13095021470745342405,1153239353970004261,77986514350508898,7017000862502245974,3514510171673290085,7302074794159333861,6944657696272483611,6980684989854955083,16960949913735225696,63337587987005110,7355897791197283685,5996013298858253409,7735602947763299685,6581542924806697230,3842601885980078428,17864106658789866331,12443692892669737245,1290943570196276748,1057714388488296986,4193592185082407483,1609309063347545397,16876009136837075370,12748243719530012869,11617944630840242451,13093058915568145722,13464819169379070683,5645084372332311013,16115486848013320163,1252019455204762273,15009591983890534,12792112662936684038,7820559386346391062,6818908336651149544,13423905689786687967,9709937132300008036,11936004911658569354,4072943368565428490,607045091126584149,6028173681112481809,16725308552988715061,2184775913673819840,1144510456256410338,9319731134357485233,13294874075124181121,6570113101737430656,2718663837369654076,17704706652871833010,1262611145523158009,3842599730280748603,9350075031169851688,7305227171411427854,7054098018515117589,6224280718866273587,6004771302831167073,1635236258922194277,9814842946116212310,1880842248671783147,7307686306564934668,11664226381383509413,3835444802464943799,9806119152686900645,12109066961260198017,1765803949938542827,15256008864591860648,9443524525882551938,13284355047038655675,2454052459618480956,2776577038832742840,6981060689454574379,4609296105890230,7539553156919013377,436297904258948598,4615824517410914,3144039662907371521,1179979804556177440,2306781119028879616,16096146613630755328,2306781157340966049,72346083252002912,6967649170078172694,205362]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w5,w36,w1,w16,w2,w3,w4],[w8,w0,w5,w36,w1,w2,w3,w4],[w0,w450,w36,w1,w2,w3,w4],[w298,w0,w36,w1,w2,w3,w4],[w0,w253,w36,w1,w2,w3,w4],[w280,w0,w36,w1,w2,w3,w4],[w0,w36,w1,w16,w2,w3,w4],[w0,w36,w1,w2,w3,w4,w12],[w30,w0,w36,w1,w2,w3,w4],[w8,w0,w36,w1,w2,w3,w4],[w0,w117,w9,w5,w1,w2,w3,w4],[w22,w0,w117,w5,w1,w2,w3,w4],[w8,w0,w117,w5,w1,w2,w3],[w0,w5,w94,w1,w2,w3,w4],[w10,w20,w5,w1,w2,w3,w4],[w20,w0,w5,w1,w2,w197,w4],[w13,w20,w0,w5,w1,w2,w3,w4],[w13,w20,w0,w5,w1,w2,w3],[w20,w0,w9,w1,w2,w27,w4],[w21,w20,w0,w9,w1,w2,w3,w4],[w25,w20,w0,w9,w5,w1,w2,w4],[w360,w0,w5,w1,w2,w3,w4],[w20,w0,w5,w1,w2,w192,w4],[w20,w0,w5,w76,w1,w2,w3,w4],[w22,w20,w0,w1,w2,w27,w4],[w22,w20,w0,w34,w1,w2,w3,w4],[w0,w404,w5,w1,w2,w27,w4],[w20,w0,w5,w1,w16,w2,w27,w4],[w8,w20,w0,w5,w1,w2,w27,w4],[w20,w0,w5,w1,w2,w68,w4],[w73,w20,w0,w5,w1,w2,w4],[w0,w5,w455,w1,w2,w3,w4],[w82,w20,w0,w5,w1,w2,w3,w4],[w20,w0,w5,w1,w2,w199,w4],[w20,w0,w5,w1,w29,w3,w4],[w20,w0,w18,w5,w1,w2,w3,w4],[w20,w0,w18,w5,w1,w3,w4],[w8,w21,w20,w0,w5,w1,w2,w3],[w25,w8,w20,w0,w5,w1,w2],[w20,w0,w5,w119,w1,w2,w4],[w11,w0,w5,w262,w2,w3,w4],[w11,w0,w5,w1,w2,w274,w4],[w168,w0,w106,w1,w2,w3,w4],[w8,w11,w0,w5,w106,w1,w2,w3],[w8,w0,w5,w106,w1,w2,w3],[w11,w0,w5,w103,w1,w3,w4],[w71,w223,w0,w1,w2,w3,w4],[w333,w11,w0,w5,w1,w2,w3,w4],[w127,w11,w0,w5,w1,w2,w4],[w127,w0,w5,w1,w2,w4],[w8,w0,w5,w1,w186,w2,w3],[w8,w133,w11,w0,w5,w1,w3],[w341,w11,w0,w5,w1,w2,w3,w4],[w131,w11,w0,w5,w2,w3,w4],[w131,w0,w5,w2,w3,w4],[w8,w0,w5,w1,w2,w3,w196],[w384,w0,w5,w1,w2,w3,w4],[w353,w0,w5,w1,w2,w3,w4],[w11,w0,w5,w1,w67,w2,w3],[w0,w409,w5,w1,w2,w3,w4],[w236,w0,w5,w1,w2,w3,w4],[w136,w11,w5,w1,w2,w3,w4],[w11,w0,w5,w1,w2,w98,w4],[w11,w0,w5,w1,w184,w2,w3],[w0,w5,w464,w1,w2,w3,w4],[w87,w0,w5,w1,w2,w3,w4],[w10,w11,w0,w5,w1,w2,w3,w4],[w13,w11,w0,w5,w1,w2,w3],[w11,w0,w5,w76,w1,w2,w3],[w399,w0,w5,w1,w2,w3,w4],[w356,w0,w5,w1,w2,w3,w4],[w11,w0,w5,w1,w2,w3,w68],[w0,w405,w5,w1,w2,w3,w4],[w239,w0,w5,w1,w2,w3,w4],[w138,w11,w5,w1,w2,w3,w4],[w11,w0,w5,w95,w2,w3,w4],[w11,w0,w5,w1,w2,w3,w195],[w0,w412,w5,w1,w2,w3,w4],[w174,w0,w5,w1,w2,w3,w4],[w11,w0,w5,w1,w143,w2,w3],[w0,w406,w5,w1,w2,w3,w4],[w177,w0,w5,w1,w2,w3,w4],[w11,w0,w5,w1,w2,w3,w155],[w0,w9,w104,w1,w2,w3,w4],[w0,w452,w104,w1,w2,w3,w4],[w0,w5,w454,w1,w2,w3,w4],[w13,w112,w0,w5,w1,w2,w3],[w40,w0,w5,w1,w2,w109,w4],[w0,w5,w1,w2,w109,w4],[w362,w0,w5,w1,w2,w3,w4],[w40,w0,w9,w1,w2,w3,w4],[w22,w40,w0,w1,w2,w3,w4],[w40,w0,w5,w1,w16,w2,w3,w4],[w40,w0,w5,w1,w2,w3,w4,w12],[w30,w40,w0,w5,w1,w2,w3,w4],[w8,w40,w0,w5,w1,w2,w3,w4],[w10,w0,w1,w23,w2,w3,w4],[w332,w0,w1,w23,w2,w3,w4],[w0,w9,w17,w23,w2,w3,w4],[w61,w0,w9,w23,w2,w3,w4],[w0,w9,w1,w2,w3,w159,w4],[w203,w0,w9,w1,w2,w3,w4],[w0,w9,w1,w67,w2,w3,w4],[w75,w0,w9,w1,w2,w3,w4],[w114,w0,w1,w23,w2,w3,w4],[w22,w0,w1,w67,w2,w3,w4],[w0,w5,w17,w2,w159,w4],[w0,w5,w17,w67,w2,w3,w4],[w0,w5,w17,w23,w16,w2,w3,w4],[w8,w0,w5,w17,w23,w2,w3,w4],[w61,w0,w5,w67,w2,w3,w4],[w130,w0,w5,w1,w23,w2,w3],[w306,w0,w5,w1,w2,w3,w4],[w130,w0,w5,w1,w2,w3],[w386,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w278,w4],[w0,w5,w1,w2,w3,w522,w4],[w305,w0,w5,w1,w2,w3,w4],[w90,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w486,w3,w4],[w8,w75,w0,w5,w1,w2,w3],[w236,w136,w0,w5,w1,w2,w3,w4],[w363,w0,w5,w1,w2,w3,w4],[w22,w136,w0,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w272,w4],[w394,w0,w5,w1,w2,w98,w4],[w22,w0,w1,w2,w98,w4],[w0,w5,w1,w2,w272,w98,w4],[w314,w0,w5,w1,w2,w3,w4],[w8,w0,w5,w248,w1,w2,w3],[w87,w10,w0,w5,w1,w2,w3,w4],[w0,w5,w453,w1,w2,w3,w4],[w10,w0,w1,w2,w3,w27,w4],[w10,w21,w0,w1,w2,w3,w4],[w26,w10,w0,w5,w1,w2,w3,w4],[w10,w0,w5,w1,w3,w4,w12],[w30,w10,w0,w5,w1,w3,w4],[w25,w10,w0,w5,w1,w2,w3,w4],[w382,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w187,w2,w3,w4],[w0,w5,w1,w490,w2,w3,w4],[w397,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w1,w2,w197,w4],[w0,w5,w1,w2,w3,w528,w4],[w13,w0,w5,w17,w1,w2,w3,w4],[w13,w0,w5,w122,w1,w2,w3],[w26,w13,w0,w5,w1,w2,w3],[w13,w0,w5,w1,w2,w124,w3],[w25,w13,w0,w5,w1,w2,w3],[w87,w13,w0,w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 396) (nx := stop_x_6) (decHints stop_P 3603 [2307637438060824070,64741538533612572,2160151350489387009,16144030273009313514,7354770393688834145,16098789035518001168,7256619375961072049,5431622694546202977,6944797328382702774,7111710894300620305,1035863112981656031,1180050214941237472,4272541602435211280,16871129746214597087,11868306225784102387,12252612366333617739,1055445259191910817,16886901371474520635,3943482021808349456,18060759119340151637,6192877660256806,2480158611806173857,12817028189580442427,155553114334850980,183100163604652555,12836167688964149777,7353859780596843443,2159020145275703826,1157426250829117083,18136522924477260545,7072448387729509149,13144442567227302438,7416054131898129905,7288322483998355887,3678972874420545058,11664133169452751717,3178962715163108905,13969914509328853030,7072457508302235236,7039942172822647326,12816996469481821470,13190464854242449005,3430901458709213407,14695802946813299451,2246203274450678517,1153244821526286639,15052861905093988353,7288325370218346969,6221260426320766498,2887390124241662806,3703520261727372632,6612789233356409941,2473121620385603061,12913903823817417443,13069234077475156817,3705369548194828513,6173408973742144597,985351595987428860,8016238071885526444,11868698200600813862,1167033899744821270,3108804405353978625,6234759683490784594,369547075269121622,16068977551430770446,2487581259629976001,2187008778882585080,2315390160297369036,12850443151527293618,2498404813676621502,6674260009553318367,16077389559178953256,2291222063021685953,13101870840884504159,13597426994849181931,2576318152526438956,14752866363082783666,4379008127526984892,6919253065669999795,2701916104545763810,9828229330011039278,2773973698533137958,18026258395453072942,9287016434918679130,3323657497194734094,2674894661349834760,2475557587542747182,11538522275139692072,8072596815319299445,1042599216958384296,6775390647085032842,12664649539840247271,4298828952921513464,4255481394903525390,5702134500531693602,721142233128513059,8830021754291283719,8613829240816854869,8206999370398187488,11660346823395631134,2716579467243625976,13525912930828924338,3251024678897615301,6980686217094793250,9670179363221801761,1301859224374915814,6989607878317842688,16577767915034509862,8900821416205706769,4785186829050678,1432725228832890401,2753198136074703104,3323955730139983794,2454780784442151462,6349554307725008423,16312642779956273589,12745767556586070656,11683219315244474911,3026982871834432018,16290457942346498066,1297069822733082977,2753198006909534464,4403940865803692722,2462249801541888034,2383003578754453983,2893149777505149457,2972131354780754475,2689247116177506334,9381597335515175199,12831178515082641947,3322398924452934272,1153238173100443883,3071736503021510834,1953172524709019650,9866009200744405794,11858375213611793,1306378156862668818,14040832225051874,16312849529943368291,2171595002531155505,2771216932714603008,5631485415998546546,1306363489599693141,16330635067906986274,3842434840288894976,2382405439877943297,16149384561882911506,2394551998756163601,11678416725829820946,6138936325448925410,2377920395234845203,9817332281893016350,2387676503423931682,144702405183933970,3004149657208098817,166635514182622990,4504707763933410,15122821645957476946,1324306790007053830,16312356803501761042,2369280500827038130,2748988140632102192,2442672995678758494,2747677476378520358,7002831759208703314,6973319827223766798,6286557043903845979,8207079590018377246,8556372900954658422,890338712081393014,9225641501900757772,2488250938176831713,18126910417583617363,208855045697694699,7374593671999567362,1252007899571545835,15122978825667929600,4469260907231379482,1062493003551804379,14245562580730239758,16946113839536165621,2157713632845087270,1019553709144737437,9397554329441471499,2477815611622827522,7034374540673554017,2477014027663646198,16098950710693114294,1225561182360698321,16594439724023547488,1010247110560732754,7285430069324219637,123374061317268704,13020025617341160206,8836890918588660,357199171696004878,7281951525359891168,7977282661590893910,13890508973155550510,153123359039837888,2450051716545014880,3132371726376432,2450004309852692485,12686642518454903301,15842258454981030162,199568721483661856,13024056968704033472,8133594531783573550,506222263317979616,7557045615921162014,5440876624231204711,16597486470153832523,6919325493645895250,9635557529253977686,5442130349038837254,16604244083365407761,7053347430462787108,1225260651217037416,936221945528276272,7125221405987578815,2306373551606605403,5990088839326130193,4395580453592162869,6777553191953335253,12830193492233690613,18158529444288628768,2732291347323616389,16970138578222141472,6998895525714993192,1167931078332192256,12683462885540750849,12835173038946124063,9301679238313877680,1017242342575694075,145489436918804560,792072655146705502,16322419299587354338,2456423446597018241,7061943446888654939,3842448034161107169,1009563742840971814,2689249173987994411,9303055960936161282,351844826171441634,10505099400978946,2428199370875738978,6219952801808787542,5900452194276258528,1974928365961994782,9250499325680163670,129216277744279077,2306372981905948944,279883033313878528,4288465755183309088,2899057785367831480,16275769543159950094,2405241480850515493,6139005394444353810,17429409284374061667,12816993189875555073,7357504576002568637,16104342241445785631,207916854003509473,3076564029283152416,17447964929329229582,12546450419290683421,7706430948285374498,16275925619048452651,2157890654182252076,2160322504260117053,2653146962362228676,3325875198499086094,1021439563637907935,3077052197682143711,3960214243361161695,7281802598081810911,2500745940246162613,1216216119597015891,16529091418944045313,6946272488567747424,2332865775315979872,1612291449838448130,432909618257077782,168040790124204558,2536108348059791648,2184729752590410321,5766105217563452774,2703767283981181477,9232417174010207061,1261591004283146261,9236701865178452736,2170737357391716968,2755692669159220454,2909925376335602219,16289271321368535329,2385647453448876676,9633803919905972754,13150988259119423016,16293774928411040609,4170944042796345440,7531740562259404418,6569940569192313474,9828229198043595231,2429792612369770534,4549341715477193314,554]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w327,w13,w0,w5,w1,w2,w3],[w331,w13,w0,w5,w1,w2,w3],[w209,w13,w0,w5,w1,w2,w3],[w13,w0,w18,w5,w1,w3],[w345,w13,w0,w5,w1,w2,w3],[w201,w13,w0,w5,w1,w2,w3],[w13,w0,w5,w17,w1,w2,w3],[w13,w0,w5,w1,w2,w3,w43],[w60,w13,w0,w5,w1,w2,w3],[w61,w13,w0,w5,w1,w2,w3],[w46,w0,w9,w1,w2,w3,w4],[w346,w0,w1,w2,w3,w27,w4],[w0,w9,w17,w1,w2,w27,w4],[w60,w0,w9,w1,w2,w27,w4],[w212,w0,w9,w1,w2,w3,w4],[w0,w9,w1,w2,w3,w68,w4],[w73,w0,w9,w1,w2,w3,w4],[w21,w0,w9,w17,w1,w2,w3,w4],[w0,w5,w1,w489,w2,w3,w4],[w0,w9,w1,w148,w2,w3,w4],[w165,w0,w9,w5,w1,w2,w3,w4],[w0,w9,w5,w17,w2,w43,w4],[w26,w0,w9,w5,w17,w2,w3,w4],[w25,w0,w9,w5,w17,w1,w2,w4],[w0,w422,w5,w1,w2,w3,w4],[w0,w9,w139,w1,w2,w3,w4],[w0,w9,w5,w1,w2,w3,w193,w4],[w0,w5,w441,w1,w2,w3,w4],[w0,w9,w140,w1,w2,w3,w4],[w0,w9,w5,w1,w181,w2,w3,w4],[w0,w5,w1,w491,w2,w3,w4],[w0,w9,w1,w188,w2,w3,w4],[w79,w0,w9,w5,w1,w2,w3,w4],[w0,w5,w442,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w529,w4],[w0,w9,w1,w2,w3,w198,w4],[w80,w0,w9,w5,w1,w2,w3,w4],[w0,w424,w5,w1,w2,w3,w4],[w375,w0,w5,w1,w2,w3,w4],[w390,w0,w5,w1,w2,w3,w4],[w376,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w183,w2,w3,w4],[w391,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w1,w2,w192,w4],[w0,w5,w1,w474,w2,w3,w4],[w33,w0,w5,w17,w2,w43,w4],[w296,w0,w5,w1,w2,w3,w4],[w326,w0,w5,w1,w2,w3,w4],[w114,w0,w1,w2,w3,w27,w4],[w380,w0,w5,w1,w2,w3,w4],[w395,w0,w5,w1,w2,w3,w4],[w401,w0,w5,w1,w2,w3,w4],[w0,w5,w76,w17,w1,w2,w3,w4],[w22,w46,w0,w1,w2,w3,w4],[w22,w0,w1,w2,w3,w68,w4],[w22,w138,w0,w1,w2,w3,w4],[w22,w0,w95,w2,w3,w4],[w215,w22,w0,w1,w2,w3,w4],[w22,w0,w34,w17,w1,w2,w3,w4],[w46,w0,w5,w107,w2,w3,w4],[w0,w5,w107,w2,w3,w4],[w357,w0,w5,w1,w2,w3,w4],[w46,w0,w5,w1,w16,w2,w3,w4],[w46,w0,w5,w1,w2,w3,w4,w12],[w30,w46,w0,w5,w1,w2,w3,w4],[w8,w46,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w1,w16,w2,w27,w4],[w8,w0,w5,w17,w1,w2,w27,w4],[w0,w5,w17,w1,w2,w68,w4],[w60,w0,w5,w1,w2,w68,w4],[w0,w5,w1,w471,w2,w3,w4],[w129,w0,w5,w1,w2,w3,w27],[w294,w0,w5,w1,w2,w3,w4],[w129,w0,w5,w1,w2,w3],[w73,w8,w0,w5,w1,w2,w3],[w282,w0,w5,w1,w2,w3,w4],[w91,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w499,w3,w4],[w239,w138,w0,w5,w1,w2,w3,w4],[w358,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w259,w2,w3,w4],[w373,w0,w5,w95,w2,w3,w4],[w0,w5,w259,w95,w2,w3,w4],[w324,w0,w5,w1,w2,w3,w4],[w8,w0,w5,w244,w1,w2,w3],[w385,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w189,w2,w3,w4],[w82,w0,w5,w17,w1,w2,w3,w4],[w400,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w1,w2,w199,w4],[w0,w5,w1,w493,w2,w3,w4],[w0,w34,w5,w17,w2,w43,w4],[w0,w5,w434,w1,w2,w3,w4],[w0,w5,w445,w1,w2,w3,w4],[w0,w5,w481,w2,w3,w4],[w0,w5,w1,w2,w526,w4],[w381,w0,w5,w1,w2,w3,w4],[w287,w0,w5,w1,w2,w4],[w0,w5,w17,w1,w29,w3,w4],[w132,w0,w5,w1,w2,w3,w4],[w0,w18,w5,w17,w1,w2,w3,w4],[w0,w18,w5,w257,w1,w3,w4],[w132,w0,w18,w5,w1,w3,w4],[w218,w0,w18,w5,w1,w3,w4],[w222,w0,w18,w5,w1,w3,w4],[w0,w18,w5,w17,w1,w3,w4],[w396,w0,w5,w1,w2,w3,w4],[w320,w0,w5,w2,w3,w4],[w8,w21,w0,w5,w17,w1,w2,w3],[w174,w115,w0,w5,w1,w2,w3,w4],[w365,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w523,w4],[w378,w0,w5,w1,w2,w3,w4],[w25,w0,w5,w1,w143,w2,w3],[w318,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w492,w2,w3,w4],[w0,w5,w1,w148,w16,w2,w3,w4],[w8,w0,w5,w1,w148,w2,w3,w4],[w8,w165,w0,w5,w1,w2,w3],[w0,w5,w17,w16,w2,w43,w4],[w8,w0,w5,w17,w2,w43,w4],[w126,w0,w5,w17,w2,w4],[w8,w26,w0,w5,w17,w2,w3],[w25,w8,w0,w5,w17,w1,w2],[w126,w8,w0,w5,w1,w2,w3],[w0,w5,w433,w1,w2,w3,w4],[w0,w5,w139,w1,w16,w2,w3,w4],[w8,w0,w5,w139,w1,w2,w3,w4],[w8,w0,w5,w1,w2,w3,w193],[w60,w25,w8,w0,w5,w1,w2],[w0,w5,w444,w1,w2,w3,w4],[w0,w5,w140,w1,w16,w2,w3,w4],[w8,w0,w5,w140,w1,w2,w3,w4],[w8,w0,w5,w1,w181,w2,w3],[w8,w61,w26,w0,w5,w2,w3],[w26,w0,w5,w1,w2,w125,w4],[w8,w26,w79,w0,w5,w1,w2,w3],[w79,w0,w5,w1,w2,w125,w4],[w0,w5,w1,w2,w125,w4],[w8,w79,w0,w5,w1,w2,w3],[w233,w0,w5,w1,w2,w3,w4],[w8,w0,w5,w120,w1,w2,w3],[w8,w26,w0,w5,w142,w1,w3],[w313,w0,w5,w1,w2,w3,w4],[w8,w0,w5,w1,w2,w3,w194],[w325,w0,w5,w1,w2,w3,w4],[w26,w0,w5,w1,w2,w3,w155],[w177,w116,w0,w5,w1,w2,w3,w4],[w359,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w472,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 396) (nx := stop_x_6) (decHints stop_P 3472 [16581732461346954790,7040845174660605473,16079576791938917346,6584792805146505185,2454006471879451062,9575285155663718022,6784140149813813938,720057362319996956,13375525934527882847,13293201338587084213,17428693208206420101,4477337252728806945,9378887930844032552,7531740575144306306,6569940590667149954,6584968963267281375,16583986548924149807,8006821478771600164,1982077581861644390,7044336152092991334,3109771725230956315,2765885416946147558,13323486473581110827,9403993327680365185,9286899518319110952,3322249267831224422,2427634476370566640,7934764070365935118,16097583721716147542,2522045597043522033,5425432435279115522,7351563854146627074,13020012077170689541,7358970714635239860,13020434726497683040,3111625182676676,12710847967866708002,5406225066653495297,13957185210427748939,2157470876685770758,2315096546869256383,2449995583687313138,17339049124723056863,72341276998034946,64882344399470864,2333111336525760014,11676428832432933638,432598478042301176,1007230099585504865,432451594588022279,15327069359822622478,211769956831136270,7016660277257045451,1225260650933413217,64772608526254112,5791875850918823520,183102368421446918,7354854396023325195,16262507198723267552,122075696005342464,2644933357747571470,7082790779932607051,1158023376575488286,3842416076957377056,148062848781000224,1010214782838628878,144871380989661186,17361903967811867061,4468169652309721619,150340765540904450,12761813630117350922,72352379688845857,2428251755740405794,2315730780298105266,2450207021957504798,2158110436519255328,12811373091332541422,81152815102513692,1019257960028839952,3540418508529477067,3975975246111573,5972353652833189906,7139906424349401614,7371836796108497125,440796823156711520,364237828374857230,1009282542543931398,6981231573222953243,6219953007870091905,6124990416871941718,6584350961276642827,1933735297985603160,2738786776517468176,1612577155633126274,64746420031218912,1252119767046041094,9288747247075366,6251248132783874658,2486305963814621467,1010707235156132280,2450011159389754146,198193753969182917,3135112500096340622,1297077754762801376,13268309289492226304,144215635904899922,207751971003850241,360431010339693086,14114334124848198414,6827097223710421179,16091363679443913742,3324184491181651649,2500255228575490053,6133374936024228622,16329491764248502306,2502843186198748753,12745750260721516558,508349315349881522,8201537339433360903,8654594130227361563,8205681782337466848,16181184923745285600,137224225376071823,9371991793073655825,12432206704878816011,13298776459111586732,11669426657326498446,15141593094458352818,1990342493310153905,3047566625179250800,12693440282330706443,13285771868186589217,1982067624945654661,584203170979257088,15370879102903388174,7928240489852153859,340054048892878877,1306369395276180254,12889950963206998784,16322654852106361633,3842416075576778758,792107631545266914,2171219415157123199,6784773451428273691,7937638884449574792,2306439503654378268,13065419847451676673,12806128346749534753,2120633620220916148,1927789478583251472,9848279830752952600,2161712286476792287,2171268413016514799,1234657742453518304,1288610040433739298,1612290738486403413,6926575672443807254,7340890830755864800,2771790634047384352,2188785017304254082,6205432658942502496,11608593248754466933,1306358360350664160,3975877029306370,13526767236330688002,16179214819155651509,3702211107701334120,6944656617917284630,1010510585827581966,1309167056063619206,1949497548955866443,9322700066725605905,6221249778698795042,6220878831077708518,1217661072988721286,5431358831747793430,7530037269231722674,7018315074047598945,16167930385383339595,2765598734220812386,154823473554087968,12790253007929413664,9273525167523390993,2729216593958609426,5621023381844130846,13894255829538504194,143589506059780570,2688127182532075045,2383025783936901150,16311476984012213762,15997399429180948997,16212413064276997090,412112283357804447,779732759686982974,15013599409358774912,12686641387268102234,3076770214101131546,2521209484948333227,2500256882774585009,1019888444201108208,12684037516119171819,9828801512299982,3327532710280302258,2516156161102766827,3314279902184415997,15876854455726301200,16151968606810190562,18352734592232702496,16937511396409946157,13969978228218162176,5544147699653027116,17328995198212046351,14257286681960188189,2886250312605041398,63710126192779394,3323938076783280416,2440986456749908197,13702729769800557854,1208081864758507558,2369317884223554049,2173024663742141746,72341277300015493,1236203073630766818,13989271304463930674,1009402268075566783,2531735733345725987,1224998890603878446,16342193056778420514,5622214197571051617,27056795594940594,12110497024389021798,1020207025927469107,9705656423293860667,9707533950304912902,12759797722113902504,8072605679108882531,9350537409364638600,1509524375920162875,16172553669774963424,8133404575779569265,4268192135155873952,6594880270633753389,4071854146106667343,1509243242285939587,6574279290352312968,1045331854181429800,9350533547439564930,470649206650723132,803013344559633942,6919220098001883686,2691605649007190022,2034364483978862817,2718022991184298936,2908018845298309134,4340526557203039026,16148590065675779000,225798459650605489,9376503336244281886,12913148482916715448,2515291982909901755,16322373333331075720,9350537409263582080,16661976238847974174,6315658954519434673,6604382024576556661,12122664606651388279,16705836700080559527,8622114237177322657,16534252793213122556,2197164112149315185,8133401635526177765,12254613712223034285,17447983867366218888,16407675264447500333,16145580602151909504,2455399895278948517,6267327371957952673,5899464944921985762,2432741725100476456,12151459523355387966,1157426341199645218,11665064183593259777,14246490657947632170,12836866117011097009,81067684250783269,11678433090427945488,1302126692285579746,16290109581847987138,5066695897857923,13990455680634329121,180508026554450469,6000176989602398,34]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w393,w0,w5,w1,w2,w3,w4],[w377,w0,w5,w1,w2,w3,w4],[w392,w0,w5,w1,w2,w3,w4],[w25,w8,w80,w0,w5,w1,w2,w3],[w8,w80,w0,w5,w1,w2,w3],[w8,w0,w5,w119,w1,w2,w3],[w8,w0,w5,w1,w182,w2,w3],[w25,w8,w0,w5,w1,w149,w3],[w25,w0,w5,w123,w2,w3,w4],[w80,w0,w5,w123,w2,w3,w4],[w0,w5,w123,w2,w3,w4],[w232,w0,w5,w1,w2,w3,w4],[w295,w0,w5,w1,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 396) (nx := stop_x_6) (decHints stop_P 298 [5845973651251265762,2720408530059334165,6138725253022360914,1297087424301764899,5932333715360194816,12843294979525924130,13963554941549290939,2578469313786686961,13500484495518606802,2062699145715662011,13970878689641279277,14428438351478661569,12891585277083794563,16727155724718866981,16655024778969308704,14667300877745455233,8680911946716307064,7839385353957717895,13726532819444243915,8610933050965088120,2193516767076540528,10389232920296289464,12732342455130653159,14641803970877477408,18208300457297400288,1301541529275506733,8493396112266017]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 763 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w6,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w37,w2,w3,w4],[w0,w5,w37,w2,w3,w4],[w227,w0,w5,w2,w3,w4],[w50,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w38,w4],[w0,w5,w1,w2,w38,w4],[w230,w0,w5,w1,w2,w4],[w113,w0,w5,w1,w2,w3,w4],[w6,w7,w0,w1,w2,w3,w4],[w6,w7,w1,w2,w3,w4],[w7,w11,w0,w5,w1,w2,w3,w4],[w7,w0,w1,w23,w2,w3,w4],[w7,w0,w1,w2,w42,w3,w4],[w22,w7,w0,w1,w2,w3,w4],[w7,w0,w1,w2,w3,w27,w4],[w21,w7,w0,w1,w2,w3,w4],[w26,w7,w0,w5,w1,w2,w3,w4],[w25,w7,w0,w5,w1,w2,w3,w4],[w6,w0,w1,w2,w3,w4],[w7,w0,w1,w37,w2,w3,w4],[w7,w0,w37,w2,w3,w4],[w227,w7,w0,w2,w3,w4],[w7,w0,w1,w2,w517,w3,w4],[w50,w7,w0,w1,w2,w3,w4],[w7,w0,w1,w2,w3,w38,w4],[w7,w0,w1,w2,w38,w4],[w230,w7,w0,w1,w2,w4],[w113,w7,w0,w1,w2,w3,w4],[w7,w45,w0,w1,w2,w3,w4],[w74,w7,w0,w1,w2,w3,w4],[w7,w11,w0,w1,w2,w3,w4],[w7,w0,w1,w2,w154,w3,w4],[w77,w7,w0,w1,w2,w3,w4],[w26,w7,w0,w1,w2,w3,w4],[w7,w0,w1,w2,w3,w200,w4],[w70,w7,w0,w1,w2,w3,w4],[w7,w0,w1,w16,w2,w3,w4],[w8,w7,w0,w1,w2,w3,w4],[w25,w7,w0,w1,w2,w3,w4],[w0,w5,w460,w1,w2,w3,w4],[w0,w5,w258,w1,w2,w3,w4],[w0,w5,w83,w1,w16,w2,w3,w4],[w8,w0,w5,w83,w1,w2,w3,w4],[w0,w5,w1,w96,w2,w3,w4],[w85,w0,w5,w1,w2,w3,w4],[w111,w0,w5,w1,w2,w3,w4],[w6,w0,w5,w1,w2,w191,w3,w4],[w6,w0,w5,w41,w1,w2,w3,w4],[w0,w5,w41,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w108,w4],[w84,w0,w5,w1,w2,w3,w4],[w71,w0,w5,w1,w2,w3,w4],[w6,w0,w5,w63,w1,w2,w3,w4],[w0,w5,w63,w1,w2,w3,w4],[w6,w45,w0,w5,w1,w2,w3,w4],[w74,w6,w0,w5,w1,w2,w3,w4],[w6,w11,w0,w5,w1,w2,w3,w4],[w6,w0,w1,w23,w2,w3,w4],[w58,w6,w0,w1,w2,w3,w4],[w6,w0,w9,w1,w2,w3,w4],[w6,w0,w1,w2,w42,w3,w4],[w33,w6,w0,w1,w2,w3,w4],[w6,w22,w0,w1,w2,w3,w4],[w6,w0,w1,w2,w3,w27,w4],[w110,w6,w0,w1,w2,w3,w4],[w6,w0,w34,w1,w2,w3,w4],[w6,w21,w0,w1,w2,w3,w4],[w6,w0,w5,w1,w16,w2,w3,w4],[w8,w6,w0,w5,w1,w2,w3,w4],[w7,w0,w1,w2,w3,w4],[w6,w0,w1,w96,w2,w3,w4],[w85,w6,w0,w1,w2,w3,w4],[w111,w6,w0,w1,w2,w3,w4],[w6,w0,w1,w2,w191,w3,w4],[w293,w6,w0,w1,w2,w3,w4],[w6,w0,w41,w1,w2,w3,w4],[w6,w0,w1,w2,w3,w108,w4],[w84,w6,w0,w1,w2,w3,w4],[w71,w6,w0,w1,w2,w3,w4],[w6,w0,w63,w1,w2,w3,w4],[w6,w45,w0,w1,w2,w3,w4],[w74,w6,w0,w1,w2,w3,w4],[w6,w11,w0,w1,w2,w3,w4],[w6,w0,w1,w2,w154,w3,w4],[w77,w6,w0,w1,w2,w3,w4],[w26,w6,w0,w1,w2,w3,w4],[w6,w0,w1,w2,w3,w200,w4],[w70,w6,w0,w1,w2,w3,w4],[w6,w0,w1,w16,w2,w3,w4],[w8,w6,w0,w1,w2,w3,w4],[w25,w6,w0,w1,w2,w3,w4],[w0,w416,w5,w1,w2,w3,w4],[w0,w417,w5,w1,w2,w3,w4],[w0,w5,w105,w1,w2,w3,w4],[w364,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w53,w4],[w15,w0,w5,w1,w2,w4],[w135,w0,w5,w1,w2,w3,w4],[w24,w0,w9,w5,w1,w2,w3,w4],[w24,w0,w5,w1,w2,w42,w3,w4],[w33,w24,w0,w5,w1,w2,w3,w4],[w22,w24,w0,w5,w1,w2,w3,w4],[w24,w0,w34,w5,w1,w2,w3,w4],[w21,w24,w0,w5,w1,w2,w3,w4],[w24,w0,w5,w1,w16,w2,w3,w4],[w8,w24,w0,w5,w1,w2,w3,w4],[w0,w5,w56,w23,w2,w3,w4],[w0,w178,w1,w2,w3,w4],[w39,w0,w5,w1,w2,w3,w4],[w39,w0,w1,w2,w3,w4],[w0,w9,w5,w1,w56,w2,w3,w4],[w33,w0,w5,w1,w56,w2,w3,w4],[w0,w34,w5,w1,w56,w2,w3,w4],[w26,w0,w5,w56,w2,w3,w4],[w0,w5,w1,w185,w2,w3,w4],[w0,w5,w1,w185,w3,w4],[w205,w0,w5,w1,w3,w4],[w0,w5,w1,w48,w2,w4],[w57,w0,w5,w1,w2,w4],[w0,w5,w1,w52,w2,w3,w4],[w0,w5,w1,w52,w2,w3],[w0,w5,w1,w56,w16,w2,w3,w4],[w8,w0,w5,w1,w56,w2,w3,w4],[w312,w0,w5,w1,w2,w3,w4],[w163,w0,w5,w1,w2,w3,w4],[w49,w0,w9,w5,w1,w2,w3,w4],[w33,w49,w0,w5,w1,w2,w3,w4],[w49,w0,w34,w5,w1,w2,w3,w4],[w49,w0,w5,w1,w16,w2,w3,w4],[w8,w49,w0,w5,w1,w2,w3,w4],[w0,w5,w35,w1,w2,w3,w4],[w0,w35,w1,w2,w3,w4],[w172,w0,w1,w2,w3,w4],[w0,w410,w5,w1,w2,w3,w4],[w0,w118,w5,w1,w2,w3,w4],[w19,w0,w5,w23,w2,w3,w4],[w19,w0,w9,w5,w1,w2,w3,w4],[w19,w0,w5,w1,w2,w42,w3,w4],[w33,w19,w0,w5,w1,w2,w3,w4],[w22,w19,w0,w5,w1,w2,w3,w4],[w19,w0,w34,w5,w1,w2,w3,w4],[w21,w19,w0,w5,w1,w2,w3,w4],[w26,w19,w0,w5,w2,w3,w4],[w19,w0,w5,w1,w16,w2,w3,w4],[w8,w19,w0,w5,w1,w2,w3,w4],[w0,w5,w465,w1,w2,w3,w4],[w45,w0,w5,w1,w264,w2,w3,w4],[w0,w5,w1,w264,w2,w3,w4],[w45,w0,w5,w1,w2,w3,w275,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 763) (nx := stop_x_7) (decHints stop_P 9084 [4662563396855128465,5515586328769355316,5480476950354530715,1050676721624596713,16369250611976855884,209925464839749137,16231220450943899113,4900163788477620592,17308150542489026736,3117026406635712530,4545855584076722868,7273719604048039955,10902984422673256737,10734194405136860254,2822422934288298016,4748938679569969655,12976014998310663211,16430279404582900114,1027680830614464784,13339928080027268235,13316502825880928749,4509297966902222381,15833771312936817423,18316669835653800588,16381537010488062215,16361827117297800081,8302164972187098768,3693885056309333617,3117251852844971332,5845484360858220851,8296186014307235211,5707529809407722355,1022574078858965562,2839228569331921385,17488650818479768823,6807728596710663473,1811029868711461556,4692786138380953897,17592198323912778420,16498067737303724756,14968492001207644089,16800371775804223418,18126905122691868964,3110653309216744108,12876994067734639284,154282397385632514,16240527335827569090,3607117865043299987,11074607937042200846,16225077563441958670,2369249580822880560,1288921483847810017,2319445343164497950,1050234338657007344,72393431506300563,10751555434818257587,2349482125771190930,8897742740745429473,1047968851516404274,509152606672604962,2168925507454105711,2397025706373759524,2171266213942993121,10800073779400876561,16253684438206779182,3982323548420170102,1017979490784981735,11033381766003368688,13837248184894918288,14220976827651935815,14141657646098554407,12985817326797587719,10584037751143992898,3116845758315291796,3522988376362389732,17297922206132871396,16840354555709614452,13067407507486464806,4747362513579154989,16370858326062391902,1216850285139714960,1040739921878217187,3117664139332501105,1215723655433298987,17479197201625395954,2517760753840296513,17592224144817275922,209754193754469046,70666268204148969,4747633302582732027,4774450993969476642,147966917318943778,2361841177522477458,3995610017106043439,8206154525394735633,16224420732757364594,1288625917858287648,12620661816739108626,2709235207727370846,4717267250958196079,2265997683332424738,12834754477754031735,2442936944219596984,2525995418335175454,4541388600819945779,3508270690743623222,1814415264492460830,936212065909139790,16244731524697230873,12701552761567764848,4687670167993598178,4774351230117748927,17503536914934341234,4685979718702852598,12975454775538029233,9196596635440202418,4775859284333437375,10493072195044995698,10513411592668438974,9121083688059407865,3116805688918285948,4747494056715292436,4674591570071863598,2802380887867586505,1027399346158744628,4806488765098136290,3117406736825461569,1123965746182107364,16808816956293451410,4750649369902937075,2174597388797487902,16437620554033115620,2177278826450726438,1022600781660507705,8302164972187098673,3761263128859446897,4774575042249012291,16080085852849673010,17984104017289540112,3971771226421520673,17534188214584816695,17822985935385731971,2606250152707958631,17165807886042472228,10539062939094870329,16289768419442684562,2477807599602509296,3622566329585497124,16800371821884273385,13461183162784804784,16139566412504465199,2604246196512864832,1446861706000327234,4675654728289227790,16438389733251432734,3463234186985726240,16337161566715790398,2500260732358367553,16225077555977005854,1023077095720531008,4481257419072152612,6987653556266609444,1458906928036521487,9507998085277769486,1303650402779144419,16375698663775421038,2442039594507722261,16213308553398739186,13349426390417412784,16223131852334383794,2626852636234694863,135719502823765796,1472141814784976683,16438389538544694302,16266510240309133600,10528982601654419487,2388844670184613370,3667961178845524676,2170983488291930593,431802276877254519,2442936793580383762,3653297232584794354,16369233475749030772,4774575063723850048,5148773470031695410,4747707087473177059,14029244191981322979,16398420518239936034,16361828633443242768,16443823176255685441,2183651113421718327,2179992087475155427,10440633545730040547,3188845687360983012,2172623735310378004,13767340501021934612,1027599383553516998,10673005430653068355,1216554718586290658,3102455805616763106,4765972005581284402,2603716257534592036,13525360488266982322,4340135388793945891,4910089771723963195,9208615156087669794,8300469525378522968,4767995558249967217,2370937359393022755,18316669710097134366,2175774318912464640,2369933482505740850,4940700115783258339,4098590404218077665,4484425385360024670,10524628731988689476,2441828553822605824,3173679025970225666,17447477043118948875,7729371268014854669,5280922923025830372,1708038623374614123,2172623735310378004,4910089300891025665,1300180373100171563,2531606496532369697,2466580904863351595,13493387145815169851,12962052360762014523,16213275187878183491,1233425440099032844,12685237175044226576,8754839407996400640,17878850724633558787,1165887022620585882,3667961169718587456,58513431583531232,8566160959756699439,16684059374693282273,4687754910564004929,1027399346158912286,2442391641202368066,2180408800958235678,16160074511001985504,361697424022634564,13385871283064613922,193901259768566162,1160006280821258510,72342024673734699,12836036647920085774,136266877096952898,10682553992255393796,1822009623089791377,288481068628313108,3770432165748417540,17502161876938240580,11241091637172585571,2173485249891922404,10805333168766588052,16430279493537757924,2442130655164883984,5772240636608636043,16365554260137745952,17662680008648495199,16363234414073761957,16389498337222791952,8889920332537885040,12733159436421554974,231296637026242037,240138999332950755,12685237178539799011,9435076544913486848,3594034062642147299,2194222663741857854,13479519636256305635,2390849680555777589,15561064858751381508,4752030981951606832,2184858226344861920,16339607013524447899,9740711519977984,3004504742792670722,63613492143694578,148061356816515614,1808522631972035586,1845227908398422940,12704743179920990224,3116772489604828681,12682241141774824491,13836775190103757353,17994630740807789609,2421547446503678695,1022175416391109049,3004634334840761439,13885376249328572864,16156014836336304306,155849520220127264,1028266139544896082,14145266107932739913,4702288105265433417,16374553418682877081,16222320868042359361,2535828140968844866,2182438880010764468,10569951280421769905,16231749461265825305,16382957020577999684,1454120294305374913,14029244032948769550,11169704100710498994,2657450511433304976,2932577397900475259,16112124582529309596,11056633884777121552,2369208088384979425,3319731350397654079,16839490109420780863,135549115617095953,1288063000064691425,8566286570269241438,450605214089544161,11172870538809734000,13785787905109780224,4674470956748578424,11150764877239226006,1999332812836647710,2450493951514529305,2820419349222456848,17331522665872222578,6868060556585812082,9195262755540119306,11241092002752827039,3260496544583037620,4109975626693319106,2204997666347215193,12982475702589513951,2606250150261556481,1050783588177366303,1171010687322046944,12983317124567274496,4583816126808754,4612948406675854356,1049376362928857108,6052895229016228532,5919140151068111920,4580601787759779737,6429180461667357086,16837567685115588841,361700018723495424,12982517946579852322,4805421900693620049,3117251813492936731,19459273468980004,305682825771614465,153931975248314544,18356390692367912031,234443435619128408,1004870731164745797,10312772741111078991,4621306762355388960,4122238770621887531,6786940286073176551,13766909353949990449,2175774280574185791,17302323885918066487,1116626603005210381,136114286519865589,1432989772389413087,16838692888838222611,10596108909683839249,8328031956975160979,5917798304500630558,16389205004637392355,16072768628691452481,361700018723495433,439553485962850786,13386195301688887744,1049636202234884649,3524446285496117675,3003989029469307033,2493626556442915842,65601399754399749,1017851861824184862,8716311505283457504,10352370376357315088,2522862276112818216,3182956282845011973,16149911129074376274,16078584191378391586,9830028351734174721,5638577631612953707,7714175652200143708,5290396469829570788,1005116373917566025,3522958479117894783,12817807645180314437,2493061325858414770,12840361780489355808,2610830196574643250,2544779785248947010,3269404676272826927,2950103145188068338,2594600112264110779,1805408069247837212,16221562214936602894,1157956323575214255,16667855149878612014,16245575673922526721,8073459759746772997,249670363511681847,17430901548716130783,135422975536745276,17357061040520632561,698304451474599965,1013342970696556302,11520522315321897696,1103662692703527280,6412773123743533301,235945317164646420,2157792235771592773,1009932952454358017,4746812827528998405,12835841537943579611,4991466277555142733,12339301002743272002,363303104284433408,16117147217063586821,16427382988229227281,13386195290706587947,1923084365953417930,13883195781105658624,12876568367983173122,12746641851448734410,3142154209985244210,10366146012598610859,361144146170085636,12685145779162972942,12876559592106720770,6476364470375095898,2185005318520616235,17316373483884294372,17657118849187725496,17996988632003309784,438227924620645484,9005715704617322944,1485100361143636404,13061937828669555712,11212768031643595825,16132208312981596596,2477067873201180433,2674932703742870848,17655609037094724123,17164631064749138904,3473127464785481265,2158631695179781902,5846199334097848066,3719112103094627118,11172960230010334768,1360105761765712725,3473719929483210976,3474001404459856096,2161977414090815200,2162574321040494563,14938709410675814883,74185599789047354,2164298340460527918,16163472604197954015,14946888744489910320,12376487667840007685,16545664184229428139,17996918276557564337,1287798599906778998,12683549452369922737,16839411566531054009,12370229419875239440,13772534994911435676,17940583216722854377,6024693828715224747,121785232432241438,11217152871511399173,16424964149917365550,2160237081276268715,2157755840180038449,4170802875827430082,2157957912285803614,18310456644367409459,1005557319570023168,3163209947842228853,12877448977727949497,3106000199755610810,9005706919812969185,3738457517490614755,1056986552031268833,14118800890851877675,13452834687157550873,17446367617028974842,12324651449826810289,1577213274860085022,16256690716394901374,89575903131803197,1225207663969567457,196666048662441488,698304967337250307,495692844565274224,5117006036271832561,10600893000471036672,2297220656212926785,2820419349222383872,770361897451380850,1373042646031916814,18309912111054983198,16649262525022343173,16660277268441131441,4490104566622395985,16365643315965795555,5900593405073846641,16380492047120511715,4994568238276127569,2158159987797274709,4850907961646060739,2194171140574059301,8421226774748415316,1023740120260535111,4392892981236147236,17938964223703301983,8223002064138713780,717231688171821916,14171608949366370731,12774937710241892021,17777022381143993098,13381490965762305008,11217098515657962313,12869961422056671924,16365502714453567930,2390024553620482859,2386955090410811871,12840416425519324059,4307968536657930682,13523458451679916722,16409350892213624731,12951142772163423009,2500257124536470777,11180663931854863419,3004652066915954127,5783149254032887451,8174931835368779344,2157476744352854128,3595313358185911060,2193270486670041939,16839893467578724835,18307382421806652914,4759818699820886286,1290595976521585166,16221456664254211006,4908400526432833775,1434711156010653155,16230465237864801214,289885819783545215,17307457476169304846,8205847559485317161,16651766118381178654,4848373019880742417,18307711112084393543,16221444572207244298,8463422539519881391,16238082358975258398,12978797565887766838,16365537780987347423,17698870549924748817,2159369459393273852,17717535996193660725,16106312590428169501,16256314646546225489,3347147181697770629,18356313992006204947,1688314030913467677,14203782186720683838,2112715329813610983,14525799430643160598,2158739022301317577,5899471856735053156,14294958609101054314,950260621262831625,16137837783843235382,11486128511509749857,10378826901903842152,1215993975707222140,17852521245720214544,2163925410542243760,1157953337983859836,13046350932773046208,10849842064406974624,3459046061376626966,648717417918641677,17682892114605415568,16943217581666694173,7861990618151518438,4630471930792333535,6922033730455404816,10377245576965325011,4661423585370157536,1521645811440933851,15789072441791161051,15781846607773225696,1591285655463858400,7217910409200668310,2772512811090304854,76103800688350850,3894829046733133328,123293325240169984,18091242354411286545,531951890251907328,3462486781042499056,3110651416826937440,5899624231156563892,9943862082107748277,7756920345507635680,1447545216267252843,12746430594871425899,13165041350727123120,16625075869091493318,14316960877933325076,12021152847955311269,12948044895717734106,99086042564071712,4281635952944982544,811689944523666491,4268086391494390795,4255377952726966203,7052440608610524664,15739419700913484730,7933373309789279172,12545217777347468784,17295896286180285943,12653698912694097437,16793387578334242697,4774347348034264625,16144001687821033010,7052370943473476416,17357143572327890462,104109482782492445,17429948774451633934,3779047101142349597,8205283032723611934,9736202363838930486,2159882699399016417,7053700372978851751,16145510633320767841,17321153202800365921,1127698027969042205,13122908834058176103,69275761051764992,19140737006723078,5768954850729528075,9358225067558863327,459673149605289986,1265811183363300865,11976790152069635846,2164311699468191366,306251800697139679,20299122200326320,2308552115675995637,1010501858324335362,1193613425431873030,13135706545646342401,2157752622213634868,4900028673715734039,613016331359038208,2308833131244937040,12755286226064630018,11385328423502560776,9358327063504613905,9975748610460126748,4614291104552876959,296727420265054217,16455643831929397508,1027399358320010272,2175309266055929394,4747840871081247748,1202461864493986370,16358479099254137630,18307663953375462065,2157755346232401672,17332136083774632183,14419956327496345629,16130188049719621091,1577137356683481745,396843435457185022,17717446334099325407,16098431283564071197,43347799600666513,12247572382084071903,11853597231404874240,2175486414746073099,17902083881944292856,10511129942687979805,11457863196955762442,2160762310846702345,13106593247798616025,7730064184253814502,6947209104586120692,13288833323256690352,1447827800512468038,14318081258986095723,13011426386482285045,7719850533256660662,1046822186670998440,797138645977600315,9384130604130503483,4289647544007965498,16085528688060998580,2178479652680563825,795794678199597560,13491442156501185460,2995420983926952415,1782166578334999099,16172479167564472336,40498452985077808,16145424328065540510,217314078150889493,7933618569291697671,11496232972179684880,1215996161129717374,801085682398527508,438562615831056448,15056378047966348814,1881933339820713526,339089800034279904,7354766181951149582,7666090902712025104,2332952842975708680,5406023821739034208,1445901865762971723,7350444160433960160,6989604627807232353,1010495399581234763,13165295720165213702,4702047938844623878,7719880837902371595,7710445162418581854,10173415519446579848,9307026928700174,12110180909932286267,4270454469033513203,9491407342365522760,16407215643800648507,3425052643414299382,11664043346108428173,2157327782023990786,423620226998919242,11664048032429313540,2157755964500086278,16221465175722249082,3506648179076362383,16216514337599250206,16134741590187908665,1827918165600763809,1822058870419350542,16221458167989734142,16397065559487693039,3595031465445953093,4775009892846134302,579354731299857166,3792233246390346058,16135248591684165982,2178582830406054577,16230466946142485928,16246420418526779719,12816969686048530655,8102081696689582198,8245816072857411598,5827593106655141662,16097575977066367740,11664048218288036785,6153055133948462594,7356091347078620699,7018303670233903583,7039970717149634032,1945187662130161251,1947398947499794278,18311401847601196902,12732810585008562401,14125470966544924992,13870219485747672407,16180604433694723591,15001596446543712273,2159019810066026288,6993634018761925676,7161201695368690416,5048428556498259818,2745882285982828132,10160136566439046834,76637029169849883,61661716192177115,16071661522306207745,810889004530402497,2157837443072373771,482412023996537643,15842256882883398958,1591672683556507872,7225467745440501318,9378213327612357446,17321237817814554134,4089795577990177011,477578308221941275,2162566753085646363,17356891715976368145,16069015123000295718,433190898551880385,12982517908924070734,16211568567178151263,13623318163170014962,5399821318925107679,1688980745265096432,17311803024874541806,723901346461577258,16670913887568908775,2159372527297017521,12772608126653000666,796651912179464118,9378383139103486987,7402143034276662891,12382285117229371488,15756920512059300922,2356421309587591352,1153308559460612881,4268123326200394666,12948044502343218100,12948986971605414467,17886905891534123963,18146041590852565789,15397733588551846941,301182673521130920,16293550542070812161,72389653764005377,289079259308295182,293893023786206222,5136148533707071808,1289177461220577858,3995640726103006740,1013328599604216290,1157711943642918880,17307457476174418014,2626852026564279325,16389851268366083876,3755494399428215618,1402640675373134110,1022652677786318615,774062914]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w5,w1,w2,w3,w275,w4],[w286,w0,w5,w1,w2,w3,w4],[w137,w0,w5,w1,w2,w3,w4],[w102,w0,w5,w1,w2,w3,w4],[w45,w11,w0,w5,w1,w2,w3,w4],[w45,w11,w5,w1,w2,w3,w4],[w112,w45,w5,w1,w2,w3,w4],[w45,w0,w5,w1,w23,w2,w3,w4],[w45,w0,w5,w1,w2,w3,w27,w4],[w26,w45,w0,w5,w1,w2,w3,w4],[w25,w45,w0,w5,w1,w2,w3,w4],[w0,w426,w1,w2,w3,w4],[w219,w0,w5,w1,w2,w3,w4],[w219,w0,w1,w2,w3,w4],[w45,w0,w5,w1,w2,w3,w4],[w0,w5,w436,w1,w2,w3,w4],[w0,w5,w1,w473,w2,w3,w4],[w0,w5,w1,w2,w3,w520,w4],[w74,w0,w5,w1,w23,w2,w3,w4],[w74,w0,w5,w1,w2,w3,w27,w4],[w0,w5,w251,w1,w2,w3,w4],[w0,w251,w1,w2,w3,w4],[w371,w0,w1,w2,w3,w4],[w0,w241,w5,w1,w2,w3,w4],[w0,w241,w5,w1,w2,w3],[w226,w11,w5,w1,w2,w3,w4],[w0,w5,w141,w1,w2,w3,w4],[w0,w5,w51,w2,w3,w4],[w14,w0,w5,w2,w3,w4],[w355,w0,w5,w1,w2,w3,w4],[w134,w0,w5,w1,w2,w3,w4],[w31,w0,w9,w5,w1,w2,w3,w4],[w31,w0,w5,w1,w2,w42,w3,w4],[w33,w31,w0,w5,w1,w2,w3,w4],[w22,w31,w0,w5,w1,w2,w3,w4],[w31,w0,w34,w5,w1,w2,w3,w4],[w21,w31,w0,w5,w1,w2,w3,w4],[w31,w0,w5,w1,w16,w2,w3,w4],[w8,w31,w0,w5,w1,w2,w3,w4],[w0,w9,w5,w1,w2,w3,w64,w4],[w33,w0,w5,w1,w2,w3,w64,w4],[w0,w5,w1,w2,w64,w27,w4],[w0,w430,w1,w2,w3,w4],[w44,w0,w5,w1,w2,w3,w4],[w44,w0,w1,w2,w3,w4],[w0,w34,w5,w1,w2,w3,w64,w4],[w0,w5,w47,w2,w3,w4],[w59,w0,w5,w2,w3,w4],[w0,w5,w1,w190,w2,w3,w4],[w0,w5,w1,w190,w3,w4],[w302,w0,w5,w1,w3,w4],[w0,w5,w1,w16,w2,w3,w64,w4],[w8,w0,w5,w1,w2,w3,w64,w4],[w25,w0,w5,w1,w2,w64,w4],[w0,w5,w1,w2,w3,w54,w4],[w0,w5,w1,w2,w3,w54],[w161,w0,w5,w1,w2,w3,w4],[w81,w0,w9,w5,w1,w2,w3,w4],[w81,w33,w0,w5,w1,w2,w3,w4],[w81,w0,w34,w5,w1,w2,w3,w4],[w81,w0,w5,w1,w16,w2,w3,w4],[w81,w8,w0,w5,w1,w2,w3,w4],[w0,w5,w36,w1,w2,w3,w4],[w0,w36,w1,w2,w3,w4],[w170,w0,w1,w2,w3,w4],[w387,w0,w5,w1,w2,w3,w4],[w0,w117,w5,w1,w2,w3,w4],[w20,w0,w9,w5,w1,w2,w3,w4],[w20,w0,w5,w1,w2,w42,w3,w4],[w33,w20,w0,w5,w1,w2,w3,w4],[w22,w20,w0,w5,w1,w2,w3,w4],[w20,w0,w5,w1,w2,w27,w4],[w20,w0,w34,w5,w1,w2,w3,w4],[w21,w20,w0,w5,w1,w2,w3,w4],[w20,w0,w5,w1,w16,w2,w3,w4],[w8,w20,w0,w5,w1,w2,w3,w4],[w25,w20,w0,w5,w1,w2,w4],[w168,w11,w0,w5,w1,w2,w3,w4],[w11,w0,w5,w106,w1,w2,w3,w4],[w0,w5,w106,w1,w2,w3,w4],[w71,w11,w0,w5,w1,w2,w3,w4],[w223,w11,w0,w5,w1,w2,w3,w4],[w11,w0,w5,w1,w186,w2,w3,w4],[w0,w5,w1,w186,w2,w3,w4],[w163,w11,w0,w5,w1,w2,w3,w4],[w137,w11,w0,w5,w1,w2,w3,w4],[w133,w11,w0,w5,w1,w2,w3,w4],[w133,w0,w5,w1,w2,w3,w4],[w11,w0,w5,w1,w2,w3,w196,w4],[w0,w5,w1,w2,w3,w196,w4],[w161,w11,w0,w5,w1,w2,w3,w4],[w11,w0,w5,w1,w23,w2,w3,w4],[w58,w11,w0,w5,w1,w2,w3,w4],[w11,w0,w9,w5,w1,w2,w3,w4],[w22,w11,w0,w5,w1,w2,w3,w4],[w11,w0,w5,w1,w2,w3,w27,w4],[w110,w11,w0,w5,w1,w2,w3,w4],[w77,w11,w0,w5,w1,w2,w3,w4],[w70,w11,w0,w5,w1,w2,w3,w4],[w8,w11,w0,w5,w1,w2,w3],[w0,w5,w104,w1,w2,w3,w4],[w0,w104,w1,w2,w3,w4],[w370,w0,w1,w2,w3,w4],[w0,w5,w1,w515,w3,w4],[w238,w0,w5,w1,w2,w3,w4],[w238,w0,w5,w1,w3,w4],[w112,w0,w9,w5,w1,w2,w3,w4],[w22,w112,w0,w5,w1,w2,w3,w4],[w350,w0,w5,w1,w2,w3,w4],[w351,w0,w5,w1,w2,w3,w4],[w40,w0,w5,w1,w23,w2,w3,w4],[w40,w0,w5,w1,w2,w3,w4],[w0,w9,w1,w23,w2,w3,w4],[w22,w0,w1,w23,w2,w3,w4],[w0,w5,w17,w23,w2,w3,w4],[w61,w0,w5,w23,w2,w3,w4],[w0,w5,w1,w147,w23,w2,w3,w4],[w0,w5,w1,w147,w2,w3,w4],[w206,w0,w5,w1,w23,w2,w3,w4],[w308,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w159,w4],[w203,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w67,w23,w2,w3,w4],[w0,w5,w1,w67,w2,w3,w4],[w75,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w23,w16,w2,w3,w4],[w8,w0,w5,w1,w23,w2,w3,w4],[w136,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w23,w2,w3,w4],[w0,w5,w1,w261,w2,w3,w4],[w0,w5,w1,w2,w3,w98,w4],[w0,w5,w1,w2,w98,w4],[w0,w5,w1,w478,w2,w4],[w0,w5,w1,w184,w2,w3,w4],[w58,w22,w0,w1,w2,w3,w4],[w25,w58,w0,w5,w1,w2,w3,w4],[w0,w5,w440,w1,w2,w3,w4],[w0,w5,w248,w1,w2,w3,w4],[w101,w0,w5,w1,w16,w2,w3,w4],[w8,w101,w0,w5,w1,w2,w3,w4],[w10,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w187,w2,w3,w4],[w22,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w197,w4],[w13,w0,w5,w1,w2,w3,w4],[w13,w0,w5,w1,w2,w3],[w0,w9,w1,w2,w3,w27,w4],[w21,w0,w9,w1,w2,w3,w4],[w0,w9,w5,w17,w1,w2,w3,w4],[w0,w9,w5,w1,w2,w3,w43,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 763) (nx := stop_x_7) (decHints stop_P 9017 [5134634711847559139,4901398597275426375,1024343822234297349,4819821538164803351,4774065266681385187,16288708366763770674,1217102201172014417,4759815806438867972,16437634943401472526,2175771050772667957,292984681625058116,4913678243726627844,13971325390004624962,12695616692730316469,2442117460118760326,144753051152026414,4819436618815509060,16293534328303067410,12980009522271821296,2171247251676705723,2468575283375252516,2158036226823373348,17645741203953820717,2604219176761703709,2441863669493140347,2599171949378833166,3765608189379338562,5628319900274581790,3696912195776613906,831774100507807522,11394989079803336162,15866993455660971713,3612764453736420331,2383273994173354466,2544285451001475601,12875248249513063198,4477109429046771216,4314763048890802657,290838504138859070,288263644448375104,2626852100320917056,4675089223857463588,3750168210571138068,667716104778294135,16380507615257706500,15122836035492388417,2391726086304186949,1663859339166954563,16303947691480466231,4756371654918669313,803809049020997140,2306425824321160226,10019989270005088545,16222286782796787938,2544290187796640034,2676683121122558990,12976965380180349764,16299105610461481767,1018344936936010354,16366612372475929227,5702175114841760544,3595008289885270563,2604239718466200606,1009000792683581923,18307889911885225524,424182837382524942,4747812223780446251,3508316238191145538,2175432001644048414,288481151002287627,2370055469109141828,16365594929199664097,1027458699077164609,1009090758796050915,2860319304362237441,3098567665853007794,16145422531503854304,148058793497911344,5919177022474597566,1225821328326594529,10236785376866864656,148064291058147376,431837482985397872,3594068108843748913,2184338523263394643,8174158053343703527,1022702153608928880,6137896888346652977,1009567265905255803,3101605822756656171,2158960350555286283,5035448943902134669,1014456374746235617,795777088041645159,14030809342228526900,34131799624598338,12875986924563271223,2157702165482701488,3548330950802942893,1672929907978711729,4664552595237582615,2462416953244592907,3459905824097296684,289885142239952990,18260965572215822,10367601016813009377,4170619145654648896,3595137017838838814,2602571166621377566,144752977802027812,1577179190758072644,2469136171665581134,16366718909780213217,2468501744964140565,6778448633263103540,12848227257146216931,2176331663727009304,4314763048890803425,18316436766568210974,16158407352988655619,3458958991014682642,148071032790527537,2157755414526157630,1382954937789139949,1373933319318868755,2170154538885046291,279749855346105904,16359051928440866567,7934768468959567345,2157593524780392927,4314975856917507982,16275971798718340894,16073098519857995262,5635113499641115121,4687754906000634161,1027152978512003136,2176896713589132866,3595066786516448740,14629957358947742030,9277050750459998580,864182252965522187,3887134157758460391,3971666791955740702,16109012885327196647,17415898335792740081,121847995388100381,16275729460678559407,4661424136809487104,12761813449699367782,6152393942133240241,6139902847372865974,2157701091137008051,1980829291271806879,17455783651738444213,1011919567599195427,4846067487381900047,13077402944759070803,5859659159468683822,1004673382644808718,6980356579416964244,17428678886585387858,16262799190742276940,1960564837624057616,7205835623907662795,16275834987387678747,13741082480307014474,15449551593645892017,5776865235950767607,1566150241358787408,16077276498407797173,634361347095680085,795813192656456718,6396784786409282996,16092906344101042974,1953212248014675697,4012887186076127,16096340255316122468,13268315216966012129,12805516468555946769,16076580850043719441,17230193510478852098,192567574852123829,4679615685328056837,3311642173782185237,6132586942988214048,18427252896547160068,2487670633076686365,2187607988311579336,17608049888205339595,16275874666816269597,6643989165671931012,12731927231299025787,13911158013087673152,5887642235781802773,14684949118366859505,9064562415890150739,3606181583292347147,1085848347818924979,6664541657595844564,10066588307438222267,4895939717570748895,12745956069741955851,13525360520826314635,4268028118049731515,13527629646882749533,7013888089254139414,1532705147905594646,1127699819714187585,1033107059139524200,206972344852632943,5787284048236139880,13886017418209919711,16118433598020079808,7013900218171468802,1532705147905594646,6587197264087093569,311925222541252182,206979103435126020,12994103188913456399,16957490024021756752,5773583189262013151,3761039325473437411,2390834652961170798,890338696983638755,1359903347040279308,4121671346614771283,2604239718466200590,1009000792683581923,4696674831832210996,16072792928556216289,16163751048005029378,16077351358296042992,1289015952737089298,16402441829111165054,18310530934154387201,18307941524726473482,1591492710414414125,14273703092436227670,1532705147905576032,16529707217550971201,7301763121184523584,16091449576324949589,13065704666405618466,16236080443758183761,3886657011129905327,17663731201126510067,7074576550117855789,4117098759579968223,206907189475073838,3615812033109483274,18168329167524998640,16425241360503657005,16429382133125283345,5035879795156852277,16438389733120164366,16365589082612622112,3621529496224678465,816571131186306862,3481248556132479457,7718666053231127326,6205515381240934670,3311389577441991510,16623185472216066929,12403721645475376626,1243301035792094522,812534949817838459,6655100345141080244,12831650308284963947,1609302054045921830,12948046107327413051,7735816032636047648,13023103070320135739,2512792543103826723,13340470367162695920,2572746415787602403,12110080101370082315,12840571069768874939,16373718507624521603,6044708470572077907,16365608148607580339,4189156031561408083,3328216058828023598,16366976004213766747,16959151978946892579,3312403341405330997,3490255993587782978,3312410190191151134,3687876902728563219,16094742325317475811,3311626965611663634,16096760010081441107,3330749334977115954,506399068306883893,18317604295487603991,16653838507970782986,18354453481029836337,1969167752081501154,4923352546448979013,4975147180593705040,5886515950759583973,6129888440304227854,12807726939667903827,5887701928693855665,12917538420081105678,6052910145706452273,12804332859645707776,5844494676319645969,5887807511850079541,5818867738513987086,4846733374082270491,2370376831040771072,6200983558040957362,13956868211628315931,7285432566299186480,13296513254341068229,4846814059815978070,16557521992013843211,5887830575892487184,6587476919033206043,16554721761996133323,12901460692870433616,4879795006912285627,3665802225633200907,5889495670328572714,6038019874344604085,13491442043177425717,6621122355361885966,1872964988054679310,59441732672237040,3665664075848680931,3458958991019610127,16212994805048668254,3311470299448286777,234995360292004644,17317516984065475295,8371613242263364653,4198163630182122207,4121671347985572126,2602571166621377550,4901043275316716324,16222216687709993185,4314763186329764015,17285135203416818750,13423082132062905472,4818655982224280448,12286351690168188603,3312587580413034008,4818682362752918484,879010094392940062,1973714679742096454,16097578204850418214,1612682662485827394,7364340888601191253,7084970445865643226,16588215318658587990,2013671018736201200,4934834707492066015,5855032118244802684,2484957594930708736,15124631353628654827,6005123869492461145,6995316242711400245,6995798194045398518,8443674683367645454,17322063890177471333,12732907626516501293,6219724982967187008,17416914670163973462,1247585246074966100,6009233308496277781,16164638993029637429,795815177700527536,6754347067278843316,16092941528505378267,10149800353138563410,3311240233631383093,3831989468562187189,8459274005662004581,1007771534813895614,16076677688212905830,4707938563220266578,6981812391674508897,12997395415344295408,16579463826451948642,16098633734624269904,5996070538497634658,13143028006934208357,1234074463680662737,11336991805114659093,7124490298726769375,6220585087992673109,18086732239769306437,6897300788159361716,13088557027355059707,5095459780469587167,7740408125236371307,1709035456028371780,14318081257429709179,7716549687037273781,1570721489225145358,13390139827398553963,2382611829279599827,1241604954422030907,6028652713685112379,3311188317540425013,16407250831667289892,2572606192652847937,13487783716511562510,3313765032023505723,1061632192114735974,17678004426836729805,13060005665319519789,3617273286190418780,6121892924300395518,15766447905203444949,3006629980965055996,2171036464331063826,17447844538992253731,7224384455906435828,2745935396090300040,12745857520361456626,16285169509338713633,11915594618892192320,9924282808600202030,6603165148575727886,12446932180307878419,75999380584302320,16186546320439026206,4616998939694075389,217595563279954144,2473129983955176961,5919372778073301215,8899702758786868258,13274460225179428878,7124457118150879225,9634703909522505871,16970172191065857947,3006304182028966891,2171060553826505226,9386643058815346099,1964172427973242354,7072391023332277434,9286879863239717090,14402826594966167809,517336172781374998,3707161212164642689,8613800673385772935,1225821328326594529,796578584252661264,3469792577295954400,3312581211617917153,2927987473454851895,9286764874341790232,12152979056745906305,1662251445279134183,2861951850597808289,17447830832664445214,2860322609128676637,17449298485638865531,2544267881644970781,12759279257335308930,1379705819779636776,16880094082073004834,12590634622447141921,11685185338986373674,4687757840418206434,292984681625062209,1454913729906086916,7142130545921507908,12446484028979420836,16342339059441353186,16691841823938874945,6788393647090673073,2547694005245830108,12040117501140590378,6604443620574917343,18316454355622028163,2184781411109449989,16502672298504762675,510902432552918641,2175774594054817559,12110080101396309317,3698831140546862939,14638338714356671249,2177534089754013992,16973706486686767160,8302436759915156355,1735012036208290574,576611878770843152,16664078060192921216,1013888336820076049,3637644135455878252,9850043873902486391,897025025272936556,16073960724054901250,3312154663266098802,16072828860306236151,4765967376917274754,1234287624519029223,16080740315776028962,4910122234077675906,2861017243450281648,1307762794141327883,2477792144934535903,10019984865772049025,3297446831883940066,144707974580807182,3175357386481216418,1018699392016875810,306493643016954507,14132943999181521131,12889874919729972568,1021667178886080205,3118461765197963916,16076586108185162795,9430286518880085634,14061136548610580023,1040737722855275981,1959949140284352434,4776220381671861752,9430399365949874082,1385845205475660602,2535000002196070258,302541816813751054,16367738293966604096,229932565387158304,16105437478778798594,3635264798483947394,4692912298432966882,2166767167001728000,2814226266982583826,17880456111131862052,3541819295133804845,4120214089900106531,6788088204802270258,16366700221892267570,9305145059535104033,9851819977434742305,3313632136260692003,17885814990492072150,5129022215361407209,13417032017025915780,4264011465037070123,4304071782624803720,12851916692485454779,2860493540623366187,1010093702940451195,698304898665742507,6786925398123896336,2441969214589634992,401628546504712990,4170625384043131051,3595137017838476062,2602571166621377566,12686606115070403364,16247627888673567200,16455609755617664569,2370122902294234112,4747742064637190372,2370055469109469470,4747671494369087971,1315686484442747458,10583219516989367134,329570939853476374,4909498802798355522,7072376965904315734,16299119903525704418,12889978963992914096,2314898428620975649,3612212434668950033,4909170826175197787,4909498808953143515,15790424186273158619,6778166530890641634,16154658635833546208,16266439659505115168,6779571508707745355,3521850300222677216,4774461987893592033,5625014068210181154,9378216763876205236,1013314181078712545,506098609507671568,10462984402626807303,8429625112692810465,2195947781818081139,18429401462161143347,720032296368974125,561030139022487030,2193782394203801095,18416028018863346399,1886428703561812525,7327883675173777508,4807107111732089567,1801462262738081261,2635894469813264281,11736205119623041609,12700186565786141955,3311652254352673632,11736101385771376746,16088934705305175368,11736149753538029408,4835656453718281,906031694901915145,12837160978276856862,23327289127558669,2604299204784988895,16091890613663912485,5787133219715744674,8093058557259370768,3311553615225550592,926103190369226954,135395161049063180,6524505776065006,1662234469517498113,18303933864233496945,2193781858623293188,7009290153105863864,72501994409295969,4635013326141669377,5264466377942499504,364233078051364644,5169850958481588741,1448802231408418822,16313549492481552868,4612829802850950657,1441173888238355456,144683661361415168,10025545144143721502,1027452121183625700,1803144162792530402,9378312290572452096,16169013439535407110,12691249648050913365,266520523373937346,148059196498314334,16293550543144747534,16172459409976000001,137096868192620150,3312120440505425710,9273721148703105210,12889022750324706123,1040737295721958916,8072989310828216579,16505134143889556759,16645435456258123040,7651040851403409152,505816032586715216,16647282725333530375,28480055659251121,85006430815478118,16163665422239948801,2307907292411207712,8007646573566644320,6977797590933368841,16096262485294166495,6368335213547841202,16170472578827024485,550247437388809249,144150510602215170,16095970758796247392,144237933392891042,16516461300062274592,9359091513606288817,554750899525649698,626808772182608766,2517671552217908483,9359925620435777248,427288510268835874,3310753821047804510,11177362773704320411,16434410499716518623,17298345839747695744,555174482307242541,16437620063500100612,4760633852771464272,2357107739282509314,17457118905802686976,9491477651698415755,11736174050264236610,16322655538882314894,108689080651215490,4903059947249479649,15505324738262263607,14850972833451827682,668751452712460587,1171006548025204484,16245089842062718110,1157880340751122735,1009000793725866094,148065797829758467,308252973631752000,4687769680678788080,13608677693668463659,5629585936999131,1442282195959169092,12743779845519971328,3523033391329051149,10677514527788245220,1794481541951735552,290836083185750247,90917791938380869,535936535158079555,8376730972341666160,2597262266852668485,3311648888023212068,8407077052025529051,8466401021469869824,290836083186299615,8088535575458460383,2606252951088427120,22486465036607268,289360691791986832,2620584949059699171,18086732406265488420,4765952868829572594,9430308602221576415,4612037867548450336,2324987981632504834,6561656834661359617,3622053141354250272,2468608392159187170,4819074999545511460,3315333289402651616,16473608885297483819,6794207933085604801,2676576537206063842,2598578359456831232,16316790434353848898,2370914457533903409,16216942318672029454,305699435147706575,5251483055784460352,1301049971378636611,17285129971440018622,144711192166794272,11828107387011727874,11390498955954534411,2968117493479128599,5196709158059781618,5638860206167376142,1038996579507985259,1157495534320184084,2604334375314192048,12759272974111019588,2819833914242375954,4765059266715010085,16078891781516385083,12745829344224158402,2180800105059918787,438612857378642249,3581559256975152646,9430322312791792470,1050627667993697826,16072905418051178079,17428679062546828465,2558853778135980904,12341157386086487138,2975072152484136084,141377589993463588,12982549253118386614,12870212363465126466,2159159983339336225,7210509365901390043,442063945478501419,16081796670933565806,220114535668649154,148070968366138638,586174122610142016,1360106741957722382,148059196498314240,16293550543144747534,5611555522131303937,17415653203017589342,3310960750699486160,6561996539398321413,5279507273139624738,3110652819998524308,5859272374825967444,6072334801316226480,5919152962990723139,9430297178352201205,2612123123975266594,15286393751268761633,17357469187572638509,12817113650870668813,16094558432299065934,10583228383693316434,4766007157676196423,9635483485965795876,2611293880144702962,16077327636394820644,7867214410122405074,10173055561281383922,3311322007108136434,10677140672543383469,2157331833222651662,4806101780173807591,3313297886551929311,12877080593180169253,15195124449559109442,1050512178572832255,12876946925353812703,3831984619112438594,15860432072236785435,10705972072422841122,329406142493882771,16347873400367198251,6786344120515235332,12685237359311069404,11965488779029004466,7939267478387625538,16285792441178386464,12745750488888123394,4791317562954760704,38830817273766430,16092978978849178479,4774062033125385298,17302901108983784002,4774449061691428397,11412510016654921954,16241216786743582996,7133720917194960992,70481115118054901,17727537222637510502,7179546380940389933,449847528847224069,6918761255193685494,418322345881689890,16076446525447613942,546465617411810,1153210427072406811,8137228288699749120,17875056012265459960,17356960953838660909,3311553564924467757,381481104063979726,8429]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w60,w0,w9,w5,w1,w2,w3,w4],[w61,w0,w9,w5,w1,w2,w3,w4],[w0,w9,w5,w122,w1,w2,w3,w4],[w26,w0,w9,w5,w1,w2,w3,w4],[w0,w9,w5,w1,w2,w124,w3,w4],[w25,w0,w9,w5,w1,w2,w3,w4],[w176,w0,w5,w1,w2,w3,w4],[w319,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w1,w2,w42,w3,w4],[w290,w0,w5,w1,w2,w3,w4],[w175,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w183,w2,w3,w4],[w0,w5,w1,w2,w3,w192,w4],[w33,w0,w5,w17,w1,w2,w3,w4],[w33,w0,w5,w1,w2,w3,w43,w4],[w60,w33,w0,w5,w1,w2,w3,w4],[w33,w61,w0,w5,w1,w2,w3,w4],[w114,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w477,w2,w3,w4],[w0,w5,w1,w2,w3,w524,w4],[w283,w0,w5,w1,w2,w3,w4],[w338,w0,w5,w1,w2,w3,w4],[w0,w5,w76,w1,w2,w3,w4],[w22,w0,w1,w2,w3,w27,w4],[w110,w22,w0,w1,w2,w3,w4],[w22,w0,w34,w1,w2,w3,w4],[w22,w21,w0,w1,w2,w3,w4],[w22,w0,w5,w17,w1,w2,w3,w4],[w22,w0,w5,w122,w1,w2,w3,w4],[w22,w0,w5,w1,w2,w124,w3,w4],[w339,w0,w5,w1,w2,w3,w4],[w344,w0,w5,w1,w2,w3,w4],[w46,w0,w5,w1,w2,w3,w27,w4],[w46,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w1,w2,w27,w4],[w60,w0,w5,w1,w2,w27,w4],[w212,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w150,w2,w3,w27,w4],[w0,w5,w1,w150,w2,w3,w4],[w303,w0,w5,w1,w2,w3,w27,w4],[w0,w5,w1,w16,w2,w3,w27,w4],[w8,w0,w5,w1,w2,w3,w27,w4],[w0,w5,w1,w2,w3,w68,w27,w4],[w0,w5,w1,w2,w3,w68,w4],[w73,w0,w5,w1,w2,w3,w4],[w138,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w95,w2,w3,w4],[w0,w5,w95,w2,w3,w4],[w0,w5,w470,w2,w3,w4],[w0,w5,w1,w266,w2,w3,w4],[w0,w5,w1,w2,w3,w27,w4],[w0,w5,w1,w2,w3,w195,w4],[w110,w26,w0,w5,w1,w2,w3,w4],[w0,w423,w5,w1,w2,w3,w4],[w0,w5,w244,w1,w2,w3,w4],[w166,w0,w5,w1,w16,w2,w3,w4],[w8,w166,w0,w5,w1,w2,w3,w4],[w215,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w189,w2,w3,w4],[w82,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w199,w4],[w0,w34,w5,w17,w1,w2,w3,w4],[w0,w34,w5,w1,w2,w3,w43,w4],[w60,w0,w34,w5,w1,w2,w3,w4],[w61,w0,w34,w5,w1,w2,w3,w4],[w169,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w479,w2,w3,w4],[w21,w0,w5,w1,w29,w3,w4],[w0,w5,w1,w29,w3,w4],[w21,w0,w18,w5,w1,w3,w4],[w0,w18,w5,w1,w2,w3,w4],[w0,w18,w5,w1,w3,w4],[w0,w5,w1,w2,w3,w525,w4],[w21,w0,w5,w17,w1,w2,w3,w4],[w8,w21,w0,w5,w1,w2,w3],[w0,w5,w1,w488,w2,w3,w4],[w77,w0,w5,w1,w2,w3,w4],[w214,w0,w5,w1,w2,w3,w4],[w214,w0,w5,w1,w2,w3],[w26,w0,w5,w121,w2,w3,w4],[w389,w0,w5,w1,w2,w3,w4],[w340,w0,w5,w1,w2,w3,w4],[w291,w0,w5,w1,w2,w3,w4],[w0,w5,w245,w1,w2,w3,w4],[w0,w245,w1,w2,w3,w4],[w0,w425,w1,w2,w3,w4],[w77,w115,w0,w5,w1,w2,w3,w4],[w115,w0,w5,w1,w2,w3,w4],[w0,w5,w443,w1,w2,w3,w4],[w77,w0,w5,w1,w2,w3,w273,w4],[w0,w5,w1,w2,w3,w273,w4],[w281,w0,w5,w1,w2,w3,w4],[w315,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w143,w2,w3,w4],[w77,w0,w5,w122,w2,w3,w4],[w77,w26,w0,w5,w2,w3,w4],[w25,w77,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w148,w2,w3,w4],[w317,w0,w5,w1,w2,w3,w4],[w165,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w2,w43,w4],[w26,w0,w5,w17,w2,w3,w4],[w0,w5,w17,w1,w16,w2,w3,w4],[w8,w0,w5,w17,w1,w2,w3,w4],[w25,w0,w5,w17,w1,w2,w4],[w0,w5,w1,w16,w2,w3,w43,w4],[w8,w0,w5,w1,w2,w3,w43,w4],[w126,w0,w5,w1,w2,w3,w4],[w0,w5,w139,w1,w2,w3,w4],[w0,w5,w1,w496,w2,w3,w4],[w0,w5,w1,w2,w3,w193,w4],[w60,w0,w5,w1,w16,w2,w3,w4],[w60,w8,w0,w5,w1,w2,w3,w4],[w60,w25,w0,w5,w1,w2,w4],[w0,w5,w140,w1,w2,w3,w4],[w0,w5,w469,w1,w2,w3,w4],[w0,w5,w1,w181,w2,w3,w4],[w61,w26,w0,w5,w2,w3,w4],[w61,w0,w5,w1,w16,w2,w3,w4],[w8,w61,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w188,w2,w3,w4],[w316,w0,w5,w1,w2,w3,w4],[w26,w79,w0,w5,w1,w2,w3,w4],[w79,w0,w5,w1,w2,w3,w4],[w0,w5,w120,w1,w2,w3,w4],[w26,w0,w5,w142,w1,w2,w3,w4],[w0,w5,w142,w1,w2,w3,w4],[w26,w0,w5,w1,w2,w3,w194,w4],[w0,w5,w1,w2,w3,w194,w4],[w70,w26,w0,w5,w1,w2,w3,w4],[w8,w26,w0,w5,w1,w2,w3],[w0,w5,w1,w2,w518,w3,w4],[w70,w0,w5,w1,w2,w3,w4],[w208,w0,w5,w1,w2,w3,w4],[w208,w0,w5,w1,w2,w3],[w25,w0,w5,w1,w55,w2,w4],[w403,w0,w5,w1,w2,w3,w4],[w343,w0,w5,w1,w2,w3,w4],[w321,w0,w5,w1,w2,w3,w4],[w70,w116,w0,w5,w1,w2,w3,w4],[w116,w0,w5,w1,w2,w3,w4],[w0,w5,w435,w1,w2,w3,w4],[w70,w0,w5,w1,w260,w2,w3,w4],[w0,w5,w1,w260,w2,w3,w4],[w288,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w155,w4],[w70,w0,w5,w1,w2,w124,w4],[w70,w25,w0,w5,w1,w2,w4],[w0,w5,w246,w1,w2,w3,w4],[w0,w246,w1,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 763) (nx := stop_x_7) (decHints stop_P 9644 [5908210297105114469,4922451082695730257,17500744404050162789,6022087015752033,17508418872227999745,28435981277289318,887214993606323701,1946402878554238220,16072788793864942303,6935555580976038898,1950534844478779424,1275046529306329520,12700092793236041729,5345192219355611569,15356713642053710304,16311582747318242062,1315690950577754432,12745875631116451854,17500812517106978344,3327826019160703558,7693713465717348,16070534657351800354,4746951434746857458,2513160521992126468,17375452169121300491,4541734644186157,1020259802227089409,144713331494867679,1021702360068383455,16264217210702148019,17416039068212928032,16299178937901424429,3325561784824113328,2427513088822418180,827295557331846670,16093143906418304036,5934885449184324594,6088354256413533250,2675776041618064896,6137831600697827122,12745805228053528802,16308346058899918376,2675944250166619632,1442293178462953486,4846205531829952532,306823401484521029,8935278294602727182,2162821269709452260,289360691356254276,16311545407107791876,75983808343641601,216469667451896110,288808728092937733,135807644378195038,16437578155341775950,106963685540109861,12971842517952649153,558728988428681392,5899733235879362564,1036073333072201664,17500778424653147146,4702285863329858382,2370055467763445315,5900855705635979332,306315435966587422,361699760366944320,10705588744844739074,6944657708622430097,6210940249741943105,5167350778388768027,13133031171945457993,2484715279022244064,10667635850282092470,6980408313949463700,4662363916794731375,650684554746216626,1009105327305764718,2913001456405624385,2296994212112425058,554751995763753136,5827710763280498990,12973533529140342832,15298984430203454016,16519397720802259376,16507117867493567986,16470953102642674448,4126486125286605904,2323282640984351780,8872789477631005413,816066683796276564,12746632233375507492,6995231931362516519,17321091988160790006,4464583457550368829,16638001226368378144,6125085710435237959,16091620001467097268,13718210402790167555,1183591341831407297,14114351890115330304,1945573697625229062,6188065047837728613,13020100054458041311,4464845420233666644,4612923403946512720,1651451415426544741,3899645587083056737,5766385323116030563,3676463469819856128,1959914679677349915,77038244543011601,1947252802208355632,2011703883411272928,7805828985738625456,1009108356046304432,4905178520104288299,3107012238222995755,194829247584580275,15780854186105552654,3232271218495925060,4623800037556673314,13001960226296644272,12694244561766233090,2606252951095411981,4465002555958766628,1099637745478799488,1009173588354118996,72344214452633089,2368941795478209294,4981687358923756544,12877071166409605163,1217402983532389698,18085050190602843,4629770799639904260,5911064789451440,4851578858358448219,14218467715659744084,4463084895393357346,5765733504009756832,2181396160564961504,16311546024506040805,16145932618699968001,220118989707411474,2171268413553393696,17294457960092708832,16073595637746388749,16087460728259216225,6354001303105265137,289424464033366498,2440970790318113796,3625646405552317505,2328554787418685664,16304196417985970688,16182524658752610387,6064988902298869812,2165109777327382318,379780317957595868,5919141692996324158,279045338957889008,424465296710975566,2162488701440156686,847807041862041828,289389406985275584,4620171928945165573,4615699098669069316,17582402537942827072,17428682391207036445,4746866448938169694,4463137878105277806,135774568284442641,5621123466559228702,3315280455854616066,16149382582338067972,12758766069255127625,16221405921561087501,4463243360091508736,3316297506252446640,5827848330982327515,291338971744648688,986377245171002800,15780913127216973196,6557805107152543787,13668458795051786352,2315415623802478637,12691148926937735744,2886282632944029197,3603445618632229415,13316502830226547982,4634277556379225181,6395352322714783810,3534821161121489956,4629997561028952881,16438389595648700736,6792522794389201696,1505079977393922531,149256513075294995,18316197142089437698,4774974704549372941,4747671563074151460,9080104573287408674,3330751897596020487,3833440707585121040,16154939835146255875,16148502745126535603,17300317397407830833,1258474832365887805,1387619621799056411,9430285908383597043,3693301278241923542,1072701359514464480,4463096925639351070,504878264061277120,17429782709620716295,16100718269930885437,3476270801326323731,16149400152746897888,3467261788255301114,8277820821668372016,1431945994458494432,512908009741213450,10408909585119184702,505374522800013799,16162906633846339358,1431869480211165407,85006572559879692,16183966805740489534,8129346907142152209,3311518734583100128,16653756170528350302,1960196266726738817,10664998913912937283,4848474507245011680,1431903107027321008,4620728694720037982,4733299513925431300,16077359527650869518,2162257903134395345,288300762080215108,288252366720074756,4846401102613060356,17446461936328969801,16289029668743676477,16181480937739203249,3124128335668660531,3106076484424610224,14029803852620911328,3782757553671352386,13048018583395087148,12996032003198858678,13288815804854333509,18016478151525510,16293533268320956852,546097601869722289,9203677720153632,6597507313296089090,4277077697395249887,17448548436340171355,5022221361764606269,12889965294776369730,3580842197607767845,16163421131464880923,10600066296998215727,1009419852648350275,6980344061957780210,16091838846074990600,9430412631318680338,16105296833032163766,3310741698479532162,4756367249872265326,3171097225094775296,870284690676642224,12849334920226013208,9359055637741487137,4469068719592778067,3314963799556948225,2584857141647711745,6774890526882668548,2951315652060824258,2346340763424710786,5846762081079141669,8300436690170033442,804749483638288497,17664207436189471556,4843097891610470445,16408915776425930297,4468660507733739841,2482014765688562750,3317184675610631735,8593164961575284231,75999953228541556,1010792064830725641,1009947618425900551,4463085307705745419,2604334526094172274,16089937459312620071,16077415449745164323,16069979548907875458,193725428676972291,8382327044723115271,3332821922162877476,8391505806956655767,14126932094624408612,1453326834363779275,4747511256255214052,4630208667315094318,4747511256252825665,1027399346997773086,3882155853555717186,3315180462339534974,75999364664999433,2604218776790623038,9254181082640432,14450433681997631012,9430303171856835146,2174538089933709610,3757167712818963492,4765974172692263938,2170771442271540652,4765971981692838948,16452460887775785186,16158996980931104256,16289838573403181344,4622065890037211137,1009371946579669104,1022614193504651010,309309113805833009,16361015878727296030,4612844912512208453,289360691299812096,16439339182079476483,220926051998514736,2315941207475408432,2162132450008903728,6788086513187701271,2337494664140038368,4463678769091190320,5023139447437517746,4646380834044741739,14063673307218210368,504654238836606405,4774452519475547996,3098512495491547172,5922482001566253619,4262019002865005635,3148827640352488328,2619760308002694111,13484413093089688334,1604426727110775268,4661982861154715142,1299767214304801204,7226501593096107538,13381913449226527774,17358162229662016041,4797630084470276413,5310348809718875691,698657941695411243,75474734698950153,9659205317509398798,18305163320089249314,3317199290998447874,16163665563154583044,3117251804456325360,12976014999983498276,4629771946400157250,4773889333583355457,13142030665679520270,16087616414082266292,4747381343770427394,2643829302191129854,956186525478347806,17502468862138600219,1217403404439332397,5828947183585141339,2596681466751764804,16502101583210918948,6078489896389248274,4774449702245844052,3648180565089252622,7354740919034578226,16070547809148941279,16302457450669673763,288286885090817379,477627925159892228,17656400134891811925,1490988919083574077,37732998462832911,6139734826439151750,16171300845229457475,18542315454136452,5855072475058537771,4611937056333184502,7018897746322175077,891994293085824353,16165108133178716358,121703122354898512,5621690666321836062,12761820907662491691,1261535732218993409,122125184551060664,77161391808448526,5998214299260158478,2464105485663543808,2388072399571729909,12860293069464935969,16355760669455265807,144680475030593027,2314939247469134050,1185359257460063776,16355760209150480608,18303207233279839745,3683383804458566150,72635972384149984,16150154695564730369,144151335072226602,3315179420572081666,47002896377757186,11249411358738819215,3311642173774701067,2308976481979759414,144308840100274352,2355418317852324831,1009384681700535845,9253678301782018,2171268687292801604,154285955212501024,16087155020077597374,2158518278048270899,13005004063205425286,2621903489788146759,1449597290806264862,4764319184375202016,4612882305363513886,34691809137410112,5828786025422074847,16293546066719518948,8017765499804049218,42254181123092491,7124506800941679071,16068918238554238421,5607631570237476403,4629771068623367666,15925306420682309104,3080463048406869282,1018131566152508702,9572357389688353,2314885406262501378,81066035080351776,2607056556680011552,2531988502994625550,214766579235885316,12465986918453088542,4890824798949159903,18090878352406941184,16180921036653441070,9378746510465041827,3764428810862219488,16304189681905558104,3312646715535934016,16077327457033929371,16087985826400837923,5711167736553966177,2604246505803330993,4890700443340251364,4617876347313216387,16159162028538075616,18260967754358832,16213343512855193060,1009384672767315457,11389618961915641362,144753308846939712,16299164897588404548,4774429411671880272,4910090029946389028,4747201799107265570,16223979347652776994,8391435459769548879,2450556433370841569,2314885534572441712,2369301189684633632,16159673034001736075,12931371043957850801,855147056987840743,504596721135236065,801213990061484807,16153005592536016670,16158933127670194193,193901215781806160,8871620722376957995,12683594506178689826,5919177023700655618,1532664252183171358,1009740151193162208,8453264573857079525,2162263413614634752,505816032049693957,8279031216641934599,12689452777910640139,16163665700593536512,289885141873853104,12745275869281389326,2617810321259236866,792827666424276260,6313501504534761552,4652184705337002869,8391505806956644142,16213241101793305636,144685864706977281,1013840011589656065,4684026053827760384,8463798059200159236,18167010185997204979,16249864798153819103,4629771061637800261,8225582983406730768,4746812561780039744,1936626867673097502,16154429734201070304,6794771032063402048,521859339993416162,16147393573352906807,4702114261348974662,5116217063760978432,8146538210841285751,18018813804939042,505533473403174980,504426248362020869,3824740344973837314,16072874448945947684,8074972687562057283,148058096986508000,18303158980461223428,17298344723494593546,3521903832862848061,7728442923699929600,2874434548238805851,16687502169482270,2598825556093825595,661451057040931906,288305144085217762,5066824526070788,145153380489363474,1018694507565416480,2612725655842718501,1302068324586479422,16222531146116898846,1161964026211606703,16144030317035315489,16173235562891714066,16239419909112782880,2409831662721438208,4463770973507551521,4612936261934851476,8300740091289276417,16299409225440981730,2370908000804022192,6908818865072337522,16239420802630606593,16154658201462374447,9254195273195568,4890710508866236899,1459236709314141756,1301049971392578446,14848900264754415870,5214625408156450354,13261874422639888394,3310356700249207968,9991269025225370558,4465495019643354081,928549720087061460,8073725835888296927,8349955668899410911,8133470406842544609,506513412583788016,17367293036623582175,16091367447357686258,13897596013220294739,3319329238081865485,11939578134754558226,1093936364541157391,16088747591949805232,6946447982496271171,12772608127058132464,796651912179464118,6593287550307042315,6028731568569074655,13297681230750002485,4260705096345825555,12254295552991408306,4464367108677776723,1431929083506439364,4878439925457943482,9489333158144117515,9493381166113047519,1128944814769507899,4481736798774212768,5797631371741515861,16414315201225285381,14262387601684394239,2536140346192713814,9944223405155709155,1755435253397345247,9707666293186567951,9227909786979274992,3842497570404556635,13008778915366339700,9378894318370818880,9295448387023520024,49542306213483339,12951147722287097632,17565309842094588867,12987975897055987914,16743120867798027072,76001902479281696,360359301203494657,3346989460815376496,16532151642352537568,6004388489409284993,6773680879182012702,16144012699680976389,16160390942653734960,16077377746684149792,1289548185084409171,1865617124905718526,2370076497100933118,18308225735988617444,6089682445013278484,13697537830920672416,12108917848970655063,3987154021796851503,4748677338956650245,12772608126691398623,796651912179464118,7715482790158828555,139881726328878769,6572251222362319617,4256096847076711483,4747832705154097442,12732867172208366559,4465383962452224064,1153308559460612981,6583765037540004778,12949459179403161404,4465419479267714483,5900648251374298501,5912753582248092462,2184334147243417170,8310609507931541584,11408589220754962227,600068963245393383,16365519255569116675,7927230363596717579,1215984054214667777,2369057497250017504,17632923310450687456,1022649374148375869,4468767117472366641,16146534979306980356,2370040070390284609,2450805921828577508,3459858657878155296,1000662109650092046,5705480204177131550,103665289211874992,8102823661149356400,5407557291199170304,5440879474129121588,16158418843981885503,1014011412649740209,409272317347111136,8174439043854033182,9360624079548258065,2197004412695625547,9820280672992659128,796653383417626688,9803875152925787147,1948071788582475201,3796789963656269840,9367499381949367125,629115814436110514,16732371574316863920,9820298265184928688,9803817985029222580,13275269751501509599,17431282544296279179,9214799936787895613,2164278061165633281,16144012699613859553,4674895777440522288,6779362549160890880,4990912944402596068,792090436914135822,63382614341196772,507228908215722241,2166249089724845591,16709830126298707890,1157442771600039441,13970247477208801185,14169135296407462223,7196597675843363007,18308037887744270160,1004442552279059725,8566138982028570805,16090698301168317409,4463877325714256483,11694426426590629942,17298291680849318444,16158936216604021517,76003801450807472,5931907035540030478,2685902338055528226,2513020836498153554,11536553195809579488,2306157474140260274,16150209700428870235,307761959747575969,7367312923135516144,8133298281424882196,16160041655476083873,4629771061637153859,1028302035840409089,288301921249542467,207884938880524448,3965206209766491911,521856192175146864,8874129764796931591,8435841915728668594,3339229900438983936,5787653417498202455,5765821402393673808,6124983476978479184,5796264339699990609,17508406605569217582,3339226573705180602,7196648851541021521,1297079647187649096,8867067657976942082,4766060988245864674,1040937573859599394,1308328845646030626,9376919808526000513,16859269359396921634,2027292595813480507,12983360623986631647,16094603199279957943,13411479667469158243,4290698457990885827,13093006189568665007,2466888146122123299,9491359570509046712,6774266727647499231,16167413648522936803,16145651070158626882,16154445131712487496,1505046979112132656,292984681625039635,1027399347024892932,3883261995507842610,3595014019287736862,2316049986930749998,2171932526533223488,16365590948240941892,2176402187398292545,2612690599235740274,4765977355231731250,4747671723665543139,8878661199590208631,2441828548972068387,1022936544781132638,6064999820137740210,1375575938221387856,12830327709474427619,8889596298009475879,2176658436173165027,3595876027161818411,72354470282791742,16154658235051270187,16150154764277047360,6055946518671327920,3314851500511099678,2604299208005693445,1864613460036309541,16145651298594775088,2163748753703493664,16172514086158160615,2164953062908035154,3333195077227075415,16443807877347292999,4990238105750675057,5788325376671564259,3534817116524999744,16115636422663278129,4484287663894831762,4993334492593855989,3780563264541498949,2175874429319522078,4746812561780039744,5035101212280743198,16159161960085066720,16159162032250216496,16429209812021173835,4774454482496155650,4837522950535188085,154545438344958772,4687685392487886343,936193617152013431,1157481043767680516,14284837545956085984,2820419348684873952,16489435204181615698,16434765355691541504,6667593838833583186,16502031543558885860,8002373299820830241,6177604039401290816,17442689924434096827,4768821907772553517,4765971964546262082,149184016226694178,2464634635636568802,3522432989869122100,8566477820922094162,6782544060610716131,3617268056605991395,3323855666043544078,3699111219643163107,1023128907750383141,3617008663462748962,217067797473124914,837117451803102721,1009666147743740128,85006602652934187,16154658363899842052,4774347485207200432,16189930490810089010,3099233214595268785,2175362247167078512,31661579]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w420,w1,w2,w3,w4],[w237,w0,w5,w1,w2,w3,w4],[w0,w5,w437,w1,w2,w3,w4],[w0,w5,w1,w475,w2,w3,w4],[w0,w5,w1,w2,w3,w521,w4],[w25,w8,w0,w5,w1,w2,w3],[w0,w5,w1,w2,w3,w198,w4],[w289,w0,w5,w1,w2,w3,w4],[w25,w80,w0,w5,w1,w2,w3,w4],[w80,w0,w5,w1,w2,w3,w4],[w0,w5,w119,w1,w2,w3,w4],[w25,w0,w5,w1,w182,w2,w3,w4],[w0,w5,w1,w182,w2,w3,w4],[w25,w0,w5,w1,w149,w2,w3,w4],[w0,w5,w1,w149,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 763) (nx := stop_x_7) (decHints stop_P 929 [4747671723665543139,16389205004637389378,162704777702163009,16290102601986490882,1302176019986395666,4477109862305493986,14100928635124530107,12889337322170725299,16519806094433714434,144153534263205409,1009384676846862638,13692084169101086211,17789253910660391972,12952882565400815165,16150154417421923267,16154429596762300451,6764969659253973072,2442391545967260610,2661100774392554463,2315168952455537696,2688124571219796001,4053857807133516670,16070881933804121592,2584928145311080819,9463152997713283105,16304283953282120514,8897743432737522304,3295423206133342776,13236848448594002399,18137599005869980455,12851916692753905197,6593925024806582315,3493423848211633119,16361823806374688224,6774308889054621185,16374526454837152271,3315495821036618753,1022321573757911779,4687754906000634161,2370055469913948224,16383604939751976931,5854171739917065761,13099659973088109395,17855490857630819164,3833262001625716541,18209519163703402037,381877228412274493,16070659723836529925,800880632227985267,4013654158826343371,6703606057594138910,1005920295899722211,3595944761499727142,6758598050067199774,15487947500645473739,16145651025716310752,13286427240736500769,14055153919815627308,49786161700279008,292174384574890766,17450376391065490142,5766144044667578173,16558430387808174126,5932776964034615152,8249330659300413010,10139136726817198643,1185256435948220645,18303727672802873568,49786173738976533,72903151583101214,9561211602533183489,5527547685570311135,4909119705090577442,2579210539991454290,16311108180206466427,3614053090201850672,4675392219808408867,14749694358789938974,4704418688471551158,16437624847404923678,293864397816783876,3595031579918643684,3683454405936473172,12389860676]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 465 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w7,w0,w5,w1,w2,w3,w4],[w7,w0,w1,w2,w3,w4],[w0,w5,w83,w1,w2,w3,w4],[w6,w0,w5,w1,w2,w3,w4],[w6,w0,w1,w2,w3,w4],[w167,w0,w5,w1,w2,w3,w4],[w24,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w56,w2,w3,w4],[w49,w0,w5,w1,w2,w3,w4],[w19,w0,w5,w1,w2,w3,w4],[w45,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w97,w3,w4],[w74,w0,w5,w1,w2,w3,w4],[w226,w0,w5,w1,w2,w3,w4],[w31,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w64,w4],[w81,w0,w5,w1,w2,w3,w4],[w20,w0,w5,w1,w2,w3,w4],[w11,w0,w5,w1,w2,w3,w4],[w112,w0,w5,w1,w2,w3,w4],[w0,w92,w5,w1,w2,w3,w4],[w0,w5,w1,w23,w2,w3,w4],[w58,w0,w5,w1,w2,w3,w4],[w101,w0,w5,w1,w2,w3,w4],[w0,w9,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w42,w3,w4],[w33,w0,w5,w1,w2,w3,w4],[w22,w0,w5,w1,w2,w3,w4],[w0,w428,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w27,w4],[w110,w0,w5,w1,w2,w3,w4],[w166,w0,w5,w1,w2,w3,w4],[w0,w34,w5,w1,w2,w3,w4],[w21,w0,w5,w1,w2,w3,w4],[w0,w5,w121,w1,w2,w3,w4],[w0,w5,w1,w2,w154,w3,w4],[w65,w0,w5,w1,w2,w3,w4],[w77,w0,w5,w1,w2,w3,w4],[w0,w5,w17,w1,w2,w3,w4],[w0,w5,w1,w2,w3,w43,w4],[w60,w0,w5,w1,w2,w3,w4],[w61,w0,w5,w1,w2,w3,w4],[w0,w5,w122,w1,w2,w3,w4],[w26,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w55,w2,w3,w4],[w0,w5,w1,w2,w3,w200,w4],[w70,w0,w5,w1,w2,w3,w4],[w300,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w16,w2,w3,w4],[w8,w0,w5,w1,w2,w3,w4],[w0,w5,w1,w2,w124,w3,w4],[w25,w0,w5,w1,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 465) (nx := stop_x_8) (decHints stop_P 3836 [16804045248972009369,16792531674316410353,2204880924987454704,1051785029676499167,3529063961321247247,3153351807229686169,3391769274190085167,10452452447260258092,5696660243008200462,8002498579297144475,14191160397058353942,2247914913412629171,5757000916692615411,17961473542935671199,17969636385884761974,3544670392972075414,8005833408036033521,8015755421066401563,4566920570044934908,16794364595097964342,10489337970038926866,1497812547797305676,16226716895013744494,13697892747261829424,15136032240286691811,1004353367069048687,16084030754266238138,13833384532897742496,5490805989701538609,9158061822626608959,2168797762770702226,1476920175467893631,1262126468167688603,17638699331186612217,10607718290107939217,1693156216096998335,17533973569834323984,1104396991470476195,17404155395997380860,18050203829017272181,2167849470702121842,1639049762168576351,1375598306463256987,9167410755971576219,1886790213107825085,9155273478736312622,16252099155299864094,11425684900534155248,1288921483847809505,16216123160609447742,17518471758848574448,18310896174106730760,8302652611131182859,3954613423653306167,13784759435370377697,2169819183009183547,16076972018961899289,16077340809595977184,17717502749166207216,17343891412327797219,17518474506553872141,17356731186778566413,1004833856375430680,2178318212250668959,933336972018160097,1015295715998478561,1004548876697211343,17323363629850751199,10319843644154974418,16245455313056027383,2159790563285506292,1513736201275957568,17357307331428094734,16244516775237083165,135012278956203504,13329489260103802427,14479604922504524769,1011935733081947581,1266696717573420180,16216604850047291871,4843004868758663986,5193177211255596751,16191814594455343663,1305638708769272080,17518511395490963343,1228094170312528157,12915780431123781396,807538741419979584,18307336865325118243,16213554531846195969,12876323004108381682,2175532206772433591,1707111858826190347,11308732942392593166,1805392879220209931,3666223714906534065,807000901748125875,1382371418142640910,2166425703102542943,2157531747528676107,3655461860694633330,797430778730085163,795786362932506993,8878762052275800883,2169083414645175521,3522268972037840377,16077314901296623841,3319361702962527265,16375282533838758367,4662384748174539585,1265762124315484939,2157559791652566835,1013484799453618963,1383504344618938595,1228973492069916979,5989219946342716179,9447973553991725535,3537321429301157213,15722593094993384209,14849456564789376469,3593647448223658463,17501536936870874686,1103838292432978973,16279656000946626904,16241139077514075697,1118051555293991090,17501853576092156152,16268160718948208953,3390710371292068017,3877371779281392436,1023618047605410574,3544670324523131787,6481092254486437395,6786738404877270261,16389004974565192049,4008171774722514417,1464196773100970270,1013513194093541662,1015756197209723359,16095323021842534879,2160128991998900305,5899449689113047989,2178583218930638045,16358795668344492511,16110046427707312626,8355692295237792609,2159302157048111583,7052374357626183558,7052368164587007226,2160991007481929211,17357210831772835814,17501388324786749201,1432740554447163260,512830781992406547,17849931850249761247,3851104652916635421,1663642315349106315,8205412529511903507,4085671348682001207,12042055246131632307,16072113535913529825,16653745662602386545,17933768097116795105,13795052453969519096,1290476881893521335,17285130044530877342,1261534622143209872,17357307331428095758,5323710588215437341,2448021350450415431,16073852780495107265,13912887944573482753,2440700386140555252,1805680056859039511,5501179900890550673,14505135165146789065,1691134581018791572,17978896382853389815,17636302307250097321,9358299290435831837,17921160549971391358,2159288544379308944,8463268514155269929,10439705804303899029,16072943209635454457,10511253224954238609,11002550733507862168,16250105768845631246,1257031061277421890,10511171258053889554,72463800250490523,16101057735948714679,810108699237293201,3522220498893009121,18311233522135249121,14517768243626187019,16077412932935306388,16859560416841170833,10489342988706025959,17356833319451721502,18144792551385734653,8205423409813766941,17947383237617104818,10637396324634929693,10055164209988411871,17984740142612345321,11664110351110723613,17585161576579554967,16121230778420927005,11664177331783466145,13678801008630958926,10426360333793369584,34895647018895391,12757320184899875791,10745014032233599200,11028076666739564155,10721184572506050059,12758146970094455116,8864495504036929008,16072796450457708830,10019958844042556593,17949396383286627083,16819570188929817373,16824073789213743376,17431599135335704880,13443012841609689491,16140039525783957984,13108020828680206929,16071932762573435360,12733846448075422641,16080968965007819239,5598501008274668721,16081004131624190431,8878552213974109873,5522813005919204491,12690563223084670796,13050857074152485044,14485861151213318623,835783563809495540,17954758751601531147,17638764982423866426,362189984657093810,12973534293538619199,16814109737965521728,71557530611431696,16360185675208143161,16072846465400839664,16653909978190355137,3117251933873053233,3978137850310791651,16072848781889101623,18141026811729100337,2157563074231651357,2159890866102137671,10633891652324379770,17511973701548584505,8907922250530781002,17533973983974776577,17636294885325606173,1098066803777724186,6004158760554045690,1120072963869495775,1374611073930676410,2159917547779857913,13627313161241747357,2159923174908670185,11444173381909408221,3653337885863770425,4248839700324933422,3779284379270093107,12985051112107307895,16362440439708724034,16361827529631014385,10033510766496067760,10921352117626990819,10721163258549062807,2175774318912464716,18172270525285589471,16275887070103420445,1006765158004855188,5167797834660351759,15356701467599188447,16815911014232563339,10872216229099137296,11004988855343505299,4749480382938865518,2158472777595911035,13005060816802799534,2399312990718781623,2157247040281436639,8878552825401920734,827534361099166175,3395135715238944242,9015631151479345996,10916527912797727029,16080022972784445887,14492174467091224881,17638713571665333396,11064090400096831922,10017421394485686923,17428700259551785502,1653347806591707317,8881634205179854361,16244731792004931876,17428682174473822512,2160286408934104568,16648471589535397807,805610378697831089,12731988347196215473,4920416295547152,2157427691485323441,1202762262392801231,8174327439245238449,808080233461389233,827267260525698830,16247711708717222670,17950820288449945081,1015295705878691885,792096632929455635,810104669793099275,16216604769918170593,16089463723857554929,1216175637637579522,10012716029803706126,17477198617941308471,3322353611084955693,12783218990141999892,8360722360916246807,1202760926555555764,3310171809501878039,13189707075711711136,206906089978126199,16072809966693390620,7790649489967937953,70054142356533043,16072802484899999759,16072811268103281922,17789764083235298818,17298063582782751021,8291935253444091648,3562755297898493719,8174340573146190609,11177354463640909585,17832420124417816368,16082661132150173766,3995662025327976194,1359818225456558311,3522185641535195892,1590578871662667575,810112531280617358,10019971584895086817,2157452789220765921,17813806868880618938,2167214478430940701,18388182959449388915,3729312506249982253,4111290661098893793,2167039622758065011,4544940226143904526,3544668468560343827,9808267216694612753,3511433254485751575,8174315069436452638,2512851873330967313,17311559826842525232,2512749099038745133,17849944151039023379,16216123129916942323,1238737772458683888,1257315255352222091,137111896518156683,7074580119789900239,10056777594649309328,16072074984445898766,18024214088458827810,17357215329384706605,16424876089863417796,1663994167765720849,11664059156808174359,2200976327623292862,1874305592402583025,12758736087416836831,8944957531310069944,4086888556434239115,1022853394442629550,3750103498067157727,3680411846599750686,16083232168766124215,3310677389571145506,13236891892004871939,17488096237167097776,12901466267838272454,12732013915136536112,824921189355335984,833413016425157406,8588893019073426143,5993711322335482035,16360182375151007671,4013564827698127026,795882651599440763,3311890509656710388,10672111111256708211,10012807289401171735,13489089303668646679,12631526988909623479,3509222697791059262,5135637923134299950,8465495453427043083,3312251786805644043,827308502095180738,16092342040464132987,3665717002700209714,3549645273993326079,10033510566008338225,16190976152594526435,8206435979104034353,4747671465589138206,12390765944604327279,7851951799739740383,8866192914601455995,17388925394785808863,17593626353621267741,8033173685269166365,4886932569673742259,1043453791547089375,16103477036535183281,3312981225964957970,3310400484171221778,13236281275153873843,12819690612238889184,802817145364484320,1205009816581173433,2164842603164655371,12732536013326250163,2262495241706846384,16107399979743310524,17960882928974082065,10054037647076220793,858484057051179806,4476000463105239838,3310674273145663115,2512921928039325473,10051484415679457458,3534817656714747710,16103601206767773598,4483675664373659841,4481423788640509579,9524536015766808375,3328697458643301347,3545633980706141067,16093993986650549745,3310560619184216898,5869899914875690948,3310347695741940447,2237779841049092068,16084385317218674419,11471576382614224657,17854835137729738936,16767839525823777565,3543756419821435761,17549253101361487735,16767995624162009901,10030514225063144946]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 52 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w0,w5,w1,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 52) (nx := stop_x_9) (decHints stop_P 62 [17820573246431555887,1135173254247960452,13040823090536190451,15346218809736623727,17599792414853496399,3396551324496064374,12661580874684257267,16642559665622730493,17796177003792826287,16865403769053749471,12880044214368313567,4389048]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 10161773701368897023
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 9) (p2 := 41) (p3 := 45) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127666__k13

theorem PEqualNP.Outside.V_meta_127666__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10161773701368897023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10161773701368897023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127666__k13.upper, PEqualNP.Outside.V_meta_127666__k13.lower⟩
