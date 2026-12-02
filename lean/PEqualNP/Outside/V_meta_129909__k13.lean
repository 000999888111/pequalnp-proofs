import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_129909__k13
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
def WT : Nat := 0xffffffffaa00aa00ffffffff54505450ffffffff3f330000ffffffff0c000000ffffccccccccccccffffc0ccffffccccffffa0a0ffffa0a0ffff0f00ffff0f00ffff00aaffff00aaffff0000ffffccccfff3f0f0f3f3f0f0ffccccccccccccccffcc0000cccc0000ff3fff003f3f0000ff3fcc00ff3fcc00ff33ff0033330000ff330000f3330000ff303030ff303030ff0fff000f0f0000ff0cff0c0c0c0c0cff0c0c0c0c0c0c0cff030000ff030000ff00f000ff00f000ff005500ff005500ff000f00ff000f00fe00fe00aa00aa00fdfcfdfc55005500fcfff0f0fcfff0f0fcff0000fcff0000fcfcffffa0a0aaaafcfcfcfca8a8a8a8fcfcfcfca800a800fcfcfcfca000a000fcfcfcfc5c5c5c5cfcfcfcfc54005400fcfcfcfc50505050fcfcfcfc0c0c0c0cfcfcf0fcfcfcf0fcfcfcf0f0fffff0f0fcfcf0f0dcdc5050fcfcf0f0a8a8a0a0fcfcececa0a0a0a0fcfccccca8a88888fcfc0cccfcfc0cccfcfc0000ffff0000fcfc0000dcdc0000fcf0fff0fcf0fff0fcf0fcf0f0f0f0f0fcf0fcf0cc00cc00fcf0cc00fcf0cc00fcf00000fcf00000fcccffccf000ff00fcccf888fcccf888fccc0000f0000000fc0cfc0cfc0cfc0cfc00ff00a800aa00fc00ff00a000aa00fc00fc00ff00ff00fc00fc00cc00cc00fc00f000ff00f000fc00f000a800a000fc00ec00a000a000fc00cc00a8008800fc000000ffff0000f5f5f5f0f5f5f5f0f5f5f500f5f5f500f5f05500f5f05500f555f000f555f000f4f4f4f4f4f4f4f4f3fff3ffa2aaa2aaf3fff0ff33330000f3fff0f0f3fff0f0f3ff000033330000f3f3ffffa2a2aaaaf3f3ffff33330000f3f3f0f0fffff0f0f3f3f0f0f0f0f0f0f3f3f0f073735050f3f3ccccf3f3ccccf3f3000073730000f3f0f3f0a2a0a2a0f3f0f3f033003300f3f03300f3f03300f3f00000f3f00000f333ffffa222aaaaf333ff33f000ff00f333ff33a222aa22f333ff00f333ff00f333f33300000000f333f000a222a000f333f00033330000f333a222f333a222f3330000f0000000f333000033330000f300f300ff00ff00f300f300a200a200f300f30051005100f300f30000000000f2f2f2f2f2f2f2f2f0ffffffa0aaaaaaf0fff0ffa0aaa0aaf0fff0f0fffff0f0f0ff0000ffff0000f0fcfffff0f0f0f0f0f0fcfcf0f0fcfcf0f0f0f0fcfcfcfcf0f0f000f0f0f000f0f0a0f0f0f0a0f0f0f0a000f0f0a000f0f0000000000000f0c0ffccc0c0ccccf0c0fcccf0c0fcccf0a0a0a0f0a0a0a0f010f010f010f010f000ffffa000aaaaf000ff00ff00ff00f000ff00fc00ff00f000ff00a000aa00f000ff0050005500f000ff0000000000eeeeeeeeaaaaaaaaeeccaa00eeccaa00eeaaeeaaeeaaeeaaee00aa00ee00aa00ececececececececececa0ecececa0eceaeaeaeaeaeaeaeae0f0a0f0e0f0a0f0e0e0e0e0e0e0e0e0ddcc5500ddcc5500dd005500dd005500dcfc50f0dcfc50f0dcfc0000dcfc0000dcdcdcdcdcdcdcdcdccc5000dccc5000d0d0d0d0d0d0d0d0cfffccff0f0f0000cfff0000cfff0000cfcfcccccccccccccfcf0f0f00000000cfcf0000ffff0000cfcf0000cccc0000cfcf000000000000cfcccfcccccccccccfcc0000cfcc0000cfc0c0c0cfc0c0c0cf0fcc000f0f0000cf00cf00cc00cc00cf000f00cf000f00ccffffffccccccccccff0000ffff0000ccff000000000000cccccccccccc0000ccccc0c0ccccc0c0ccccc000ccccc000cccc4444cccc4444cccc4400cccc4400ccc0f0f0ccc0f0f0cc0c00000c0c0000cc00ff000000ff00cc00ff0000000000cc00cccc0000cccccc000000ff00ff00cc000000ff000000cc00000000000000c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c3c3c3c300000000c300c300c300c300c0ffffffc0c0c0c0c0ffffff00000000c0f0c0f0f0f0f0f0c0f000f0c0f000f0c0f00000c0f00000c0ccffffc0ccc0ccc0ccffff00000000c0ccc0c0ccccc0c0c0cc00cccccc00ccc0cc0000cccc0000c0c0f0f000000000c0c00000f0f0f0f0c0c00000f0f00000c0c00000cccc0000c0c0000000000000c000ff00cc00ff00bb00bb00bb00bb00b0b0b0b0b0b0b0b0b0a0b0a0b0a0b0a0afffaaaaafffaaaaafaffafaafaffafaaf0fa800af0fa800af0c8c0caf0c8c0caefeaefeaefeaefeaeeeaaeeaeeeaaeeaeeeaaaaaeeeaaaaae00af00ae00af00acfcacfcacfcacfcacfca0f0acfca0f0acecacecacecacecacccacccacccacccaca0aca0aca0aca0ab00af00ab00af00ab00ab00ab00ab00aaffaaaaaaffaaaaaaaafaaaaaaafaaaaaaaaa00aaaaaa00aa00aaaaaa00aaaaaa000000aa000000a8a0a8a0a8a0a8a0a8008800a8008800a333aaaaa333aaaaa303a200a303a200a2aaa2aaa2aaa2aaa2a0a2a0a2a0a2a0a222aaaaa222aaaaa222aa22a222aa22a0a0f5a0a0a0f5a0a000ff00a000ff008c0c00008c0c00008a8a8a8a8a8a8a8a88aa88aa88aa88aa7070707070707070705070507050705070107010701070105f4c4c4c5f4c4c4c5f0f00005f0f00005f0000005f0000005ccc55cc5ccc55cc5ccc50005ccc500055550500555505005500f5f05500f5f054505450545054505400550054005500540050005400500054004400540044005303500053035000515150505151505050fc5cfc50fc5cfc505055505050555050005500500055004c4c0c0c4c4c0c0c4c4c08084c4c08084c4c00004c4c000044004400440044003fff33ff0f0f00003fff00ff000000003f3fffff000000003f3f0f0f333300003f3f0f0f000000003f333f333f3300003f333f330c000c003f3333330f0000003f330f00333300003f330000000000003f0f3f0f330033003f0f33000f0f00003f00ff00ff00ff003f003f00330033003f000f00ff00ff003f000000330000003cfcf0f03cfcf0f03cf03cf03cf03cf03c3cfcfc3c3cfcfc3c3c3c3cfcfcfcfc3c3c3c3c000000003c003c00ff00ff0033ffcccc33ffcccc33f300f0f3f3f0f033f30000f3f30000333f0c0c333f0c0c333f00003f3f0000333f0000333f00003333333333330000333300003f3f0000333300000000000033110000331100003300ff00ff00ff003300ff000000ff0033000000ff000000323232323232323230ffffff3030303030fc30fcfcfcfcfc30f0fcfc30f0fcfc3030ffffa0a0aaaa30303333a0a0aaaa3030333300000000303030300000000030300000f0f0000030300000303000003000ff003000ff003000f0003000f000300033003000330030003000300030002a2a2a2a2a2a2a2a1100550011005500110011001100110010f010f010f010f010105050101050500fff0000000000000ff0f0f00ff0f0f00fcf00cccfcfcccc0fcccccc0fcccccc0f0fffff000000000f0f0f0f0f0f00000f0c0f0c0c0c0c0c0f0c0c0caf8c8c8c0f00ff000000ff000f000000ff00ff000f000000afaaaaaa0cffffff0c0c0c0c0cfc0cfcfcfcfcfc0cccffcc0cccffcc0ccc0ccccccccccc0ccc0cccaeeeaeee0ccc00cccccc00cc0ccc0000cccc00000ccc00000fff00000c3f00000c3f00000c0f0000ccff00000c0ccccccccccccc0c0ccccc0000cccc0c0c0f0f000000000c0c00008c8c00000c0c00003f3f00000c00cccc0c00cccc0c00cc000c00cc000c000c00ff00ff000c000c00cccccccc0c000c00aeaaaeaa0c000c000f000f000c000000cccc00000a00ff000a00ff000a000000aaaaaaaa05ff000005ff00000500ff000500ff0003ffffff0000000003ff0fff0000000003ff03ff00000000033300000fff0000030303030000000003030000ababaaaa03030000232300000300ff000300ff0003000f0003000f00030003000f000f0002020000aaaaaaaa00ff00aa00ff00aa00fcdcfc00fcdcfc00ee00ee00ee00ee00cc0ccc00cc0ccc00cc00cc0ccc0ccc00cc0000cccc000000c0f0f0c0c0f0f000c0ccccc0c0cccc003f00003f3f00000000fafa0000fafa0000f5000000f5000000f0000000f000000050500000505000000000fccccccc000000003f330000ffffffffffff0000fffffffff0f0f0f0ffffffffccccccccffffffffa222a000ffffffffa202a202ffffffff50505050fffff500fffff500ffffcccc00000000ffffaa00ffffaa00ffff0a0affff0a0affff000033330000fff0f0f0ff000000fff0f0f0f0f0f0f0fff0f0f0aaa0a0a0fff00000f0f00000ffc0ffffff00ff00ffaa0000ffaa0000ff333333ff000000ff0ff000ff0ff000ff000000ff00ff00fefefefeaaaaaaaafefcfefcaa00aa00fcfcffffccccccccfcfcfcfcdcdcdcdcfcfcfcfca0a0a0a0fcfcf0f0cccc0000fcccffff00000000fccccccc00000000fc0cf000fc0cf000fafa0000fafa0000f5000000f5000000f3ffffff00000000f3fff3fff0f0f0f0f3f3f0f0a2a2a0a0f3f3f0f051515050f3f3f0f000000000f3f33333f0f00000f3f3333300000000f3f30000ffff0000f3f3000000000000f3f0f3f0f0f0f0f0f300f300f000f000f300f30033003300f3003300f3003300f0f0fff0f0f0fff0f0a0f0a0f0a0f0a0f030000030300000f000ff000000ff00e000e000e000e000ddccddccddccddccdc00dc00dc00dc00cfcfcfcfcccccccccfcccccc0f000000cf0fc000cf0fc000cf00cc00cf00cc00ccff00ff00000000ccc0ccc0c0c0c0c0cc0ccc0c0c0c0c0cc0ccccccc0c0c0c0c0cc0000c0cc0000c000ccccc000ccccc0000000c0000000afff0000afff0000afefaeeeafefaeeeafaaafaaafaaafaaae0caa00ae0caa00aaa0a0a0aaa0a0a0a800aa00a800aa00a333a000a333a000a300a300a300a300a222a000a222a000a202a202a202a202a0a0ffa0a0a0ffa0a0a0aaa0a0a0aaa088cc88cc88cc88cc73f350f073f350f073f3000073f3000070307030703070305f5f55005f5f55005cfc50f05cfc50f05c005c005c005c005555aaaa5555aaaa55505050555050505400540054005400511150005111500040c0cccc40c0cccc40504050405040503f330f003f330f003f330c003f330c003f003300ff00ff003c303c303c303c3033f3f0f033f3f0f033333333aaaaaaaa330033000000000033000000ff00ff0030fcfcfc30fcfcfc30f0f0f030f0f0f03030f0f0f0f0f0f0230300002303000022222222222222220fff0aaa0fff0aaa0fff00ff000000000fff0000ffff00000fcc0ccc0fcc0ccc0f0f0c0c0f0f0c0c0f030000030300000f000000ffff00000f000000ff0000000cfc00f00cfc00f00c0c0000000000000c00ff000c00ff000c000c00cc00cc000c000c00ae00ae000a0aff0a0a0aff0a030f0000030f0000030300003333000003000300ab00ab0000fcfcfcfcfcfcfc00fc00f000fc00f0000c0c0c000c0c0c0000ffff000000000000cccccccccccc00000000ffffccccffffffffa200a200fffff0f0fffff0f0ffffc0c0ffffc0c0ffccccccaa888888ff00cc00ff00cc00fd00fd0055005500fcfcf0f054545050fcfcf0f000000000fcfc0000cccc0000fcf0fcf0a8a0a8a0fc00ff00f000f000fc00f000f000f000fafaaaaafafaaaaafaaafaaafaaafaaaf3ff0000f3ff0000f3f3fffff0f0f0f0f3f3c0c0f3f3c0c0f3f30000f0f00000f3f0fff0f3f0fff0f3f0f0f0f3f0f0f0f333f333a222a222f303f000f303f000f0fff0ff00000000f0fcf0fcfcfcfcfcf0f0ffffa0a0aaaaf0f00000ffff0000f0ccfcccf0ccfcccf0c0ccccf0c0ccccf0303030f0303030f000f00050005000f000f00000000000cfcccfcccfcccfcccf0f0000cf0f0000cf000000cf000000ccfcfcfcccfcfcfccc000000ffff0000c3c3c0c0c3c3c0c0c0c0cccc00000000c0c0c0c000000000c000f000c000f000afaaaaaaafaaaaaaaf00aa00af00aa00ae00ae00ae00ae00acacacacacacacacac0cac0cac0cac0cac00ac00ac00ac00a8a8a0a0a8a8a0a0a3a3a0a0a3a3a0a0a303a000a303a000a200a200a200a2005d005d005d005d005cfc5cfc00000000570057005700570054fc50f054fc50f0545450505454505050500000505000003f3f3f3f000000003f3f3333000000003f3f0c0c3f3f0c0c3f003f00ff00ff003c3c3c3c303030303c003c003c003c0033ffffff3333000033ff0000ffff000033ff00003333000033cccccc33cccccc30300000f0f0f0f02222aaaa2222aaaa0fcfcccc0fcfcccc0f0ff0f00f0ff0f00f0f0000afaf00000f000f00afaaafaa0f000000af00aa000e0e0a0a0e0e0a0a0cfc0cfc5cfc5cfc0c0c0c0cfcfcfcfc0c0c0c0cacacacac0c0c0c0c8c8c8c8c0c0c00000f0f00000c000f000c000f000aff00000aff000000fc00fc00f000f000f000f000f000f0ffffffffa800a000ffccffccccccccccffaaffaaffaaffaaffaaaaaaffaaaaaaff0f00000f0f0000fcfffcfff0f0f0f0fcfffcff00000000fcfc0c0cfcfc0c0cfcf0f0f0fcf0f0f0fc00ff00f000ff00fc000000fcfcfcfcfa00fa00fa00fa00f3fff3ff00000000f3f3f0f033330000f333f333f000f000f3000000f3000000f0ccccccf0ccccccefcfccccefcfccccee00ee00ee00ee00cfcfcfcf00000000cfcfc0c0cfcfc0c0ccc0c0c0ccc0c0c0c0ccc0ccccccccccc0c0cccc0000ccccc000ff00c000ff00c000cc00c000cc00bbaabbaabbaabbaaafa0a0a0afa0a0a0acaca0a0acaca0a0aaaa00aaaaaa00aaa800a000a800a000a0f0a0f0a0f0a0f088888888888888885ccc5ccc5ccc5ccc555555005555550051f350f051f350f044444444444444443f3f33330f0f00003f3f00000f0f00003f3f0000000000003f00ff003f00ff003f000f003f000f0033ffffff0000000033000000ffff00000f000f00000000000cff00000cff00000ccc0ccc000000000c0c0000ffff00000c0000000c00000003000300ff00ff0000f000f050f050f000aaaaaa00aaaaaa000055000000550000000000f0f0f0f0ffffffff0f000000ff00aa00ff00aa00fcfcccccf0f00000fcccffcc00000000fc00fc00a000a000f5f50000f5f50000f3f3f3f3a2a2a2a2f0fffffff0f0f0f0f0ff0000f0ff0000f0f0fffff0f0f0f0dcfcdcfc00000000cfcfcccc00000000cf00cf00cf00cf00aeeeaeeeaeeeaeeeaaaa0a0aaaaa0a0aa2a2a0a0a2a2a0a0a0a0f0f0a0a0f0f0a000aaaaa000aaaa8c0c8c0c8c0c8c0c55ff000055ff00004c4c4c4c4c4c4c4c3f000000ff00ff003cfc3cfc3cfc3cfc0f0f0a0a0f0f0a0a0cff0cff0000000003ff000003ff000000fc00fcfcfcfcfc00000000ffff0000ffc0c0c0ffc0c0c0ff550000ff550000fcfcfffff0f0f0f0fcfcf0f0f0f0f0f0fcfccccc00000000fcfc000000000000fcccffccfcccffccfc00fc00a800a800fc00fc0054005400f3f3ffff00000000f300f000f300f000f0f000f0f0f000f0f000f000ff00ff00e0e0a0a0e0e0a0a0dcfcdcfcdcfcdcfccccc0c0ccccc0c0ccc0c0c0ccc0c0c0ccc00cc00ff00ff00c0c0ccccccccccccc0c0c0c0ccccccccaf0fa000af0fa000a000aa00a000aa0055000000550000003f3f0000ffff00003c3c30303c3c30300f000f00ff00ff000c0f00000c0f00000c0c0000aeaeaaaa00aa00aa00aa00aa0000cccc0000ccccffffccccffffccccffccccccff000000fcfcfcfcccccccccfafafafafafafafaececa0a0ececa0a0c3c30000c3c30000c0c0ffff00000000af0f0000af0f0000aeaeaeaeaeaeaeaeaaaafafaaaaafafa54545454545454543f330000333300000f000f00af00af000c0c0c0c000000000c0c0000cccccccc0000aaaa0000aaaa00000000cccccccccfcf00000f0f0000c3c3ccccc3c3ccccc0c0c0c0f0f0f0f0a2a2aaaaa2a2aaaaa0aaaaaaa0aaaaaa5c5c5c5c5c5c5c5c3f0000003f0000003c3cf0f03c3cf0f00f00ff000f00ff000c0c0000cccc00000333000003330000ffffffffa222a222fffff000fffff000ffff5500ffff5500ff0c0c0cff0c0c0cfcfc0000f0f00000f3f3000033330000f300ff00f300ff00eeeeeeeeeeeeeeeecccc8888cccc8888cc00cc0000000000aa00ff00aa00ff00a222a222a222a2225f5f00005f5f00005f0055005f0055003fff00003fff000030f030f030f030f00fff0fff000000000f0c0c0c0f0c0c0c0300030003000300ffffff00ffffff00ff00000000000000fcccfccca000a000fc00fc0000000000aaff0000aaff0000aaaaffaaaaaaffaa5500ff005500ff003f3f0000333300003f0033003f0033003c3c00003c3c00003333ffff0000000003030000ffff0000030300000f0f000002020202aaaaaaaa00ff0000ffff000000cccccccccccccc0000f0f00000f0f0fff0fff0f0f0f0f0fcccccccfccccccceeeeaaaaeeeeaaaac0f0c0f0c0f0c0f000ff000000ff0000fcccf000fcccf000fccc0000fccc0000f3f3f3f3f0f0f0f0f0f0a0a0f0f0a0a0f000f000a000a000cfcfcccc0f0f0000a800a800a800a80000f0f0f000f0f0f0fcccfcccf000f000cfcccccccfcccccccccc00cccccc00ccae0cae0cae0cae0c5f5f0a0a5f5f0a0a54fc54fc54fc54fc33003300ff00ff000f0f00000000000000fc00fc00fc00fc00f000f0f0f0f0f0fcfcfcfc54545454fc00cc00fc00cc00af00af00af00af00aaaa0000aaaa0000cf0fcc00cf0fcc00c000c000c000c0003f0f00003f0f000030303030f0f0f0f0cccc0000ffff00003300000033000000fcfcffff00000000f3f3f3f300000000cc000000cccccccc3f0f33003f0f33000ccccccc0cccccccf3f0f3f0f3f0f3f0f0fcfcfcf0fcfcfca8a8a8a8a8a8a8a8a0aaa0aaa0aaa0aa33ff33ff000000000c0c0c0ccccccccc00cc00ccccccccccf0000000f0000000ccffccff00000000cccc0000000000000c0c0c0caeaeaeaefc000000fc000000c0c00000c0c00000af0faa00af0faa000fcf0ccc0fcf0cccffcccccc00000000f500f500f500f50050005000500050003f003f003f003f0000000000fcfcfcfcfcccfccc000000003030f0f03030f0f00f0f0000ffff0000fc00ff00fc00ff00c0c0f0f0c0c0f0f0afafaaaaafafaaaa00fcfcfc00fcfcfcf0f0ffff00000000f0f0f0f0a0a0a0a05cfc5cfc5cfc5cfc0ccc00cc0ccc00ccfcfcccccfcfcccccccff0000ccff00003300ff003300ff000f0f0000afafaaaa0ccc00000ccc0000fc00fc00f000f000ccccffff00000000ff33000033330000fff0f0f0fff0f0f0f333f000f333f0000f0f0f0f00000000fcf0fcf0fcf0fcf0cc00ff00cc00ff00ffffaaaaffffaaaa3f3300003f3300000c0ccccc0c0ccccc0a0a0a0a0a0a0a0aa2a2a2a2a2a2a2a2c0ccc0ccc0ccc0cc5f005f005f005f000c000c000c000c00ff00ff0055005500fcccfcccfcccfccccfcf0000cfcf0000f0f0f0f0505050500cfc0cfc0cfc0cfc00ffffff00000000fc00f000fc00f000f3330000f333000033330000ffff0000f0ffffff00000000f0f0f0f000000000c0ccccccc0ccccccfcfcfcfcf0f0f0f0ffffffffa000a000cc000000cc0000003c3c3c3c3c3c3c3c33ff000033ff00003333333300000000a000a000a000a0005555000055550000ffff0000000000000f0000000f0000003300330033003300ff00ff0000000000a0a0aaaaa0a0aaaa0fff00000fff00005500550055005500f3f3f0f0f3f3f0f003030000030300000000ff000000ff003030303030303030ffccccccffccccccf300f300f300f300fcfc0000fcfc0000ff00ff00aa00aa005050505050505050f000ff00f000ff0050f050f050f050f0fcfcf0f0fcfcf0f0f0f00000f0f000000c0c00000c0c0000f3f30000f3f300000f000f000f000f00ffffffffaaaaaaaa0ccc0ccc0ccc0ccccfcfcccccfcfccccc0c0ccccc0c0cccc00cccccc00ccccccc0c0c0c0c0c0c0c0fcfcfcfc000000003f3f00003f3f0000cc00cc00cc00cc00fc00fc00fc00fc0000000000aaaaaaaaaa00aa00aa00aa00cccccccc00000000a0a0a0a0a0a0a0a0fcfcfcfcfcfcfcfccccc0000cccc00000c0c0c0c0c0c0c0cf000f000f000f0003333000033330000ff000000ff0000000f0f00000f0f0000aaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0ff00ff00ff00ff00ffff0000ffff0000ffffffff00000000cccccccccccccccc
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
def s0_d_2 := dS 101 [0x28f953d7d043f1d043162f0430803f432ca903f62f54351e2f43dad5435a03f435cc2f0350243f350ff2f350423f37dd46d43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 77 [0xf950442850445044845d8044a950442c504450448d45850443dd504426e50445046d447dd5044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (dH s0_P 0 18 [0x2ddddd1ddddddddd0d]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_d_4 := dS 4 [0x5043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (dH s0_P 0 12 [0xdddddddddddd]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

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
def s1_P : List (List Nat) := []
def s1_d_1 := dS 12 [0x103f420603f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 22 [0xa90435804326e043046d43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x5043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (dH s1_P 0 4 [0xdddd]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_2 := dS 4 [0x5043]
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
def s3_d_1 := dS 10 [0x1c0250e2f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 20 [0x285035d8032c50358503]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x5043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 := dS 4 [0x5043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 13599952493558414524
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,128]
def s5_QM : List Nat := [1,2,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_1 := dS 11 [0xdad429a2f02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 22 [0xa9043580433dd0437dd043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (dH s5_P 0 2 [0xdd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x5043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (dH s5_P 0 4 [0xdddd]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 264027556895392682
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,128,256,512]
def s6_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 1 1 [0x0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 550010496986777506
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,32,128,256,512,1024]
def s7_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 1 [0xcee]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 1799778463527868666
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,6,7,11,12],[0,2,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,2048,4096]
def s8_QM : List Nat := [1,4,256,512,1024,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 1 [0xaee]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 3083886901221665484
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,64,128,512,2048,8192]
def s9_QM : List Nat := [1,2,16,32,256,1024,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 1 [0x6e]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 3381691970726276846
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s10_QM : List Nat := [1,16,256,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0x0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9849522676848167088
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,128,2048,32768]
def s11_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1]]
def s11_d_3 := dS 14 [0x8fd50347dd0434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 2 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := by decide +kernel
def s11_d_4 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (dH s11_P 2 4 [0xd10d]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 9993640063980833456
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(3,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,7,9,11,15],[0,1,2,3,6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,128,512,2048,32768]
def s12_QM : List Nat := [1,2,4,8,64,256,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,0,2,3,5]]
def s12_d_3 := dS 17 [0x8fdf9534f9ba2f434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 4 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := by decide +kernel
def s12_d_4 := dS 21 [0x8fd504355018435f95434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (dH s12_P 4 9 [0x4d23311d3]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := by decide +kernel
def s12_d_5 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (dH s12_P 4 11 [0x2d2d1e1d2e19e0]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 12163282290579646668
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s13_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 0 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12172289627275438316
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s14_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 0 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 12460524401540771052
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,256,512,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 0 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 13608959830254206172
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,5,[1,3,0],true) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,5,[1,3,0],true),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false)]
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
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(2,[(3,0,1)]),(0,[(2,1,2)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(0,[(3,0,1)]),(1,[(2,0,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,4,6,7,10,11,12,13,15],[0,1,5,8,9,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,64,128,1024,2048,4096,8192,32768]
def s16_QM : List Nat := [1,2,32,256,512,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 11 11 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,1,0,5,8,7,9,3,4,6,11,24,17,18,10,12],[13,22]]
def s16_d_1 := dS 6 [0x7a2f02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 11 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 1 = s16_d_1.length := by decide +kernel
def s16_d_2 := dS 22 [0xf6e018398d87e03a9059e3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 1) (nx := s16_x_1) (dH s16_P 11 1 [0xd]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 3 = s16_d_2.length := by decide +kernel
def s16_d_3 := dS 72 [0x7a8a2f034ddd01844f6e0434bc2f043487e50345046d513f4e52f50445059e44a905ed44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 3) (nx := s16_x_2) (dH s16_P 11 7 [0x46add30ad]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 9 = s16_d_3.length := by decide +kernel
def s16_d_4 := dS 156 [0x7aaa2f0435ddd04345ddd04357addd04357a5a804550c03f4357a3a5045b7e504355049e4355dc2f0435392f50435f52f504352de5046d45505ed44505ed435505ed46d453a046d4353dd046d435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 9) (nx := s16_x_3) (dH s16_P 11 32 [0xd433ddd10e4114a1d2033433d4ddd40e033]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 18 = s16_d_4.length := by decide +kernel
def s16_d_5 := dS 37 [0x7a504355a804353a504353dd504355046d435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 18) (nx := s16_x_4) (dH s16_P 11 102 [0x660e01a7a06601a1e60011d2addd1551a1e0d1e50044553a1d199d2e019115a111e9d2ad3a00883380e10a1d00d1e80e10a77d00d0ddd1e711d1710a1d0e1]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 5 = s16_d_5.length := by decide +kernel
def s16_d_6 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 5) (nx := s16_x_5) (dH s16_P 11 18 [0x3e2d00d1e2d0013e2d1d1]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 16918030148870662856
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s17_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 := dS 5 [0x50434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 0 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 243099864884292106
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,1,5),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3472328296227680304,5,[0,3,4],false) := mkSlice (w := 4) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (13889313184910721216,5,[0,3,4],false) := mkSlice (w := 6) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,4,1,3],false) := mkSlice (w := 0) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (12297829382473034410,4,[4,2,1,3],true) := mkSlice (w := 1) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (18446462603027742720,4,[3,2,0,1],true) := mkSlice (w := 16) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (14355442858917939,3,[4,0,2],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (57421771435671756,3,[4,0,2],false) := mkSlice (w := 2) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (1080880403494997760,3,[0,4,1],false) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (3674993371882992384,3,[0,4,2],false) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (9838263505978427528,3,[4,2,3],true) := mkSlice (w := 3) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(3472328296227680304,5,[0,3,4],false),(13889313184910721216,5,[0,3,4],false),(1085102592571150095,4,[0,4,1,3],false),(12297829382473034410,4,[4,2,1,3],true),(18446462603027742720,4,[3,2,0,1],true),(14355442858917939,3,[4,0,2],false),(57421771435671756,3,[4,0,2],false),(1080880403494997760,3,[0,4,1],false),(3674993371882992384,3,[0,4,2],false),(9838263505978427528,3,[4,2,3],true),(3689348814741910323,6,[0,3,4,2],false)]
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
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(2,0,2)]),(0,[(0,0,3)]),(11,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[(2,0,3)]),(11,[(3,0,2)]),(1,[(0,1,2)]),(0,[(3,2,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,9,11,13,15,16,17,18,19,20,22,24,25],[0,2,4,5,6,7,8,10,12,14,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,512,2048,8192,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s18_QM : List Nat := [1,4,16,32,64,128,256,1024,4096,16384,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 20 20 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[6,8,10,9,5,1,2,7,14,4,13,15,12,17,21,0],[25,26,3,11,16,18,19,20,22,23,28,29,30,33,36,37]]
def s18_d_4 := dS 67 [0x4cd0435c598d0475c5372f5434ad54cd0434ad5085434ad50434ad5c587d089e325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 20 0 []) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 7 = s18_d_4.length := by decide +kernel
def s18_d_5 := dS 223 [0x8b2f50432650a9d325add5043269b2f5043264cd043254cd5043260434fd250aaa50436aa5047364de504255040cd25504735c650f3d325545d0432698d50472687d98d0432698d04325c650434ad550434ad265043e73f550435be265089e32587d0435fd2634d7850426ead504326]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 7) (nx := s18_x_4) (dH s18_P 20 73 [0x1e42e171e07fa7a077a333e2021e021443e121e00e716ad441e126a2400d4ad31e1d4ad320d03e41e1200231e1da2d]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 25 = s18_d_5.length := by decide +kernel
def s18_d_6 := dS 101 [0x34d5043260a5043265043285d65047326aa50432687d504326504325c6d2d5043263a50432698d50432650435fd2678504326]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 25) (nx := s18_x_5) (dH s18_P 20 314 [0x42e1ca32e14a04e1533660e3d22341e71e075b440e0d100e500500660e0d220e0330e42e161e3533441e1233d044330e0ba0015770e061e050e074b3b2b00d0dd020dd23a23a3a240e20a203321554e244aa0e1a42441bea1a1a22033015515540e640a0a0e4d2322d204d2e8d21623e8442880e20e420b2882a0a2a0a0a2a2440e20330155156654421e0770e2d440e01554e23d9a31e1dd3933dd33d45e153366330e0344d3351e1d112361e35331e1d0e90e39d771e01e79d440e08a551e00e3]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 12 = s18_d_6.length := by decide +kernel
def s18_d_7 := dS 6 [0x504325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 12) (nx := s18_x_6) (dH s18_P 20 22 [0xdddd6e61e55a5a8e5dddddddd5e5]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 9259558066192420608
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s19_B s11_B s11_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[8,9,10,11,15,23,31],[0,1,2,3,4,5,6,7,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [256,512,1024,2048,32768,8388608,2147483648]
def s19_QM : List Nat := [1,2,4,8,16,32,64,128,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 := dS 6 [0x504325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0x9e]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 12163357057370352844
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s20_B s13_B s13_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,6,7,10,11,13,14,15,18,19,22,23,27,29,31],[0,1,4,5,8,9,12,16,17,20,21,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,64,128,1024,2048,8192,16384,32768,262144,524288,4194304,8388608,134217728,536870912,2147483648]
def s20_QM : List Nat := [1,2,16,32,256,512,4096,65536,131072,1048576,2097152,16777216,33554432,67108864,268435456,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,0,2,3]]
def s20_d_3 := dS 7 [0xaa58034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 3 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := by decide +kernel
def s20_d_4 := dS 28 [0x5380435f950325aa504355850325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (dH s20_P 3 2 [0x3d]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 4 = s20_d_4.length := by decide +kernel
def s20_d_5 := dS 6 [0x504325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 4) (nx := s20_x_4) (dH s20_P 3 12 [0x1e02dd1d2001d]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 12172382072151538944
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (3689348814741910323,5,[2,0,3,4],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (1080880403494997760,3,[4,0,1],true) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (3674993371882992384,3,[4,0,2],true) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,6,[1,0,3,4],false),(3689348814741910323,5,[2,0,3,4],false),(18374966859414961920,4,[4,2,1,0],true),(18446462603027742720,4,[0,1,2,3],false),(361700864190383365,4,[1,3,4],false),(868082074056920076,4,[0,3,4],false),(5787213827046133840,4,[1,3,4],false),(13889313184910721216,4,[0,3,4],false),(1080880403494997760,3,[4,0,1],true),(3472328296227680304,3,[0,3,4],false),(3674993371882992384,3,[4,0,2],true)]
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(5,[(3,0,1)]),(0,[(3,1,2)]),(5,[(3,0,2)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(1,[(2,2,3)]),(0,[(3,1,2),(2,0,4)]),(0,[(2,2,3),(3,1,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[8,10,11,12,13,14,15,18,19,21,22,23,27,29,31],[0,1,2,3,4,5,6,7,9,16,17,20,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [256,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,134217728,536870912,2147483648]
def s21_QM : List Nat := [1,2,4,8,16,32,64,128,512,65536,131072,1048576,16777216,33554432,67108864,268435456,1073741824]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 19 19 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[4,10,7,6,3,1,8,0,5,14,13,16,9,11,20,21],[15,17,23,24,26,28,2,12,18,19,22,25,27,30,31,32],[33,36,37,38,39]]
def s21_d_4 := dS 96 [0x5dd0643f32534d16d50453aaa0485d50a545d0452c35d03252c5dd032550543f32534d2caa0352caa0385d5aa63d0325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 19 1 [0xa]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 10 = s21_d_4.length := by decide +kernel
def s21_d_5 := dS 240 [0x5bb2f04326535d043265dd043255dd50432650434fd260a50483265048732634daa50436aa504385d616d5043265040cd32634d50435c60a3a504263a504285d63aaa04326545d04326f8d5043263ab7e543263a549e432650435be260a5045fd2634d2c503260a2c503262c503285d62c5073262caa0325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 10) (nx := s21_x_4) (dH s21_P 19 78 [0x28816209a116d8a662201a1a2125a2b00aa4ad00ea1b1a00aa61d030a1d002a2a27a7a2a23a3a2105a0d22ad04ad0dd000a0ad0]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 26 = s21_d_5.length := by decide +kernel
def s21_d_6 := dS 80 [0x34d5043260a5043265043285d650473265048325aa504326504325c63a50432650435fd262c50325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 26) (nx := s21_x_5) (dH s21_P 19 228 [0x42e18b6b8a693e62e101d041441a1a6aab5b9a0b6a11940220122104d044110e4121e601881e153e1d1d110107b44b15a61440e1440e98812199bba0d04a91d1d6e24e53e204ee3dd00e3403b0fa1e00a0a00d11ba0e02e312214400144dd4332e0884244541034042e0dd03d0e010e0da003a3ad44d2e02e355d0e2d1e144dd11e33e04e10ca2e0dddd5e2d6e0de22e0]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 10 = s21_d_6.length := by decide +kernel
def s21_d_7 := dS 6 [0x504325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 10) (nx := s21_x_6) (dH s21_P 19 36 [0xdddd4e78858585850e7d77d0d0d0d00d1e75885]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 12460603652277335296
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,9,13),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,7,[0,4,3,2],false) := mkSlice (w := 2) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (18374966859414961920,6,[4,1,2,0],true) := mkSlice (w := 8) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (3689348814741910323,5,[2,0,3,4],false) := mkSlice (w := 0) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (14699973487531969536,5,[2,4,0],true) := mkSlice (w := 10) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (12297829382473034410,4,[2,4,1,3],false) := mkSlice (w := 1) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (4919131752989213764,4,[3,4,2],false) := mkSlice (w := 2) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (1080880403494997760,3,[0,4,1],true) := mkSlice (w := 8) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (3674993371882992384,3,[4,0,2],true) := mkSlice (w := 8) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (18374686483949813760,3,[0,1,2],false) := mkSlice (w := 24) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,7,[0,4,3,2],false),(18374966859414961920,6,[4,1,2,0],true),(3689348814741910323,5,[2,0,3,4],false),(14699973487531969536,5,[2,4,0],true),(12297829382473034410,4,[2,4,1,3],false),(4919131752989213764,4,[3,4,2],false),(5787213827046133840,4,[1,3,4],false),(13889313184910721216,4,[0,3,4],false),(361700864190383365,3,[1,3,4],false),(1080880403494997760,3,[0,4,1],true),(3472328296227680304,3,[0,3,4],false),(3674993371882992384,3,[4,0,2],true),(18374686483949813760,3,[0,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(1,[(1,2,3)]),(1,[(3,2,3)]),(0,[(3,0,3)]),(0,[(3,0,1)]),(1,[(0,0,3)]),(0,[(1,0,1)]),(1,[(2,0,3)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(1,[(2,0,2)]),(2,[(0,0,1)]),(6,[(0,0,2)]),(0,[(0,0,3),(0,2,3)]),(0,[(0,0,3),(0,1,3)]),(0,[(3,0,1),(1,0,3)]),(3,[(2,0,2)]),(0,[(3,0,3),(1,0,1)]),(3,[(0,0,2)]),(3,[(2,1,2)]),(3,[(0,1,2)]),(0,[(1,0,1),(0,3,4)]),(1,[(0,0,1),(1,2,4)]),(2,[(2,2,3)]),(3,[(1,0,2)]),(3,[(0,0,1)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(3,1,3),(1,0,4)]),(0,[(3,1,3),(2,0,4)]),(1,[(3,2,3),(2,1,2)]),(3,[(3,0,1)]),(6,[(2,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[8,10,12,13,14,15,18,19,21,22,23,26,27,29,31],[0,1,2,3,4,5,6,7,9,11,16,17,20,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [256,1024,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912,2147483648]
def s22_QM : List Nat := [1,2,4,8,16,32,64,128,512,2048,65536,131072,1048576,16777216,33554432,268435456,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 45 45 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[6,12,5,3,7,9,8,2,24,4,10,19,33,22,18,40],[17,16,21,37,20,31,1,0,11,35,23,39,38,15,50,14],[30,28,36,51,145,45,47,48,77,106,264,49,58,59,61,67],[73,74,75,81,87,111,32,34,43,46,52,56,57,60,68,72],[76,78,93,102,103,105,110,121,122,144,162,172,190,277,13,54],[64,66,70,71,79,80,82,83,88,89,90,92,94,97,98,104],[112,123,127,128,130,138,150,152,155,156,157,165,166,177,182,183],[236,44,53,55,62,63,65,69,84,85,91,95,96,99,109,113],[116,126,129,131,132,140,142,143,149,158,159,161,164,185,186,187],[205,208,209,226,235,238,239,240,242,245,246,272,274,282,283,298],[25,26,27,29,41,42,86,100,101,107,108,114,115,117,119,125],[133,134,136,137,139,141,147,148,151,153,154,160,163,167,169,171],[173,174,175,176,179,180,181,184,188,189,191,192,193,194,195,196],[197,201,203,204,206,207,211,212,213,214,215,223,224,227,228,229],[230,231,237,241,243,244,247,248,249,250,251,252,253,254,255,256],[258,259,260,261,263,266,268,270,271,273,275,276,278,279,285,286],[287,288,289,291,293,295,305,306,307]]
def s22_d_3 := dS 62 [0xaa386911d44a63d0341963d32463d3869343a38d1824f5d01896d477e01824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 45 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 7 = s22_d_3.length := by decide +kernel
def s22_d_4 := dS 674 [0x59946b2580d0c13f32550e9c2f03250ac7e018250a5a018255a018285d50a7fe54250a546b2575e546b250a1954a6d54a546b35546b3a6d55a38183250a538186956524d32556924d32510eaa383254a16d50451916d542554b23f32554253f32525d3854d42525d583d4253a5424d253a3889d325538703f3253aaa04a6d50a3ad2d38450a545d3845783889d325ead3854d4355003f43250a578e04545e5018250a2c195252c56b3252c4aaa0352c19aa3252caa38693553818cbd355386911d25afdaa0411d5aa0411dfbe5aa06911d25aa38411d2535d0411d255903f4325d7e5018250a19585255856b325538d69325538d18325589d38d32516e5803254a58035c51958325c558386935c563d06932563d01832563d384325592f63d432563d0f3d32563d36d43253a583818253a38d43253cd5801825ea2f0432558018296d53af5d01825f5d04396d577e04325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 7) (nx := s22_x_3) (dH s22_P 45 29 [0x4bb4ba4b1c9bdb0edcb04b1cdbdbdddcbd0bbfc3fcbbdd]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 71 = s22_d_4.length := by decide +kernel
def s22_d_5_0 := dS 1492 [0x2550184296d60a3a50496d63a5ae2f43260af8d50426f8d53843260a8dd504268dd53843265a2f504326783854d4326538d03f4326aa78384326ead538435ead538432650a13f32553843dbe5a9583d4326c0da9538326a93854d4326d52f5384326a9040cd326a9384325c60aa93a0426a93a384326a9043296d60831e5432631e53843260a01d5042601d5384326578e043262c35d0432645e5043262ce6d503260a2c5018262c4a503262c1953252c538693262c538183262caa0693262caa0183262caa384326aa63d043263ee5043265018cbd3265384cbd355384cbd32653843cbe5afd50411d26ace50411d2650411d2fbe65047ae11d26506911d25538411d25aa0411d250a50411d2650411d726afd5043265047ae326506911d326538411d326aa0411d3260ee5043260a504ced261ee50432653848ae3265384ced326aa04ced326aa38448d326e7d0432558583d4326d7e504326580434fd260a585018264a58503261958532558538693265853818326583854d4326538d432553838d432658040cd326580f3d325c658069325c658018325c65836d4325c658384325c663d0432563d04325c60a3a5804263a58018253a583843263cd580432658043296d6f5d5018326f5d53843263af5d04326da2f504326492ff5d54326f5d04325c650f3d3250afb50426fb53843264a2f5043260adad54326dad547326,0x536d184326aad536d325536df3d325536df3d4326aad538325538f3d325538f3d432653869435c6aadaa03251bd04325c6d2d583d43260ad2d538436d2d5384736d2d3854d432647e0432525d538425f8d25d5042625d50472625d53843260a3a583d4260a3aadd04260a3a35d04260a25d504263a569d43260a2f504326e6d3a50426504443f3263a5042a6d60a3a5384263a5381842600d3a53842670e3a3843263a3854d4326062f5384326538503f43260a3aaa04263aaa0184263aaa3843260a3ad2d04263ad2d3843260a545d0426545d38432625d545d04260a3a545d0463cd501842650b13f3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 71) (nx := s22_x_4) (dH s22_P 45 352 [0x7d0e12e8114414e82a2a43c115e008fe11efebaba11822fe110e2d0e108fed2005561661ffe1efeac32d00fe22d1d46ad503baba1efe1ad1ac1ad24b01103db0e0d3ffe2212d2200e100112212e82882a424101dfefa07dd02718fe1c1cfe09c0d1afe0a0ad6bfe07fe6d0e0a0e60e0aeb18c0a06fe1eb05fe2cdd02fed119fe01fe9906fe4d22112210e87c60a0a2218fe0620a5b06c0e48c05fe0e64d2219fe0e8dd0d2d1e0660a0a22d1e00e17d04fe72205c3304bd4c00b9d5603fe50e6d0b0e50b3c13cfe0b00fe116fe0a0a8d8d288d9b0e20e0b0015fe03c2c4bddd02fe838fe4d201fe0d0d2d22092d0d2d356b00fe55cb1e51e6b4bdb0e05bddd0ddbbfccb1440e25d2dd071e200110072]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 := dS 1120 [0x942630d5994255099472630d599432634d5a043260a5a043265a043285d65a04732634d80d043260a80d0432680d043285d680d0473263bd69d4325e7d69d4325583d69432650e5032550e5069326e6d5047263bd0693250854e3e3261a2f043250a5018a9d260a501899e260a50994260a583d18426535d0184260a65018265a0183250a501869260a4a504264a5099426ec4a543260a4a501846ab2f043250a50184a6d65ce2f1843260a50a1d4260a195425546b3250a19518426196518326194a54326195432a6d651846b3260a504d3e26538a9d4326535d384326538994255389943265a38432580d3843253bd384325e7d3843255e7d3843260a53869436538694736e6d53843265384e3e326395386932653849bd3260a5381842665381832653818693264a5384326538a1d4326ec51843265424d325518424d326538424d3265384d3e32600d538472600d53818426c0d53869326c0d53818326462f538432653847b32653869793265381879326538403f4326538b03f432610e53832510e53854d32653889d32553889d432653889d54d326aa583d4326aa569d43264aaa50436aa5043a6d619aa54326504343f32684daa538436aa5386943670eaa384326aa3854d432616d50472616d501842616d5384326081bd543261bd5384326692faa54326aa47e0432616e5043264a50435c61954325c6536d694326,0xa892f043260ac7e04326583da9d4326add583d4326535d83d432627d04732622e04732622d54732650613f32550a1d9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 71) (nx := s22_x_4) (dH s22_P 96 249 [0xa426fe0a208fefa1e11e510a4faea37fe37fed0a0a440e0a11260bc0a2060cfe20abb00a40d40a900e10e81e10d1e0110010011dfa0a4fa0a0bc5dd0e40afe3e609fe3afa540a0aea0bfe211fb72bfa09c5c70fefa1e3fadd9a77d9a1bfe17fefb436430bfe1b1b3d0eec25fedd33110e41e0aec887340afe1e20e40a0a0e81e13e25a5a09fe1109fefa436efe1dd16dfe41e1b2b22dd21fedc71177112b2bdc7314443fe4e82a2a0b0b3bfe40fe6cfe8841afe24fe01ffe07fe23fe5542eb2d10dd0baba5a5a82413afe0e4754c4503fed7]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (s22_d_5_0 ++ s22_d_5_1)
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 s22_l_5_1)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 265 = s22_d_5.length := by decide +kernel
def s22_d_6_0 := dS 1399 [0x264a501843279ce50432650432a6d65018432a6d750a1d43261954325195184326504d3e3260a5384326538473266538432684d538432653843294e653869432639538432653818432600d5384326c0d538432653847932670e538432653854d43260aaa504327aa504732784daa504327aa50694327aa50184327aa538432616d504326aa16d5043271bd504326aa1bd50432787d538432687daa04326504f63f3265be2f43255040cd326aad50325aad50325c650f3d32550f3d325c650f3d432650f3d4325c750694325c750184325c7536d4325536d4325c65384325c6aa04325c60ad2d504327d2d5047327d2d5384326d2d04325c625d5042525d5043260a3a5042684d3a5043273a506943273a50184263a53843263aaa043263ad2d04326545d043263a545d043273cd5043265043296d63a5043296d7f8d5043268dd5043263a8dd504327785384326aa7804326ead50432650432dbe60aa9504327a95047327a95384326a904325c6a93a043268ce50432631e50432601d5043260a2c5043272c50473272c50693262c50183262c53843262caa04326504cbd32650432cbe650411d2550411d3260a50448d32750448d7327bce5043265048ae326504ced326538448d326aa0448d3260a585043275850473275850693265850183265853843265804325c63a5804326f5d50432650432083f6fb504326dad54325,0xa583d43260aadd504327535d043260a535d043270a5047268a5047327b3d50432650a1d47327f8d504732750434fd267b2f50473270a6504327650473275099425509943265a0432580d0432584d650326504e63f326569d432584d569d43263bd0432584d3bd04326e7d043255e7d0432684de7d04326504073f3265de2f43250a5069432750694732750693294e6e6d50432684d5069326504e3e3263950693265049bd32650432f73f60a5018426650183265018693264a5043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6_0 : LevelN true s22_T 6 s22_d_6_0 := levelStep_fast (nl := 265) (nx := s22_x_5) (dH s22_P 45 2532 [0x3e650055990222bfe22331e8d79fe78fe2277fe12232e872d1e2d1192e01e522111a1a0022dd2e21e1a1e05e25e12e0d10e02e2710e2d1213e014e028fe30efed296600109011522d8829fe47fe3e8d81127fe8330dfe0e8d80e0a009d0e01e969fed01e900e900d0e57bd9d0991e05e5001e7b5e14b557710e2119c66dd0993e04e57220e6d7b7bd00d112e57750e21e646fe41fe360a0a22d01d00622fe321fe110e0d6445fe44bc2e61124fe40fe4e6d5bd60e426fed60e40cfe2e0fb000e3660e4004d4d20e0a44fe2e80bfe25fe220afe12223fe20fe20e34e0a0e20d0d2d222e091142fe1ffe2e03bfed0e0d3321fe0e0d3e4dd8e23e10e00e10e0112e2710e2d1213e012e0dddd1e0d6e4d6e2d02ee05bd5bdd11d0e0d6e4d5e2d8e03ac60010a229011601e12e02e12e67710e32e69c0e600d3364e43ffe0e46e6d14fed1166e43efe1e41dfe8e0411d433d0e24e0a1cfe4e811e0d0068fed00d990e00e9eb4c1c3fc350d22c001d0066dcb110bb300e567fe7c0b665c53e6112e54b3e6d5d0e566fe6cd50b0e617fe03fe54e601fe3e5330e50e30e08d8d220b0b216fe3c224422d39fe112db3323b27722dd1e2002cd1e0d0d0d2d2d22dd09b2e0d500e5d552d2215fe5e53322dd1e00e55b550e0d2d009b0d2e0d33cb1e02e277d2e0d05e11e0d100e102e2712113e0d500e52d00511d3e05e25d5d5e0ae200ee7,0x9950051eba111a1a99099100e5dd06653fe55e04e57750e22e69c0e69d220e953fe0112212e82e12e84a4a0e2111e00e12e08bfed03e15e0111e216e01e15e021e708ee25e10115112117110e911048fe3dfe1e11e412fe2e454fe10ee03e14141192fe10a1154fe0e90e02a2a2e01e10112e51e2a8ffe6e2a91109112e61e2a3e10e02e2a91fe12a11990e19904fe0112e50e04e52a8efe4e2a6e601002a90fe904fe90050494fe55fe5c902cfe305d115d1393fed217fe1e1811d811d2ae791129112e81e73e1d1811d1d2e4a990e1993cfe5e1d1411d1d1d2e217a0e1229fe16fe1e1d103e12e0d935fe2ffe11fe3d2111a34fe1133fe1a1a0e6add0e21122efe1e8d7a28afe89fe20e33e80e7a0e21e10e03e1d1016e01e2d00ee22dfe11fe6ad1e05e26a11fe6ad1e02d5e26a0e1a3e05e2332fe50fe2ffe28fe4c3380fe7efe7cfeab4dfe0efe3e366d30dd0ab0e0d66d22991d16d31e5059d5066d0e331fe33664ffe0e003fe3e6332cfe7dfe65e033d33d22d330fe2efe0e3247fe3cdd7ffe110ffe224cfe440dfe7dd0eead1a1adbad0990e1a552291191e0110e1ad6a002d9000e3000e2111e011d1eccd9900d0e6a66005722799116a6ad0396a6a9911d1e192c1e1d510e0117710e21e95e101151d21211717113130e10191175fe02fe03d2d6a6a96a99dbabad6a91a950057220e9d5050e6bd00e6d114e5722,0x3bafeb9fe0e346feeb0efeb5fe33d00d0c0e0dd32cfedd3a110e45cfeb8fe41e05001e3a10e4d1e0d503e5112e51e9a5bfe335e6d0e3a551ba8fe9efe96fe72fe06fe5500d3e3a112e1b77d0990d0e5b7fe1b00e3a2b2b5afe1e16112e57710e21100e6d0e66e10113130e152e2b7171191109dfe183fe103d0553a553db6fe2bd53a2e59a36fe27572524e63d1e34542e59cfe695fe60e36671fe448c5d02ee7d3d2e5d5d558e6d5afe2e3d8b91163e03e8ba7fe29969094e62e160fe15dfe33fafa135fe32fe2e1d4410e321d26e15ffe41136fe33a6fe2e3134fe0ffe11211e45cfe40a0a0e8aa4dd40e35e0ad0e8d0e80e14114458fe4e1aa10e4d211dd5e1440e148a0a0a441e8dd41145efe5bfe44d1136fe1144a4fea2fe44aaaa57fe55fe45fe7c27fe2d24d11e40a0a0e8d11433e0a2e8d3dd40e3d11d441e3a5fe3a3fea1fe59fe7d7ddd731fe326fe6c0dfe2d23d3d32eea52fe2e30eea4459fe0eea51feea20ad0ad42e0a4afe0a8a8a440a11d2e0a2afe0a22113411d4d4d1e4dcdc3e0a5e8229bfe282fe0e870e2324a4ad112e872e24a4a51fe11d2afed4d4ddd221e89afe8cfe10fe4bfe49fe05fe0e727750fe1abd2116a1156fe6a6a0e1a58fed229057febc0952e0ddd24ffe0cfe0999fe55059d5babadd22121230fe2bfe44fe1cfedd2298fe110ffe97fe4427fe20e7a111ad1adbadbaba91a1a0e6a,0x2e1c1fe11fafa88fe2e1d0a0a10e3cdfe1ccfe187fe11fe1d21191ac0febab3fe00e6a1e1a50051eba111a1a74fe0e9ab186fedba02e10c1133ab10e33e1565fe5dd8e14e57222e60c113a64fe0d3ab116a56fe07e101011d15112117119911907fe111a33fe962fe13fe1cbfec9fe110a451165fe9a9a0e3acafec8fe1e0bdfe13fe3ad5e4b2fe3e4d1e401ee03a13fe3ad1e03a0e9a4e4b1fe2e47d2e47e0dddd5e0bffe2e4b0fe0aee2dddd9e4affe2e405ee00e12e03e1000e1c4fe07e14e511211791101e14112e52ae79ffe11685fe112e61e7152e14e50e4c7fe0e6c6fe0e61e11e063fe2e01e2aefe0aee2001e104e163fe55d6afe10e2115a661e10112e51e5aadfe6e5a91009112e62e5aacfe1e09112e61e5a91109112e00e5a0e6102e14e5d5a10e5a110e07e13e0111e43e01e16e46e703ee061fe10c60fe113ad41164fe3a3a0e9a5ffe1e1d0d001e1005d559aabfe9a9a84fe573fe550e3a3e51e9a0990e03e101e5d1e61e09112e62a66daafe299694e6000e9a5efe330e01e50e05502e54e4a9fe1e43e05e102e5000e54e471411d13e062fe61febefebcfebbfe0c0e35dfe3]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_1 := dS 39 [0x50a9d43260a50a9d43270a50499e327583d4325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6_1 : LevelN true s22_T 6 s22_d_6_1 := levelStep_fast (nl := 265) (nx := s22_x_5) (dH s22_P 308 54 [0x11550e3a4e59ab4fe0e9a6e6c3fe10c110cefe9a113fec2fedd5110a41e10a11c5fe2e3ae7a0fe118dfe1e376fe0a0a1bfe1e7]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6 : List (List Nat) := (s22_d_6_0 ++ s22_d_6_1)
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := (LevelN_append s22_l_6_0 s22_l_6_1)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 154 = s22_d_6.length := by decide +kernel
def s22_d_7 := dS 154 [0xa5043265047326650432684d5043265043294e65069432639504326501843265384325aa50432687d504326504325c6d2d5043263a50432678504326a95043262c50432650448d32658504326]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 154) (nx := s22_x_6) (dH s22_P 45 771 [0x3ad33fe7e02ffe2e44dfe2e405ee0aa00dd1e033ce4d2e0d2e01e1d1e010fe2e51e8a4cfe6e8a2afe11024fe552e00e8a1e0d535352dfe5aa10fe5d8ad6e8ad0d08c5ddd60e08a032e0d2e14e052fe3e034e4d4e47bfe2e40bee05d5d0010fe5d0081fe0e52efe50e0d535354efe58ad51eaa4bfe00eeaa48fe0bc023fe550018fe0038fe07c500d600aa4401e31e0d037e47afe3e306ee0d0e0d0e037e48e03d1e3d050d503e3ddd5ddd5005e32bfeae3dd5e329fe00cfe042fe1e3003dfe0000fe06c500d6002e3d3dddddd33d0e3d337d7d728fe0efe6ffe0afe41fe333efe07fe04fe02fe9b7dd71ad1ad0d0d01a1ad1e7ad6e7a0dfe00fb90022fe91a1a1dfe005c001fe05e2dd1e1aac9dd1e07c95e7a4afb91e15e01e2d6e2d03ee04a00d0e038e0d2e235e20e03120fe131d2e1dd008c900dddd011d011d5e4add3e4ad6e4afb7a9d90009fe009110eb0e04b2e26ad6ad5e01e2dae2d0008fece07a00dd1e0336e0be23d1e30d0d1e3d2e3d6e3d909d02e30006fe0e01c03e3ddd9ddd90e0dd1e06c98e31eca1e05e3d6e2d3e01eca0e08e2d0e0d0e0ca4e0be25d5d5e01e3bd2e3b4e0d00d01ee0d0e0d0e0ca0e0d3e01e271e05bd5bd1e0d2e0d2e4d8e2d03ee0d0e0d0e0dd1e0caca2e0ae214fed14fed00d0e0d0e0ca0e0dde4d00ee4d06ee05d5d1e0d2e0d01e2dbe2d22dde0d0e2d0e2d0e2ca3e0d2e2da5e2,0x2e312fe335fe1132fe1e330fe2e3ab8e34afe110bfe43fe2e31bfe05fe3afe39fe5e312fe3dd010d2dfe1d3d6e30d20fe1dd013312fe5e3d334fe1131fe1e30dd1014efed1e30ffe00ee349fe1125fe1e3acd01d10d1afe19fe4c15fe1e33ad]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 19 = s22_d_7.length := by decide +kernel
def s22_d_8 := dS 6 [0x504325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 19) (nx := s22_x_7) (dH s22_P 45 30 [0xcadcaddddddcacad1edad6edadddddcacaddddd2e]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 16918019119394644160
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[6,7,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,9,10,11,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,128,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s23_QM : List Nat := [1,2,4,8,16,32,256,512,1024,2048,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_4 := dS 6 [0x504325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 0 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def stop_T : Nat := 17568485850675904512
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,9,[2,5,3,4,1],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374966859414961920,8,[2,5,0,4,1],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,8,[1,0,5,3,2],true) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148914689804861440,7,[2,1,4,3],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829379609722880,7,[2,1,4,3],false) := mkSlice (w := 33) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4294967295,6,[0,3,2,4,1],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14757395258967641292,6,[2,5,0,3,4],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6124988953138320640,6,[5,2,4,1],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148820867675914240,6,[1,3,2,5],true) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297641735351828480,6,[1,5,3,2],true) := mkSlice (w := 17) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17361641481138401520,5,[3,5,1,0,4],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (2863311530,5,[3,2,4,1],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4278255360,5,[0,2,4,1],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (361700864190383365,5,[5,4,3,1],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (723401728380766730,5,[5,4,3,1],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6148820866244280320,5,[3,1,2],true) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (12297641732488560640,5,[3,1,2],true) := mkSlice (w := 49) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4294901760,4,[1,2,0,3],true) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (9838263505978427528,4,[2,5,3,4],false) := mkSlice (w := 3) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (11574427654092267680,4,[1,3,4,5],false) := mkSlice (w := 5) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14699973487531969536,4,[2,5,0,4],false) := mkSlice (w := 10) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (14757170082422194176,4,[2,5,0,3],false) := mkSlice (w := 18) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (17361376567555522560,4,[5,3,0,1],false) := mkSlice (w := 20) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (360293467831665920,4,[5,4,1],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (361700864106168320,4,[4,1,3],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (720586935663331840,4,[5,4,1],false) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (723401728212336640,4,[4,1,3],false) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (6124988951712235520,4,[2,1,4],false) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (12249977903424471040,4,[2,1,4],false) := mkSlice (w := 41) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (2852170240,3,[2,4,1],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (2863267840,3,[1,2,3],true) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4278190080,3,[1,2,0],true) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1407396358717445,3,[5,4,1],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2814792717434890,3,[5,4,1],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (23925373025976320,3,[2,1,5],true) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (47850746051952640,3,[2,1,5],true) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (6124895494649937920,3,[1,2,5],true) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (9838113388281462784,3,[2,5,3],false) := mkSlice (w := 19) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,9,[2,5,3,4,1],false),(18374966859414961920,8,[2,5,0,4,1],false),(18446462603027742720,8,[1,0,5,3,2],true),(6148914689804861440,7,[2,1,4,3],false),(12297829379609722880,7,[2,1,4,3],false),(4294967295,6,[0,3,2,4,1],false),(14757395258967641292,6,[2,5,0,3,4],false),(6124988953138320640,6,[5,2,4,1],false),(6148820867675914240,6,[1,3,2,5],true),(12297641735351828480,6,[1,5,3,2],true),(17361641481138401520,5,[3,5,1,0,4],false),(2863311530,5,[3,2,4,1],false),(4278255360,5,[0,2,4,1],false),(361700864190383365,5,[5,4,3,1],false),(723401728380766730,5,[5,4,3,1],false),(6148820866244280320,5,[3,1,2],true),(12297641732488560640,5,[3,1,2],true),(4294901760,4,[1,2,0,3],true),(9838263505978427528,4,[2,5,3,4],false),(11574427654092267680,4,[1,3,4,5],false),(14699973487531969536,4,[2,5,0,4],false),(14757170082422194176,4,[2,5,0,3],false),(17361376567555522560,4,[5,3,0,1],false),(360293467831665920,4,[5,4,1],false),(361700864106168320,4,[4,1,3],false),(720586935663331840,4,[5,4,1],false),(723401728212336640,4,[4,1,3],false),(6124988951712235520,4,[2,1,4],false),(12249977903424471040,4,[2,1,4],false),(2852170240,3,[2,4,1],false),(2863267840,3,[1,2,3],true),(4278190080,3,[1,2,0],true),(1407396358717445,3,[5,4,1],false),(2814792717434890,3,[5,4,1],false),(23925373025976320,3,[2,1,5],true),(47850746051952640,3,[2,1,5],true),(6124895494649937920,3,[1,2,5],true),(9838113388281462784,3,[2,5,3],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(0,[(0,0,4)]),(0,[(3,0,4)]),(0,[(2,0,4)]),(2,[(0,0,4)]),(0,[(1,0,4)]),(1,[(1,0,4)]),(2,[(1,0,4)]),(3,[(1,0,1)]),(1,[(3,0,4)]),(2,[(2,0,4)]),(3,[(3,0,1)]),(2,[(3,0,4)]),(0,[(0,2,4)]),(2,[(0,0,3)]),(3,[(0,1,3)]),(0,[(2,2,4)]),(2,[(3,0,3)]),(3,[(3,1,3)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(1,[(2,3,4)]),(0,[(2,3,4)]),(0,[(0,1,4)]),(0,[(0,0,2)]),(2,[(0,3,4)]),(0,[(3,0,2)]),(2,[(2,3,4)]),(3,[(3,0,3)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(1,[(3,0,3)]),(0,[(0,2,3)]),(2,[(0,1,4),(0,0,4)]),(6,[(0,0,2)]),(2,[(3,0,4),(0,1,4)]),(1,[(0,0,2),(0,3,4)]),(1,[(0,0,2),(2,3,4)]),(0,[(1,0,2)]),(1,[(3,0,3),(0,0,2)]),(1,[(2,0,2)]),(2,[(0,1,3),(0,0,4)]),(2,[(0,1,3),(1,0,4)]),(2,[(0,1,3),(2,0,4)]),(2,[(3,0,4),(0,1,3)]),(2,[(2,1,2),(0,0,4)]),(6,[(3,1,2)]),(2,[(2,1,2),(1,0,4)]),(2,[(2,1,2),(2,0,4)]),(2,[(2,1,2),(3,0,4)]),(1,[(3,1,2),(0,3,4)]),(1,[(3,1,2),(2,3,4)]),(0,[(0,0,4),(1,0,4)]),(0,[(0,0,4),(0,3,4)]),(0,[(2,3,4),(0,0,4)]),(0,[(0,0,4),(0,1,4)]),(0,[(3,0,3),(0,0,4)]),(15,[(0,1,2)]),(0,[(3,0,4),(1,0,4)]),(3,[(3,0,1),(1,0,1)]),(0,[(0,2,4),(1,0,4)]),(0,[(1,0,4),(0,1,4)]),(2,[(0,0,2),(1,0,4)]),(0,[(0,0,2),(1,0,4)]),(2,[(0,3,4),(1,0,4)]),(0,[(3,0,2),(1,0,4)]),(3,[(3,0,3),(1,0,1)]),(6,[(3,0,4)]),(3,[(3,0,2),(1,0,1)]),(0,[(1,0,4),(0,2,5)]),(3,[(1,0,1),(0,3,4)]),(2,[(1,0,4),(0,3,5)]),(0,[(1,0,4),(3,2,5)]),(2,[(1,0,4),(3,3,5)]),(3,[(1,0,1),(3,3,4)]),(0,[(1,0,4),(0,3,5)]),(1,[(1,0,4),(0,3,5)]),(3,[(1,0,1),(0,2,4)]),(8,[(1,0,2)]),(15,[(1,1,2)]),(0,[(1,0,4),(0,1,5)]),(2,[(1,0,4),(0,2,5)]),(0,[(1,0,4),(3,1,5)]),(0,[(1,0,4),(0,2,3)]),(0,[(1,0,4),(0,1,2)]),(0,[(1,0,4),(0,1,3)]),(6,[(0,1,4)]),(0,[(3,0,4),(0,2,5)]),(3,[(3,0,1),(0,3,4)]),(0,[(3,0,4),(2,2,5)]),(3,[(3,0,1),(2,3,4)]),(0,[(3,0,4),(0,3,5)]),(1,[(3,0,4),(0,3,5)]),(3,[(3,0,1),(0,2,4)]),(0,[(3,0,4),(2,3,5)]),(1,[(3,0,4),(2,3,5)]),(3,[(3,0,1),(2,2,4)]),(0,[(3,0,4),(2,1,5)]),(0,[(3,0,4),(2,0,4)]),(0,[(0,2,4),(3,0,4)]),(0,[(2,2,4),(3,0,4)]),(0,[(0,3,4),(3,0,4)]),(0,[(2,3,4),(3,0,4)]),(0,[(0,1,4),(3,0,4)]),(2,[(2,0,4),(0,0,2)]),(0,[(2,1,4),(3,0,4)]),(2,[(2,0,4),(3,0,2)]),(0,[(3,0,4),(0,0,3)]),(0,[(3,0,4),(3,0,3)]),(1,[(3,0,4),(3,0,3)]),(3,[(3,0,1),(3,0,2)]),(0,[(0,2,3),(3,0,4)]),(3,[(3,0,1),(0,2,3)]),(0,[(0,1,2),(3,0,4)]),(27,[(3,0,1)]),(0,[(0,1,3),(3,0,4)]),(15,[(2,1,2)]),(0,[(2,0,4),(0,1,4)]),(2,[(3,0,4),(0,3,4)]),(2,[(2,3,4),(3,0,4)]),(15,[(3,1,2)]),(0,[(2,2,4),(0,2,4)]),(3,[(3,1,3),(0,1,3)]),(1,[(3,3,4)]),(3,[(0,1,3),(0,2,4)]),(15,[(0,0,1)]),(0,[(0,2,4),(2,1,5)]),(0,[(0,2,4),(0,3,4)]),(1,[(1,3,4)]),(0,[(2,3,4),(0,2,4)]),(0,[(0,2,4),(0,1,4)]),(0,[(2,1,4),(0,2,4)]),(0,[(0,2,4),(0,0,2)]),(3,[(0,0,3),(0,1,3)]),(24,[(0,1,2)]),(0,[(0,2,4),(3,0,3)]),(0,[(3,0,1),(0,2,4)]),(0,[(0,2,4),(0,2,3)]),(0,[(0,2,4),(0,1,3)]),(3,[(3,1,3),(1,0,4)]),(0,[(2,2,4),(1,0,5)]),(2,[(3,0,3),(2,4,5)]),(0,[(2,2,4),(2,0,5)]),(3,[(3,1,3),(2,0,4)]),(15,[(2,0,1)]),(0,[(2,2,4),(2,1,5)]),(0,[(2,2,4),(0,1,4)]),(0,[(2,2,4),(3,0,3)]),(0,[(3,0,1),(2,2,4)]),(0,[(2,2,4),(0,1,3)]),(0,[(0,3,4),(0,0,5)]),(1,[(0,3,4),(1,0,5)]),(0,[(0,3,4),(3,0,5)]),(0,[(0,3,4),(0,2,5)]),(2,[(2,0,3)]),(0,[(2,3,4),(0,3,4)]),(0,[(0,3,4),(0,1,4)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,3,4),(3,0,2)]),(1,[(2,3,4),(1,0,5)]),(0,[(2,3,4),(1,0,5)]),(0,[(2,3,4),(2,0,5)]),(0,[(2,3,4),(2,2,5)]),(0,[(2,3,4),(2,1,5)]),(5,[(2,3,4)]),(0,[(2,3,4),(0,1,4)]),(0,[(2,3,4),(0,0,2)]),(0,[(2,3,4),(3,0,2)]),(0,[(2,3,4),(3,0,3)]),(1,[(2,3,4),(3,0,3)]),(0,[(2,3,4),(0,2,3)]),(1,[(0,1,3),(2,3,4)]),(0,[(0,1,4),(1,0,5)]),(0,[(0,1,4),(2,0,5)]),(4,[(3,1,3)]),(0,[(0,1,4),(2,3,5)]),(0,[(0,1,4),(0,0,2)]),(0,[(0,1,4),(3,0,2)]),(0,[(0,1,4),(0,0,3)]),(0,[(3,0,3),(0,1,4)]),(0,[(0,1,4),(0,2,3)]),(0,[(2,1,4),(1,0,5)]),(4,[(0,1,3)]),(0,[(2,1,4),(3,0,2)]),(0,[(0,0,2),(1,4,5)]),(0,[(0,0,2),(2,4,5)]),(2,[(0,3,4),(2,0,5)]),(0,[(0,0,2),(2,3,5)]),(2,[(3,3,4)]),(0,[(3,0,3),(0,0,2)]),(1,[(1,0,3)]),(0,[(0,2,3),(0,0,2)]),(3,[(0,0,3),(0,2,3)]),(24,[(0,0,2)]),(15,[(0,0,2)]),(0,[(3,0,2),(3,4,5)]),(0,[(3,0,2),(0,3,5)]),(15,[(2,0,2)]),(0,[(3,0,2),(3,0,3)]),(0,[(0,1,3),(3,0,2)]),(0,[(3,0,3),(1,4,5)]),(0,[(3,0,3),(3,4,5)]),(0,[(3,0,3),(2,4,5)]),(1,[(3,0,3),(2,4,5)]),(2,[(1,3,4)]),(0,[(3,0,3),(2,2,5)]),(1,[(3,0,3),(2,1,5)]),(0,[(0,2,3),(3,0,3)]),(27,[(3,0,2)]),(0,[(0,0,1),(1,4,5)]),(0,[(0,0,1),(2,4,5)]),(0,[(0,2,3),(1,4,5)]),(2,[(1,0,3)]),(15,[(1,0,1)]),(0,[(0,2,3),(2,4,5)]),(15,[(3,0,1)]),(15,[(1,0,2)]),(0,[(0,2,3),(2,1,5)]),(15,[(3,0,2)]),(7,[(2,2,3)]),(2,[(0,0,4),(3,1,4)]),(6,[(3,0,4),(0,0,2)]),(1,[(0,0,2),(1,0,4),(0,1,6)]),(12,[(0,0,1)]),(0,[(0,3,4),(1,0,2)]),(0,[(2,3,4),(1,0,2)]),(1,[(3,0,3),(2,3,4),(0,0,2)]),(0,[(2,0,2),(0,2,4)]),(1,[(2,0,2),(3,0,4)]),(1,[(2,0,2),(0,3,4)]),(1,[(2,3,4),(2,0,2)]),(0,[(0,2,3),(3,2,4)]),(0,[(0,2,3),(2,0,2)]),(7,[(0,2,3)]),(7,[(3,1,2)]),(0,[(0,0,4),(2,3,5),(0,4,6)]),(25,[(0,0,2)]),(2,[(0,0,4),(3,1,3)]),(27,[(0,0,1)]),(0,[(0,0,4),(0,3,4),(0,1,4)]),(0,[(2,3,4),(0,0,4),(0,1,4)]),(0,[(3,0,3),(2,3,4),(0,0,4)]),(0,[(0,0,4),(0,1,4),(1,0,6)]),(0,[(3,0,3),(0,0,4),(0,1,4)]),(1,[(3,3,4),(3,0,4)]),(0,[(1,0,4),(3,0,4),(2,2,6)]),(1,[(1,0,4),(3,3,4)]),(0,[(0,2,4),(0,1,4),(1,0,4)]),(0,[(0,2,4),(0,0,2),(1,0,4)]),(0,[(0,1,4),(0,0,2),(1,0,4)]),(0,[(3,0,2),(0,1,4),(1,0,4)]),(0,[(0,0,2),(1,0,4),(0,2,6)]),(0,[(0,0,2),(1,0,4),(0,1,6)]),(0,[(0,0,2),(1,0,4),(0,2,3)]),(0,[(1,0,4),(0,0,2),(2,4,6)]),(0,[(1,0,4),(0,0,2),(2,5,6)]),(0,[(0,0,2),(1,0,4),(0,3,6)]),(4,[(1,0,1),(0,3,4)]),(15,[(1,1,2),(0,0,3)]),(15,[(1,1,2),(3,0,3)]),(2,[(1,0,4),(2,0,3)]),(3,[(1,0,1),(2,3,4)]),(0,[(0,2,3),(1,0,4),(0,1,6)]),(0,[(2,3,4),(3,0,4),(0,3,6)]),(0,[(0,3,4),(3,0,4),(2,3,6)]),(0,[(0,2,3),(3,0,4),(2,3,6)]),(0,[(0,1,3),(3,0,4),(2,3,6)]),(2,[(2,0,4),(1,0,3)]),(15,[(2,1,2),(3,1,2)]),(0,[(3,0,4),(0,2,4),(0,1,4)]),(0,[(3,0,4),(2,2,4),(0,1,4)]),(9,[(0,0,3)]),(0,[(3,0,4),(3,0,3),(2,3,4)]),(0,[(3,0,4),(0,1,4),(1,0,6)]),(0,[(3,0,4),(0,1,4),(2,0,6)]),(0,[(3,0,4),(0,1,4),(0,0,3)]),(0,[(3,0,4),(3,0,3),(0,1,4)]),(27,[(0,0,2)]),(0,[(3,0,4),(3,0,3),(0,2,3)]),(1,[(3,0,4),(1,3,4)]),(2,[(2,0,3),(2,0,4)]),(24,[(2,1,2)]),(24,[(2,0,2)]),(12,[(2,2,3)]),(16,[(0,0,1)]),(1,[(2,3,4),(1,1,2)]),(0,[(0,2,4),(0,3,4),(0,1,4)]),(0,[(2,3,4),(0,2,4),(0,1,4)]),(0,[(2,3,4),(0,2,4),(0,2,3)]),(0,[(0,2,4),(0,1,4),(0,0,2)]),(0,[(0,2,4),(0,1,4),(0,2,3)]),(2,[(0,0,3),(3,3,4)]),(4,[(3,1,3),(1,0,4)]),(4,[(3,1,3),(2,0,4)]),(3,[(3,0,3),(3,1,3)]),(2,[(0,3,4),(2,0,3)]),(0,[(0,3,4),(0,1,4),(2,3,6)]),(16,[(2,1,2)]),(0,[(3,0,3),(2,3,4),(1,0,6)]),(1,[(2,3,4),(1,0,3)]),(0,[(3,0,3),(2,3,4),(2,0,6)]),(0,[(2,3,4),(2,2,5),(0,2,3)]),(0,[(3,0,3),(2,3,4),(2,1,6)]),(0,[(2,3,4),(2,1,5),(0,2,3)]),(0,[(3,0,3),(2,3,4),(0,1,4)]),(0,[(2,3,4),(0,1,4),(0,2,3)]),(0,[(2,3,4),(0,0,2),(2,3,6)]),(0,[(3,0,3),(2,3,4),(0,0,2)]),(0,[(2,3,4),(0,2,3),(0,0,2)]),(0,[(2,3,4),(3,0,2),(0,3,6)]),(0,[(3,0,2),(3,0,3),(2,3,4)]),(0,[(2,3,4),(3,0,3),(1,5,6)]),(0,[(2,3,4),(3,0,3),(1,4,6)]),(0,[(2,3,4),(3,0,3),(2,4,6)]),(1,[(2,3,4),(3,0,3),(2,4,6)]),(0,[(2,3,4),(3,0,3),(2,2,6)]),(0,[(2,3,4),(0,2,3),(1,4,6)]),(0,[(2,3,4),(0,2,3),(2,4,6)]),(0,[(2,3,4),(0,2,3),(2,1,6)]),(0,[(0,1,4),(0,0,3),(1,0,5)]),(0,[(3,0,3),(0,1,4),(1,0,6)]),(0,[(0,1,4),(1,0,5),(0,2,6)]),(16,[(1,1,2)]),(0,[(3,0,3),(0,1,4),(2,0,6)]),(0,[(3,0,3),(0,1,4),(2,3,6)]),(0,[(3,0,3),(0,1,4),(0,0,2)]),(0,[(0,1,4),(0,0,2),(0,2,3)]),(0,[(3,0,2),(3,0,3),(0,1,4)]),(4,[(3,0,2),(1,1,4)]),(0,[(3,0,3),(0,1,4),(0,2,3)]),(16,[(1,0,1)]),(4,[(3,0,2),(2,1,4)]),(16,[(3,0,1)]),(0,[(3,0,3),(0,0,2),(2,4,6)]),(0,[(0,2,3),(0,0,2),(2,4,6)]),(0,[(3,0,3),(0,0,2),(0,2,3)]),(0,[(0,0,2),(3,0,3),(1,4,6)]),(0,[(0,0,2),(3,0,3),(3,4,6)]),(0,[(3,0,3),(0,0,2),(1,5,6)]),(25,[(3,0,2)]),(23,[(2,0,1)]),(3,[(3,0,3),(1,1,4)]),(3,[(3,0,3),(2,1,4)]),(0,[(3,0,2),(3,0,3),(1,4,6)]),(0,[(0,2,3),(3,0,3),(1,4,6)]),(0,[(0,2,3),(3,0,3),(3,4,6)]),(0,[(3,0,3),(2,4,5),(2,3,6)]),(1,[(3,0,3),(1,3,4)]),(1,[(3,3,4),(1,0,5)]),(0,[(3,0,4),(2,0,2),(0,2,4)]),(0,[(2,3,4),(0,2,3),(2,0,2)]),(7,[(1,1,3),(0,0,4)]),(11,[(2,2,3)]),(7,[(3,1,2),(2,2,3)]),(2,[(0,3,4),(1,0,4),(2,0,3)]),(1,[(3,3,4),(3,0,4),(2,3,6)]),(1,[(3,0,4),(3,0,3),(1,3,4)]),(1,[(3,3,4),(3,0,4),(2,0,2)]),(23,[(1,0,1)]),(1,[(3,3,4),(2,0,2)]),(9,[(3,2,3)]),(25,[(1,0,1)]),(25,[(2,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[15,16,17,24,25,29,31,34,35,38,39,42,43,46,47,48,49,50,51,54,55,56,57,60,61,62,63],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21,22,23,26,27,28,30,32,33,36,37,40,41,44,45,52,53,58,59])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32768,65536,131072,16777216,33554432,536870912,2147483648,17179869184,34359738368,274877906944,549755813888,4398046511104,8796093022208,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,18014398509481984,36028797018963968,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,262144,524288,1048576,2097152,4194304,8388608,67108864,134217728,268435456,1073741824,4294967296,8589934592,68719476736,137438953472,1099511627776,2199023255552,17592186044416,35184372088832,4503599627370496,9007199254740992,288230376151711744,576460752303423488]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 400 400 137438953471 27 37 137438953472 (ofL [137438953473,2251799813701632,268435456,4398046511136,72057594038452224,8589934592,140737488356352,16777216,274877906946,4503599627403264,536870912,8796093022272,144115188076904448,17179869184,281474976712704,33554432,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[23,24,15,32,12,22,25,6,34,37,20,31,153,26,19,116],[45,33,16,27,107,94,11,48,3,7,41,157,36,47,231,43],[162,181,230,46,57,68,320,52,35,171,55,104,234,273,28,51],[62,295,1,65,83,58,4,106,44,223,64,238,49,2,71,252],[253,117,250,294,129,188,54,125,258,96,76,240,334,232,196,176],[239,190,29,39,113,9,177,272,42,131,127,108,256,101,165,160],[227,242,197,126,206,359,237,50,132,248,95,111,151,128,245,251],[17,112,124,8,283,146,225,40,191,233,221,67,144,145,0,93],[222,244,318,63,199,224,241,205,249,53,178,182,226,372,30,74],[100,332,13,69,102,61,89,235,103,351,73,134,246,260,87,209],[265,38,77,109,123,298,135,140,201,228,255,379,389,118,218,263],[120,156,207,292,319,365,243,336,420,485,56,59,66,148,161,169],[275,374,419,155,174,247,321,384,385,443,886,1436,130,133,138,150],[172,189,214,254,281,410,442,472,473,624,706,98,114,119,121,136],[139,142,147,152,184,200,368,406,408,421,445,446,448,476,477,498],[512,603,666,85,122,137,163,192,195,204,257,317,382,392,400,403],[437,459,475,479,484,516,557,731,917,943,961,84,97,158,210,236],[289,305,350,401,402,409,415,418,435,438,444,451,452,454,457,462],[463,466,470,471,478,480,482,483,539,884,887,889,1056,1082,14,21],[80,88,159,170,229,259,271,288,299,300]]
def stop_d_3 := dS 32 [0x6065d748b00e024e800e21400ea86824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 400 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 891 [0x5cd42d0425a0e42d04b9551820dbc1542d0e3d425009e3d7156063e7151980d0971531d68e071531d80d071531d4bd071519a90971531da9071519607b6d5046b7b6d5606b3b6d51901d0971531d01d0715992f01821566dd07156ba0d0d7501802d20b5003e420b50091870b5196070b5046b70b5606b30b5e84cb20b5049865d2560cb70b56014d30b56680e3d750465d72504dbd65d2560a3d72956065d3256804e43f2504dc65d256680dbd2568069dbd253c681bb9250842d04b9508c0e04b95082b4b9158b080e3d4508509184b5c6d0470b5049c72ce518e04715049c70b508f8684b9508047b7fd5a80465d255cd8b28025e85cd28215286374e15286b9e91528612ee91528602ee915286e2de9158b0449b95e8449b91504dedb925050dded3258b0e3d4825e8e3d48215e82c2f182151a0e3d715b92f018715e89bd7d215e0de89b5259b09821ce5a1e018715e8184820b51a01870b54a04870b54a0c930b59b09820b5e840d182154a40d0715a868e3d4825608d868b95b86801bb95b80cc4b959b0d9d21508787ed4152841d097152840d0173f1540d04971528890971528896ed715069943f1ad250858094b35069dbdc82508fb099915]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 4) (nx := stop_x_3) (dH stop_P 400 22 [0x2b2c5fe63fe2b2b2c5fe0e31ed1adafed9fedd0d2a32fe]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 94 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1519 [0xa71689a7e04716e82889721628897e9216280889071628890497162867e0321634d2840d02162840d072162871e40d032623d2840d021640d04932165940d0321640d0d93216eb40d03216288971e03262868907162889f83216288909321689044971670d89042168904c87261a89047168ad8904216890498c82628890c83262889098216e1e04c8326e1e04982160889d80716288908d07162807e8932168906ed471628896ed32168997e04716fad08d047163de89042168907bd472636e890471689039e7bd426288907bd3266580f2e31630d65807166580ebd3261a58099716658062d7366b1e073165800999716580094b326596583e9165857d032166bdd073160691add53f3266580f2d15580091871619658071665806b3166580d0d326658014d3160858002d3166085804b36608582b316608cdd0316085809993168a0858093160858044b3608582b431608cdd0431658049c7160858047b16f6d58032166580c2d716e8f1e43216286583e916e858449316580bb49316e817d4321604dbdc825b1e0473166580c8736069c8dae326e85818482161a580187164a580c93169b580982169b17d0321608e04c8326d8d58032165828d03216f4db8580316b8bdd04316b858079316b8580c9316f4d5803216fb00999216fb00918216608fb09916608fbf8316608fb0931608fb099416608fb01816fb018c9216,0x84dd0471651e047b2160878047b16f6d7803216fcd78079216e828678716286787e91628678f87162867809716283b2f0321628641d07162841df832162841d093216287809471628780bb716e878449716784497e9160873d0471628673d071673d0449716e81a7847160498c80be26780461dc82670d678041667804c87670d53d0421653d04c872653d0461d2162853d0721667805ad150878045ad16ea7807216d0eea780216b878079316608f0d78016f0d78079216f0d780c92160807d7804168904721d26a5d89072167c2f047216890094716e808894716088947e916088990d07168902a7316a1e02a321689042a716088902]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 94) (nx := stop_x_4) (dH stop_P 400 79 [0x189faefeaefe5a5ad195f2a2a95a01a1a0e362195f5abaadfeadfe32fedd195f5a5ad002a2a194f5a2194f2d0223e05a0efe30dafe993d00efb1eeb0e2b0dafec4fed3caa4ad9feaaaa5ad04a4a9a0ed]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1547 [0x216608d8683296d80cc4b926ea0b9215d72fea502169fdb8501b16b850dc1b16b850c81b36b86804b9596eb8680436b86801b3296cadb8508bd16b8508bd6be16b837d079316b8503ad316b80cc43296b8502ad316b86804b926b83804b91665009e716bad507216d0ebad50216d5d50793168857d43216fc04a0d2168801802d21688009187166fc01871688196071620e0804316fc08f84316fc0809431688082b431688049c716047b44e2168808047b1688f6d03216fc012d3216fcda04316882863e91688e8449316fc0449316a8d044931671dea0321604d9d98c826fc049821688e81848216881a018716889b09821671d04982169b003d3216a8db80431688b807931600918db216080994db16608018db1601879db2160498c8db26018c848db261a018db216018c9db216018d9d482169b048db2160d948db216dfe043216b7d04e9216b7d08047160ab498c826efd04c8326efd049821622d7846b716784aae64d726e878464d2168a780421d267807ed421678fa0421d2690e780421667859d071660e780471667804721d6a5d678071605d0421683f66780462d767857d43216641d07ac1605d41d042161a41d0471641d04a0d21641d00947160878044b7608782b4716a6e780471622d08784716e80878a1d4168a08784e9160805d7804160841df84316608ecd78016e87842a7167842a7e9164dd042a716,0x9b5061d2169b098212969b6c2f0982169be7e0982169b048321ce69b01d0c83269b01d0982161904832b6d6e8ba18482161aba018716a1e01832164aba0487164aba0c93169bba09821601848720b6018663f483261a018320b6018c9320b6018984820b64a048320b69b048320b619048320b640d01872164a40d032161940d0321671e40d01832657e40d01821640d018c832640d0189821670da9018216e8a918482161aa901871670d650181665018c8769ba90c83269ba90982166804e9d256804e9d982668050d49826680498b9266804e9d326a80184820b640da8018216a8681848229666e5018216e85d9482160d94832a4e6e8f1d18482165a62e03216e0e50dc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 94) (nx := stop_x_4) (dH stop_P 409 94 [0x1a7f4a1d0affe1a0f7efe01a6fd88fedcfeddfe1a1f4a7efe2b88fed3cd00ddfe01a1fdd01d0dcfedd4a018af05aaaaa90dd2a19bf299119cf11dd991a02b2b09bfe9bfe0184f009bfe1dca0caca4dbfe0e2b2245a302aefe1adbfe1ad]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1576 [0x1950bb7168b2804b9268b04bbd326e8284b9216284374e216284b9e921628e2d4e92162802e4e9216e2d0486d21602e0486d2162863e912962865f2e31628680d3e916286f7d3e9162865a3e916286a93e916972f504316280cc4b9260cc4bbd32628091d4b926091d4bbd32628ea0b9216ea0bbd32168b0449329694d5449316e844931296e8a9449316e851844916680449b926e8f7d449316596804b9266804d33f326504d9bc166804d9b9266804723f326289ad04b9269ad04bbd326e854d94916eb6804b9266804143f3266d6e503162861c3e916f4d1c03216e81c4493161c0bb493161c28d03216d8d1c032168b0448b9268b04863f3268b050d4832604ded3229670de2d0421670dcb2f04216e8448b9216e850d48321604f43f21550498bc160498c8463f260498c8363f26d1e0498c82604e9dc82504e9d98c8260498c8763f26c3d0461dc826e0de8549826e85498c8260498c8c63f260498c854e260498c8d63f26e2d0498c826d1e04c83260498c8b92604e9dc83268c2f0498216390c9b92160223fc93216501848bc168b01848229605e501821694d5184821670d01d01821670dd7d018216e8184821296e8d7d1848216e801d1848216e0d70d501826e0de85184826e8518c84826018c84854e267ad5018c826e81a5187161a018712961a01d01871670d4a501816e89b5482169bd7d07216e0d9b50726,0x8504f3e16dcd3804b926f6d37d03216047b27fd5047b7927fd695e507b21619579378d161c2f018321601879320b667e01832160e3d79b921604a43f21501879b92160e3d793216e2d0187921638047b27fd64c50793165b5047b16089dd047b16282f50321622d579321632d04b921632de2d0421632d12e042166091d4b9266091d50d326091d423e326073e3210ce6a2d502fd316680412db9266804633f3260c2d4b92160c2d50d3216baa804d0d26a804cb20b6a80468d2296a804a3d229608a868472965cdda042166da04b9166da050d316da0423e316da6804b926da3804b916fa6804b92608fa04b91677d047cb92677d0414e32677d050d7c32668047cb926680414e32668050d7c326f95018bc16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 94) (nx := stop_x_4) (dH stop_P 424 95 [0xcb3e7c8ffe8006333e9608ffed0e03239cfe9cfe0d0e804cbcb1e9d1b2f889a3d1b1f01b7fdffedefe1b4fddd0efedd0efedd2a2a1019a31aef1b0f431aef1affdd001adf1adf4e93d00d1a9f18afd0a1a8f184fd00d1a8f1a9fdd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 1522 [0x64a6804b926680413f4326196804b926680463e326650a3d71604a3d722960465d3250465da3d32660a3d3229643d4c5041668067d4b92668067d50d326b62f6804326504dc673f164c501b316c4d5018716c4d6804b926c4d68050d3266804963f3266804eed2296680476db92668050d76d32604dca3d22966680dc229668069dc22963c681b3229665b50dc16085b8e43160842d04329608c0e043296080438be160804b9ac160857ed43160880d2b43160850944b3608e5d099416085a044b36085a2b43163908509991608509944b6082b43129608a92b43160852b44b360852b431cd60852b994160822e2b431608593d44b360827d044b360827d2b43160858e2b431608e1d044b3608e1d2b43168b08018429608501802d1660850184b660852b18168a085091816608e5d01816b5d0804b92608501844b60852b184160819d01831608018470b660801830b64a080430b6c6dba04716c6d04320b6e8549c716549c7e916049cb9216049c7129604d23f321617e049c716f7e049c716049c322ce6a9049c71601d049c71618e043216ba049c716049c320b68909c321608f8684329660850dc166085004e166c6804b9266c0cc4b92690d0cc4b926042a7b9163c2f042a716e2d042a71668042ab92668044ae3260cc42ab9260cc44ae326b5d3804b926ec04b921604233f32162a2f043216ec04320b60424d320b6,0xba01802d216ba003e4216ba0091871619d018715619d018716196ba07161919d03216ba046b7166ba06b316e8ba4cb216ba04d0d726ba0498d0d266ba0cb7166ba0d0d3266ba014d3166dd04d0d3266dd0498216e8018420b6601870b500918320b64a0470b51904720b61960320b6046b320b604cb720b60465dcb3260414d320b60498cb20b660cb320b66509ed716050d4368d26604368d296680994b926680113f4326f86804b926680d3d4b926680d3d50d326a62f68043263c684b9253c96e6843263c6804b92668420db9256850d20d3256804fbdb92668050dfbd3268a6804b9266804323f326019e432296668018729650d3d1871]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 94) (nx := stop_x_4) (dH stop_P 444 202 [0x9efed63fe9dfe2be9fe220e8fe2b81d5f1d4f1d3f1dafe5fee7fe21daf31d1fddc7fe331d0f1aaaffe1d3f0dd2e4b3e3e8fe1d1f01e2b7efee9fed2b4b1e388fe1e20e8b2fe8e8fe1d5f2b2bd81d4f2b2bdd002e5feb2fe881d1f8d3ce7fe131d0f0aadd1c7fed880e0fe11e3fe11991e3c90e1991e3c93e1cacad1ccf1101ccf0e5fe1ccf3cd3cdc7fe1e3c9cfe3ce4fedd01caf9a1cafd5a5a1ddddd1ad22dbfe1c1fdafedd1c1fd413207efeb2feb0fe33020b2feb1fed63fe7c7c4401bffd05ab1fed1b0fed0d19bf6602003]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 := dS 1065 [0x9642d047b9263c54321d26a5d8903216e2d04721d2622d54321d26604374e16604b9e9166050d3e9166e2d04e916612e04e91650994bc1630d04b921604033f321609d04ebd3263a2f043216b8557d4316606bd4b926606bd50d32606bd423e3265a04ebd3265420d3bc1604843f215c7d5804316c7d5018416c7de1d043162b04b9216650c064e16cad4c504164c50f13f3164c5046ae364c5043383f64c50456d164c50fed3164c5042be164c508bd316b4e4c504364c5043ebe64c50464e16d5e4c50316c5e5018bc16501879ebc16501869bc168b0e3d42542d01842296e80e3d421665018bc1660e501871665018721d66e5e507161a80d0187166501862d7665053e71680d053e3216009187129601d0091871680d009187165009184b266509ae7161a5a0187165a00918716e5d00918216a9009187160bd04bae3264b2f043216e8196571619657e91619607129619680d07161964bd07161965f87161965097161980d0932161965a071631d5071531d68e03216631d5071631d80d032161931d5071631d4bd03216196a9071619509471619a909321631d50471631da90321619520d72169cd1904b9269cd0463e326046bb921619606d0716190472b6d6196032b6d606d046b716606d06b316046b32b6d6ec0432b6d619601d071619509187161901d09321631d501871631d01d03216e851846b1665018d0d76,0x50213f4bc1642d04b92542d050d4326a0e42d0432]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 94) (nx := stop_x_4) (dH stop_P 477 135 [0xd1eaf1c5f6b1ecf6b441eafd1a1a331b7f33dffe330defe0c6fe001ebf30e933e1fe401ebfd80e31c2f831aef0e32c1eaf63fed1adf63fe63fe4a2e2b05a0d1ab4feeafe7ffe1e7f1c1f002becfeedfed21a1e7f5a7ffe0cafe189f1e7fd2b2b1a1a2b1e6fd2b2b7ffed2bcafededfe5aecfeedfedecfe2bd110401e1f2b1e1febfe2b2bd8c9fe2b2bebfec9fedd0e0eafec8feb4feeafedb4fe2bd1daf]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 706 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1577 [0x851d0793217632d580321732d58043217672d580316658a807166580c2d3217580c2d432170858a80471760858a803176da5803166da5804317da5838043170858fa04317f958f803217e8285843217285843e921728658073172860858031728580bb321728ea5803217580449731765804931658380449317f95804932175908580431759f95803217bdd043216eb2f04321628d1e043217f1e04d93217e85844832175804c87327d4d5804c832704c8dae3261a58047317580462d3265804a0d21658041fd32623d5804c82657e0498216580498c826580498c832765804873176580c83266580c93166580982165809948321758f8048321758069c832658069982165801848721758018c8483271a58018321758018c932175801898482174a5804832179b58048321719580483217583804c83275838049821758a804c832758a801848217580d948321717d04c832623d17d0421617d049821617d0498321717d01848321708e0448321760858d8031758d8079321758d80c93217ea5803216b858048316b858f80431759b858043176b858031608b85804317b8583804317b85804832176fb0992166fbf8032176fb0093217fb0994216fbf8043217fb009432176fb018216608fb0316608fb0431708fb0184217fb38018421708fb3804317fb04493217fb04d9216fb04c8326fb04c93217fb0498216fb01848216,0x658f80693176580096931758041ad3265804f2d216658020d3163958009321758044b326582b043217cdd043216e8580184217658018716580091832171958047217196580321758046b3217190c2f0432175804d0d326580414d32176580cb32170858043ac17e8085804317608580993178a60858031760858f831660858f80317608580931659608580317608b8580317085809943170858f80431760858f8431760858094317396085803178a08580431708580184717608580183174a08580431758049c32176586c031608586c04717608586c03176085890d031758042a73176085802a317ec58043217580424d321700d08580431759c0d580321758047b216580187932175838047b217085804793175]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 400 626 [0xe0fe0e3c1eca8ffe01dd884a0215afd8195f920e3dffec6fed2d0efed00baba194fba550efe0efe134f134f50efe1b1bc5fe2e1bdd0efeba990e0efeba90ba1e0efe2dafe92a2ac0fe90ddd0222fe22fe88fe1b1fd9fe23308a8a0d0901e0efe1e6b0e375fe00ebeb302ac2fe0094a4a01aff551b0f0e7c1e304a1b0fdfffe9bfed209020efe0efe7b7b0e30e0efe99000e30efe2231e6b006b6b0e010fe31aefebebd02322b32b6b6b2e75fe8875feebeb0075fe80eb1e021abfd01acf9d2a3032b2bba1aaf19df90d2a330e2a4a4a2a3e4a0d19df9019ef0e90e2a1e31efb2e030e01e37efed01a6f5a4a4ad63fe4a1e3c4aaffe3e6a88fe5a0d5563fe63fe1eca1e7c1e31e81eca5563fe63fe5e3c885efb55aa4a4aaa994aaa4a121a6f0330efe5a13bf5d0efe0efe4a5a5a4a10e4a0e35a5a4a4a5a3e4a330efe0e7c0e80e4a04a019ef53e3cd1150efb3e388fe2bd3c4ad4a00ddfec4fe01a1f4ad01d4a1a0f004a1e5dcfe4a1e6a31fe31fe1e5009a9a555e01e53eaa1e30d4a6bfed030e159bfeddbfeaefe111e0daefe001e0efe1e1000efe00efed0ba9bfed111e01e0efe134f134f000e0efe0d00efedd33195f82e04a4a197f00194f0202c5fed82e3dafe802e4a02adfe200d9fe82e04a4ad001e21e8d75fedd8a8a00d9fe8a0d90d4a004a04a081e01e4a1e3c4a4a0e3c4ac4fe0881efb3e30e4ad4a1e01e4a,0x51b1b0e0efe50e3c1ecab2fe51e00efb3e31e5d0511001e1003e5991e51b4f535331ecadefe02e51b2f53e8a7efe051e2b1fe1e8b0e4b2e2b88fe1bffebebd2badfeb1fe0e2bd8b0fe0e2bd1e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1589 [0x59b87804317b8780471608b87804317b878380431707db878042176f0d78021608f0d7804217f0d783804217f0d7804821607d7804216e88904721789047e92176890471689f804321789009432170889047166088904317088990d032178902a321689042a3217088902a321789a7e043217088938043178904793217890303f43217288907216280889032172889380321728890493217592889032172840d03216288940d0321728890472172868903217890449321759890432172840d04321789044872178904c83268904c8483271a890432178904c932178904982168904984821728890483217e1e0448321789d8072160889d80321789d838032178908d04716088908d04317288908d0321707e890432178906ed4321789fad0472178997e04321789ca2f043217fad08d04321789079d472178907bd43268907bd79d432736e89043217890203f4321789039e79d42172889079d3217fad079d4321758002d32165804321d266a2f04321665803e91665809971630d658032176580f9d321765804b3266582b03217658093d32176cdd03216658f8073176b858f803171a658073171a5809932171a58f803217658062d3266580a0d2166b1e032166580097317580099932178a58009321758f800932175965807317595800932176bdd03216658043e91730d580432175800947317580691ad32658069f2d216,0x73d0472160873d04321773d380432172873d04721728673d0321773d044932175973d04321770d780421670d780448217e8784487217784487e92177804c87267804c848727780455dc8482704c8480be3271a78047167804a0d216780461dc92177804c9c83278ad7804216780461d216780498c826780498c9217780461d48217678044871767804c832767804c9317678049821778f84483217783804c8327783804982172878048721728780c932172873d0483217287804c83272878049821753d04721653d3804321753d0448721753d04c832653d04c9321753d04982162853d0321678045ad216678d807160878d80471760878d8031778d8079321778d8048721778d80c93217ea780321607db8780416b878f804317]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 449 826 [0xe0203f882e60a0a00e6db6fe0a0a0d0e0ad0e01e61e0a00d84e8b2e81fbf1f3f022d02d01fafb5fed022337ffe00e21e022c9fe1fcf0e2cafe3300dbabaedfe22dd1f1f9dfe1e2001f9fc9fe1f6f1f5f22e6fe1f4f220d3e2ad3300d5ad5ad0d2a2a0032a032a2a001f1f2adde9fe2a1f0f2a005a1edfdbad1eaf1e9fcafed0ffe0ffedd0ffedd4a0ffe0ffedddd1e01d04a07ffe0ecfe5a5addd5a5ad2a5a2e12ebfec9fe2d32a2a3cd1e18feb3fe0e3c1e6a3cb4fe1b3fe1dafd18fe1302a2a03aaaad0e3c8fe0efb1e3aad0c8fe9efe1d0d01d0d00baba009dfeba1e02a4e0d2a22e9fe2e0e6fe1d5f22330e2e7fe00e200de8fe1d4f5ad330dbabad201d3f0e2ae7fed2a2ad00e21d0fe6fe2d32a004cd1e18fe1cdf0e3c1e6a4ce5fe1cdf0e1d18fe1302a2a03aad182f0e01d0182f001e13e59cfe2b2b4a2b2b4a4a2b2b1e63fe991e08fe1e30e2b0e08fe0e30e2b0efe08fe08fe3e2bd0efe0efee2fe991e2c7fe34b4b35e10fee4fee3feebebd8b0fe00901d08ffe884a0331b9f1e84a2e51c5f4a4a1b8f0550e0efe331b7f51e8a3e50332bbaba0e0efe5ae4fe1c8f230301c7fd4a00efee1fe5d0efe0efe4a5a5a4a50e4a330efe0e7c0e80e4a5d0efe0e5a883e5030efe0efe1be3fed0dffe197fc6fed0efe0efe0d2a30301c2f0efed5d90e2a883e5331acf0efe90e091bff01b1b53e3cd11b2fe5000efb3e3,0x2a2a1e6214f2a2a2e6d213f2a212f2a2ad0e2ad220ef1a0a0e1a1e1f2b0e43e2b128f1a0a0a20cf2b1afe1afe211f30a03e420df1a0a1e5a0e1aebfe5a0a1a1a20ff220bf5aaa31fe18feaa994210f1e6ad0e0a5a5ac9fe5a0e0a0e00a2a0e0a0e5a0a3e7c3e30e0a420ff7c7ceafe0e7c3e80e7c0e30a0e87c7c1e30a20ff4aaaad0a0eaab4feaa0a1afe1afe7cd0a0a1a20af3220dfd32a65a5a0e0ad5a5a3c35a5a38860a209f0e0b3fe13cc8fe065a5a1e60a0a209f6223e65a20bf0a0ad20af209f00ad18fe18fe0e0a2e3c1e6a020afaaaa0ad1e0a660eaa2e60ffe0ffe6d3e60ffe0ffe3e1a208f1a0e0207f1a1e8b5e31e8bd332a2e8b0a0a01b00e6b6fed9dfe0a2a203f2acbfe202f60a206f6201f110d01e6d3e8bb6fe81e8b1e030cbfe060eba6e63ebab6fed]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1604 [0x6782b04721778093d472177859d04721778082e4721722d784721622d7804721778464d7216780464d7217e8780a1d4217e872d7804217780402d72177804721d26a5d780472178a7804e921778fa04e9217b3d678071667807ac16e867804717678047e91705d780421605d78f804217678f804717605d78042171a678047171a78f8432176780462d32767804a0d2177800947166780094717596780471759780943217641d0471641df80432171a41d04321741d009432175941d0432177804f2d2168a087804717b3d0878047170878047ac1708780a1d4717e808784716e8087804717087847e9160878fa047170878f80431760878f843176087809431760841d04317087890d047176087890d031708ecd780421778042a7164dd042a32170878042a7176087802a317084dd04321759c0d780321748e3804321778047b21678047b7921751e047932177838047b2170878047931751e380432177851d0793217fcd783804217780bb4716e8287847217287847e921728678071628678f83217286780932172841d0321628641d03217286780471728780943217287800fd3217280878047172860878031728f9780721728780bb321728ea7803217780449716678044931778380449317287804497172867804931759087804317597807932175978f8432175948e04321759780449317287807932172878f843217,0x83804db3170479db32172860db32170449db32175904db321704d9db2162804d9db2172804623f321704c848db3271a04db321704c9db32170498db216049848db21704d9d48321701848db21628048db3217e80ab432170ab43e9217f80ab43217009ab43217b7d047216080ab473176080ab431740e080ab4317b7d08043217080d2e432170ab42a32170ab4933f3217b7d38043217380d2e4321708380ab43170ab47932170ab4f53f3217b7d7a04216010dab432170ab12d3216da0ab432172860ab32170ab4493217590ab432172804563f32170ab4c8483271a0ab432170ab4c932170ab4982160ab49848217efd04483217280ab483217dfd40e0432170ab4733f3217cee0ab432179de0ab432170ab4953f3217dfd04eae321778044b72]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 533 624 [0x1e34e081e15fe1e30e5a003c247f1246fca1302a1eaa1e3aad0245f1d0d001002ca0e10e42e3231f881a0e30e1a33230f0880e0a23df0a20a1a1a8b0e87e8bd822ef82efe28b0e88bd0a0a242f3e33e60e0240a880a0a242f360ccfed0240f0a23ef2401e1a62b2b3e423bf1a241f1a0a1a1a23ff2b0e1acaca1fff2b23af1fef0226d22cf1ad9d0ad0e8b61e1ad01e82e1a331e1a3e06fe02b2b236f220f2b2b211f1a00d2dd01a21ff608fe08fe0e0a22bf88d3342e838021ef08dfe0eba0a833235f5a0a5a234f238f2302a2a6237fd5a5a18fe388233f1a1a220e0a218f2e0a1b1b1fcf0e1bbaba21df1b0a1b232f2a5a5a60ad226deefe62e21e622234f232f0022af21af0d00d18fe1d02a2adbaba219f5a0e7c1e30efb5e322cfd2d0a28a001a1a0ad1a183f200ccfed0a00a2efe1ad1a1a1fbf2b211f228f0a0a880a83e1ad2e1a1faf2b2e0a227f0a1a1ad2aba22af1b2d0b6fe7dfe1f9f0a2a229fdb6fe0a0a000a0add1e0a2a2a6226f0e2a1f6f0e2ad2a2a225f21f5f0a2d222f3e7c223f0e7c3e30224f36d0223fdcbfe221fd0d1e0217f00a0a3e8b220f1f3f216f021ffb5fe215fdd2a2a21ef0a0a21df0e2aeefe221a1a000e2a213f00a1e2ad21afd219f2e2a3e6d66ddd5a5a07ffe2a218f065a5adedfe1f1f0a2214f0eba217f206fd062a2a000a2add3e2aecfe0e2a00a1f0f2a2a212f2a2e066cafe0,0x303d82b2b318fe18fe0110e81e024bf024bf04251f184fca1250f24ff41318fe18fe024ef1eaa5e3aad0300aa18fe18fe3024df1ddd1e0dd0e0d00154fe54fed0249f02caca3e0248f88d24e0248f0220200d035a30e032aca88]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1627 [0x4931788590804317885907932178859f84321759a8d04321788590449317882807932178828f843217a8d28043217882807c32176ee2804321771d047321771d604321771d0804321771d3804321771d7a04321771da804321755e0432162871d6032172871d06932172871df90321755e2804321771d044932175971d04321771d04d93217eb71d04321788e84483217881a0473178804a0d2168804c9c83278823d04c921704d9d98216880498c826880498c921788eb0984821704d9d9848217880498c832788604c832788604c9317886049821788f84483217fc0448321788390c848327881a390321788390c932178839098482178801848721788018c848327881a018321788018c93217880189848217889b048321788190483217883804c83278838049821788a80184821788280c93217880d948321788eb04832172871d0483217882804c83278828049821771d044832170403d7321715e04321660403d3217380403d3217a80403d321704c903d321723d0403d216049803d216049803d321715e0448321739003d48321701803d483217280403d32176fcd80321788608d8031788d8079321788d80c9321788ea0321688b8f8043178859b8043178808b80431788b838043170994db21660994db21760013f43217f804db32170094db32176018db21660804db317080184db217042adb3217380184db217,0x88396080317888a080431730e080432178808018471788608018317884a080431788049c321788086c047178860890d031788042a7317043ae2a32178860802a31708043ae321730e3804321788ec043217880424d32178800d08043178859c0d03217a8d3804321788f4e047921788047b21688047b7921788390793217880187932170444e7932178838047b21788080479317380444e32178851d07932178832d043217fc7a04321788b8d043217886012d3217880c2d43217fca80432178808a804717886da0431788da38043178808fa043178835e04321788e82843217882843e9217882860731788286f8321788286093217286fc032178828094321728fc043217882800fd32178828608031788280bb32178828ea03217880449731788604493178838044931788286]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 595 298 [0x2cbd072fe20b7fe269f23253f2072fed18fe18fe002a0200ca3ca0266f72fe318fe088267f83e7a0268f300252f18fed0267fd72fe72fe256fd00265f30ca22d32264f21a0e8d0033ca262f0263fd30e2a5a5a261f0e5ababa025ff0d0e2ad02a072fe00260f00260f00d0e2a030e030e230e18fe1e30e18fe1e32a2a0d31e020e30325cfb7fe05a3e7a7efb9925efaa247faa0aad0024df251faaca15a5aca5a5a8825df118fe18fed2a2a400b7fe1ad4250fd024ff024ef025af24df1d24cf258f0024bf001ca0259f118fe18fed00300e80eca2e30e21e18fe00ac4e099acac5e36bfe18fe18fe3005efe001024dfd0022a256f10e0256f0dd0e03e1254f82e0255f2111e0253f8001e2b24ffd253f186fd72fe0d24ff003030252f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1597 [0x8501b3217b850cc4317b85042a317e4db8504317b8581d04317b85079316b850479317b85010d4317dab8504317b8504c8327b8504c9317b850498217f4d5043217b804b9216b868043229708b80431297b838043129708b83a04317b83a380431708b8a904317b8a93804317b8518d0439a7cadb8504217085fdd04317eab850316f4db85d80317b8503ed3166b8503ed317b8504a3e317b85d8079317b85d80c9317eab8503217f4d5d803217ea50384e16f0d501b3217608f0d50317f0d50793217f0d50c932170807d50431765b2d071665009e3217085b2d047176085b2d03175b2d07932175b2d04872175b2d0c93217bad503216ecd5d50431708d5d504317d5d53804317286085d831728b85f84317286b85031765d8049317b850449317880402d321788a5d043217886043e9178830d043217886044b327afe6043217881af8432178860462d32788604a0d217ade6043217880094731788590943217a8d604321720e0432166fc04731720e6043217fc099432178afc043217fcf80432171afc043217fc0094321759fc0432178804f2d21688390093217396fc03217882b04321788e80184217886018716880091832176fc01832178819047217881960321788046b3217195fe043217880414d32178808043ac1788e80804317880809943178808f80431788608f8431788608094317fc08043166fc0804317,0xe8d5380431708f0e504217f0e53804217b850374d16b1db8504317cceb8504317b85043973f17beeb8504317b8568046a37b8501b316b856801b317572fb8504317b85091d43171feb8504317d1db8504317772fb8504317b85043873f17b8504c836b85049816f4db8504317b804b915b868043296cadb850416cadb8518d0417b8518d046be17b8518d08bd31797db85043170ddb856804370ddb8518d0437b8539d04317b8192f50431730db8504317b85cd2f04317b852b04317b85f8448317b811e504317b8552e04317b8f80431297b83af804317b8a9f804317b8504c9d31785eb850431759b8507931759b85f8431759b837d04317a4db8504317b850374d2178bb8504317e8b8504317b8582d04317b85680439a75bb8504317b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 619 418 [0xe12e7acb87afe3c3c13a1283fdd0e3a13a10280f13a7a060606baba66331d3a110e3a02e7a19cf90de1282f11e65e15e617ff15cfba1dfe11d2e3cd1d111e8bcb80e327ff37a03027ef06dd113a1ba3a0106090667a7a8b8b65ffe006300baba617ff0627af06027df90d67afe7afe7a0eba600ba3a00dd0660060d06699256f99cbfe9907a7a099bfe0090dbfe0aefe1e11e62e1279f15cfbaba278f1e17e6ba0e2ad0e15cfd3e9000e69902e6000e60551e90e3a0e0991203f33202f201fb6fe5ffe00e8b2233fc2e8b0a0a0277f06d020afcfc274f0a276f0d01e6d0274f06d0901c0eba50144271fca2b2b0ca33263f2b0e0ca88488ca881e0273f5a5aca88272f0e09ffe01b1bd0e00e2c0e326df881e18fe2e326ff3003881e00e3ca06fe06fe26cf02ca1d02a2226bf261f5a1e03e7a0026af025cf0d1e226ef01e1ab7fe9ffe0e62e4b26ffd1a255fd8826ef0e2bd82b2b1e0272fe8254f72fe2aba26cf1b26bf1e272fed0e2dd0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1627 [0x9821770d5a8042175a804c8727a9a804c83275a8018c9217195a81848217baa8018482175a80184c8275a8681848217526d01848217d62f50432175fa04c83275fa0184821766e5043217e828548321750d9486a21750d948721750d9c9321791e0d94832171c0d9483217b4d2804c832728c3d049821750452d98217504d9c8327a90d9483217e8f1d4483217f1d04c87327d4df1d04c8327f1d040adc83276cdf1d04c8327f1d0455dc8327f1d018487217f1d018c9321761e04c832661e04982165d8043bc175d8033e32175dd2f0432175d8002d321765035ad1665d804b3276505f2f321765d8062d32765d80a0d2176562e03217595d80932171a5ad8032175ad800932175d80d3d321765b5d80317c4d5d8032175d8076d32179fd5d801b2175d80dc1b217e0e501b3217e8085d843170850435ad176085ad80317085d868439a76085d8683175d803ad3217d80cc43229765d80a3e3175d802ad3217d8d5d803217d8d50432176da5d80317b6e503216ea528d43217f4dea543217ea54c8326ea5498216ea5039a217ea506a3217ea5073217ea0321296ea3a03216ea5fd2f03217e72fea503217ea528d03217f4dea503217ea5ed2f03217d0eea5032175d828d032175d80c81b32765d80c832765d80c931765d80982175d8384c83276ea503217ea53843217eaa903216528d043217d6de8d50431708e8d504317,0xe0d9b503269b50c932179b50982169be7e04832179b5018c83279b50189821719504872171950c9321788d1954832171906d0483217ba018487217ba018c8483271aba0183217ba018c93217ba01898482174aba04832179bba048321719ba048321701848320b640d018321640d01848321770d50184217e851844821750184c87271a501847171aa90183217a9018c932175018498c827650184871765018c832765018c93174a504c83274a504c93179b504c83279b504982179ba9048321719504c8327195049821719a9048321756804989a275680455d9827680498229627e680498217a9680498217680e03f49821756804986a27680498322973a68049821756803b49827568018486a275b504c93175b504982173943d5048217b4d3804c8327c3d380498217581d04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 646 382 [0xad2e0a512e3a2bbf0ad25afd0a0a2b8fd1dd4a79fed4d2aef00a00d02b2f2b2b0fd2adf2a5f3c4a2a0f2acfd2abf4a0d02aff2aafc4fe02aef2a9f29ff4add02a8f2a4f1d2a7f4a79fe2a6f2a3f0110d1ddd1e0d11d0e0d0e10292f00d0110d11d1e0291fd11d0d79fe79fe1d0d79fe114a29bf1ad2b2b0559afed7efeb8fe5a5ad88fe5a14fe14fe1e87fe125f125f9aa4bb8fed33bfe605a0a0ad5a35a19ddfe0d31fe31fe90d1a1f0062e79fe1190e0600997aa0e9d9d9d9acaaaa3e09feaaaa9919d1d0e09fe999a104060050a0a00dd5d48fe48fe0e9028ff3afed028ef32fe0add4a1e8f4a13ac8fe09efe06910e11af328cf5a1991aaaa90a2bd0199184f11aaaa3e3cb58b50e1a220e1a33e1a208f1e030065055028bf9d25285f6284f28afd1c1fe5ffe2207f052a2a2d2a27cfd27bf2927af919ef500e63a110e3a02e7a06116206f1e1d66991e1d00606205f7283f1e506113e019df]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1645 [0xd4d504c931723da904c826504743f98217fde50498217504bed982178adc3d04216c3d0461d216b1d504982178b50498217e85498216e850498217d4d50498c827504980adc827b4d0498c8260498c81be2627e0498c826a90498c82650498c89a27d4d504982170498c82296504980ad217e0d50461d982750461d98c827c3d0498c826c3d0498c9217c3d0461d482177ad5049821770d50498217e8549848217e0d5049872750498c87276cd50498c82750455d98c8273a0498c826b4d0498c83270498c81be327a90498c832750498c86a270498c832297e0d50461d32750461dc8327503b498c827b0d504c9317b0d5049821750ed4483217ffd504c8327ffd50498217c1d5049821770d65043176504c8737b4d604c83272cd650982176c3d049821750460d9821750994c8327d8d5f8432175f804c83275f80498217b4d390c848327390c932129750c0c93217a4d5018482177ad501848217b1d5018482178b50184821750184875d21770d501821670d501848217e851848216e8518487217e8501848217518487e9217e0d5018487275018c848727501855dc84827b4d018c8483275018c8486a271a50186a2171a50187161a0183212971a01d01832175018c96a217501861dc9217e0d5018c93275018c9c8327501898c9217501855d48217501861d482174a5018487174a5018c93179b50486a2179b50487217,0x2804d932a4e750d91b3217504d949717acd50449317650d94931750d9793217c82f5043217eb680432297eb60850317d6e5043217eb50bb3217504c3e39a1753804c3e3177cd08504317ebea50321728b6e503217504d9bed217e8281c43217281c43e92172861c07317286081c0317281c0bb3217ea1c0321628ea1c032171c0449731761c0493161c380449317f91c049321781e0449321759081c0431759f91c0321781e04d9216504483bc178b044832297504ded321705e504321794d5448321770da904321770dd7d043217e8448321297e8d7d4483217e8a94483217e0d70d504327e0de85448327504dcc826e854c84832704c84854e3277ad504c8327e81a5473171a047312971aa904731704a0d21296e92f04a0d21628e04a0d216a904a0d2163a04a0d216d4d504c9c837b4d04c9c8327]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 701 492 [0x3028df550ad2a032a71fe71fedd122f4fd0510cb5ffe00633662f1f02f3fd2a3032b2bba2f0f2eff11002effd60d2a330e2a4a4a2a3e50dd4a090d81e00e4a9acbcb2e4f2d0f4c9ad2d47ad2cff2eaf455d7c602cef128f0e90432cdf29efd002cbfd00d7ad2caf7a2c9f329df1adf2c7f128f0a0a2dcf2c6f5544a4aaa55cdfe2c5f42d9f184fca12c4f2c3f31fe0e91a0fe211f5ec2fe1e7cd1e7a997c7c1e33e7c1e37c7c1e37c7c3e3109918fe18fe5e3c7c7a0e7c6067c7ceafe0e7c1e80e7c0e30a0e87c7c3e3d57a0e7c632e7a3afe80a0aaa0e925efaa247f0eaa992e0f92dff4a4a0e9d0a0e4a9dd0e4a5aa959ac99d9d4a4a99062dcf77ccdfe72ddf0a2ddf0aaaaad99b4feaa0a0a37cd0a0a2b20af9a9a0e902b2b0e3afe2dcfcdfe3afe7a32d725d5a990eaa99d0a2e4adaaca19d12d4fd9d10aaaa919d1d17c120ffaa95a5a0ffe99199029bf20efb8fe20df1a6f15a5aca8388d886911c1c04dd9a9a2c3f32fe4c9ad3ddd2bff1a0a0e1ad2b02e1a52c7f1a0a0ad2b3afe3afe2c6f2c5f187f187f2bef9afe25cfdd28cfd2b3f3afe0a33a0fe0a0a33afe0a0ad2bcfd0a1ad2c3f4dd9ad0e0ab7fedd2b2f0e0a0e00a14fe2e0a6e87fe9a0e0a187f0a40a0a9a0a1a2bbf3afed3bfe2b0f0a2aff32fe32fe3a2bcf0a2bbfdd]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1604 [0xd3d32172865b50317285067d321728f72f503217e4e08504317286085f8317286085a0317280cc43229728656c031728601e5031728082f50321728091d4322975a80486d2172865a80717286da5031728c5d5072172850a2e321728bad5032172850bb731728ea032129728ea3a0321728f4d503217eaf7d0321628eaf7d0321728eaa9032178cd085043172850ed43217ea5052d321753804f9e317a7dea50321728e0e50321713d504932178b504493175044975d317e85449316e854497317e850449317544973e91722d54493217b0d5044931750460d493175099449317501844971765018493174a50449317582d0449317568044939a792d5049321768044932297e4d50449317581d044931700d504493175010d4493175a804497175fa044931750bb449317e82854493172850bb4931728528d03217ea504932178cd5044931713d59503217595b5043175992d5032175968043229759da5043170850456d3175056d79321759085f84317590837d043175901e50431759ea50321728d8d50321750449c9d31750456d4931728085f8431728f95f832175f80449317b1d504d92178b504d9217e8504d9217650d971656804d96a276804d93229708504d9717acd0850431760850d9317d1d504d921750bbd9321704d932a4e6e82854d9217289ad043229728650d9717286508ed31750d90fd3217ea50d93217,0x47c321583f7047c3210ce7182f503216d1dd5d504317f95043bc17f950abd3217e62f5043217e8f9501821719f950721719bad50321704ed4b92550bb187161950bb32175092ebb182175b50bb43175a80bb182170bb4b92160bb50d3216285033fd217288fe503217285043bc178b2804322979fe504321794d285432175043273f217e8284321297e828a943217e828f7d43217e8285e2e3217e828502d3217e822d5432172843e92129728a943e921728f7d43e9217a904386d217f7d04386d217e82865731728653e916286573e91728650386d1728650997172865f87317286b85f831728650973176562e093217285f80932172865a07317285a0093217286543e9176504386d172850947317e8285184217286501871713d285680327285]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 760 319 [0x1e3aa1e3aa00e606d7a0a3afe028ff31cf276f02e603ee11e91e63e11e41e031cf00a0a1e8bd000a0a2e62e17e67e92e03e14e902fcf9a9a4cdd2305febeb406304f006d303f018af302f1a9f02fff0c3fe0dd312f30dfd04fe30ffddd220f32e1c263fd1c1c189f189fd1c30efd1e32f3fd21ff31c2b2a0e8189f21ef1c1c21df1cd2a0e828bf0d1acf2b218f301f3afe3afe2a0623fe23fe202d1ebadd20e3ba134f0dd950a3e8276f06217f3dd1602f2f010e6004fe0e0600611d2a2a5d2ac3fe301f262fdc3fec3fed1abfc3fe8216f5c1fe215f0500a5d2a32a0e0d2a2a10c3fec3fe01aaf2f7fc3fe2f1fd2f0f2eff00dd10099062eef05d57a228ef05221e3fc337a7a220e31a0a0a37a1d1d19a2200a020e300e80e20fe5e85e032e028df2f7f28efdd7a2a37a0a81c360]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 1626 [0x321732d80d0432176091d43229750ef2f432176ccd504317782f50432170fe50432175b5010d4317010d4b9216010d50d43217e2d010d4216ccd5010d431772d04b921672de2d04216a9073e3216a2d5f80431759a2d504317a2d538043177aa2d50314ce7b8da2d504317a2d32d504317544d02fd3217a2d5091d4317a2d5010d43172cdb8d503217680412d322975a804721d2715d5a80431750c2d471650c2d472170c2d4321297a90c2d43217650c2d471780d0c2d432175a0c2d432175a8184d0dcb275a80184d0d27195a84cb217baa804cb217a8018420b65a80468d2175a804a3d2175b5a8047175a80181b217e8085a84717085a8099417085edd043176085a8018174a085a80417085a86847175a8042a7175a801879217d1d50994217292f50432176d1d5018217572e0184217504f2f432176b0e504317b0e53804317b0dda5043176da5099417da5f8043176da5a043176da80d04317da501849a176da5018166da5018417da538018417da50479317da04b9216da050d432176da0431297da680432297da3804312976daa904317daa938043175b5fa04317fa680432297085fa01841708fa043129708a9fa0431708504fed317e8085fa431732d5a8042176544da80217a2d5a80416a2d5a804217a944da80216c62f50432175047c3bbe17047cb92160414e3216050d7c321677d047c3229768047c32297,0x59c0d37d0321737d380449317ede5047b2171de5047b217d92f047b2169dd047b2165047b34e2179dd047b7921750c07932175018796a21750187b7921795e50793217195079321701d018793217ba018793217568047b2170479b92160479b9321704e53f3216047b21296050d793216018793212973a047b21641e047b21641e018793217db2f04793217c1e047b216c1e018793217a9047b216a9018793217e2d047932179dd38047b2175a8e0793217ec50793217581d047b2175b50479317085047b16085047b31739085079317085018793175fa01879217551d02ad3217f6d503216f6d551d03217f6d5043217682f53804217b8551d079317fcd50793217588e07932173cb853843177a15d5043172cd32d50321732d503214ce732d0432129732da904321732d5a04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 798 467 [0xd07a7c7c980bfe53532e97c7c1e33e7c33ff0e8d7c3e390d224f341f9a034cfdd00343fd0d4ad340f99391e5a2e96699346f30e94ad4a4a7e93003634a345f344f00e9346f391e5a1e91e7cd3e7a3e91e5a0e4a344f4a4a3e9d0d1e97c7c3e31e97c7c1e36635a5a0e90e7c1e301e97c7c1e30343f03d0333ffdd30340f39d267f99d91b0f559223f0187f27af266f99222f91aff221f274fdd0080d0d0e0d00ddd9067b00e8601e7b4e84a4a05e9caca1e3992e030e94433e7b5e30e933ca88331e91e3d1e3906993fb8063335f633d7a0688d1d90a0a31e0a330e7ad7ad23201aef37a7a2320e0a330f0d032ff8fbfb881e0292f0e0dfb884e3aa3300dd00a57fefc57fe57fe2d0a0a006060e8008850e8eb8081eeb148f8ebeb87dfe936b6b3332af8d86b327f8326f1e6b4e84a4a660e05fe329f84a0ddebd0dd0eb880e0d05fe05fe90dcbcb0906fbfb001efb003efb09fe09fe141134a222e3aa5e3323f320f1e64a300e4aaa3e3322f31ff14a4a6e3321f31ef00d1d9dd1d9d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 1631 [0x317b0d085680437085f868431743d08504717692d085031708504dc217608501b31750404e216b0d0850cc43776e08504717680e0850317085067d43170850476d3170850404e217608503ad317656c018166c680432297e80856c47170856c09941760856c018174a0856c04176c0cc4322976085a90d031708482f504217608ecd5031708532e04717608532e0317590d03ad321790d0cc43229713d502a3217e8542a7317542a73e917042a731297a92f042a7317a9042a7317504b9d2a717501842a71792d502a321768042a322972bd042a731708504b9d717bfd6085031760850b9d3176085f82a3176085a02a3176b8502a31759082bd043176082bd02a31780e502a32170cc42a3229756c042a717656c02a3176590d02a31758e2f043217538043bc1715d53804317d6d50466d3175380466d3174ee504321754d2f0432174c53804317b5d3804322973fe5043217ec04321297eca9043217ec5046b317ec0b2f043217ec4c2f043217ec01d043217538046b317ecba043217ba0424d3217380184320b753804dc217504f3e21653804f3e217d6d08504317ec0850431708504b3e317085042ad31700d04b921600de2d0421600d5b5043170850483e317dcd380432297e8da5384317ecc0d5032175946e5032175956e50321759f6d50321759c0d5049317538046ae32752b384321759c0d5f832175f838449317,0x8a085044b378a0850431cd78a0850994178a08503ac170852b43160852b043178a0852b43178a08593d43178a0827d0431739085044b3739085099417390852b431760850c031788d0850c431739608e1d03178a08e1d04317608e6e50317084c5043178b085018417085018475d17b3d0850187170850187ac170850184ac17e8085184717e80850184170851847e91760850186a178a6085018176085f818317608509183176085a018317b5d080432297f5e08504317504c23f321708598e043174a080bd04317396085018178a0850184171908504717196085031708ba0184717608ba0183174a08ba04317080184320b7c6d50184717c6dba0432175049c716049c32129717e049c3217f7e049c3217a9049c3217501849c71701d049c3217ba049c3217085049c717608509c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 848 340 [0x38ef38bf387f386f72fe179fcb38af18bfd389f05ffef1fe26afd5ffe5ffeddefe0e5ddd385fdd5ffedd037af383f72fe0f1fe382fd55ffe0dd905ffed0e29a1a1a0a02afe2b2ba0fe372f0ad82b2b0a371f2237dfd2d0ba1bdd23d410fc00d2d00a22fe22fe88282f0fe10bf02b2feffe367f90fed9fe33d375f0290ddd2302abf00373f366f0effe00afcdd63fe7c7c368f000a14fedd0a0a269f36ff36df36cf36af1b1fdd1d411d60d0d6d05a00a369f367fd0dd0d9d22fe22fe0a282d40e20363fd0e210e82e7a40e2001362fd0e227cf31e7a148f37add229f320afc27cfd27bf228f227fd06d0d1a7f0a0a2a0a0a2ad1d202a2214fe14fe0a223ba201c1c90d2d0a33061e03cb341f0ddd11005a006600354f0353f093352fd033349f0dd055351f882e7a351f00d0e95e7b5e34e9ca0e83e0dcb33ef33ef34ff9cb5ffe5ffe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 1624 [0x60de504dc217504dccb2176501b7317650dc21650991b32175f801b32175069dc21650c01b321750181b7217c4d50183217501876d32175018dc1b2174a501b321719501b3217c4d68043229756804eed217680476d32297504dca3d21765680dc217568069dc2173c5681b32175b50476d3175b504dc21765b501b3170850433fd17b72f50432170850437be1708504abd31708542d0431708c0e5043170850439be1794d08504317085043bc1794d08547317085044b7370852b47317a6e50473170852ed0431708043ac12970837e043ac170838e043ac1708a9043ac170859e2f0431722d08547317e8085a1d4317e8080431297e808a9043170850402d317e8c72f5043178a08543e917085099d4717085043abe17085069e43170850ed04317c8d08504717a5e08504317504aed731713d6085031760850374d1797d0850431708504c33f31708539d043170815d504317608539d431708509946a1730d085043170809d099431708504f23f3176085044b3760852b43170805d5043175f804833f317085f8460d31733d085f8431708509460d31733d085094317085099943178a085094317608e5d04317085a09943178a085a04317085af8043176085af843176085a09431759085a0431708b85a0431739608509917396085f831739608509317396085a0317b5e08504317504043f3217a82f5043217085044b36,0x65004d7317582d0493e3175680433fd2704368d229613d656803276504368d1756809946a27504353f321768099432297f86804322976c6e50421750d3d47317680d3d4322973c56846a3273c684322963c56840ae3273c680432297568420d6a32768420d322966804fbd322973950d3d32173956820d32178a6804322975019e432174c56804317a4d56801842765680186a27656801871750d3d1832174a68043229719680432297504a3d7217504153f3217650a3d321704a3d322962dd568043273cca56843276547d6803271dd5680432765b50460d375b509943175b5f8043173965b503178a5b5043175b5018471765b50183174a5b504317cde50432175b504eed21743d50c0421792d5f803217692d5b503175b5067d431768067d432297c4d5047317504eed21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 911 358 [0x32a2a1092e08fe408fed3c8f0e08fe432ef08fed2b144a4a0d1dd364f1887a3b6f1bddd13c3c13a11d2e3cd139cf113ad9a101911d3c3c3e9d3e3c0e9ac11dd113c3cddcaca3b8f1d063acf003a7f3c060e203b1fd4b4b63a6f3b6fddd1dd1e13b1f3b0f00d53adf02e3cd11d1d439ff11d1e3c32df1193a9252442203a6f2304336d40200ddd13a6f5a032e7ad53534aaa44a335a5a33363f880eeb1e515330e7ad3a6f1ad00440ddd13a2f4d34add5a5a4d4a339bf5d84ad37a0d039bfd2440605cbcbdd1ad2805fe1a231f4230f22ff00dd29221b2f22ef0ccfec3fecefe0e162febcb380f5ffe9cfe22cf1ad2202a2cbcb2a01e2015ba0392f37ff1b9f38efcb393f391f72fe337ef1b8f389f5ffe390fd22bf5ffeba0e1b38ffdffe37dfc6fed5ffe37cf8a392f0ddd05ba1b038ffbabad1b21ecb37afcbcb0e72fe1b4f55]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 := dS 1570 [0x32175009184717a9009183217b5d04b925504923f32174a504bae327ecac2f043217c6d0bd043217ec0bd04321739500918217501844b2652b0184217c4e19543217195432283f17e81954721719547e9217196507161965f8321719650932171965a0321731d503216631d5032171931d503217196504717195f843217195094321731d504321719520d32161950b53f32179cd1904322975046b39a1765046b317046b321297a9046b3217195046b717196506b3174bd046b3217ec4bd0432171906d04721719606d03217190432b6d606d046b3217ec06d043217e819518421719650187171950918321731d50183217194a504717501846b717650186b3174a5046b31701d046b3217c4e54cb32176504d0d327650414d31750713f432175f84cb3217e85184cb21750184d0d7275018498d0d2765018cb71765018d0d3276501814d3174a504d0d3274a50414d31719504d0d327e8ba01842176ba018716ba00918321719d0183216619d01832174aba0471619ba047217196ba03217ba046b321719fb2f043217ba04cb7217ba04d0d326ba04d0dcb327ba0414d3217ba0498cb2176ba0cb32176dd04cb32170184720b66018320b64a04320b61904320b604cb320b6504133f3217b82f5043217ca4c504317501844be2176ca50187175049ed7217504a23f32176509ed32172fe5043217504b43f2161dd582d04317,0xd4e4c5043176ad4c5043174c504315ce74c50439a1788d4c5043174c504378d1739e1d0093217e1d044b326e1d2b043217e1d093d43217e1d041fd32650184bc1650184bc217501833e2168b01842296542d018421794d501842175082e187217e8018421297e8a90184217e801d0184217e85018e2e217501802d216e8501802d217501803e4217501802d721750184721d27e5e5047217b1d650182178b65018717e865018717650187e9176501860d71733d65018717650184b26650184b217652b0182176501873be1765f80187171a650187176501862d32765053e32175009186a21750091871665009187178a50091821759650187176509ae321765a0187166e5d0182161a5a01832175a00918]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 970 815 [0x357f1e600ee12e4040ff9040efd7c7cd0950e337af53532e7af1fe505040df40cfdd26efd408f0a0a407f405fd221a1a00223f5fd00a1a404f402f400fd8d8dd82b2b0a0ad1e1a0e2bdd2b2bdd2bd0db1fe3fdf003fbf0dddd1e2b60d1e0a01e61e060dd2e1b0fe0d41100a22efe3f2f83f1f0023f5f3f4f3f2f2b2bd83f3f3f1f2b2b110dd0e1881e02b4f2e13f0f223eff6e02b4f0e0dd00dd093e9f3afe0d3e2f3edf060a3ebfdddd2b3bfe3bfe8800afcfcd3e0f33dff004e0fe1908ffe08efe8efe3afe3def3e8f93ddf93dcf4b3e8f57fe3fc603dbf0e0ad3daf333d9f019001192b3f3def3d6f18cf0dd0e4b3e33e2f3dbf0e03d5f1e8b1e2b2b2f3e5f3e4f03e3fd2b3d4fadfe1e4bd5e8378f8083e1f00822d080e080e32b0f003d3f0e8b2e4b0e8effe0e83e2f3d2f66fe3e0f2b2bd83d1fd3dff2b2bdd003d0f1e023ddfeffe883dbf8d3cff173f3cd63fe63fe3daf1e3c330f1e3ccffe63fe0e13c3dcf13d8f3cef33d9f03cdfaad3ccf3d7fd1dd883cbf172f1dd0e14b0e83d5f83e32e8b3d3f88222e8222e3f0fe8d332adf03d2f3cff03e4bd885e4b2e090fe80883d1f3cbf2e0882b2b2abfd3e4bd0e85e0375f80802a8f1e11e02e81e4b0088373f8353f110dd0e1881e02a6f2e1d22353f6e02a6f0e0110d2e1cffe1d373f22d1e0aaaadd6e1880e032ff1e06011606203caf063caf00d0060e9882e7a0,0xd00d060066dd0dd6601e5383f5350e30e4a382f052e80e4add9a9a31df2d0f0e4c9a4c9af2fed2e52e4c0e48fe331e4bd1e7a381f4b7a2cff330e7a4422f4d2cdf9a50a1a1ad2caf444a29df052c8f2b04a3afe02e51a1a380f5271f1e4a3e7f3afe8efe5453e6f00e2b41ef2b2b41df0e2bd57a7a28b8b2c0640df2b2ba0fe1a00d4bdd0940cf602b0e0a1e4b6270fe70fe063337ff880eeb33855415f5584a37ef05566018df2b2b6408f08dfe1a0ba0a5a0a413fd41bf4b3041af06d5ad0d1a1a404f3ebf0e0a3edf2e0a9ffedd3e5f402f0407f1b0a412fd37dfd2a414f060ad881e2405f1e8b0e4b2e2b413f412f660037cf82e04a4a411f00d4a0d2bd83fbf0a3fdfd1bff1b1e175f9e637bf88]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 := dS 1623 [0x327628e04a0d21750460da0d2175f804a0d21780d04a0d216c1d50943217606bd43229797d50943217500999471730d50943217500944b327596543e917557d43216557d0943217557d04321765a043e91730d5a0432175a04f9d3217e5d09942165a044b3265a2b0432175a093d43217b85af804317e5df80432171a5a0473175a0462d3265a04a0d2165a00947317e5d00943217506943bc17b1d3c5432173c5436fd2173c04b9216b1d5420d3217c92f04f2d2165b2f04f2d2160420db921604c53f321604f2d21296050d20d32163a04f2d216a904f2d2166504f2d1639500999217395a009321739a90093217504e33f3217c7d504316c7d5043217c7d51ed0431751ed043183f1739c7d504317085044b3275044b378d6538044b327509944b26509944b2170852b4321752b04378d172b04321297a92b04321752b044b32752b04321cd752b099421722e2b0432175093d44b3275093d4321cd727d044b32627d2b04321727d093d4321758e2b04321750c042be21750c08bd321758d2f043217ffe50c03217672f50c4321750cee2f43217d82f5043217650c09921750c043bbe1750c043d73f1750c0d13f321750c0e13f3217b4e50c0432750c0432ebe750c0464e217d5e50c03217650c0378d1777d4c5043174c504313ce74c57d2f043176ce4c5043174c50431483f7982f4c5043174c52b043177cd4c504317,0xb0d50466d317b0d50424e31765c8e0321765d8e0321765043bc17a52f504321750813f43217650abd73176559d0731760e50473176043e912976a9043e917650f2e4317680d043e91765047321d7a5d650731797d50466d317650466d31715d539d04317b1d5099421730d0432129730da904321730d5046b31730d50163f321730dfa2f04321730d5c2f04321730d792f043217509946b31750994ebd32730d09d04321709d04f9d321730d650471730d80d0432176504ebd3272ee6044b32780d2b04321713d5f8032175f80374d217c1d5f8432175f8458d3217e8d5f804317c6e5f804217d5d5f80431797d5f8432175f84fae321730d5f8432175f84f9d32175f8044b3271a509947171ab85f843175f857d43217650462d7375de60462d3275099462d3275f80462d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 1069 428 [0xe02f2fe34fe34fe443f9a9a4c0e34fe32c2b2b323df41ff23cf0e2bdd2d0312f3330dfd2b2b0311f01ccf7a7a310fd2b41ef23bf2b2b23af0a0e812a2addd0e60e05a1e00e60e043ff9440f0091d3dc7fe2e05a01caff3fe988488ca394f2e0380e0350ae4fe5a043efd41bf238f1c8f45a5aca95a1c388233f88937c4e7ad7feddd9d7fe89fe89fe0e3fe1b415f55393f1c5fe2fe9273f4a4a237f0e5e1fe3330ef2b0e091d4a4a0e0392f2e833391f1e80e4a390f00413f5a04a5a5a0e4a7c7c1e3412f01b1b411f2424f5439f05fe0011d0fe13bff2a2a1e65e2a7e64348fed1e3fbfb3e30e7c1e30efb3e32e1442e92e6438f391e695e13bef10e962e91102e9438f391e11e91efbd2e7a0e966114e91e092e13bdf10e97e0fbfb5e30e00efb3e3fbfb0e31c1c002e7ab2fe001e538ff0cb436f1ecb72fed2cbdd72fe7e5cb3e1a55cb3338ef882e7a34a5ffe0d38df14038cf038bf179f538af18bf389f0388f05387f33386f1e80e4a385f0384f042cf5542bf550422103e71fe20e71fe429f55433f428f55427f55d2f4f178fcb1ad00d18ff0618ef065ffedddd06]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 := dS 477 [0x56d2f043217dce5043217a72f5043217872f5043217c5e5043bc17ece5043bc175043bcc73f175079e43bc175b8e043217a0e542d0431742d043229642d0473229794d5043bc176559d03217652ed0321752ed04378d170438be21604b9ac216b52f5032168b22d54321722d546b73178b5464d32177ce5464d732754aae64d73272cd5002d3217e85464d32176504321d2750694321d27a5d78043217a9047321d278a504321d27507ed4321750a1d4321d27952f504321722d543e921790e5432165fa04321d2790e504321755d2f04321715d5ec2f04317382f15d50431715d50473174fe504321750466d7317]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 706) (nx := stop_x_5) (dH stop_P 1097 135 [0xcb00426f34fecb9ad9a9a4c9a171f171f9a425fcb439f13af39af0444ef144dca4cad4422fcaca399f0e6bd6b44d1e1a030cf0e1a2e06fe2e306fe1a397f2e1a3e63e06fe2e306fe1a396f1a31a1a31e1a7a0e8b60244fc3fe7a0e8b68b243f42b3242f002b2b9d72bd06d241f408fe08fe914cefe0240f60449f701d7a7a032e7a23ff23efcbcb0e8b002a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6))) ++ ((stop_d_6_7 ++ (stop_d_6_8 ++ stop_d_6_9)) ++ ((stop_d_6_10 ++ stop_d_6_11) ++ (stop_d_6_12 ++ stop_d_6_13))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6))) (LevelN_append (LevelN_append stop_l_6_7 (LevelN_append stop_l_6_8 stop_l_6_9)) (LevelN_append (LevelN_append stop_l_6_10 stop_l_6_11) (LevelN_append stop_l_6_12 stop_l_6_13))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1994 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1629 [0x804321719580432175804cb32170858047317608580316608580431739085804321080858018432108586c04321708586c0432108085890d043210858042a32170858042a32108395838043210858380184321080858380431700d5804321700d5838043210858fa380432108c0d583804321085958380432108580479321758380479321085851d38043210867a580321767a5804321087a5806932177a5838043210858010d4321772d58043217580412d321758a8047217658a803217658a8043210858a8069321758a801842170858a8043210858a8380432108da5804321758fa0432177a58a80421758047c32176f95803217f958380432108580bb4321728580473210828658032172858069321728085804321082858380432108287a5804321082858a8043210828f95803217580449321759580432175804d93217285804d932108eb5804321728f1e0432175804487321085804c83265804c8483271a580432175804c9321795d5804321723d58044821758049821658049832175804984821758049848321086580483217580694832173958048321758018483217583804483210858a80448321082858048321717d04483217658d8032170858d8043210858d838043210858d80483217b85804316b8580432176fb032166fb043217fb0693216fb018421608fb043217fb3804321728fb043217fb04483217,0x7804c83267804c8483271a780432177804c932177804c9483210878049821678049848217678044832108783804483210828780483217287804483210853d04321653d0448321778d8047217678d8032170878d8043210878d838043210878d80483217b87804316b878043217f0d780421689047216689043217088904321789380432172889032162889043217890448321789d8032168908d04321789fad04321789079d4321758043ac217e85804321758043e92176580731665809932178a65803217658f8032171a6580321765800932175965803217658047317580994321765809943210858f8043217658f8043210858009432176580094321083c5806932175806920d32176580693163c58043217580420d321739658032178a58043217580184721765801832174a5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 400 3330 [0xaad2eaadc6eaa2e80eaa5e87e30031e0aaaad9fe03eaa38fe35e02eaadaa2e50e0aaaa2e58ffe000e504feaaaa1b0f0e4aaa99aad50e058ffe504aaa1aff4a05d2e5ad5a2e5d0e510fe10fe55d850efe5005a4a4a5a43fe55a5a0e5d523e5d2e4a2e1d12e52e0d050e5a0e050e050e11e042fe50e01e500e5005efe5efe005000e50e01e502e4a110d1ddd1e0d11d0e0d001b4f00d0e1c4fe1e01aef2e02d60fed1b5094fe9ad03d050a5fe1e51e04fe0ffe4a4a0ffe50ffe0ffe0e5d51e00e4a2e6ad6a3e5d055dd56a6a0e5d550e00e504fe11d4a4e30fe001acf2ebaaffeba00e23e050e17e004fe04fe01b0c0fed7efe204fe04fe50d88fe2a2a0eba0e04fed04fe04fe3e11a8fddfe2e0d04fe050e10004fe2e0de14e0d3e10e0de12e0affe1e0d7efebad1e01e11e0dba3e0dbabad0d112e04e13e01eba0e016fe0e2a1e01e26e10fe2e29bfe2e21e10fe9e2008081e20e0d2e10fed4ad4a8a81e10fe004e24e019bf00dbfe204a4a01e28a3e01e200d04a0e01e4ad4ad4a8a4a4a2e000ee23e05e25e02202ee05e1d03ee1aefe88197f0e0c4fe0dee02255fe55fed2d2255fed0e2adfe20e22fe228a8a2e2adfe0e55fe334a4a00e80032260fedadfe5e2d0e60fe334a4a03e28a8a03034a2e04a4e11edad224ad04a0e01e4a0013fe4a4a2e02e6ad6a4a4a22d2e0d04a6a6a4a0e0d04a4a0e04a4a0015e038fe3e4a,0xe30e84e052230e52e3dcdc55053e32e05004a0038fe1e3000efe0e1b08e1b4e054e11e0d9dfe990ba9dfe05000e1b2e02e13e01e1b0e004fe04fec9fe052e1b5e01e1fdd2ab4fe88032b2b576fe5debfe2a2a4a4a2a0e504fe04fe0e4a1e2ab3fe552e2a800502e4a2e2a5504fe04fe110e08e2a0e00e50e05d04fe04fe29efe9ba05c8febaba0e2a9900532e0d2fe111e0d04fe04fe2e11daf9dfe1e0991a9f0d0e2ad1e2a0e5003d3e53e2ad2a2ababad51e2a195f2e2a1ffe1ffe55d5d52a4a4a2a51e2a0e53000e5ba5d4a4a00e80e20fe5e85e032e0defe20fe20fe194f1e013fe35e04a4a0550defe1d4f51e050dfe0dfe0e01e0dfe1e52e300d330e599114a4ad0e4a1eda2e5d000e53e02e7fee6fe2b2b332b2b31c7f1bff50d04fe5a83fefbfe55dd5563fe63fefbfefbfecae3fe0e51c1f55fbfefbfe150e6a04fe551b7f04fefbfefbfec6fe10e6a15511e6ac5fe5e6ad6acaca3e6a2e5c7fefbfe55e4fe1c8f50e10e5b1fe0e56a110e504fe4a6a1b2f56a6a0e4a5d5a5a0e5b0fe04fe04fe5a4a4a5a99dca50e21e5d350e00e50e04fe28fe4a4a1e5a0e50035a5a1c5f2e5e0fe552e5a0e04fe0e5a51aaf1e5adafe2e5a990e84a1e0dca50e23e5dc0e30e04fe1cfe332e31fed31fe2e531fe31fe1e51e04fe0031fe31fe1b1f52e0dcdc2e04eaa2e81eaae2fe0e5b2fe2e31eaa04fe55dffe0004fe335507e,0xfed0efe20bf0e8a00efedaffed0efe1e2205f75fe75fe202f0efeebfe0efe1acf22dbfe28a8a0e31fcf0efe1faf000efe1e2dcbfe22ddd9efe0e8a09efe07efe0d502d106f0505ddd2aefe0cbf0cbf30b0fe0004fed088d82e304fe04fe4e6b3e3002e6b7e3dd27ffe04fe04fe0d7efe204fe04fe55d1e2a2e50031e52a2ababa04fe04fe2a4a4a2a01fe1e4a9efe2d9004fe04fe050505105f0331f4f0dd0197f0c2f0c2f221f7f7ffe9efeb5fe1e2adfe28a5e21e81f7f860fe37b7b0e35e7b4e30e60fe2e3d60fe307ffe360fe1e6f2b2b1f6f059efed5c8febaba91e5a2e50055d355a5a0e5d55b5fe500e5a51abf5a4a4a5a33fe1e4a60fedd051f1f97fe0d88fe55330efe0efe10fe10fe887b7b87e7b1eef1e801e80e09985d50e30550935d580e0337b7b0e03e7b4e87e02b333e7b4e855004fe04fe60fe802e7b0eeb2e8d80e304fe04fe7b7b2e33e7b3e304fe04fe2e31e15fe0e53e3551e32e004fe04fe15fe15fe0013fe330e1cfe001edf82e31eaf1e804fe222e81e6b1e06b6b3e388d881e9f880e10fe1e6b1e8f88222e8006b6b2e80e0810fe85d5ebeb3310fe81e7f205588035d5eb0e81e30e00e6b4e83e06b6b7e00e81e01b4f0e004fefb884e3dc33005efbdd27ffe04fe04fe2b301e6f05fe05fe2e6b33d8d8855fe88d1e6b0eeb2e6b4e85500e6b2e22fe80e3d3e6b4e32b2b6b6b5e38800f8fef8f,0x1e2ab3fe558005ba5d1e4a5e22e10feeefe3e31e033d01e1f1c7f0220222e35e022e6fe228f0e8a2e4b2e04e4b2e32e4b209f8033e1fe3d04fe34b4b19ef3e08a33e033550e00e4b4a4a0550eb0eba208fbabacafe551c2f1eba001a7f0eba330033cafe2eba55baba19dfba16fe4eba225f207f5501b1b0eba5504fec0fe1bd1e1b220f21af5e1b30031e1bbaba04fe1b1b52e04fe1b1b19cf1b94e1b224f01b1b0eba206f55ba559551e2a1e050e10e08e2a0e00e53e02e1d12e52e0d0511221f50e0551e5a1e0551e11e042fe500ee06e14e0221f3e10e000ee21e00e2d5d50e8a3e2a1e050e10e06e2a2e02e54e02e1d12e52e0d0511d52e0556e5a02e04fe1e11e019fe57e0205f0e2c1e00e855d4a4a1e2c03e50e0502e4a2e2c52e0cbfe5052c2c1e0dca53e2c2e3d04fe04fe5d334b0e8eefe83e30e8b2e8221e3203f8d331bff219f7e8b1efa1e4bd885e4b2e0202f8088218f213f0e119bf2e01e4b3e0882b2bb0fedebeb0e83e0201f80809cfe1106e15e10fe008804fe04fe1f9f0e08a8a0e80dd0881e01b8f0e104e1d221f9f6e01b8f3e00e30fed02e1d104fe04fe22d1e0dcdc04fed2e0880e004fe3e10019fe04fe5e03e255fe203fcbfed55fe1eaf2bd2b7ffe2255fe3e28a8a1fef0e55fe7ffe1e55fee6fe1fbf9e20efe75fe75fe1e9f3e29bfeae21fff1fdf75fe75fe1eef0efe8e2d75fe75feddd0e,0x220249fd01e210af10af9ffe0e226bf256f2e2d30033263fd0221e8a2224ef0d06eda2e66fed66fe1edad2a2ad1e66fe1e1253f2a2a2e0da0246f01edad2a2ad3e66fe0e06add110d1e1d2a2a4e025af2e104e1d22d2e025af006a6ad110d2e1d1dd22d2e0d0d00da25af1e0d1e100dad0e06e12e0d01e1dbabad05ee0da09ee03e2d22e0d2d2e17e0d249fd24ef2e20e00e224df0220e4cd01e1da4e1d22d1e01eda5e1d4e0245f0245f00e4cd4e4cd1dd22d2e0108f0d0eda246f4e1d4e11e0245f0d0e01e06fe3e03e06fe4e3212f5355306fe06fe3ffe3e30e2b21cf2b211f1e2bedfe1d3f05fe05fe2b2b35fe4e05fe07e2b002b2bd52b332e2b2e08fedca4e2b2e08fe241f2b22af2b2b504fe04fe02b2b330e2b04feecfe04fe1e08fed04fe1e08fe1e2b90e2b00ee21e10fe1edf31eef32bd2b33e210fe03ee2240f2e10fe001e10fe239f237f231fccfe0e8a1e4bd885e4b001e8210f810fe88dd84b4b1a1f1e88a82e4b0e010fe10fe8800236f230febeb3320ff0e2c88000e85522ff4a4ad2c52e2c01e8d5d5d1e4abad20efba20df3ebaaffebad2eba800855baba1a0f5eba225f235f522ef522ef1bbac0fe5d0efe5a5a4a4a5a5a0e5d5d2e4ad5a52e5a1c5f55d850e10fe551b5d1e4a1bd1e1b000efe2e1b800820cf1b0efe1b1b551b1bdcfe7e1b224fdd22efbad522cf5995d20bf2a2a4a4a2a1e5d0e4a,0xd0a1a1a2a9f0a40e0a2a6f0e0ad0e10e0a299f1e0a10a99294f0a4e6ad25ff6a1e5ad5a2e0a5a5a9925ef5a440a3e5a0ad0a0a000e0a2a0e0a0e5a0e60a0a5e5a0a0a2e1afe2a7f3d2a1f5a1afe1afe2a0e5a0e0a0e5a29bf28af5a5a92e5a25df5a5ad0a0a1afe2a5f02a4f229bf293f5a7eaad0e8d31eaa2a0f882e31eaa0a8829df2e0a298f0a07eaadc4eaa25cfbeaadaa0a0a88daaaa0ad00e0a298f3e0a00aaaaa292f0a0eaa4edcb7feaad2d2d0d2a61e5a2a2ad0a062dabd1b296f20ffe0ffe0ad0e0ad1e0a0ffe0ffe99291f0a61e0a2e00ffed1d0d1e6025af0ffe006be4cd6e67e4c0a5a5ad2e6291f1e61e6a07ee66a6a6d2e6ad6a0a0a5a5ad2e6d1e0ad0a61e0a66111e62e0baba0028ffba0e028efba0e028bf1eba285fba02eba27df0e3d2e39b4e8b258f5e01ebadba028dfba0e11eba281f1e02a004e60a0a01b01e6dd284f2280f0a257f0a0a2a0d283f227ffab2a0eba256f110d0e0ad0a0a1e027ef1e0d0a00a002e60e001ee17e02e6de11e0d2e0d284fbad1e03e12e0dba2e0dbabad03e64e14e027df0d1e0ba0e2a1e05e1d6e1d88d0e0d0cee12e0dce07e2002e227af1e22e31e2277f2e23dd3326df266f261f258f03e2255f1e22e30e2250f024cf01e2d202e20e0276f2265f01e8a4e23e022d25efd263f6e2d210bfd210bf10bf0e29ffe26cf257f22254f28a8a4e29ffe300300d25efddd,0x1e4d8e42a2f1a1a15e40a1a1a29ef5e41299f6a11e6acaca4e4260f6e6a0a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1673 [0x432162871d0432178804487321088804c83268804c848327881a0432178804c932178804c948321088895d0432178823d044821788049821688049832178804984821788049848321088860448321088839048321788018483217883804483210888a80448321088828048321788280448321080403d32160403d483217886d8032178808d8043210888d838043210888d8048321788b80431688b8043217604db32170184db2160804db32173804db32172804db32170448db32170ab47321760ab4321740e0ab43217b7d0432160d2e43216080ab43217380ab432177a0ab43217a80ab43217280ab432170ab4483217dfd0ab432170ab4eae32178a78047217b3d7804721778047ac217780a1d4721772d78047217e87804721778047e921778fa0472176780471678f8043217678f804321081a6780432108780094321767800943210859678043210841d043216641d0432173c78043217780420d32170878047166087804317087890d043210878042a32170878042a3210808783804317c0d783804321085978380432108780479321778380479321087851d380432108f978047217f978380432108780bb4321728780472172867803217286780432108287806932172808780432108287838043210828f97803217780449321728780449321085978043217592878043210873d0432162873d0432177804487217,0x88190432178804cb32178808047317886080431788390804321088808018432108886c04321788086c0432108880890d043210888042a32178808042a3210888393804321088838018432108880838043178800d0432178800d38043210888fa38043210888c0d3804321088859380432108880479321788380479321088851d3804321088867a0432108887a38043210888010d432178872d043217880412d321788a8047217886a8043210888a801842178808a8043210888a838043210888da04321788fa043217887aa80421788047c321788f9380432108880bb432178828047321088828603217882860432108882806932178828080432108882838043210888287a04321088828a804321088828f90321788044932178828044932108885904321788592804321088804d93217882804d93210888eb04321788eb28043210871d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 689 2808 [0x2e9f2acf0a2e6f2e4f0aae22afe2afe2cbf28df1e8a276f1e20e32e8f2e3f01e22afe2afe22ddda0fe2d0a0fe0284f0dd284f2d0a275f0a0a2e2ad2a14fe5e2a1e14fe2a2a0a0a2a2ababa0a0a2a2a4a4a6d3e2a274f273f0e2ada0fe2dd2272f00a0a1e20a0aa0fecdfe3e8a9ffe3e22e1f05aa0fed2c1f2c5f0ebad9e5a2e0bfed3d5a5a0bfe0bfe2c1f2acdfe5a00e5a2bdf28cf5a5a996d3e5a26ff5aabdd02c1f2d9fd20d283fdab2a2a1b1b1e00a0a02cafbe8b2d7f1b00e25e35b2e05a1e1bd1b1e02e17e00a0a2c9f00a1e1b6e62a2a002d4f2a2cff2a2a2ccf2add02caf29cf03e2a26df266f4e2a2c7f2a2c4f2e2a31a1a35b29cf001e2a2bbf62b8f01e2ad2a3bfe2cbf0e2a4a4a00d0a0ad2a2ad6d222c3f0e2a88000e2a2b7f00a1e2ad00265f2a2bcfd062c6f2260a5e2a00a0a0e3a4e2a0e0d2e066dd26cf0a0a2a0fe22bafba02bdf26bf2c5fbaba1e2a2b9f110d1e3ad0a0a5e06289f0d3e2ad2a2efe2e2a2bef1e2efed2a0a1e2ad2a2ababa2a2a1ffe2e2a264f2add0a026af2a2bef2a2a2b6f1e2ad0e2a4a4a263f3e2a2bef1e0afe5adbad0e2a0e6d0269fd2a2a2b5fdd062be4cd6e65e4cd2a2ad5e6dada07ee6dada6dd0e6b8fe110e6da0e62edad2a2ad2e6b8fe2e05a5a002e5a2b0f42aff2acf5a0a2e5a3d1ad1a2a7f32a4f2a3f5a29cf9b0a0add0e029cf028bf3e5a297f295f3e5a261f5a,0x100322f0e100dad3e0d001e1d006e131cf2e1d22d6e031cf001e11ecad22d1e05e10031cf7e1d000e2c4e32f5f8830df2c2c3e3d432e2c002e3d3d30e2c8a8a0e31e1a30bf1a4e32f4f1a1a39e8bfa1a1a0e23e3d0d2e01e1a0e0226e1a30af1a6e32f3f1a31a1a331a1e06fe10df31e06fe3e30e4b3e32e8bbbbb2e32f2f8312f33d0dd0dae8b0e7b2e30a88311f337b7b2e32e7babab4e31a2e31e1a309f1a1ad2f1f1a2f0f0e1ad1a1a2d6f2b2f3e05fe27cf2e05fe0e25fe222e1a01ad332e2b2e08fed1a1a0e24fe226e1a308f1ad1a1a0d1a2eff1a0a1a1a330e1a30cf2d5f2b1f1e08fe10cf1a5e08fe27bf2b0e6b2e32eef1e8d1e6bbcbc4e31a1a6b6b7e36e233d0d331e23dd332d4f2cff2a3f28ff07e227afde202ebb0e2305f2acf303f2fff2fef2fdf2e22fbf222eba2edfbaba2bcf29ff1eba00287f1ebad3d1e11fe330eba2a2c0fbaba16fe16fe279f2ebad2ecf2d3f02d00eba302f2c0f0aba2fafd5ad0a5a2f9fd22a1fd02a2a62a1e1bd1b0e0a5e1b1e0a1e1bbaba0a1b1b2cef2e0a1b1b99278f2e1bd00eba2ebf2d2f1bba0a2fcf1b2f8fd2a2c0fd2a2f7f2c6f5a5a60ade2de65e22e62d1f1e62209ee61e2d262e20e62eaf22d0f61e8a6e23e622dddd0e05e2a004e3a8e2abe06e5a440a1e5a2e0d0a0a000e0a06e5a3e0a0e02e67e07e2dddd1e20addd0a2eef0a2ccf0a28ef7e2277fae2d2ebc,0xfe036df00eacd1eacdd2e099342f0ffeac0ffe0ffed1d0d1e0365f0322f0ffe0ffed0e6a3e18fe5a5ad9ecad6ecad5a5a2e0ca6e6aac5a5adac00d1eca0365f6a02e6acacaacac5a5adacd0acacddac1e07fed344f0e0ddacd001eac0ac00363fba0e10e20e02a0e0acac01b13e0dd35df2acac2a0d35cf2a2a0eba0eacdacac3e0dac030fe110e0acacde11e05e15e0d35dfbad105ee01e15e0dbabad1e17e0ba0e2a1ae020e06e20e0356f00fcfe1e0355f234ff01e200d0d2e0cacad1e00e8d348fd34df1e19e0d6e03e17e06e1354f88352f4e0343f3e00e20e22fe22e22fed222fed22fe338f0e2351f2e2351f4e22fe33348fd02e21e10efd10ef334f351f5e2d0e64fe33003334dfd0223e1d4e0342f01edad22dd0d2e0cacad3e0342f008e6a44dd22d2e0d0d2e0cacad00d1e0342f1e0d002003e20e18fe1e25e0220033df7e033cf2033dd3002e2000e1000e233bf232cf2e13e02e2d327fd32af22001e12e20e00e233af2321f2e17e00e54fe31ef54fe31ff6e9c2e0dce01e9c339f88335f330f6e09c9c04ee01e15e0de14e06e1338f88334f9e00e2d22d0e2d2dd2e2333f2e2333f30033327fd0031efd0e54fe1e2dd22333f5e2d3003332afd0031ffd0e54fe1e9ad5e0331e0cd220e31e0d335e039a9a009a9a2e30e01edbd220e37e011d0e0113e0322f2e1d22d2e0322f6a6ad002e1cacadd22d2e0d0d1,0x3d2a5a1e2ad2a2ababa1e2a34ef2e2a32bf2adac2a2a3abf2a2a39afd3e2a3abf30035adbad2a2a34df2a32af2e2acad2a2ad2add2a2a399f0d00e80e20fe5e85e032e0f0fe6634cf1e0ca36e030f0fe34bf34af00398f81e090fe0e0dfe1e82e30e66e0ca1e3090fed0e0397f0d0eda3e18fe2a2ad1e1d2a2a2e01edad2a2add00d0da372f0becad2eca02ecadd0d375f0e134afd3edad2a2add00d372f375f2e024cefe1a1a331a1a3382fdac5a371f09e438bf1a1a15e4ac1a1a37bf5e41effe6a11e6a2e42eca6e6aac1a1a393fac44acac390f38cfac0e1386f381faceffe1eac1ac349f6a07fe07fe3e6a99328f6a5ad385f380facac44ac3e5aacd3ac0e0acac2a0eac99348f5a327f2e5acaac3e5aacac300338af5a384f37ff2a0e5a0eac0e5a378f361f99347f2e5a326f5a5adacac392f38ff2378f36cf5a4430e23e8aa1e30e66e0ca0e32e31fe44acac1a1adac01eac1e0aaaa0e06636bfac7e04eaa2e81eaa389f882e31eaaac8837af00ac33373faa04eaad2eaa325f9eaa2e80eaa1e89e30031e066346f03eaaca35e02eaadaaacac88d0e0ac373fd37ef1eac0ac9936afac3eaadaa324faaaad30e0383f37ef90fe0345faa369f0344f02d2d0d2a5a5a2a2adac36ff0e5ad5efeddd0e0d5e090fe0e090fe60e0367f0e0110d1ddd1e0d00d00f1fe00d0e1343f1e0366f0e02d64fed1b36ef29a443d090,0xcffe035df022355f233bf3e2dd2d385f02d03032dddd230380f00acd0354f338f282e3acac4e6b3e3001e6b6e3d2d0feacac0d35df2acac2a2ad5e2a30032a2aacac2a2ababaacac2a2a353f2acad3e2a337f2acffe2d0acacd203d1f03032d0333d0f0dd0352f334f0e23d7fd0fecffe3cdf6e2351f2333f0e2883d7f864fe34e7b4e30e64fe7b7b6e3d64fe30d0fe364fe3c2f1a1a3d6f05acffed3aef3b1f0ebad5e5a300d0d3d5a5add3aef2a3cdf5a00e5a3aaf362f99350f5acad3e5a332f5a64fedd03aef3cbfd20d35cf2a2a3303c7f33c8fd0e8d1a331e7b4e83c8f80acac64fe800e7b1eeb32ff2e833acac2e7b3e30eac96e31e15fed222e315fe15fed1e32e0acac1e7aca33e032ef2e02e33c4f1e8ac222e81e6b1e06b3e383c3f20e8033c0fd0e8d0e81e0f1fe0e0ac4884e3aa33005efbd2d0feacac1a303c2f05fe05fe2e6b33d822fe88d1e6b4e83c0f8000e05fe6b2e832df2e833d3e6b4e31a1a6b6e300e84e01e7a4224d222e3aa4e32e03a7f01e7aca35e05a2e02e17e0acac3b5f05a1e1b6e03bdfdd3b3f88031a1a32a2a3a5f2ad3b6f2a00dacacd223b0f0e2a8800ac3e2a34ff2a2ad0e2a39ef0e03a9fd3b2f5a5a0e2a32cf2a2ad03a4f2a0acac1e20e0d0e13e039df0dacac2cffebaba3a3f03aaf3b1fbaba1e2a3a2f003a1f03a7f33e03a0fdacac2e0360f0d11e039cf0e2ad2e2a3abf30,0xdd0881e037cf2e1d223d9f6e037cf1e16e0cad002e144acac22d1e0aaaaac1e0880e0ac2e10e0caac5e03e222fe3e4f3e6fd22fe3c4f1ad1ad0fe3e0f0e22fed0fe1e22fecefe3def0e222fe22fe3e233cf0e23e7f3e3f3b6f363f0e33dff3dcf01e2d3e6f22dddcffe0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1681 [0xe504216b85046a317cab8504317b8568043177ab8504317b85a804317b850448317b80431296b83a04316b8a904316b8518d043170ddb8504317b85fdd0431707db8504317b85f80431759b8504317b850439a17b85046a32108b850473176b8504317cab850432108b8568043210808b8504317b8538043177ab850432108b85a80432108b85044832108b804321297b83a043217b8a9043217b8518d04321080ddb8504321085fdd043217b85fdd043210807db85043210859b850432108b85d8048317b85d8f804310859b85d80431086b85d8031708b85d8043108b85d838043108b85d8048321085d8048384e17b8504316f0d50439a21086f0d503217caf0d50432108f0d568043210808f0d50432108f0d5380432108f0d5a804217f0d5048321707d50432175b2d04721765b2d03217085b2d04321085b2d3804321085b2d0483217d5d504316d5d50432175d80bb32172865d832172865d803210828085d8432108285d838432108285d848321728b850431728b8504321085d8044932108595d8043210888043ac21788e804321788043e92178860473178809943217886099432108888a6043210888f8043217886f80432108881a604321088800943217886009432108885960432108fc0432166fc043217883c043217880420d32178839603217888a04321730e04321688018472178860183217884a043217,0x65d8009321085965d80321085d803ed321765d803ed3210865ad8032176ca5d80321085d882d04321085d8680439a2085d868046a320865d8680321085b5d804321085d801b32175d86801b32108085d80439a108085d804731086085d803176085d8043108085d8684321085d80cc4321085d8042a321085d804a3e32108ca5d8384321085d83868432108e4d5d804321085d881d04321085d807932175d804793210867a5d80321085d8091d4321085d8010d43210865d8a8032108d1d5d80432108da5d804321085d807c32175d84c8483275d849848217ea543216ea544832175d804839a21085d80486a321085d80487321085d80c93217ea503216ea5d8032175d804c83275d804c9321085d8049821765d8048321085d83844832108ea50432170821e5043210821e538043210808542e0432108542e380432108e8d504316e8d5043217f0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 1013 2310 [0x1e00e501c1c002e6415f0d51e11e01c1c2e02e60e0b1dfed05505413f0b0b1dfe060e0b5d700d1e2a01dfe59baba67e1a3e06fe4e33eff1a31a1a366ca37e01a3f8f1a3eef1e1a3bff396f0e1a446e1a331ad331a1a0e2b341f2e2b2e08fe45e1a2e08fe410f1ad1a1a01a1a330e1aac3befac99ca1a1e08fe1e2b340f2b3e2003f7f2e30033d3bdf335e022cefe408f0e7a220e02e2404f0e4b0e34e4b4e33edf8033dac36635bf3e0ca33e038002003035af8359f00402f880d201a0efcfe401f0dba3ecfbaba3a9f388f1eba0035ff0eba3300330eba2a3adfbaba358fba33ff2eba3ebf3bcf00eba40cf3adf1bbaba400fdacd238afd02a2a5a5a3fff0d1bd3fbf3f6f5e1b30031e1bbabaac1b1b3b9f2eac99357f1b33ef2e1b00eba3eaf3bbfbaac407f1b1b3fef3adfd3b2f5a5a2a2a3fdf0d04ee22e01e23e9f2e23c9f003c5f03b8f387f0becadca3e23eca2d2e203faf3f5f3e8f23baf364f22359fd6e200d00d22dddd0e01e2a1e05e2a1e04e18e02e144ac1e5a2e0d0ac1e0ac06e5a02eac0e10e0caac9e03e7f80080e0385fd22882e0882e2c1e0d23e03e6f84433e2c2e3dacac366e0ca0e31eca05ee01eca3e5f883daf5e0caca07ee01e43f7f83e30e8b2e8221e33e4f8d33382f3f4f5e8b1efa1e4bd88223e83e3f8083f3f2e0881a1a380fd11356f2e02e4bd1e03e2f8081e17e08acac3d9f16e0ca0e8,0xd0b0b1c062a0eba1dd0b0b445f0d43bf03a3a440e2a35dff3fe438f284f436f7efe6efe6efe432f423f1e0b1c1cd111c300331cd00eba6601dfe3bd11d3003391dfedd90e0b35cf439f437f283f435f88fe60606e0b1dfe1dfed0b0b30afe0b0b703d0b0b30330a0a31d1c0b0bd0d9560ddfe0b77d059e1d3e64e1ddbabad5e17e6ba0e2a1e3a5e0d112f112fd13e04e3a7e016fe222e1dfe1e15e0dc0fec0fed112e04e17e00ec0fe2e1dfe1d1e1d00baba3a3a4240e13a3a02e3d842242e05e30efc336e6032e030282f30e055413f90621e1c1e100d1c01c001e60e01cd9900b416f0b0b542cf0b061100415f004e62e0b1c1cd0d00e60b0b1c1cd0d1dfe2e0b1cd9d7d8e90e0d9051e3a0e099de11e08e3a02ee15e00e0b2e1dfe30061022410e0426f80880e6281f001e23e051e0800a0a0ebeb013007a7a0041300d3c113a3a449a9a4d280f2423f300a330070d27ff0995880a0a110e31e03e61e3770e30e011e0ad1e0a0e00e627ef0e60e01e0a34e0d80330e627df1e0422884e311fe772e300422f80e0f2fe8041df222e8221e39b4e8b00d8841ff80e1221e8fc004e60a0a0d06dd419f20a0afc0d418f1efc00d0e0ad0a0a3e0d0a00a0e11e0ade11e08e3a02ee15e08419f8d1e01e15e0d88d4e3a4e17e080efc3e03e72e099000e62e03e62e502e5417f5415f5779414fbaba677d50e70550b0b3e5055001e6,0xb46bf43ef00e21fe3e30e7006e7a1dd0d5483f6baba7706d0482f51e1d991e02e1755d4e00e70e00e6d1e01a9f7e1d2243df1e03e7be06efe6efe28a4140eba11e2a8a47ef247cf22fe22fe8a2a47df247bfab2a1eba8a03ee48e3a02ee15e01a47ef1ad1e01e15e0d1a1ad4e3a4e17e01a0e2a1e0de1d88d3e017ee6331e05e1d30e1475f3d1c30e3a4e1663e3dd310e1c0e3a1e11c30036e12e3ad0b0b1c1d111c110e1c30031e1d1d2e1468f0e3a3e13e3a462f459fdba454f000e32e6d110e37e0d0b0b1e30e0d110e34e07e633dd32e1d11c2e0d01c11001c01e1c0e02e65e01a8f000b1c1cd0945bf55e1d660aee1d11e69e15e6458ff3feba1dfede3a7e62e0de3a5e0457f438f112f2e1dfede11e05e10e0de15e0456f436fc0fe2e1dfe1461fd3d0e0d30e10e0bd0d0b0b459f0e3a3e15e3a461f6efe0eba1d0e3a0e1461f0e16efe1a1d30031e1d1c1c454f0e14e3ad114e3d0b0b338e61e3432f80031e0330e6288f2e32e0423f8d114e3d1c1c33e0416fdd11d300330b0b1dfe1dfe452f35ffdd287fd1a7f60600e0b452f0b0b35ef1dfe1dfe286f1dfe1a6f452f3b55d11d3003444f443fd0bd00d2e1dfe1c1c0b0b0baba32e144bf1cbaba445f2e13e3a0e1434f7e122d0b0b30d11649a9a4babad110e34e033d1c330e6285f6e37e01e21100415f002e6affe1e00e0b0e02fe1e11e00e0b1c1c1dfe0e04e6,0xe1c95574aff4adf95d9414fbaba67005e942ff92e0909000e60042ef95006004a3fba0e10e20e050e13e0dd01b661c2a2a0644cf2a2a0eba4a2f744bf1a1a23a3c3c475f1a1a9a13a4a1f4abf2eba118f064aafdd44af24aaf000e2a1488fdddd1e1474f449f0e1427f1d151e3a13a104473f44117f13a4a2f6efebaba2ad0af2fe423fd28ef00a3b1c4a1f22426f41ff3b417f363f116f116f28df2230e1c3b49ef3b0b1c99d116f00417f116f1acf0590dd22115f2a0d42448f2a2a0ebad06755447f577600d70042df57760222eba114f446fbaba2a2a0060d445f2a2a1eba65e9444f942cf99425f41ef9d55362f9928cf990355443f5d6091abf8333bfe49a471f1a1a9a9a7a7a06442f80afe880349af0b1e80a0a46ff1a040dfe006d441f80a000a500a0e33e0d335002e7a1e51170e1496f73e3c110e3a770070e0495f71e0662e31e15e006ee3ace1d55d9e02e1d12e52e0d077002e67e01e7494f0686fe7493f1160a41df492f28bf3e742bf9424f41cf429f955361f9928af911d011d099d9e71360f0d111e9d0e0289f01e7d11dd99dd00d1e706601e1431f42af00428f93e07004e6d429f1e077487f11d7484f1e17746cf440f10e73fe3e3c46a6a10e73a3a114e3a486f905543ff543df55091aaf485f4e3771ef]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1734 [0x18c848321081a501832175018c932175018c94832108501898482174a501848321089b504832179b5018483210819504832171950184832108ba01848321750184487210850184c832750184c84832081a501843210850184c93210850184982175018498482108650184832108395018482174a50448321089b5044832108195044832108568044839a20856804486a320856804c932108568049821756804983210856803b4483208395680483210856801848321085b504483210843d504483210853804c832753804c832108538049821753804983210839538048321085380184832108581d0448321085a80448721085a804c83275a804c9321085a804982175a8018482175a801844821085a86844832108526d0448321085fa04483210828504839a21082850486a321082850487321082850c93217285052d483210850d94832172850d94832108eb50483217281c048321728504c832728504c832108285049821728504983210828503b4832108285018483210850452d4832108504d94832108f1d0448732108f1d04c8326f1d04c93217f1d0498216f1d0498321739f1d0483217f1d01848321761e04483217a4d5d804321085d80374d217b1d5d804321088b5d80432108e85d8043210850435ad21765d806a3210865d80731765d8060d3210833d65d803210865d8099321088a65d80321081a65d8032108,0x504987c217c3d04982165049839a2108504986a2175049872178ad504321750461d3217c3d0498321750498489a2108e0d504982650498c82650498c821750498c921750455d9848210850461d98482108eb509848217c3d04984821750498486a2108504984872108e0d5049832750498c832750498c83210850498c93210850455d483210850461d48321088c504982178c5049832108503b4c84832081a503b432108503b4c932108503b498217503b498482108b0d5044832108ffd5044832108c1d5044832108650448731086504c83276504c8321086504c93176504982176504983210850460d48321085099448321085f844832175f804483210850694c8327506949821739504839a2108e0d3950483273950c8483273950c848321081a395032173950c932173950984821750c048321739e1d048321739504c8327395049821750184839a21085018486a2175018487217e0d5018483275018c84832750]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 1200 2546 [0x1df1b4f9a9ad011cf9a443ddca3066bdab3dd3afe7a30ffe9232fe32fe0ffe0ffe94cdf00ad729cf4ccf03e7378f9929bf554cbf55990e50ffe90ffe0ffe0ad0ad0e0ad0a0a555e0af0fe11af1e0a11afd90ffe504c9f11af1e51e0a90fe4a2e0a51e04e51e04fe0ffe4a4a0ffe50ffe0ffe0e5d51e00e4a550ffe5770e4a299fd4a3e54c5f4450e6a0e5116a4a4acaca0e4a0ffe0ffeeffe4a0641142e13a550a0a7755373f4a4ad554c6faaaa2e50e5b0e500aa4a4adcdc0e4a0a4a4a298f6030032e060ffe0ffe90e090ffe5006144d2e0ffe3a1160ffe20fed031e0550e6060ddefe24c2f0a2b2b332b2b34bdfd75a60a55dd55dd0a0ad2e50a0a150e6ade71e6a4bbf5e6a1e07fe6e6a1e5a0e50030e54bcf1e55e75a1e90e5a1e37fe4eaa2e81eaa0e52e3de77eaadc331edc9eaa2e80eaa1e88e35e7aaaa4baf1e02edc5e01e53e0a5efe5efe0e0a3e00e0a2e5110d0e0ad01e0a000a02e0a0e1001e62e6ad6a2e92e0d2e0a0e00e4a994e03e6450fbaba86fe009a8086fe1e30e86fe47af44ff4e3553e86fe479f05fed0b0d054044ef27a0e8b4d0064a5f44df1a9afe00d0511fe01e1a1e08e1a2334b5f1a6e04a4f1a71a1a301e30e65e0290f1e0234fe34fe11686fe86fe1eba031c1c2200422f1e0d333b000e628ff2e30e00a0a002fe062eba6211b060e30e866089fe77fe77fed10d06994aef9d1486fd0d06,0x66079fe503f05060ad0e0ad0a0ad2e0a37cf123f3e0a2e0d123f04d7f0e0123f502f05006110d1ddd1e0d11d0e0d004d6f00d0e0d11c4fe00dd0e04b4fcf4fbf8d34f7f23fe559bd660122f1bff5a4d444f6f112e44f4f550e3c4e44d5f0e0a4eff710e40e3a2ed6fe6a1144f8f154f2f3a3a1d6feb1fe96ad5db0fe95a41314fe14fe06034f5f523fe23fe4f3f50afe0e23fede0fe95a45e81efb3e82e00e0a4eef7002e7a2efdfeaa00fbd054f1f660fdfe8ffe9aad1d8d083bfe605a580a0a062e53e3a1e00e501e50e02e51d8d0ebeb09cfe0e23fe0afe0061d0d50e60d1b9f0e00ffe0ffe61d0d1e60d1b8f000ffe0ffe62444ecf5a5a198a244e6f9a44e2f016a98a22414e1f510e5a95a9aadaadaa4e3f7aa1e74e0f554dcf30a0a335501eaadaaaadaad2eaadcd0eaad2430033004ddaa3aaaaa64dda173a6a6a94dff0111ff064d44d4f04d3f111ef0621a1ad4d8a1e5a119a443dca9a9a003a3a02e9484f0e9444d1f46a6a415510e929efd991b7f1e9411440e5a37bf928a2e9aaaa4dcf0e90a0a335505537af99d9dffe1e930033003929df8a277feabab04d0f89fe244d1b8a5a5a66b4daf0a0ad37041df7a34d44d5f2e0a554d1f771e415513e4dc6fe3a0a0a1034d8f0e0a553541cf80e32e0aaaaa1e83e300336e7a0e0ad0a9b0a4d4f00d0a0a4d3f0a4d0f0e050e0af1fe11df0a0a11dfdfbd9b0055601,0x5e545bf55d00388f4a4a29ff1e5bad11fed1c55049bf016feba1c2f0e51e3c552e3c46a6a10e511553a3a110e3a1c1f3e103e52efb52e30e50055002e7ab2fe4e064559a7e0a119a550e0a3e50e5efe551e0a5efe5efe3e0ad4a0a54550e0a2e55efe386f4a0640a0a385f4a0e0a50a3e57e0a00555e0a384fd0e1afe0e5533f4e51e0383f4a1e0a5b1e55b5b0e0a2e50e0ad0a0a5e0499f0a050061e0a1e500e5005efe5efe005000e50e01e502e4a52e3c440a0a1e43e5111e40e3c7756a4a4acaca0e4a52e30a0a0661e0aaaa2e51e5b0e32e07733aa00dcdc1e052ef40600d52ef1523f522f51ef9a9ad9a519f1e1515f114e2fd4d3f2e13a3a0e1dd00527f526f521f23fe0a23fe23fed1ad1a518f517f23fe523fe514f9b0a0adddd4d0f0050df41df382f122f122f4bdf122f509f0ad0a51cf9a1e0a55513f0a16e0a1e10a0a0e10ad0a51bf42e0ad11550a50ff7e0add6fed6fe508f0ad140519f381fd6fe060ad0a0ad23fe0a551e0a380fd0a0ad507f0a0a1afe0a0a000a0a14fe2e0a1afed23fe23fe0a0a1e1afed516f23fe550afe23fe0a0a1afe4d8f0050cf41cf37ff125f1afe1afe125f506fdd0a1afe51af0518f512f125f4bcf0e0ad0ad0ad0e0511f0a50ef553e0a37effdfe1e0afdfe505fdd3bfe3bfe504f050a0afe060ad0add11e0ad0a0ad3e0a37df79fe0a0a0e79fe1e0a55000a0ad79fe1d0d5,0x5e738ff3e9557f55aa54ff4555f519f7a0eaa9dd0a0a1afe554f518f553f77a3556f1e51e0a38ef4a1e0a5b550a50a0e52eaadaa0a0a88daaaa0ad00e0a4c7f3e0a00aaaaa292f0aaa99b7feaaaa54af5d5aaaa5b5baa09fe09feaaaa552f551f0e0ad521fe21fe5b5bd77a35a0a55d0a22548f0e50a0afb50a0a15e709fe09fe2eaa0e09fe2eaa09fe09fe8eaa0a55dd0a0ad0a55547f0e0a6a6a450a0a4f8f50a0a15e7d0a90a0a2a6f0aaaddca0a3a0a0a6a0a1d1c8f0aaaaad3003411440eaa38cfd09feaaaa63a150030e0a0e21fe551af51afe92a5f95aaa4439a519faacaaaaa6dd0a0a1afe31a518f3afe02a4f7a32efb4a4a1efb2e530a0a50efb7750eaadcdc1e4aaa6fbfb00330a0a3364546f1542f3a0e6a95a5a941302a2a6545f52a2e5a93efb544f551e31efb4e3f0540f7001e7a2eaadc0e0aad0541f60eaa911a1ad0d61e5a2a2ad71d0d661e0ffe990144d0e61e0ffe253ef03d34f7f3b1c2a3f601c7f1e0a5d2e54f6f5a51c55487f4a2a2fd0e4ae3fe4a4a11539f445455a0e5537f7756a4a4acaca0e4a1e5a38bf4a065a41145a5a2a2a13a335a554f5f0e50055486f38af4a4a2a1f551c5f4a4a0eec2e5770e533d2e5881c55485f389f4a4ad55e2fe4a4a53afaaaa50e30a0a0e5536f775aa4a4adcdc0e4a1e31e84a2a0f608800330a0a336244d2a1e5a3a1165a4bd0350afe0e23fe660e1fe60,0x5aaaa30e56e32e0a334adc1e3aa3e37eaad0e8d31eaa53bf882e31eaa0a884ddf2e0a4c7f0a07eaa0edc25cf6eaa07c7c34223309fe09feaa3a103e811330eaa6e3aa4e6f7d732eaa3e09fe111e3daaaa0e8222e80e21fe8e30e0ad3d3730333e7a221e30e7c1e0a80a880eeb2a8f0eeb881143374e8551e0a0088660e81e7c411888e30a0a1afe0e31a030330e7a2a7f5e30eaa2e80eaa1e88e35e0aaaaa4baf002e6aa55ef57c555bf4aa09fe09feaa0a5555af2e50a0afb9e72e09fe1eaa09fe09fe0eeeaad55d0a55559f0aaa0a54ff2e5aa5546f50a0a4f8fde72e9daad9aad90a0a558faad0e4ae4feaa1e75aaaad55d5555bf0aaaaa54ff00eaa5aaaa546f50eaa2e71eaa390faaaad3eaa3e09feaa09feaa5aaaad2e0a0e21fe4e551af]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1730 [0x108eb5680432108eb0850432108eb5380432108ebf9503217eb504bed32108504c3e32177cd5043217eb507c3217eb2b2f043217eb28f95032108eb50452d32108eb504d921728504bed3210828507c3217281c047321082861c03217281c069321728081c0432108281c380432108287a1c0432108281ca8043210828f91c032172881e0432171c04493217591c0432171c04d93217281c04d932108eb1c043217a4d50448321087ad5044832108b1d50448321088b50448321085044875d3210870d504321770d5044832108e854483217e85448732108e85044832108544873e92108504a53f3217504d43f216e0d5044873208504c87327d4d504c8327504c81b327b4d04c8326d4d5043217504c84873208d4d504c84832085040adc84832086cd504c848320850455dc8483208b4d04c848327504c84839a208504c8486a3208d4d50448321086cd50448321081a5046a321081a50473171a043212971a3a0432171aa904321750462d326504a0d216504a0d3217504c96a321085040adc9321088de504321750461dc932108e0d504c9327504c9c8327504c9c8321085040ad48321086ad95d5043210895d50439a210895d0432129795da90432175041fd326504a63f321723d504489a2108e0d23d5042623d504c82623d504c9217504989a217dde5049821750455d982178ad5049821750461d98217eb50498217,0x59501843210859ca504321085956804321085908504317597a50432108595a8043210859f95043210859504c9d3210850456d32175950456d321085950793217595f843217595f804321085937d04321759280850431085928f950321085950452d32108595044931728504c9d321082850456d321082850793217285f843217285f80432108504d939a2108504d96a217504d972179ad504d932108acd50432175048ed32178c504d932108650d932176504d9321085069d9321739504d9217ca504d93210856804d93210808504d93210853804d9321085a804d9217f950d9321791e04d9321728504d96a210828504d972108289ad5043210828504523f3210828acd50432108285048ed3210828650d932108285069d932108285a804d9210828f950d9321082891e04d932108504d952d32108a7d504d932108504d9493210859504d932108eb50439a2108eb6503217eb50693217eb50184217ebca50432]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 1387 2162 [0xc4c8f1eac1acd6a07fe07fe3e6a99328f6a45a5a4455ef76a6a9ca6a454af4d7401523f6a6a9ca6a5a1a1a56ff455dfca5a72e5a76bfe447a7a371003a3a0522f5a5a9413449a9a3361e5a0a0a521f0a4fbf0a0ad0e0acefed0a0a2acf0a5ade6fe4e0a0e00a3b2e0a74ee01fe9e41e55e4de71e92e48ecae5fe2eca1e7c0a7c7c2e857c7c30e52e3ce77a7a394f3d3e7cd0e3d3d0e31cdf31e70a7c7c2e84111e88e34e7337ad1e32abf3361e301e349a9a451ef5a5a95556ff5a5a90e599882e7a4111e53e36e90a550a0a51df129f72aaf0e50a0a548f0e551cf1e56e95a2e96e5ad1e544547f5a5a73fe73fe0e551bf1e53e70e5992a9fd2e955d551141e5a393f95a95a4455bf2ca5a5a640eaa54fe54fe11a106414224aaaa3a32ee13fe9e41e55e4de71e82e48eca1ccf2eca0e81143e83e53e784eeb559a44128f54064c9aaa1e57e72e4c24ee9a1e41e51e49e71e93e4d0e4ac7fe4a1e70aee49a9a45e55e7392f2e9557e1afe5e7c0a7c7c357c7c0aa4ecf0e6afe7c7c4dcf2eaa3e09feaa09feaaaa0e0a440e09fe0eaa09fe09feaa33d550a0efb552e0a0eaa2e09fe31eaa1e86e3aa4ebf0568f730e09fe4eaa09fe09fe2e30e7c1e0a80a880eeb56af0eeb88aaaa0a2e8552e0aaa88dcdc0e87c7c1e8daaaa888e30a0a1afe33566f3565f737330e7a569f5e352e30a0a32e7adaaaa1e52e30e0aa33dcdc0e3,0xd51e2ad0e2a1e1ffe55d5d52a4a4a2a51e2a0e53000e5ba58a4a4a00e80e20fe5e85e032e04c9f20fe20fed0e00e29fe5e04a29fe29fe5504c9f651e050dfe0dfe0e01e0dfe1e52e32e62448532f5a8a88779a9a57af9a555f531f32fe31fe4c0e31fe09fe09fe09a44568f530fca9ad53244567f52ffd5a8a5a5ad774050624433d7452efd75a5a68a21e1a53ff0e1a52df1a4fef0a1a1a4dbf1e1a2b4f2b2bd2b0e1a441a1a3e06ef2e1a05533002e2b57ff1a0a1a1a554f52cf2b3fd2b00333afe57ef57cf129f129f3afe3afe566f3553f3afe3afe52bf3afe4fdf4cef9afe396fd3afe3afed4c3fd1d3f3afe0a1e3579f0e352af2b2f705fe1a1a565f529f0a4cef35fe2b033afe0a1e3528f2b1f9e43e53e70e42e5a55de40e52e3de77eaa2e4caca6eaa0a0a9a552f7d7548f527fd75a8a24de1a53ef1a1a4fcf51a1a10a1a1a4daf71a1a4d1f442b0f42efefe4fefefefee7fe3e1a5a0e40eca1d1f6e1a556a6a7711eca1e52e4d4511552e46a6a110e6a5488f44caca4e6a0e4a9e453df1a1a15e4ac1a1a4def5e414c8f6a11e6a2e42eca6e6a3e1a5a2e4ca5a49e1a5a5a0e2a772e5a0a1a1a551f71a1a547f2526fd72afffefe4c2f1a571f4564f5aca4c1f0e73fe6a6a74563f5a5aca4c0f6a94550f6bfeca4bff477196a454ffaa57af525f2aefca4bef6a9ac1a1a570fac44acac562f54dfac0e1535f524fa,0x2e59130100336d1403319a005a8fd3a20fe20fe6dd2d92303000e0a0330afe9005a4f920e83e30e0ad0e80e9b3e30332e7a0300e30a0a0e02e7ad4e0a00e80e20fe5e85e032e04caf00d20fe20fe58af000e666fe1e05515504cdf37a55adfd2a5a7f85504ccf37ad06420fe20fecaca0e20fe05069a3ca065a6f88eb1a1a0afe0afe5acf071a37ad5d4a2a5a5f8588eb0a86055d06550a0a0337a60336dd4a4a66fe0304caf6304101e20fe63a13a1559ad06d55d51a1a2efe2efed0a01ffe2a4a2a551ad060659ef1a1a22413a335a1f880eeb1e50a0a55113e80022e8221e50a0a00e61e21e30e01e351e054efb2e573300e50619d3005d064101e0dfe3ad0a0a291fe29d0559df202252900e6d0a0a0e300e3499f3300e4a599f0dfe0dfeca5d0e81143e86e5d255084eeb1e5d882e7a4450e10e52e311fe5033660e3551e0a34e7a1e01e51e0501e7a1e0dfe1e52e32e6336d006d069a13a51e3532e7a599f0e501e300e500e4ad40dfe0dfe9a9a0dfeca553e0a3a7f4a2e0a0e50e00e0a0e5596fdd2a591f88032b2b565d595f2a2a4a4a2a0e504fe04fe0e51e2a590f552e2a800502e4a2e2a5504fe04fe1106e2a0e00e51e6d04fe04fe258cf9ba0558ffbaba0e2a9660532e061100d04fe04fe0e158ef58bf001e6d0d4a2e04a4e11eda58df224a58af04a0e01e4a2e62e00e2ad1e2a0e5003d3e53e2ad2a2ababa,0x4a2a550bfe0bfe062a4a19bad5d5d2a4a4baba1e2a3acffefffefffea0fefffe9efe556efe6efe5c7f91fe990b5c5f5c4ffffe0b0b1dfe0611fed531e11fe3369dfe0649bf2a0e4a5c0f2a2aca0afe0e84111e86e3d80afe30e0afe330e7a61e301e34a2a5bff5505c6f37a1e93aef992c1f1e5d505590e5452f53adf4a4a2c0f3e50b0b0e5d51dfe55bcf9ba16fed2a2a4a4a2a51e2a0e53000e5ba50e1dfe58cffffed95bef0258bfd5bdf06d2a4a2a2a3a3b3b3abf4a4a2bef555c0f55bff501e55bcf0e500e4ad3e2aca60d8550e0afe337a7e93aaf992bdf3e55a4f50550e92e5416f555bdf553a9f4a4a2bcf7e50b0b0e5d5d5005d0b1dfe1dfebaba16fe034223363a101e81133110e84e320fe5b7fd334cdf31e7a111e3d0e8222e822335b8f84e35b5f88d339b334ccf37a7a221e31e7aca20fe20fe520fe20fe6335b4f80afe881eeb881144e85511fe11fe0e0afe088660e8411886e32efe3303037336e7a60033413363bfe0e8d88113e85b3f83bfe8fc881eeb2280e05881a0a0a8eb1e30e5660eb803351a33600e8112e83e03000a0a01e61e053e350661e02e53e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1796 [0x856806932108285b504321082843d504321082892d5032172892d5680321082856801b32108280850439a10828085047310828608503172860850431082850cc4321082856c04321082801e5043210828e4d5043210828581d04321082800d5043210828c0d5032172867a5032108287a506932108287a568432108285091d432108285010d432108285a804721082865a8032108285a806932108285a80184210828ca5a8432108285a86843210828d1d5043210828526d043210828da50432108285fa043210828c5d50321728ea54321728f95039a210828f9506a3210828f9507321082850bb321728ea503217286f9503210828f95384321082850bb43210828ea504321088cd5043217650452d321080850452d321085380452d321088cd28504321088ee28504321082865052d3210828506952d32108285680452d320828f95052d32108a7d0850432108a7d5380432108504f9e3217a7d28f9503210828504823f3210828501b32175044939a17504496a32108504497317504e9e493210875e50432175048ed4932108503b44932108650449317501844932108ca504493210856804493210853804493177a50449321085a8044932108551d044932108f95044932108285044939a10828504497310828504e9e321082865049317285380449310828f95049321085044952d32108595046a3210859503b432108,0x4ed43229650af2f4321750bb46a3210850bb473173950bb321750bb183217508f2fbb432108562f50432175092ebb4321085680bb4321085a80bb4321080bb43212973a0bb43217a90bb43217505bd439a2108505bd472175092e4321756805bd43210853805bd43210850df2f43217a4d285043210813d285032172850374d217b1d2850432108285043373f21088b28504321082850475d32108e828543217e82854732108e8285043210828543e9217285473e92108e4e5043217504386d21728504386d210828b0d5043210828504263f32108286506a321082865073172865060d321082865099321082865f832172865f803210828650932172865009321082865a0321728650473108286503b321082850460d3210828509943210828509432172850696a3210828500fd32172865069317285018472108286501832108284a5043210828504053f32108286ca503210828ca50693210828582d043210828549d0432108285680439a20828568046a32082856803b432082865680321082]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 1484 1695 [0xe50e00e50e04e6d7fe706494f11632fe32fe3493f2caf5f7f3492f9d3e73b5f992c9f5d0f95b1f59ff5cff900594f93b4fdd2c8f5cffd00e75eef115ecf5cef995c2f5aaf0059bf00593f0592f6d6d0e01c1c5bdf060483f799482f005059c9fe5d2f9480f9950650deafe5007700660e2a45f0f2e1aca2a8e1a55baba7e2a60e2a5a5a13ad2294142e2a0eba95cdf2a2acad2e2a343ca6000e0dfe2a4a0e2a0611556dfe1edaca061d6efe6efe29ba5edfbaba1e2a9be44e5d2a2ababa0e42e2a551d116d604334433ca3e5110e0ffe4a4a0ffe50ffe0ffe2e55a8f52e0ffe10e50e2a5e8f511550e1552a2a5dbf2a5d7f2e2a12ff12ff2a12ff2a55e8f49a9a4d52a2a1ffe2a2add0e500552e2efe5dff550a3b2efe5d4fdddd5d3f223b3f0e12ef2c7f2efe12ef12efb4fe555cdf2a2a1ffe53e32e7a4111e53e300222e3555a6f0d130f55d55a1e2a1ffe332a555def4e3b414f3b2f4a4a2c6f55b3fe4a4ad5d54e3b5bcf2e5d55d23fe23fed50a5501ffe0e2ad511e2a1ffed140e2a5d7f2a2ababad5d2a1ffe1e3bddd5d3f1e3b99559553b1f12df12df2c5f12dfc8fed50553d035d0a5500413f99701dafd5480f5500e52a2a12ff00ad2c4f5a7f2efe552591f12ef062a2aca55acf3b3b3b0f4a4a2c3f3e52a2a5a5f0e5414f5590f3e4a550e3b58ff12dfdd058efdd553e2a1ffed52a2a4a3449a9a3362a4a5a5a6,0x7fe55612f2e5d2e51e1cd5610f94b0f1b1b5d603f2a2a4a4a2a1e5d0e4a111e5880022e4a1e2a3bfe60bf0d02cff13bf1e1f060df303d06ecec2a4a0e5a2a2a0e4a5e1f0e2a0e5a3a4a4a05e0f803350a3365dd7fe3e573b9f4a4a2cef1e50e70e532fe32fe116313af13af01e73b7f992cdf555abf50e00e5001c1c00e62e50e3a00e50e03e4a60bf5d2a5dff8555b5b06d04a2a5def8088623fe23fe02a2a65ddf8860a8850e4a0550e062a2a4a0eba7060e15dcfbaba1e2a9603414433ca2a2a6dfe5dbf1a1a228ad0da6dfe5b7f449a9a8a556dfe6a0e13a2a608f5139f2a4a4ad2e2705138f061e1d502a2a5cbf28a2a2ababa604337a7a441d7fed7fe00e6d0771e15daf5caf2e066d137f0650e40136f0ffe4a1e42a2a6efe28a0b2ccf00a5b5f0ad91fe28a0b3b6f135f135f2cbf601f0e1cd1cd135f0415f225b3f5a1f0b417f22595f135f135f0b0b600f22417f135febfe05bef028a0b3b3b05d064baba1e2a8ad0a0a30a30a0a337ad05000b5c3f7ba134f2065d8f2292a2ababa05065d7f1a1a1e2a8a5d6f889950200e63e92e066d1c1c80700133f0d0649a09a9a19aca5d5f80885895fcf55faf5d4f88d0fafa7ad5fbf50a0a2e80a0a1e3550a0a0e0610132f9a9a065b2f9a9acaca01005063449a9a33cad0a0a85c8f822fe22feeb0a880059afe5d3f88ab050337a0d00e6d0e0a2e0641bf0d04e651e12,0xa0a00e62d7f3e05e0a07e659ff001100d89fe7e0632f000a0a0630fd00a0a02e641e162e9332e64111e83e36e9d30e099d95a0e1b9063d30e0a59ff00a9933e1d3e6d2e66e17e67e92e02e3a7e06e9be02e17e05e9116e0223361e01e8b3e82e01e0a0332e600411884e30e0a1a7336e60a0a3030043c060e9003003e17e05e706e62a89a9a8a32fe32fe59a85160af3e32fe5eaf5ccf2e06d07700d02e576e32fe0e54550e32fe55330e55bbf9a9acad505500532fe32fe0649a4cd2a425e9f25baf9a9a8a2a2a4a4a4d405d72a2a65e8f88445d338ac1fec1fe9afe60cf3bffd9afe9afededfe5e7fc1fe5d1fc1fec1fe35aff9afe9afe3afe4cef598fd9afec1fe0dd330e0d61bf2d6f5e6f0e370c1fe4cef5e5f1a5b9f2b2b35fe00550051e761af130f60ff130f130f003befd7713cf13cfdecfe130f130f1e377597fd9afe619f2d5f5e4f0e31e5605f2e1a550e1a443e521e1a1e53304a4a660e4aae1a60ef1a1a51a1a331a1a01a5fdf1a1a3e2bd2b618f0732bd055eff75e2f2265a0e2a50ffe0ffe0e4a0e062a2a4a32fe32fe834fe34fe221e2a3bfe5fcf1cddd1c3bdf0e13bf2d4f3bfe2a617f3bfe03bfe616f0a0a614f611f13bf225b8f35adf3bfe3bfe5acf1a1ad0022596f13bf13bf0a1e3b2a0e4a0e5ad504a2a2e85dd53bcf4a4a2d3f55612f8e5604f5415f55612f71eba5d1c1c3bbf4a4a2d2fd7fed,0x6e1d4e60cee15e91e43e15e43e17e02e71e1b6e6149a9a41161b1b1e3634f2e38e03775f7f00]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1756 [0x5045ae3217d1d5a80472108d1d5a801842108572ea804321085a8045ae321086526d0432108526d018421708526d0432108526d380432108b0e5043217504753f321743d5a804217da50439a178cda50432108da503b4321086da504317da50184217da5680432108da53804317da04321297daa9043217504f33f3217da5a80439a108da5a8047176da5a80431088c5fa04321085fa0184217ca5fa04321085fa680432108085fa04317dcd5fa043210800d5fa04217504fed3217e85fa43217e85fa0432108fa04321297a9fa043217d1d5fa0432108da5fa0431700d5a8042177a5a8049a21088c7a5a804210867a5a80421085a8010d4217544da804217c5d504721788dc5d50432108c5d538043210850a2e43217c5d5a80182175a80a2e432108ebd1d50432108ebc5d5032176ad5047c321085047c39a210835e5043217504453f3217501847c21777d5047c32108568047c32108538047c32108047c321297f92f047c32176b2f047c3217a9047c32175a80187c217d1d5b2d04321085b2d07c3217d5d5a804317a4df950432108b1df9504321088bf950432108e8f9504321085043573f217f95f8043210839f95039a2108f95018721719f9503217f95680439a208f9568046a320839f9568032108f95b5043210839f9538032108f953801832108f953868432108f9581d0432108f95a801821753804ed432108,0x5091d412d321085010d412d321088b5a80472108b3d5a804217e85a847217e85a804721085a847e92175a8047e921088c5a804721085a8013e4321085a8099d4217529da80432108b0d5a80432108c1d5a8043210865e5043217504653f321765a8047175a8099421765a8099421085f8a804321085edd04321765edd043210850c2d43217650c2d43210865aa804321083c5a804321089ee5043217504553f32175a801849a210865a801821765a8018421085a8018692174a5a8042175a80a1d4217195a8184217195a8018421085a8184cb2175a80184cb2108baa80184217ca5a80472108ca5a8018421085a882d04321085a80404d321085a86804721085a868018421085b5a804321085a8041b32108085a80439a108085a8047176085a8043108085a801842108085a8684321085a8042a321085a83801842108ca5a8384321085a838684321085a80479321086d1d50432108d1d5069432108d1d50184217d1d5380432108572e043217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 1590 1803 [0x6efe6efe9991fe64df0a64cfd0fed0a0ad7ffe88abab0a3cbcb7a6b6b7a90e89332e7a0eab41140e52e321fe21fe554e3d505535330e7a61e302e3883e31e7a0e2babab1ad80a9ab830ee17fe6b6b7a33cb2e30a332e7a2e5c0a0e80e93399880e36eab391f8fef8fe9fbfb8364af0399d1e33e0a0eab88998fbfbd01e0a00dd0e03e0afbfbd5e00a0a5faf5e8b0e22e31efa3002d0ab993e02e17e00a0a5f9f051a7ab06e60efb0e82e04eeb1e0a3880e0a88550a3065b2f9aca101eeb0e0a3300e363df3309fe09fe135514224aa063a12e0a50a0a3c0f4a0a0a554110e571e0a0e51e0a004a4a660e4a41145ce30e0a5535336e7a4455fbfb0e59b9b52e05004e7a147641f3a1d53001147301004640f3a10699003920066d4e6d0e4a1144a222e7aaa1e7ad5e7add1e64a653a3a30e52e3dc5e32e0a33d332e051130e52e3aa5e32e0a004a002e651130e52e3dc4e32e0500d00e8fe1e380e30a0a30a0a881e30a0a332e7a63cf1a0dfe060e80e33e0d330a002e7a0e30e0d110e34e01e68e87afe1b4209a8048fed94d2f8b7a0e8bd0664d0638f0a3afe04cff1e1ade00e0a1a1a1e36e65bdf00cafe55068b8b3e00a0ad33637f3e8b634f89fe5e3fafa005b00d0e00e6633f0a0a3e0641bf0d6afe1e96a1010e96a33c3c065efe631f5a5a0e1b503ab23fe0e95a065a1efb0a31e01efb630f0e00a0a5b330e90e1b929,0x45f145f1eaf22fafa0a66cf8824fe0a0a66ff5a1f41ff1e9f33efedd91fe0dd650f2e0a24fecbd2144fd030a5500a0a60066bf9965bf7abab20e6b143f03d65af50553541ef60668f6b050649ad9a9acaca5d4fb6b05055006d1efb40a0a3efb44667f42efb0e4ab1e05fe90e4d6b40a9e1a5501a0e6b1e4ca2e6b1e41e53e454455442e50e0dfe00a0a1e4caca1e0dfe1e4a0e6b7a40e0a060a2e6b030a0a0110a0a608665f2056b6b63445d33ca81e34d3f4884e3aa339a444e7acbcb2905fe664f05fe05fe1e6b91e4d1a1a88d41eeb88e1a55080e05fe1e81e40e52e3aa334455e3553531e42eca01e341e80e30e47a7a881e3770e32e42ecb6bcb65ef6bcb6b4ecb8cfe6b0ecb883e6bcbcb822fe22feeb1884d88ebeb0a806b6b2afe2afe65df865cf5fbf49af3c3f657f2afe2afe654f81e8f1e7f80e388022cbcb3d2afe0e8d5c8fdd330808dd8d1e80a8865bf0a0a8ebeb0e8443352e8000ecb80a656f88cfe8cfe440e05fe0adcbcb390a0a5c8fd883c2f655f0a0a653f1e6f6e5c5e6bd2eebdd6b142feb6bd6bd5e6b4eeb4a4a660e05fe8cfe8cfe33deb10bfebebd6b6bebeb0e8ebeb11ca4eeb55002201eeb0e81141e53e14fe2e50e0a5500a0a80eeb61e801e4a336b6b336b6b1e30a336e7a1e0a1e8322e3ab141337a80e3650f834d0f4884e321fe3325fe332e7a05fe37ad88ab405fe05fe0e6bd37a0ad,0x331e15fe0057aca9a149f060e3550fe50fe0e98927a7a7b37a148f2e01efbfafa2e01e0a87e37a7a2e2b33672f881a1a0e24fe8e1a1e31a1a331e1a0e36bd2e0a1abc77a32fbfb8b8b37a0efb55141e31e4881e33e43efbd882e43663f1a1a0a0a333e01e3001e61e0dfe4e88e031e40a228e30e0a3e06e66b6b4e31c5fcf3223221e3422f330330e7a1edf2e31ebb880a0a33682f367ef37a80e0671f1e8766af884e37330332e7a08662f55805337a661f0b330afe0afe0e11fe88670f8411401e85e30afe336e7a3020e80a37a0a0add1e0a11402202e0a220a884e0a3c6fd0a0ad1ebf60a0a0d02201ecf367cfd38660f21e8035d56033e03e32e64114e87e00e51140e52e376e33e04e0a002e65e065ef44aa060066ff0e8668f865df3e80880eeb008148f0e0a50e8eb0e065cf0e5eb826fe533682e00a0a0efb882e31e01efb0066ef0e8088ebeb1e80a0a2e80883e0700733001efb0e84e34efb4d7f0679f0e0604d7f0679f4eef0e5b0e06fbd880a0a679f1e03e3662e0fbd2e0ad07609678f8fbfb881e04d6f0e0dfb884e3aa331e0dfbfb68fe5e00a05fe05fe37a0a0a9a060e0a0e6b030a0a5500a0a6066df674f88d1e2147f37a4d4f0673f0d4744146f06d2652f0330e05fe443d01135160cb2cb9a1a0a66dfd0a0e20a0af2fe0a0a3c4f1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1837 [0x380434e32108538047b217538047b3210839538079321085380187932108581d04793210808504793175fa047932108e4d551d0432108551d81d043210808551d38043108551d0793217551d047932108092f53804321085fc2f380432108b8551d38043108fcd5380432108588e3804321083c551d3843210859551d04321087a5013e4321087a529d04321087a882f50432108b0d7a50432108c8d7a504217c1d7a50432108504533f32177a5f8043210867a5a04321086362f5043210832d50432177a32d50432108632d504321083c7a50432108504433f32177a5b504321087a5041b321087a5386843210865091d4321085091d69432108ccd50432175042fd3217538091d432108ccd7a504321087a5042fd32108686e50432108500f2f432175bd2f0321650d9e3216504d9e32178c5010d4321085010d3b43210850fe2f10d432108b8d5010d432108504b63f321759d2f010d432108568010d432108010d4321297a9010d432175010d91d4321088c72d50432108672d50431772d0432129772da904321750473e32176544d03217544d380432108a2d504316a2d504321767a544d0321087aa2d5043177aa2d50432108544d091d432108544d010d43210850412d39a2108b8d5043217504333f321765012d3217506912d32175680412d321085380412d321081b2f0412d3217b8d7a5043210867a5012d32108,0x8538046a31088c085380431080853803b431083908538043108085380184310808e4d50431708581d0431708581d380431088c00d5043210800d568043210800d0432129700da904321700d50e8e43210850483e321700d581d043210800d085043175380e8e4321085ad2f3804321085380483e321085fa3801842108e4d5fa04321085fa81d0432108085fa38043108dcd538043210852e2f380432108da5fa3804310856e538043210853804fed32108e85fa3843210839c0d538032108c0d53801832108c0d581d04321085380bf2f43210853802f2f43210859e4d5043210859581d043210859085380431085900d50432108595fa043210859c0d50321759c0d5043210853804c9d3210885e538043210859538044931085380456d321087cd5380432108595f8384321085937d380432108504796a3210850434e79321087de5043217f4e504792175047b2165047b32175047b792175047b7932108503b479321083950793217501879321750184793210856804793210804793212973a0479321741e04793217c1e04793217a9047932175]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 1669 1790 [0x72e7b0e30e42e51e40eaa50e6bfe2e500e6bfe1e4caca1e6bfe1e4a0e90e7b929693f2e7b447a7a9a9a011689f5805063995d4ce1a5502e71e7b1eeb2e89e47e705ee007ee6de40e52e3de77eca2e4caca6e15fe1e41e55e40e52e37e71e4caca2e15fe0eca3e15fe1884898ab0d808988693f7b7b938833890e81141e51e0bfe0e21fe2e53e980eeb61e801e4a88687f599d89a0e7b9891e7bd2eebd5e7b4eeb4a4a07e90eeb11ca4eeb5505e97b7bd0eeb882e9d882e7b9893994147b7b330e1c332e7a1eef2e32e1c8830e7a0301e7bd2e7a6e94493e7b3e7a0e930e97b7b33d3e3ca112eeb00e3690f35e941140e53e3550e35e730e7a61e3033d1e3001c1c064af0e10e20e051e3a2e11e01e901e69968df2a2a99095e10e06e11e0649f08e3a02ee15e0d1c1cd1e01e11e0113e01c50fe50fed0648f4e3a4e17e00b7751e083364af50e90d1e00e32e6688f113649f337e0d3d3687f50fe50fe3648f50e50fe33d49ad1a0e15fe7a7a14af0688d850e50fe94223350149f149f1149f33d5881c1c3c8f4a0afe0afe554110e50e0afe0e50e11fe2a2a4a4a660e4a411453e356e355336e7a3312e5881c5503c7f4a3bfe3bfe5224a4a15fe15fe1e32551e951cfe1cfe4a4a1e20e0551e30e07701e63e01415fe055005d3a1149f0605500e9291e15fe0e53e3551e32e004fe04fe15fe15fe005e1cfe0e3611fe83301e9,0x3d1f4a0bfe0bfe1e50bfe501e5d0e50bfed1e23fe1e0bfed23fe23fe55d0afe6aef23fe0bfe66bf00d41ef3d0f6c0f0bfe0bfe6bdf6bafdd0350afe606b8f1f4f95a144d26b2f510e5a93a5a5a91e5ad9d2e5ad991e5a2e94499d7a0e9d4a4a994ad4a4a9e941141e92e0bfed30e90bfe0bfe4a4a5e91e5a01e961e4a53a3aca2e56655d7a1e5d555e95a5ad901e4a1e5a2e50055d31e5d555e95a995a61e4a511ca2e50055d31e5d555e95a5ad9e9fe1e4a99cbcb1e5a5e97c7c6b3f6b1f0e90bfe933553553cef99d91f3f1e96b0f30bfe0bfe330e0bfe92dcf926aff0abd5ab6aef0bfe6adf0d6a5f4dd18a5a5a9cbcb99dd9dd93b1e93cdf99cdfe0e9b5fe3e9ab3d65af056a5f129f7a3446f2a2a060d42445f2a2a1eba63b3b03b99444f96a7f6a6f6a5fd9d553cbf992d9f9903443fd6091f1f1411e2a947dfdab0e2a90d96a4f1dfe0b0b033d2d8f030afe0afe0d418ffcfc05d90b0b1dfe99baba61551d84fb4410e3698f1a314bf440e642e82e04e31e0301e4698f2233e46e06e600afe8330563569ef383350fe50fe3911fe33dd881c1c11fe64bf3cafd11fe11fed1eff41141e50fe0068af1e11fe50fe50fe880e11fe2a2a6600e364bf51f0f2050fe50fedd30041140e53e35ae06e6697f08fe08fe0e7b447a7a9a9a55115997b69af205d7b7b649a45d49aca1e350557a7a7b7b644d2e1aca7b8e1a55117,0x2022ecb922ecbd7e92ecbd22ecb8a223e8a9220e8a3994146e2f9930e97b7b08fe08fe1e7bd0eeb0e7a3e98e7b3e7a8e97b7bd3e3ca111e93e36e930e9141140e53e351e36e1f50e0afe330e7a61e301e3d399a0a0a3d7f90a0a91f7f1e0acbcb0a996e1f1e299cbcb1e7b9039968df2a2a990d35000e92650f36adf9965bf957fe0cb9a37a652f3ab42cbcb1e6b7a93efeabab6bcbcbdab1e05fe9cb664f0e05fe930a96dff0e5c6dcf0ab00bfe0bfe964df00e0bfe539264cf31ad9abab50303d00bfe0bfe065a0e91e1b1e90032a4a5d8f2915cbfd52a4a425d7f01e2a8a950b290b5d6f3905c8fd5c1fe5d3f3ab0abab337a3d6f992e1f96daf3396d7f6d5f96abf9d91f6f066a9f2acbcb2a2a0eba9cb5edf0eba93b3bd5996d6f6d4f12df5c7f0afe330afe0afe335c6f9291fe35d259dfd0295c5fd55d9baba134f5c4fd5dbaba90339a9a46ccf5a5a9605546cff1ca5a5a1e9882e7a4112e521fe0e31e92233660e349a9a45e55e93d4f961e901e4a0bfe0bfe21fe21fe2e0bfe1e7cd7c7c2e857c7c32e21fe2e397c7c6c6f6b1f0e21fe0e9d933557a7a3d3f36c2f3e7cd0e3d36b9f0e31f5f31e90bfe7c7c2e84115e86e36b0f880bfe0bfe331a0337a6bff1e32dff3361e301e357c7cd1e50e0bfe2e56cbf5e93d2f96bef1e96bbf0e9d5530e0bfe56cbf50bfe92def7a395a032a60e5a951afe1afe0e56aff50,0xcbcb228a8a0ecb29d928a8a6aff0991fe29650f6aefd99]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1834 [0x8590d0473108608590d0317608590d04310808e82f504321080853d2f043210808b8590d04310808ecd5043210808532e0432108590d0cc4321085042a6a321085042a73175042ae2a32108bfd5043217504b9d3217504b9d2a32108503b42a32108501842a32108568042a321082bd042a3217085042a39a108085042a73108dee0850432108085042ae3210859085042a3108bfd085043210808504b9d32108608502a3176085042a3108082bd042a3210850cc42a3210856c042a32108590d042a3210813d538043210853804374d2108b1d5380432108fce5380432108538099d432108529d38043210850d2f3804321088c53803b43208c8d5380432108c1d5380432108d6d5043217d6d503b432108d6d5380432108504cae3217503b4cae321085380443e32108bcd538043210850c3804321085a8e38043210839e1d38043210853801846a2108b5d53804321085380c2e4321083953801842108195380432108ec5043217ec5018432108ec538043210850424d32175018424d32108ba38018432108549d380432108547d3804321085380404d3210853868046a32085386803b432085b5386804310843d538043210892d5380432108538041b32108504b3e321754e2f38043210852d2f38043210853804b3e321085042ad32175b538043175b581d38043108272f538043210846e5380432108538042ad32108,0x33d0850431733d608504310808509943176085099431088a6085043108085f8043176085f843176085f804310860850943176085a04317596085043108608b85043108390850439a10839608503173960850431080850443e32108bcd08504321088a085043178a390850431080850c04321083908e1d043210808e6e50432108085018439a10808501846a210808501847176085018317608501843108b5d08504321080850c2e4321084a085043174a08501843108390850184210819085043210808ba018432108c6d50184321085049c3217501849c32108085049c32108085680439a708568046a32080856804731080856803b4320860856804310843d085043210892d0850432108085041b321085043ad32170850cc439a70850cc46a32080850cc4731080850cc3b4320860850cc4310876e085043210880e0850432108085043ad32108504a33f32178c56c0432108656c0431756c018421756c680432108504853f32170856c0439a1080856c0471760856c0431080856c018421080856e2f043210856c0cc43210808590d0439a108]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 1769 1836 [0x4fe0acbcb2915f0f22942a00e2afffe706f99447f70bf0a0a291fe290d5b4f270af92314fe014fe14fe0e0a22dd1c1c3dcf14ff14ff2e3f14ff22705f2701f1c700f0b1e3bd1cd14ff1cd8a214ff1faf0700f1c3b3b447fd2d9004fe04fe242a2a11d5d8a2a2a4ad30a3d0e14fe000a0a7a30d7447f77605ccf0d9909223553509205fe6fef6b6b0e05fed8803344192ba6fdf2a2a0ebad552300993926fbfbaba0e2a6e8f1e12fe2a12fe3e2ad30032a2a5a5a1a1a2e2a12fe96e8fd1a1a1e5a2e900350e5a2e91e5a995a2e95a2a5a9410d9029d9942906cdf6f8f2ab322006b5fdab55050303929a336ccf2d1994290d902905203fc06c9f86eff2ab00efc296e7f0efc3d9fd0afe0afed1f9f4114fcd4e0afe556b4f08800d0e6d0d6eef030e0bfe066e7f6def6b4f8dab8821e91141e91e0bfe21fe21fe0e950e0bfe7e93d8f90bfe0bfe61e900e91f8f030bfe0bfe0afe6096edf0336c7f0dd0d197f10af10af3441e8cfe2990e2a0bbf0bbf20e2ababa0e920e922e90e414df20e8a432998a8a25caf02998a8a27abd1b1b0e5a51925e2a1e41e2a1e46e6f0e2ababa991e4caca1e2a1e4acb3441e8cfe2990e2a0bbf0bbf2baba6e6f2a2a110e925e5a2e4d451e5a1e46e5f500e5a549df1e4caca1e5a1e4a29226e2f652f5cbf6b2f2e8a28a7e2429221e8acbcb32998a8a26ddf02998a8a2abd6e5f00e5a56acf92,0x1b99728f0add8a8a1e5a1150e5a0e42e52e4d450e5a0e51e470e5a54a0f1e4caca1e5a1e4acbcb2e22ecb8a224e8acb720e912cb72bf0acbcb154f228a4d1e91272af726f153f228a0ecb448fd3cbcb9908fe08fe0e7bd0704fd995a5a0e1b99d0add78a8a0e5a11719f55e2a1e41e2a445e71e4caca1e2a1e4a30a10a0a337a6b6b33725f331c1c601f4e32232e7a1fff0e32afe880037ad833e83e0a4884e37330332e7a31e0a0e6bd37a41140e52e375e32e0a330e7a61e301e32cb6bd0a0e20a0a71bf0a0a3e0f152f152f1fef22bcbc0a702f1e0a721f70bf71af1fdf33701fd432f91fe3dd650f2e0a0cbcb299a31e0a0e6bd37acbbaba0a71bf423f7dfe2e9f00a3b2271cf71af1c1c3dff151f151f2e8f2230e1c700f3b0b1c99d151f00151f1fcf700f090cbcb294140eba47ef2d22fe22fe12fe12fe0b0b1c1c447fd2e7f2423f300a33003dd419f20a0a14fe0d42448f40ebad060339a9a4d52a2a12fe12fe01e2a1e14fe711f0014fe710f0a0a14fe66cfdd1e0a3defd14fe14fe2e6f14fe2ad70dfd1fbf40e12fe2a2a4a1e50a0a32e7a4111e52e30220033660e314fe0e84115e81e31e14fe330700a0a30e7a61e301e3d550a0a7a34a2a45a5a62a2a4ad550a0a604a2a140e2ababad5d3a2a2a4a5d1e2a2e50031e52a2ababa04fe04fe2a4a4a2a2e28fecb8a8a2a2a0a70cf91fe7dfe2e4f8a2702f14fe1,0x2e0b707f0b1cd15cf01dfe1c2c2ccb28a3e7f15bf2afe2afe1e8d2afeddd15bf00226c747f75ff5a1f2275df15bf15bf070bf75bf022747f15bf205f00761f028a0000fe00fecbd2294107d0cbcb2994d42afe746f3e6f15af2afe2afe15afcbfe55dcbddcb6cd4cfeddddd91fed15af091fe075af0746f75cf15af00dd7dfed02dd75af20e0a5d502d90303d2d0e0a3758fcb8a8a4b4b758f751f224149a522f0dd746fddd22746f1e6c0a0addd650f0a0a745ff2fe3e4f159f159f203f159f22743f2650f1ebc521f4fbf0a710f0a71bf73ff73df738f735f882afed2200fe747f2afe66ff744f41ff3e3f158f2afe2afe158f22742f2725f3721f2afe3371af734f0e82afed7dfe3cfeddd158f00747f2afe158f202f8a22e3746f3cfe0dcbcb299414d2294117d02afe66ef3e2f157f2afe2afe157f201f3720f2afe0e388cbcb6c0e00fed886e7fd157f06e7f0419f0157f741f1e3746f6c6c0d50d230dd0a0afcfc6e7f22fe22fe98ddd2daefe10bf10bf30507f0073ef736f0d9d41300a14fe14fe0614fe14fedfc14fe41141efc1e14fefcfc0a0a2e14fe1efc880a0a3e1fd14fe14fe6d6060d0db6fed300a0760ddd6e7f2d0a9200a0a83ecb6afe4a2f0e22ecb8a1e25e8acb720e922cb66df731f0acbcb156f228a42d1e9224a1f730f72ef155f228a8acbdcbcb1d3cbcb9908fe08fe0e7bd070ff729f995a5a0e,0x3ecb8a0e21ecb22d4ecb1d12cb780f77ef28a12d1c28a112afed761f2afecbcb00fe769f22afe2afe671fd670f3edf160f2afe2afe160f209f160fd722f2afe432fd88773f6c6c210f8a20e3769f77df77af160f0750f20ff769f2afe77cf779f15af0d24cfed1c28a001c732f5ffe5ffe5bef1ccbcbd670f0e3b5c5f3ecfd8fed8fe2edfd8fe208f0b0b3bd3bbaba772f74ff0b0b3ebfd8fed8fe2ecfd8fed8fe20ef207fba0b709f55dd5ffe5ffe0b0b1c1c777fd8fe5c5f0b604f0e0b20df51c5c5f778fd8fe0b1b1b771f74ef1c1c3eaf15df15df2ebf15df15df20cf206f1b1e1cdddd991c0b776f15df1c1c22770f74df603f4a3f22d28a1e20e371ef708f01e2dd22ddd775f8a8a0775f0774f020bf5c5f1cdfffe1dfe90b215cf15cf20af]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1759 [0x88a568043210850c68043210856801846a275680184721086568018321084a5680432108195680432108504a3d32176ca568043208ca56806943208582d6804327547d68043275b504731765b504317395b504321085b501843210857e2f043217c4d5b50432108504b33f3217762f5b5043210865b56804310843d5047217643d504321083943d504217072f5043217692d5032175067d43217692d56803210892d5b50432108568067d4321085041b732108c4d504321750476d32176de50432179fd5041b217504dc216504dc3217504dc1b217504dc1b32108503b41b3276501b321750691b321739501b321750181b3217c4d56804321085680476d3210856804dc21756804dc1b2108656801b321085680691b321085b5041b3210813d085043210808504374d2108b1d0850432108085043773f21088b085043178b08504731080850475d3170850475d731088a0850473108b3d0850473108085043ac170850473ac1080850a1d473108e808547317e808504317e80850473108085473e917085fa04731088c0850473108085099d43210808529d043210808f82f5043210808503b4731088c08503b43208b0d08504317b0d08503b43108c8d0850432108c1d085043210825e503b432108504aed3217503b4aed3210808504aed321086085046a310868c085043108608503b431080850460d31760850460d3108,0x396ca503210839ca506932108ca5049bd321088aca50432108ca50c0432108ca50184721086ca5018321084aca5043210819ca504321085049ed321739582d0432108582d018432108172f5043217cfd582d0432108504063f321751d2f82d0432108549d0472176549d0432108549d018421753e2f0432176547d032171dd50432176ca547d032108ca1dd50432108547d82d043210850404d732108cfd504321750493e32175ee5043217504c9e3217504c9e04d3210865004d3217506904d3217cfdca50432108ca50493e321086ca5004d32108ca506904d32108582d0404d32108a4d5680432713d56804327504368d217b0d568043276568046a320865680473108656803b4320865680460d32085680994321085f86804321086552e043210850d3d432175680d3d432108650d3d43210856806946a3208e6d56804321083c568432173c5680432108568420d3217504fbd321756804fbd321083965680321083956806932108568049bd321]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 1933 2130 [0xd11e43a0e1d5a4a42d41b1b3a245a5a7b4f500e5ad5a2bfeaa4aa4aa47b7f7b6f40eaa447b3f55434d335541eaa1e166faa09fe1eaa2e09feaa0e4344166f09feaaaa4a2d7b2f50165f5a5a4a1e42d4d044164f113a1a1ad4dd8a0e5a1b1b1a1a790f411717fd99270d02d278ff923553357a9f6b6b27a9f41ecb2cbcb759f221e163f0e28a8a0e2cbcb22ecbdd1ecbd2cb1a163f240e28a4ecb758fcbd2cbcbd2ecb2e28a8a2cb2cb0e9ad22cb21ad0a228a0e9a768f798f2f5f0d26cd0a28a00757f1a2f4f03cfe3cfe7dfe7dfedcbcb7dfe1e4cfe768f00fe0e7dfe755f605fd3effddd7dfe7dfed212fd7dfe553cfe3cfe756f768f1a8a22f3f0e000fe00fe79dfd0a2f2f00a2efe2e1a754f1ad1e1a2f1f1a162f162f2b723f1a64cf1a579f716f1e1a880a753f0e0a4a5f3eefd0a0ad211f0a0acbcb22605fd0a64cf5c5cd1a672f0a64cf2f0f3efe3efe5c5cae1a752fd4e1a2eff0a161f161f2b4e0a715f64cf0a91a2eefabab20797f0acbcb28adcb99230144178bf2a2a278bf4cb793f0a792fd228a00a791f2410e2733f0e8a28a2272cf221e31e2d792f22d1a1a6e8f06e8f047ef0228a0e420d49a9a32d92030326e8f1a5a942e2ad5e2a300352e2a1a1a0e12fe2a2e12fe2a45a5a2a12fe6e8fbaba751fdd228a2789fcbcb00e28a11cb02e28a8a04ecb6e2cbd3ecb8a8a2cb2cbd3e28a2cb781f77ff28a1,0xf1a1a674f1a652f0e40e28a8a21a5e47cbf1a1e27d7f7d4f608f4abf0e8a28a1e20e31a1a00e2d22d7d6f22d5cbf28a00e40d502d28a01a1a3ddd8a8a2307c0f00d1a042e34e44e39a1e6b6e7a0e1a27b4fd428a0be1a1e52a2ababa1e1a12fe12fe1e2a1e4a1a1a7cdf0e5a27cef7b2f169f228a8a4e42e3731f1a1a330e7a4e1a221e320e30e7b3883356604337a7a4438334dff44e7a0e41e80e3d1e31e431a1a331e7a3e7b3e311772e300730f1b0e3a3e1b0e020e02e1b1e0d5caf061a1a2e02e17e0729f1b607f052e1b4e02e67cef1b168f060e5a0e4d1a1a7cdf8a8a5a5a0e1b41d1b50e1bd13a0647cbf1a1a331a1a37c7f7c1f515a605d57c0f54aaf0e2bfe5a55445111e5d350e01e51771e5a2e2bfe1e5a0e50030e57bff1e5728f500e5a54a9f0e2bfe2e5a550e82e7a2e43e5aa1e31001e6bfe660e30e31fe0e42e50e31fe2e500e31fe54a8f44651e31fe1e4a44aaaa2e44eaa2e81eaa7c6f0e57c3f2e31eaa72ff556ebf3dd335538e09fe1eaa09fe09fe6eaa0e42e80e45e87e344339a031e09fe2eaa0e09fe1eaa1e31eaa57df42e50e40eaa3e57bef30eaa54a7f1e09fe1eaa0e4aaa55430e457bef444aaa7a33a10e5dada52e151e3c2e15d06e5d8572ef3e2bfe5a52e5a2e5d521e5d0e504e5d35110e5150e151e3a151e11e500e5001e455efe5efe2e5112e4d0e50e4d14dd1e4d11d1550e4673f0,0x55001e811550e1a0e1770e3a151e12a4a19ba2a2a800f501e2a12febaba2a4a0e47114113a2d2a2ababa0e920e47e8f41e9a220e4c24e1a9a9a2e54fe7fdf0e3c60af140e11e3c44d2e3c770eca1e12e1a8e41e08fe47fcf1a51a1a330e08fe4676f44d44e2b16ff2b4411733f2e1a10e48a23e41172e54fe7e7fd028a27fbf449a9a8a227e6f303d07c7f16ef0e2617cbf7f6f2528a223a27daf558a225528ad147d9f80337c5f34d4d3a4b4b6732f7d8f0b7cff7c4f41140ebadba16fe02d000eba7bfe7bfebaca0e1bd7edf7e5f5e1b300330eba609f4acf53e7bfe1b7bfe1e1b2e7bfe45a5ad13a1b7bfe02e1b641b7bfe1e17f4f7f0f013a230053c01e3c3040e2ad0e17ddf2a2a000e17b5f0e1d0e3a1e13ad5e17ddf05d0642e10e5ad112e71e17ecf11e75a5a003e1d0e3a171e13a3e5a443e50032e56e151e3a5e140e1d13a7d7f88016cf04a4ad25022d30053c03a3a3013c3c800550053c067d6f88005d064143d413a7d0f007c2f41d1a1a0e0dfe3c3c06d47e7f15e414e2f1e40e140e11e3a22110e47e6f227d5f84337c1f07e2f16bf4b4b6dd27d4f80887e0f16af4b4b67c0fd7d3f807bdfd064147d2f8413a07bcfd0644e13a2e4d0e11e47d2f22d1e4aaaa7b8f11d113e4675f3e1d11443a3a5e127dcf8a8a299dd722e3a71a1a222e40e12e1a921ecad11e0a4411d2e3c1e21e3c0eca1e14e1a7d5f7d6,0x625020a0613005500606411993d4d1a1a0dfe06808f223d0807f06d2800805f068006199804f8406113a3a0e4d1e1804f22d1e4d1445e10a0a1e43a3a5e1099329033d90922e9881e7a5e7b3e38e9800fbaba96e1a00e1ad32e53e91e1a2bfe2bfe1e5a1e4a99802f0e2a0e42e36b40e0a5e1a1e6b0e0331e7a1e6b31e8603434433ca8fbfb881efb41e0a0e44e31e4334e7a336b40a3e1a4e31a1e6b6e7a0017dcf1c0eba1e85001e63eba1e01e90611000e17dbf1c1c2e3a4e17e0ba0e2a0e02e627dcf50644197dbf802fbaba650eba99d2a2a0eba920331a1a3801f0e1a2a601c1e12fe2a51e2a0e53000e50b3e2a2e12fe1e2a0e50030e52e2ababa0e12fe2e2a0e52e30a0a41e7a1e0dfe1e52e303e0dfe660e340e80e47e88e4330700a0a1e4631e20fe2e32e47a33a15d02e5881c5500e12fe2a52e2a0e5440e2a1e9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 1675 [0xe1d04321795de1d043217ebe1d043217a4d50184217b1d501842178b501842178b50184721085018475d217b3d5018721750187ac21750184ac217e850184217e85018472108501847e92108650186a217650187166501860d3210833d65018321088a650182176501833be210865f8018321081a6501832108500918321765009183210859650183210865a01832176501847175f8018432108500918432108501820d3217b5d0432296f5e50432176fe5043217c52f4a50432108598e043217c6d4a50432108ec4a504321084a0bd0432174a5018471722d54321622d50432175464d321639650182178a501842171950439a210819504721719650321719650432108195069321719504e23f321089cd19504321085046b3217195046b32108ec19504321081906d043217195018472108196501832108194a50432108501846b32108eb19501842108504cb39a2108504d0d32650414d32176504cb3210888d54cb321750184cb7210850184d0d32750184d0dcb32085018414d321085018498cb210865018cb321084a504cb3210819504cb32108ba018472176ba01832174aba04321719ba043217ba04cb32170184320b650434be2176ca50473108ca5099432108ca5f804321086962f504321082dd5043217ca2dd5043210862dd50432108e6dca504321083cca5432173cca504321085041ae3217ca5041ae32108,0x504a9e32173c504a9e3210850420d6a321085041ad326504f2d216504f2d32170420d3212973a0420d3217a90420d3217506941ad32750694f2d217650420d3173965060d3210839650992173965f803210839500932173965009321083965a03217395f80432108395009432108395020d3217b5e50432177ee5043217504023f321751ed0432173951ed043210839507f2f432108aee50432175044b3268a5044b3278a5044b321088a504321cd78a509942178a503ac21752b0432178a52b04321088a5093d4321088a27d043217395044b32739509942173952b0432108395093d432108d4e50c04321086ad50c043210850c043215ce0850c0439a2108650c0321777d50c043210850c043213ce0888d50c043210850c043278d1084c5043164c5043217395041fd3276ad50b2e43210850b2e439a2108506f2f43217396e1d032178a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 2060 2676 [0x6832f80e0670efcd30d0a0dfc71efcd81af005064eef00144224aa6afed703a3a19e482ff9915e4de71e92e48eca215f2eca4114771e1afe82ef959905e92e73f0f91afe1afe2e9214f1d2d53bfe3bfe1c60213fd775d7062e9880eeb0e91e80e9004b82af73ff57fe57fe3828f5b5b99b8d660818f4d44827f112e4825f990e3c4e467af0e0a823f710e40e3aca1e1817f114829f10a0a823f67bf1e3a19816f03826f00bfe824f90afe99009815ffbd0e5b4eef2e609814fd1d8d08fc0eeb0813f0e0a1d8d00eeb887fcfc88061d4eef0a679f0e63e064b0e8821f83e32e8b81df88222e8222e3743f8d33509f081cf818f0e0811f3e4b68fe1e01e4bd885e4b2e0742f808881bf813f0e0810f1119bf5e0882b2b507fdd0d1e4bd0e85e0741f8080504f0080ff1004e11e02e81e4b008873ef86eef8a88110dd0881e0502f0e080ef10e066fe3e1d226eef6e0502f0e040fe40fed110d2e1d1d73ef22d1e0aaaadd4e0880e0678f3e080df10e046fed0e06e12e0d2e0d7e07e1d00e4b1e06e1740f886ecf1e0677f1e0501f1e0d0d0e09e451a1a04809f0a0e05fe6b6b443e2b171f2b808f22300801f061913034d3361c1c2aba16fe1b0eba61b9baba7def1c1c0eacfebaacfe6eba300330e1bba0e2a0eba2eacfe197defbaacfe51eba6baacfe40663040e3a1e17ddf2a2a000e12e3a7ddf03a3a1e12e50038e3a8e13a,0x8826fe26fe3cfe4fbf863f0684cf82cf3300881a82df016febad85bf0338884af700a84bf7d21af91b1123fe23fe0e0a1afe1afe1e0a1e00a2e123fe23fe03e0a849f00a0e01e60e06e1d08ee674cf1a1a6f7f1e403ee16e40e1474bf1e1a4e17e08776f6f1e0111e82e3a4e1d226f6fbe04113a113a3a8749f88411406e833220fc881eeb5e885df9d1824f8006fc0e885cfd832f023fe0671e0748f8081104e17e08d8d0e6334b4b2e3517f835f4e8b81df001ebb2e873ff0e81e15e006ee3ace11efc9e01e11efc1e04e3a8e11efcbe01e15e0ce704ee0ce6ae0747f54e155d00e3a01e50e05e50e0746f5053e8bd44e5233d0e3fcdd06846f1a1a224113a00854ffc84dffcfc745f0efcdd0637f50df03f4f173f173f219f22842f1efc1a1a0e9b50df0e02283ef173f173ffcfcdfc3bfe744f1efc883f3f172f3bfe3bfe00d0a0add172f11841f0efc1e82283df172f172f0a1adddd0fc0172f218fdd06845f202a2a4a4a1ad50efc0881e0d00a00e61e22e0d2e06603a3a40e13ad40e13a3a7bcf113a3afcd2efe2efe4114fc6f3f1e2efedfc50500efc6eff1efc0e83f2fd2efe2efe6060d217fdd0a01efc6f3f22efe83bfdfc6f3ffc0afe83afd06c9f80620dd0881e050af0e0d1004e1d22d6e050af3e6838f835f0efcd00173f81cf834f57fe57fe35b5b06d00e8172f81bfd833f57fe57fe8860add088fcfc880,0x6bfe30e13e5aa1e30038fe3351e0501e7a1e0dfe1e52e30013fe330e4b3e7afe7e8f7afe532f2e7afe4e4b9a9a3e89a87bf3e48fe530f5e48fedd2e9ad59a48fe48fe444b4b334b4e8b759f4b8b52ff44d2e8b1e4b44002e8b4d0e43387af1a227a4b4b2c0645e81e8b0e21e8b4758f8d3352ef43e7a1e4b1a4e8757f1a1a31e8bfafa5e3d3e26fe6e3756f831a1a2e7a442e5bbbb1e3755f55334e7a57fe57fe1a1a57fe753f57fe57fe638f60cf52bf4fdf529f839f82bf3f8fdd21cfd822f440e25fe57fe57fed5d5d57fed33879f1a1a754f352af856f2b24fe24fe0d1a1a4bd057fe57fe878f1a1ad09752f528f855f602b00e84e12e4b7e7f751f8d881eeb221e185881a1a522f86df13ad4b4b38b1e4b332e6c808f4b4b7e6f3dd33854f838f828f422f663f7fae53fe2821f3e53fe877f4b4b876f02ebb26fe3cfe872f871f521f870f86cf86bf869f867f2e53fe7cfed801e4b62d215570fe0600750f880eeb0085586af55dd0e50e0288d2e500d0800560177f2b00886d74ff853f08801a0ba0ad5a50a865f87fed14f5f80d060ad0a0ad89fe0a0a85bf001e0a850f836f0e0a89fe89fe0a0a837f2e0a3f6f175f0a0a175f820fd080884ff074ef852f1bd0a864f175fd2a5def55d060a1e4bd88113e874df808851f0e1d2e0223e0882b2bdd660e8b1e30e8b2e360bf4f7f084df0053fe53fe1e0eefe0e0221e0,0xe00e41e62e0dfed226fafbe0be45e57556f9f44eeb5548fe48fe1e4551e4ddd0e2d6f9f0e4115503e4ca2e71fe5d77fe77fe5178f178f48fe33017af17af71fe71feca0e0a0770e317af903e82e64112e5be09e41e51e485af2e476cfd5d5d5e435531e82e48eca21ff2eca3376bf1e84a1e58c0f332c2c0e38baf38b6f38b4f33caca1e34a062c2c48bff2c2cca3376af882e7a42c552e38b9f38b5f30e2c3a3a0e300769f882e7add4e50e08b8f2e3768f884e7a0e03e311fe859f767fd766f8bdf6d8f3355411400899f22d00e11fe33550e33f9fd11fe11fed21ef6060765f05ddd3378b3fd05764fdd11fe338b2f900763f882e7ad2c33e2c2e3d3d30e652e3762f5351e43e585af331e40e179f3179f3890f33caca0e352e3761f50501e6006e51e00e3760f5005859f33039988ffd0e0a0770e388ef9897f55d00d02d006896f0e1a11a0d0ddd110895f55894f1a1a2244060075ff8a0f001100e200e8004e6d00a0a0e09064189ff24178fdd0d01405a3f89ef2475ef893f550d0211fe0dd0dd0d5a0f892f556ce080afdd7e9f7e003ee6dddd5e0d75af892fd1e0dddd7e075afdd6f8f06e641147e011fe2551e052e30a0a0e44a4a4e81e40e3c77388df33caca0e311a1a0011442240641147e03e706e60075df0e2c1e00e855d551e2c03e50e0502e4a2e2c52e075cf50502e7ad2c33e2c2e3d3d38a330e82e7ad,0x4114e83e0335e06e60e0550144339a9a4117f0fd7116609e41e55e4de71e92e48eca223f2eca1e7c0afbfb2e81efb8cdf1e21fe2e35e7004e7663fcf08d1f3e7cd0e3d08cef0e0222f01e70fbfb2e84111e8be302e0a5e068cff1e02f6f1e65e01e1d4e6d992e1442e92e6d60e9d3e697e17eff10e902e9112e3a442e92e0d0a0a000e0a06e2bfe3e0a0e62e07e62e1caca2e52e0d051e0556e2bfe02e91e11e0da55e00e51e3c552e3c41510e511553a3a110e3a227f3e103e52efb8cdf56e350055002e7a226f3e01e5d05110053e102e1c0e00e61e5221f005e5062c2c0e06fe33773f880eeb0e0558ccf3e58a9f2e5772f077fe77fe1eba0a0a1e077fe77fe553fbf17cf0e0a85bf0a01e0a891f17cf05771fd58cbf17cf051b1b00770f0e2c1e00e855d6611552e0522e01e2c077fe77fe030baba16fe85bf055d220f00e77fe1b91e52e0a7ecf552e01e63e00e0a2e51e1a002c476ff1a1a2e643e1a7e01a776faf5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 := dS 1732 [0x32108509946a2178c509943210806e509943210830d504321730d509943210850994f9d3210809d099432176509946a2108650994717606e50432108650f03f43210830d6504321086504f9d32108609d0994321085099460d3210833d50994321088a50460d3210865044b32765044b32108652b043210865093d4321085f8046a321088c5f804321085f803b43210811e5f80432108552ef8043210805d504321705d5f804321085eddf8043210865f80473108611e504321086b85f8043108605d504321085f80460d3210833d5f804321085f80994321088a5f804321081a6504731081a50460d321081a50994321081a5f8432171a5f80432108650462d327650462d321086504a0d2176504a0d32108500946a321085009473178c500943210850093b43210850f8e43217650094731086506bd432108650f8e4321085009460d3210833d50094321085009994321088a50094321085f8009432108596504731085950460d3210859509943210859509432175950094321086504c9d32108650456d3210865a0473176e5d0432175a0994321765a0994321088a5a0432175af804321765af804321081a5a0432175a0094321765a009432108595a0432175069374d217b1d50694321085069436fd2108fee504321765f8069431086500969431083c5046a321083c043212973c3a0432173ca90432173c5040ae32108,0x8a5043e9210850a1d43e921088b5fa04321085fa43e92175fa043e92108cfe5043217eee50432175099d47217529d0473210815d50431615d5043217582f50432175029e4732108509f2f43217503f2f432175043abe217b0d50473175069e4321750ed04321725eb0d50432108d6db0d50432108c8d5047217a5e5043217c1d50473210850466d3217c1d50466d32108d6dc1d50432108504b9e3217c1d504b9e3210865ec1d50432108c1db0d50432108503b466d3210850458d73210850424e3217504c43f3217503b424e32108b0d50458d32108c1d50458d3210813d6503217650374d217b1d650432108650436fd210865043473f21088b650473108b3d650731765073ac17e865047310865043e917650473e910868c50473108c1d650432108650458d3210897d5043217650460d73108bfe65043210897d6504321086504fae32108539d04321733d650473108650313f4321086539d0432108650cf2f4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 2263 2180 [0x84e32e7336e7a86bf031c1c0b0b614f2fef231f8eff0e0a8dcf17df1b10e1bd1b1b641b41e1bca38021e80a30a0a337a1b1b0e1a1eba77ffd71b91b2277ef1bba1b9d8ccf0e89fe00e80e11fe77dfd7230f91b86af5577cf22ffd1b11fe1b9baba1c612f51c1c5522ef869fd2fdfccfe0afe3030ec060a2a2a0e4a5e1f5a5a3a4a2a5e0f5523fe0a06d7fe554aff407f4a4a2fcf3e5dd2e51c4aff22cfd1b91e2a62a552a2a5a5a2aca0e35566085330afe0afe337a3e200867f2e30033d611f0220220e0220e35e0228dff8dcf66000e22e4a866f0077bf24a011efcfe1e01e2008e5f04a0e01e4a8e0f4a8dbf4a0e62e00e4b0e34e4b4e377af8033dd34b4bd0e02e27fe3e03500884a0e27fe556600779f0e2c1e0d2c33e2c2e3d3d30e6ba778fbaba551eba00d0eba3300330eba55babadba16fe4eba777f501eba551b16fe5d5865f54aef5a4a4a5a55d5a50e11e5d350e01e51b533fe4a4a1bd8cbf864f5e1b30031e1bbaba4adf1b1b5610f54adf551b1bd1b94e1b00eba776f51bba559775f2a2a4a4a2a51e2a0e53000e5ba501fe4a4a1e24e11e50e13af351e3a3e048fe8d9f8d6f05fed550055005057708d8f708fe1e2a2e01e66e2abe0550b0b02fe02fe225fba2000e5224f7057f4fdd11649a9a41e1d663e17f3f17f1f2a2a1e09e2a7e61e12fe004e18e12febe01e12fe001e10e06e12febe07f2f0e16551,0xe3a333e5875f852c5785f554b4f7cfe7cfed0e4a23df4a4a338c0f354e7cfe2c0e58fef58edf58e4f4a4acaca0e4a2c2c874f2c2c40ef4a062c42c2c48bff0e7cfe9a9a2cca873f784f5055023cf8b8f11fe5511fe11fe0a0a8e3fd05501c523bfba770e58e2f9dd339a9a4baba16fe111b1bbaba16fedd001eba16feba445af0eba16fe4ba459f1adbad11fe7cffba902fbaba16fe311fe33783f811fe330e7a307f1e34111e84e30e11fe3e3811fe3306f038811fedba900f0871f616f0338dfe0b0b305f239f11fe0a1eba64babacaca0eba615f0b0b238f0b0b8fcf452f1c8e1f17ff8304f82005311fe37a7a0e11feba781fdd4111a1a1eba16fe780f11b1bba16fedd088030e11fe16feba05dba0aba16fe870f1c303f237f8fdf0e0a8dffc2fe8faf230303b065a5a95a418f5f42a2a3ad50a0a236f95a8f8f4b300afe06d540cf4a4a302f7e58ebfd2e51c1c235f8f7fba8f4f11fe8e9fba16fe5d2e586ff5a51c554b2f4a301fd0e4a234f4a4a55d445455a0e5d7758def4a4acaca0e4a1e5a40bf4a065a45a5a45a5a2a2a5aca337c2e5881c554b1f40af4a4ad55233f4a4ad7c7c50e30a0a0e5d7758ddf0e4ad0e4a1e31e84a300f60880a0a330a0a337a86df1449a9a40e1b91e1b0a0a86cf0a863f01e0a1a1a222e0a60df2e0a408f0e17df2fff0a17df17df228f1b1b11e1b910e1a0ebad71b1b980e34111e,0xfed7759a90e70fe670fe39a4c2287af7a22b2b200d062e1a31e1a30bf0e31e06220e3cfe1e3d01e82e1a224e1a31a331e1a221e330af332231a02b2b7a879f361bf309f2b2b579f04efe4efe1a00d0e1c1e4efe08fe08fe1c001c08dfe8dfe330e8dfe1c61af60ff0e1c410fd1c1c8dfe8dfed2b241f22af2bd1c991c8ecf8e8fd2d3efe3efed0878f1a0e3619f60308f2b1e0a8b221e8b226602a907f8f2f0691cf555a5a0e2a551e5a2a2a906f7061e2a78ef2a1e4ca3e2ad2e2a1e42a2a5a5a3eca2302877f1e262130e8437a5566000e2c2a902f8f0f2acad555a5a0e2a551e5a2a2a901f75a90eba78cfbaba44551e411d1eba0e4330eba3e4ca2eba876f221301122635330e86043344337a78af511eba4ba55ba1b1bbabaca10eba1c51bba770e51b90883e31133110e34b4b7fbf789f8d333e7a1e4b6003370fe70fe33633caca4b4b34b4b6fcfc788f0efc3340ffd0afe0afed229f4114fcd9e0afe55d0e300d0e6d01e8d910fd003323fe7064bd03fc2eeb0990ff0e4b0e34e4b4e3787f8033dd34b4b8e5f002e651e4b55037a4b4b33220e31e6c617f390ef330e7a240f0e3221e388008fdf8eff37a4b11e4b644b4bcaca0e4b00e4b69a37adfc23ff900f8eef8e7fd845f005a5a4a4a0051d082ef5501c6023ef050afe0afe8fff78e6f93800884a8603667cfe308470fe70fe1e4b63a13a1559a0688640e06f,0x2cd55798f6030df1a08fed332b91d57fe57fe8dfedd760cb7a6b6b7b37a2e1a330e8d1a2e30e1a2e36bd880a1ad7a330cf43e31e7a5e2c4e3d772e32e1a0e19e1a7e10e41e35e1a221e3797f1a1a343e8b1e4b930f1a1a331a1a8b8bde16a3fcbcb683f8e3a02ee1dcbcbd1e191bf78bfbacb4e1cbcbbabad1e178bfbaba6fdf4e3a6e130031e140e2a5e1430e46e11e84e30e42e30331a1a31b1e10e90031e13e70e3a4e1882e11e85e33e46e7a1e4be0796f1a31a1a336e67e1a1e0244331e1a222e37e00a0a6e1a1e31e4b4795f88d7336e61a794f1a1a5eff543f0e1a446e1a330eba2a2e1a54fe2eba0e1a192cf2a1a1a92df71e1a3e02c4793f881a1a0e65e1a3e00e30e2c002c4792f882e644e1a4e31a772e31a1a2a92ef1a1a331a1a30e2ad2e2a6fcf300391cf2a51e2a6fbf2a2a1a1a0e12fe2a2e12fe2a2a6fcf26fcf2a1a1a0e44e82e032e06e603030e00e1a192df5a5a0e2a41d2a71e2a12fe40a1a1a331a1a31a1a2e5a0e900350e5a2e73e2bfe5a2e95a44880e41e86e30e75e4aaaa5e092cf92a1e5a911a1ad5a5a2a2a1a1a441e10e34fe7fdf790f70fe3e34fe1e0909f5ccf063e2d0e00e70fe880e23e34fe1e06fe78ff55d0e34fe222e34fe0e50e06fe0e80e5908f0e587bf05fe91af9a9acad234fe34fe59ad505008]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 := dS 572 [0x504123f321755e2f04321750433fd2175c8e04321750437be2175d8e0432175043bc165043bc21750433e32175043a73f217efe5043217504abd3217542d043217504abd732108542d04732108501f2f473210850439be21794d504321794d50473210850473b73f21088b8a504321085044b732752b047321085093d4732108559d043217b3d8a503217559d047321085082e473210852ed043217043ac2129737e043ac21738e043ac217a9043ac2178b50a1d43210850a1d3ac21722d547321722d5047321085464d7321750464d7321088b72d50432108e850e2e43210850402d3217e850402d32108e88a50432108e850a1d432108e872d543217e872d5043210850402d732108504321d26a5d50432175047321d27a5d504732108]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1994) (nx := stop_x_6) (dH stop_P 2364 876 [0xca7a8f0e305fe9a2e05fe08fe08fe40a1e05fe0e08fe0a0e308fe7a2c40e4b8a3361ae1a6e37a7f1a1a331a1a0e331bf4e30e7a7a6f0e301a1a331a1a031af01a1a331a1a00a0e3319fd4e10a22ab8e06e60e1a3eeb4e3947f33925f1a1a0a88bcbc1a1a3318f886f0a1a1a331a1a31a1a317fd0e37a4fd3341130a30e07e35336e7a4e06fed68e1ad1e62e06fe0e4a4e7a06fe1a7a3f1a91a1a7a9e1a8a0e1a4e37a2f535530e06fe3e37e1a3e06fe4e37a1f535531a1a63e351135e023354e37a0f535535006fe06fe21df6e3946f944f7a4b4b2c0600e8d3e33e1a8b8b1e8d11889e30e6316f5e0d8033621f937f379ef8033621f937f3315f2efe1a1a331a1a38b8b1e8d112e8dd0a0a033940f77e30e6314f4e60e0240a1a1a331a1a30a0a033940f73313f607a0e7b96b882f623f621f3afe2b01a1a541155442e53e8efe5d2e5881f8efe0e579af505511fe54b6f412f4a8efe8efe61e4a01e4a244f4a4a05fe1a1a57fe880f33afe622f35fe2b2b8efe500e1a05fe57fe332b35fe8dfe8dfe938f79df3621fd312f0093af31e7a882e31a1a936f31a88311f0a0a934f2401a1a331a1a01a87ef1a1a310f62b2b9e4d99d5e4de71e98e42eca243f2eca551e0a411f4a4ad554112e530032e7004a4a660e4ade1a91ff1a1a87df93bf1a1a939f0a1a1a684f71a1a935f1e430ff3e2bd2b91ef0e1a30ef088001a1a006,0x7e1a3e9a4e5755d3e4c1e9a1e4a1a8ae1a335504e4c2e83e1be00e9a7fff7b1f70fe7d76fff62df5e16e692bf4e1d226fff1e05e14e02e62e9ace37aff535535336e7a92af2e31e9ad226e30e9a6e7ade9adddd1e9a88cf2e9a7a9f94df05fecb1e9a63bf62bf589f4b9f00ee4c0aee9a929f05fe05fe8daf50509a88bf7a9f05fe05fe6fef05fe05fe88ae4c4e9a2e52e9a48fe48fe1e9a88af9a0e5055454b8f3e4c1e9a0e4abe9a59905e76e4c9a55772e4c1e9a2e51e9a3e70e9a2e4c0e30e42e53e450e2c0e5442e57aef5755d63af51e4caca1e2c1e4a6b0e46b44888f447adf3e6bd2e6b0e4335501e4dcaca44ca2e6b44330e4b926f0e1a2c606b6b41a1a0a22330e6bd6b0330e6b1a1a7b4e06fe0e35e06fe4e37abf53553531eca1e06fe3e34887f0e05fe7aaf05fe05fe33628f585f1e4ca2e05fe9a9ad1e05fe0e4335503e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1852 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1581 [0x50448732108bde5043217e0d50448327504c8326504c83217504c848327504c848321081a5043217504c93217504c9483210895d504321723d504482175049821650498321750498482175049848321088c5044832108503b4483210865044832108506944832108395048321739504483210850184832175018448321085680448321085380448321085a8044832108f9544832172850483217285044832108f1d044832175d80439a21085d8046a321085d80473210865d80321765d804321085d80693217ca5d804321085d8680432108085d804321085d83804321087a5d804321085d8a804321085d844832175d804832175d804483210821e5043217542e043217b8504316b85043217b85d804317b85d804321085d804384e17551d043217f0d50432175b2d043217f95d803217285d843217285d8043210888047321788604321788069432178839043217880184321788080432178838043217887a04321788a804321788f90432178828043217880448321788d804321704db32160ab4321678047216678043217780694321708780432177838043217f9780432172878043217780448321778d80432178904321658047321765803216658043217580693216580694321739580432175801843217085804321758380432177a5804321758a8043217f9580432172858043217580448321758d8043217fb043216,0xf95046a32108f95047321086f95043210839f9503217f950183217f95680432108f95380432108f95a80432108504ed43217862f504321750bb43217f950bb432108662f5043217505bd43217262f50432172850439a2108285046a3210828504732108288c5043210828503b43210828650321728650432108285069321728506943210828395043210828501843210828ca50432108285680432108280850432108285380432108287a50432108285a8043210828f954321728f950321728f95043210850452d32172850452d32108a7d5043217a7d2850432108504493217285044932108595043217592850432108504d9321728504d932108eb5043217eb2850432108281c0432175044839a2108504486a32108]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1852) (nx := stop_x_7) (dH stop_P 400 7616 [0x1f00e4fe0dd09e2195f12ee2d201e27e06e27e08e23e0e0fe07efe2e0d0d4e10cee01e9c9e0d9e01e9c7ffe55eafe4e088fe001e9cae0ae9c0e020e0d6e01abf0e01b2f004bf0e06e12e0d2e0d7e07e1d0e021e06e1cafe88b4fe1e01c8f1e0ddfe1e0d0dae1194f3e04e5bfebefabe2d2e2d2d3e2d55fe55fed6e2b3fe204fe55fe55fe1c7f04fe8ffe04fe19cf9e2c5fe2e21bfece2b3fe2dd1e55fee5fe04fe0d1adf04fedd004fe10ee2d60fe60fed1e2b3fe3e21d0f60fe60fee3feb2fe9cfe1a1f19bf6e2d2dd1e60fee2fed0dc6feddd0dae2dafe2e21bfebe21e0c5efa1e0cdd88d2e01e0c04fe88d2efae1fe331b9f04fe01e0c9efa4ffebe0cd82828d8fae1fefa001abf8d3008efa1edb5efadfa1edbdd88d01efad01edbd88de1fe2efa001b8f1a0f05edbd82328d3fadfa001b2f3d32e01edb9efa2dfebefa1e15e03e1d3e06e104fe048f04fed2e01b7f6e14e005ee1d0e02be06a7e05eda055d1e1d0e5d2e01edad55dd00d0d0dcfe5007edad9fe2eda19febedad52525d5dd1e0d56adcfe50e01efe1efedda5e6a055d5e6ad6ad6ad52525d5d5fafad0e0dddd3e6ad0e5d0d0e0d0dcfe19fe51e6a04fe55d04fe00d2e0d00af09bfe07e6ac4fe2e6a19fed6a6a1efe3e6a1e19e0dae1d046f046fd6e0d6e1dd1e022ce019fe3e10cee01eea5efa1eeadd22d01efad01eead22d1efa0dd0eaeacefacc2efa,0xe21ebb0232f231f21ef217f07e20e1bfe20ff03ee20e05ebb0e2dd223fddd22afd3e2d2d02ee24e11e25e06e27e08e22e0230f3e0d0d2e09e614ee2d2bc2e2d2e21ebc6e223cf22e0a22ff0a216f7e20e1bfe20ef01ee223cf25ebc0d223f0add00a12ee21eab1e223cf3e21eab235f22ef21df215f6e2d25eab0d22afddd0dae20e1bfe20df00ee26e12e0d7e06e10a051f0ad2e0ccfe4e06e603ee1d0e02be06a7e06eda2e9bd9b1e1ddf6fef6fed2e01edadf6fef6fed1e9b0d021cfeefe007eda0e19fe20cf20bf02eedadd1ef6fedd5e9b6a21cfeefe0e03edaddad0eda6e6a2e5bd5b5e6ad6ad6ad0a1e04ffdd5e5bd5bd5b1e1d04ff04ff03e5b21cfdaeefe1e6a0a04ff0ad1e5b2e0dd0214f07e6a0e1efedd7e6a20af6e6a6e12e0d2e0dae1d04ef04efd6e0d6e1dd1e0221e0d2e08c5e0da1e08e6209f03ee06eea2e68fed68fe1eead2203e68fe1eead22d1e68fe0dddd03eead220cc0e0cc00e2d0d03e22efabe2005e2202f21fbf3e21efa1edf01eef800d3001e21e8f2e21efa1ccffae5fe8d2bd2be2fe33b1fe1b0f01e26efade21bfe01ee2d2e21e7f2e21d3f10fe10fec7fe7e2197fbe2b5fe2d10fe10feddddd0e1bfe9e2dbe2b5fe2001eff00e10fe01ecf01e21e6f2e2e7fe001caf1c1f0b0fe5affe519df07e2adfe2e21bfebe20e0dd1e01eef50e2dd1adf5ddc6fe51e1bfe00ee2b5fe21e05e21d,0xfad2e06e12e0d2e0d7e07e1d0e021e06e12b6f882aff1e029ef1e0274f1e0d0d7e1266fbe025df0befabe2d2e2d2e2df7fef7fed6e22aef2acf7fef7fe29dfac291fac26cf6e22aef2dd1ef7fe2a2fac0d27ffacdd0ac9e2265f2e225cf14ee2d64fe64fed1e22aef3e22a4f64fe64fe29cf297f290f273f26bf6e2d2dd1e64feb8fed0d28afddd0d7e2264f2e2b7fe00ee21e0c5efa1e0cd882e01e0cac88d2efa299f3328ffac05e0cd82828d8fa299ffa0027cf8d32e00c9efa25af00eefa1edb5efadfa1edbd8801efad01edbd88d299f2efa0028ef272f05edbd82828d8fadfa00286f8d32e0db9efa259f00eefa1e100ee06e1ac056facd2e028dfae1d0e02be06a0e10dee05eda0b9feb9fed1e1ddb9feb9fed2e01edadb9feb9fedd00d0d0271f9ffe005edadd1eb9fedddd1e0dd6a271f9ffe0e04eda263f2eda258fcedadd1eda5e6a0d1fed1fed5e6ad6ad6adac1ed1fedddacfafad0e0dddd1e1dd1fed1fe0d0e0d0271fda9ffe1e6aacd1feacdac00d2e0dd026af04e6a262f2e6add7e6a257f6e6a1e19e0dae1d052f052fd6e0d6e1dd1e022ce0da0e10dee03eea5efaeaea5efa4eead2201efad2efa25df01eead22d5efa0dd05eea022d3eead222e03eead220d0e0d04eead22dd00d0dd00dd07e28c8c2e224cf2e2dddd1e2241f2e2dddd236f233f226f218f01ee2210f07ee2d2bb9e2003ebb1e2240f2,0xdd1e0221e0d2e0fa5e0da1e009ee620e0cc3e011d0e12e0d11dd00d02d6fd11269f0d11d0e0213f0d0e0dbfe66060d11dd00d0306f0b0d303f0bd06600b0b1e1d0b011d02e0bd0b1e1d2e0b3e0d11dd2e0bd0bd00d02d5fd11268f0d0e3a2e0b00d0e0212f0d0e0aefe660604d1e14d0e0dd1e02e4fd3e0b003e0b3bd001e600de16e0d3e1be02d6f6e3a0aee12e02f2f1e0d2f1f0bd0e0b2e01e11e0d0b3e0d0b0bd0e0d1e12e0b7e02d5f5e3a8e13e01e0b1e00e0b2d3f0e0b1e05e12e0b2e00bae11e0b6e0d6e12edf0bae03b6e3a0cee01e15e0de11e0b1e09e1d0bae03b1e00fee6811d019e0d8e0d11dd88d1e0d1e0d1e0ae6211fce01e140e020e0dbe0fa0e09b6e01e15e0d2e0dae1d88d4e0d7e1dd1e0227e09b1e00fee61e15e05e703ee071e009ee6d9e724e01e19e0d14ee3a01ee12e52e02d7f067fe67feda002e6d2e1d55d4e0d071e1dd00e3b3e072e3ace1d0b0bd1e00e70e02e63e22efa9e21e45e22cff2e21efa2bef02c0f800d3001e22b9f2e21efa2a0ffa2a2f8d2bd2bb8fe33295f282f024efade2261f04ee2d9e2002c1f0e02bdf01e22b8f2e22a5f0029ff0294f293f276f26df05e20e0dd1e02c0fd0e2dd27ffddd28afd4e2267f2e2260f01ee2ddde24e11e25e06e27e08e22e0292f3e0d0d1e1ae003ee21e9c9e0d9e01e9c2b7f882b0f4e0275f004e9c0e020e0d6e027cf0e0286f06ae0ce,0xf0b00e25e05000e645fe1e019df7e13e00e0b772d3f02fe002fe0e02e61e19e00b7e11e0b6e076e11e0b8e04e0b3b1e00bee6d111e733cf11771e1317f305f10e2112eaf4410e71e3a5e17d0b0b730073e1da1da0e12e3a1d1d11d170e1340f33bf0e10e7d0b0b339f30031e1d1d0e1411220e1316f304f10e2112e9f440e1da1dada1e1223e105cf0e3a3e16e3a0bd0bdd0bd0b0b7d0b1e72d9f7731ff2231df303f0b2f1f2e0b2e8fbcbc2e1f0e72d9f26cf05bf05bf216f05bf19cf1bfe21bfe2d1170b7300330e7d2e73bd706600b0bdd70b0b772d8f321f7d11d77300300f5fe2d3fddf5fe0e0b31ef2231cf302f0b2f0f2e0b2e7fabab2e0f773b2d8f3b3b2d3f6e0b26bf05af05af215f05af19bf60601bfe21bfe2d0e01e37740c0c0315f301f00e0cfe3e00e7006e6d117d0b0b0e33e09b3e303d1e33e07d113d0b0b0e31e0d330e04dbdb0314f300f00e5c002e6f00fafa2e09b09b9b1e0fafa2e0ae61e15e01e1d11e51e0dae02d7fde0dd4e0ce6ce0f5fe11d011d0f5fef5fed7e7d02ee74e12f5f2eff02eeff5fe02e5f0e02dff0d7d772d7f7126af9e5cfe214f02e76e5cfe2e1d1770b0bd2e0d071e1df5fef5fe2e072e1755d6e02d7f071e1313f2fff00eec3e0d700e7002e62e05cfe5cfe1e09bfe7e09e4de11e4d36fe36fed1e4ce3a02ee144117e47e144110e422e1cc2e19e4de1d36fe36fed1e04e1,0xfd00f1fe1e15501e6a1ea1fe6aa1fea1fe2e6aa1fea1fe3e6a0ea1fe6a6a72277dd3e9abab77dd7dd73b5e9321f9911d0e900378f02fe0e955055273f9921df1bfe1e920e91a1f1e90ad7dbdb77d47788d2e5bd1e0ad0ad79b7d5e0a00a0a11d0a55d771e0370f50a0a2dff00e0a272fd2fe5b5b2ed2fefa7d2fed2fe1a0f60a0a01e15e0ce7ce071e0ce606ee06a6a6e050ffe0ffed0a0ffe0ffed0a55d7e7d04ee7012f012f271f9e30fe21cf30fe7e7d0ffe0ffe2e5dd0a0ad50e30fe772d7f7d2e30fe7dada77dd3e59b9b77dd550ffe5d2e50a0ad02e72d7f079ffe4a4aeefe2e30feda730fe30fe1e4adcfe4a4ad112e5d0050e06a4a4a1efe1efe0e4a5e6a055d5e6ad6a1e720e7d0e7fafa1e7dd771e11e5d0e0d07da03ee70777e6ad2e6a2e1efe6e6a5eba0baba30b3e134af344f0b7ba7339f0e132bf1e1309f0b12e0b441e1221e12ecf440e1da3e13e3a4e1331e0d0b0b0e3358f4e0d30e1349f7d71e332af1e1318f308f00e23e0441e09a9a3e0da1e3a4e18e63000e0bd11300e3357f0b6e0343f0b033d71e3329f4220307f0b00e20e0fa0e02e3f002e4f31e0d33e09b000e6218f9e01e0b011d1e0bd0b34cf11348f342f2e0b336f00333f1202112f2f5e0b2ebf0e02e2f03bcdfe2daf126df9e45fe217f8e45fed11d0e0d00d0b7d7ddd02fedd2e45fe001e10e0b4e0341f0b0cdfe02daf0322f1e1306,0xa77dd7788d0e71e5b0e0a11d0a55d770e03b2f5b55b5b3a4f5b397f736bf370f0a52e5b9e707277f3edc21ff5b3edc362f73edc6a0adcdc1a6f2e1443e54455dd511e5150e1552e3a13a3a4e12e6a2e510055e6adada53e10e7550e6a1efe1efe5e144dd22d2e0d0d0e10e036af0e1d552e0dad1e138cf0e036af0e0d7002e64e05e6a1efe0e05d52255dd52eecd0e5bbbb55dd5069f3e5396f3b551c5000e5322f276f4a4a21ef1bfe1e4a21e4aaffe4a4ad110e5d0055eec3b3b1e5dd50e7556a4a4a1efe1efe0e4a2e1d12e52e0d0501e50e03b52e152e03b52e0550e055002e65e07efe3e055efe5efed5e5b5d5efe5efeddd0e5d53e5bd0a0a5efe0a38bf0a55383f1e5b1e6275f5e5afe2e5b2e5afe361f1e5afe00502e55bcefe5e5b370f5d00500370f5d2e5afe49c9c55d42e52e0d0550500e51e0cefe0553e050e02e62e05afe5afe1e088fe0e0112e5005e5b9b9b53e00e7556a001efe1efe0e023fe11d1e5bd2e5bd5b0ad11ddd0a23fe23fedd4e5bd5b1e1d23fe23fe05bcefe0d9bd0a1138af0a23fe23fe382f1e5b37cf5b1e0dd5b2dff11274f5e56fe2e5b2e56fe360f2e56fed2e56fe110d2e1d1dd88d2e0d0d1e1d23fe23fe0d2e0369f2e1d550e09bd1e037bf2e0369f0e0d7002e62e056fe56fe1e0ddfe001efe1e06a006ad6ad2e6a447722d74477dd76addd7da70e6a063f7737af1e710e7d55381,0x7fe6a1eec0a5a5ad1eecdec55a53cbf1e53b4f50a0a3a7f39af01ee7927ff073fd92e073fd90a0a223f073fd0e4a1adf4a1e7d41e7221e7ec77dd1e7fafa1e73b2e7221e7cccc1e71eec1afea2fea2fed1eec451ea2fe4d0e7d51e1afe3e1fd5a2fea2fe3cafd0fe2eec3b3f51afe1afe3a6f399f3b53eec7a2fea2fe38ff70eec0e91afe1afe37ef772eec99effe55328f324f927ef9e37fe222fae37fe1acf2e37fe7da2fe77dd770e51e73eef1afe773dbf3d1f5511d0e5003cff22e53a5feffe3e55e70e5727df99221f37fe1e9364f3e90e5d5d5e5b50500e52e0ce76627cf0d62e83e5bd0e01abf01e7d41e7221e7d0e720e7dcdc779b2e7221e7cccc1e7531fe5d77d9a1e7d41e706ef0e7d550501e579bde7076627bfde69fefa70e69fe0e01aaf01e77e5bdcdc01ee5b21feaaaaddaaaadd21fe21fed3cefaaaa3c9f3c0f21fe21fe3b9fd5bd398f7aaaa38ef721fe21fe385f75b737df736cf7323fdc27af9edcd2edc1a9f2edc8aaaad5b5b1eaad0e5b1e21fed5b40a1eaa43d0a1e21fed30e73cdfaaaa03bff8803aef2e5b398f09b33e5b7aaaa38df788384f72e5b37df5b002e5b3336bf766279fdedc220f5b7edc2d3edc1a8f2edc5aaaad77daa1e7dd1e721fe0e7d70aaaaad0a55d1e5b5aaaa3c8f1e5736cf7d50a0a3a4f397f02ee732ef77dc278fdedc363f73edcd2edc1a7f2edc5baaaad5b55d7da,0xe6abafebafe6a011e5bd55f2fe4e6a4440af407f223fff2e5b3e4f5b3d6f4479a9ad9a9a7443d0f5b5b3acf5b1505090feda6a390f7d7f1fe0e090fe032af6aa4fea4fe4e6a4ea4fe2e6aa4fea4fe6a5a5b5b0eecd11d0055422417f2416f4411f406fec0a2eec2e5b3e3f5b3d5f737d2bd72b73e1f33cff3c4fec5b5b3abf5b39df5050375f9b0a0a5b380f7ddd7d7378f0e0375f0329f282f0e76fe226f5b7e76fe2366f76fe76fe1b0fde41e51e4de77e6a2e4caca6e6a07fe0e4d70e5a0e7d2e4fa2e4da2e73e6acc2eca0a55d771e5a3fbf0e73f0f9a1e73def3d4f771e53b7f50a0a3aaf17dade71772ea3fe1e6a0ea3fe5e6a0ea3fe00ee6a07fe07fede6a473fe73fedd73fe73fe2e43c3f73fe73fe3bafcffe4439cf46ad4773fe73fe387f74437ff76a74736ef7325f5e07fe225f07fe07fed5e07fe1aff2e07fe41e6a01ee4d40e5a9e41e6a0e43c2f36fe36fe13e40e6a1e41e6a0e4736fe36fe386f3e43e6a136df716a6a281f6aae07fe6e6a6e07fe6e6a0a55d7773fe0e73faf0e73eff41e73ddf3d3f77d55dd0a0ad1e6a1e53b6f50a0a3a9f39bf736ef556a53ccf02ee732ff775e07fe224f6e07fe365f70e07fed5e07fe1aef2e07fe56a6ad0a6a6ad0e76a6a2e736fe36fe3f9f744773dcf3d2f0e7d553f8fd003d0f0e156a6a3ccf3b5f3a8f736df50e6a9e7176a280f6a3e07fe6a07fe07fe6e6a3e,0xe1ffe551e3b0afe92fe92fed1e3b592fe92fed2e50afe0afedd92fe92fedd2e3bd0afe0afedd552d3f4a28af9e33fe22af2e33fec6fe2e33fe4d1e92fe453b46cf5dd1e0afef3fe5ecd50bdd22d6e33fe55d55d55289f4a4a229f55d92fe92fe5d551e3b446f0afe0afe0e52d3f5428f4a4a33fe33fe0e4ad110e5d005d55dd5da4a4a19fe19fe0e4a0e3b820fe20fed1e9bd2e9bd9b4d1e20fe43d82328d39b435f9bd20fe20fe0dd88d0d2e9b733e9bd20fe20fedd88d1e9bd2e9b1e0d09b372f367f66288f5e29fe2e9b6e29fe2d3e29fe1b4f2e29fe9bd9bdd11dd55d55dd0e51e9bd9b9b0e0d371f0287f29fe9b9b2e29fedad29fe29fedefed20fe20fedd88d1e9b435f350e0372f367f371f00427f0426f1e29fe050dfe0dfed5e9b50dfe0dfe0d0e5d01e9bd0d0dfe0dfedd55d1e9bd05370f566286f5e38fe2e9b2e38fe1b2f2e38fe4d1e0dfe45d52525d59b435f35bd50e022d6e38fe2e5d55285f4a9b9b55d0dfe0dfe2e5d351e9b370f5500425f4a4a38fe38fe0e4ad112e59b5d550e0da4a4a19fe19fe4a4a1e05eda055d1e1d0e5d2e01edad55dd00d0d036ff5007edad2eda19fe00eedad52525d5dd1e0d56a36ff50e01e19fe5e5a05a5af2fe2e6a4440bf1eec4473e5a443f8f3f6f443f1f43edf3e5f3dff55a5a03b8f3adff0feda6a391f6afeec75a5a381f0e1f0fe132bf2e6a3ebafe6abafebafe2,0x79b70550e01ebbfe40c0c448af88479f1e9b7700fafa42df1ebbfe1e09bddd9bddd70e9b0770d11dd55d77d00a5433f50a0e028efa5fe9b9ba5fe1b8f1ea5fe4dbdb4489f88478f457f9b44cf2e9b772e06e9bfafa42cf1ea5fe01e15e006ee3a10ee12e51e077002e632df0d0911d011d099d9e7128df9e6cfeccfe05e7dde749df11499f481f9946ef456f44bf0043df437f0e042bf2e6cfe327f7d71e1d991e02e1755d1e00e71e00e66cfe1e01b7f7e1d553e0776e1487f99477f1e0772e02e6320f0dce4d0e429e42edad36fe36fe13e45eda1e4d36fe36fed1e41eda2e1da368f18eca6eda6e61fe6eda55d55484fd00451f55dd71edaddada0e1d373f1da61fe61fe1eda3e61fe2eda445480f36fe36fe46df449f44436f0e1368f373f110eda1e61fe19e4dada1e41e55e4d55d1e415517eda2e4caca1eda5ecad0e428e46a440e13edacc2eca2e5d55da4a4ada554450eda2e5448f440e5110edacaca4a4adada2e5d005d550e10eda19fe19fe4a4a1e11e3bd3b2efe93fe93fed1e3bd3b451e93fe4d3b46cf5d51e2efe461fd593fe93fedd0e3b0e52efe2efed753e3bd93fe93fed1e3bd3bd2efe2efed3e3b0dd552d4f1ffe28cf9e1ffe22cfae1ffedffe2e1ffe5d5d511d0e50044ffd1e57553e3bd0e3b05d5528bf1ffe1ffe22bf1e1ffe55d93fe93fe51e3b46cf55447f2efe2efe521e52d4f5429f1ffe50,0x554aaf5cdfe02daf293f4a4a231f43fe1e4ab0fe4a4ad110e5d000e5468f467f55d755da4a4a19fe19fe0e4a4a5f22548ff552e3b45ef000e50024a4a1bfe1bfe0e4a755ae3b011d1e3b1e13b4def51e04d8f114d1f1e3b4bff004b9f7057511292f9e42fe230f6e42fe49ff1e153e3b45df44df00443f5ecd50e022430f3e42fe1e1d1e51e02e156e051e055000e642fe1e0e0fe6e12e50e00e5ec552e02e654e05003e6112e53e0550055da0019fe19fe0e04112e545cf052e05b552e02e67556e9b110dd1e02e1d553e04b8f00369f009b7002e619fe1e0da3e148ef8847df2e0442f055b5b369f5b5bd2e02e6dd10e708ff774b7f0e71daa7fea7fedaa7fe1eda7d557d00705502eda1ea7fe2eda48df2247cf45bf44441f77110eda1ea7fe1e1daddaddaddd70eda08df08df4bef4b6f177177d554c3fd004b4fd0d5497f5d01eda1e6dfeda6dfe3eda2e6dfe4449ef2eda48cf2247bf45af44440f772e19eda1e6dfe23bd3bdd3bd0e3b3e72d9f291fa6fea6fe22ffa6fe8ffed1173b7d00700e752e71ea6fe4a4f2249cf2e3b47af3b46ff459f0a0a43ff0e72d9f2242ff1ea6fe20b0bd3b3b70e3b4a9f772d8fd11d77d004b2fd095469f59055290f94fe94fe22ef94fe9cfe1e94fe4a3f2249bf48bf3b482f2e3b458fabab43ef770b2d8f0b0b06e3b2242ef1e94fe2dd7d03e7028ffbbfe9b9bbbfe1b9fd117d55,0x1bff0e6006602e92e02e17e07704e70e3a8e11e02fe4e02dcf0025e91e107ee0be7ce3a06ee102fe8e00e77e0811d5e0d00ee01e140e020e0d9e0711d788d76e072e0fa0e00fee61e103ee0be7ce3a06ee1d0e024e00e77e05e2a02a2a4f9f3b3b52a2a0da4d5f4cbf3b72a2a4c3f14afff0fe12eda3ea9fedaa9fe2eda496f3b486f2e3b44484f3e2a445466f44445f6af0fe110eda1ea9fe2011e9bd554f9f114eef4e0f115d32fe0d32fe50da4d4f7d74b4f04aef90fe0da95fe95fe4eda3e95fe2eda495f2247ff465f9b454f2e9b44451f9a9a59a9ad4456a90fe000eda1e95fe0095f9b9b0e3bd11d00554edf3b4e5f3b3b9b4ddf50504caf3b9b4bbf7ddddd74b2f04adf375f0295f0e83fe233f9b3e83feb1fe4224494f3b485f2e3b464f9b453f2e9b461f344ffd2b5d2bdf3fe355b375f0022432f1e83fe011e50e151e3a1e12e510051e1550e11eda19fe19fe0e14450e23e5460f000e52e11e3a6a6a556eda1e14e4f0e1d551e01e14d3f0036af00da7001e62eda19fe5e1445490f2247ef2e036af6a6ad2e02e61e3b3bfea8fea8fed1e3bd3b4d9fa8fea8fe4d2f4c9f2e3b4c0f3bfe3bfe4baf4a294f9e43fe232f2e43feda8fea8fe53b4def5d3bfe3bfe5dd757dd5d2e43fe4a0f1ea8fe5483f4e3b45ff44ef3bfe3bfe444f50bcdfe2daf22431f3e43fe754e3b5d5a8fe5d0e54def0e53bfe54dcf4c8f,0x331e0d991e36e151cf7d7334aef2e3a4e14e6411220e1511f222e0441e09a9a3e06a2e03000e02fed11304e351ff3e00a0a033d7334adf0e00e6236f5e04220510f02fe02e02fe504f00fafa0e0503f31e0d33e05b4e0110e02fe0e01c1c04aaf0e02e61c1f3e12e02fe4e00b0056e13e099d77477f0e02e60b00b77fe11d5e00a1151bf0a77fe0a519f3e005ee650ff8e05b04ee043df7e06e12e0d7e03e10a89fe0a518f1e0515f0e0d4e00bee650ef00ee0fa1e05b3e01d1d11d1710e7517f12e7d99516f30035e109af0e3a3e13e3a20e10e750af221502f44110e76a6a2e1dd7d1e94a9f1e911d0e90033477f9099297f99235f9b2fe1e9514f222e9501fabab70b0e7ec3e900e3d0e31e01e0a1130a991e343df334e06e64dbdb0509f880070e070e00e75b3e311be401ee144117e43e11e42e1736fe36fed1e41e171e14e4d6e3aae120e1ccae103ee0be7ce3a01ee1d0e029e02e722e0cc2e01e02fe011d1e02fed02fe1e11e02fe00d0e0d0491e14d0e0d91e0503fd3e02fe00711d70e02fe0e900d04acf4a8f72dcf0772e02fe99296f0d111e9d0e0234f0d0e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1661 [0x568043275b50432175b568043210843d504321792d504321792d56804321085041b3217568041b321080850439a17085046a321080850473178c085043210808503b43210860850431739085043210808501843210808568043210850cc432170850cc432108472f504321756c0432170856c0432108590d04321708590d04321085042a3217085042a32108538046a321088c538043210853803b432108395380432108538018432108ca5380432108538680432108e4d5043217e4d5380432108581d043217581d380432108085380431700d504321700d53804321085fa380432108c0d5043217c0d5380432108595380432108504793217538047932108551d3804321087a50439a21088c7a504321087a503b43210867a504321087a50694321087a56804321087a53804321085091d432177a5091d43210886e50432175010d432177a5010d43210872d5043217544d0432177a544d043210850412d32177a50412d321085a80439a21085a80472178c5a804321085a803b43210865a804321085a80694321085a80184217ca5a804321085a8680432108085a804321085a8380432108d1d5043217d1d5a80432108526d043217526da80432108da5043217da5a804321085fa0432175faa804321087a5a804217c5d5043217c5d5a80432108eb5a804321085047c32175a8047c321085b2da80432108f950439a2108,0x650694317e6d50432173c50432173c506943210850420d32175069420d321083950439a2108398c5043210839650321739650432108395069321750443e3217bcd5043217bcd39504321085049bd32178a50432178a395043210850c04321795d395043210850b2e43217eb395043210839e1d0432175018439a2108501846a217501847217650183217650184321085018693217b5d504321750c2e432174a50432174a501843210850a1d432173950184217195043217195018432108504cb321750184cb32108ba01843217ca5047321086ca50432108ca506943210839ca50432108ca5018432108582d043217ca582d0432108549d043217547d043217ca547d043210850404d3217ca50404d321085680439a27568046a3275680473210856803b432765680432108568069432108395680432108568018432108ca]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1852) (nx := stop_x_7) (dH stop_P 1319 8054 [0x331feb29bf8deb2e83ebcdeb8eb1c5f8eb0a0a84810a1840aab545f85ebc08534f0ad800a3e5cbcbc086868088d88d88d80a84e0a80a81e5c545f81e0a80a80a881eeb3e8dbdb4332e5c70e80a82e0a23e81e5c5eabd84fe84fe31e5c1eabd3d84fe84fedd1e5c1eab334b2f378f34d1e84fe43bc545f8abd303f3fe3d30325fedd7ab8fe3d7a2e83eabd0e3e2fe7a7a37a36384fe84fe6384fe84fe80e30a880eabd84fe84fe3d880e5c4e3abab4dbdb0e8d3e325fe25fe320e3ae7a9f8fef8feddf8fef8fe3d9939e70a30a1e82e30efa9299f6ed3fe0e3e1fefa0e72e31e7d2e7d2e72efa3e71e15e0d7e06e10ad0ad2e04b1fce3a06ee1d0e02be0fa0e079e00e3d004e0a1130a30a0e3537f334e06e64dbdb0d8800fa0e070e00e0a0e5b3e30e81e30e9b0a0ad0dfe0dfe4e8d33439f3300336e7a4dbdb2e8457f1e33e0fa332dfe2dfe0e35d5d5e5b45131543d52525d54e5bdcdc3e7f5b50501e53e5bd0439f9b50ad0ad0a55d1e5b002e5b33433f55330f66298f0d6065503e5bccd6600662d00d0e01c2f660a0a05b34dbdb40a8832e5b37df1e3d1e38e0a30a30a550e31e0439f33528f00a0a330e7a2dfe1e3fa5e30e81e30e00a0ad114e81e0d33004dbdb0d885c5c0e82e6f1e09b9b09b0e3ae65e1b01b1b31e1520f1151df0e6afe1b7516f14aff4e13e3a0e1411220e11e02fe441e1221e1505f440e16a2e1,0x6e4fe7e08f9fef9fed1efbdd88dfbfbf9fef9fe0d0e8d00efa581ff9fef9fe57df577f88574f515f04b8f37cf37bf070ddd7d056ef569ff9fef9fe565f355bf0e8551f353af0442f3532f52af3370442f3dc398f37df32e629ef9e85fe1c8f85fe85fe0e0d66062e34d4d41e7573f1e0a4b7f71e40a22550f0e0a441f0a13e40a8f2edb44d881e4337d02e9a0edb0e2dfe77db1e4ddb44d70edb576f572f70e44b6f37af77d884560f44fafa44334d0db1e42edb55af2254ff771440f530f12e48edb0e0a7f440a7f2edb2dfe43edb5cd0a0ad5c0ad5c0ad7d85e0a22564f2e5c54ef5c1e0a43ff0a2e1f0a0a29df0a6f0a0a0a6f1c7f90a0a24dbdb7ab72ebc0e707d0e724fe0a0a06605c5cabddd788770eab4dbdb477544f391eab33478fd08856df22563f559f5c0a2e5c7753cf43ef52ff2e0f2eab6e5c29cf0a4fabab0a4fe3fe6060929201ee4d36fe36fed1e4d4dbdb1e40a36fe36fed2e0a4b5f0a332f7edb2e4caca1edb5ecad40e6b8e400e4d0e41edb1e9a0edb6ebcfe0e4d4d3e0a0edb0e40a0a36fe36fe546f0e0a538f0a529f3e4bcfe2edb44d881e4334d2e0a3edb0e2dfe01ee4d8831e4d2e4d88d0e4334b4ff1fe30e4d40e6b3e400e4d0e49a9eca2e4cacacedbcc2eca41e33e40edb1e84e30e42e8d3e30e9a1edb1e7a6edb2dfe0e31e5cd5c7ebcd6b6bdd2e5c1ebcd80a6b0ad1e5cd5c2e0a4b3f0a,0x50fed1e053ff1e077e1dd1e022ce0da00e72e0ae60b3f0b3f03ee00b4f0b4fd1e02e740c0c0dd00e0cfe3e02e7000e60b3f5e0d117d50fe50fe753ff01e73e09b3e3515fe15fed5e9b451e15fe43d52525d55e9b51e15fe0d0e5d03e9b1e715fe15fed755d5e9b1e077577662a1f5e1cfe2e9b6e1cfe2d6e1cfe1cdf2e1cfe40c0c4d882e315fe15fed3e36e730e7a2e1cfefa31cfe1cfe1e3d15fe15fe7d550e31e04e72e37e6b2e46b6b4458dfdb457af5c76b6b4543f4e455ff5c555f2e5c0e43e6b1e4543f1445f535f1442edb1e0aff0e40aff2edb1e5cd6b6b30efa5a1f6b6b3599f1e5c33d33588f3582f6b6b57ef579f2e5c73ddd7d334bbf380f356af1e6b3554f4e5c734e5c53ef0e32e3f30efa7a2a0fae8afe0e31ccf7a7afa7a33233fafa4ddbdb44fbfb542f4e455ef22552f4542f05503e40adf1edb0e0d884d44fafa0e4dbdbd774131e410a1e40edb0e2dfe44030e40e044d882e00edb431e0d72e455df220e34e0d33d333e01e62edb2dfe4e05c5cd5c36b6b0e5c0bbbb58cf858bf578f5c541f0ebb4baf333f570f11566f55cf5c553f2e5cbb541f0444f5852e2f080029ff96febbbb96fe96fec7fe1caf2e96fe4dbdb400d3d1ebb0e8d77478fd3d534f0a5d0adf3fe35fafad1e96fe05c5c6b6b0880e058af004dbdb05c00fa0e0588f2e30e04b9f00d7056ff1130e5c1e3443f334e0d33d333e02e,0x1cfe001e42e0c5caf220e34e0733d336e0337b7b0e0cfe0881c1c0ebb541f4c0f336f2a5faafebbbbaafeaafe1d3fe7fe85d7f115d0f2e0cfe5c0f0cfe35c541f5bcf05b8f55b0f55aaf0e01eaafe40c0c4000ebb0e8d77479ffafad1eaafe077d5b2f5abf5ddd7757b7b0880e040c0c00cfe6e0334bff00d7002e61d1f3e05d6f1130e0cfe0e31e05aff331e0733d336e00c0e40c0e40e75d8f40e74bef0e7d881e4334d01e0c0e0b7f440b7f2e0c1cfe43e0c1e45c5f22747175aef12e9a1e0c7d1e9ab1e90c0c4770eab33479f90882a4f9abab91d0f1e95d3f222e95c75bbf75adf0e725fe3e90c0cbe40c0c1e4d36fe36fed4e4d40e7b8e400e4d1e42e0c736fe36fed1e474bdf7335f776e0c7e51fe2e4caca6e0c9e51fe0c43e3d881e4334d07741e72e0c0e51fe4451fe2e0c1cfe42e0c1e45c2f36fe36fe7475b5f75a9f72e9a1e0cde4d882e301ee77e0c2e4caca1e0c5ecad70e7b3e4d01e7dd4e73e0ccc2eca1e0cfe7eabd7b7bd1e0cfe1eab481e7b4d0e75eab085b2fdd80d77b7bd71e0cfe2eab540f874bcf7334f772e0cfe992a3f8d3e7b3eabd989e6fe8687b7b6802e90e80c0c44e85abf807884e781eeb2e8d7b7b71e0cfe0e7540f885b4f75a8f725e91e0cfe5ebcd7b7b3d1e0cfe2e300ee77a7a2a2f3d92e83ebcd0e3e5fe31e740e710e7ab775c7700e7d3e700e760e71e15e03e1d3e06e1750fe,0x3d3033eab1e7b63637b7b6e97b7bdd991eab54cf39961af93992acf9abab91daf1e9d222e95c9d9d2e903e9abd629f0e5cd6b6bd54ef5cd54cf391eab3619f5f6f388d22d559f5cd99d612fd5ecf3efe3efed0eab2abf17feabab17fe9efe7a37a392921e19e002fe3e06e11e92e04c1fce3a06ee12e02febe01e02fe78e099dd4e911d0e9003618f617f99000e92aaf9923bf99dfe1e9d222e9dabab90b0e90eec3e961bf0e3bd2a2ad47af3bdd0afe0afeddd9473f595eaf552a9f97fe97fe23af97fee9fe1e97fed22d48bf3bddababd990b0bd0b0b5eaf22d1e97fe21eec0bfe5a5ad1eec451e5a4d5eecd5fafad0e0bfedddd55a5ad3eecd50bfe0bfedd473f3b595a5ad5f7f0eec0e90bfe0bfe571f092eec99469f55338f337f92a8f5ad3e5ad90bfe0bfe239f5accd695a5a652d5a5ad0e4ae8fe4a2e922d2e9abab99dd0e9dd93b8e95a5add0e90bfe9d00e9473f595f2f5f1f0e92a7f99238f1bfe1e920e91d5f1e95f3f0e0bd11d0bd30030095eafdd90b0bd22d302f0bddababd993b3bd3b3bd2a6f0bbf0bbf237f0bbf1d4f606092924e7b3e47b7b00c40e6afe7b7b1e4543f2e0c1e0baf0e40baf0c0e46e7b0e43e7b1e4543f13f6f5b3f1443e0c2e4542f1e40b9f2e0c5cbf225c1f4542f0550e00e0c0e0d882e40c0cd7740e0c0e1cfe44771e41d1e400e0c44d880d00fafa0e00e0c0e40e3d7001e62e0c,0x7f0e09ddddd9005eff2e8a28a1e26e8a00fe00fe0eab65af63cf0e00fe519f383f4114bc63cf1eab00622f5606f55faf0552b0fbefeababbefeeafe1ebefed22d1e00feab65afababd7743ef0d060df95090f3fe612f522d1ebefe2abd1e6c65af0eabd22d1e6cabdabab63bf0e6cab574f518f382f7d72e0f4114bc63bf2eab551f362cf00621f47df605f604f5f9f0e09ddddd9005ecf882aff0c2fabab0c2fb4fe0c2f0c2f9292d2606025e9573f733cf1e20e944550f147cf912e8a295e22e9dabab7d7d75e22e8a0e2d2d722770e25d8f572f517f33bf77644f2d2e2dabab563fd49bfd31cf224492e277636f4454ff147bf603f1de20c1f0e8a28a3e26e8a05ee21e4221e463af2e21e494c4f933af7e22e4caca1e24eca3e28e400e4d0e48e26e8a2e94e244963af0e94462bf961df95f5f2e8a293e22e9dabab9d9d97e22e8a03ee25e4639f2e21e4516f4c3f381f339f44227e400e4d0e4ae22e4cacaae25e8a638f0e24491e2639f2638f631f4462af620f61cf5f8f5f4f2299d2ddabab627fd615fd5eff6e8a28a5e22e8a0a22dd22dd0a0ad9e7d922dd630f90a0a54ef629f947af61bf5f7f95f3f1e22aef5ebdfe23cfbdfebdfe929b3fe25e99e72e23e71e0cfe1eab3e0cfed7b7b30e0cfe2e397b7bd630f1e0cfe2eab544f334c2f97a7a2adf3d3e7b3eabd0e3c8fe31e94d1e7b435e0cfeab54cf30360df,0x772e2639f26efed0a0a694fd67cfd68df7220e73e2abfe0e8a28a1e26e8a0e727693f447689f7674f70cee21e401ee77e22e48a8a1e24eca227e400e7d0e73e26e8a1e5c1ebc3e5cd6b6b3d2e5c1ebcd376b6bd1e5c70ebc0e0a4c6f7340a1e6b435e5c0e703685f3d303bcbc2e5c7a7a2b5f5e4afe2ebc2e4afeedfeae4afe5cd0a0ad5c0ad5c0ad83e0a22d2e5c54ef5c1e0a679f0a68af1e72b4f4afe0a0a4afeecfe90a0a2d6b6b75c71ebc0e737673f0e70ebc37a7a71e19e00bce11e0b4e077e12edf0b01e0bce0da00e72e00fee60bd0bdd0bd0e0b2e7d22d303f0bd2e0bd0a0ad3e72b3f0c6f0c6f23ff0c6f1e1f9292d1170b73001e7672f2e73b672f706601e3b14fe2a2ad1e3bd3b451e2a4d5e3bd51e14fedd52a2ad2e3b5514fe14fed1e72a2ad1e3b714fe14fe575f3e3b033ef7757733ef4a2b2f9e28fe23ef6e28fe2d3e28feebfe2e28fe3bd3bdd22d47af3bd2e3bd0a0add3bd3b3b7756e72b1f28fe28fe23df2e28fe2d28fe28fec9fed2a2a73b7d14fe14fe70672f7d3e70e2a4a4a7ab21eab3e2ab65df661fdd65bf264ff63ff0e27d7563f2e263ff1eab4499a9ad9a9a944627f047ff60ff02e8a4e23e8a5e266af63ef5e263ef637f00552f05502e8a28a3e266af1e2dabab661f22d7749bf1d14941914615f40e22e8a66af1e2d1e2dabab65bf0e264ef63df0e27d731cf2e263df3003347ef60,0x4efd4ebc691f406f0a687f67df0a1e28a8a1e2d0e26e3f6d9f1e263ef0e8a28a3e263ef69df005c1f05504e26e3f2e26d5f26efed0a0a6c5f22d7749cf0e22e8a771467cf41d17740e2d6e3f0e26d8f22dd2d2e2d0a0a6b9f0e26acf0e263df7d731df0e8a28a1e22e8a446a3f3e263df300333cbf682f0e068df7d7ddd0073e22afe22dd1e2d6c8f6c7f2afe2afe6bcf6bbf1c226abf1c2afe2afe578f1c4c9f4c8f1c342f341f22b8f5e4dfe240f3e4dfe1e7f1e6f3e4dfe6a2f221c69cf696f2afe2afe5c0f1c0690f68ff1c677f676f01c0e21e4dfedd22dddd2afe2afe6c4fd0e2ddd1cd1c47af6cbfd0e4dfe8a201c47afd2edf303f306fd1c00fedbcbcd00fed00fe00fe0ebc6b6f0e00fe63cf0a0a2b7fbffebcbcbffe7ffe4114ab63cf0ebc333b4f50a5000a551ebffed22d2e00fed00fedbc6b6f0a0ad7743ff22d1ebffe2770685f679f50d07756cdbcdbcbcd6cbcd6cd6c6c6b6f0ebcd22dd6cd2e6cbcd0a0a0e6c63bfbc577f0e0ad72e1f2b6f0cbfbcbc0cbfcafe0cbf0cbf9292d24114ab63bf69bf3695f1ebc333a7f39af0a681f000a0068af7d7ddd0070e866022d0e2d2d2dd271e21e7576f7340f772e2639f26efed0a0a564fd49cfd31df1e20caf0e8a28a3e27e8a0e72769af44717680f18e26e44e20e42e23e43e28e400e4d1e46e21e474c7f733ff8e27eabfe2e48a8a6e29e8a22d0e2d2d2dd2,0xe4d36fe1e4715f1a036fe70efdd36fe0d01ee24e424d36fe36fe1e264df441e24e4711f46fbf41e20d4f22448a1e26e8a446e1a701f36fe18e2be4d2e4d883d6e46aaf8864cf1e4560f334cff388f37e0c2e40d3f0d3f6e0c7e41e7bd3e470cf0e4041e0c3e9a8a8a44e0c1e15e03e1d3e06e16a9f1b1b64bf2e04cefce3a06ee1d00e1bbe020e070e05ed4fe20e010e4110e4d10e40e14cdf144d1b1b5e45e1d4fe0e3a3e13e3a2111e4d2213e4211e6a12eca2110e6a3e455d4e6a07fe07fe414f4d51e5ad5d5fafad0e4dddd3e6ad1d0e5d1d544d10e41e6a6a8f5564af5d9f4457bf113e6a1497f55346f16a6a6e65fe1e6a0e65fe5e6a0e65fe7e6a0e41e6a1e4d22d2e4d4d6a6a0e4dd2e40e6a10e6a4ccf345f44d552e41e13e41e6a0e65fe44caca2e6acaca1e6a65fe65fe0eca8e26f4f2e26d5f2e26c9f0d0f0d0f6bff1e26aff4e2639f26afe0d0f0d0f57af6afe4cbf6afe344fae8a1e28a8a6e26a6f4e2639f5e2698f0d0f0d0f6afe692f6afe67ef6afe6e20a23ebc2e26f4f26efe226daf2bc6bef6c5fdd6b9f26aef0e263ff7d7564f0e8a4e23e8a2446a5f3e263ff1ebc44694f9a9a79a9ad4470407f688f03e20a21ebcdd22dd0e26e8f226e4f1ebc6bdfbc6c4fddddd0a226adf1ebc579f0a0adddd0a54ef6e9f0a4caf0a343f22b9f6e78fe241fbc4e78fe8a28a1e8f28a0a0a26a4f220a697f4ebc5,0xe42eda74fe74fe0eca28e44e25e46aff2e242e23e451df4d5f391f34af41e21e41e29e47e21ecc4e48a8a1e28eca1e4d5e4741f22737f1e472bf44d1e46aef2264ff6e474451cf4d4f390f349fde4fa5e45ecc8eea4ecc1eea8eca0e22e44e23e40e24740f1a1a72af72df1a1a140e26adf1a1a57ef71a1a54ff44721f1a1a2e2718f44fafa0e4715f31e4d1a1e40470ff01e20d9f0e8a0e23e8a1e22e8a1e473ff2211e4d8e40e26acf2264ef1e414d3f38cf12e47be4706f4e407fe1e44e22e4cccc5eeaccccbeca0e2d2d1e2d0e21730f729f725f0e26abf24d2f348f2725f720f2719f2e2717f00566f714f0712f5705f56fdf01e20d8f0e8a28a4e22e8a44d2e211d4472df22d7747bf44d70ef701f5ddd4450e22e8a0e2d22e10e272ff12e241121d440e1724f0e24d1f11d1dd1711724f1e230031e1704f16fcf1e1414d1d4e10d7f0e3a118e22e3a9c0e49c4dd0e4140e9c51bf38bf4471ff554716f44000e40044703f5441e9c0e98fe4498fe1e9c1e98fe1e42e9cd22d1144d77440f0e470cf450400e40e9c1e98fe210e4d0e4d11d111e42111e4d221410e40e1457df138af1d714471ef884400e4565f441e1702f140e01e4d144e10d5f0e3a0e18a1e122e12e3a1e4d22d1e49e79e44e22e4cccc1eea8ecad8e4d2e75eea5eccbe2d2e2d2e2d44d5e2644f25daf4457cf51af4d0f389f347f8e8a1e28a8ace22,0x8fe0e08a4e0be1a777f1a1a766f768f1a1a122440a1a1a582f71a1a550f0e40e23e8a23e1a75bf44fafa0e4758f31e4d1a1e404752f02e22e8a2d2e2176bf765f0e2725f1c1c4d9f34cf0e8a28a2e2725f1e275af005d0f757f0755f574cf5748f02e26e8a11d44768f22d7747cf0e22e8a44d751f74af5ddd4450e10e276af12e21d443e1724f4d8f11d1d7171e3a116e2724f1e230031e174bf1747f1e1414d1d5e12e3add0e419c9c440a0a1e40dcf9c44761f551e4335502e9c0e63e4d22d1144d77441f0e9c1e0dcf20e474ff450403e4dd114e4d22142e10e4581f0e0ad71e3a0e18a1e121144760f884759f44000e43e11e4d145e12e3a05ee2d44d1e2723f270e20e944580f74d7f734bf3e22e4d91e4758f1a09751fdd90d02ee8a1e28a8a03ee21e79e1a74af911e21e492e2723f441e24e4753f4746f45e22e8abe4d2e4d8831e4d4dbdb1e4788652f70e40e0a4d6f737e41e6bd3e474ff0e400e4dedb2e40dbf0dbf6edb8a47edb1e15e03e1d6e03e1722f17baba651f4e077e1d00ebabe0da00e72e007ee68a4e020e011d10e42e71e1d2211e42e71e3a0e12eca211722f44dbaba5e43e1da140e12e3a0eda3e455d5edad51e2ad5d51e4dd3edad0e5d551e410e41eda755650f74457ff1eda1e1775771dada6e74fe1eda0e74fe5eda0e74fe6eda1e4d22d3e4dd2e46e71e4caca2edacacada44d552e41e13,0x6c2e0bb4e07e11e6c5e00e6c5e11e6c1e058af1e0d0e0797f3e006ee624e0be401ee16baf1a1a65cf1e45e1d6e3a02ee144117e47e144110e422e18a2e19e4ce1d0e021e04e11e46b9f8865bf7e0d072e005ee620e08a6e01e6c7ebb1e11e6c3e0764f11728f6b8f2e6c1ebb589f804dbf394f112bcf5e4bfe2ebb2e4bfe1ebf2e4bfe481e14d0e05ebb3e6c00d87d78658fd22d6e4bfe00e8d0e84e02e11e6c4e06b7f80803a3f078ef780f002e64bfe1e077cf3e14e079cf881ebb1e020e86b3f8657f0e02e61e15e005ee1bb0e06e11e6c1e0588f4e0d0d0d072e00fee65e1d03ee16b6f5565af0e0cefe14ee12e0d01efa4e0442f4e0fc11d5e9bd9b1e1ddfcfcd2e0763f11727f6b5f1efc659f3e9b051ef09b3a0f392f0e12bbf5e46fe2e9b2e46fe1eaf2e46fe4d1e14ddd1efc658fdbe9b73a0f392f2e022d6e46fe110dd1e02e1dfcfc2e08800587f0586f0e039ff1e077ff1e02e646fe1e077bf3e1d88657f2e0442f0d1e05b5b39ff0e5b77ff2e02e6911d5e5b77221e7d41e720e7d74e5bdcdc771e1d992e0da72e5b3e7d1e73e5b6e70e12baf5e40fe2e5b6e40fe273e40fe1e9f2e40fe110d2e1d1d6b3f88d2e0398f0dd3e02e5b3e1d990e09b77ff0e08800585f0584f1e00a0a1e0d1e02e65e040fe1e077af006e12e0d2e0d7e07e1d0e021e06e16b4f88653f1e0583f1e039ef1e0d0d4e0d5e1194f0e06,0x3ffe3ffe0e0d450e9c1e5d3326fe55d5d50e02e60e00fedddd9e0d8e0767fdd72cf6c2fdd660f8e03b1f0040e020e0dd1e02200ee0fa2e09b1e00fee652e00a0a03e6502e56e0557c6f0013fe13fe0e0d450e9c3e53aef339b552e02e69b559d9d05ee020e040e020e0dde06e75e03e70e00fee653e0503e60dfe0dfe2e5442f3e0550e07c5f0038fe38fe0e04112e545cf335b552e02e67551e9c9e0d9e01e9c6c1f5565ef4e03b0f001e9cae0de9c0e020e0d6e0d0e0d01e49fe9e4b01e47c0f446c3e10e45e4b0e43e4b1e41e146bff6c44b4b4458df13adf179bf78bf3e13e3a0e18a1e123e10e0d0e87c0f41e17b9f4e10e9a02ee1227e172bf16bef8865df4d9a9a565f40e13acf01ee1ce3a24e11e6cddfafefafed30e01e8b7b8f6c7adf3e6c79cf3d0dd38b8b1efafe07a1f4e6c79cf34e6c0efa766ffafefafe72af6bdf2e6c3ddd551f351ff04ddf3abf39df0079af790f786f2e3f662befde6ffe1edf6ffe6ffe0200277ef2660601e6c1ebbd3ebbd6cbbbb1202113e6c00bb79df0765f11729f6bcf2e6c1ebb58cf88799f78ff781f2e2f112bdf5e52fe2ebb3e52fe277df3e52fed11d0e03ebbd826fe3cfedd3a7fddddd2e52fe1100d6c01e11e6c0e079df000ebb2e12e6c4e06bbf6c058bf04dcf396f00798f788f000e652fe1e01ecf008a1e023e14e079cf05883cfe03cfed39afd47df0e02e67e12e,0xd3e5ad0e0242f08a762e72700d0e01f0f01e72e1d12e52e0d0501e50e03b57e1d52e03b52e1551e0553e051e02e65e01f3f3e04e2c2e400fe00fe42c2c1e419c46c9f00fe42c2c4520f3b8f2e9c1ed5fe0e4d5fe6e2c0e43e2c0e411447d4f3f6f7caf445f0e9c1ed5fe201e53e0503e62e50e12e00e14140e05e60e23e52e05050e13a3a3e06e9c1e00fe7ebb76bf2c2c730f6c8f2e00fe0ebbebeb2c1f5e5dfe2ebb2e5dfed2c2c50e0d4ebbd3b4f5dd5d1e5dfe001e2c503e00febbbb79df07d3f050444f5227c8f2e5dfe0e04e00fe0052c2c01e00fe3e079df006c7f5055000e65dfe1e01eff004110e57daf050e01e5d5d50e03e62250e02e00fe2e05052008a8a3e0ae00fe9e0bb5e076af1172ff1e00fe4e0d1e006ee621e000fe00febe0443f025e040e9cce4d00e2c0cee05e9c1e46c6f1a1a662f3e0d074e08eca8e9c8ace0de41e51e412e46c5f55661f0e4335507eca2e4caca1e9c5ecad40e2c3e40e9ad0e470e43e9c8a2eca53e0505e60e9c2e512e05050e9ccaca1e02e50e10e9ad4d40e01e61e11e00fe7e0400e2c0e0bb11ee0769f2c2c72ef1e00fe3e0d076e00fee61e00fe5ebb52c2c01e51ebb79cf0768f2c2c72df6c4f2e00fe0ebb3355662c0f5e3ffe2ebb2e3ffe1eef2e3ffed4dd2c2c22d2c450e06cd326fed5dd757df3fe522d6e3ffe52e06c3f50503e65050e01e00fe79cf2e05057c7f,0x5e1ae09e12e04def4e07f6f1e0ce6b5fece11e04e2d5d502e61e00fe1e02e00fe00ee0770f11736f1e00fe7e009ee61e1404e00febe070e058ff6e01e3b011d1e3b1e10e52e076ff76ef11735f734f3e3b5dcf1e0590f00550e12c3f0d3e2ad0e0243f0d0e01f1f660604d1e1455e3bdd1e058ff51e3b754e01e60e03e52e151e02e15500553e051e02e61f4f6e12e51e01e3b1e07553e01eec011d1eec77221e7d4774eec0e7fafa1e7dd771e17f6f2eec7edf0e07aaf07da74eec2e7733f72eec7709e70711a0fe]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 592 [0xa4d504321713d5043217504374d217b1d504321750436fd2178b50432178b50473210850475d321750475d7321088a504732108b3d5043217b3d5047321085043ac21750473ac210850a1d473210872d504732108e85043217e85047321085043e921750473e921085fa047321088c5047321085013e432175099d43217529d0432175029e43217503b47321088c503b4327b0d5043217b0d503b432108c8d5043217c1d5043217c1d503b43210850458d3217503b458d3210865046a321086504731768c504321086503b43210850460d3217650460d3210833d504321733d650432108509943217650994321088a6504321085f804321765f804321081a650432108500943217650094321085965043210865a043217506946a32108852f504321750913f43217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1852) (nx := stop_x_7) (dH stop_P 2057 2814 [0x3f6cff0b6cef0b0b4eaf54e9f50bd2273bf306f0bd2e0bd00594f04e0b552caf16fe16fe24af16fe16fe1fff1f7f2e16fedbabad0b808fd11fe11fed0b0b831f830f581ff472f471f5781ff02fe812fba811f1e16feba5d5a3e57b2f1c55352f2c9f4a4a249f551fef4a4ad5a5a0e5d0a0a0e5dd57755810f4a4a01fe01fe0e4add50e255d0fe55dd50ebb553b5502fe524a4a8a8a0e4a3b551e02fe0a1b1bd1e02fed02fed1b1bd1e02fe7f2f7eef0a0a7b1f7abf771e1b474e02fe0e700e7d75e02fe03e72e02fe3e74e1f5e7992c8f9e2cfe248f2e2cfe1f6fae2cfe02fed1b1b0e02fe807f7f1f7b0f774f22d001c2e02fe5e0f00d1e02fe0e0b351f6cdf02fe1c02fe02fe4e8f54e7f5351f552c7f2cfe2cfe247f2cfe2cfe1fdf1f5f2e2cfed1b1bd02fe807fd0a0ad990b81ff0bd77581bf81af580ff1b80ef1e2cfe1b5d2a3e57aff6cbf55350f2c6f4a4a246f551fcf4a4ad2a2a0e5d0afe0afe0e5472f471f55dd580df4a4a33fe33fe0e4ad22548ff55d005ec550b524a4a8a8a0e4a7559e2d9e2007f0f0e07aef01e26ccf2e25e1f00591f04e6f5534df07e2d2e28a03ee20e0dd1e0d50e2ddd5ddd51e8a331e01e22e122005e1d0e32e22e0441e09a9a4e1737f3dd34e0f00806f7fff1e3a4e23e605ee2de15e21e4ce3a00ee13e28e428e144110e40e26e8a9e2de1224e05e10e42e27e0d072e0ce66e29e8a,0xe8a3e02e2842f3cbf828f47ef0e02e622de43e29e48e21e4ae21e46d7f2e23e4d470e414e3f3bef18e8a6e26e8a8e27cfe22d551e2d0084ff54e217f5f7b7f6e273ef6d6f2774fdd73bf4ecf356f0e8a1e23e8a5e24451184bf44849f2e2838f833f823f81df0e22e8a05ee25e46d5f2e21e415517e22e48a8a1e24eca227e40e2d0e470e40e26e8a2d23e57b6f6d4f55355f0e8a251e24450e20e584af440e5837f5822f50e23e8a50e1d0050e2d5d50e25e8a1e6c1ebbd33e6cd4b4b01e6c7daf2ebb4d1e4b435e6cbb7e1f0ebb3e6c776f4b4b73df6d3f2e6c1ebb598f334e2f3bdf073dd7d595f7a7a2cef5e27fe2ebb2e27fe1faf6e27fe2d3e27febbdbbbbd6c34b4b0e6c07f4f85bbbbd22d1ebb1e05504e6c6d2f6cbb597f4ebf354f5e0fdd594f2cdf27febbbb27fe27fe201f1f9f3e27fe2d0d4b4bd001ebb7e1f35880e0836f832f821f81cf815f0814f1e27fe0332c4e57b5f856d1f55353f2ccf4abbbb55b6fe4a4ad2c2c0e57e1f350ebb0e5835f5820f5813f4a4a3ffe3ffe0e4add50e2550e0bb54cfe55d5d524a4a8a8a4a4a1e01e0b11febabad1e0bdbabad1e0b7eff11fe11fe7acf775fbaba73cf0b6d0f3e0b5e2f11fe11fe596f521f468f467f3bcf3bbf0b4d1eba4d2edf0b30bf5e0bdd1e11fe595fd0521f3e0b3b472f471f16fe2cbf9e16fe24bf2e16fe1f8fae16fe0bdbaba0e0b808f7f3f7b,0x8e4be2d8e23e01e2742f26e2f2e25e6f0059df04f0f3c7f08e8a1e28a8ace22e4d1a1e0881f1a5e2d1a7d71a667fd5e21e45e11e24e01e246e1f1a1a879f873f001e61e21e8a8e42e20e1a6def1a666f1e0be4dce09c9c1e46e0f88669f5e5f8e007ee67e41e2cdbe070e059bf0e08a004e9c0eda3e42a2ad1e1865f2a2a2e03eda6dff2a2a668f5e4f0091fe00da3c5f00dada6e8bfe1eda8bfe8bfe00eedadd1e2a667fddd1e059bfd1eda73c5f2e05eda3e1d2a2a1e02e10e42e0872f1e01e61eda8bfe8bfe4e11e4d22666f3e01e6a872f3e00e6a3e499d4e6a07fe07fe1e71e5ad0e71e0d71e1864f992e0da79e6a00ee7006a6a6e62fe1e6a7e62fe6e6a1e11e46def22d1e07e1d992e0da872f2e10e44e0d1e05e61e6a62fe62fe1e023ebb8e20bbbb7b9f815d34fe0d34fe502741f6daf25d0fdd566f4eef358f0e8a4e23e8a5e200859f3852f2ebb4484ff9a9a59a9ad44522844f407f82bf47ff0e22e8a021ebbd2230e2866f1e202ebb7b8fbb7adf33d00d300777f22740f1ebb599f35c0f3ddd334edf4e5f3c4f357f662cff6e47fe24cfbb8e47fe202f1fbf3e47fe862f2285df851f4ebb004ebb0e283cf406f834f82af826f81ef817f0e47fe602d25e516d9f551e3a11224e12e2100520e15150e22e8a4454e1858f000e5843f5829f50e200ee8a0e03e2000e10e22e01e273ff6d8f24e4f00dd001e64e26,0xd1f5e35fe2e25fe2e35fecbfe2e35fe41a21a21a41a0e25fe3e3efe7e25fe0d4f3f1add01aab54af549f5e35febe1a869f1a1a7bbfd1a1ad6edf1a6ebf1e1a5a5f35a4fd3d1a54af3549f4f7f41cf1e1a24ff1a3e35fe2b1e1a0e25fe1e3efe3e25fe0e3efe71a1a01ad332e2b1e1a77221e7d4771e4efece24fe4e4efe1a1a08fe08fe1a868f2e4efed2e7071e24fe1e72e4efe1e73e24fe0e74f5f1e792d0fde2ffe272ffe2ffe2e24fe2e2ffe203f2e2ffe420e1ad1a1a0e24fe224e1a4e24fe25e1a25fe1e1a867f1ad1a1a01a7bafd1a1ad6eaf1a0a1a1a331a1a5a3f35a2f7371a894f3893f4f4f41af1a3e2ffe21e2b24ef1a3e2ffe2b6b6b1e8d6b6b888e36e9f8ab3354af3549fd3d4224bc880cfe3373e31a330e7a24df9e39e1a1e244866f28b8b51a1a06e8f1a1a5a1f5c1f1a1a552f0e40e23e8a23e1a890f44fafa0e4131e411a1e42288ff488bf40e22e8abe205ee12e4d10e40e1de25e9f445a0f3e1d17be3a06ee1be4d46e1ce40e4b1144be16e7f8866df1e459ff42e11e4be3a8e18a4e127e13e4babad03ee16e6fbaba66cf5e8f4459efbe1dd1e1221e1d10e48e14ae3a09ee13e499d05ee11e1bd0e11e4dbe16e7113e79e3a06ee11e1a2e4227e1a6e044887f1a1a2e2882f00fafa0e0881f31e0d31e00e246e4f1a1a331a1a33880f877f1e4224e01e22e8a06ee06e3f2266af00ee00cee11e21e1,0x5bf0e28e99fe3e20e8a1e24eca03ee200e4d0e4d0e470e40e26e8a0e22e43e2443e1a3386cf1a1a7c1f8b7f1a1a8aaf6f5f1a1a5a7f8a4f1a1a895f2299fe0e8a0e23e8a244ce204d0d4d40e22e8a00ee49a9a9e21e47c0f0e404d0e4221e46f4f2e23e4d4744334f9ff2fe38e8a9e26e8a6e21e1a2e4225e1a0e9a1e2be3246f3f1a1a331a1a33dd1e48e28a8a2e32c2c1e8d2c2c884e38b2f337e0f0e36f2f8bb338a0f897f330e7a254f5e3d430e2330e06c3301e3d3d32338a8a0e31e19e03cfe5e06e11e3cfe1e05a6f0ce3a06ee1fafa01e3cfece0d0e078e0be1a86bf1a2e07bff00d32e06f1f1a1a331a1a31e1a253f5e01e1afa1a1a4e3cfe0e00e3cfe26fe1e3d0d2e01e1a451e06fe431e0ce26fe4e4cfe1a1a06fe06fe03e4cfe7e0fbb53e26fe7bdf01a06fe06fe1a6f0f2e4cfe734f3f575d30e26fe3355662d2f0d62e2b8ad6600662d003e26fed0e0205f660601e1a0e0224e1a2e26fe0e4cfe3e1a0e01e386af1a4e37bef337e0f0e38a9f336eff1a31a1a31a331a1a31a1a8a1e321e3252f5e34b4b1e8d112e85e0d334220bb8800fe00bb1e36eef803389ff896f33d0dd0d000e6251f9e07b7b1e8d7b7b888e30a0abc389ef389df737330e7a250f5e34224ab885c33ab3e31a2e3ae1a05fe05fe1a1e3efe1e25fe7bcf25fe1a05fe05fe1a3efe6ecf3e3efe3e25fe523f4f8f4f6f41df41bf35af1a2,0xee9a6e21e9a7c4f2e9a745f2e21e9a526f4fff424f35ef8e8a2e21e4c01ee27e9a00e9ad0e9ad0e9a70cee9a871f2e07e9a744f16faf70fe70fe671f2e04fefce3a06ee1d0e02be0d0e072e08a2e020e0be9a1e06fedde9a26e9a870f0e580cf0444e9a12e9a6f9f55670f72e9ad1e9a334fdf5535df07e9a8a4e9a27e4c08ee9a86ff05fe05fe80bf1e9a7c3f4e9a6f8f05fe05fe66ff3e9a525f4fcf422f35cf00ee4c00ee9add1e9a229e9a00e9ad0e9a404ee9afa2e9a1e08fed04ee9a86ef9980afd2e708e9a5e73e9a2e708ee4c6e9a228e44e20e42e21e47c2f2e46f6f2e21e4524f4faf421f3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 356 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 193 [0x50439a2175046a3217504732178c5043217503b4321765043217506943217395043217501843217ca50432175680432170850432175380432177a50432175a8043217f950432172850432175044832175d8043217880432167804321658043216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 356) (nx := stop_x_8) (dH stop_P 400 1589 [0x8cd8cdd1f8fddde0fed0e8c2dfe1b0f5e2dfe2e8c2e2dfe195f8e2dfefafa02fe11d011d002fe02fed1e1d02fe02fe58fed0e0d58fe711d702fe02fed700d205fcbfe203f9dfe78ffe111aff9e3dfe7efe2e3dfe194f2e3dfed1ea58feea1d58fedd1e02fed58fed08c58fe8c0d58fe67fe8ffe58fe1efe9dfe75e3dfe3bdadad9bdadad9b3b3bdddadaddd3b3bddd9b9bdddadadd3b3bdd9b9bdddde9fee8fe9cfe1b9f19fe1aef9e19fe88fe2e19fec5fe2e19fedd1edadddd1e3bdddd1e9bdd1efee9fee8fe67fe9cfe1b9feaead6e19feec6a6ad5b6a6ad5bececdd7eaead0e6addddd71eecddd78c8cd0e5bddddd6a6addececddd5b5bdde9fe19fee8fe76a7d7ec7d75b7d9dfe3dfe7d7dd1c8f1c7fe3fe1efe1adf9e1efeddfe6e1efeead3e1efedafe2e1efe0b11d011d00b0bd1e1dd0b0bd2e0d11dd0b0bdd00d8ffe58fe9cfe1b9fdddd1ea58feea1d58fedddd0b0b03fe03fed0bd58fed08c58fe8c0d58fe3dfed58fe19fedd67fe1acf9e67fe1a1f67fe67fe0e58fed9fef4fef4fe58fef4fe58fe44fe58feea58fe44fe58feea58fe5eeafa39fe39fed1eead39fe39feddfafad1eead39fe39feddfafaddddd4eead2eead01eeea2e8cd8c1eead39fe39fed1e8c1eead39fe39fed1e8cdddd7eea0e44fed00eeeafa39fe39fed1eeadd39fe39fedddfafad1eead39fe39feddfafaddddd7eead2eea44fe3eea,0xb4feb3fe1217f1dddde0fe111b4f5e5bfe2e8c2e5bfedbfe0e5bfecc1fafacc1eadeaf4fef4fe1f4fe10eea3e422d1eead22dd44d2eea280fea722261f744239f720bf7e5fe8ecc1eeacccc7eea280feadd1e226df7d48c78c4248f7ddb5fe7dd21cf73eea6ecc1eead2eead4422d1eeadead22dd44d280f3eea9ffe22260f24cf44238f220f20afc8fe1cdfeadeadd1e225df005fd48c005f8c4233f005fddb6fe005fdde2fe005f3eea03cf03cf6ecc1eeaccccaeea5ecc1e03fed03febc22d1e03fed03fed22dd2e03fedbcbcd722d2e03feb7fe03fe7bcbc237f7209f71ccf1bfedefe9e81fe1a6f81fe81fe1bfe39fe1bfeaefe39fe1bfe7739fedd1e2d703feb7fe03fedd1ebc245f7dd1ecf7dd219f72e39fe1e1bfe39fe39fe1e03feab22d1e03fed22d1e03fedababdd22db7fe3e03fe24bfabab236f21ff208f1dafc7fedd1e2dd03fed03fedd1eab22ffddd1fcfdddb1fed1e1bfe1b2f9e80feaffe80fe80fe1bfe39fe1bfe197f39fe1bfe39fe1bfe39fe1bfe1bfe39fe39fe1bfe1bfe39fe39fe0cfe0c0cd5e8cd0c0cdd0cfe0cfed1e8c70c0cd70cfe0cfed2e8cccfe8c7207f71caf4ffe1b1f5e4ffe2e8c2e4ffeadfe2e4ffedd1e0cd7dd1e0cfed78cccfe8cdd1e9f7dd217f70e8c3e4ffefafa5cdbdbd5e8cd8cddbdbdd5c5cd1e8cd8cddbdbdd5c5cdccfe3e8c21ef206f9efee4fedd1edbdddd1e5cdd,0xe1a9f8c8e59fe1bfe21bfedcfe21bfe21bfe20eea3e422d2eea2d8fea2cef2212b4f4411eea275f22265f250f4423ef1213fedfe18ecc1eeacccc7eea2d8fead11e22caf4d18c48c12aff40eead1b5fe4d1b6fe40eea6ecc0eea3e422d2d8f3eea2cdf222e0eadeadd1e22bcf1d08c18c029ef14eea285fea274f22264f24ff0023df1212fecfe121cf1dddde2fe18ecc1eeacccc6eea9ecc1e03febb22d1e03fed03fed1e2d2e03fe2bbf03fe2b3f2b2fbbbb2a2f2a1f293f22284f273f2e03fe24efbbbb23cf223f211f210f1e1f1d1f1d0f21b7f9e41fe1a8f3e41fe19ef19df3e41fedd1e2dd03fe2bbf03fedd1ebb2acfd0e03fedd1ecfddd1fcfdeaead3e41fe1bfe221e03fe011d1e03fe10e2112bbf3e03fe2b1f0e02a0f1d11e2d103fed03fed08c18c029bf10e03fe292f11283f1e03fe24df0023bf120ff20efebfee6fe1219f1ddddb1fe11dffe9e82fe1a7f82fe82fe121119cf19bf221bfe1bfe221bfe1bfeeaf4fef4fe11bfe100fe9c9cd5e8cd9c9c0dd00fe00fed02e8cb8fe8c291f9c9c282f272f00fe00fe263f1e8c222f020dfc9feeafe66c6fe5e49fe2e8c2e49fe9bfe2e49fed09c9cea0ddd000fe00fe03fe0dd8cb8fe1e8cd01e9fdd01f8fdeaead3e49fe0fafa6c11d1e8cd2e8cd8c1e1dd6c6cd1b8fe3e8cd1ea1ea1d1dd1e6cd18cd1e8c290f11281f271f6c6c262f1e8c23af8c221f120cf,0x4ee28c2e22ecf6e22caf2e22bcf22b5f442a5f1eea288fea278f2e03fe26df2e225df2251f44240f226f216f1f5f1d4fbeea6ecc1eeaccccaeea8ceaea8e8cd9a1e22ecf44eea2d0f222bef1e8c2a4f8c2aff4d9ad9a29ef41eea287fea277f22266f1e8c248f4d9ad9a233f4225f215f1f4f1d3f8ecc9eea6ecc6eea1e03fe8c22e8c3e03fedd1e2dd8c8c1e03fe2def222d9f2cff2e03fe1e8c2a3f8c2acfddddd29bfd294f22286f276f2e03fe1e8c23ff8c245fddddd22ffd224f214f1f3fe7fe21b8fae59f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 22 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x5043216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (dH stop_P 400 49 [0x3feeaead8ceaead8c03fe03feddeaeadd03fe03fedd8c8cddeaeadd03fe03fedd8c8cddddd44fed9e44fed2e44fed3e]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17568485850675904512
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 18) (p2 := 50) (p3 := 58) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129909__k13

theorem PEqualNP.Outside.V_meta_129909__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17568485850675904512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17568485850675904512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129909__k13.upper, PEqualNP.Outside.V_meta_129909__k13.lower⟩
