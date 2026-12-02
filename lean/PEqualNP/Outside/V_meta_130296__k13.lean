import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_130296__k13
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
def WT : Nat := 0xffffffffffa8ffa8ffffffffc0c0c0c0ffffffff50505050ffffffff44444444ffffffff03030000ffffffff003c003cffffff00ff00ff00ffffeeecffffeeecffffaaa0ffffaaa0ffffaa88ffffaa88ffffa8a8ffffa8a8fffefffeff00ff00fffcfffcfffcfffcfff4fff4ff00ff00fff0ffc0fff0ffc0fff0fcf0fff0fcf0fff0ccccfff0ccccfff0ccc0fff0ccc0fff05550fff05550ffdcffdcff00ff00ffcfccccffcfccccffccccccffccccccffccaa88ffccaa88ffc4ffc4ffc4ffc4ffc3ffc3ff00ff00ffc3ffc300000000ffaaff88ffaaff88ffa8fffcffa8fffcffa0fff0ffa0fff0ff88ffccff88ffccff77ff33ff00ff00ff5fff0fff00ff00ff55f050ff55f050ff55cc44ff55cc44ff50ff50ff50ff50ff3cff3cff3cff3cff3cff3cff00ff00ff30ff30ff00ff00ff11ff11ff00ff00ff0fff0cff0fff0cff0fcc0cff0fcc0cff0cff0cff0cff0cff0cff0cff00ff00ff0aff08ff0aff08ff05ff05ff00ff00ff00ffaaff00ffaaff000f00ff000f00fefefefef0f0f0f0fefefefeccccccccfdfd0000fdfd0000fcffccccfcffccccfcfcfcfc54540000fcfcccccfcfcccccfcfca8a8fcffa8aafcfca8a8fcfca8a8fcf4fcf4fcf4fcf4fc54fc54fc54fc54fbfbfbfbf0f0f0f0fafafffffaf0fff0fafafafafa00fa00fafafafac8c8c8c8fafafafaaaaaaaaafafaf8f8fafaf8f8fa00fa00fa00fa00f8f8f8f8f8f8f8f8f6f6f6f6f6f6f6f6f5f5f5f5f0f0f0f0f5f5f500f5f5f500f5f5f0f0f555f000f5f5f0f0c4c4c0c0f5f5f0f0aaaaaaaaf5f5c4c4f5f5c4c4f5f0f5f0f5f0f5f0f5c4f5c4f5c4f5c4f500f500f500f500f4f4f4f444444444f4f4f0f0f4f4f0f0f300f300f300f300f2f2f3f3f2f0f3f0f0fff0fcf0fff0fcf0ffc0ccf0ffc0ccf0fcf0fcf0fcf0fcf0faf0f8f0faf0f8f0f0fafaf0f0fafaf0f0f0f0f0a0f0a0f0f0f0f0f030f030f0f0f0f0ccccccccf0f0f0f0c0c0c0c0f0f000f0f0f000f0f0f00000ffff0000f050f050f050f050f030f030f000f000efefefefccccccccefefef00efefef00eeeeffffeeccffcceeeeeeeeee00ee00eeeeeeeee0e0e0e0eeeeeeeeaaaaaaaaeecceecceecceeccee00ee00ee00ee00eca0eca0eca0eca0ebebebebaaaaaaaaeac0eac0eac0eac0dfdfccccdfdfccccddffccccddffccccdddfccccdddfccccddddddddccccccccddddccccdd55cc00ddddccccd0d0c0c0ddddccccaaaaaaaadcdcdcdc50505050dcdcccccdcdcccccd000ff00d000ff00cfcf8a8acfcf8a8acf00cf00cf00cf00cececfcfcecccfccce0ace0ace0ace0accff88aaccff88aacceecceecceecceeccccccccf0f0f0f0cccccccccc88cc88cccccccccc0ccc0cccccccccc0c0c0c0cccc8888cccc8888cccc0000ffff0000cc0ccc0ccc00cc00cc00ff00cc00ff00c8c8c8c8c8c8c8c8c3c3c3c3f0f0f0f0c3c3c3c3ccccccccc3c3c3c3c0c0c0c0c3c30000c3c30000c0eac0eac0eac0eac0c0c0c0fffcfffcc0c0c0c0c0fcc0fcc00cc00cc00cc00cbcbcbcbca8a8a8a8bbbbffff8888ccccbbbbbbbbbb00bb00bbbbbbbbb0b0b0b0b3b3f3f3a0a0f0f0b000ff00b000ff00afafffffa0a0f0f0afafafafaf00af00afafafaf8c8c8c8cafafa0a0afafa0a0af0faa00af0faa00aaffaa00aaffaa00aaaaffffaa00ff00aaaaffffa0a0f0f0aaaaffff8888ccccaaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaa2aaa2aaa2aaa2aaa0aaa2aaa0aaa2aa00ff00aa00ff00aa00aa22aa00aa22a8a8aaaaa8a8aaaaa0ffa0a0a0ffa0a0a0a0a2a2a0a0a2a2a0a0a0a0aaaaaaaaa0a0a0a0a0aaa0aa8f8fcfcf8888cccc8e8e8e8e8e8e8e8e8c8c8c8c8c8c8c8c8a0a8a0a8a0a8a0a88aa88aa88aa88aa88888888aaaaaaaa8888888888aa88aa80aa80aa80aa80aa7f7f3b3b0a0a0a0a7f7f2f2f22222222777733337755330077773333707030307707330377003300770077007700770076767676767676767575303000000000747430307474303073737373505050505f5f5f005f5f5f005f5f0f0f5f550f005f5f0f0f4c4c0c0c5f5500005f5500005f505f505f505f505f130f035f000f005e5e5e5e5e5e5e5e5d5d0c0c000000005c5c5c5c5c5c5c5c5c5c0c0c5c5c0c0c5757030357000300575703030000000055ff50f055ff50f055f5000055f5000055f055f055f055f0557700005577000055550000f5f5f0f055550000ddddcccc5550fff05550fff0550055505500555054540000fcfcfcfc50f050f050f050f0505055505050555050505050dcdcdcdc50505050545454544f4f4f4f444444444f004f004f004f004c5f4c4c4c5f4c4c4c4c4c4c4c4c4c4c45cf44cc45cf44cc44444444f4f4f4f444444444545454543f3f3f3ffcfcfcfc3f3f3f3f3f3c3f3c3f3f3f3f030300003c3c3c3cffff3c3c3c3c3c3c00003c3c3c3c0000ffff00003c3c00003c3c00003b003b003b003b003a3a3a3a3a3a3a3a33333333ff00ff0033333333333033303333333311110000333333331010101033330000ffff00003333000003030000330333033300330032323232000000003131313130303030313130302222222230b030b030b030b03030303030fc30fc2f002f002f002f00232323230000000022223333ff00ff0022223333220033001e1e1e1e1e1e1e1e14141414141414141010ff101010ff100fff0f000fff0f000fff00f00fff00f00ff000000ff000000f0f0f0fff00ff000f0f0f0f0f0c0f0c0f0f0f0f050500000f0f0f0f040404040f0f000a0f0f000a0f0f0000ffff00000f0f0000030300000f030f030f000f000e0e0e0e000000000d0d0d0d0c0c0c0c0d0d0c0c0a0a0a0a0c0c0c0c0cfc0cfc0c00cccc0c00cccc0b0b0b0b000000000a2a0a2a0a2a0a2a0a0acccc0a0acccc0a0a2a2a0a0a2a2a0a0a0f0fff00ff000a0a0f0f0a000f000a0a08080a0a08080a080a080a080a0803030303fffcfffc0303030303fc03fc03030000ffff000002aa02aa02aa02aa00ff00ff00fc00fc00ff00aa00ff00aa00ff000a00ff000a00c0cccc00c0cccc00aacccc00aacccc00aa22aa00aa22aa00aa008800aa008800a800a800a800a8003c003c003c003c000f000c000f000c000ccccc000ccccc000c000c000c000c0000f0f00000f0f000000000ffffaaaa00000000fffcfffc000000003c3c3c3c0000000000ff00aa0000000000f000f00000000000cc00ccffffffffaaaa0000ffffffff55550000ffffffff3c3c3c3cffffffff32323232ffffffff0e0e0e0effffffff02020202ffffd0d0ffffd0d0ffffb0b0ffffb0b0ffff0a0affff0a0affff0303ffff0000ffff00aaffff00aaffff0000aaaa0000ffff000000550000fff50000fff50000fff1fff1ff00ff00ffddccccffddccccffcdffcdff00ff00ffbbffbbff00ff00ffafffafff00ff00ffaaff00ffaaff00ffa8ffa8ffa8ffa8ff00ccccff00ccccfefefefe02020202fefefefe00000000fdfdfcfcfdfdfcfcfdfdfcfc00000000fdfdccccfdfdccccfcfcfcfcff00ff00fcfca8a800ff00aafcfc0000fcff0000fafafffff0f0f0f0fafafafafefefefefafafafa32323232fafaf0f0fafaf0f0f7f7f2f222222222f7f7000055550000f5f5f0f0f500f000f5f5f0f055550000f3f3f3f3fcfcfcfcf3f3f3f3f700f700f3f3f3f3f3a2f3a2f3f3f3f322222222f2f2f3f3f0f0f0f0f0f0f0f0fdfdfcfcf0f0f0f0f0fcf0fcf0f0f0f0f0aaf0aaf0f0f0f0aaaaaaaaf0f0ccccf0f0ccccf0f00000fcfc0000f00f0000f00f0000f000fff0f000fff0f000f0f0f000f0f0eeeeffffcccccccceeeeeeeefefefefeeeeeeeee0e0e0e0ee0e0e0e0e0eee0eedfdfcece0a0a0a0adfdf000055550000ddddccccdd00cc00ddddcccc55550000dddd0000dddd0000cfffcccccfffcccccfcfcfcffcfcfcfccfcfcfcfdf00df00cfcfcfcfcf8acf8acfcfcfcf0a0a0a0acececfcfccccccccccccffccccccffccccccccccfdfdfcfcccccccccccfcccfcccccccccccaaccaaccccccccaaaaaaaaccccc0c0ccccc0c0cccc0000fcfc0000cc44cc44cc44cc44c8c8c8c8c8fac8fac3c3c3c3c2c2c2c2c0c0c0c0fefefefec000ccccc000ccccbebebebebebebebebbbbbbbbbbaabbaaafafafafafaaafaaabababababaaabaaaaaaffaaaaaaffaaaaaa0000ffff0000aa0faa00aa0faa00a8a8a8a8fcfcfcfca2a2a2a2a2a2a2a2a0afa0a0a0afa0a08a8a8a8a8a8a8a8a7f7f0000555500005f005f005f005f0057570303575503005757000057570000555f444c555f444c555544445555444455551010555510105555000000000000505000005454000050500000505000004f4f00004f4f00004e4e4e4e4e4e4e4e444c444c444c444c444400005454000044440000444400003fff2aaa00ff00aa3f3f3f3f323232323f3f3f3f0e0e0e0e3f3f3f3f0202020233333333f0f0f0f03333222233332222333310103333101032323232fefefefe3232323232fa32fa30303030fefefefe30303030f0f0f0f030303030302030202f2f00002f2f00002e2e2e2e2e2e2e2e222233330000000022222222aaaaaaaa11111111000000000fff0ccc0fff0ccc0faf00aa0faf00aa0f0fcccc0f0fcccc0f0f0f0fcccccccc0f0f0f000f0f0f000f00fff00f00fff00e0e0e0efefefefe0e0e0e0e0eee0eee0ccc0ccc0ccc0ccc0c0c0c0cfefefefe0c0c0c0ccccccccc0c0c0c0c0c080c080aff0a0a0aff0a0a0a0aaaaa0a0aaaaa0a0a0f0f000000000a0a0a0aaaaaaaaa0a0a00000a0a0000050505050000000003030303ffaaffaa00ffcccc00ffcccc00ff00ff0000000000ff00f000ff00f000f0fff000f0fff000aaaaaa00aaaaaa00aa000000aa00000057000300570002000a000a000a000a00000000f5f5f0f000000000f4f4f4f400000000ddddcccc00000000dcdcdcdcfffffffffff0fff0ffffffffffccffccffffffff30303030ffffffff0c0c0c0cfffafffaff00ff00fff5fff0ff00ff00ffeeffeeff00ff00ffddffccff00ff00ffccffccffccffccffaaffffff00ff00ff0aff00ff0aff00fcfcfcfcfcf0fcf0fcfcfcfcfcccfcccfcfca8a8ffffaaaaf8f8fcfcf8f8fcfcf2f2f2f2f2f2f2f2f1f1f1f100000000f0faf0f0f0faf0f0f0f0f0f0ff00ff00eeeecccceeeeccccececfcfcececfcfceaeaeaeaeaeaeaeacdcdcdcd00000000ccccccccff00ff00cccc0000cccc0000ccc0ccc0ccc0ccc0cc0ccc0ccc0ccc0cc0ccc0ccc0ccc0ccc0c00000ffff0000bbbbbbbb00000000afafafaf00000000aeaeaeaeaeaeaeaeaaa0aaaaaaa0aaaaaa80aa80aa80aa80a8a8a8a8aaaaaaaaa8a0a8a0a8a0a8a075753030757530305f5f4c4c5f5f4c4c5d5d0c0c5d5d0c0c5757030357570302575702025757020255ff44cc55ff44cc555f0000555f00003f3f3f3f3c3c3c3c33333333cccccccc303030300000000030300000ffff00002a2a2a2a2a2a2a2a22aa22aa22aa22aa0f0f0f0ff0f0f0f00c0c0c0c000000000c0c0000ffff000003000300ff00ff00000fcccc000fcccc0000eeec0000eeecfffffffffffcfffcffffffff00aa00aaffffaaaaaaaaaaaafffcfffcffa8ffa8ffa0ffa0ffa0ffa0ff00cc00ff00cc00fc00fc00fc00fc00faf0faf0faf0faf0f5550000f5550000f4f4f4f400000000f3f3f3f3f3f2f3f2f0f0f0f0fefefefef0f0c0c0f0f0c0c0f0c0f0c0f0c0f0c0f000ff00f000ff00dcdcdcdc00000000d5d5c0c0d5d5c0c0d5d5c0c000000000cfcfcfcfcfcecfceccccccccfefefefec4c4c4c4c4c4c4c4c3c3c3c382828282c0c0c0c0c0d0c0d0c0c0c0c0c0c4c0c4c0c0c0c000000000aaaaaaaaffffaaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa909090909090909080808080aaaaaaaa77773333555500005f5f0f0f555500005f5f00005f5f000055ff000055ff0000555555555500550055555050555550503f3f3f3f3f2a3f2a3f3f3f3f222222223f3f3f3f0a0a0a0a3c3c3c3c0000000033333333fcfcfcfc32323232fafafafa3232323222222222232323232222222220202020aaaaaaaa0ff00ff00ff00ff00f0f0f0ffcfcfcfc0f0c0f0c0f0c0f0c0e0e0e0eeeeeeeee0e0e0e0e0a0a0a0a0b0b0b0b0a0a0a0a08080808aaaaaaaa0000000055550000ffff000000000000fffcccccfffcccccfff0ff00fff0ff00fff0f0f0fff0f0f0ff0aff0aff0aff0aff00fff0ff00fff0fcfcfcfcfca8fca8f0faf0faf0faf0faf0f0fff0f0f0fff0ececececececececcececececececece666666666666666657570303555500003f003f003f003f003e3e3e3e3e3e3e3e30f030f030f030f01010101010101010ffffffff22222222ffffffff0a0a0a0affff000055550000ffc0ffc0ffc0ffc0fefefefeaaaaaaaafcfcfcfcfc00fc00fcfc0000fcfc0000fcf0fcf0fcf0fcf0fbfbfbfbaaaaaaaafafafafa00000000f0f0f0f030303030efefefefaaaaaaaaeeeeeeee00000000eeeceeeceeeceeece0e0e0e0e0e0e0e0d0d0c0c0ddddcccccccccccc0c0c0c0cc4c4c0c0f5f5f0f0bfbfbfbfaaaaaaaaababaaaaababaaaaaaaaffff00000000aaa0eeecaaa0eeecaa0aaa0aaa0aaa0aa0aaa0aaa0aaa0aa55005500550055003f3f3f3f303030303f3f3f3f0c0c0c0c333330303333303033003300330033000f0f0c0c0f0f0c0c0303000003030000020202020202020200ff00cc00ff00cc00fc00fc00fc00fc000f0000000f00000000000000aa00aaf0f0f0f0a0a0a0a0cccccccc888888883c3c3c3c282828280aaa0aaa0aaa0aaa0000000000ff0000e0e0e0e0eeeeeeeec8c8c8c8fafafafac000c000ff00ff00babababababababa7777333377003300777733330000000070707070707070705f5f0f0f5f000f005f5f0f0f00000000313130303131303030003000ff00ff000d0d0c0c0d0d0c0c0c000c00ff00ff0003030303fcfcfcfc0000aaaa0000aaaa00000000ffaaffaa00000000fafafafa00000000eeeeeeee0000000000fc00fcff0fff00ff0fff00ff03ff03ff00ff00f0fff0f0f0fff0f0aa88aa88aa88aa8803030303ff00ff000303030303000300ff0f0000ff0f0000f3f3f3f3f3f0f3f0f3f3f3f3f300f300f0ff0000f0ff0000f0f0f0f0f000f000cfcfcfcfcfcccfcccfcfcfcfcf00cf00cfcfcfcf8a8a8a8acfcfcccccfcfccccccffccccccffcccccccccccccc00cc00a8a8fcfca8a8fcfc00000000fefefefe00000000f0f0f0f000000000ccccccccffffaaaa00ff00aafff0fff0ff00ff00ffccffccff00ff00ff55ff55ff00ff00f4f4f4f4f4f4f4f4cc00cc00cc00cc003f3f3f3f2a2a2a2a30303030202020200c0c0c0c0808080800cc00cc00cc00cc0000fff00000fff0fffff0f0fffff0f0fff3fff3ff00ff00ffcfffcfff00ff00ff3fff3fff00ff00f3f3f3f3a2a2a2a28888888888888888575703035757020233330000333300000303030303020302c3c3c3c300000000c0c0c0c0d0d0d0d0c0c0c0c0c4c4c4c4bbbbbbbbaaaaaaaaafafafafaaaaaaaaaaaa0000aaaa000030303030fcfcfcfc0c0c0c0cfcfcfcfcfffffffffcfcfcfcababababaaaaaaaa3f3f3f3f3f003f000fff00000fff0000fcfc0000ffff0000f3f3f3f3f2f2f2f2cfcfcfcfcecececea8a8a8a8a8a8a8a833333333303030300f0f0f0f0c0c0c0c00f000f000f000f0f5f50000f5f50000dcdcdcdcdcdcdcdca0a0f0f0a0a0f0f055505550555055504444444444444444ffffff00ffffff00ffaaffaaffaaffaac0c0c0c0f0f0f0f0c0c0c0c0cccccccc0f000f000f000f00ff550000ff550000c0c0c0c0fcfcfcfc2222222222222222555555550000000000000000ffff0000fffcfffcff00ff0000000000aaaaaaaafcfcfcfcf0f0f0f0fcfcfcfccccccccc33333333332233220f0f0f0f0f0a0f0af5f5f0f000000000ddddcccc000000000000cccc0000ccccfffffffff0f0f0f0ffffffffccccccccf000f000f000f000ff000000ff000000505050505050505033333333330033000f0f0f0f0f000f00f0f00000f0f0000054545454545454548888cccc8888ccccfcfcfcfca8a8a8a8fff00000fff00000f5f5f0f0f5f5f0f0ddddccccddddccccd0d0d0d0d0d0d0d0b0b0b0b0b0b0b0b0aa00aa00aa00aa000303030300000000fefefefefefefefef0f0f0f0fcfcfcfcccccccccfcfcfcfcffffffffffaaffaa32323232323232323c3c3c3c3c3c3c3cff33ff33ff00ff00ff0fff0fff00ff00f3f3f3f3f0f0f0f0cfcfcfcfcccccccca0a0a0a0a0a0a0a00e0e0e0e0e0e0e0e030303030202020200ff000000ff00000f0f00000f0f000000aa00aa00aa00aa0000ff000000ff000a0a0a0a0a0a0a0aaaa0aaa0aaa0aaa0fafafafafafafafa0c0c0c0c0c0c0c0c303030303030303000000000fcfcfcfcf0f0f0f000000000cccccccc0000000033333333222222220f0f0f0f0a0a0a0a3f3f3f3f0000000000000000ff00ff00fff0fff0fff0fff0c0c0c0c0c0c0c0c0fcfcfcfc00000000ffffffffaaaaaaaaeeeeeeeeeeeeeeeeffffaaaaffffaaaaf3f3f3f300000000cfcfcfcf00000000ffffccccffffcccc33333333000000000f0f0f0f00000000fcfcfcfcfcfcfcfcffffffffff00ff005555000055550000ff00ff00ff00ff00ffffffff00000000ffff0000ffff0000ccccccccccccccccf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa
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
def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 := dS 4 [0x213]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 9114861777597660798
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,5,10]]
def s1_d_2 := dS 90 [0x73e213e4d21393e2138dd2130a8083362f013010d130cad13018d13e925930ba230252d302ca3028ed391d7813]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 15 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 73 [0x3902144902140210840a82146b0214790214021594e90214ec02146c021402781491d0214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 15) (nx := s1_x_2) (dH s1_P 0 18 [0xdddd2ddddd1ddddd0d]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 12 = s1_d_3.length := by decide +kernel
def s1_d_4 := dS 4 [0x213]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 12) (nx := s1_x_3) (dH s1_P 0 12 [0xdddddddddddd]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 10272304543006887566
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,128]
def s2_QM : List Nat := [1,16,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 := dS 4 [0x213]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 := dS 4 [0x213]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 16782920098433788136
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,64,128]
def s4_QM : List Nat := [1,2,4,16]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 := dS 4 [0x213]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12948046500200494
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 4095 4 12 4096 68736258049 281474976710655 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 255020220199601034
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false),(12297829382473034410,3,[3,2,1],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,128,256,512]
def s6_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_3 := dS 12 [0x20854992154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 2 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := by decide +kernel
def s6_d_4 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (dH s6_P 2 4 [0xdd1]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 264027556895392682
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,128,256,512]
def s7_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 1 [0x0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 787579002338282222
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s8_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 0 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3074879564525873836
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false),(14757395258967641292,4,[2,3,0],true),(71777214294589695,3,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2),(0,1,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7,9,11,13],[0,1,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128,512,2048,8192]
def s9_QM : List Nat := [1,2,16,64,256,1024,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 13 13 511 7 9 512 18049651735527937 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[3,1,2,0,9,5,7,4,6,13,14,10,17,8,11,12],[16,18,19,20,15,21,22,24,25,27]]
def s9_d_2 := dS 24 [0x382fb83496942d302d69a83]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 13 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 3 = s9_d_2.length := by decide +kernel
def s9_d_3 := dS 96 [0x990cdd14790ddd5439d02b846928bb84e0e02b8402d692146942d214496925449042db84e62f215469a825402d0a8b84]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 3) (nx := s9_x_2) (dH s9_P 13 6 [0xd90ed9d]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 12 = s9_d_3.length := by decide +kernel
def s9_d_4 := dS 179 [0xcdd1540cdd21550ddd1540ddd21550edd215569215469215b85028bb84e0e0215502d9c021502d021b850219b2f55042d21b8502137d5530d49025549025b8549042d15589e0215502151e2f50a825b8502d0a8155021577d5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 12) (nx := s9_x_3) (dH s9_P 13 47 [0x22d200d08a7a2a0aba3d09a05ad5a0d19d0026a0d16ad22d0d3090dd2]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 22 = s9_d_4.length := by decide +kernel
def s9_d_5 := dS 59 [0x9c0215530d021550215b85028b15502d02155042d215549021550a82155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 22) (nx := s9_x_4) (dH s9_P 13 155 [0x2022ea24a0e242dd20e1224a33220e09a01a1a40e0dd00e1001a330e00e20fa2012a1ddaca8aaa2e4dd2e400d2021e0d103a3a30dd0e1210a1e61102ad0221e62d22117a0e102d0121e832dd1d0e101e52dd211001e50dd1001120d00e101e730]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 8 = s9_d_5.length := by decide +kernel
def s9_d_6 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 8) (nx := s9_x_5) (dH s9_P 13 13 [0xdddd1d1d1d1dae]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 4611193429701836798
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192]
def s10_QM : List Nat := [1,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 7 13 3 8 78536544841 549755813887 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0xeee]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 9262356915991249034
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,128,32768]
def s11_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 0 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 9270801294143553704
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,5,7,15],[0,1,2,4,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,128,32768]
def s12_QM : List Nat := [1,2,4,16,64,256,512,1024,2048,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 4095 4 12 4096 68736258049 281474976710655 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x4e]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9331600816840147328
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,5,[0,1,2],true) := mkSlice (w := 8) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,5,[0,1,2],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[7,8,15],[0,1,2,3,4,5,6,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [128,256,32768]
def s13_QM : List Nat := [1,2,4,8,16,32,64,512,1024,2048,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 8191 3 13 8192 67117057 549755813887 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 1 [0xeee]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 9865285516065802472
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,5,6,7,11,15],[0,1,2,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,32,64,128,2048,32768]
def s14_QM : List Nat := [1,2,4,16,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0x3e]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12141889865927141504
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[7,11,13,15],[0,1,2,3,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [128,2048,8192,32768]
def s15_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 1 1 [0x4e]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 12172289627275438316
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12609145457021333244
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(6148914691236517205,3,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s17_QM : List Nat := [1,2,256,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1]]
def s17_d_3 := dS 13 [0x1085426d2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 2 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := by decide +kernel
def s17_d_4 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (dH s17_P 2 4 [0xdd1]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 16765468383585691818
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,7,11,13,14,15],[0,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,128,2048,8192,16384,32768]
def s18_QM : List Nat := [1,4,16,64,256,512,1024,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,13]]
def s18_d_3 := dS 110 [0x2892f14021db2f40a80854021bc2f44a01540b82f15453e0214fde0154028d154027a2f14d9025402c6d54852f0214b4d025402ac2f54]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 15 = s18_d_3.length := by decide +kernel
def s18_d_4 := dS 85 [0x3902155490215502108550a821556b0215579021550215955e902155ec021556c02155027815591d02155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 15) (nx := s18_x_3) (dH s18_P 1 22 [0xd0d01d0dddd0dd0dddd0dd]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 12 = s18_d_4.length := by decide +kernel
def s18_d_5 := dS 5 [0x2154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 12) (nx := s18_x_4) (dH s18_P 1 16 [0x9e0dddd1e0dddddddd]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 985755124203658
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,5,[4,3,2,1],true) := mkSlice (w := 1) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,4,1,3],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false),(12297829382473034410,5,[4,3,2,1],true),(281470681808895,4,[0,1,2,3],false),(1085102592571150095,4,[0,4,1,3],false),(4222189076152335,3,[0,4,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(2,0,3)]),(0,[(1,1,2)]),(1,[(3,0,3)]),(1,[(1,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,7,15,16,17],[0,2,4,5,6,8,9,10,11,12,13,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,128,32768,65536,131072]
def s19_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 9 9 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,0,2,4,5,9,8,10,11,3,6,7,12,13]]
def s19_d_3 := dS 27 [0x84eb83434df5d15434d2b8e1d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 9 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 3 = s19_d_3.length := by decide +kernel
def s19_d_4 := dS 61 [0xf5d01535084e153502b83e1d54902b83534d215e1d534d21b83534d215385]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 3) (nx := s19_x_3) (dH s19_P 9 7 [0x78d55dd]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 7 = s19_d_4.length := by decide +kernel
def s19_d_5 := dS 56 [0x2153e1d6021b835bb02153602153386490215360210853634d21535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 7) (nx := s19_x_4) (dH s19_P 9 28 [0x3add83d112a376631a5d0a442d4d2d00]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 7 = s19_d_5.length := by decide +kernel
def s19_d_6 := dS 6 [0x21535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 7) (nx := s19_x_5) (dH s19_P 9 27 [0xe1223d20e1d112dd20e133dd90dde0]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 770096758862638828
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,7,[0,4,2,3],false) := mkSlice (w := 0) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (14757395258967641292,5,[4,3,2,0],true) := mkSlice (w := 2) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (3689292520605548544,4,[2,3,0],true) := mkSlice (w := 16) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (14757170082422194176,4,[2,3,0],true) := mkSlice (w := 18) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_13 : SliceProp true s20_R s20_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,7,[0,4,2,3],false),(12297829382473034410,6,[1,2,3,4],false),(71777214294589695,5,[0,1,4,2],false),(1085102592571150095,5,[0,1,4,3],false),(14757395258967641292,5,[4,3,2,0],true),(2459565876494606882,5,[2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(3689292520605548544,4,[2,3,0],true),(14757170082422194176,4,[2,3,0],true),(14355442858917939,3,[0,4,2],false),(23925738098196565,3,[1,4,2],false),(217020518514230019,3,[0,4,3],false),(361700864190383365,3,[1,4,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_13
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(0,2,3)]),(1,[(0,1,2)]),(0,[(1,2,3)]),(1,[(1,1,2)]),(0,[(2,2,3)]),(1,[(2,1,2)]),(0,[(3,2,3)]),(1,[(3,1,2)]),(1,[(0,1,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)]),(1,[(0,2,3)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(5,[(1,0,1)]),(5,[(3,0,2)]),(3,[(1,1,2)]),(2,[(1,1,2)]),(5,[(2,0,1)]),(5,[(0,0,2)]),(5,[(3,1,2)]),(5,[(3,0,1)]),(5,[(0,1,2)]),(5,[(1,0,2)]),(5,[(1,1,2)]),(5,[(0,0,1)]),(0,[(0,2,3),(1,2,3)]),(1,[(0,1,2),(1,1,2)]),(0,[(1,2,3),(0,0,4)]),(0,[(0,1,2),(1,2,3)]),(0,[(2,1,2),(1,2,3)]),(0,[(0,1,3),(1,2,3)]),(0,[(2,1,3),(1,2,3)]),(0,[(2,2,3),(2,1,2)]),(0,[(3,2,3),(2,1,3)]),(0,[(2,1,3),(0,1,2)]),(0,[(2,1,2),(1,3,4)]),(0,[(2,1,2),(0,1,3)]),(0,[(2,1,3),(1,2,4)]),(2,[(3,0,3)]),(3,[(3,0,3)]),(5,[(0,0,1),(1,0,1)]),(0,[(0,2,3),(1,2,3),(0,0,5)]),(0,[(2,1,3),(0,1,2),(1,2,3)]),(0,[(2,1,2),(0,1,3),(1,2,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,21,23,25,27],[0,1,4,8,12,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,33554432,134217728]
def s20_QM : List Nat := [1,2,16,256,4096,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 65 65 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[8,11,5,3,2,9,13,7,6,36,37,34,35,40,48,39],[24,30,42,12,16,10,14,28,22,46,18,20,27,33,0,129],[32,65,38,47,25,67,41,15,31,59,66,69,17,26,43,58],[68,70,72,76,77,82,1,21,56,71,73,83,95,111,112,113],[19,23,29,74,79,84,86,92,93,103,105,106,109,117,119,120],[124,125,133,138,156,280,4,60,61,75,78,80,81,85,90,96],[97,98,101,102,104,108,114,115,116,121,123,136,137,140,142,144],[146,150,159,160,164,165,166,167,205,49,50,51,52,53,54,55],[57,63,64,91,100,107,118,122,126,128,132,134,139,141,143,147],[148,149,151,152,155,157,162,168,169,170,171,172,188,193,194,197],[198,207,211,216,220,269,270,271,272,44,45,62,87,88,89,94],[99,127,130,131,135,145,154,158,161,175,176,177,178,179,180,185],[186,189,190,191,192,195,196,199,200,201,202,203,204,208,209,212],[213,214,217,218,219,221,222,228,229,230,231,238,242,243,244,246],[247,250,251,253,254,255,256,260,261,262,263,264,265,266,267,284],[292,294,302,304,305,306,309,310,311,313,317,318,319]]
def s20_d_2 := dS 32 [0xa956d7b3b956d3b330e693b341e697b3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 65 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 4 = s20_d_2.length := by decide +kernel
def s20_d_3 := dS 188 [0xb956d13456d17b34bba9697b4a956d534bbb9693b456d3b5341cdb969141cda96954bb0f5eb84a0d692fa4fc2e5e34691b7e3430e691346916e534693b7b38441e69534f1dfc8b384698bfa38408bdb8384e9b3e23483eaa234e9aafa384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 4) (nx := s20_x_2) (dH s20_P 65 12 [0xbb6c6c7bdbb0cd0cd7bd]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 22 = s20_d_3.length := by decide +kernel
def s20_d_4 := dS 994 [0x238d8e2f35022c2f68d35bb7dd1535fc15a8d3500efc213511efc2535bbb969135b9a2e69135bb6917b35b9a969235a96927b35bba969535a9a2e69535b96923b356923b7b35bb693b535691a2f1535b969d6d135a969d6d5351cd691535dcdd6d15356915a8d3508bb8a8d35bb39d0b83502f5eb835f1dfc28b356928bfa35f1da0d02b85a0d02fab85a0dfc2b835a0d692b83502e5eb835dbe02b835bba0d0b835a0d024eb835a0d035eb835028bdb835d62f153385015af2f357dd153385015fa3852cd0153852cd015fa52cd0153503b7bb8385f1dfc15385fc15fa385a5d6913385691bbd3385b969133856917b3385d5d6953385694bd53385a96953385693b5338523e69153569153303f5f1d69153856915fa38523e01535f1d08bb838508bfab838539d0b83385fc8bb83385698bb8338561e0b83385a0d0b8338535d0b83385018bd5385bb990153d551e02b8359901fa38508b2f53385003d158c5a9028cb85f9e0158c59c018c385018cb8385bb06ed53506ed533856baa2c3d35ede01535b3e02135aa01fa385ecd01b835bb790583d5a0e02b8357905fa38501fd2f33850f2d120d55b90220db85dae0120d5530d020d5385020d5b8385bb01ded3501ded338501538e3850ee0153526de92e3d3583e02535e905fa3852dd05b83585de9aa235e9aa2fa35e9aab83385]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 22) (nx := s20_x_3) (dH s20_P 65 65 [0xbcd09fe0bfe1ffed0bfeddfcbc8cd00fed21fe0afedd1a161a20fed17c9cac1cac9cdd96c147fe48fe8c7cdd8cddd1c7c1cdd9a6cd0cbb7bbb0c7bdd7bd]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 105 = s20_d_4.length := by decide +kernel
def s20_d_5_0 := dS 1498 [0x99b901338699017b3386999c0133869901b833860159e2f3386d9e0153386a902158c602158ce1d69c0218c360218cb8360158c3850158c33860158c18e36990158c3869901518e36998be025369901568e386efd0153386026ed535b902148d3602148d7b360148d53386aa021c3d36b9aa0f2d136b90772f2136aa003d15360872f2153610eaa02136fee02153685daa02136aa021fa36a9aa02b836dee021b836a5daa013386b9aa013386aa01b83386ecd01535ecd0153386f9d021b836f9d0153386f9d02a2f1536b90219bd36019bd53386790f2d1536a0e0215360217c2f53679025e3d367902598d367902583d3679025fa36b97902b83679d5d0533867904bd5338679a90533867903b5338630d790533867905b83386013c2f533869ae0153386b902120d5602120d5dc630d0220d5360220d5b8360120d53850120d533860120d67e536790120d5386790167e5361ae79021367901588e38660e0153386021ded35cfd0153386021538e36a902578d36023b578d3601578d3386e90f2d1536962f02153621ee902536bfe021536e9025e3d36a9e9003d536a90972f253685de902536e9025fa36b9e902b8367fe025b836d5de9053386a9e9053386e905b833862dd015352dd0153386b9e9aa2136a9e9aa2536e9aa2b835e9aa1533860ad025b8360ad01533860ad03a2f1536a9025cbd36015cbd33866921535,0x153d5338636d015338630dd5d05338630da90533860152e2f338601583d338646d0153386a9e01533860159f2f338685d0153386f1d015b8386015fa385015fa3386015fab8386a5d01b8338601bbdb83386b901b83386017bb83386d5d05b8338604bd5b83386a905b8338603b5b83386fc15b83386691533856915b8338669015338608bb8338561e0153386a0d015338635d01533860150f2f338601cc2f5338602158f2f369ee021536015d7e338601f6e5338604ed15b83699021c3d369902188d3699003d153651e0215360215ae2f369902153d3699021fa3699a902b83699a5d0133869901bbd3386]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 105) (nx := s20_x_4) (dH s20_P 65 303 [0xbaba1e9a5b0d205bd5bd212fe16fe04feddd27fe0cfebc1cd02bfe30fe03fe04dfe99092ffe15fe41fe99042fe17fe914fe04cfe0a0a0913fe2efe3ffe0a0a0d40fe92dfedd11fe4a1a1adddddddddddd10fe2d0fafadd2afe90ffe9d9dd29fe9dd9add02668812125fe076fe20d227fe02fed20e00e8a3a00efed0dfe991e8a9d02fe1d0efed30dfe3addd3a8a8a00e8a924feddd551d52255bb2d0cfe0c1161dfe1dfe008ad27b23fe90ad00668a074a21fe001fe02d2bc0afed20e00e5a2a0acd9c0a0a1e5a0ad0afe1dacd19c2addd2a5a5a00e5a0a09fedd00fe04ad05d52255d553bb2d1c0c0e1fbfb005ad27b6c99d007bb8bbdd1a7b1dfe0e1fb0e1d4a115a086e4a]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 := dS 1060 [0xf2d15365ee0238d5366b0238d536bb01588d360217be3d3626d021e3d36003d2bd1536003d15e3d365ad003d15368ee02168d3626d02168d36023bc3d536023b588d360217b98d36bb01598d36b99c0f2d136b9fbe02136bb0153d55bb0153d5360be0153d5360153d8d2f536602153d5602153d5686b936d021368fe02153630da9003d536a9ebe02536bb01583d5bb01583d360ae01583d3601583d6f2f366021583d6021583d686a946d02536eee021536bb85d015367dd215350215fa3671d0215fa6bb015fa360215fa38699e015fa36015faa8d36015b8a8d3600e021b836b9a902b836a9027bb836b9023bb836023b7bb83611e025b836f1dfc21536fc215fa36fc217bb836fc23b5b836b969213569217b35a96925356923b535dcd6921536692153203f669d6d1535f1d692153669215fa3669217bb8366923b5b83669d6d15b836b96902136a96902536dcd0215360d6d15b836f1d028bb836028bfab83639d02b835fc28bb8356928bb835a0d02b835bba0d01536a0d024e1536a0d035e153635d02b8350218bd53601bb2f53386b62f0153386015bf2f3386e9e0153386b901b7e53601c3d533866ad015338601588d3386ffd01533860153e2f3386862f0153386015cf2f3386cae0153386a9016e1536015e3d33865ad015338603b17b538601598d338690e0153386a5d9c013386b99c01338601ab2f53386,0x6b02c3d5360f2dd5e15360f2d1c3d5366ad0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 105) (nx := s20_x_4) (dH s20_P 133 287 [0x74fe77c7715efe1dfc72fe0e835dfe3dbaba4afe0eba0a2eba0aba51eba18059a9a0bfe9a94e9a99a51e9a73053dfe24efed78fe5b0505b5b79fe05b55b055fe3cfe56fe3bfe139fe03348fe38fe1147fe1afe33117fe5afe3afe135fe16fe7830fe2ddfb1dfb639fe1afed15fed59fe12e738fe5afed14fe3e1ddd2efed58fe60e8dd88d2dfe3e61657fe1ad7118661a05fed1d6d05fed11a1a04fe1661718654fe03fe1ad0e11a5505111a134fe12fe35fe119fe53fe32fe12bfefad54fed4bfe77d32fe1e1d733fefb7fb1efe11fe1efe770e9b7d52fe17171fe10fe72e1dd31fe0ffedd11dd7afe51fe11d9d5d01efe29fe19b9b119b18fe19b0e1d28fe0510a05b8a8a005b8a905b5a5a0045fe17fe46fe5b5b5ababa]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := (s20_d_5_0 ++ s20_d_5_1)
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append s20_l_5_0 s20_l_5_1)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 256 = s20_d_5.length := by decide +kernel
def s20_d_6 := dS 1169 [0x21536b9a9021537a90217b537a9022bd15370215e3d36a90215e3d37003d1535a9003d15365ad021536a95ad021537021cd2f3502168d35021568d36072f02153610e021536272f021536b9023b1537023b17b537021598d36016d2f53590e021536b99c0213602153d53636d02153630da902536021583d3646d02153685d021536f1d0215b8370215fa360215fab837b9021b8360217bb836a9025b836023b5b836fc215b836692153569215b83669021536690215b837028bb835a0d02153635d021536a5d015338601bbd53386b90153386017b53386d5d015338604bd153386a9015338603b1533869c015338630d0153386015b8338608b153386172f015338634d0215b8370215dd2f360217b2f536b901d021537a901d02153701d0215b83701d01533860215d7e36021f6e53604ed153501d04ed153699b902136990217b3699a90215379902153e1d7999c0213699021b83699015338602158c369902158c37990215368e7efd02153602148d536b9aa02136a9aa021537aa02153e1d7aa021b836aa0153386f9d0215360219bd53608a2f1535b9790215377902153dc779a90253679023b53630d790253679025b83679015338602120d5367902120d537790215388e760e021536cfd021536021578d36b9e9021537e902153dc7a9e902536e9025b836e90153386e9aa215360ad0215360215cbd36028d1535,0xb902d5e1537021c3d536b9021c3d5370f2d1535b90f2d15366ad021536b96ad021537022b2f5350238d53502138d536f62f02153621e021536372f021536021588d360155f2f35ffd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 256) (nx := s20_x_5) (dH s20_P 65 2314 [0xe662e17dd6441a3afe72e67dfe61e1a333e622dddddd0e20ad00d5bfe1afe7cfe0e058fe37fe22902fe36fe90a0a1e76b6bdadadd8383dd8a8add1e8a05d503eda7dadad2d110dada7d6dda11663adda0e130e6d0e60e3a0e51e1dd80060edc6681e7cbd6886683e63a18fe3b09fe0044efe40e5470e419fed3ad0eebd31fe00fe380519febabad1248d4d421d00405ddd6441a50fe1a1a2e68c665b4d66443e622d0ad0a0ad0a0a0e2fcdd0a0e00a0a4ffe000e0a90a17fe920a44664d3ad113e438830e3a0e5d01e3bd480061e4861e41ad5e1a7b3e67e51e4be5de213fe2bfe074832d17d183d0014bfe0472a2cfe388d0e80e28800880efe0e2a0e80e2b833d5a05fe1e60060dfe6655338b04fe11fe2e1d312e68dd1331a03fe82e110fe11e1a443e122dddddd0e29d00d2afe0ffe28fe0e027fe26fe0a02fe49fe0a2299dd0e177488dd3c3c1e5add1e5a05d503eea8eaead2d110d1eaea8dea1e12adea140e1d11e60e2a0e51e171861add00110e61e1a7b11700110e7dd06fe06fedbdb888bd1771173e122fe09fe470501fe9a9ad1237d3d321d003052a20fe2b00fe003bb30e5380e301fed2ad0eabdddd1331aac2c2c2e18c117c3d11333e122d9d99d2fc9922dd90e0991c0090a90c90e29d1d0e6d162d21e63e14e67b1e10e3d2ad2e17740e31e2a0e5d01e2b700170e1d4e31ad1772e1d3e12e56e37e503ee2,0xe1a0e52e11a77661123441a1ad7d7da2fe2e3d330efa62fe7efa9b19b1d9b77d11a1fe1e30efa1441e3d43d86fe3e41e300d0e5d0122133d4370fe85fe1dbdb1e6dbd001e1661e8b550e12e00a0098fe8efe3a3a5efe51fe0a0a3e0967fed9d225cfe000a3e00a0e01e0a8dfe0a9d95dfe0a0ad20a4e00a69fe66fe3dfe18fe08fe08fed0a0a0093efed9d2237fe1e00a0e07a7a0a00a0e06afe0a65fe0a9d98a8a3cfe0a0ad20a2e090095fe8cfe2a2a2efe0afe991e00a67fed0a00d2212fe0092e098bfe091e00a9d0e92dfe99d294e0968fe64fe2cfe20fe07fe07fed990a3efed0a00d2226fe0e0d009009963fe6a6a9090a9d0e95a5a05fe99d291b1bd0ad0a0a90a0a3bfe0ad000ad000e0aaa0ad220a0b0bd9d90a0e904fe9d009d009aa0e9d2291a1ad00dd00d0ddddddd99dddd0e0a962fe0a92d202fe2ddd3afe50fe03feaccaca99d0a9d009d000a0a1e9d290e21e04e20a5cfed0a912fed900121d77047383e00e177117009e3a1e0477400681e09e2a3a4705051dada0e3b2a3805051eaea0e2b121d770e6111a82fe0e02204e20a37fe84fe0a926fe83fe9006b6bebeb71e1770e66ffed1774e13c3cabab4774861e14cd6884e65e516d1be502ee23e51e12e62e03a3dfe477d0e70e277007756fe0e3a0e70e3b744d8a3cfe1e1000e155fe55445ffe742d7efe08381d174d00139fe038cb3bfed460e138f,0xe80e58823fe99d8d82e0bcfe2a2a8112a9bfe2a1e11e2a1e10e62e2a0e1882a2ad8821e05e300ee01e12e66e06e301ee0d772e6ce06e37e02771d7763e0332e01e12e67e0880e07733fe3e038831e012212e0abab0e62e01e10e62e4c4e56cfe4745fe053d3749a9a56bfe3d1b9fe131bfe36afe05057001bfe7d5e3d9afe57722770e615fe3be55e35e55a65a60e52e6115a99feea0e1330eea1e12e60e5a0e144fe69fe007755b7fe0e43344fed114d5e488447080ddba97feba50d05d50dd61fe42121d0e1cb96fe10e6d001e10e62ecb0e143fe68fe331143fed11008855b5fe3d32e70705e3dd9a94fe9a50d05d50dd212114fe3d0e38b93fe1133d001e12e60e8b0e1d3efe719fe801fe1bfe770e80070e577d170e22e78a6fe92feb4feacfed43342e70300e8040dd91fe90fed50d05d52212160fe32fe4cfebc770774883a5fe8ffe1adb3feabfe00e76efe6cfe4442fe66fe50e7b0fe7a8fe13fe22fe4400e70e32e7660077d46dfe6bfe0e130e441fe65fe5544b2fe1affeaafe1661100e8dd3340fe64fe50e8aefe8a7fe5ffe31fe3300e80e42e81100dd3388d311e33ffe63fe5533b1fe6adfea9fe0e6117d7d7d778d1e8a4fe781a8afe1e1a4a4a2e1ad717d1d868d617710e4a89fe7e4ad1d1e12e60e4ad4a4a7d7d7d668d1e8a3fe164a88fe0e4a1e1a66114add1d61a87fe1a11a1e12e61e1ad001e10e62,0x740e789ac2fe100440018bbfe1e75ca0fe1e5c81fe7bfe2881d84773775cc1fe5e50a770a01ee50a770a3a16fe3a24fe1e500e7b8fe70e57735fe50e7d7d70e0c0fe3a3a7663a9ffe3a0e1660e3a1e12e60e3a0e1773a3ad7721e05e300ee01e12e6be01e400ee02e1d8817e01e41e01e49e02881d8813e0111e02e6b2e67e0770e08873fe0e0337733e012213e011662e01e12e60e04e57001bfe1e48bafe1e1d9efe5882288180fe41105ee51e44e52e18a18a1668a9dfeda1e11eda1e12e60e8a0e16efe4705380513376dfe3846fe051bffe373baba5830e87babefe30037d0e877388ec9cfe0eec22771d72ffe0cfe388188ecbdfe5e5898901ee52a7ffe2a34fe98891e500e8b6f]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 124 = s20_d_6.length := by decide +kernel
def s20_d_7 := dS 156 [0xb90215368902153602153dc60217b536a902153679e02153602153e1d6023b15369c02153630d0215360215b836028b1536015338534d02153601d02153699021536aa02153679021536e9021536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 124) (nx := s20_x_6) (dH s20_P 65 879 [0x45050da001110fe3e4d420e4da1da10550d00d030e033857fe333fe830e6a16fe9e6a2b0005fe2b2afe2b0efe30bfe88fc31e6a0e34d36fe8dd480e03e6ad5d0e6add1e2b9c82e07e301ee03c63c2e64e0d41e3dd2e37e0d0e323e3d2e043e06a3e033838305ee022e0d2e0ab0ffeab0dfe38831e0d00d330e02e352fe336a3340e3d3e307fe07fe030fe0e50500e351e32300d31cfe0e3ea006ea6ea6601fe3e3d32339a9a550d2e48383432e40e1b4dfe7e1bdc1dc1129fe1e438830e1b1d0e403e4aa4420e41cfe0e4d0e420e47474d2e343e30e0b2ffe7e0b06fe606fe647766bc1e30e0b6d0e300e3aa2e320e31cfe0e3d0e320e3d80d08ddd747d40e3d838d32e43318fe4330eaa15fe01eeaa2c13fe2c04fe2d2c2c1ffe828dddd428fe7749fe4322fe887c31eaa1e45e3d433d0e401e42e30eca14fe01eecadb1db2e13e3d420e40eca10e2d00dd00dd00dd00ddddd200d20003fe24afe224fe221fe21c5e016d11e09e21e0de240e0d0e030e0d0e06e200d001d00616d10e2d9e2004ee24125fe1d141369c1d6313e2d2d22e0d747d4d6d6d46d740e2d02ee246e2dd010dd10e2361ffe1d6315e20e4d2e4d6d60e4d440e2dbe20e45e26c2e2d0e403e430e4d0e43e2d241e244d1d1d838d31d3d830e2d06ee232e2dd010dd141d1d1418e20e3d1d1d5e3d330e2d01ee2d20e35e2d0e300e340e3d0e36e2d231e233,0x40e04461fe005bfe59fe4734fe740e7a4ffe9e7a3b002cfe411fe7775fe43b0cfe3b00fe1e7a0e40e03d36fe7dd373e7ad5d0e7add1e3b25fe7046e01e400ee02e16b16b12e02e4d31e0dd9e0d0e024e07a3e044d2e032e0477405ee022e0d2e04774eb23feeb8c1e0440e0447a2e460fe001afe0e453fe1e434d0e408fe08fe077fe000e451e42400d450e]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 19 = s20_d_7.length := by decide +kernel
def s20_d_8 := dS 6 [0x21535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 19) (nx := s20_x_7) (dH s20_P 65 31 [0xdddddddddddd0e4bd6e4b22dccdccdccdccdccd2e]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 9259543222785442176
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s21_B s13_B s13_L (by decide +kernel)
def s21_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[7,8,15,23,31],[0,1,2,3,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [128,256,32768,8388608,2147483648]
def s21_QM : List Nat := [1,2,4,8,16,32,64,512,1024,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808,0]) (ofL [1152921504606846975,1152921504606846975,32767]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 := dS 6 [0x21535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 1 [0x29ee]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 9332003238096007040
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (18374966859414961920,7,[4,2,0,1],true) := mkSlice (w := 8) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (281470681808895,6,[3,1,0,2],false) := mkSlice (w := 0) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (3689348814741910323,5,[3,0,2,4],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (6148914691236517205,5,[3,1,2,4],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (71776119077928960,5,[0,1,2],true) := mkSlice (w := 16) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (217020518514230019,3,[3,4,0],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (361700864190383365,3,[3,4,1],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (3674993371882992384,3,[4,2,0],true) := mkSlice (w := 8) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (6124988953138320640,3,[4,2,1],true) := mkSlice (w := 8) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(18374966859414961920,7,[4,2,0,1],true),(281470681808895,6,[3,1,0,2],false),(3689348814741910323,5,[3,0,2,4],false),(6148914691236517205,5,[3,1,2,4],false),(17361641481138401520,5,[0,1,3,4],false),(71776119077928960,5,[0,1,2],true),(264913582878960,4,[0,1,3],false),(17294086455919964160,4,[0,1,4],false),(217020518514230019,3,[3,4,0],false),(361700864190383365,3,[3,4,1],false),(3674993371882992384,3,[4,2,0],true),(6124988953138320640,3,[4,2,1],true)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(0,2,3)]),(5,[(0,0,1)]),(1,[(0,1,2)]),(0,[(1,2,3)]),(5,[(1,0,1)]),(1,[(1,1,2)]),(0,[(2,2,3)]),(5,[(2,0,1)]),(1,[(3,1,2)]),(0,[(3,2,3)]),(5,[(3,0,1)]),(1,[(2,1,2)]),(0,[(2,1,2)]),(0,[(0,1,2)]),(5,[(0,0,2)]),(5,[(3,0,2)]),(0,[(0,1,3)]),(5,[(0,1,2)]),(0,[(2,1,3)]),(5,[(3,1,2)]),(0,[(0,2,3),(1,2,3)]),(1,[(0,1,2),(1,1,2)]),(5,[(0,0,1),(1,0,1)]),(2,[(2,0,3)]),(3,[(2,0,3)]),(0,[(0,1,2),(1,2,3)]),(0,[(2,1,2),(1,2,3)]),(0,[(0,1,3),(1,2,3)]),(0,[(2,1,3),(1,2,3)]),(0,[(2,2,3),(2,1,2)]),(0,[(2,1,3),(3,2,3)]),(0,[(2,1,3),(0,1,2)]),(3,[(1,1,2)]),(0,[(2,1,2),(0,1,3)]),(2,[(1,1,2)]),(0,[(2,1,3),(0,1,2),(1,2,3)]),(0,[(2,1,2),(0,1,3),(1,2,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[7,8,9,10,11,13,14,15,16,23,24,31],[0,1,2,3,4,5,6,12,17,18,19,20,21,22,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [128,256,512,1024,2048,8192,16384,32768,65536,8388608,16777216,2147483648]
def s22_QM : List Nat := [1,2,4,8,16,32,64,4096,131072,262144,524288,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 49 49 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[6,3,8,2,7,9,5,36,35,16,15,10,27,31,11,24],[30,17,19,22,29,0,26,13,1,28,32,44,18,34,21,4],[20,23,14,33,12,46,51,57,60,63,25,52,55,59,65,91],[49,50,53,54,56,58,61,66,70,72,75,80,62,67,68,69],[76,78,90,107,111,117,37,38,39,40,41,42,43,45,47,48],[64,71,73,74,77,81,82,83,84,85,87,88,89,92,93,94],[95,96,98,99,100,106,109,110,112,116,119,123]]
def s22_d_3 := dS 90 [0x8903eba248922e0ba489f5d0ba489d9dba248912e0ca48913e2ca489f5d0ca489d9d2ca4894ad78344ad783dc4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 49 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 10 = s22_d_3.length := by decide +kernel
def s22_d_4 := dS 485 [0x89e4d2168589010d1385890bad4e350bad4e53589c2e0ba250d72fba235890ba298e503eba25358960ba25c62f0ba235890ba268522e0ba53589a90ba250ba22bd35890ba2e1d5f5d0ba535d9dba253589d3e2ca35d3e2ca53589b1e02ca502a92fca358902caa8e512e0ca5358971d02ca50c82f2ca358902ca38513e2ca53589a902ca502ca2bd358902cae1d5f5d0ca535d9d2ca5350ce0213502da2f1352ce02535d7d078535896ba87835a1e6b785355fe2785358939e9783539b2e78535ffe7815358908d7813508d7813dc54ad7853408d4ad7853508d789c2f53589b4d78135b4d7813dc5d9b4d78535462f781535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 10) (nx := s22_x_3) (dH s22_P 49 29 [0xacbcddbdac2cdd9ccbd8cd1ccbdd01b01b7c6cdd2e21b]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 51 = s22_d_4.length := by decide +kernel
def s22_d_5 := dS 722 [0x890e4d21360e4d213dc6e4d215368626de4d2153689022ed136022ed13dc6896b0a8236890210d1360210d13dc6010d153386e5d010d15363de025358939e902363fe02535890228d1360228d13dc68939ec0136890ba235890ba25360ba23dc50ba27b536c2e0ba25360ba25398e61ee0ba253660ba25360ba25368626d0ba2536890ba21360ba213dc6a90ba25360ba253e1d69c0ba2536896c6b21368902ca358902ca53602ca3dc502ca7b536b1e02ca53602ca53a8e66ce02ca53671d02ca53602ca53386e5d02ca5368902ca13602ca13dc6a902ca53602ca53e1d69c02ca53689b7d02136b7d0213dc6d9b7d025368902c6d13602c6d13dc602c6d8a5368939078136d939078536e4d2781536890a8781360a8788a536a1e0781536896b278136d96b2785366ba878535010d78153689e9278136e92788a53639e978535b2e27815368991d78135d991d78153691d7818a53608d78153589b4d02136b4d0213dc6b4d781535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 51) (nx := s22_x_4) (dH s22_P 49 226 [0x6829fe1ad020600fb706728fe4ad021e01e500eb81e01e206008826fe24fe5c22fe881a1a8d1a1ad1a81e1a8dd1ad1efe2d5dd1add220fe1ffe06dd1add2d50001fe07fe06fe19fe1e74a4a7d4a4ad4a71e4a7dd4add204fe1dd4add1fcec06dd4add2d1066dd4064c06d0eb77216fe1ebb0fb7d21b02fe110fb882ccd15fe00d2e21e1b0eb75d1bd14fe003c2e2d229b3b9b3b771c7db71e3b7c16cd1bddd2dd0e21c06cbddd0e2d2]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 75 = s22_d_5.length := by decide +kernel
def s22_d_6 := dS 467 [0x8939021360e4d2153693e215358dd2153508dd215362b021536890a82136022ed1536896b02136496b025366b0a825360210d15367939025360cad1535018d15350218d15364a0215360a825953689e90213639e902536e902085360228d153689ec0213639ec01536ec021595370ba25350ba215360252d535896c021366c021085376c6b2153602ca53502ca1536028ed535890278136b7d021536b7d02781537d902781537027818a53702c6d153602c6d781537390781536390278153702781085370a87815366b27815366b027815370278159537e927815368991d0213691d781535b4d021536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 75) (nx := s22_x_5) (dH s22_P 49 870 [0xe02e2a77800fe2ffe8007e2a1e01e200e2110e02dfe22d13fe2e00e5cc20e55e211e5dd06606442e210e2dd4e21b221022eb1e05500e5332e52efe55be0be301ee101ee01e45e02e46e13e01e45e08e46e13e05e51e00e40e53e02e51e050e0d5504e50e0ca0afe0e01e700773c0e01eca007872cfe0e75ecad12fe0e00e5db251e20e04e532200220020e022d1e200dd06606444e25e17b9a8809fe87b9a87880e7b2e9a2bfe27fe80e01e8985e9ad11fe550330022530e50e21e5005501addd1ad5e3d2d2d1a1a2e2d5d5d1a1a52e32e5ddd2d2d1a1a2e206606443e21e50e21e5be05e37e05e41e36b8a6b8a775c780e70e6b2e8a08fe01fe70e07790e75e8a1e200220d10fe3e2011005520e54addd4add2d2d4a4a2d2d2d4a4a2e201ee1ddd2d2d4a4a206606447e28e501ee01e45e02e46e17a90e7a2e900fe00fc7a905fedc777a9fb3c0e872c877e9dd20e50020e6226620e42e20e518fe55227a990a0eb03fed004fe02fe9c5511320ec54c2bc8cdd06606445e24e52d00e51e2d0ffe0e0d1e5db551e31100111e50550e202011d200102531e2d0efe000e5d55d3cc0e5220e50e3d0dfe0e0d1e2d221e13300331e20550e102033d200301e5211d0cfe000e2dd0e2550e2d221e18bda881e72c870e8b2edacb000e82b83eda0bd0e0b9b9b3b3b21e0b9b3b3b9b1e0b2dd25e16c2e1d11dd32e5d3106606443e22e5,0x2e03a1e0803a00afe09fe05fe0e02e3a8800700fe31fe77e3addbb506606442e535510055dd3e503fe22be0be301ee1be05e37e05e41e35e05e41e31e05e43e3001e21e01e21e00e40e2004e23e01e83e01eaa0080e0aa0bfe08dc8730fe75eaadd06606442e50e34e20e02a00bfe0e02a1e075cfb0]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 52 = s22_d_6.length := by decide +kernel
def s22_d_7 := dS 104 [0x89021353902153649021536021085360a8215366b0215367902153602159536e9021536ec0215366c0215360278153691d021536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 52) (nx := s22_x_6) (dH s22_P 49 564 [0xea0e60eea2e62afe0025feea2e623fe001cfe07fefcdccbce60d0e6a2e01e4003a3a001e6a030e03303a3a00e6a5521fe001bfe21afe353cbc3001e3a005e6a0e30e0154c2d51201ee02e436e01e45c2e01e32e09e42e3d11e0dd00ee05e4de02e46a3e032e01e4d2e012e001fe2217fedb30d0efa2e01e408e30e030e00eaa0e35efa6a331e0aaaa0fa44508fe551dfe550e3ac1e313d0e30d0e5a2e01e402a2a00e5a22d00d2002a2a001e5a010e0122ec12c9c1001e2a005e5a0e1324c2d23204ee01e4d6e02e47e12e0be4d31e1dd4e1ae05e4de01e4d2e432e4d2e02e45a3e41106fe18c14d0e0c2e01e40caca20c442d22d2208e10e5b2e11c117a0e190e1910e40e15a1130e1d3e14bd0e4b7b7b9a9a21e4b5e3d2e37b9a9a14b1a1a121d1312e37a0e390e390e30a0e3dd1e3d5b4e30a332bd0e2b6b6b8a8a51e2b6b8a8a32b4a4a353d35e1d2e133e17a0e190e190e10a0e1dd1e1d5b1e10a2e10ad0e0a7a7a997a1e0a7a7a1e97a7a5e0add5bd5bddd7a9931e0add3dd30e17a9910e0a1dd1dd12e3117c311abd0eab8b8bdada2ab1a1a29e3de1d311ea0e160e160e1ba0e1d0e15b1e32e1]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 13 = s22_d_7.length := by decide +kernel
def s22_d_8 := dS 6 [0x21535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 13) (nx := s22_x_7) (dH s22_P 49 35 [0xbad0ebaeaea66ea1ebaea66ea1ebaddddea66ea1ebadddddddd]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 9838299171386861816
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (281470681808895,4,[0,2,1,3],false) := mkSlice (w := 0) s23_B s16_B s16_L (by decide +kernel)
def s23_Z : List SliceD := [(281470681808895,4,[0,2,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,6,7,11,13,15,19,23,27,31],[0,1,2,8,9,10,12,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,64,128,2048,8192,32768,524288,8388608,134217728,2147483648]
def s23_QM : List Nat := [1,2,4,256,512,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 := dS 6 [0x21535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 1 [0x0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 12141964924775623876
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (281470681808895,6,[1,3,2,0],false) := mkSlice (w := 0) s24_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (71777214294589695,4,[1,2,0,4],false) := mkSlice (w := 0) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (1085102592571150095,4,[1,3,0,4],false) := mkSlice (w := 0) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (57421771435671756,3,[4,0,2],true) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (868082074056920076,3,[4,0,3],true) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(281470681808895,6,[1,3,2,0],false),(71777214294589695,4,[1,2,0,4],false),(1085102592571150095,4,[1,3,0,4],false),(14757395258967641292,4,[4,3,2,0],true),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(187647121205930,4,[1,2,3],false),(12297641735351828480,4,[1,2,3],false),(57421771435671756,3,[4,0,2],true),(868082074056920076,3,[4,0,3],true)]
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
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(0,[(0,1,2),(1,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,6,7,10,11,13,14,15,23,27,29,31],[0,1,3,4,5,8,9,12,16,17,18,19,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,64,128,1024,2048,8192,16384,32768,8388608,134217728,536870912,2147483648]
def s24_QM : List Nat := [1,2,8,16,32,256,512,4096,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 23 23 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[6,9,8,7,4,5,0,19,10,25,3,11,14,15,18,24],[23,27,45,53,1,2,26,30,31,33,40,41,42,43,46,47],[50,54,12,13,16,17,20,21,22,32,34,35,36,37,38,39],[44,48,49,51,55,56,61,62,63,64,65,66,67,68,69,70],[71,72,74,75,76,77,79,80,81,94,96]]
def s24_d_3 := dS 160 [0x1b36d1541b46d15435d6923419d1b0541b03bd541bb3d154c7d1b0541b037d547cd1b15495d1b0141b01abd41b60d154e7d1b0141b0177d48cd1b1546928b6844dd256846dd21684994dd234796dd234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 23 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 20 = s24_d_3.length := by decide +kernel
def s24_d_4 := dS 539 [0x636d2155646d215569028b3535d02b835bb0edd15519d602556023bd55eae02535ceeb3d2155b3d215103f58aeb3d25356b3d2155c7d60255262f0253560237d554dd025357cd6215595d602156021abd54ae0213533e60d215560d215003f5c9e60d2135660d2155e7d60215e52f02135602177d56dd021358cd6215569215685028bb868502592f15502154f2f519d025685023bd5685b3d215685c7d0256850237d568502992f1550214d2f5595d021685021abd68560d215685e7d02168502177d6859960d21350212d2f350682f2135998ce023599023d2f3599c7d0235990237d35024a2f13579b3d2535021c2f53502692f535794de023579023f2f3579e7d0235790277d35026a2f535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 20) (nx := s24_x_3) (dH s24_P 23 32 [0xdd7a0bd1dd3cdddca5adddeaddd96ad7addd5ad6ad]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 61 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 719 [0x36d02153646d0215360edd2153669021536028bb83535d021536bb0215b86162f02153619d02535023bd535b3d21535b3d021536c7d025350237d5357cd02153673e02153695d02135021abd3560d2153560d021536e7d0213502177d358cd0215369c021568630d02156860215b8686028b156860f82f2155e5d021568602d02156860215fed686042d2156863902156864902156860210856860a8215686993902136994902136990210836990a8213699020b2f1369902148d3699064e21369902492f136999c0213699028b13699e5d0213699042d2136064e2153649aa02136aa0a821366eeaa02136aa0219bd3630daa02136aa021b83699aa213579e5d0253602d790253679025fed3679042d253679020c2f5367902578d36790cad2536790218d53630d790253679028b536793902536790a825360cad2153602de902536e9042d253653ee902536e9025cbd369ce902536e9025b83679e9253591daa213591de92535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 61) (nx := s24_x_4) (dH s24_P 23 294 [0xd2400e3d5100e310cfe120efe7b5400e344e1eb9a4d0dfe1d2100e311d2103311d6b52143e1d8c52d4e1dd52d1d7c52da103340e1d5bfa2d112e2d4bfb24dd2033412103311d3b41253e2d2bd2413e2ddd241d1b4c2410352011d0b91d222e1d5c5d5a1d1035209a0dd7e0d00ddd0dddd00ddd0ddd03300dd55d530dd5230403dd53001422d211e255220e03300dd44d430dd4130403dd43025011d3e1441100334e200e322334e100e311]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 78 = s24_d_5.length := by decide +kernel
def s24_d_6 := dS 192 [0x9c02153630d0215360215b836028b1536bb02155e5d02153602d0215360215fed36042d215363902153649021536021085360a8215360215685990213599021536aa02135aa021536790253579021536e902535e90215366c02153691d021536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 78) (nx := s24_x_5) (dH s24_P 23 571 [0x215e2db0bfebc247a03322442e2d00226e1cb0afe55b2c1033554e1d0011e7111e410fe210ffe7144d1122709fe044d54b4ca11d210e4a22ae14a08feac21c11d0121d2e21e109ee305e3113e2bb07fe7b26c10010e30e24e1d00114e2ab06fe523bea03300e14410e200503310e3a0e2d1e1d1e15e23a05fe01011d1d522b114e20e2a0e2d122d41e22a04fe9a21bda0d00e23e19b03fefc20c10010e32e22e1d00124e18b02feec9c41133015522e100403310e1a11d0e2d1e27e11a01fedc201011d1d4124e11e8d211d53e1800fecc6bfa11d019e0dddd1e0d0dddddddd02ee03e31e0dddd00ee02e3d5d5d5d508a2e0d55d30d55d2e08a23e04e31441d115223e31e02d2dde05a002e3d2d2e208a1e022dd4e20e0d22e0220e04e31442e2553e31e0dddd00ee02e3d4d4d4d4092e04d4d30d44d4e0911e02e32550e4d114113e31e01d1dde06a002e3d1d2e1092e0d1d4e12e0d10e0110e02e32554e1440e37e0220e00e32e22e10e00a0e33e0d20e0d1000a2e02e3aa55aaba44ba000a0a]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 24 = s24_d_6.length := by decide +kernel
def s24_d_7 := dS 6 [0x21535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 24) (nx := s24_x_6) (dH s24_P 23 38 [0x5e6dddd0d1e6dddddddd0e6d0e0dd0dd0dd0dd0d0d]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def stop_T : Nat := 15336094561975336962
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,9,[2,1,5,4,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,9,[0,3,1,2,5],true) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6148914691236517205,8,[5,4,2,1,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,7,[4,1,5,3,0],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,7,[4,2,5,3,0],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71776119077928960,7,[0,5,1,2],true) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (187647121205930,6,[3,1,2,5],true) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (23925738098196565,6,[4,1,2,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12297641735351828480,6,[3,1,2,5],true) := mkSlice (w := 17) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641481138401520,5,[5,1,4,3,0],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4222189076152335,5,[4,1,5,0],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14355442858917939,5,[4,2,5,0],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (71777214277877760,5,[2,1,4,0],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1085086035472220160,5,[0,3,5,1],true) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3689292520605548544,5,[0,3,5,2],true) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6124988953138320640,5,[5,2,1,4],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18374966855136706560,5,[2,1,4,0],false) := mkSlice (w := 40) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (730144440490,5,[1,2,5],true) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (47850746051952640,5,[1,2,5],true) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (252645135,4,[4,0,1,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (858993459,4,[4,0,2,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (361700864190383365,4,[4,1,5,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (1229782938247303441,4,[4,2,5,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4919131752989213764,4,[5,4,2,3],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (5787213827046133840,4,[5,4,1,3],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14757170082422194176,4,[0,3,2,5],true) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17361376567555522560,4,[0,3,1,5],true) := mkSlice (w := 20) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (23925738092625920,4,[1,2,4],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (71776119061217280,4,[1,2,0],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (6124988951712235520,4,[1,2,4],false) := mkSlice (w := 40) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (18374686479671623680,4,[1,2,0],false) := mkSlice (w := 56) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (983055,3,[4,0,1],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3342387,3,[4,0,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (4222124651642880,3,[0,5,1],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (14355223815585792,3,[0,5,2],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (361695345157406720,3,[3,5,1],true) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (1229764173535182848,3,[3,5,2],true) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (281470681808895,7,[2,5,1,0,3],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (1095216660735,6,[5,2,1,0],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,9,[2,1,5,4,0],false),(18446462603027742720,9,[0,3,1,2,5],true),(6148914691236517205,8,[5,4,2,1,3],false),(1085102592571150095,7,[4,1,5,3,0],false),(3689348814741910323,7,[4,2,5,3,0],false),(71776119077928960,7,[0,5,1,2],true),(187647121205930,6,[3,1,2,5],true),(23925738098196565,6,[4,1,2,5],false),(12297641735351828480,6,[3,1,2,5],true),(17361641481138401520,5,[5,1,4,3,0],false),(4222189076152335,5,[4,1,5,0],false),(14355442858917939,5,[4,2,5,0],false),(71777214277877760,5,[2,1,4,0],false),(1085086035472220160,5,[0,3,5,1],true),(3689292520605548544,5,[0,3,5,2],true),(6124988953138320640,5,[5,2,1,4],false),(18374966855136706560,5,[2,1,4,0],false),(730144440490,5,[1,2,5],true),(47850746051952640,5,[1,2,5],true),(252645135,4,[4,0,1,3],false),(858993459,4,[4,0,2,3],false),(361700864190383365,4,[4,1,5,3],false),(1229782938247303441,4,[4,2,5,3],false),(4919131752989213764,4,[5,4,2,3],false),(5787213827046133840,4,[5,4,1,3],false),(14757170082422194176,4,[0,3,2,5],true),(17361376567555522560,4,[0,3,1,5],true),(23925738092625920,4,[1,2,4],false),(71776119061217280,4,[1,2,0],false),(6124988951712235520,4,[1,2,4],false),(18374686479671623680,4,[1,2,0],false),(983055,3,[4,0,1],false),(3342387,3,[4,0,2],false),(4222124651642880,3,[0,5,1],true),(14355223815585792,3,[0,5,2],true),(361695345157406720,3,[3,5,1],true),(1229764173535182848,3,[3,5,2],true),(281470681808895,7,[2,5,1,0,3],false),(1095216660735,6,[5,2,1,0],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(0,[(2,3,4)]),(0,[(0,0,1)]),(1,[(0,2,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(0,[(1,0,1)]),(1,[(1,2,3)]),(0,[(3,0,1)]),(2,[(3,2,3)]),(1,[(2,2,3)]),(0,[(2,0,1)]),(2,[(2,2,3)]),(1,[(3,2,3)]),(2,[(0,0,3)]),(0,[(0,1,2)]),(1,[(0,2,4)]),(0,[(3,1,2)]),(1,[(1,2,4)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,2,4)]),(2,[(2,0,3)]),(1,[(3,2,4)]),(2,[(0,0,2)]),(0,[(0,0,2)]),(1,[(0,3,4)]),(0,[(3,0,2)]),(1,[(1,3,4)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[(2,3,4)]),(2,[(2,0,2)]),(1,[(3,3,4)]),(2,[(1,0,4)]),(1,[(1,1,4)]),(4,[(2,0,4)]),(0,[(1,0,1),(1,1,4)]),(3,[(1,1,4)]),(0,[(2,0,1),(1,1,4)]),(3,[(1,1,2)]),(0,[(3,1,2),(1,1,4)]),(1,[(1,0,2),(0,3,4)]),(6,[(0,2,3)]),(0,[(1,1,4),(0,0,2)]),(4,[(1,1,2)]),(1,[(1,0,2),(1,3,4)]),(4,[(2,1,2)]),(1,[(2,3,4),(1,0,2)]),(6,[(3,2,3)]),(0,[(1,1,4),(3,0,2)]),(4,[(1,2,3)]),(3,[(1,2,3)]),(3,[(2,1,4)]),(1,[(1,3,4),(3,0,2)]),(1,[(2,3,4),(3,0,2)]),(3,[(2,0,4)]),(0,[(1,0,1),(1,0,4)]),(4,[(1,1,4)]),(0,[(3,0,1),(1,0,4)]),(1,[(0,2,4),(1,0,3)]),(6,[(0,1,3)]),(0,[(0,1,2),(1,0,4)]),(1,[(1,0,3),(1,2,4)]),(3,[(2,1,2)]),(1,[(2,2,4),(1,0,3)]),(6,[(3,1,3)]),(0,[(1,0,4),(3,1,2)]),(0,[(3,0,2),(1,0,4)]),(4,[(2,1,4)]),(1,[(1,2,4),(3,0,3)]),(1,[(2,2,4),(3,0,3)]),(1,[(2,0,2)]),(2,[(1,1,3)]),(2,[(3,1,3)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(2,[(2,0,1)]),(0,[(0,0,1),(2,3,4)]),(37,[(0,0,2)]),(37,[(1,0,2)]),(0,[(1,0,1),(2,3,4)]),(0,[(3,0,1),(2,3,4)]),(37,[(3,0,2)]),(0,[(2,0,1),(2,3,4)]),(37,[(2,0,2)]),(0,[(2,3,4),(0,1,2)]),(37,[(1,1,2)]),(37,[(3,1,2)]),(0,[(2,3,4),(3,1,2)]),(0,[(2,3,4),(0,0,2)]),(37,[(1,0,1)]),(37,[(2,0,1)]),(0,[(2,3,4),(3,0,2)]),(3,[(1,2,4)]),(1,[(0,2,3),(1,0,4)]),(6,[(0,1,2)]),(4,[(1,2,4)]),(0,[(0,0,1),(1,2,4)]),(6,[(1,1,2)]),(0,[(1,0,1),(1,2,4)]),(6,[(2,1,2)]),(0,[(3,0,1),(1,2,4)]),(6,[(3,1,2)]),(0,[(2,0,1),(1,2,4)]),(0,[(1,0,1),(2,2,4)]),(2,[(0,2,3),(1,2,3)]),(0,[(0,0,1),(1,0,1)]),(1,[(0,2,3),(1,2,3)]),(1,[(0,2,3),(1,1,4)]),(2,[(0,2,3),(1,0,4)]),(0,[(1,0,1),(1,4,5)]),(1,[(1,2,3),(3,0,5)]),(0,[(1,0,1),(3,4,5)]),(2,[(0,0,3),(1,2,3)]),(0,[(0,1,2),(1,0,1)]),(1,[(0,2,4),(1,2,3)]),(0,[(1,0,1),(3,1,2)]),(0,[(1,0,1),(1,1,2)]),(1,[(3,2,4),(1,2,3)]),(2,[(0,0,2),(1,2,3)]),(0,[(0,0,2),(1,0,1)]),(1,[(0,3,4),(1,2,3)]),(0,[(1,0,1),(3,0,2)]),(0,[(1,0,1),(1,0,2)]),(1,[(3,3,4),(1,2,3)]),(2,[(1,2,3),(0,0,5)]),(1,[(1,2,3),(0,4,5)]),(0,[(1,0,1),(3,2,5)]),(0,[(1,0,1),(0,2,5)]),(0,[(1,0,1),(1,2,5)]),(1,[(1,2,3),(3,4,5)]),(0,[(1,0,1),(2,2,5)]),(2,[(1,2,3),(1,0,4)]),(1,[(1,2,3),(1,1,4)]),(2,[(3,2,3),(2,0,3)]),(0,[(3,0,1),(3,1,2)]),(1,[(2,2,3),(3,2,4)]),(0,[(3,0,1),(1,0,2)]),(2,[(3,2,3),(1,0,4)]),(1,[(2,2,3),(1,1,4)]),(0,[(2,0,1),(1,1,2)]),(2,[(2,2,3),(2,0,2)]),(0,[(2,0,1),(3,0,2)]),(1,[(3,2,3),(3,3,4)]),(2,[(2,2,3),(1,0,4)]),(1,[(3,2,3),(1,1,4)]),(1,[(0,2,4),(0,3,4)]),(0,[(0,1,2),(1,0,2)]),(1,[(3,3,4),(0,2,4)]),(0,[(3,0,2),(0,1,2)]),(1,[(0,2,4),(1,1,4)]),(0,[(0,0,2),(1,1,2)]),(0,[(2,1,2),(3,0,2)]),(0,[(3,1,2),(1,4,5)]),(0,[(3,1,2),(1,0,5)]),(1,[(3,2,4),(1,3,5)]),(2,[(2,0,3),(1,2,5)]),(1,[(3,2,4),(2,3,5)]),(2,[(2,0,3),(2,2,5)]),(1,[(3,2,4),(1,1,5)]),(1,[(3,2,4),(0,3,4)]),(0,[(3,1,2),(0,0,2)]),(0,[(2,0,2),(3,1,2)]),(1,[(3,3,4),(3,2,4)]),(1,[(1,1,4),(3,2,4)]),(1,[(0,3,4),(1,1,4)]),(0,[(3,0,2),(1,4,5)]),(0,[(3,0,2),(1,1,5)]),(1,[(3,3,4),(1,2,5)]),(2,[(2,0,2),(1,3,5)]),(1,[(3,3,4),(2,2,5)]),(2,[(2,0,2),(2,3,5)]),(1,[(3,3,4),(1,1,5)]),(1,[(1,1,4),(3,3,4)]),(1,[(1,1,4),(0,2,5)]),(1,[(1,1,4),(3,2,5)]),(1,[(1,1,4),(0,3,5)]),(1,[(1,1,4),(3,3,5)]),(0,[(2,3,4),(1,0,1),(1,1,4)]),(3,[(2,0,4),(1,1,4)]),(0,[(2,0,1),(2,3,4),(1,1,4)]),(0,[(3,1,2),(2,3,4),(1,1,4)]),(0,[(2,3,4),(1,1,4),(0,0,2)]),(6,[(1,2,3)]),(0,[(2,3,4),(1,1,4),(3,0,2)]),(4,[(2,0,4),(1,2,3)]),(17,[(1,0,1)]),(17,[(3,0,1)]),(6,[(2,2,3)]),(17,[(0,1,2)]),(17,[(3,1,2)]),(0,[(1,1,4),(3,0,2),(1,1,6)]),(4,[(2,0,4),(1,1,4)]),(0,[(3,0,1),(2,3,4),(1,0,4)]),(0,[(2,3,4),(0,1,2),(1,0,4)]),(6,[(1,1,3)]),(0,[(2,3,4),(1,0,4),(3,1,2)]),(3,[(2,0,4),(1,2,3)]),(17,[(2,0,1)]),(6,[(2,1,3)]),(17,[(0,0,2)]),(17,[(3,0,2)]),(0,[(1,0,4),(3,1,2),(1,0,6)]),(1,[(2,0,2),(2,4,5)]),(2,[(2,0,2),(1,1,3)]),(1,[(2,0,2),(1,1,4)]),(2,[(1,1,3),(1,0,4)]),(2,[(3,1,3),(2,0,3)]),(2,[(2,0,2),(3,1,3)]),(2,[(3,1,3),(1,0,4)]),(2,[(2,0,3),(1,1,2)]),(1,[(2,0,3),(2,4,5)]),(2,[(1,1,2),(1,0,4)]),(2,[(2,0,3),(3,1,2)]),(2,[(3,1,2),(2,0,2)]),(2,[(3,1,2),(1,0,4)]),(38,[(1,0,2)]),(38,[(1,0,1)]),(3,[(2,0,4),(1,2,4)]),(4,[(2,0,4),(1,2,4)]),(0,[(2,3,4),(0,0,1),(1,2,4)]),(38,[(0,1,2)]),(37,[(0,0,2),(1,0,2)]),(0,[(2,3,4),(0,0,1),(1,0,1)]),(0,[(2,3,4),(0,1,2),(1,0,1)]),(0,[(3,1,2),(2,3,4),(1,0,1)]),(0,[(2,3,4),(0,0,2),(1,0,1)]),(0,[(3,0,2),(2,3,4),(1,0,1)]),(11,[(2,0,3)]),(0,[(3,0,1),(2,3,4),(3,1,2)]),(10,[(2,0,3)]),(0,[(2,0,1),(2,3,4),(3,0,2)]),(0,[(3,0,2),(2,3,4),(0,1,2)]),(2,[(2,0,3),(1,1,5)]),(0,[(2,3,4),(3,1,2),(1,0,6)]),(0,[(3,1,2),(2,3,4),(0,0,2)]),(2,[(2,0,2),(1,1,5)]),(0,[(2,3,4),(3,0,2),(1,1,6)]),(17,[(0,0,1)]),(6,[(0,1,2),(1,1,2)]),(0,[(0,0,1),(1,0,1),(1,2,4)]),(3,[(1,2,4),(1,2,3)]),(4,[(1,2,4),(1,2,3)]),(0,[(1,0,1),(0,2,4)]),(0,[(0,0,1),(1,0,1),(1,4,6)]),(1,[(0,2,3),(1,2,3),(3,0,6)]),(0,[(0,0,1),(1,0,1),(3,4,6)]),(2,[(0,2,3),(1,2,3),(0,0,6)]),(1,[(0,2,3),(1,2,3),(0,4,6)]),(0,[(0,0,1),(1,0,1),(1,2,6)]),(0,[(0,0,1),(1,0,1),(3,2,6)]),(1,[(0,2,3),(1,2,3),(3,4,6)]),(2,[(0,2,3),(1,0,4),(1,2,3)]),(1,[(0,2,3),(1,2,3),(1,1,4)]),(0,[(0,0,1),(3,2,4)]),(1,[(0,2,4),(1,2,3),(3,0,6)]),(1,[(0,3,4),(1,2,3),(3,0,6)]),(1,[(1,2,3),(3,0,5),(1,1,4)]),(1,[(0,2,4),(0,3,4),(1,2,3)]),(1,[(3,3,4),(0,2,4),(1,2,3)]),(0,[(3,0,2),(0,1,2),(1,0,1)]),(0,[(0,1,2),(1,0,1),(1,2,6)]),(1,[(0,2,4),(1,2,3),(1,1,4)]),(1,[(3,2,4),(0,3,4),(1,2,3)]),(0,[(3,1,2),(0,0,2),(1,0,1)]),(1,[(3,3,4),(3,2,4),(1,2,3)]),(0,[(3,1,2),(1,0,1),(3,2,6)]),(1,[(3,2,4),(1,2,3),(1,1,4)]),(0,[(0,0,2),(1,0,1),(1,2,6)]),(1,[(0,3,4),(1,2,3),(1,1,4)]),(0,[(3,0,2),(1,0,1),(3,2,6)]),(1,[(3,3,4),(1,2,3),(1,1,4)]),(2,[(1,0,4),(1,2,3),(0,0,6)]),(1,[(1,2,3),(0,4,5),(1,1,4)]),(1,[(1,2,3),(3,4,5),(1,1,4)]),(4,[(2,1,2),(1,2,3)]),(3,[(2,1,2),(1,2,3)]),(0,[(1,0,1),(3,2,4)]),(1,[(1,2,3),(1,1,4),(0,2,6)]),(1,[(1,2,3),(1,1,4),(3,2,6)]),(1,[(1,2,3),(1,1,4),(0,3,6)]),(1,[(1,2,3),(1,1,4),(3,3,6)]),(1,[(2,2,3),(3,2,4),(1,1,6)]),(1,[(2,2,3),(3,2,4),(1,1,4)]),(0,[(3,0,1),(3,2,4)]),(1,[(2,2,3),(1,1,4),(3,2,6)]),(1,[(3,3,4),(3,2,3),(1,1,5)]),(1,[(3,3,4),(3,2,3),(1,1,4)]),(0,[(2,0,1),(3,2,4)]),(1,[(3,2,3),(1,1,4),(3,3,6)]),(1,[(0,2,4),(0,3,4),(1,1,4)]),(17,[(3,1,2),(1,0,3)]),(17,[(3,0,2),(1,1,3)]),(1,[(1,1,4),(2,0,2),(2,4,6)]),(6,[(2,1,3),(1,0,3)]),(1,[(1,1,4),(2,0,3),(2,4,6)]),(6,[(2,2,3),(1,0,3)]),(17,[(0,0,1),(1,0,1)]),(3,[(2,0,4),(1,2,4),(1,2,3)]),(4,[(2,0,4),(1,2,4),(1,2,3)]),(0,[(2,3,4),(0,0,1),(3,2,4)]),(0,[(2,3,4),(1,0,1),(3,2,4)]),(0,[(3,0,1),(2,3,4),(3,2,4)]),(0,[(2,0,1),(2,3,4),(3,2,4)]),(6,[(1,0,3),(1,1,4)]),(6,[(1,0,3),(1,2,4)]),(4,[(1,2,4),(0,1,5)]),(4,[(1,2,4),(3,1,5)]),(3,[(1,2,4),(0,1,5)]),(3,[(1,2,4),(3,1,5)]),(3,[(1,0,4),(1,2,3)]),(0,[(0,0,1),(1,0,1),(3,2,4)]),(4,[(1,0,4),(1,2,3)]),(4,[(2,0,4),(1,2,4),(3,1,6)]),(3,[(2,0,4),(1,2,4),(3,1,6)]),(7,[(0,1,2),(1,1,2)]),(3,[(3,2,3),(1,1,2)]),(5,[(0,1,3),(1,2,3),(2,1,2)]),(5,[(0,1,2),(1,2,3),(2,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,16,17,18,20,22,38,39,46,47,50,52,54,55,58,60,62,63],[0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,40,41,42,43,44,45,48,49,51,53,56,57,59,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,65536,131072,262144,1048576,4194304,274877906944,549755813888,70368744177664,140737488355328,1125899906842624,4503599627370496,18014398509481984,36028797018963968,288230376151711744,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,281474976710656,562949953421312,2251799813685248,9007199254740992,72057594037927936,144115188075855872,576460752303423488,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 356 356 70368744177663 18 46 70368744177664 (ofL [70368744177665,4294967296,262144,1125899906842640,68719476736,4194304,18014398509482240,1099511627776,67108864,288230376151715840,17592186044416,1073741824,65536,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[27,31,17,28,23,29,24,20,32,4,36,3,30,87,72,35],[92,25,26,88,135,14,85,102,97,227,238,10,137,79,226,9],[223,139,11,237,58,132,130,13,68,222,2,224,133,235,255,234],[168,41,256,276,50,81,94,70,165,275,53,76,232,192,60,205],[220,100,74,63,45,105,229,33,159,34,48,310,163,169,51,83],[61,89,216,265,153,267,162,40,42,236,309,312,43,209,328,170],[344,7,59,69,114,117,206,329,44,129,191,196,204,54,64,125],[126,6,179,193,212,334,346,47,122,187,0,62,71,202,1,111],[142,145,164,214,278,52,56,120,175,225,313,336,151,157,182,15],[37,38,39,113,118,150,176,290,16,143,156,260,181,210,211,279],[356,49,152,158,171,201,358,66,141,173,180,357,374,21,112,172],[178,213,335,350,382,383,46,55,65,144,249,359,22,86,155,161],[381,385,386,489,525,82,99,183,195,284,351,367,373,376,387,393],[414,458,484,636,747,808,8,19,103,110,131,146,166,271,289,361],[368,377,378,394,395,397,408,413,440,443,444,446,449,466,483,488],[491,497,524,544,576,633,652,710,867,57,67,73,90,93,106,116],[136,147,185,197,274,287,360,364,365,366,371,372,380,384,392,396],[398,402,412,422,423,428,439,442,445,448,452,455,459,462,478,479],[495,506,574,605,632,654,656,726,805,841,875,109,194,207,208,215],[244,251,281,286,362,363,370,375,388,389]]
def stop_d_3 := dS 36 [0x51d0892d4fcda898746a8a7e74d8fcd9854]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 356 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 1033 [0x2147e985b0d058d3452976da837560da89868750a8983a03f53a00892d45c8051d08685292ba868750a8a7e375d8098c7e3576d7c5345d800892d45d860d9856852b7c56845d872e0084508ad0b375051d0b53561d69ad475eb0dd247561d6aad475fb0dd147524d6223d15fb623d145c859d6481524d62163d5eb6263d45c8e8d625850dd2147543e2145a540e62175eb629875fb619875f8d62987569d619875cbe60090852de601908539ed2d214561d6a8475c9d608475b0d60845a5b5d6a89875c86051d085c2d6a80875296a88a75d7d608475b5dd869855d86085b8e5d8fcd0854542e608545c2dd860855634e0854567c8a54560fad0875c9631d475e881d2475dfde881d245e86296e45c9b9d6545c9641d475f881d147518f881d545f881d19545dfdf881d145f8615e145e82881d545c9a9d6545e881d0954574df864815f86481c1d5e8f864855c8e862485c8f864815f86481756481a1d556bad154554de862585e86258d1d5e8f865855c8e862585e8625875c8f86158581d21475e8629875f8619875c96a8475c968ad5456a844e5456bad08545651d08588532d60847545d32d6545c9d865456a4d21a7d59ce61db55621e6e754a696d545696d8ed54584d61a7d75f8648ea556d4d2197d5618db6d545d96b6d5452be62cb556285e17564d6297d75e86da5855c84a615854a619875c8d962485d9629875,0x2147e450]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 4) (nx := stop_x_3) (dH stop_P 356 14 [0x6cfe81fed71fe66fe0071fedd66fed79fe0a]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 111 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1447 [0xb762c621db2fd6621db4c2f562c621db7670e621db766c621db76621e6e5466c2861db566021db2a6696d2595466c696d15466c84d6147684d6154a7d639602db76c860248ea66248ea5886602ea9876602db08762860db08566096d085462c6d4d2146796d4d21466d4df52f214675d6d4d21466952f021466d4d01084661b0198766c4d21597d66d52f21546602cb2f47675d6265e1467962b6d5466b6d78154660266e4766da7856e5464ce602cb1675d62cb176602cb11a62c62cb10fd662cbd92f1562c62cb1767962cb176791862cb566285e154681e62cb1767964d6247664d625497d6602177e764960cb176c860da15866da158588660da1987660b6d0854660cb108761860cb0856c84a0158364a0198376654e214766273d59476f1e621476605d21476605d212a466bc2592a46620a59476620a592a4679d6214764a5b614764a6e2d14764a6211a4662e6215464a28614764a60914764a62108e46496dad1546d0e621546494a61476c8621585964a61585466215998764a61084764a6198546c8d9024836d902983766295e1476633d781476f0e6214766215d14766215d11a466ac7811a466f97814766f97811a4609d621476d94b62476d96243d476d91862476d96219476d962128e4652e621546d96212a4639625bd546e1e621546d93962476c862487816d96248546627819876d96208476d96298546,0xf86158546c962147681d21545f7d2154886621988876e86208476e862985466219088876c96219546f86108476f8619854618f8608546f861908546e828608546286190858866091088876c96091546e86090854618609085886e86a82476f86a814766a80848876c96a85453a6085488632d62147632d608545e8d862546f8d861546d8608548862c6a4d21466c6a4d21466a4d662f214675d6a4d214666fe021466a4d020846600d029876694d215a7d66c52f2154660792f147675d621c6e4660e4e14766c4eea59546bae6021db675d621d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 356 131 [0xd0586fe0d3fe6bd65a40e0a647bfe7afe7bfed0551fed2fe5a7afed058c8c4c4c51fed2fe0a0e86fe93fe51fe3bfed72fed9c9cd1e4dd93fe0e03bfed9cd0a0a0572fe0572fed0ad5024fefafa6dd0fed2dda6fe2d60a0add502dfe0bdd0bd4fafed2a5fe2d45a5ad81fe6cfe00e69b9b0b81fed0ed71fe66fe04b4bfa0e471fed0ed]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1476 [0x88a476c2d6a808546296a88a546d7d608545c8d8600846d8600847629d8600856d860980856b5dd8608546d86088a546607c0854699d60085462cd860854699d8608546d86085cc46d860f4d0846d86008b1d46d863ad08546d8686d08546686d21b1d46602fad176600bd0847660fad08546e8631d2476c9e862476c9631d545c9631d2546e881d2545e86270d476631d270d54612de86247612d6270d5466270d1476e8621975c0ee8625466270d19546e8620c546f8b9d6154618f8619156f86176e546f8641d1476c9f861476c918f86546c9f8619546c9641d545c9641d1546f881d1545f86180d476641d180d54622df8614761822df8654622df861954622d6180d54662180d476c9e828654612de8286546e8a9d62546e82862195662190a5886e828609256c9e860954612de8609546e862f4e546609f915886f860917518f8609156d1ef861546609180d546f8611c546e8396247639f8614761839f8654639f86195466213d1476186213d546496213d546c9613d1546e86248588674d6248188662481c1d886f8648155f864815886655d4815886c862481886624818876e86248546f8648154649e86247649e860954649f86147649e8286546621a1d476c962a1d5462861a1d5463961a1d54654d6215888662158d1d886e8625855e8625858866265d585886f861585886c862158886621588876e86258546,0xeb62084764b620845a6fb61084765b610845a6c8f7d02146f7d021476f7d215cc46602157e46a3d602176a3d60219866219875a6a3d60214662198cc766219867d7662167d3c46f8d629854669d6198546c8286019086c81860090866009190876c2d6210876296218a76621988a766218a3c4601e6208546e0d628a54602e6108546f0d618a54661fe0214669ed2d21546d2d21684762aed2d2145eb6a82476fb6a81476c9d621476b0d62145a6b0d60084766a808475a62960a8087660a898087660a8083c46c83a6008463a60084763a6085cc466051d085463a614e085466a80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 386 248 [0x1b3f01b2fddd01b1f1b0fdd01aef01affdd0dafed9fe20fe066fe6cfe005a0a1adf641adf08a5a7a0ad6b0a0adbfedbfe1abf001aaf1aaf160fdddd9fed1a8fda7fe0adafed9fe1a5fd1a0f19ffd8ffe96fe3bfed0a0afb19fe1a4fdddddd96fed4c72fe550ed0a0ad8fed8fe7bfe0219bf3bfed72fe79fe9c9c79fe0e679fe6bd191f18ffd6b5a0e6d088fe079fe0078fe0079fe79fe00acfe00197f197f7afe02196fd195f090fe194f3bfed72fe90fe9c9c90fe0e490fe6bdddd6b0a0e4d095fe02e590fe0190fd0550d56079fed0e50051fe005490fe90fe095fe0078fe079fe79fe9cd5fed6feabfedd90fe91fed90fe4aafea9fe95fed05dd0588fe0051fe09cdd186ffffedd79feccfefefe79fe6d94fe87fe88fedd05]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1527 [0x46c9031d3476e80296e346c9b9d05346c9041d3476f8015e1346c9a9d0534674df8048136f80481c1d36e8f8048536c8e8024836c8f8048136f804813760481a1d5360bad1534654de8025836e80258d1d36e8f8058536c8e8025836e80258376c8f801583645d01534645d02534602580b53604810b536e802983760ac0b534602190b376f801983760bc0b5346280190b53600910b376180090b536c90a83476c908ad53460a844e53460a80b34760a80bdbd34608ad0b534645d00b534645d0a853460a808dbd3463a00b53460bad085346051d085388632d008347632d60d08534645d008534645d32d05346c9d805346d800b5346eb69ad247661deb62476eb62ead476b0eeb6247662ead14764b6236e1466233d145a6fb6aad147661dfb61476fb616bd476c1efb614766216bd4765b6a4e214662173d45a6606aeb2f54660b92f7a546eb39624764b396245a639fb614766205e14766223d145a616d611d25462cc8624816624815fbd624d6248156c849d624816c86248f6d1662f6d1c1d4659d6481546c86c624816624815a7d667ad248156624815ebd649eb6247649fb61476495b6145a662186e47662163d45a606d621d15462cc8621586621585fbd624d6215856c8d8d621586c86215827d662127dd1d46e8d6258546c87962158662158597d667ad215856621585ebd643e02147661d62147693d62145a6,0x290a88a376d7d008347629bde00853629c8d80083629d8008376d800853603f6d8a62f085346d876d0853469de008534659ed80085360582f085346b5dd8098536d800853b8e6d80089d2f54642e0085346c2dd8008536034e085346d860d098536d833e008546d8008c7e346c807c0834607c083476c5d07c534607c47d53462b07c534607c8a5346d8008587d46d802192d46c8d80086846d80086847629d80085686d8098085686d82b0856846d860d085684607c085684699d00856846d800858c4629d80f4d08360f4d7c08346d80f4d086846d872e0214629d8008b1d3607c08b1d346d8008b1d6846d863e008546d80282f53463a00862d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 437 125 [0xd9fed1a5f21fe161fe1fe1a4f1a3f1a1f1a0f19ff1c5f1c8fd1de0fe96fe1c6fd15bf0dfe1c5fe0fed1a2fd161f1c3fd1d8fe199facfe197fd7fe190fd6feabfed5feaafea9fe95fe3cfe3cfe186ffffefefe94fe88fe87fe7bfe1c2f7afe1c2f86fe26fe26fed157fb2feb2fea8feda7fe93fe9cfdfe72fedffed1b3f02daefe00b1fed1b2f02daffe00affe00dd6545aafeddfe5d544aefe00dd4565dcfe87fe5d5661b5fdbfe0d0d]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 1149 [0x859d048136c8024845e1624d02163d36eb0263d346c80215887d6c80da158360215892d50215892d4602158548e6c802158d6e6c8e8d025836c80215820d60215d2f4766ae0213464b0258d3465b0158d3469a02192d46a3d021684602157e6846c8021aed46021aed4762902137e7629e3e213762902190d7629c0d21376a3d0219868640e021376eb0298376fb0198376f8d029837669d0198376f3da3d021367ae0213763cd44d02136c844d0213644d02137676d213c34644d0213c3629a3d02136c829d020836e0d76d25346c8e0d2800836c889d0108360091908687629d0090853689d01908536f0d76d15346c818f0d00836292b2168762b219868762b213c6846e0d2b256846f0d2b156846ade008347625db0d008346f3db0d008346b0d008684760482f08347661d0a834760a858d3476c9d0083476b0d008345a629c5d0a8376290a847d37629b0d008376290a80868762907c08376c8ccd008346ccd00834760a898086876b5d0a89837660d0a8983760a8083c68467de00853468de00853463a0083403f46293a0083763a098083763a0083c346c83a00868463a008684764c051d08536c8051d083529051d08536051d0856846c83a051d08366de3a0085463a0082f2f3463a5a2f085346c83a0083e8e63a0086e2f3463a00851f2f363a00853503f62ba80868476292b0a8376292ba856846c2d0a808376,0x61d09ad347661d0aad34760210c92d460211c92d4624d0223d136fb023d1346c80248187d6c80248ea360248192d50248192d4602481548e6c8024875e16c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 458 64 [0xdffeb1feb0feaffe3e0dfeddfe1b9faefe3e0ffedcfeb3fe202b3fed11d1b4f1b3f1b2f1b1f1b0f1161f21fe163f162f0161f50fe97fe1dbfe1d0f1abfd1aafd197fe1e3fe1a9f1c9fdde2fed111a8fe2fe7e1d10ede0fedafe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 559 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1531 [0x50d621595472862159477621592a4628621592a47605d2154628605d21547286bc259547620a5954628620a5954762107e546627a5954660921594776215972d4679d6215464a621476184a6215474a62154ab74a28615464a60915464a621ed15474a62154d8e7496215947714d4962154749286159547494a6154662158595476215908477621599854714d6210854728615908547609159085474a6108546afd02152d3770217bd3760217bd52d37702152ddf2f3470295e13477033d7813477f0e02134770215d134770215d11a3470ac7811a3470f978134770f97811a34709d0213477d94b023477d90243d3477d918023477d902193477d902128e34752e0215347d90212a34739025bd5347e1e0215347d939023477c8024878137d9024853470278198377021081fd347d902083477d9029853474b62781477627843d14775b627814771862781477627811a4618627811a476215d1546186215d1547186ac7815476f9781546186f978154762a5e154666a78154662781914776278182d4609d6215466215bd546d9621476d91862546d96219546d96217ed547d962154c8e7286278147704d2862156d928621547627812a46627810a54740d62781547d9621549b739627814771839627854704d39621547d93962546624878154762781084776278198547186278085476278190854704d62108547d96208546,0x64d2860154760da10a5476009da147764d6009154760da11c5474960da14774960cb154760da15854760da10847760da1985471860da0854760cb1085478fd0210d1377021bd1376021bd10d13770210d17f2f347054e2134770273d593477f1e0213477005d213477005d212a3470bc2592a347020a593477020a592a34779d02134774a5b0134774a0e2d134774a0211a34762e02153474a280134774a009134774a02108e347490dad15347d0e0215347494a013477c80215859374a015853470215998377021083fd3474a010834774a019853474b621594775b621594776e2d215947762dad1546186215947714d1862156621591a4662f9159547]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 559) (nx := stop_x_5) (dH stop_P 356 633 [0xfffe43e5a004b001e626605e5a9fe2efa1e40a66d4fe9bd7fe25c18ff3e50e42e0b40191f0b190fd6fe0bd5a5a4e50eda00bd241bfed62dfed0e643e2dfe42dfed6a9e03e1ffe8e00e0cfe1e0a0187f0babfe25e50cfe3e9bd1e5a3e51eea22ddd4fe187f94fe7bfe1e23e01e2662d664d40cfe0e00bddadaea1e46642440041e5dada440eda9bd40e0cfe661eea2e50cfe0cfe1ffe0a0a2d4eaea4076fe5aeaea4494fe13fe13fed0d5a5a03cd0a0a87fe0e60e5a6d60550e6d0d3fe13fe13fe7bfe5cd05527afe5a1e400e5a05a5a6bd4d65a48e5a0e14b4b017bf0a8fea7fe93fefdfe72fe092fe0d1fed0fefcfe0171fa6fe4b4bfa91fecffe4cefe00cdfefbfefafea5fe86fe1ccfed81fed2fe16cfe1d2fe71fe11d66fefcfed2fbd171fd21e0a6fe4b93fe2fb92fe3e51e61efa60fdfefa72fed1fefad3e53e0a0fad2619fed424fed66e24fe624fed0a5e0225e0a5e018fe2e41e5afa091fed0fe23e518fe18fe3e5a4bd0a0a5e4b1e0a9e044fbfe61e0a22dda6fe91fea5fe71fe1e21e0220022fadcaca3b1e64462660061e5caca660eca4bd60e18fe441e3b1e518fe4ffe005a5a2d63b3b603b3b66afe0a0a009b001e4244042cdfe446afe6afed3e5d0e41e0b1e60a44618fe0e0a5fe13fe13fe00a0ad0d1cd81fe0e41e0a40ad4d0550e406cfe13fe13fe71fefbd055266fe00e0a00e0a1e66bd4d40a48e0a,0x442dfe2dfe00b9b020a0a296fe2d0add2219bf199f5c5c2d2acfeddd5a5a0e19b9b0195f0194f193fd7fe191f190f018ff0d6feabfed5fe0aafea9fe695fe00d4fe9b9b0b187f186ffffefefe94fe197f788fed87fe196f7d3fe1196f7bfe11d7afe1e0d5fed25cdaafed23e0661e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1543 [0x29854728600d00854762fe0208547694d021477694d02085472c694d215476c694d21547694d021be2f47694d762f215476023ed1477186023ed547aae60214776021c6e4774b602ea47760243dea47780e602147760e4e1546bfd6021ea7760c4e1ea5476021db766021db4776021db2fd472c621db562c621db54770e621db5476c621db5476021dbea776021ea2fd4718602ea477602f9ea54760219ea477602ea0c547286021db576021ea2a476096d2154760215c2f5476021db59b784d60214771884d60254784d602195476c84d6154639602ea47739602db54760248ea547602ea08477602ea98547602db085472860ea085475b61b014776d4d021466d4d02147761b0211a476562f02154750d61b015476a52f0215472861b014772861b012a4761b010a5472860182f154761b01084779a61b0154761b01985471861b0085476dfe01085476c4d0214776c4d01085472c6c4d21547796c4d215476c4d021ce2f476c4d062f2154760219ed477286019ed5473ce602147760265e14775b60da147760e2dda1477602da11a47602b6d1547602e92f154791e602147760266e5469fd602da177602da56e547602cb176602cb147718602cb157602cb15ab7602cb10fd472c62cb1562c62cb15477962cb154781e62cb1547602cbda177602da10fd4764d60214777964d62546602187e477602177e5472860da1477,0x18609215887f860915466211c548873962148877e839625461839625488739f8615466213d15466248158866248154887496214887749e86254649f86154649286154887621a1d54662158588662158548876210848877c96215469a621548876219854887e862085461862085488762190854887f8610854628610854887609108548876a82148877e86a82546f86a815466a8085488632d621546d8621548877ee6021547602108eed47602127e477602c5e147760217d2f5474b600d024776a4d021466a4d02147718600d0247718600d021a47600d02f95471860c72f2547600d0212a4760e72f2154740d600d0254769fe021547600d02084779a600d02547600d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 559) (nx := stop_x_5) (dH stop_P 415 931 [0x5f98fe1e1f078fe78fefcde5fe004c1efc661ebbb4fe46464c7bfcde4fe008c1efc441ebbb4fe64648c2b440e3bfedd9c49c9c1e0f9c0e4c1ddf4cd4c3e9cfcd4c4cd4c8c002efc4c4c0ebb8c8c0a0addd0a050a0a4420a0a2020202fa0025c1d7fdfa5c5cd0efad0efadfa02004b4b55fa24fe24fe555a0bd552a052dfe2dfe02552021d6f2dfb0e2dfed21e0a4b020a0a053b0a05d0d052a052020fa4b4bfbd024b4bd020fa00e20024b4bfb1d1f0224fed40e24fe661e0a014df14df4b03dfadb2fedefed4b97fe4b14cf4b1c9f0e4bfae2fe4b024b4b1cdf52a4bd0a0a4b4bd0e61e0a4bd05cad053b3bd05e1fe40e0ad014cf4b4b54b4b01e4b24fe24fe0fa4b022b0fed1c6f660d00b0baffe20dd020261c3f02665a5a1cd65a0a44d1c1c5e5a0e7bb2fe2d0add22b1fedefefbfb2d2db0fe0a0add0b002fb1b5fd0bd0bfb0e0bd0e0bd0b02fad552a24fe24fe50a0a255202009b9b550b2dfe2dfe550a1b4f2dfb0e24fed20a0a5a5a9b025a5a05ea5a05d0d052a0520200b9b9b5cd029b9bd0200b00e200201a9f0fafa019af2d02d029b9b5c1adf022dfed40e2dfe661e0a014bf14bf9b03d0bd96fe199fd9b1a5f9b1a2f9b14af0e9b0bd9fe9b02acfe1a4fd0e49b9b1a8f52a9bd5a5a9b9b5a5ad2e0a9bd05dadd0560e5add05eaea014af9b9b59b9b1a1f023cd40a5a66d3c3c5e0a0e2b019ff02d0544201e9b,0xb9fe1e7f5d4c00d00d0440e02e5d8c21df8c3eea008c8c0089fed000a0a0e6d21cf78fe21bf218f08afe01cdb8fe004c1e1c661e7b660a0a4cbb21af217f05a1cddd7b7b4664211f20bf400441e1c8c8c0e7b0e42e7b1cdd4c002e1c0e4cd4c4cd43e7bd4c44dddd44d0e4c1bff0a0addd405d20af208f51fe206f01fbf03cd207fd2b2b6446200fe7fe600661e3c4c4c0e2b0e62e2b3cd440a0a1f9f008c1e3c440e2bbbbb8cd0a204f03cd1e5d42b2bd8c2b2b0e8cd0e8c1e2b66dddd66dd0e8c0a0a8cd8fedd605dd1f8f001f5f1f4f1f2f1f0f1eaf98fe6bd6b7fe489fe44b4fe641eaa1e562e4d0a4641cfe052dd4051f3fe6fe6bd600d1e6b1ecfb5fe4c4c3eaa3e60a0a61eef1e7f60fe8c8cdd061edfb6fe4c6bd400d1e6bdd8c8c3eaa3e45a5a4dd5bfe4c4cdd0dd44c1e6f1e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1518 [0x4772861dd0154764fe02154793d6021477602157d4774b6020847760243d084775b6010847760e2d10847762108475a7c89a6021479a60214779a6215cc47f7d021546296021087720e60219857c860219847602198766021984776021985773cd602198476021983c47621985cc476219867d54760219808776021083c4718602084776021908477e0d602085472860108477182860085472860190854760091084771860090854760091908547f0d60108547621088a477c2d62108547296218a547621988a5476219088a5476091088a5476d2d021477186d2d02547286d2d0154760fe021547d2d2156846602108fe2f47b0d60214776a821475a760a8084762960a80854760a898085473a60085466a8088a546c8d8602147d86021477d860085462cd862154799d8621547d86215cc47d860f4d2147d86021b1d47d863ad21547d8686d215476020bd1477602fad1547600bd08546e862475e8631d2546c9e862546e86270d54612de862546e8621476e8631d215476270d1546e86270d1547186226e154762f9154887621918876e862195466210c54887f86147518f861546f86191546f8641d1546c9f861546f86180d54622df861546f862147618f8621547f862191547f8641d2154762180d546f862180d547e82862546e8286215472862191588728694e215476210a54887609218876e86092546e860921547,0x4b3960247739621475a760223d1477183960247718396021a471839611d25471816d602547c86024816c86024814760248147774d60248147602481c1d4765c02481572c6248154760248158879962481547624815cc4749d624815476248f6d15476c62481547c8d60248157f2e6024815763dd0214771863dd025476efe021547495b60147749621475a7602163d477492860147749286012a474928621d15472806d601547c86021586c86021584760215847754d60215847602158d1d4765c02158572c6215854760215858879962158547621585cc47d8d621585476215827d5477962158547c8d60215857f2e6021585761dd021]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 559) (nx := stop_x_5) (dH stop_P 547 1179 [0x5fe004c1efc661ebb248f247f6244f6244f7b6bd22bf225faaaab7fe6dd0e6aaaa1f3f0060e6b1c1c61eaadaa1e61cd4c00b8fe1e1c661e7be8fe2cfe244fbbd6242f67b7b3cd22af224f2b2b66d6200fe7fe60e0660e3c0e56fcfc60e2b0e67e0bafe078fe21cf20af1f4f1e6f1e20078fe3e01f8f241f22667b0ebb641cd2cfee8fe3e50e462e42e7b0ebb0e6000e52cfe444c4222f00bafe078fe0e078fe078fe1e078fe1f2f51fe51fe1e4b00d00660e02e5228f04cd23df4c3e3b004c4c1e0b7fed5a5a44d48e09e21e0221f2e0239f238f232f230f1e22e023bf1efab9fe0237f22ff023bf0e04e51eca48cd40023bf3e0d0e04e53e3b236f22ef8c4d4fcde4fe008c1efc441ebb235f234f4231f4231f2b6bdddaaaa89fe4dd0e4aaaae6fe0040e6b3c3c41eaadaa1e43cd8c001f9f1e3c441e2b21ef39fe231fbbd422df42b2b1cddd7b7b44d4211f20bf40e0440e1c0e54fcfc40e7b0e47e0221f051fe21bf208f1f0f1e5f1e20051fe1e01f8f22cf1e2b9fe21af1eef66058c448c48c05219f1edf48c48cb7fe48c442b0ebb463cd0e50e639fe21ef0e2b0e64663e2bbbbb0e42e0226f1e0b0226f0e04e51eda228f0dd4c6d6228f207f1ecf054c664c4464cdb6fe5227f8c000e5668c6d39fe1e0221f01e51fe1eaf051fe051fe78fe0e51fe1e9b00226f3e0d0e04e53eeadd4c6d6209fb5fe054c664c89fe44c,0xf5298f19fe8c8cd058c8c60a0a19fe19fe5d02d19fe0225d058c8cd8c2d0d1f9fd0560d04ffe60ad19fe19fed0200552ecfe11fe0022d020fe20fe20ebfe0fbfb0fb00bcfe05c5c0fb0152fd0d00285fdddd26af02228bf284f288f20fe20fe2228af02252289fdd41f6f4d663e0a269f027af11fe11fe00211feddd20fed20fe282f20fed3fe20fe6cfe1d6fb1fe1b4f19bf11fe11fed20fe1f5f02020fe283f0211fe511fe05281fd0225d2d0dd0268f20febbfe267f5eafe0107ffbfb0108f99fefb1f2f0276f0a0105f5c5c004a4adb6fe05a5a099fe106ffb1eaf0d1e7f00a0ad0a0274f0a27bf27afbbfe071fe7bfe261fd0e64260f0e64d25ff1cfe64d2d066fe7afe0dd5a0cfe0a0add0cfed002271f58a8a57a7a05524d6b6bdd6b6b0e8a5a5a7a7a0e0a05e0a6b26bf26cf02151fdd26afd0d061fe61fe269f268fdfb25cffb265ffba4feda4fe98fea4fe261f0efb24cf5dfe5dfed25bf25ff0a257f49cd61fed25af256f0a8ffe8ffe9cdd41e2f4d1e7ad256f0a0a4d0a0a3bfedd0e3bfed43bfe0e4258f0cfed40cfe40cfe3e9ce9fe02fb25cf19fe02dddd255f1ddf254f253fdd1eba252f251fdd250f24ff0a0ad054cd0552d0225d502d0524efd052de5fee4fe2d0024df24cf02d0524bf0a0a20a3bfed0ad0a9c0a0e3bfe0a9c0a9c9c0a9c0a0a9c1e0a8e09e21e0bafe2e024af249f245f243f1e2fcde,0x2b3f0154fdddd02b0f01bfed0201bfe0662aff0d1e1bfe2abf2aaf2a7fccfe1bfedffe0dfe0dfe1bfe1bfe5c4e1bfe2aef20ef025c1bfe1bfe8afe02213f021bfe51bfe1bfe212f52a9f1bfe4c4cd054c4c5a441bfe1bfe5d02d1bfe0225d054c4cd4cb8fe2d0dd0540d01ffe5a4d1bfe1bfed02005522a1f0153fdddd029ff019fed0219fe004429ef0d19fe19fe29af299f296f88fe0e19feadfe0ffe0ffefb6e19fe29df1fcf02fb19fe19fe1fbf02202f0219fe519fe19fe201]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1560 [0x347c902134770210b34770210bdbd34712d020b534722d010b53470a810b53470a820b534702108dbd34749020b534739010b53470219838877e802083477e80298534718020b534702190838877c90219534702190b5347f801083477f80198534718f80085347f801908534728010b5347e828008534728019085388700910838877c90091534700910b5347e8009085347180090853887e80a823477f80a8134770a808348877c90a853460a80b53460a80b0853473a00853488732d021347732d0085346e8d8025347f8d8015347d800853488760233d14774b6f3e214776afe0214776021bed47760216c2f477602173d4775b604e214776b52f0214776021ced477602f92f1477eb62475eb6214764b62145a6fb61475fb6214765b62145a660210d2f477602ca2f14771860215ed4760ac211a47602f9147782e60f91547602f911a4718611d21477611d211a46611dac21547611d2f9154761ad02147761ad0211a4766ab5e154692e606a154782e606a1547c860210c4760210c4776210c5cc476021b6e477286020ed14760bc212a4760210a477602190a547d2e6020a54760210a2a4728621d21477621d212a46621dbc21547621d210a54762ad02147762ad0212a47627a17e546e2e6027a547d2e6027a5476009f915476009219177600910c547c860211c4760211c477602191c5476211c5cc4760255e1477,0x18f80091537d1ef8015347009180d5347f8011c5347e83902347739f80134771839f80534739f801953470213d13477180213d5347490213d5347c9013d15347c8d0248153702481558e37e802485388774d02481388702481c1d3887f80481536f8048153887055d4815388762481538870248156888701d248153887c80248138870248138877e802485347f80481534749e802347749e8009534749f801347749e82805347021a1d3477c902a1d53472801a1d53473901a1d5347c8d0215853702158558e3754d02158388702158d1d3887e80258536e80258538870265d5853887f801585388762158538870215856888701d215853887c80215838870215838877e802585347f801585]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 559) (nx := stop_x_5) (dH stop_P 693 581 [0x6fe1fff6157f1fefd1fdf78a60a8c68c2e5f12e3f71fcf2e4f71fbfdd05e7fed051f9fedfe1f8f20fe20fe2012f012f120fe20fe2dcf02d8f02d3f0e6b2d2f2e0f9c9c2dff9c9c6d1d2cefd9c9cd9c9c2def12dbf71f5f2def1f4f077d051f3f52d7f0d2dcf74afe1f2f02d5fb7fed552d9f2d1f2dbf1f0f011d05e6fe1eef02c2c1edf0152d9f0d1ecf0cbcbdb6fe2d8f14afe1eaf02d5f89fed552d7f2d1fb5fe01d1e7f1e6fedfe1e5fedfeedfe2d3f2caf4afe4afe98fe3bfedbdfedb4fe7a2e4d0e43bfed3bfed2c5fddd9c9c0e8ffe9c1d2cdf2c8f14d1e2fd2c8fd2caf1e1f0e03bfed1e0f2e9cd119c9cdde5fe05bdfee4fe05bdfedd1ddf0a2bef02a8fe0e0fafa02020fe20fe24b4b022b7f02194f0e00b0b02020fe20fe29b9b028e09e25e0dddd1e27e02b4f2a3f28ff26ff1e23e0291fd225e02b3febfe0efad1e0ecfedfafa8e09e25e0dddd1e27e02b2f2a2f28df26ef1e21e0291fd1e25e02a1fbcfe0e0bd00ecfed000b0b156f02155f021e04b6672fe0fa0292fe0e24fe0fad1fe04b4b0e0662e52e62efa66f4fe60e2cfe0e402035e018fe18fe4e5a2b6f7a5ad7a0220fe20fe21e44b4b021e09b44190f00b0218ff227f01e2dfe00bd6fe09b9b0e0441e540b554e0b0e48efe39fe39fe0e639fe02036e00e0cfe2e0a2b5f8a0ad8a222f024fe10df99fe110f11fe09b04b00220fe20fe201e69b9b02,0xb9fe540e3cfe021ef21df21cf21bf9afe021af3cfe3cfe4afe00218f217f0e26fe9c215f0142eef214f112f0f213f12eff212fdd211f7a0e4d3cfe210f159f420ff7a5a44c44c2edf12ecf720ef19afe8afed05b8fedd0520bf20af2e4f026fe26fe208f207f065fe0206f9c205f0204f203fdd672e8f7202f2e7f7201fdd200f8a0e62e6f2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1652 [0x7292b0a853470a8088a3477c2d0a8085347290a88a5347d7d00853464cd80085347c8d8008346d80083476b9d8008534729d800853629d80085347d809808536c5dd80085347d8047d08534795dd80085347d80085ef2f347d82b0085347b5dd80085347d80088a5347d860d008534707c085346d807c085347d8008534d0d799d00853462cd80085347d8021587d47d860085347c8d80216847d802168477d800856846d801d008534799d80085347d802158c47d80085cc347d80bdd085347d80f4d08346d80f4d216847d8008b1d346d8021b1d68470bdd21b1d347d83ad0085347d863e021547d8086d085347086d21b1d3475c024815687c3e024815375c021585687c3e021585373a5c0085347a3e0a80853470a80862d346e8031d23477c9e8023477c9031d5346c9031d25347e80270d3477031d270d534712de802347712d0270d53470270d13477e80219376c0ee80253470270d195347e8020c5347f8b9d01534718f80191537f80176e5347f8041d13477c9f8013477c918f805347c9f80195347c9041d5346c9041d15347f80180d3477041d180d534722df80134771822df80534722df8019534722d0180d534702180d3477055d191376c9e8280534712de82805347e8a9d025347e828021953702190a53887e8280092537c9e8009534712de80095347e802f4e5347009265d376009f9153887f80091376,0xf0d2b015347c2d021083770210897e37702108ff2f347290218a377021988a3770218a3c34701e02085347e0d028a534702e01085347f0d018a534725db0d021347b0d02168477eb0a823477fb0a813477c9d0213477b0d021345a7f3d0a80834770a8083470cd7b0d00834760a8083475a70a890d085460a808d3d3460882f085346c0da8085346290a808376290a80834772907c0853470a80834d0d77ccd00853460a898083760a8083c3464c3a00853473a0085b8d34720e3a0085347c83a0083463a00834763a00853477b93a0085347293a00853473a09808534795d3a00853473a600853473a008568463a0085cc347051d0853463a051d08534749e3a00853473a008534e8e799d3a00853473a0782f0853475de3a0085347b9e3a00853473a00857e2f3471ce3a00853473a014e0853472b0a808347]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 559) (nx := stop_x_5) (dH stop_P 753 605 [0x338f1267fd335fdd1bd13a266f337f334f1331f32df0e13a8e1b33af339f265f336f3e11b11d333f19d1bd0e17a0a0add0e7a0e4332f302f0a0a264fd1d1e1d4e19112cbf263fd11dd7a1bd4d0e1d111bd07fe0add10a262f9bfeddd30df1326f1eefe324f261fd316f260f1315fd25ff8ffe30cf3bfed25ef7a2e411440a322f1e9fe309f11311f6e13a1e1321f125cf308f2e1b310f125bf307f300f2fcf11bcddd1bc1e107fe125af306f31af314f3e130ff1ddd1d30ef1d11d1305f30dfd259f1ddba1dd1258fd130cfd304fdba1ddd11dd1e1257f303fdd107fe07fe2fff2fbf1107fe107fe11256f302f1e107fe1255f30bfbacbd05ba0a0a309fd15bf308f0dfeddbabadd0eba4add0a0a2fef2fafdd4a254f301fbad05253fd4e1252f2fef1e1d0e1dd511d1251f2faf1e1d1d0250f2f9fbad05bdfed24ff5524ef0dfe0dfe0ffe0ffe1b2f7f2e1d19c9c24af2f6f249f2f6f2def023023bfedbdfe26fe248f8a2e626fe0e626fe26fe245f0e26fe243fd02e4f026fe26fe0241f04afebafe32e00e26fe0e8fe23df23cf02f4f3cfe3cfe023af239f2f3f238f2f3f2dbf02302237fd00236f3cfe03bfedbdfe3cfe235f7a2e43cfe0e43cfe3cfe232f0e3cfe230fd09afe022ff553e3cfe022cf1e802e71e022bf2f1f0022af55229f0d228f56227f26fe26fe225f26fe01e26fe0223f5e13e0222f065fe221f32e0,0xd326f27bf201000e1eefe27af20fe0d2fe196fbbfeeafe277f1276f0275f1274f0350f34ef26ff34cf26ef34cf34af26df0017effe26cf134fff9fe134dfcbfe1d11d1d1346f11effe26bfd1e1d115cfddd1d26af5e1411e41140e141441140e11e45e1411e411ddd21fe33af21fe269fd9bfeeefe1e121fe344f1321f21fe21fe310fd07fe1121fe1342fdd1e41e91e121fe0e1339f0e1268fddd3e1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1657 [0x775b0108345a7c89a02168479a02168477021aed54602190dd3d46020a90d5460f9190d5465dd2190d5465dd21578e46c0d21d3d346c0d20a5346c0df91534602190d08477c0d210834772993d0213772902157d377294b0208377290243d08377295b0108377290e2d1083772944d02153729c89a02137299a0213772902190d54729c0d21534729027a083772906a10837706a7a085347a3d021983602198375a75ae0213c347021983c68470219867d37702167d3c347f8d0298534769d01985347f3d0219837702198370cd7a3d02198083702198d3d363ae0219853744d02153644d021985373cd021983d0d7c8021983d0d7021983d0d7744d0215347c5d0213c34702147d3c347021083c6847021983c3d0d72902198377291806a085372929d0208537291802083770ac081a346021981a36c80f91083470f910834772902190837729d02085347c8e0d0208347e0d02083477c5de0d025347e0d0247d5347e0d020856847292807a085372989d010853729280108377291828008537292801908537e0d2800853470bc082a346021982a36c8020a08347020a0834772900910837789d010853472918009085370091908376009190853d0d7c8f0d0108347f0d01083477c5df0d015347f0d0147d534718f0d0085347f0d010856847292b021377292b21568472b021983772b0213c3472b219856847e0d2b025347,0x2163d345a702163d684772806d015684706d0e82f1534706d021d1534707ad21585370215853ebd7c84c02158374c02158377c84cd02158374c54d02158374c02158d1d374cd021d1d347c8a902158372cc8021583702158587d474c602158576021585b8d7c8602158370da1585347c802158686c8021586847021586847754d02158684702158d1d6847c801d0215837021585309e70215853fbd70215858c4724d02158537c8d8d021583702158d6e547c80215827d3702127dd1d347e8d02585347c8790215837021585397d70215820d54725d93d02134793d0216847702137e08477e3e21083477f3d93d02134702157d6847702157d340cd7f3d4b0208347033d10834771be02083477f3d5b01083470273d0834777ce0108347761d021347702158d347793d021345a7eb020834774b0208345a7fb010834]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 559) (nx := stop_x_5) (dH stop_P 851 403 [0xdd729ff0ffe429ef01294f6293f29df382f0ffed05294f19fe19fe293f0ffe0ffe381fd222e0ffe19fed1e0ffe15df4e0ffed15df0e0ffe50ffe0ffe19fe156729cf19fe19fe5529bfd1129af37df0ffed0537cf12e3f7299f55298fd297f296f37bf0ffe526fe26fe295fd0533011fe0d202371f11370f110379f011fed0e1882e134cf291f102012f012f001378f0377f034bfecfe0e0f0fe28ff077debfe036af28df011dbcfe373f202ddd11fe372f202dd0e7a0e41144114411441144114411441144114436ff1136ef0e1d30d366f883e180e21fe150fe50fe21fe64360f364f36ff3036efbefed771d77121fe750fe107fe10e7286fd7e1dd1d7285f11fe0369f1368f7282f55281fd280fd27ffd11b71d1360f71e11e4365f361fd364fbefe1dd15d33ef354f5dd00771135af21fe21fe77661e166116673e1133f21fe1d35af135df0e721fe21fed353f0a1359f50fe50fe07fe359fd1bc11441e744114473e112ff21fe1d359f135af00129f1121fe112df1150fe199fed00dd357f0e150fe50fedd1bc352f0a9bfe356fd327f64355f354fd2dd]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1377 [0xf911a68470982f153461807c6a53471806a25e53476074e6a154792e06a1534760fdd6a15476cd0225e534702ea0c5347c80210c68470210c6847728020ed16847a90bc22a3470bc212a684702190d2a460bc290d546c0d212a346c0dbc25346a9020a34770210a684774c02190a5377be020a534702190a56847020adc2f5347a9020a2a3470210a2a68470a82f253462807c7a53472807aa6e534760206e7a547e2e027a534702197a3766023b7a547c831e021364c009f91537ece0f915347009f91568470f99a2f153470096a1376c832e0213600910c56847bcd01a6e53470da11c5347c80211c68470211c6847702191c56847eb390234774b3902345a739fb0134770205e1347725d0223d13470223d1345a70223d1684771816d025684716d021b2f534716d011d2534707ad24815370248153ebd7c84c02481374c02481377c89cd02481374c74d02481374c02481c1d379cd021c1d347c871d02481372cc8024813702481587d474c602481576024815b8d7c8602481370248ea5347c802481686c8024816847024816847774d02481684702481c1d6847c801d0248137024815309e70248153fbd70248158c4724d02481537c849d0248137024875e1547c80248f6d13702f6d1c1d34759d04815347c86c02481370248153a7d7024845e154749eb02347749fb013477495b01345a702186e347725d02163d347,0x25d0233d134771d033d134770233d168477021bed6847725d02173d347a90273d347702173d68477021ced68477eb09ad2347761deb023477eb02ead3477b0eeb02347702ead134774b0236e13470233d1345a7fb0aad1347761dfb013477fb016bd3477c1efb0134770216bd34775b0a4e2134702173d345a7180215ed684771d0ac11a3470ac211a684702190d1a460ac190d546c0d211a346c0dac1534671d0f91347702f916847771d0f911a34702]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 559) (nx := stop_x_5) (dH stop_P 901 224 [0x1011fe1011fe2c4f392f2c3fdf0fe023022c2f2c1f383f002c0f02bff2bef2bdf391f2bcfd36af023022bbf2baf38df002b9f02b8f2b7f00661efa4e12e61efa4e12e61e16610e7a115fe0e7ad11fe00441e0b4e12e41e0b4e12e412dfe2dfe0e14410e8a707fe883e00e8a77de024fe24fe1e11e011de0d11fe2b4f2b3f2b2f38df0e02b1f0dfed1d2b0f0dfe62aff012a5f42a4f2aef38cf0dfed052a5f1bfe1bfe2a4f0dfe0dfe38bfd222e0dfe1bfed3e0dfe15bf2e0dfed15bf0e0dfe50dfe0dfe1bfe11542adf1bfe1bfe552acfd112abf387f0dfed052edf1386f72aaf552a9fd2a8f2a7f385f0dfe1542a6fd052a3f383f02a2f2a1f002a0f0ffe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1026 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1664 [0x3476215947614d62154618621595476215954ab72862159547a2d6215954762159549b760921595474a621546496215954762159085470082f213477ec0211a347ec0f9153472ee0215347ec06a15347dde02153470f72f215347ec02182d347021fb2f53470add213477021f7e3460add21f7e3470211d2f53479be021534702152d3477fae0215347afd02152d534080217bd53470217bd52d53408180252d5347021952d53474b0278134708027843d13470802ba2f134775b0278134708180278134708027811a34718027811a34080215d15347180215d153408180ac781534080f97815347180f97815340802a5e1534706a781534702aa2f153470278191347080278182d34709d02153470215bd534702e6d134770211fd34602e6d11fd347021bd2f5347d90213477d918025347d9021953470217ed5347d90217ed53408d9021534c8e084be021534728027813470804d280215372802e6d1537d92802153408027812a347027810a5340840d027815340802e6d1539b7d90215349b08390278134708183902785340804d3902153408d9390253470248781534080278108347080278198534081802780853408027819085340804d021085340802e6d10853408d902085347627814761862781547b2d627815476278154ab7627819154704d621546d9621546286278154762781549b739627815476278108547,0x8fd0210d153408021bd15347021bd10d15340828010d1534700910d15347021fc2f34774b02159347085b02159347080e2d21593470802dad1534702117d34770213fd34602117d3fd347021ad2f534718021593470814d180215371802117d537021591a34702f91595340802117d53ab750d0215953408280215934708021592a34728021592a3408005d21534728005d2153408280bc25953408020a59534728020a595340802107e5347027a595347021ec2f53470092159347080215972d34779d02153474a0213477184a021534084a021534ab084a280153474a00915347021ed153474a021ed1534084a021534d8e08bce021534749021593470814d49021534084928015953408494a01534702158595340802159083470802159985340814d021085340802117d0853408280159085340800915908534084a01085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1026) (nx := stop_x_6) (dH stop_P 356 2176 [0xa7e403e15e0a2e7a0e25e4d0fe2195f441e6afed03e51e7a0e511d4100fcfe7a6e4066144171f601fea6fe0a227402e75e4608fe91fe10070d7fe1cffe62fe62fe0e13fe2cefe0e00e0acdfe1d10d01cdfbfe1e7b190f7a7a2e4110e40ad44d105522044fafe018ff20e13feabfe9a3aa5fe20d052020d5fe1ccfe0081fe01e0a000e0a6cfe00a71fe2014407fe07fe65bfe5bfe1bd07fe440e70e16bd4d0e7a0a4466fe7a4e4771eaa991e0a0e2d00dd4fe007afe202e202e2a8fe1e2d00fb92fe00fbcffefba5fefb0008ee20ddfd018fe018fe3e5a7fe60ecacefe81fe003eca18fe18fe0e0ddf5d5d0e0dcad2eca4a4ad4d4d4a1eca0e018fe3e018fe18fe3e5a2e00e18fed0a00e2004a4a00d40020a0a7e0ca0e018fe2002e06fe1e0664004a005e06fe0dbfd18fe0018fe55ca18fe2218fe18fed518fe18fe3e593fe18fe1e3bd18fe1e3b18fe18fe6cfe44a44a007e3bbe0d1fe6e0cdfe0a71fe0a01ee29e0d2e0ab006e2d22d618fe6d18fe1e2d0fe0a91fe0a1e2fbfe18fe666fe60a03ee2d060d66e20a2e0afe3e20dafdd00e455d400e4554a40e01eda4a4a2244d54418fe4d41eab3e01eda5e0d0018fe21e00e4000e400d1e40e4a444a000a002334a40d9fdd18fed40d9f4d18fe0e44a44a44a2e43e7bd00405504a4a0e10fe222e41e7bf5fed400d1ef5fedd4a4ad4f5fe444e7cd61e44a0e40e4a0e47eaa,0x70e4aefabcbc5e49e043315fe1e01e17fe1e48e02e4ffe1e01e17fe00ee02e06fe5e1ae43e52e71e4b2e80e17fe770e4b0e78e4b1e17fe9e41e85e22e1be009ee2ade3a05ee21e74e22e1ce41e12e06fe6e11ebc3e64e82e6ae31e72e62210011001a8f0dafe1d9fe1e21e8225e3a5e21144110eca338a8a1efa552e105e42ecad0e67799411d1e14e4b555e14e73e3bd442d03e762e81e617fe17fe2e8a00e60e94e63e81e8a7715fe2e73e3b19bf1aafed2213ad19af11d21a9fe0be23e1de01095fe2e02199f1d4fe4b1a1f2213a96fe3e51efa0e51166100187f4efa0e561186f01a0ffafa119ffadfefad10e3b6efa004e0afffe7e0a01fefefad2694fe8bd1140e4fd117a7a62e40e2cfe88fe7a6e46687fe0e4fd1193e03e4ffe1e01e08fe4e0d3fe7e0a5e01e7a1e01e08fe4e07bfe7a6e43e02e06fe5e1ae0a83fe01acfe11d8fe217afe023e51e4b1e50e08fe0e5a86fe4e4b0e54bd0a0ad2fe2e3b0eca8e4b6e0a03ee34669194f617bf7eca0e00e15e23e1ce014ee2a117d6fe110ee22e100ee0a1e12e06fe7e1660e73e622dd199facfe22d7feabfea8fe3e2100110013e214e4efefada7fe1eca3b3e8a441e60061e51e60eca4bd6620e08fe4493fe3e3b1e508fe4ffe1e01e10e3b2211555e14e73e3b2d63b3bfdfe6603b3b66afe0a72fe166111e0a11e8a2211551e10e7004e0a01092fe8b2e02d1fe2ed,0xeea2211553e10e711775eea2d4eaea1b5f44076fe5aeaea41b4f144111e5a11e7a2211552e10e05e41d7f71b3f4efe4efe0e13fe21b2f9d90d01b1f0e5a0e03cd1b0f1e5a1e11d5f2e8a0e5a6d6605522066d91aff01d4f20e13feb3fe3a9a1aef20d0520201d1f71adf5adbfe20744060fe60fe941bd15fe440e70e1001abf01e5a000e5a1aaf06bd4d0e8a5a661a9f7a4e4111eaa991e5a1e202e201e2d005c1ccf005c0e0d00de1fe00defeddfe2e25c1b3f1aef5c07ee23e0e2fe00ee05a1b2fdbfe5a01ee29e0ab2e0d003e2fadd00e60e50e62e51b9f66a61eca6a6a1efad5661eeb3e00cfe6d61eca5e02002e06fe000e601e60e6a0e6d000cfeaefe666a5e06fe0e9fd4e50cfe00cfe55dcfeda4dada1b1f1abf3eda0cfe0cfe0e0e9f5d5d0ddad2eda6a6ad6d6d6a001eda6e02e0cfe1e0a3e0d5a00e2006a6a00d61e0cfe25a5a6e02002e02fe1e06006a0e0ab0e00cfe46e02fe0e7fd3e50cfe000cfe551b6fea1e0cfe1aafab0cfe220cfe0cfed50cfe0cfedea0cfe1eea5a5a660e0cfe7eea0e2d22d5ad5a1e2d40cfe4d0cfe1e241b0f0cfe1a9f45a03ee2d040d42e25a5a2e10fe6e20e6fdd60e6f66a66a0e6d0cfed60cfe666a6a663e2bd00605500e0afe222e66a6a1e2b6bd600d1e6bd1e6b1e7c1e66a1e6dd6a6ad641e60e6a7eaa0e00e86e22e1be03e52e71efa1e81166770efa771e41e74772e47,0xd0e41a60eea11d3e14e9b553e12e75eead442d03e142e11e40bfe0bfe2e7a1a0e11a1a5e45e11e7a110e07fe13eeaae23e12e88e0101d0f2e021e0f81cffd2219ade5fe7d221e3fe02ae3116611e01d9f0e41cdf7eda9e23e14e77e014ee2a1171d3f110ee24e11e78e5a1e72e02fe3e8444e13e40101ccf1b2e02e2fe2eca7e606e12e62e8a0e24e63e51e8a3e5e4fe66797fe8a6e64007661c9f02e15e64bc1c8f0a22161dcf7e1fe9b1e6f2219ab4fe3e51e0b1e50e40b0b71c6f4e0b0e5471c5f01e5f0b0b198fe1e2f0bd5a5a10eea4e0b2e5a02fe02fedadae0fe7e5a091c3f0bd241c2f1bd1160effd111e8a00e6466b2fe8a6e644dffe0effd111a1e03e1ffe9e02ecc1bff7e5a3e01e8a9e02eccb1fe8a6e61e03e02fe4e01e78e02fe011dbf79efe1e1f221defe023e51e9b3e51eccb0fe4e9b0e59bd5a5aaffe2eea0eda4e9b0e5a2ecc2e5a22dd1dcf1dbf221d7fb3feddfe3e2100110011e210e62fe3e261b9f76fe76fe2d6676fe76fed04ccaefe100100bddcfe1edaea3e7a661e40041e51e40eda9bd4420ecc661b6f3eea2e5cccc1ffe001e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1532 [0x4760215854761dd0215476021084779a60215472960210854086021985476021980854081860208547602190854728601085476009108547621088a5476d2d0215476d2d02108540860a82147760a808546d860215476020bd154762148876e862545e862154618621548876219154887f861545f8621546286215488760921548873962154887496215488762108548876a821548876066d21477186066d215408286066d2154086066d210854086021eed466066d21eed47602127e547602c5e1547abe60215470de602154760210854f8e08600d02147718600d0254728600d0215408600d021549b08600d0208547694d0215476021ee2f466023ed15476021ea47780e6021547bfd6021ea54086021db5476021dbea540818602ea54760219ea547286021ea54086021ea549b0884d602154739602ea547602ea0854761b0214771861b021540861b02154ab082861b0154761b01085476c4d0215476021de2f4660219ed547602da147718602da15408602da154ab0891e60215479fd602da15408602cb1547602cbda1540864d6021547602187e5472860da15476009da15474960da154760da1085470b72f2134776b0212a3476b020a5347cfe02153476b027a53474ee02153470a72f2153476b02172d34702c92f1534709dd213477021e7e34609dd21e7e34702ea2f15347fce02153470210d134775ce0215347,0x60e2d21477621475a660672f2147718602147760211a461860211a471860ac215408602f9154718602f91540818611d2154761ad0215471861ad021540860a6d1546606a15466026a15476bee02154750d602154760572f21547602191477602182d4660210c5476021b6e54728602147718286021540828602191540860212a462860212a472860bc21540860210a5472860210a540828621d2154762ad0215472862ad021540860207d5466027a54660217a5476aee02154740d602154760472f21547600921477186009215408600921915408602172d4660211c54760255e1547396021477183960254760248154763dd02154749602147749286015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1026) (nx := stop_x_6) (dH stop_P 494 3956 [0xd0e0bdda1e4a0e0b0e5d06a666a1e4a00daedace5ae4abe5221e506ee26bd6005a1e6b60e5ad3e4a5a5a1e6b06aaaa3e66eaa22d00d8afe0020bf0209f208f200f5c1fef1fcf5cdde7fe1f7f1f4fb7fe220f3f20f3f20f3f20e0f2f3e20f2f0e20efb2e20207f6a6e6fe0f1f00efadd44640a0a2400d0206f66a40a0a2006fe06fe0bd0e5a0e0b5a5a1e7aea40e0b0e5446a0e5ad61e4044222e0ad1e401ffe1ffe5adeaea4429b9bdd9bdd440e9b0e5d06a666a441f3f1eef1ffe1ffeeaeadd2e9bdeaea0d2eea0f0f6eead442d0440a0a0f0fea4eaea3cd5a63c3c1f9f1f6f4660e3cd2e62b2e5a0060e3c0e60ebb4a4a666e2b6bd400d1e6b60e5a41e0a1e6b04aaaa2e63e0a0bd00e455d440e0b4da02e40eda4a1e4d02e43eda0e49bd1e5d0a41e4ad0e0a0e9b0aea03e0a25e0a3cd5ad0e5a0e3c5e5ad4a41e0a3e2b6bd4dd5a45a5ad4221e46a0e5a0e6b44aaaa0e5a2e44e5a0e00e16e21e12e87e03e52e11e0b4e17440e0b111e61e161e10e6110e68e0b2e6002eda9e063307fe3e01e0bfe668e02e1ffe3e03e0bfe4e1ffe3e03e02fe4e00e17e02fe3e52e11e9b4e10e0bfe0e9b0e13eea3e14e0bfe5e61e15e21e12e77e015ee2a1e9a05ee21e14e22e11e78e61e72e02fe2e80e01fe0e15e44e12e44e35e14e42210011001edf01ecf1b6fe1e20e9a2e122117e21144110eda337a7a1e0b5511001e13e42eda,0xa5a02fe02fed000a05536bdddd0a6a0a0a0e6b0a0aaaaa0e0a258f0e0ad0a0a6a6a9e0afad6a6a0a0a6add0efa6a6adca6a6a0efa0e5d01e6a4a444a00daeca07ee51e6a9e51e6a1e506ee26bdd6a4000a1e6b1e6a40a41e0a0e6b4aaaa04aaaaae0a22d00d24df0024bf0249f248f242fddbafee8fe22237ffb1fcffb233f230f80fe280fe20e80fe0e21e80fe2280fe80fe20e5c2e2fad0e0a0efa661e0a3b60efa0e51e64a0e0ad0e0a066222e5ad1e604ffe4ffe0e3b0ad624b4bdd4b660e4b0e5d0664ffe4ffe3b3b23cf238f44a44a232f22efdd3e4b0d2e3b0f8f3bd6e3bd662d0665a5a0f8f3b63b3bfad00e655236f660efa02e6ca60eca6a0e602e6d63eca0e64bd1e562e5a235f5a5ad5a0e4b03e5a20e5a3b3e5a0d4a422df0dada0f7f2dd66465a5a2600d0d66a44a62002fe02fe1cddd0a41c1c6440e1c47bd6e0a0041e1c0ebb0e40446e7b1cd0ad0e0a0e1c5e0ad0e5a66a6a3e7b6bd6d6d61eaad0a60a0a4a4a0e0a0e6b66aaaa2e0a0e64e0a22dfb225ffbfb221f0f6f20f6f20f6f2fbfb0e2ddfb0e0fbfb21cf00fb5cfb216f0efb00fb4e2fb0e2fb221ef0f5ffafa56a66fafadb9fe0a0a24a6d625ad0a0a06fe06fed004a05530bdf6fe0e0bf6feda004a0e54a4a215f0ef6fe1eda444a4a0bdb9fedf6fe1eda4ad226bdddd5a4a5a5a0e6b5a5aaaaa0e5a21bf0e4ad5a5a4a4a9e5a0bd5a5a0e4ad,0x3f8c277f4272f8c02ee28c8c2eab3e2d27df4dd46e23e0d0d0e0d0eab2e08c00282f276f3edaacacd8c8c0e02e54c99fed4c001eda3e0d00d0d00d0d01e8c3e08c275fabab8c08c0e02e54c8cd0e8c7eea440e1cdd7b0e4cd4cd7b47b7b4c8c4c4c3e7bd7b4c2e7bdd4c0e04c4c0e1c0e4caa4c1e7b660e3cdd2b62b2bd2b0e8cd8c4c0e8c3e2bd2b8c2e2bdd8c0e08c8c0e3c6b6b0e8c1e2b440e6bddaa42eaad00d1e6bdaa6aaaadd8c8cdaa4aaaadd0e4c8c271f4c8c9eaa0a0a0e101fddbb0e4cdbb2e8cd4c8cdbb4c2ebbd004c0550e4c2b4c5ebb4e25c24df26cf5cfb8afe26bffb1e020e02020e00e24e021e3fafa56a6ca00fafa50e3b0a0a220a0b0b54a4da000b0b50eea0a0a220a0a6b26dfd440e0a5a5aaa024aa05ee55a0ad0abe5221e50cee21e5a4e0a21e55a5a0a0a0e53e20e0a3e2a0fefd2002255061e5a660a0a5a5a06fe606fe06fe0606fe06fe3e66e06fe0fdfd200225504660a40a41e0a02fe402fe402fe02fe0402fe02feae0a3e05a62e02e62eca5e00e0a4460e06eca3e00a42e0da05e0a5e00a6642e06eda400d66a44a0a4aaaa020a0e2d5c266f5c5c25ef0fcf20fcf25c5c220fcf0fcf2dd5c0e05c5c259f000e5cfb5c253ffb005c4e25c0e25c2fadf7fe0efaf7feca006a0e56a6a252f0ef7fe1eca666a6afade9fedf7fe1eca6ad2225bfda0faf054a440b0bde9fe5a5a20a4d420ad5,0xa0a0a5a5adbdb106fd00e455dd4a4a4276f106f106f02e41abf2caf425bf22df7a7a4a0e400e40e6a2e45a5a105fd1e5dd0a0a40e4ad4a6a1e4a5bfe275f105f105f0e5bfe2cdf5bfe5bfe1aaf4a4a1e0a5a5ababa6bdd6b6b44d4d1e6b00e6d66fe1e64d1a9f3e42c0f647eaa6bdd5ad0a0a0e6b5a5a0a0ad000a0e6b0e52e5a1e0a9ffe9ffe0a0a3eaa0a0e6b0e0ad3e0a6b6bd20a0a5a5a4aa0e647a2afe2afefbfb2c4f5cfbd00fb2bef005c5c0efba1feda1fe274f5c5cfbfb1ea1fe2fb2fbfb22b5f247fe47fe0e61fed61fe61fe4d4d1e61fe2bdf6e4ad4a4a0e46fe271f46fe46fe1e61fe2e46fed441e4a0e0a103f0a103f0a103f0a103f0a44103f0e4a2b3f0a1ebadd6a6a1e4ad6a4ad26ffdd6a6a4a4a1eba00d0e5d01e6a1e4a00d0e2d020a0a2102fd0a00d05503e6ad6a3e0abb0abb2e6abbbb1e0abbbb0abb0e5a3e0ade02b2f02adf7e02a7f2e02a4f029df7e0292f0bcfe285f27ef274f0aee2d00297f00291fde22a6f0eeb1e2dddd4e2d00ebeb1e02a6f4c5e2296f00ecfe1e228bf4c284f627af6273f4c03ee24c2eeb6e2d27df6dd63e23e00eeb2e04c002a3f029cf0e028ff28afbbfe3eca04fe04fed4c4c0e04e58c99fed8c1eca3e0d00d01e4c3e0ebeb4c04c0e04e52a2f029bf00295f04ceafe4c8cd8c7e3b0e2d00d00dde2ebfe0eab1e2dddd4e2d00d00d1e2abab1e0ebfe8c5e2289f428,0x25c5c25c30ff210cfd76fe28af10cf10cf76fecefedbdb1e566001e6a30ef6a6a10cfd0a0a76fed0a0a6addd1bfed1bfe1e6a00d0e5d01e6a446a6a4040dd287f286fddd6a6a20d02d20dfafedd6a231f0a20a2dbdb1cdd1e5a0e1c6a6a0e0a00d1e1c1e6a1e0a1e6a3edb3e0a3c3cdfb309ffb5c0efb4efed4efe285f4efe1b3f0efb1f4f5cfe5cfed00fb303f00fb13fe0efb0e4efe0e2fbfb2fb2f6f210afd6afe282f10af10af6afe1b1f1eba10afd6a6a6afed0a0a1e544001e4a2f5fd4add19fed19fe6600d0e5d00e60605e4add280f27ffddd20d02d20d1aff4a4add0a20a24a1f2fbaba3cdd1e0a0e3c5a5a0e0a00d1e3c1e5a4e4a3e2b4e0a6b6bd00d9afe002e8f02e5f2e4f2defdd2dcf2dbffbfbdd2d9fedfe0e5cfb2c4f5cfb13fed13fe27ef1e13fe22d2f0e13fe1aef13fea5fe2ccf21fcf225ef230f221fb7fe25fe25fedd499fe4d6644e9fe6b9fe47a7a12fe40040e50e60e4044220e42244d0a44d0e642c3f02d0f12fe6a4a4a44aaddddd4400d0e5d00e60600e40401cfe27bf1cfed1e1cfe2d0e1cfe1adf1cfeccfe0a20a225cf22ff21ff1f0f12fe12fed446bd0666a444a2c2f1cfe2cff4aa108fd00e6552d8f2d5f6a6a6bbfe108f108f02e681fe2cbf621efe6fe8a8a6a0e600e60e4a2e60a0a107fd1e560e6ad6a2d7f2d4f0e6a0a0e6a60feeafe107f107f0e60fe2cef06a6a60fe6cfe5a5,0x95f00da0056a339f0a44a5a5a3b05ee54fb4fbce51c6f2e5fcfe7e5262f0b23bf0bfb440b0e2a0e00e455308f42e51c5f51e4224f47a7afbfb0e033bf4337f43e5335f0e40b4331f444a01c2f8efe8efeda1bfed4465a334fa3fed6004a1ea3fe6d0e4660a466293fa3fea3fe1e39fe22e6b2fe0e6171f0a6626d223f1f8f8a8a4a0e4dadffe39fea3fed6a446333f0bd00e455307f41e54daabab4eda8c8c1e0bd544d4d42e01eda0bd0e5a0e0b5a5a0e0a4e0b1e5a1e0a0e10ef221e0ada5a5a3e0a10ef4a00340bd0adada44be09e4a9e03e6a1e4a7e01e6a0e0a1ebace0ae4ace0d001e4a7e00a66d0e0a1eba04ee06e4a5e0263e0b1fe0e64a4a0a6620a66d335e05a5a0a0a5e01e5a5e4a4e2a4e0a5e0442e02e6a6fe260f6337e00a4460e0220e620a0a28e00e52e5a2e0a1e05a5a0a0a0e00e02fe2e04e0a0e032cf00fb00fbfbedfe35fe35fefb0fb5cfb329ffb3e0292f0e0defe0e0fb2e02fb009b9bfb1f7ffb2326f23310df2d5f056a628ff0e0ca050ad0a46a0a0aead052d4f0ad056a9bfe4612fe0a00ea003bbe59e4ace5b0fe551e4a7e50a9b0a9b0e0a1ebadd40012fe05506d5e4a628df6d206622e64a4a0a6620a0a4a1f5f8a8a9bd44e9b3e5a2e0a0e9b5a5a0e4aeaea3e0aeaea4e0a1c1cd5c322f5c5cfb5c5c62fed62febcfe5c5c62fecffe5c233f54fe54fed005c31cf000e5c13fe5c0e62fe0e,0xb9afe34cffb0e00e2effe0224df345f205ee55c665cce597fe2e5187f7e55c66fa229ffa210ffa0e2a0e00e655321f62e52e6186f265f62a2a5c5c2e034df634af61e5348f0e6fa6344f666a0f4fe94fe0ca19fed6640a347fcafed4006a0ecafe1c1c000a432df61e42a8fcafecafe41c9f1e2cfe22e488fe44264f23ff0a4424d7a7a6a662cfe2cfeca87fecafed0a664346ffad00e655320f61e5eb2e62eca4c4c1efad51e6d6d60e01ecafad0e0a0efa5a5a0e0a4efa1e5a1e0a0e111f221e0acaca4e0a111f6a0036fad0acaca66be09e4a9e03e6a1e4a7e01e6a0e0a1eba07ee01e6a9e01e6a2e0d7e02e5a44d0e39e01e6a5e01e6a3e06a6a1e0243e07bfe445a5a4425a44d335e06a6a0a0a5e01e6a1e0a1e04e2a4e5a5e0662e01c8f01e4227f4334e02afe2afe6642e0220e420a0a28e00e52e5a2e0a1e05a5a0a0a0e00e06fe2e04e5a1e05c0e02ffe2ffe5c05c0e032cf5c2dbf5cfb33fffb1e02a7f2e05c2e025c0e07afe4b4b5ce8fe5c233df23305ee51e6a9e51e6a2e586fe7e52e5a4b5a4b0e2add40012fe05501e6a432bf1e6a42a5f4d204420e46a6a440a4426a23df5a5a7a7a4bd64e4b1e6a4e0a0e4b0e6a3b3b2e5a0e0a3b1e6a1e0a4e0fb309f2d9f2e0e1fe0e092fe0225fe7fe333efe3efedfbfb5c9afe33af5c2e00e2336f028afe332f22d8f0e056a66ca054a44da44a4a4110f052d7f4a42,0xfb2e0fb2eef0fb1e05cfbdfb4e0e3fe0e0fb2e02fb0fbfb211ffb2d2337e27fed0d3e0d6e0d0d3e0d6e0324f30bf2edf2c5f0fee25c251fd5cfb214fdfb0022e02020e00e23e023e34e05c322f2dcf4e01ccf00d4fe266fbafe3336fe36fed5c5c00f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1664 [0x5375c021585375c0210834708a3e02108534085c0a80853471802162d3470219162d3472802162d3470092162d3473902162d3474902162d3470210862d3470a82162d347ace02153473be0215347e8023476e8031d25347c9e8025347e80270d534712de8025347e80213477e8031d21534080270d15347e80270d1534080265d3476180226e15340802f9153488080219138877e8021953470210c5348808f801347618f8015347f801915347f8041d15347c9f8015347f80180d534722df8015347f8021347718f802153408f80219153408f8041d215340802180d5347f802180d53408055d1347618055d15347055d1915347e828025347e82802153408280265d5347280219153880828094e21534080210a53488080092138877e800925347e80092153408009265d53471800921538808f8009153470211c5348808390213488708e839025347183902534880839f80153470213d15347024815388702481534880849021348870849e802534749f80153474928015348808021a1d53470215853887021585348808021083488708c902153470210b53470210b08534089a0215348808021985348808e80208534718020853488080219085348808f801085347280108534880800910853488080a8213488708e80a825347f80a8153470a80853488732d0215347d802153488084b602147760243d14775b6021477,0x28021083470829280215372802198537021082a347020a08534702108349b7089a021534702198539b740d0208534700910834772900910853408009108534d0d081800908534700919085347f0d010853472b0210834708292b021534082b02198534082b021908534082b00910853408021088a34708c2d02108534080210897e53408290218a53408021988a534080219088a534080091088a53408b0d02134770a8213475a080a80834769a0a8085347290a80853470a808534d0d70a8980853473a00853462b0a80853470a8088a53474cd802153408c8d8021347d80213477b9d802153408d800853462cd802153408d8602153408d802156847d801d0215340899d802153408d80215cc3408d80bdd2153408d80f4d21347021b1d346d8021b1d347d83ad02153408d8086d21534085c021913775c009213775c02481]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1026) (nx := stop_x_6) (dH stop_P 857 2664 [0x46394f38bf600664e3cfcfc4e62e2b3cd283f1e2b0e141438af002c5e3c441e2bbb2cd1282f0a39af903cd662c2c5e3cd42e2bd2c2b2b2e2cd0e2c281f5e2bdd1166dddd66dd3e2c11280fd2fefdd00dd605d1d7727ff389f00388f037ff37ef9a37bf378f3a371f36af27ef206bd637af4370f44369f6427df1eaa0e1cfe10eaa337a7a1e6b662e42eaa6bd10e1cfe4e6b0e5d037cf379fd92eaa374f36ffd12eaa380f381f368fdd3eaa6bd0d91ad19367f614799fe1cfe233552d40537df1377f727bf116bd600d5e6b373f36efcbcb27af5eaa0661a1a03e6991e6d376f736dfbbfe060fe2c2cddd06375f7372fcbeafe06bd400d5e6bdd2c2c277f5eaa0441103e41a1a1e4dd1d276f05bfecbcbddd0d1d4cb275f036cf1f0fe736af365f000e4afe274f02fcdbefe00cb5efc66273f5ebb369f4646cb7bfcd362f002c5efc44272f5ebb369f64642c2b441e9c2e115fdd9c49c9cd9cd364f9c3ecb361fcbdcb0e10e46fe271f2e9c46fecbcbfcdcbcbdcb2c270f1ebb0a0acbcb0ebb225501ebb0ecb1ebb0e2c1ebbd1d9d26ff0a05112e05c00eefe2f1f00354f4e01d0f00aafefafa269f24ff335c5c3e0fb2f3fdfb0e00e2d02251fd2005c3e05c0e01e5c2f0f5cfbdfb4e05c2e025c0e0a9fe5c24ef5c2d2332e0fb0030cf2eff00351f2e01cff0e095fe00b0b22cf212f33fbfb1e05c2f3fd5c2e00e2d02214fd2,0xe4377f0040eaa337a7a1e6b3c3c4044222e43cd2c0038af5e3c4429ff5e2b3b9f39fe3cefbbd43caf41cddd29ef7a2e4d43aaf3a1f40e0444e1c0e54fcfc4e47e03bcf065fe1e23b6f39ef378ff0fe29df28e065fe65fe6e31389f3c9f13e03bbf3b5f376f29cf661052c442c42c2c1053b4f375f42c42c29bf37af1142c1442b0ebb29af4463cd10015e3c4439fe3b9f0e2b0e616466299f7e2bbbbb44298f14402ee03c8f2e301ee3a09ee05e81e0774e33e52e73e0d0e80e01e84e33e58e7ae03c2f00297f33e03c2f4e38e53c4f0ddcb6d63c4f39df373f296f05cb66cb44776cb10e00e53e11e0114e3554e13e0d7372f295f53c3f2c100294f00e560012c61d39febc293f3e33bef01003bcf01e65fe371f065fe065fe4afe4afe3e0292f5e9b003c2f3e0d4e34e5291f7eeaddcb6d639ff36ef05cb66cbecfe370f994cb100d4e10e03e14e3554e17e013bbf36df28ff5dcb00d00d0444e32e5d2c3b8f2c00ebfe36e02c2c00370fd1e0400161d928df113b7f4afe4afe3b6f3abcfe3b3f0013a3f01cd28bf1e7b3a2f00cb5e1c661e7b0e7696cbbb3b5f728af3b2f105a1cddd289f7a1e46643aaf3a1f400444e1cfcfc4e42e7b1cddcb44cbcb9e1c1ecbdcbcbd42e7b288f5e7bdd11d0ecb0e5adddd44dcbcb11287fd317fdd00ddd1405d77286f3a0f9a39ef65fe65fe285f39cf00738cf03cd39dfd284f8a1e64,0x18f02023e7f21e1d112e9c0e12e9c1b0e13e6f0e1d441e10e9c1e03e80e00e14efa3e02e71e07e14e4b3e04e79e03e10e00e74e0b004e13e03e73e14e9b004e17e02e17117b7b1e10e7b4e1aa11e7b770e10e72b2b1e74e3c6b6b0e71e2b0efe0efe10014e6b2e82e173e6f173eaa1e1d12e70ebb3e10e73ebb7e14e01e7a5e14e47e84e02e8a2e0774e2b0eee32b2f2ce03dcf6e33e5f3e4f3e1f3dff1e0fcdbefe00cb5efc662b1f5ebb3e3f3e2f63e0f63e0f7b6bd3c7f3c1f2b0f1eaa37af6dd0e637df0060eaa338a8a1e6b1c1c6066222e61cdcb003a2f5e1c662aff5e7b3daf2cfe3e0fbbd63def63cd3c6f3c0f2aef8a2e6d6394f38bf60e0664e3c0e56fcfc4e67e03dcf04afe1e23b7f3a0f37ef36cf2adf28e04afe4afe8e37389f3ddf71e066cb0ebb2acf6641cd2cfe3daf10019e1cbbbb462e42abf5e7bcb0ebb662aaf9668e09a04ee33bef2e31e9a05ee01002a9f00e52cfe01fe4007cb473bdf2a8f3e33dcf04afe0e04afe04afe1e03c8f074afe37bf65fe65fe1e02a7f5e4b00d00664e32e53c4f0cbd3d9fcb002a6f36e0cbcb1e037afd004007d1a472a5f770eee32a4f2ce03bcf6e33d5f3d4f3cff3cdf6e03d7f002a3f3eca3bbf03d3f3ccf03d7f4e37e5442cd4003d7f3e0d4e34e52a2f7e3b3d2f3cbf2c4d4fcd362f002c5efc442a1f5ebb3d1f3d0f43cef43cef2b6bddd2a0f1eaa370f4dd0,0x4d0e4cbfecbfeddcbfe1441120f120f40ff40ef0e07fe42af07fe2c3f120f418f415f449c0a0a9c0ecbfe0e11e07fe404f07fed0a0a9c9c4407fe1e7a2ef9fed1e410e7ad4bc402fbc4bc5e411d2e141e11e11df1b0e1d0e107fe140df1e1429f1401f1e19112c2f11df8ffe8ffe149c17ad7addd1bdd1bd7a7a1b4d4d2e7ad41b3e8f4366f42c1fd4d7a41b4d2e4dddd401fdd7a7ad1bdd1e1b4dd411bfdd411bf4408f0bfe40bfe49c9c11af11af7a449c1e40bfe0bfe19c42e9c19c41440e0bfe0e9cf8fed1d411e7a1ef8fed4f8fe0e4406fccd4cc4cc2c0f7a6e4413f12250a12e7412f172bff3fdf112331e12e70228e13a2e12e7411f172bef3fcf2e1b2331e12e70220410f122512321dba11d1d11dbaba11dd402fd1dbabad1dd11400f361f12bdf3fefba3fbfba3faf13f9f3f7f1dddd0e93f6fbaba13f5f113f3f11dd1dd13f0f13eef1d2bcf0511dbacbdba2332255220a0a2dd1edb5ebaddbbaba4a3eba003f4f0e53f2f01edb0eba66220d4a055229cfe9cfe0d2bbf0511dba2020d2baf02200511d1223f1f312e7d16e82b9fd1e12331e12e7511022009ee2ade3a05ee50e12e7d172b8fd11d2a2a102e12e7513edf1d2b7fdba05112dbefe1362f92b6f2d04e12e74e04b4b1e04e11e00e4b5e16e09b9b1e0114e72e01e1319fd0e1011d11b4e11a1a1e7cb11e7300fd0e1011d18b2e1991e10e2c1077111,0x10e3a8b0109a9a463f15fe1e41e5660e00e15fe0e406e84e4465f1e102e10e46c6c15544d13e7a552e84e10e3a4e4dd4410e7a1e7993e10ebc2e4100700e71711ee6c4e84e40e743e83e40e1a0e6991e71112bf12bf1e0462f3e145ff11771afe1e145cf113a3a0e1371fedfe12bf00d10460f407fe19412af0745efdbc128f128f129f2e1d5e1459f1136df2d5f128f001e19900993e1d2e1d3e115fe2e107fe1199112d4f127f00dd11ddd07fe992d3fd451f447f114e9457f455f419f126f13fe20d418fd0e64420e1cfe0d2dd4244001cfe1cfed0bfe125f0d0bfe124f0450f44ff44df44cf0abfeb3fe417f2d2f213fed0e64416f2d1f200e1cfe07fe07fe614d6bd440041e71e1d415f2d0f1cfe64d2d0d5fe1d1f2cff0dd5acc2cef0a0addcc2cdf11d112e843ef188441fbdfed3e12331e12e80220123fd1d743dfd001d02c5f020e1b4e5dfe11dd11438f437f435f433f11e5dfed2e3a411f6e3a42df3a3a1a4fed11a4fe36af12c4f1e5dfea4fe419fa4fe417fa4fe1e3a0e143e1411e411d7a7ababa0e7a1b0e1d11e4d1146fe0e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1661 [0xcc3408d8d02158534080215827d53408790215853408c802134fd618021534fd793d021347793d0210834708f3d0210834708021083470cd0802157d347702157d08347084b020834774b0210834708021083477fd080243d0834775b010834775b0210834708021083476fd080e2d1083477e9d0210834708021083475a084c9a021534089a02134779a6021534089a021568479a02190d5479a021578e47021d3d3469a021d3d3470210a53479a020a534702f9153479a0f9153479a5dd2153479ac0d2153479a021083470802190d0854702108d3d347c0d21085347290213762902108377290210834708299a021537299a0215340829027a08534082906a1085340840d021534750d02153470210834d0d708021983760219834770213c346021983c3470219867d5340802198083770219808347089a021985370219853d0d702198534d0d08021083c34702198083c34082902198534081802083477291802085372918020853408180298085371802081a34718027a5347180ac085347180f908534718021083470829180215371802198537021081a3470f910853470210834ab7080219853ab750d0108534702190834772902190853408021908534d0d08e0d0208534728010834772928010853729280108534082801980853718280085347280190853472801082a3472806a15347280bc0853472800a085347,0x40d390253474c024815374c0248153408024815b8d37c80248136c802481347024813477b902481534089cd024815340874d02481347021c1d34602481c1d347280248153702481539b771d02481534082c024815340860248153408024815684701d0248153408990248153408024815cc340849d02481534080248f6d1534086c0248153408c802135fd628021535fd7490213477fd08495b013477490213475a0802163d3477490211a347490f9153474902134ab7084950d01534749280134774928012a3474928021d1534082806d0153474c021585374c0215853408021585b8d37c80215836c802158347021583477b902158534084cd021585340854d02158347021d1d34602158d1d34718021585370215853ab7a902158534082c021585340860215853408021585684701d0215853408990215853408021585]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1026) (nx := stop_x_6) (dH stop_P 1126 2308 [0x2e4f11fe202014ee2a117ec105ee51ecec1e1d2a2a104e14e72e1fd1548df1d2d0d1d72dff0e1dd11e11fe6cd48fe48fe47bf3e84e17433f172def11fe455f20fe44cf20fe147bf481f6c01e74e13e4d1100e12e4d4d4dd47cf661e4ddd05770e16c6c1551d2a2ad1554e84e17432f172ddfd454f544bf5ec1d6b50e71e1d405770e144712e8478f773e12dcf134f0053fe1e83a3a003a3a1e707fe07fe5e677460fd6d133fd07469f460f15fe15fe11a472f1e8671e19e60e761e81e11e61e851e6477f1e71e04e82e6774e33e51e72e677661e16672e8a8b0e8d82e6772e67760e71e672e6977010e9a1b0103a3a474f07fe1e63e54412e0606e14e6476f1e100e12e76c6c15566d13e8a554e81e1660e9a3e6dd4410e7a1e71e101e4992e41001017be10e60e143e13e60e90e4991e188132f132f1e0473f770efe1e8470f2e845ff770e13a3a0e737bf2dbf132f00d706468f15fe15fe11a131f0d145efbcdd77dd467f15fe1a1a2dafd452f449f994e1a2e146af113e82d9f130f0052fe1e19a9a009a9a1e115fe15fe5e411468fd4d12ffd01469f468f07fe07fe19461f1e1411e79e40e1d1e12d8f12ef001e11a1a4e1991e1991112cf12cf12df2e1d5e1d11372f2d7f12cf001e11a1a001a1a4e141e11e71e41e151e4466f1e13e02e12e4114e3553e14e411441e74412e7a1b0e1d12e4112e41140e11e412e41a11,0xa1e101010e3a0109a9ad8b10080800e818111e049bf112e82e1d111e3a2eef13bf001008811020213afd00dd00491fd9add3ad43df2edf2023355212fe119afe4acfec11ec112210e30e10e70010e2117a16742332255220a0a2dd0e7a412fe4d7a7a220e7a0040e50e60e4044220e411441120e14aaf0e137a7a4a9f114a8f444a7f44220e411441127a7a3112a2a1e10e44a6f449cfe9cfe0e414ee2a1166105ee51144487f11d7a7a2a2a0e7a00e10e450e44a5f0e411ee03fe114411d3e7abcbc2e44a4f4411ee05fe114411d5e8a01e44a3f44114411d0e7ad0e7a011551e10e424411441127a7a9cfe9cfe7a7a220e1d0e1d11d44044498f11ecec4a2f11fe0463f474f13fe4a1f6bd1497f415e6b1e7111e443cf14e40e6c5544487f13e7a552e8111e443bf14e46bd1496f414e6b2e8111e4439f14e407ee350fe21fe48fe21fe1bee0d00d1e137fdd21fe21fedd0e50fe21fe438f50fe21fe2e8f137f457f044df01eec47bf473f495f462f494f498f047bf478f473f46af462f437f773a3a9a2e40e5662e47614485f4ddd711d3355d61480fd0e646cf15fe779493fd4447af407fe11ad16e82e6ae31e72e66e12e44e35e14e448fe10481f71435f1e11fe6cd10e11fe2e10e11fe1e12e80e11fe1e7117ec1120fed12e5f2e11fe120fe48ef1120fe1d4f1720fe18ff7111e11fe6c1e10e11fe5e17e720fe37ff1,0xe04e3f11306fd4e50e7d3e1d77334ddf4dcfbaba4d7fba1e11e8a77398fd14e0f4dff050aba0e18b2e13eba3e11e74d6fba1d4def0ffe0ffe14daf0ffe0ffe2e1be8b305f4d5f0ffe4d3f0ffe4cef14c9f4c7f114c4f1d6f17e8b3a03ee8b1d0ffe0e12335e19e74d9f38df1304f4d2f2022e13a5e10e8bd12e8b2333e17e738cf303f4d1f202018b8b50e0ffe2321d1224dbf0ebad0e12333e17e7396f302f4d0f20208b1e153e10bee2ade3a05ee5d18b3e1d2a2a104e17e7395f301f4cff154c6f7e12e68a8a8b2e1990e1773e64e13e8a773e6d22a0e611232d052fff2cdba2cddd233225390fba02398f1120a77dbabadd0ffed0ffe5eba00d0e5d066baba40605eba3eaf38ffba4a2020d0538ef021d4a109cfe08b8b512fdf1ddba2020d18b02200512fcfd0512fbf112c2cdba2d2c2c2d0d138af772faf11d05602f9f1ddba104ffe0ae3ae8b1fee0111e0771e31e6770e611d114b2f2f3fd11ec112e6c2210e30e10e80010e2114bdf14a0f11ececd11fe04b6f4b9f13fedd0048af4baf4b7f440fa2fe883a3a9a48fe104bbf0489f8143ff2e14eec2333e14e82f2fd20201d49ff0eec00e81e18813ef88d880049ef882e1884b0f2f1f13ef001e83a3a003a3a1e801010e9a0103a3ad1b1001010180e1881e049df3e8d82e10e80e9a2f0f13df001113cf11d110049cf112e8114aef2eff13cf001e19a9a009a9,0x77441e50e43e01fe733508f507fdbdb502fdb3e11e7a3affd150bf50af055adb0e11b4e13edb3e711501fdb1d1e1b509f0dfe0dfe2e1505f0dfe0dfe72e1b2e731ef500f0dfe4fef0dfe4f9f0e1b114f4f4f2f774eff191f79e1b9abe1b1d0dfe4e12331e11e70e12e7504f3a4f131df4fdf2024e19a3e10e1bd14e1b2331e10e7112e73a3f31cf4fcf202011b1b50e0dfe2321d122506f0edbd2e12331e10e7112e73acf31bf4fbf20201b3e151e117ee2a1e9a05ee5d11b5e1d2a2a102e10e7112e73abf31af4faf154f1f5e14e47a7a1b6e10e1a2e47a7a0e12e71e7a5e4d22a0e411232d05318fcbddbcbddd2332253a7fdb023aff11d120a2dbdbdd0dfed0dfe7edb00d0e5d01edb441edb40403ecf3a6fdb6a2020d053a5f021d6a109cfe01b1b51316f1dddb2020d11b0220051315fd051314f11cbcbddb2dcbcb3a2f12d0d77313f11d0540312f1dddb101ffe005ee31e1b21ee01e4110e32e12e41b0e10011011142f114eaf30cf142f8e1800e8141fd9ad7d30bfd0074e7f00e8bd4e12333e17e8d30afd20201e79a9a1e60e71e8a1e866772e61e71e611e8a770e670e10011011665e11e41611309f140f8b8e1700e711308f13ff7e10e40e744307f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1598 [0x1347280211a3472802182d347180212a347021912a3475be0212a34702fa2f12a3470bc212a3479a0212a3479a0bc253472802190d54728021d3d347280f91534728c0d2153470210a347718020a534702190a53470210a2a347acd0212a347acd020a5347280215e2f34728010c534771e0212a347280214e2f34728021d2134708021d212a347021dbc2153408021d210a53408a2d0219137728bcd015347c80207d3460207d347660207d53470207d56846c8027a346027a34766be027a53470206e7a53472807a53466027a5347027a568463ee027a5347027a17e5347c80217a3470217a347702197a5347a9027a5347023b7a534728017a534760217a534080217a56847c840d02134740d021347740d71d0215340840d60215340840d02156847024b2f1534731e021534740d280153470210a5349b08009211a347009f915347b2d009213770096a1534702392f1534732e021534700921913770092182d34700910c534740d00915347bcd0153461802172d3470219172d347a902172d347023b172d347602172d34702172d68464c0211c53408c80211c3470211c3477b90211c5340818021c534702191c534760211c534080211c568470211c5cc34084b39023477390213476fd08390213475a080223d1347718390234771839021a3471839011d2534081816d025347390212a34739020a534739021349b708,0x18c0d21534702f91347702f911a3475cd0211a3475cd0f915347180210e2f34750e0211a34718021ed2f34718011d2134708011d211a347011dac2153408011d2f9153408186cd025347c80a6d13460a6d1347660a6d153470a6d156846c806a134606a134761806a5346dce06a15347074e6a15347606a1534706a156846cde06a1534706ab5e15347c8026a1347026a1347718026a534771d06a153470fdd6a153476026a153408026a15684702f91534ab08c850d02134750d0213477a950d0215340850d60215340850d021568471850d0253476cd02534650d0219534771d02182d3470fdd2182d347602182d34702182d68464c0210c53408c80210c3470210c3477b90210c5340860210c534080210c568470210c5cc340828020ed]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1026) (nx := stop_x_6) (dH stop_P 1294 2010 [0x31e8a3361e30e8a1e37eba2e65e3664e32eba525f307fe8a8a0be3ae08e12332633d2e8a0a6620a6607fe0eee37eba8e05e71e0777e32e701ee09e81e0ae32e71e0440a0a28a8a01fe623320220a0a29e348a8a0e0be30a442e606ee37e75e033d9e83e000ee33e7ae04e14e00e70e01fe77114e2a2e73e11e2a6c11554e19e5d8e1d2e10e73bdf32dfd077d3e10c7f1130e15e00e32e151ff21fe112e0d4e10e03e14e3554e17e08e3ce1ce033d9e13e04e36e1ae00baf119b4e145ff12e70c6f114b4e1ec1e732cf147f009b9b004b4b3e73e11e2a1b11554e17e55e12e70e132bfd0e0ae18e00e70005ee305ee08e3117d11e03e13e80e50e11e2a1b113e52e71e57e11e2a8b113e54e75e51e2a0e9b1e2a0e11e2a2eba2e9b0e15e2a2e12eba4e9b6e59b9b0a0a9b1e0a3e2a2e59b0a0a6e5119b0a13e0a0bee2adeba2e2abe50e1661161e12330e15e8b32af51af20208ee1ec112334e15e3a329f519f2020118a8a16626e11e62e100e1991e78e12e79bfe518f0023320e8a16620a0a9ddd0e8a0012fe2e8a5506d6eba2e6022066327f1e1146f11516feefe146f2e81002e80e18b0e800880145fd1dd3a324fd001512f00e1bd6e12331e10e8112e8d323fd202011322f144f2e81001b2e82e1321f143f1e11e62e80e166320f0e050ef1131ffd4e50e1d3e7d4e12e40e11e7a3e14e41e11e417a7a112e4711700770,0xe72e5ae11e2a6c113e56e7ae52e10e55e2a1e12e81e50e17e2a1e12e83e51e1d0e121fe0e1466f141e10b331e11e810e51133bfd198fe100b01144465f11537f7a7a2a2a0e7a1b0e10e450e4535f0e44e11e40e7536f5e7a52bf1e1534f446e81e40e71e0bd13e7ad0e14a9f15e41e53e12e52e7a011553e14e46e81e4777a7a4e103e46e81e40e75e0bd0e1d0e14a4f15e47e12332e1d1e17011463f33afd20211b4fe6e11e6112e8abcbc3e70e6d6e1d1e13e73c3f339fd011d3e10b334e1d3e170144337fd100b111e2f2e70e412e7a6c0e14e4114412e7ad12e41e53e12e52e7a011553e14e46e81e42e700e41a1a1e11e72e52e7a02e12e46e81e40e74e0b553e14e400336f09b9b01100441e51e0b0e51140b16e5335f1e0b0e18e48efe8efe0e39fe334f18efe8efe22660e439fe333f0e1000bdf880e34e83e03e3526f50fe1e74e01e71e100e74e3554e17e07e1bbe8b1cee008ee3de3a11ee01e6a1e0a3e31e06a6a0a0a7e01e6a3e0a0dee3deba2e3be0ae3ae8b2fee0526f9e3ae3a05ee0331e8a3361e30e8a1e32eba2e63364e3664e32eba528f3527f8a8a005ee305ee0993e32e5d1d1be0633d02e0a3e31e08a8a0a0a7e00a66527f3e0a0cee300eeba2e301ee02e62e0633d3e01e0bfe663e01e8a4e02ecc330f8a6e602ee36e8b14ee050fe50fe9e3526f050fe6e36e3a9e0d0e80e01e84e33e58e75e03,0x348f2efa2e61e766f4fe6770e2cfe347ff4fe7022cfe2440e6346f0e71e01e11e800e14e3554e87e07e1bbe8b1cee008ee3de3a11ee01e6a1e0a3e31e06a6a0a0a7e01e6a3e0a0dee3deba2e3be005ee31e1b1cee012ee351ff2e31e9a05ee005ee305ee01a1a3e32e5d1d11e02e31e41e30e7a1e30edb4e41e344e3441e33edb541f3540f7a7a9e02e6a433d3e31e06a6a7a7a7e02e5a44540f1bee31edb2e301ee02e42e0433d1e01e17fe1e45e01e7a1e00e08fe0e5a343f7a6e47e31e1b5e31e1b1aee021fe21fe1e31e9a5e051ff021fe1e31e9a9e0be3ae08e72e31e41e30e7a1e32edb7e47e3441e33edb53ff315fe7a7a02332433d2e7a0a4425a4415fe01ee31edb9e34edb6e00ebc773e1001e11e0115e32e103ee09e11e08e32e13e06120a27a7abc423320220a0a29e367a7a0e08e3fcfc664e400ee06e105ee305ee08e3881d12e0ae12e04e81e01e2a0e4b1e2a0e71e2a2edb2e4b0e75e2a2e82edb4e4b7e50e6a4b4b2a2a4b3e2a1e50e5a4b7e52e5a4b5a0e4b17ee2a1edb2e2abe50e7447741e723320e1b4e1340f53cf20208ee8ec7723320e9a4e81e133ff53bf2020887a7a344223320e7a74421ad5a5add0e7a0012fe2e7a5501edb451df2edb2e402204433ef5e83e133cfd00e79b332e14e09b9b01e53e10e50e71e2a8b11554e19e53e10e50e71e2a1b11554e13e51e13e80e50e11e2a1b113e52,0x6e11e60e15efad2e1d0e74a3f43e67e823321002e1d77474f1134cfd2027796fe3e7fa331e811550e1d0e81e634afd70fa77adfe2e10e612e8a6c0e1772e6116614e8ad70e61e13e82e52e8a0113e51e72e61e12e52e8a1e01e70e66e11e60e14efa3e51e72e600effe04b4b01100661e51efa7e5fafa6fa0e7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 326 [0x233d134774b0f3e21347080192f134760b4e1347602b4e134771de0213477021bed347702173d34775b004e2134708025b2f34760246e347602146e3477bbe0213477021ced34774be9d0213475be9d021347eb023476eb0213477026b2f34764b021345a7fb013476fb02134770292f134765b021345a7180215ed347cce0211a3470d82f211a3470ac211a3479a0211a3479a0ac153471802190d54718021d3d347]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1026) (nx := stop_x_6) (dH stop_P 1355 477 [0x88d6e823321002e1d884b9f0e8557f360fd202881a3f1001135ff001106ee3de3a05ee016ee31e9a05ee001ee31e9a9e31e9ace08e13e08e32e13e04e800e8ec8823320e9a6e135dfd202011d6e12332e1d1e170114b6f1550f35bfd10211b5fe1008835af001106ee3de3a05ee00dee3ae3a05ee00eee36e3aae08e83e0ae32e81e04e100e1ec112332e15e3a358fd20201e86e02e12e00e801e11e01e16e0881e0b2e10e01e11e00eee3356f9e29e3dddd1e0be3517f4ecf4b1f444f355f5e2be374b4fd7ce09a08ee31e9a05ee02e39a9a011e0516f4b0f1e0354f4efad1e04b2fd000eee3353f9e29e3dddd1e0be3515f4ebf4aff443f352f5e29e314b4fd13e006ee301ee3a05ee04e33a3a07004eaf4aef1e0351f4e0bd004b2fd1e03e13e834efd00e14b3312e02e704b4b00e52e80e55e2a4e13e50e17e2a4e15e57750fe0e7d2e8477f62e7fa331e81170e51e734dfd719ff70fa01166476f1154cf8a8a2a2a0e8a8b0e10e750e654af0e64e11e60e154bf5e8a544f1e7549f666e11e60e11efad15e8ad0e74a8f43e61e13e82e52e8a0113e51e72e6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 782 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1598 [0x8021085349b0800910853472b0210853408021088a534080a82134770a8085346d80215347021534903f75c0213477185c021534085c0219153408285c021534085c0092153408395c02153408495c021534085c02108534085c0a8215340802162d3460218c2f5347020a2f15347021348877e8025346e802153470265d5346180215348808021915348808f8015346f80215347055d153462802153488080092153488083902153488084902153488080210853488080a82153488086021476186021547b2d6021547602154ab7602191547286021547a2d60215476021549b760092154739602154749602154760210854760a821547621548866066d21547602154f8e7600d0215476021ea54761b021547602da15476b0213477286b02153408a2d6b021534086b0215349b086b009215340809dd215347021534803f70210d1534702159347714d021534702117d534718021595340802159534ab08280215953408a2d0215953408021595349b080092159534084a021534749021595340802159085340862159546ec021347718ec02153408b2dec02153408ec021534ab08ec02191534080add215347021534703f702152d5347027813477180278153408b2d027815340802781534ab0802781915340804d021534702e6d15347d90215347280278153408027815349b0839027815340802781085340862781546,0xacd280215340871e280215340828021d2153408a2d0213477a2d1802153408a2d0219153408a2d280153470207d5346027a53460217a5347021349b7740d021534740d0215349b08023b2f15349b08180215349b08021915349b0828015349b7280215349b08009213477180092153408b2d009215340800921534ab0800921915340800915349b702172d3460211c53473902134771839025347392802153408390215349b080248153470215345fd749021347749180215340849021534ab0849280153470215853470215344fd70210834779a02153479a0210853408290215347290210853408021534d0d702108534d0d08021985347021980853408180208534718021085340802108534ab080219085347280108534728021085340]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 782) (nx := stop_x_7) (dH stop_P 356 7118 [0x3fe55fed55fed0e0d82fed3ecafefe82fe199d4d4d91eeb0e008fe3e01e054f1e00e08fe0e73fecdfe054f0e00e15fe2e027a7a1e00e08fed82fe1e0221e09900d45e01e8bfe4e0eb0e008fe2023e0d082fe1e01e8bfe0e0115b5b1a40093e0fbfe8bfe0e00ebc0e0050fd08fe0008fe55eb08fe0e3b0e208fe08fed55fe1e08fe10012e3b5efe5efe11d4fe08fe3b4e08fed08fe82fe208fe21e08fefcfe494900fafe04ef6e04fe208fe04fe04fe0e70e04fe0bee388feae393fe82fe171f82fe3e2a5fe16ee21a0e0d0e090e00c8e06e2d2e22e108ee2d2d0e21a9dfefefe9dfed9dfe1a9dfe87fe77d2fe774e21182fea6fe9dfe1e015eeac4e2d3e2d5b08fe5bd08fe7e2d3fe82fe17bf82fe5e2fdfe08fe0afe91fe5b08fe1e2ccfe05ee2dd05b0dd5b02ee208fe08febe0afe04dfd4d044d9dfe3e7a5efe5efe11d49dfe90e455940e081fe7a4e40e91e7a0e244d55fe4408fe4d43eab5e00eab220e4991e7a3e0d0008fe2443e00c442e0d02e7a1e04d401fe0e40e94490021e00c006cfe7a6e404bfdd08fe4d49dfe1e7a04bf04bf41b1bd08fe441a1a4949492e471fe7a6e4d001e7a2255fe55fe0e8b3e10fe2441a1e40e10fe220e4c1fed400d1e7a1ec1fedd994d4d1e7ac1fec1fe41b1b444e7c0e4d5b441a1a4490e40e90e466fe7a0e7c241e7c5e40e2d22dddd2e2d8e2d1e2d4ad4a1e2d4ad4a0c0c08ee2,0x73fed73fe5e2d4cc4dcc7e2497fecc1c2f4cc1e21b9f05ee2dd040dd4de2cccc3e10fe8e205ffd7d5b71e8a05ff05ff5b81a5b1a0e5bdccd5bcc5b5b95b91a1a5b5baefe8a6e6d001e8a2255fe55fe23e0afe25b5b01e5b1a1a0e0afe220e6c3fed5b00d1e8a1ec3fe5bd5bd1e8ac3fec3fe5b8b8b5b5b4e7c0e5b1a1e5bdd1a1ad5b45b5b95b95b5b0e1adcfe8a0e7c25b1e7c5e60e2d0e2d7e2d6ad6a0e21e27fedddd1e2d2e26add6a11ee28800880071e2de3a02eedc3e2d20e00e21adf20e08e29a0e21a8f1e3a2e20e717fe3e83eeb2e71eca2e81a1a771a3f5b770eeb0e70eca220e8d880e090e7d0e70eeb5ecadafe77d770eca0e017fe3e015fe2e005bf3315fe1e01e17fe0e015fe002c2fec2fe1e00e81e15fed43e0221e0d43e01ec2fe3e0770e017fe1ebc5e0bcbcd042e01ebc1e0c2fe33bc0e0115b5b1a0e0bc2e717fe1e80e3b220e8d55fe0e17fe4e77e04fe2e71e3b2e81e17fe1a2f17fe3b0e1a1e3bd73b3b0e70e3b4e2d2e22e15e201ee900ee2d2d0e21a1dafe4d11a43e913eeab10ee3d2e01aae309ee916ee2d3e2d40d04ddde2d5b17fe5bd17fe7e20cee91aee2d00dadfe00d7fe3e21e0d0e21e0d6fe8e2a9fe0e29a2d003a94fe003a1e2a8fe3a92fe3a8e0cffede23edc83fed008fe008fe83fe83feca0011eca0e83fe1195fe5bcaca1a1acaa7fed0fe00cefe6eca0eeb08fe08fe1eca0e8,0xfe3e09449001fe2e10bfe3e10eea220e1d3e10e0bfe0eac5eea1e11eea4e11e0bfe1f5f0bfe10e91eead13eea4e2d3e2ae1a2e85e21e1a00ee2d2d0e25e1a97e7fe7d79711ee210ee305ee1ad2e09ae31e1a16ee2d3e29e1ad40d04ddde25e1ad40bfe4d0bfe7e23e1a1fee21e0d0e21e0e6fe6e2d009ab6fe009a1e20e0d00d98fe001d9f1e21d6f2e23a29a1cdf1c8f9a5e2b2fe9e27edcde31eaf08ee373fe1ccf1c6f73fe3e2dffe16ee21a0e00c0e090e0d8e06e2d06ee2d2d0e289fe111e6f114e22e00e04fe2e75e2e3fe797d791171c5f711ee2068fd5bd05b5bd73eca5efe5efe000e5b2e51d5f5b5b71a5b1bff5eca0e1a1e8a0e25b5bd55fe5b5b3eeb5e0cc5bd5b0eeb2eca001e8a3e025b5b3e00c5b5b2e0d02e8a1e00e5b0e1a0e5bd00cc1d4f5b5bbc5b1a21e00c00b1fe8a6e69efed70071eda0e9efe1e0cc0cc551d3fda4dada9da9e2fee0fedefe4eda2eabcccc1eda0e9efe55fed55fed2d73fed3edae3fe73fe41a1ad5bd5bd1a001eab3e01e065f4e04eccb0fe065f0e00e07fe2e028a8a2e0d73fe1e0221e01a1a00d5b0ecc4e01e8cfe3e02023e0d073fe1e01e8cfe1e05b001a0e0ab0e0cc49491e0affe8cfe0e00e01fe0e0062fd70072eea5efe5efe0e0cc00cc55b3feea4ecc1c3fabcc0e060f0e2ccccd55feccccd73fe1ecc221ecc1a5b5b0eccddfe060f0eac0e16eac2ccacac4e2d3e2d,0x4a0e1dfee8fe1dfe1dfe3e2afe3e6a1e4a5e1dfe24a0e1dfe5a5a073f5a073f1e2afe1e6a3e4a24ad4a4a1edb0c0c7e2d22d2d3e2d00d1e2d2d3e2d00d1e2dddd0aee2d22d005a1e2d000a1e25a0ad5a6e2d2d0e26a5a229f5ad5a6a5a4a0a213f5ad0a4a5a0e59fe7e21e59fe221e59fe223e59fe7e20000ee202e200ee0d2e06a6e0d2e04a6e05a0ad5a220c00e25e0229e0221e0220e020007ee2d22d6e6ad0ad0a1e20e6ad6a6a74fe74fe5e22e74fe0e22e74fe1e2d0e6a00e6a3e2d24e6a4a0e6ad0e6a0c0c6a02ee26a6a7e26a2e2d22d60d06dd5e2d66a6d6a4e2d0ad0a1e2d0a4a620ef64a0ad6a6d66a45fe45fe5e23e45fe1e24e45fe0e22e45fe9e21e6ade2d22d5ad5a1e2d9e4ad4a4a9ffe9ffe5e21e9ffe1e20e4a3e2d0e4a00e4a3e2d21e4a6a0e4ad3e4a0c0c4a06ee24a4a3e24a2e2d22d5ad5a1e2d40d04dd5e26a4d5ad46a5ad44a4d4a1e24d4ad44a0e2f1fef1fe5e21ef1fe1e21e06cf7e206cf01ee21e4a03ee28e9a1100110011e21e9acedc7e2d20e00e2200f20e05e23e9a3a0e21fbf3e20e10bfe3e10eab2eda0e11eda4e199111f6f40eda0e10eda220e1d111b1b0e1d0e1000eab5edae7fe11d110eda0e00bfe3e007fe2e006bf3307fe3e00e0bfecccc07fe002c4fec4fe2e01e07fed60e0bfe2e0221e0d63e01ec4fe3e00e01fe0e10e00bfe5e001fe01fed062e01e01fe1e0c4fe3301,0xfe230fda223fda21bf4a48afe44a0e28fe0e4a0e35fe055d55fed5006ad259f4dd6a40e03eab22d0eabdada213f4dddadace0be4ace0b0fe001e4a7e00a07cf0a07cf0e4a0eba9e0d6a1e0dd4e4a0c2e022e020e0d03ee0d2e06a7e0ab3e04a2e044a44a000c0e0203ee0affe2e06cfe00d2e026e022ff07bf222f07bf4a444a0e30e3efed00d00d1e3efe4a4a0e04a4a1e3efe2e4a252f4a4aab4a4a3e3efed55fe1e4a6a0e4ad3e4a0eac242f001e3efe2eacddfe3eac4a4a6eac24a0eac0a0a00ea05500aea0aea0e4ab8fe1e4aeaead4a4a1eba0e4dfed4dfe4dfed6e6a44a44a1e4dfe6a4a2e6a0e10fe241f10fe10fe3e4dfe1e6a2e10fe71fe45a5a079f5a079f1e4dfe0e6ab9fe0e5a444a0e67fed0e6a00e6a20e6a55fe3e6a7c6a6a3e10fe221e6a20e6ad0e6a0e5afed5afe5afe66a66a1e5afed6e4a6a3e4a0e0afebafe0afe0afe1e5afe2e0afeaefe661e4a0e0a077f0a077f1e5afe6a666a0e4a20bf4a1ebad0e4a00e4a20e4a55fe0e4a7c2e4a3e0afe221e4a20e4ad0e4a0e2bfed2bfe2bfed40d04dd5e2bfed66a6d6a1e2bfe0e4ad44a4d4a1e2bfe2e6a4a4a24df6a4a4a0e7c23ff7c7c1e2bfe5e7c2d4e7cdcfe2e7c66fe4423afc5fe233fc5fe0e2bfec5feddc5fec5fe20ef4c5fec5fe22ef6a621ff66a21af4a420af44a0e22fe0e2afed2afe2afe5e6a9e4ad6a4a4ad0e4a00e4a2e2afe1e6a2e,0x2b1e2c221e2cdd2c0e02c2c2332255c6fec6fe0e2c1e0afe441eaa2ec6feddaa43eaadaadd00d0eaa22552daa5baaaa1aaa1add2c2cdaa4aaaa9aa9dd0ecb2c295fcb2c0eaa0e7c23ff3eaa3e7c5a5a1ea0fe2e086fddbb3ecbdbb5e2cdcb2cdbb1ecb221ecbd00cb0ea0fe22550ecb0afecb0e10e1dfee8fea0fe4e1dfe2cb1dfe1dfe0e2d00dbcfe0027dfd00dbbfe00268f262f25ef25af24ef0edcd2edc24af2edcb2fe2edccffedcdcd00223df002232f222af221ef2216f20e42fe0e2ffed0e06a0e06a6a3e2ffeeafe00267f1e2ffe261f6a6255f66a0eeb247f001e2ffe4eeb1bff3eebcefeebeb23cf00ca1e2ffe231f6aca225f66a21dfca215fca0e29fe0e6a0e2ffe055d5d52e04ad259f6dd4a63eeb22d0eebcaca229f6ddcaca4e06a00ee01e6a9e01e6a2e0cdfe7e02e5a080f5a080f336e03e6ad4a1e0dd1e00c2e022e020e0d04ee0eb3e06a2e0d2e04a6e06a666a000c0e0203ee0b1fe2e0fbfe00d2e026e06a666a21cf07ff214f07ff0e30e36fed006a6a0e06a6a3e36feeb6a6a3e36fed54e6a277f00266f1e36fe0e6a254f1e6a4a6ad0e6a0e04fe246f001e36fe3e04fe6a6a6e04fe26a4e04fefafe04fe5a5a003b05500e6a224f1e6a3b3bd6a6a5a5a3b5a3b0e41fe0e35fed00d00d0e35fe004a0e04a4a3e35fe4e9fe4a253f44a0eab243f001e35fe2eabdefe4eab81fe0eab23bf00da1e35,0xbb2afe0e12e1f3e11e70e91ebb013ebb4e2dc3e2d00d5e2d00d5e2dddd05ee205ee04e2ce07e22e05e2d2e09115b5b10fee201ee01e29e04e28e0d0e01a4e05e2474712ee211ee32def22d9f2e22d5f29a2e02d2f6e32cff22c8f2e22c2f23a2e02b9f2e32b2f2abf2a4f298fde024af06ee2d3e22bff002b8f9e2249fde22d1f0eeb5e2dddd8e2d3e2ebeb1e02d1fcbde22bef002b7f5e22b1fcb2aaf5b29ef5b297fcb1e2248f07ee2cbcb3eeb02ee29d2a3f5bdd95bce2d3e2be1a2bdf002b6f5e21e1a05ee29e30eeb001a01a0e0cb002cef02c7f002c1f0702b5f2b0f29df3e0247f3eca04fe04fedcbcb4e34e52c2a0fd2c1e09e3d00d04ecb3e0ebebcb0cb4e34e52cdf0bdfe002c0f072bcf0cb29cfcb2cd2c3e0246f7e3b4e2d3e2d00d9e2245fde22b4f0eab5e2dddd8e2d3e2d00d5e2abab1e02b4f2cde22aff42a9f2c29bf4296f2c1e2244f06ee20e2c3eabde21ad2a3f4dd1a401ee2d3e2d00d5e201ee905ee29e3d0d00d010d0eab009090e02c002a8f29af3e0243f3edaacacd2c2c4e32e5cb2a0fdcb3e09e3d00d0d00d01d0d04e2c3e02c299fabab2c02c4e32e5cb2cdcb5e0242f7eea441e7b2e08cfdd7b3ecbdcbd7b47b7b97b9cb2ccbcb0e10e10fe241f1e7bd7b1ecb221ecbddcb0e0cbcb23322550ecb7ccb1e10fe661e2b2e08afdd2b5b2b2b1a2b1ad2b3e2cd2ccb0e2c0e70e0afebafe1e2bd,0x1ec7fe4d4d1eaac7fec7fe4200e5bd91fe1e5b4d1c2f3e4301f5b4251f5eaa2e7c0e2afe5e47fe9e9ade3a308f9a3a3ad0e9a00e9a2fef0e9a00e9a2e47fe1e9a1e3a88a1fed11a1fe298f124ef2e47fe1e9a3e3a09a20e9a1e7ffe0e5ffed3e5ffedddd1e7ffe1e5ffe2fcfae9d992e9f46fe295f46fe24df0e7ffeba46fe0e5ffe1bd46fed46fe1e91dba11d1d11dbaba1be1a01ee9d1a9911d293f124cfdbadbad1dd11e1a4e92d1eba2122d151d5d11b1b5e1a5e90d212d0110ee305ee1a09ee920ee02eff01e25e02eef01e2179afe109ee03e27fe6e2002200220022003e21e05e88e02eca09fe0e02e8f1e00e1002e7caca0e11eca0e03e52e70e05eca6eeb00d0e1003e11e3b0e03e56e7ae00e3b0e02e3b16fe0e02e7f1e00e10e00e1a1e3b1e04fe2e70e3b0e00e73e18e02eda00fe0e02e6f4e100e7000eda0e11eda0e0554e12e05eda6eab00d2e11e03e11eea0e0554e1ce00eea0e02eea14fe0e02e5f4e100e70e00e90eea0e03eea2e170e12e7b0e12e7b3dfe0e12e4f4e19440e7bd11000e10e7b4e17c14e7b0110110e7b770e11e72e2b0e82e2b2efe0e82e3f881b1b5b5b1e70e2bd77000e70e2b1e86efe6efe0e74e2b0770770e2b6efed10011eaa0e6efe2e82e172e9f177c2eaa6efe6efe2e7c2eaa1e6efe2e2f6efeaaaa0d1eaa041eaa1a5b5b1a9440eaa1e1d12e70ebb3e11e72ebb112e1dfe2e,0x7319f70e85fe2e80e1a7629df7255f0e85fe8a60e0efe6605b5b0676d0fe70e1a1e8a0e0efed8899d5b5b05b9799d77d792e60efed1d05b5bd12e8a1e0efe1a5b5b1a1a2e8a0e0efe0e8112e1a70e1a6e61a1a2e8a1e0efed0efe5b5b95b5b31ff5b5b05b5b91e5b995b5bd43e61a1a1e8a2e0a0fd31ff5b5b0ebc05b5b90e5b005b5bd13e8a5500efe0e5b1a1a0e5bd145b5b9191e15b5b0e1a7e61e69fe0e53fed2e53fe880d0d71e69fe3e53fe0efe9e1ad1a1a32af0e7318f70e69fe1e83e1b92e1a7760fe29cf7254f0e69fedb60fe0e53fe8313f60fe60fe30cf60fe60fe0e1a7760fefcfe71e84fe0e1afed2e1afe110dd04d11e7a3e1afed0e1d10e84fe2e10e91429af1253f0e84fe7a40e1afe440440414e0fe10e91e7a0e1afed111a1ad44041a11a1ad11d11a2e41afed1d044d12e7a0e1afe0e80e944992e7a0e1afe1e12e97e4992e7a1e1afed1afe441a4431ff440441a441a1a44d5b5e4991e7a2e09afdd440e01fe0441a0e40044d73e7a550d45b441a41a1e71afe0e4991e40e98e41e68fe0e52fed2e52fe110d0d11e68fe3e52fed0e1d10e68fe1e11e8b1afe9e9d991a4e9115bfe299f1252f0e68feba5bfe0e52fe1312f5bfe5bfe30bf5bfe5bfe15bfe1c3f11e9095fd4d4d1eaa095f095f426d664d1e4302f644aaaa094f094faa44aa7c7caaaa2e60e4aa42eaa4aa4aa03e63e4c7fed4d4d1eaa,0x2e9a3a3a308f9a3a3ad13fed13fe9afe13fe2a4f13fe25af1e25fe13fe2316f13fe13fe2311f13fe13fe9a13fe1c8f9a3a13fe92fe3a1d7a10e6cd2e6c2e10e8a1e12e80e7a1e8115b5b1142a0f1259fd4d7a40e6c1e62e4eceffe122d7a3112fe12fed7a213e6cd5d0e6cdd1dd40c0cd42122d4016cd357f356f44effe12e7a0e6c2e8111e4307f14e4ec4d7a7a12fe12fe0e7a1e6cd6c4a2fea2fe44321f5b5b337f447c0e4d0e45e0d6e033afce3324fbe307fe15fe48fe15fe05ee002ee31a1e0991e091e01a1a9e048fe48fedd48fedd4004344f1e0a7f1e48fe342f341f5b5b332f15fe15fe32ef32df4431bf0e07fe15fe306f07fe15fe258f0a7f315f030ef044aa7a7aaa0e48fe0eec344f1a1a332f0e9d1a9931bf0e1ad94aaaa411ee3dde3dce345b5bbc0dee0448fe1e7a2ea2fed31ff0e4004348f347f3e7a55031df0e5b331f5b5b334f0e431af1e4305f5b8e41e12fe1eecdd4eec31ffeffe15e12fe3eecd5d0eec339f11335f110e12fe2e19101911a1323f7731ef770e12fe2e81a1071a79117ec111cfe29ff1257f2e12fe1eec211cfe1cfe2d0111cfee1fe171cfed1fe7ececddecd14344fdd41e12fe1eec441e12fe1eecdecd0e48fed340f75b5b0e79791a91a71a32cf1440e11a11a91a91917304f17256f12fe314f1cfe30df1cfeaa4aa41e85fe0e0efed2e0efe880dd05bd71e8a3e0efe32bf0e,0x11a11991e7a2e0b1fdd43e01fe770e19944998e4362f41e01fe001e01fe3aef740e03e7a055884e41dddbd11dd1b1bd11b1bddbdb100ee1a2d1edb2122d151d5d11b1b5e1ad77d77ddbdb2e83e1a6c107362f7912edf1d2adf2acf1260fddbddbd1dd11e1a210d2d077d72fe709ee3d9e06e1a00ce1a352f2e0bcbcdae31e1a0fee00e2efe4e5cfe889ad889a39bf71e5cfed2e3a399f6e3a9a2e3a884efed884efe2abf725ef1e5cfe4efe9a4efe1cdf9a1e3ad0e3a00e3a390f0e3a00e3a20e3a30e3a1efe2e3a00e3a20e3a771a1a3e81a1a2e61a1a2e8a2efe0e8d81e5b90e7d73e638af0e737df02e8a1e80e0efe772e66c77077353f779771a1a1e8a2e0aefd0e71a1a0e8ad13ebc111a1a7e6364f11ebc001ebc389f15b0e03e8a0555b5bbcbc2e61e6ffe0e75fed2e75fe2e10e6ffe3e16afe2a8f1e9fe2e6ffe0e75fe116afee2fe10e96ffebaba175fe11d111a0e11a16afe1d10e906e95991afe9902e9d991ddbad11dd8b8bd18b8bdbaba1e8b2d1eba2122d151d5d18b8bd11d11dbaba2e16c101364f11a10bee92ecf1d2a6f2a5f125cfdbadbad1dd1210d2d011d1c9f11e909ee3d8e0353f2e001fe01fedbe36e90002ee90fee00eec5e25fedd0d0dddf0fe35ef35af0359f358f0351f350f34ff34bf34af5e25fedd9add9a343f33bf9a336f333f9a1e25fe0e3add3add3a32ffeefe3a320f31cf3a1e25fe,0x4e32e501fe4d2e40e14fe6e3ffe3e13def003daf10e3ffe110e01e3a0e06e3a31cf3a3a00fe00fe3a3a00fe3a3a5e3ffe9a0e3a3cdf0e3a4e02eef002b9f00268f0e3ffe30101d9f0703e3a0020e3ac8fec8fe0baf3e19e8319f10e71ec8fe0efe0e13d5f0e11a0e13cbf12e72b5f267fc8fe0e0770ca0e1ea33114fe0e1d2e190e7d7799116c111a119110eaea0e0d4e10e03e14e3554e17e02e34e11e15fed15fe00d12e05e32e0b8f8e12e00ebc0e01e1d1e14e3554e1de011d7e11e8dfe14fe0e1d1e16e8318f177977d2e71e8dfe1b0e13d4f111b1b0e13caf111a1a11911ec1191e7266f8dfe0110ea007703b00cee3d00ee3d0900de90dee02e2a0e14fe3e2ad55ddbabad8b558bde91e5265fd5dba2e5202f51d8f51e91d8a11d1d11d8a8a16c10101ec125b1eba218b8b51518b8bd0e1d10e8a2e10bee91162b3f1264fd6d8a616d12105b25b02e61e90e1b5e54fed2e9a3c2f5e9a113ad113a3bcf11e54fe9a3a1e9a1162fed1162fe2b2f1262f1e54fe62fe1e9a3a62fea8fe3ad0e9a00e9a3b5f0e9a00e9a20e9a33e9a1efe9a9a00e9a20e9a1e70fe0e38fed2e38fe2e80e70fe3e876fe2b0f1261f2e70fe0e38fe8876fea7fe70e1a03e1a3e38fe0efe1a1a05e1a70fedbdb138fe11d1190e79176fe1d11ad1a1e1992e13e4992e7a1b0e1d111b1b0e1d15e43aff0e13a2f02e7a4e11afe3e46c11011352f1,0x6e81e4772e7a1b0e1d111b1b0e1d14e43aff12e7a00fe0e1d2e1d3e46c116e81e4771e7a220e1d3e10e40eab1eda87fe12e7a00fe0e1d4e101e40e00befd00e455397f490eab2eda55114da11eab1e011271f2edaabab3e42c2c0eda0e244d544d4d42e01eda0eab04ee3400f9e3be3a07ee002ee33fdf9a1e03f9f3f0f2e3a7e0330bdf3e07e83e0774e33e52e71e07e31a1a0033ef5b0e72e03e3f7700d0e80e01e84e33e58e75e07e31e07fe3eff07fe003e4f0e72e005ee305ee0993e30e53e104ee03f6f3ecf6e03d6fd002e3d0d3e39e1ade91e026efd0d32e01e1a1e92e3d0d3e333ef003effd33d0550d00ee91e026dfd0d32e0d0d01e92e3d0d3e31a5b1e007fe07fe25b1e328a001e50033ef5b1e0d07fed5b1e3d8a001e52e0d0cee91e026cfd0d32e0260025b00205f6001dbf5b001e911ee33e8f2e09ade300fe3e03a2e33bcf7320f70dee02e3d0d2e3881e072e8a1e503e2f0e73d7f7d332e83bbf01fe731df5b71e026afd0d31e06605b5b007086fe001fe01fe1e01a728a1e327001e52e001fe01fe6c7362f7970027260001ee32e83e2f5e75e00e01feae32e71e02e35e87e0353f77ae3ae79e02e35e83e01009e85e0d1e74e33e52e71e05e32e0bcf2e82e00e01fe2e0d1e74e33e5ae718ee0dae30bee03e93e30e52e12e492e35e80013e94e3119496e01e9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 481 [0x4b021347729e02134770213477fd70243d134775b021347719e02134770213476fd70e2d213477e9d02134770213475a71802134770211a346180211a347180ac21534089a180215340802f9153471802f91534085cd180215340850e180215340818011d2153408b2d0213477b2d180253470a6d1534606a15346026a1534702134ab771802534ab718021534ab0850d021534750d021534ab080092f21534ab080219134770219534ab702182d3460210c5347280213477182802153408b2d280215340828021534ab082802191534080212a346280212a347280bc21534089a28021534080210a5347280210a53408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 782) (nx := stop_x_7) (dH stop_P 1035 2194 [0x19f0e11a0e140df0e10e0caca0e1da33100fe0e1d2e190e7410f0e70dada01a119119116c11330c7f3e11e03e13e0114e3554e13e02e34e199009bfe43e03dbf112e3be13e01003e15e03dcf1e14e3554e13e0c9fec9fe0c6f9e11ec9fe00fe0e1d1e16e832af177977407f1e72bcf277fc9fe0110da000e73b3311b0e1418f111b1b0e140cf111a1a116c119111a110e03b3b02e2a0e00fe3e2ad55d1e31fed55d00fe553a1e31fe00fe553a3bef3a322f3a1e5276f1e31fe2e5208f5b4fe53a57bfe52e2a0e00fe2e2a2e10e31fe2e153a0e53a3a2e7a1e511398f7329f411e5275f1e31fe1e51141e2f4454451e3a4e31fe11e00fe415f1414f140bf140af12e5406f1403f4551e1f2fe1115fe3e1327f141e10ef2fe4e199119bfe411274ff2fe1e5fe8efe8efe10da0e1f2fe5a5a11b0e1d0e1413f0e11a1101fe103fe115a1402f16e81e4772e7a6c0e1d0e1d11befe15e4323f11d7a7a03fe03fe0e7a00fe0e1d2e1d44ab0e4d0e41a111e03fe0e30fed3e30febcbc0101915e03fe5e30fed0e1d12e03fe2e1befe6c11bc3e1f11e03fe1e30fe352f1bcbc05bbcbc3bdf15b321f5b1162baf1273f2e03fe1e30fe2139fe39fe25b39fe39fe207f66e4fe66bc67afe63e10e03fe4e103fe1e1bc2e19190100e1326f14272f03fe10da111ddf39fe39fe1103fe8a8a130fe0e1d0e11a0e1befe11409f113e1f161401f1,0x1a1e92e3d0d3e3dae1a9bfe003ddfd33d05501e1a1e0282fd0d32e01e1ad0d02e3d0d3e3dae1a941e015fe15fe241e327a001e5005e1a9bfe41e03ddf15fed41e3d7a001e5005e1a4e0281fd0d32e01e1a240024001b2f400194f40014ee309fe3e09a6e342ef2e03a6e3139bf336f128ee042afae30bee03e1a3e30e52e82e61a9e32e1a1e8a3e100115b5b16e01e1a4e32e5bc1d2e62e3d0d3e342af0e1428f1d333e11e012e7a1e51139afbc334f411e027ffd0d31e01101e5f4404400ebc1e09127a1e321001e500bcbc6c103fe1912e02124009e3d3e13e04e15e00ebc4e36e13e02e3be13e03e1352f114e36e1be00e1b6e43fe110e01e9a0e03e9a09fe09fe9a9a09fe9a9a2e43fe3e9a2e8400f003daf11e43fe0e9a333f1e9a3a7421f0e9a1e02eff002d2f0027df0e43fe30103e9a0029a9a770d7fe00cee3d01a009e1ad9e36e80dee02e2a0e16fe3e2a9e1a41af553d9fd2a2ad1b551b1e1a1e599fed5d2a2e51e1a1aff5191f57d7a77d8d88d7a7a86c40704ec7241edb271b1b57541b1b03ee1a407f0e73d8f70e7a2e85e1a7742d0f427bfd4d7a484d4240424040e1a2e400fe00fe5e36e10e6bfe110e08803a0e03a3a1e6bfe1399f732ffeefe15e0bbfe2e6bfe1098fe070094fe0014fe14fed10e3a6bfe6bfe1e3219a1f0fe140ef19a12e0212404f001e19e832bf17eafe0c8f0e00e7ca3310efe0e14,0xb5f5d8fe52e2a0e09fe4e2a9a0e59a9a2e8a1e52e80e23fe2e83c1f1733ff611e528af1e23fe1e511566557519bf70e9a4e23fe11e0efe0e5456f7455f144ff744ef15544bf1448f6550e707fe3e8f3fe0e733df62e70ef3fe1e80e38fe7733ef61e7289ff3fef4fef4fe7acfe70ca0e7f3febaba78b0e8d0e8bc7454f0e797705fe770a7447f76e11e6112e8a6c0e1d2e1d77361f43e6339f11d8a8a05fe05fe0e8a0efe0e1d0e140df10e7eb0e6d0e69111e05fe0e32fed4e32fe01fe430f71e05fe0e32fe0e01fe07041a75e05fe5e32fe01fe01fe353f70401fe01fe410f0e73dff72e05fe2e8439cf7337f47361f6c7742d3f4288f2e05fe1e32fe01fe41e7f4242cfe2cfe242cfe2cfe1b4f44197f440e701fe5e80e05fe1e80e38fe77001e705fe0e733cf60e7287f05fe2cfe2cfe70ca77196f7705fe7a7a732fe0e8d0e8430f790e7361f7744df7747446f46e11e6112e8a8b0e1d2e190e7d72e638af12e8a0efe0e1d0e13cbf1772e66c8e11e6111e8a220e1d1e12e70eeb1eca89fe12eca0efe0e1d110e01e70e60e00cbfd00e6553c0f610eeb2eca5501eeb0e0caca6ca0e7286fca1eeb1e61e7cbcb0eca0e266d51e6d6d60e01eca0eeb03ee39a00ee33def2e31e9a07ee0de33e9a443f3a1e043ff436f9e005ee305ee01a1a3e30e53e804ee043ef435f6e0429fd002e3d0d3e39e1ade91e0283fd0d32e01e,0xe09a110e0111e49fe5e81e49fe3c6f18376f375f1463f0045ef3e0292f2e49fe1001f3f00801a1f02e9a3e09fe49fe49fe1e3210e03a837cf1d83a100212dbe09a0aee31e9a08ee07efe5e33e9ad3a1e0ddce06dfe08ee309fe3e09a8e3d2e03aae313a1f374f10fee01b1b6e39a9a0e00e9a0e03e9a09fe9a9a09fe13e16fe2e77fe3e9a5e81e77fe0e9a373f1e9a3a8d0e9a5e0291f0e77fe30103e9a0029a9a8801a0f00e00fe6e3afe6e11e3afe03a0e03a110e0881e3afe13a0f8372f371f1462f0045af3e0ecfe2e3afe101f2f080096fe03e3a3e00fe3afe3afe1e3219a137cf1d19a12e0212d0007ee33a3e0ae3a08ee07dfe8e3d9a1e0dd2e3aae04cfe07ee3d2e09abe300fe3e03a8e33c5f8370f80fee014fe14fe5e36e11e64fe3a3a0e00e3a0e06e3a36ff3a3a00fe3a3a00fe13e14fe5e64fe9a0e3ad0e3a8e028ff0e64fe3010b7fe0703e3a0020e3a8e0d6e01e2d6e01e21836ef112ee07e2002200220022003e21e27fe05ee3d0d2e0d09a0dae3d0d2e0d03a0dae33c4f39ff36df309fde0ebfede209fe09fe5e3110e01109a0e09a9a1e63fe5e81e63fe3c2f17343f33bf15e0bcfe2e63fe100b6fe0070adfe016fe16fed10e9a63fe63fe1e3210e03a7f0fe1450f73a100212449f002e2a2e09fe2e23fe559a1e23fe09fe559a41bf553e0f1e23fed55d9a39df338f9a1e528bf1e23fe2e59a5b5fe51,0xe09fe2e49fe3e39a0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 196 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 178 [0x213476180215347b2d0215347021534ab7021915347280215347a2d02153470215349b70092153473902153474902153470210853470a82153475c021534702153488760215466b0215347021595347ec0215347027815347]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 196) (nx := stop_x_8) (dH stop_P 356 1141 [0xc920e91e67fe0e3dfed3e3dfedae1ad9d91e67fe1e3dfe1a92e1adcfe10fe1a5f10feacfe0e67fedb10fe1e3dfe1e1a910fe6cfe9d0e1ad0e1a20e1a22fe0e1a2e3dfe3e1a1efe1a1a0c0e1a20e1a1e7cfe0e2efed3e2efed1ad1a1e7cfe1e2efedae91a3e91b6f0afe1a4f0afe197f0e7cfeba0afe1e2efe1a0afe17bf1a1e9d0e9d0e920e922fe0e92e2efe0e91efe2e90c0e920e91e22fe0e1efed3e1efedddddddd5e22fe5e1efedd1add1a1e22fe1e1efe0e9dd9dd91e22fe1e1efe2e1a991bff1a991b5f7c1a3f7c196f1e22fe7c0e1efe7c2d7c7c2d7c7c1a7ca8fe1a97c71fe91e58fe0e57fed3e57fe9e1ade9d1a99d0e1ad0e1a5e58fe2e57fe1e1a2e91b4f1dfe1a2f1dfe195f2e58fe0e57fe1b1e1a3e90c1a20e1a4e2d3e2d00d5e2d00d5e2dddd0cde28e0c7e240fe2e2d2e21a0e2d0e290e2d3e20c0c07ee2d3e2d2d2e2d21a2d00cf00cfd5e2d2d2e2d292d00cf00cfd5e2dddd1e23e0c194f03ee20e56fed56fe56fedddd1e56fedddd1e56fedddd0e0cd0c0c1e56fe2e0ca7fe2e0c66fe0c0cd2d2e2d2d2d2d20e44fe4e2d3e29e1adddd5e21e1ace0c7e2d0e2dde23e1a90e2dae2d5e2d0e2d00ee2d1ad1a4e21e27fedddd5e2d2e2921add1a1e2dde27e0c4e2d3e2dddd5e2de902ee0c3e2d0e2d02ee21a0e2d1e99e2d3e2dddd7e2d0e2d02ee2d0e37fe1a37fed9d95e2d9d94e0cd03ee37fe3e0c,0x1e019ff0ec0fe32e01e1a72fe0cffe034fe1a1a20e1a22fe0e1a2e6dfe3e1ad91e1add1e1a0c0e1a23e1a9e34fe7e7efe0d3e38afe09feb8fedd1a1a207f1a1a1e34fe05efe5efe1add90e3fe09d201f0098fe1e34fe05efe5efe01a1d7f1c8f1a200c0200c2e096fe0e34fe32e01a087fe1a92fe0cefe01e41fe0e16fed3e16fe1e1ad3e1a3e16fe09fe1a1a5e41fe3e16fed16fe4e1a200f1f4f1eafb4fe1e41fe1e16fe0e1ae1fe1e1a91ad0e1addfe04fe1abf04feadfe0e41fedb04fe0e16fe1b1b04fe3e1a04fe04fe20e1ad1fe04fecdfe04fe1e28fe0e00fed3e00fedddd1e28fe1e00fe1f3f9989feb5fe991e28fe3e00fe1ddf1d6f91c6f1c5f91b9fabdafeabd8fe2e28fe1e00fed5feabd3feab9ababccfeab1e95e28fe3e00fed00fed0e00fe1adb3feddd1ad33fe89feb5feabab2d2dabab1e30e4cfed3e4cfed00d1ebffe1e4cfed01ee91e019bf0ebffe32e0aafe07bfe01e933fe9920e922fe0e92e4cfe0e9d1a1e9dd4e90c0e923e99e33fe7e7dfe0d3e3dd1a0e3fe01add00d1e33fe05efe5efe089fe00feb5fedd991e2f991e33fe05efe5efe91dcf9e0fe9200c0200c2e019af0e33fe32e0a9fe07afe09081fe91e4bfe0e14fed3e14fedddd1e4bfe1e14fe1e9d3e91e14fe2e91c3f9900fe995e4bfe3e14fed14fe1e91a0e9d3e9aefeacd9feac199f0e4bfebaac0e14feac95feac86feac9ac3e9,0xe00fe5e42fedddd21df213f20ef208f1e42fedddd204f1f6fe6fe1e7f1e42fee5fe1d9f1d3fdffeddcddcb0fedc1b0fdc1a1f0e42fe005fdcabfedcfffedc93fedca6fedc1e29fe0e09fed3e09fe212f1a1a8afeb8fe1a1a1e29fe3e09fe203f1f5fb6fe1e6f1e29fe1e09fee4fe1a1d8f97fe1c9f1aaffeebdbfeeb1a0f2e29fe1e09fe1aebeb88feebebfdfeeb91feeb0e1a5e29fe3e09fed09fed0e09fe34fe8afeb8fe9db3feddd9debeb2d2debeb1e30e6dfed3e3dbe1a202f001e5f1ec0fe1e6dfe1e1a]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x215346]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (dH stop_P 356 44 [0x1e44fe0e40fed3e40fedddd1e44fe1e40fedddd1e44fe1e40feddddd0cd0cd2e44fe1e40fed0cd0cd0cd0c]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 15336094561975336962
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [14, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 24) (p2 := 58) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130296__k13

theorem PEqualNP.Outside.V_meta_130296__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15336094561975336962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15336094561975336962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130296__k13.upper, PEqualNP.Outside.V_meta_130296__k13.lower⟩
