import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_130665__k13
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
def WT : Nat := 0xffffffccccccccccffffeeeeffffccccffffddddffffccccffffdd00ffffdd00ffffccffffff0000ffffccffccccccccffffccfcfffffcfcffffccccffff0000ffffcc88ffff0000ffffcc00ffffcc00ffffc0c0ffffc0c0ffff3300ffff0000ffff330000000000ffff00ccffff00ccffff0033ffff0000ffff003300000000fffc3300fffc3300fffc0000fffc0000ffeeeeeeaaaaaaaaffecececa0a0a0a0ffdf00025f5f0a0affddffccffddffccffddcccc00000000ffcfeece0f0f0e0effcecece0a0a0a0affaaff00ffaaffaaffaacc88ffaacc88ffa8ff88ffa8ff88ff5fff0a5f5f5f0aff5fff0a5f5f0a0aff5f000a5f5f0a0aff22cc00ff22ff22ff20ec20ff20ec20ff11ff1100000000ff0aff0a0a0a0a0aff0ace0a0a0a0a0aff03cc00ff03cc00ff030000ff030000ff02ff02ff02ff02ff00ff5500000000fdfd0000fdfd0000fcfcfc00fcfcfc00fcfcccccfcfcccccfc00fcfcfc00fcfcf2f2f2f2f2f2f2f2f0f0fff0f0f0fff0f0f0fafaf0f0fafaf0f0f0f000000000f0f0f000f0f0f000f0f0c0f0f0f0f0f0f0f000f0f0f0f0f0f0f00000f0f00000f0a0f0a0f0f0f0f0f0a0e0a0f0a0e0a0eeeeeeeeccccccccee00ee00ee00ee00eaeaeaeaeaeaeaeadf00df00df00df00dddddd00dddddd00ccff0000ccff0000ccfcccfcfcfcfcfccccceeeecccceeeeccccc0c0ccccc0c0cccc8888cccc8888cc00cc00cc00cc00c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c0f0c0f0f0f0f0f0b0b0b0b0b0b0b0b0b0a0b0a0b0a0b0a0aaff88ccaaff88ccaaaabbbb00000000aaaabbaaaaaaaaaaaaaa88aaaaaaaaaaaaaa8888ffffccccaaa8aaa8aaa8aaa8aaa8aaa8a0a0a0a0aa88bb88aa88bb88aa55aa55aaaaaaaaaa00aa0000000000a8a88888a8a88888a2a2a2a2a2a2a2a2a0f0a0f0a0a0a0a0a0a0fff5a0a0a0a0a080b380a080b380a020b322a020b32288aa88aaaaaaaaaa8888cccc8888cccc8888aaaa8888aaaa8080808080808080770077007700770070707070707070705faa5faa5faa5faa5fa05fa05fa05fa05f5f5f5f000000005f5f000a5f5f0a0a55665566556655665555777700000000555566665555666655550000555500005454747454547474545454545454545450f050f0f0f0f0f03b0a3b0a0a0a0a0a3333222200000000331133113300330033113311000000003300333333003300323232323232323222ff22ff2222222222ff22ff000000002222000022220000220022002200220011ff11ff000000000f0a0f0a0a0a0a0a0c0c0c0c0c0c0c0c0a0aff0a0a0a0a0a0a0a00000a0a00000303cccc0303cccc00ffff0000ffff0000ff55ff0000000000ff00fc00ff00fc00f000f00000000000a000a0f0f0f0f0008833880088338800303030f0f0f0f000222222aaaaaaaa001300025f5f4e4e0000ffcc0000cccc0000dddd000000000000ccff0000cccc0000ccff000000000000aaaa000000000000aa000000aa000000a0a00000a0a0000055ff0000000000000a0a00000a0affffffaaffffffaaffffffaaffffaaaaffffff22ffffff22ffffeeccffffeeccffffeecc00000000ffffdddd00000000ffffccffffffccccffffccccffffffccffff00eeffffeeeeffff00a0ffff00a0ffff0030fffff0f0fffcfffcfffcfffcffeeffee00000000ffdfccce5f5f4e4effdd000055550000ffcfaa8a0f0f0a0affccffee00002222ffcceeccffcceeccffcceecc00000000ffaaff8800000000ffaaeeaaffaaeeaaffa0cc80ffa0cc80ff55ff55ff00ff00ff550000ff550000ff55000055550000ff22ff22ff00ff00ff22ff2200000000ff22cc22ff22cc22ff20ff20ff20ff20ff02ff025f0a5f0aff00ffffff00ff00ff00ff0055005500ff00ff0000001100ff00aa00ff00aa00ff000000ff00ff00fdfdccccfdfdccccfcccfcccfcccfcccf8f8f8f8f8f8f8f8f888f888f888f888f3f3f0f0f3f3f0f0f0f00030f0f0f0f0eeeeeeee00000000eecceeccffccffccececececececececdfccdfccdfccdfccdf8adf8adf8adf8addddddddccccccccddddccccddddccccddccddccffccffccddccddcc00000000ceceffce0a0a0a0accffcceeccffcceeccffccccccffccccccddccdd00000000ccccffccccccccccccccdddd00000000ccccccffccccccccccccccff00000000cc88cc8800000000bbaabbaabbaabbaaaf00af00af00af00aaffaaffaaaaaaaaaaffaaff00000000aaaaffeeaaaaaaaaaaaa00aaaaaaaaaaaaaa0022aaaaaaaaaaaa0000aaaaaaaaaa88aa8800000000aa00bb00aa00bb00aa00aa00ff00ff00a8a8aaaaa8a8aaaaa8a80000a8a80000a0ff80cca0ff80cca0b0a0b0f0f0f0f0a0a0aaaaa0a0aaaaa0a0a0a000000000a000b300a000b3008a8a88888a8a88885f4e5f4e5f4e5f4e5f4e5f4e0a0a0a0a5f4c5f4c000000005f0a5f0a5f0a5f0a5f025f025f025f02575700005757000055ff44cc55ff44cc55554444ffffcccc554455440000000055005500ff00ff0050705070f0f0f0f0333333003333000033332222222222223333003333330000333300330000000033223322330033003322222233222222332033203320332030703070f0f0f0f022ff00cc22ff00cc223322330000000020202020a0a0a0a011331133000000000f0f0c0c0f0f0c0c00ff00aaffffaaaa00ee00eeeeeeeeee00dd00dd00cc00cc00dd00dd0000000000cc00ff00cc00cc00aa33bb00aa00aa00aa33aa00aa33aa00aa008800aa0088005500550000000000222222002222220000f0f00000f0f00000330000000000000000aaaaaaaaaa0000003300000000ffffffccffffccccffffffccffff0000ffffffccff00ff00ffffeeeeaaaaaaaaffffecec00000000ffffaaaaffff0000ffffaa00ffffaa00ffff00aaffff0000ffaaffaaff00ff00ff00ee00ff00ee00ff00ec00ff00ec00fcfc5454fcfc5454e0e0e0e0e0e0e0e0cecececececececeaaaaa0a0aaaaa0a0aaaa0202aaaa0202a000a000a000a00055ff55ff00000000333333000000000033203320a0a0a0a022222222000000000f000f000f000f00020202020202020200ff00cc0000000000f000f000f000f000a000a000a000a00000ffcc000000000000ff55000000000000cccc0000cccc00000030f0f0f0f000000000ffffffccffffccee00aa00aaffffccee00000000ffff88aaffff88aaffeeffee00aa00aaffeeffee00220022ffddffdd00000000ffddcccc55554444ff55ff5500000000ff33ff22ff33ff22ff22cc00ff22cc00ff00ff33ff00ff00ff00ff2200002222ff00dd00ff00dd00fafaf0f0fafaf0f0f0f0e0e0f0f0e0e0f0e0f0e0f0e0f0e0eecceecceecceecccfcfcccccfcfccccaaaaaa00aaaaaa00aaaaa8a8aaaaa8a8a0b0a0b0a0b0a0b0a0a0b0b0a0a0b0b088aa88aa88aa88aa5f5f4e4e5f5f4e4e5f4c5f4c5f4c5f4c55aa55aa55aa55aa444444444444444433bb00aa33bb00aa3333303033333030332233220000000033003300000000002222ff222222ff2220202020f0f0f0f00f0e0f0e0a0a0a0a0202aaaa0202aaaa00aa22aa00aa22aa00330000ffffffcc000a000a0a0a0a0a000200020a0a0a0a0000ff220000ff220000fafa0000fafa00003322ffaaffaaffffececffffececffffaaaa00000000ffffa0a0ffffa0a0ffccccccffccffccff22ee22ff22ee22f5f50000f5f50000dddddddd00000000ccccffffccccccccaaaa00aaaaaa00aa55445544554455445454fcfc5454fcfc33bb00aabbbbaaaa3333002233332222333300223333002200ff00ccffffffcc00cc33cc00cc33cc00000022aaaaaaaafffffcfcfffffcfcffff0a0affff0a0affff00eeffff00eefffcfffcf0f0f0f0ffddccccddddccccffccccccffccccccffa0ffa000000000ff000000ff000000c0c0c0c0c0c0c0c0505050505050505000ff33cc00ff33cc00ff22ee00ff22ee00ee00ee00ee00ee00aa00aa0000000000330022ffffaaaa00220022ffeeffee00220022ffaaffaa00002222aaaaaaaaff55ff44ff55ff44f500f500f500f500ddccddccddccddccccffccffccccccccccffccff00000000aa00aa00aaaaaaaaa0a0a0a0f0f0f0f05555555500000000030300000303000000fc00fc00fc00fc00cc00cc00cc00cc0000ff0000000000fff0fff0fff0fff0ffa0ffa0ffa0ffa0ff0aff0aff0aff0afafafafafafafafaf0e0f0e0a0a0a0a0f0a0f0a0a0a0a0a0eeeecccceeeeccccdd00dd00dd00dd00ccccffcc000000005500770055007700000000aa000000aaffddccccffddccccaa88aa88aa88aa8800ff000000ff000000330000ffffcccc000000ff00000000ffffddccffffddccffff00ffffff0000ffceffce0a0a0a0af0f0a0a0f0f0a0a0f0a0f0a0f0a0f0a0aa8aaa8a0a0a0a0aa0f0a0f0a0f0a0f05500ff005500ff0020202020202020200f0f00000f0f000000ff00eeffffeeeeffffeeee00000000ff55cc44ff55cc445f5f4c4c5f5f4c4c30303030f0f0f0f0ffff2222ffff2222ffff0022ffff0022ffcccccc00000000ff22ff2222222222aa0aaa0a0a0a0a0a00003300ff00ff0000000000ffccffccffff3300ffff3300ffaaff88ffaaff88ffaaff00ffaaff00ff00cc00ffffccccff00cc00ff00ff00ff00cc000000000022222222aaaaaaaa00ff00ccffffcccc0000fcfc0000fcfcffffccff00000000f000f000f000f0005f005f005f005f00003300330000000000330022ffffeeeefffff0f0fffff0f0ff00ff3300000000fcfc0000fcfc0000cceecceecceecceeff00ff22ff00ff22550055005500550000ff00ee00ff00eeffff00ff00000000eeeeeeeeeeeeeeeecccccccc00000000a8a8a8a8a8a8a8a85555444455554444332233222222222200ff00aa00ff00aaffffff00ffff0000ffff0022ffffaaaa33332222333322220000ffcc0000ffcc0000332200003322ff22ff22ffaaffaacceecceeeeeeeeeeaa00aa00aa00aa0000ff33ff00000000ffeeffeeffeeffee88888888888888880022002200220022ffffcceeffffeeeeccccffccccccffccffffcceeffffccee3030303030303030aaaaaaaa0000000000a000a0a0a0a0a03333330033333300ffffff000000000033330000333300003322332233223322ffff00aaffffaaaa0000222200002222000033330000000000200020a0a0a0a000f000f0f0f0f0f0ffaaffaa0000000000300030f0f0f0f0ffffffcc00000000ffccffccccccccccaaaa8888aaaa8888aaaa0000aaaa00000000ffff00000000ffaaffaaaaaaaaaa33003300330033000000330000003300ffa0ffa0a0a0a0a0ffff00aaffff00aaffeeffeeaaaaaaaaff22ff22ff22ff22ffecffeca0a0a0a0ffffeeeeffffeeee0000aaaa0000aaaa00ff00cc00ff00cc0000ff000000ff00ffaaffaaffaaffaaffffffccffffffccffffaaaaffffaaaa3333333300000000ffffff00ffffff0000aa00aaaaaaaaaa0a0a0a0a0a0a0a0a00220022aaaaaaaa00aa00aa00aa00aaff00cc00ff00cc00fcfcfcfcfcfcfcfc00ff00ff000000002222222222222222ffffcccc00000000ffccffccffccffccff00ff0000000000ffccffcc00000000a0a0a0a0a0a0a0a0ffffccccffffccccffff0000ffff0000f0f0f0f0f0f0f0f0ccccccccccccccccffffffff00000000aaaaaaaaaaaaaaaaff00ff00ff00ff00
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
def s0_d_1 := dS 10 [0xd6e42116e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 22 [0xfa143164d43f6d14314c43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 2 [0xdd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x1343]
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
def s1_d_1 := dS 4 [0x4c42]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 25 [0xf6d143483434c4234c4314c43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (dH s1_P 0 2 [0xd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 5 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x1343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 5) (nx := s1_x_2) (dH s1_P 0 5 [0xddddd]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2893606913523066920
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [1,2,4,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1]]
def s2_d_1 := dS 9 [0xa84824b72]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := by decide +kernel
def s2_d_2 := dS 19 [0xa81337133481434b143]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (dH s2_P 0 4 [0x10dd]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x1343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (dH s2_P 0 4 [0xdddd]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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
def s3_d_2 := dS 4 [0x1343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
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
def s4_P : List (List Nat) := []
def s4_d_1 := dS 10 [0xb9d42397e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 21 [0xa834334d2d34834334c43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 2 [0xdd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x1343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (dH s4_P 0 4 [0xdddd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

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
def s5_d_1 := dS 10 [0x45e32136e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 21 [0x23e133164d33a81337133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (dH s5_P 0 2 [0xdd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x1343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (dH s5_P 0 4 [0xdddd]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 10995706271387654296
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,128]
def s6_QM : List Nat := [1,2,4,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_1 := dS 10 [0x4e3293e12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := by decide +kernel
def s6_d_2 := dS 22 [0xfa1331368354d13313d2d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (dH s6_P 0 2 [0xdd]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x1343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (dH s6_P 0 4 [0xdddd]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 12442509728149187756
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 := dS 4 [0x1343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 182398568089780872
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,128,512]
def s8_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 8191 3 13 8192 67117057 549755813887 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 1 [0x8e]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 278101520482567132
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,4,[3,0,2],false),(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,1,2)]),(2,[(3,1,2)]),(1,[(1,0,1)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,64,128,256,512]
def s9_QM : List Nat := [1,2,32,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 6 6 511 7 9 512 18049651735527937 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4,5]]
def s9_d_2 := dS 8 [0x54d8fd03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 6 1 [0x5]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 1 = s9_d_2.length := by decide +kernel
def s9_d_3 := dS 7 [0x148fd04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 1) (nx := s9_x_2) (dH s9_P 6 1 [0xd]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
def s9_d_4 := dS 32 [0x39d1340509d13405134003d51300d405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (dH s9_P 6 12 [0x41221210d312]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := by decide +kernel
def s9_d_5 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (dH s9_P 6 13 [0xdddd7e0112e22e14e]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 543254994464933770
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,3,[3,2,1],true)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,128,256,512,1024]
def s10_QM : List Nat := [1,4,16,32,64,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,0,2,3,5]]
def s10_d_3 := dS 15 [0x884b4044b17fd04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 4 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 := dS 20 [0x88134057b134054b1404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (dH s10_P 4 8 [0x4d20e3d00]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := by decide +kernel
def s10_d_5 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (dH s10_P 4 14 [0x1e15e02d2d1e11e0d0]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 572528838726256626
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,0,3],false),(1085102592571150095,3,[3,0,1],false),(12297829382473034410,3,[3,1,2],true)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,1)]),(1,[(3,0,1)]),(1,[(0,1,2)]),(0,[(2,0,2)]),(0,[(2,0,1),(1,2,3)]),(1,[(3,0,1),(2,2,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,16,32,64,128,256,512,1024]
def s11_QM : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 10 10 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,3,1,4,5,8,9,6,7]]
def s11_d_2 := dS 14 [0x484b3d34b4e2d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 10 2 [0x76]) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := by decide +kernel
def s11_d_3 := dS 30 [0xa834b3d4a834e2d4134b3d4134e2d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (dH s11_P 10 4 [0x76dd]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 4 = s11_d_3.length := by decide +kernel
def s11_d_4 := dS 50 [0x39d13405134003d588134057b13405a83404a81340534d2d04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 4) (nx := s11_x_3) (dH s11_P 10 23 [0x9811dd2254254dd30212211]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 7 = s11_d_4.length := by decide +kernel
def s11_d_5 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 7) (nx := s11_x_4) (dH s11_P 10 21 [0xd1d13e01e32d2d1ddd21332e]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 1080317444951510782
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 1148998387256922098
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,16,32,64,128,256,512,1024,2048]
def s13_QM : List Nat := [1,4,8,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 1 [0xbe]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 1995125078117850032
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[3,1,0],true),(18374966859414961920,3,[2,1,0],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,7,8,9,11,12],[0,1,2,3,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,128,256,512,2048,4096]
def s14_QM : List Nat := [1,2,4,8,64,1024,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 8 8 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,3,2,0,4,5,6,7]]
def s14_d_2 := dS 16 [0xf6da1d03f6d0ed43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 8 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := by decide +kernel
def s14_d_3 := dS 14 [0xa1d130410ed344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (dH s14_P 8 2 [0xdd]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := by decide +kernel
def s14_d_4 := dS 36 [0x1300d4057c134057b1340554d13405713405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (dH s14_P 8 13 [0x17d26305d1430]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 5 = s14_d_4.length := by decide +kernel
def s14_d_5 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 5) (nx := s14_x_4) (dH s14_P 8 17 [0x211d5e0d11dd22d32e0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 2233256542012841726
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s15_QM : List Nat := [1,256,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 1 1 [0x5e]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9870352142957185274
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s16_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 10014469530089851642
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s17_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 0 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 11020476447301081328
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,4,[3,0,1],true),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,5,6,7,11,12,15],[0,1,2,3,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,32,64,128,2048,4096,32768]
def s18_QM : List Nat := [1,2,4,8,256,512,1024,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,0,3,2]]
def s18_d_4 := dS 7 [0x4b13405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 4 1 [0x2]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 1 = s18_d_4.length := by decide +kernel
def s18_d_5 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 1) (nx := s18_x_4) (dH s18_P 4 12 [0x7e01e13e01e1322d]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 12304021926451391168
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s7_B s7_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [64,128,512,2048,8192,32768]
def s19_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0x0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12310777428973234904
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,4,[3,0,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16,64,128,512,2048,8192,32768]
def s20_QM : List Nat := [1,2,4,32,256,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x6e]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 12609708415564820222
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s21_QM : List Nat := [1,256,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 15 12 4 16 18764998447377 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 0 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 17213583384201326306
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s22_B s7_B s7_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,3,[2,0,1],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s22_QM : List Nat := [1,4,8,16,256,4096]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 := dS 5 [0x13404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 1 1 [0x0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 4494743405852658
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (281470681808895,4,[2,3,0,1],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (47851476196393130,4,[2,4,1],true) := mkSlice (w := 1) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (868082074056920076,4,[4,0,3],false) := mkSlice (w := 2) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (16557098929935,3,[3,0,1],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,6,[0,1,4,3],false),(14757395258967641292,6,[0,2,3,4],false),(281470681808895,4,[2,3,0,1],false),(14355442858917939,4,[0,2,4],false),(47851476196393130,4,[2,4,1],true),(217020518514230019,4,[0,3,4],false),(868082074056920076,4,[4,0,3],false),(1229782938247303441,4,[2,3,4],false),(4919131752989213764,4,[2,3,4],false),(9838263505978427528,4,[2,3,4],false),(16557098929935,3,[3,0,1],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,2,3)]),(1,[(1,2,3)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19],[0,2,3,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,16,32,64,128,256,512,1024,4096,8192,16384,32768,65536,131072,262144,524288]
def s23_QM : List Nat := [1,4,8,2048,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 15 15 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[4,7,5,9,10,0,12,11,1,3,8,13,2,6,14,15],[16]]
def s23_d_5 := dS 18 [0x393405c86c8d405e85]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 15 7 [0x12e41e344]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 2 = s23_d_5.length := by decide +kernel
def s23_d_6 := dS 46 [0x32d13405613405c86c8d1405539340553405e854b14055]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 2) (nx := s23_x_5) (dH s23_P 15 104 [0x6e40e043e02e40e90e32a0e12a4e00e2a0e03e1a2e94a1a1a1e06a01a0e01e97e20e15a3e12e20a0a7e25e12a0d07e6115e0a3e605e11e67e16e0de74e3d5e3771e31e07e2117e05e2335e14e3]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 6 = s23_d_6.length := by decide +kernel
def s23_d_7 := dS 6 [0x134055]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 6) (nx := s23_x_6) (dH s23_P 15 27 [0xd0d06e53a3ad5e83e50d1d011e03e51e8d8]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 168754127002110204
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,6,[4,0,3,2],false) := mkSlice (w := 0) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (12297829382473034410,6,[3,1,2,4],false) := mkSlice (w := 1) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (71777214294589695,5,[2,1,4,0],false) := mkSlice (w := 0) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (281470681808895,4,[1,0,2,3],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (4222189076152335,4,[1,4,0],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (14355442858917939,4,[2,4,0],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (2459565876494606882,4,[4,3,2],false) := mkSlice (w := 1) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (868082074056920076,3,[4,3,0],true) := mkSlice (w := 2) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (1085086035472220160,3,[1,3,0],true) := mkSlice (w := 16) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SliceProp true s24_R s24_T (3689292520605548544,3,[2,3,0],true) := mkSlice (w := 16) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_14 : SliceProp true s24_R s24_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,6,[0,3,1,4],false),(3689348814741910323,6,[4,0,3,2],false),(12297829382473034410,6,[3,1,2,4],false),(71777214294589695,5,[2,1,4,0],false),(281470681808895,4,[1,0,2,3],false),(4222189076152335,4,[1,4,0],false),(14355442858917939,4,[2,4,0],false),(47851476196393130,4,[1,2,4],false),(1080880403494997760,4,[0,1,4],false),(2459565876494606882,4,[4,3,2],false),(12249977906276641280,4,[1,2,4],false),(868082074056920076,3,[4,3,0],true),(1085086035472220160,3,[1,3,0],true),(3689292520605548544,3,[2,3,0],true),(13889313184910721216,3,[4,3,0],true)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(0,[(0,0,3)]),(1,[(0,0,1)]),(2,[(1,2,3)]),(1,[(2,0,3)]),(10,[(1,0,1)]),(9,[(3,1,2)]),(2,[(2,2,3)]),(2,[(0,2,3)]),(0,[(3,0,3)]),(10,[(0,1,2)]),(6,[(0,1,2)]),(5,[(0,1,2)]),(7,[(1,0,1)]),(1,[(0,0,1),(1,2,4)]),(8,[(0,0,2)]),(1,[(2,0,3),(0,0,1)]),(10,[(3,1,2)]),(8,[(2,0,2)]),(0,[(0,0,2)]),(5,[(0,0,2)]),(0,[(0,2,3)]),(1,[(0,0,3)]),(6,[(0,0,2)]),(0,[(3,0,2)]),(5,[(2,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,7,11,15,16,17,18,20,22,25],[0,1,8,9,10,12,13,14,19,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,128,2048,32768,65536,131072,262144,1048576,4194304,33554432]
def s24_QM : List Nat := [1,2,256,512,1024,4096,8192,16384,524288,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 40 40 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[14,9,6,10,8,13,7,5,12,4,0,19,1,27,2,16],[25,15,11,36,17,28,18,20,23,31,33,26,35,21,40,30],[51,34,42,45,54,63,77,22,37,43,44,53,57,75,76,78],[81,83,121,131,41,46,47,49,50,52,56,58,59,60,61,62],[65,72,74,80,84,86,91,93,98,101,104,24,29,39,48,55],[64,67,68,69,70,71,73,79,82,85,87,88,90,94,95,102],[112,113,123,127,130,3,32,38,66,89,92,96,97,99,100,103],[105,111,116,117,118,119,120,122,124,125,126,128,129,133,134,136],[137,138,145,146,148,155,160,162]]
def s24_d_3 := dS 9 [0xf968a8e54]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 40 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := by decide +kernel
def s24_d_4 := dS 447 [0x99d168065f2e1ac680576d16806533d1ac065168018e5532df968055f9ac6805533df96805572df96854fadf968055f96890d54f968090d5514ef96805555ef96805529f96805572df968565f96890d56572df916855f916890d5516890d565168059e5520d2c10652cf96805520d9cd1305fcd16805576d1406572df946855f946890d551d9d680652ce930e4d52ce96806543d55d130555d1680655dd168065e9187d6805d6de9168052ce930cc52ce9406571d55d130591de91686516880d565e916880d6591d1a2d68551a2d6880d5588f96805539149fd0520d482c055]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (dH s24_P 40 30 [0x3a3a13fe7b1e6aba6aba0e6a13fe157b6ad3a6a2ba3a21aba6aba0]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 47 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 1185 [0x7d3680556dd136805699d1368056c2e13685567d36805567d13680561acb7e6805676d136805633d43d1305633d13ac0561368008e561368049e5613ac011e56a5e36805529168056632d168056620d1680651ac680651ac68056633d16805661c680565f968054f9680565f9168055f9168056620db9168056b91ac6805633db91685516805a0d520d29d130561368d7e0561368f7e5520d2c130562c1305e4d62c16805669cd13680566dd13405699d13405667d3405567d13405676d134056187d680552dd1368056d6d168055a9d136805613ac003d5614ac065f9468055f914680562c1305cc62c1405663943d1368063916806513d9d680563943d134063971d136806134d9d056e91387d406d6de913406e91345fd067bde91340643de9136806e913680e4d6e9168065e916805662ce936805655d13680565dd1368056e91340e4d671de9136806e913680cc6e914680662ce93405655d13405691de9134cc691de913466fa91de9135691de913685613480d566136880d55e913480dcc6e913480d66fae91380d56e9136880d5691d134c7d56134c7d80d561a2d68055e91a2d6805691d13a2d45613a2d480d5688f93405688168056620da813056149fd05513a5d68056134b3da5d56134b3d5d4d61368e2d55134a5de2d56134e2d5d4d61b9d6805520d48168056481ac68056482c6805520d48140567a168055,0xe2e13455fcd13405632df93405672df93455fadf934056f93490d55f934090d5629f93405672df934566f93490d56672df913456f913490d5613490d56613a7e6805618ed6805513c7e68056ca1680557]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 47) (nx := s24_x_4) (dH s24_P 40 507 [0x2205fe2446c6a6a5c03fe6a64e6aba6acb0eba4c02feba6a6a3c6a07fe1bfe66a1afe319fe318fe217fe3ba4400e20e42e1a441e1a3e71a1a551e41e1a0010bfe52410551e85e1a50050e0505010550afe0107c4552b10010e0eb01e41a1a07fe26c22e006fe0e05d5007c00d5500d1c55ca09fe77d1dfed0113a3a1e05a5a2e1d556a055d0d06a10e5ad6addd6ad00d11d006a3e0115a5add1555a18b16a10016fe1e2dd22dfe0b0010e50e5a2d552b0d2e3a43e252b003e3a0e010da00e40eda06fe4bbb11a1a2c0dd00fe0b0b51cd110230004fe003e28fc0d880056b3e75051e090e8050e0d91e80800e8add80081008771ecdc9181e501fe5151d1081188fc15b6b5b5b15fefc11a6b12c515a6a6a100fe11cc9bab1c555a512bcddeb055dd101d24103355b14fed1dec5dc9dd7b0d11cc36a4d6a6a0c4bc3babad1e41e1a9b3ba2dba2bafb1e23e02e5a0cfb1d6adba8b0d3a3a998a0e0d900110020da00e42eda055221e0114b5501d01a1a0e12e00e11e75a5a0]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 123 = s24_d_5.length := by decide +kernel
def s24_d_6 := dS 915 [0x138ed40561932d134561387e055ca13405677d3405513474d5c861387d40562dd13405671d1305cc6d6d134056a9d134056a9d13405cc771d13003d561345fd056d4e13405629134056732d13405677bd134056aa1405661c340566f934055f9340566f9134056f9134056713a6e405613405a0d632d1368056136805c8643d136805620d1368056136805e4d613ac6805633d13680561368011e561680565b916805529d13680562c136805643d13405620d13405620d1346805713405e4d6134ac056134ac6805771d1368056136805cc61368003d56146805662c1340562c134680573971d13406391340cc639aa134063913406639fa13056391368056391346805713477e0561386e405671de913406e91340cc6e913405cc7aae913406e9134066e91340567fae913056e91368056e91346805791d1345591de91345613480d55e913480d56134c7d056e9134c7d05713a2d4056e913a2d405739e93405688aa1340578813405678813680567be934056a81305cc6a81368056134a5d056a8134a5d057d1e13405613405d4d6a813405d4d703e134056134b3d55a8134b3d56134e2d55a8134e2d5613b9d405648140566481680554814680567a13405663e13405629d134056]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 123) (nx := s24_x_5) (dH s24_P 40 1878 [0x331e86e00e7a8080e1223320e03e54e1fafa7a4c1b1b5b5b994990e8337a99d9110e90e7a3399dcb7a3c111b1baaaa55ea3b1bfe06fe497a7a55995ea7499111e6a991990e5339d1995e133dcb90e11efe08fe2e15a6a6a115a1e11afe16fe291155996c35a551217fe9912fe12fe0e15116a6a1e12219fe0e4bb20e10e57a7a14e7a1a1add11dd13a3a7a115116a6a1d115a1e12218fe42efe405fe2d00d1e102fe101fe0e59dddd7a3d5a24d0094004201e77e20fee69d9ddd99666a6a337904fe7292c2693e60e39e49bad94e4d4403ee39d9ddd991e3baba2e64903fe4ba900fe9390eea66332995e05eaa9dd4990e1663322e00e1d0e01e10e5a4e19d0e5add2993882e51e91e62e10553ab3d60032d1e44e3a5540e3a0041e23a21e1a1e1b1e6a0e60e3662e30e60e30e40e0aaaa003eaa994e044d033100e70e100116b550220014fe4007e19b0e044002331e9011fe11fe0eea0edb99292d902eaddb9948804110e0eccc81e52200e35e07a0e038822e84e53e3b400900dcbc997a0e0992200e35e0885e703ee2de67030e06600d0d0334e0be40da0da4e4d44de34030e03300d0d0664e0448a08a0088923326e1d0e06e12230e011003e1991e00e11a21a20d0d21a029e1d114b5e122e141e1d03008a08a28a021e1001e1880e75e0442e1d00e12334e05a5a0993e12200e35e0558a08a0101e198802200e33e010,0x2044dd41e21e51e411e1ad5e1a50e046fe0ca00ca0023fe0afe0ca9a02440e010fe00d110501e542fe553cfe58838fe27fe0c0e524429a5540e5155d110e5d0400202000e5025fe0e50050010100d0d57c026fe05055045fe43fe002442559a9a41fe29fe03bfe9a2b2e9a0ad011d15cfb9a42dd2002240fe3afe221e43e1ad550e42e20e0a3e1a055d440d1e00e204e711e1ad3e1a0e1d20022d55204000a00d55dd0d02d14b00dddd10dfe551efe6c1ab1210037fe1e20d0d0d04ee3ad2e20a8e3ad01a1a103a3a00e10011d5502200d41e09b0010dd1a1a1d3a3a0b1109feebeb10118b1e1d555c2441e3a0e0b1e100558a080e00cfe0e92332e0d110883e51c8ac0e52330e80e13e5d1151e0881e9a4885530300202003e510100d0d5cb08a8a5002331e92b2b34fe0e53e9a33fe81e9a2b2b1e9a1d19005005518a8a12b2b50e044881e722fe4c0ca0e744222e02ecad0e0d1100e40021e01000e50d5e51e7100d53c031fe054550e70d2e21e00e2071e04e75e1a1e20441e0d80046e82802e8ad0d808fe024fe10080bd1a1a1d0e11cfe7b7b0b0b1e1955923328e1000b2e01e1441fafa822fe30e80cfe8110e7a0e830e81e5aaaa550eaa4e87a7a511330cfe0e52e10e53882e50dfe80e1550e14e51152cfe51e10e8550e824422e12e81a1ad0e5d553a3a80e155110e3a442d00554b552e15d5d588d00540042e877,0x5e22e02e24afe007e3221e61e54dfe325e701ee2de6551e249fe001e31e25e43e39e41e54e448fe4401ee322d3990e21e30e802e833227e810fe1e0821fe100d0ca88fafa835fe4e877331e811001000e41e59441e98803e525fe05520fe08a2e5332e0111e51107a0ffe551b1b00550eea663320e7a11003e5017a7a045001e70efa2e70e42e0fafa2e53321e96e50bfe1008a08a8e5223377002e51e09c34bfe22afe34cfe20e80e081ffe0ca2e83304e8a1102e59111e95501130061e05e53ffe005a5a4e1d556a1e808089e5a3efe0efe5a5a110e5ad6addd6a80081e5a11d006a1e05e528fe000e15a5add05113dfe32fe11555a115fe16a10084e10e6d0e3d770040e10e58c10e55a050e12d01be75e23e6ae76e539fe725e621e4222afe1e40e1a220e4d0041e2d03e1a220e40e]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 100 = s24_d_6.length := by decide +kernel
def s24_d_7 := dS 170 [0x32d1340561913405613405c8613474d05671d13405613405cc639d134056134003d56aa1340561340566b913405613402856fa1305513680551346805639134056e9134056881340567b134056a813405648134056]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 100) (nx := s24_x_6) (dH s24_P 40 821 [0x92ffe8809fe974471e0aca00ca2e71e4770a9c0a200ffe0d020d830386b02e477447748879c0a0ad7e0ad0200efe022e574470e0a23fe0a0aaaaaab0aaaaddaa21fe881dfe5c7447701fe1e0a50057e402ee2de6422444e74e28e6377337e7dce4020271e37e70dfe4409ee39559955928a020e2a8c9e2a1120fe55cb9105fe121008a0e13e2303522400ffe0d0402a8c2ad51e1ac00e13d223822d882d8480efe842e828028c2a2adbe2a36fe30fe0e2a4ad118b011dddd10bfe884c3c104fe12100819b1e2a5e702ee210fe70e201ee6d0e2d8e71e27e6322332200ee40aee20bee342424e2a111ffe108fe14421e15e0a2a3e0ad2d2dddd2dd20e2ad2a2ad2e2a0e0a10afe11cfe103fe121d1d10c1e2a4242d0ddd0dd221e422d0e0ad0e0a20e0ad0e0a3e2ad2a2a72e2a2e0a2e2a0e17c107fe1442114b011dd112c0a10e0a1fb1e2a336336d88d886336d55d556331d81dd12e4abbae4a2e61e36648ab5d845118b5d5114abb4a336336d97add96336d91dd16331d7a1dd0e1bb5e4a02fe6e4a5a1e1d6d633d3d3667a7a6b9dd4911ac9dd114ad4a9e4d1d14e4d4403ee63366ae46633663e35e701ee21e3d00ee377338e75e23e637370e0ad0e0a0e30a0a010103310e0ad0a0a9e4a0a0a2e4addd0ddd0d2d733d3d3772e14b0d0110e0a323208a08a23320e1d0e10e33e1dd07ee1d0e1d0e11e32bfe0e1d0e10a4e1,0x47febe49228fe24e427fe4400ee322ae420e3d8e3d7e701ee201ee632e20a2e7d76e28e6225e344fe01ee4d2e322e54e426fe444a4e3d06ee31e2d0e301ee708ee207ee648870e0a9c3e0a29fe44088974470e0a24fe0a0a]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 21 = s24_d_7.length := by decide +kernel
def s24_d_8 := dS 6 [0x134055]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 21) (nx := s24_x_7) (dH s24_P 40 42 [0xddddd0ad0ad0ad0ad2ad2ad2ad2ad0a2add2a4ad4ad4ad4ad4ad4a0a2ad4a2a]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 538051486965795578
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (14757395258967641292,6,[2,3,0,4],false) := mkSlice (w := 2) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,4,2,3],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (4222189076152335,4,[4,0,1],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (57421771435671756,4,[2,0,4],false) := mkSlice (w := 2) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (1080880403494997760,4,[4,0,1],false) := mkSlice (w := 8) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (1229782938247303441,3,[4,2,3],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (11574427654092267680,3,[4,3,1],true) := mkSlice (w := 5) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s25_B s7_B s7_L (by decide +kernel)
def s25_Z : List SliceD := [(14757395258967641292,6,[2,3,0,4],false),(18374966859414961920,6,[0,1,2,4],false),(3689348814741910323,4,[0,4,2,3],false),(4222189076152335,4,[4,0,1],false),(57421771435671756,4,[2,0,4],false),(1080880403494997760,4,[4,0,1],false),(14699973487531969536,4,[0,2,4],false),(56294136361779,3,[0,2,3],false),(1229782938247303441,3,[4,2,3],false),(11574427654092267680,3,[4,3,1],true),(12249977906276641280,3,[4,2,1],true),(13889313184910721216,3,[4,3,0],true)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(3,[(0,1,2)]),(1,[(0,0,1)]),(1,[(0,0,3)]),(1,[(2,0,3)]),(0,[(2,0,2)]),(1,[(2,0,3),(0,0,1)]),(0,[(0,0,1),(2,0,2)]),(4,[(2,0,1)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,9,11,15,16,17,18,20,21,22,24,25,26],[0,2,8,10,12,13,14,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,512,2048,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s25_QM : List Nat := [1,4,256,1024,4096,8192,16384,524288,8388608,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 20 20 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[9,8,3,7,11,0,4,10,12,1,5,13,2,20,21,23],[25,6,14,15,16,17,18,19,22,24,26,27,29,32,34,36]]
def s25_d_3 := dS 20 [0x16d4b00d544b6fdd2d54]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 20 1 [0xda]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 2 = s25_d_3.length := by decide +kernel
def s25_d_4 := dS 57 [0x16d1300d554b146fd55394b00d4554b405d4d516d4b40554b00dd2d54]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 2) (nx := s25_x_3) (dH s25_P 20 14 [0x4a3a8004ad0080ca8d]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 6 = s25_d_4.length := by decide +kernel
def s25_d_5 := dS 158 [0x176e40551300d5cc5e4e14055391300d456166e4055e91300d45613405d4d616d1340561300dd2d55146e40554b100d455394b40554b405e85a84b40554b4d2d055b4e4b1455a4e4b10554b17fd055]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 6) (nx := s25_x_4) (dH s25_P 20 115 [0x1e022021e45e011e05a23e020ea6a4ad0023e03a40e01e180775a0e03a000e806d4400bad3e11e01e12e04e3002e1d0e00e1d2e0d7008877aa80338832e188770e32e13e81e010e01100e1]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 18 = s25_d_5.length := by decide +kernel
def s25_d_6 := dS 82 [0x71d13405613405cc61300d45524e1340563913405613405e86e9134056a8134056134d2d0564b14055]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 18) (nx := s25_x_5) (dH s25_P 20 205 [0x24e41e02e20e94e42e01e0a3e20e02e25b2251e4d1e45e00e2d4e2be604b03b0e22b005e61b6000e31e0331e72e0d330e53e09ad32e10b110029922006e11e73e050500d00e11e030e06a30e08ad0e3110e329922004e15e0fa1130d00e23e0a4e10d031e0a3e2d70e051e4d0e46e05a470e1a338031e1ad1a7d1d732e7d0d001e3d0e1a7a2ad82ad02a1e]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 10 = s25_d_6.length := by decide +kernel
def s25_d_7 := dS 6 [0x134055]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 10) (nx := s25_x_6) (dH s25_P 20 27 [0x1e9d2d21e9d99e5dddd0e922dd21e5d5]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 574199203047667490
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,11,15),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,6,[3,4,1,2],true) := mkSlice (w := 1) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (14757395258967641292,6,[2,0,3,4],false) := mkSlice (w := 2) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (71777214294589695,4,[4,2,0,1],false) := mkSlice (w := 0) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (1229782938247303441,4,[3,4,2],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (11574427654092267680,4,[3,4,1],true) := mkSlice (w := 5) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (16557098929935,3,[3,0,1],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (4222189076152335,3,[4,0,1],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (12249977906276641280,3,[4,1,2],true) := mkSlice (w := 9) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (12297641735351828480,3,[3,1,2],true) := mkSlice (w := 17) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (14699973487531969536,3,[4,0,2],true) := mkSlice (w := 10) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_12 : SliceProp true s26_R s26_T (14757170082422194176,3,[3,0,2],true) := mkSlice (w := 18) s26_B s7_B s7_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,6,[3,4,1,2],true),(14757395258967641292,6,[2,0,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(71777214294589695,4,[4,2,0,1],false),(1229782938247303441,4,[3,4,2],false),(3472328296227680304,4,[0,3,4],false),(11574427654092267680,4,[3,4,1],true),(16557098929935,3,[3,0,1],false),(4222189076152335,3,[4,0,1],false),(12249977906276641280,3,[4,1,2],true),(12297641735351828480,3,[3,1,2],true),(14699973487531969536,3,[4,0,2],true),(14757170082422194176,3,[3,0,2],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_12
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(0,0,1)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,5,8,9,10,12,13,14,15,16,17,18,20,21,22,23,24,25,26],[0,2,3,4,6,7,11,19,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,32,256,512,1024,4096,8192,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864]
def s26_QM : List Nat := [1,4,8,16,64,128,2048,524288,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 14 14 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[8,9,6,7,10,0,5,1,11,12,13,2,3,4,14]]
def s26_d_5 := dS 17 [0x1357e05513474dc85]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 14 10 [0xe01e1010e011]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 2 = s26_d_5.length := by decide +kernel
def s26_d_6 := dS 70 [0x32d1340561913405613405c8613474d056cad1340561327e405609d1340561300d4056]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 2) (nx := s26_x_5) (dH s26_P 14 127 [0x301e3110111e31e82e142e00e43e01e92e4001e14a3021211d10e0331e83e100d3115e06703e0a00224e43e01e92e41e00e2334e03e670662e23a04e233003e10e31e01e82e10e31e01e32e03e672a662e23a2a4e2]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 8 = s26_d_6.length := by decide +kernel
def s26_d_7 := dS 6 [0x134055]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 8) (nx := s26_x_6) (dH s26_P 14 15 [0xdddd1ad1ad1ad1ad9e702ee]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 9870482984840921082
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(1229782938247303441,3,[2,3,4],false)]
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728,2147483648]
def s27_QM : List Nat := [1,4,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 4 4 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[3,2,0,1,4]]
def s27_d_3 := dS 9 [0x1374d03d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 4 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := by decide +kernel
def s27_d_4 := dS 16 [0x13474d0513003d55]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 1) (nx := s27_x_3) (dH s27_P 4 2 [0x4d]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 2 = s27_d_4.length := by decide +kernel
def s27_d_5 := dS 6 [0x134055]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 2) (nx := s27_x_4) (dH s27_P 4 9 [0x1d2d1132e0]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 12307463449386738892
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,3,11),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,6,[0,4,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,6,7,10,13,14,15,18,19,22,23,25,27,29,31],[0,1,4,5,8,9,11,12,16,17,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,64,128,1024,8192,16384,32768,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s28_QM : List Nat := [1,2,16,32,256,512,2048,4096,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 := dS 6 [0x134055]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 1 1 [0x22ee]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def stop_T : Nat := 62825881262841678
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,0,16),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[5,1,4,0,3],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,8,[0,2,5,3,1],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,8,[3,5,0,2,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,2,1,4,3],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,7,[3,2,4,5,1],true) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71777214294589695,6,[1,5,4,0,2],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (187647121205930,6,[3,1,2,5],true) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (264913582878960,6,[5,0,1,3],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3472328296227680304,6,[3,5,0,4],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689348813882916864,6,[0,2,3,4],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17361641477096079360,6,[0,1,4,3],false) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (361700864190383365,5,[4,1,3,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (5787213827046133840,5,[4,1,3,5],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (11574427654092267680,5,[5,1,4,3],false) := mkSlice (w := 5) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (12297829379609722880,5,[3,4,2,1],true) := mkSlice (w := 33) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (225176545447116,4,[3,0,2,5],true) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (280375465148160,4,[1,0,2,5],true) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (67555025218437360,4,[1,5,4,0],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12249977906276641280,4,[2,5,1,4],true) := mkSlice (w := 9) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (17294086455919964160,4,[0,5,1,4],true) := mkSlice (w := 12) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (5519032976645,4,[1,3,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (16557098926080,4,[0,1,3],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (88304527626320,4,[1,3,5],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (176609055252640,4,[5,1,3],false) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (187647121162240,4,[3,1,2],true) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (72340172838076673,4,[3,4,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (217020518463700992,4,[0,3,4],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (361700864106168320,4,[4,1,3],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1157442765409226768,4,[3,4,5],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3472328295419215872,4,[3,0,4],false) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (5787213825698693120,4,[4,1,3],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (11574427651397386240,4,[1,4,3],false) := mkSlice (w := 37) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (255,3,[1,0,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (13107,3,[3,0,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3342387,3,[4,0,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (150117696964744,3,[3,2,5],true) := mkSlice (w := 3) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (186916976765440,3,[1,2,5],true) := mkSlice (w := 9) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (211930866303168,3,[3,0,5],true) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (263882790727680,3,[1,0,5],true) := mkSlice (w := 12) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (14355442855575552,3,[4,0,2],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (2449995581255328256,3,[4,2,5],true) := mkSlice (w := 9) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (2459565875921944576,3,[4,2,3],true) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (3458817291183992832,3,[4,0,5],true) := mkSlice (w := 12) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (9838113388281462784,3,[3,2,5],true) := mkSlice (w := 19) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (13889101254044418048,3,[3,0,5],true) := mkSlice (w := 22) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[5,1,4,0,3],false),(281470681808895,8,[0,2,5,3,1],false),(3689348814741910323,8,[3,5,0,2,4],false),(18446744069414584320,8,[0,2,1,4,3],false),(12297829382473034410,7,[3,2,4,5,1],true),(71777214294589695,6,[1,5,4,0,2],false),(187647121205930,6,[3,1,2,5],true),(264913582878960,6,[5,0,1,3],false),(3472328296227680304,6,[3,5,0,4],false),(3689348813882916864,6,[0,2,3,4],false),(17361641477096079360,6,[0,1,4,3],false),(361700864190383365,5,[4,1,3,5],false),(5787213827046133840,5,[4,1,3,5],false),(11574427654092267680,5,[5,1,4,3],false),(12297829379609722880,5,[3,4,2,1],true),(225176545447116,4,[3,0,2,5],true),(280375465148160,4,[1,0,2,5],true),(67555025218437360,4,[1,5,4,0],false),(12249977906276641280,4,[2,5,1,4],true),(17294086455919964160,4,[0,5,1,4],true),(5519032976645,4,[1,3,5],false),(16557098926080,4,[0,1,3],false),(88304527626320,4,[1,3,5],false),(176609055252640,4,[5,1,3],false),(187647121162240,4,[3,1,2],true),(72340172838076673,4,[3,4,5],false),(217020518463700992,4,[0,3,4],false),(361700864106168320,4,[4,1,3],false),(1157442765409226768,4,[3,4,5],false),(3472328295419215872,4,[3,0,4],false),(5787213825698693120,4,[4,1,3],false),(11574427651397386240,4,[1,4,3],false),(255,3,[1,0,2],false),(13107,3,[3,0,2],false),(3342387,3,[4,0,2],false),(150117696964744,3,[3,2,5],true),(186916976765440,3,[1,2,5],true),(211930866303168,3,[3,0,5],true),(263882790727680,3,[1,0,5],true),(14355442855575552,3,[4,0,2],false),(2449995581255328256,3,[4,2,5],true),(2459565875921944576,3,[4,2,3],true),(3458817291183992832,3,[4,0,5],true),(9838113388281462784,3,[3,2,5],true),(13889101254044418048,3,[3,0,5],true)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(0,[(1,1,3)]),(0,[(3,1,3)]),(2,[(0,2,3)]),(3,[(0,0,1)]),(0,[(2,3,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(3,[(1,0,4)]),(2,[(1,0,2)]),(3,[(2,0,4)]),(0,[(3,3,4)]),(2,[(2,0,2)]),(0,[(1,2,3)]),(2,[(1,2,4)]),(0,[(3,2,3)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(1,1,4)]),(1,[(1,3,4)]),(0,[(3,1,4)]),(1,[(2,3,4)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(2,0,1)]),(1,[(2,2,4)]),(2,[(1,0,4)]),(0,[(1,2,4)]),(3,[(1,3,4)]),(2,[(2,0,4)]),(0,[(3,2,4)]),(3,[(3,3,4)]),(0,[(0,0,4)]),(1,[(0,2,3)]),(2,[(0,0,1)]),(0,[(2,0,4)]),(1,[(2,2,3)]),(0,[(2,0,2)]),(9,[(1,0,2)]),(0,[(1,1,2),(3,1,3)]),(27,[(1,0,1)]),(5,[(0,3,4)]),(2,[(1,0,2),(0,2,3)]),(2,[(0,2,3),(1,2,4)]),(2,[(2,0,4),(0,2,3)]),(2,[(0,2,3),(0,0,1)]),(0,[(1,3,4),(0,3,4)]),(0,[(1,3,4),(1,1,2)]),(2,[(0,0,1),(1,0,2)]),(9,[(2,0,2)]),(0,[(3,3,4),(1,1,2)]),(2,[(2,0,2),(0,0,1)]),(0,[(1,2,3),(1,1,2)]),(0,[(3,2,4),(1,2,3)]),(5,[(1,2,3)]),(9,[(2,0,3)]),(2,[(2,2,4),(0,0,1)]),(0,[(0,0,4),(0,0,3)]),(0,[(3,1,4),(1,1,4)]),(0,[(1,1,4),(1,1,2)]),(0,[(2,0,1),(1,1,4)]),(1,[(3,3,4)]),(0,[(0,0,4),(1,1,4)]),(0,[(2,0,4),(1,1,4)]),(2,[(3,0,4)]),(3,[(1,2,4),(1,3,5)]),(0,[(1,1,4),(0,0,5)]),(1,[(1,3,4),(0,2,5)]),(0,[(1,1,4),(3,0,5)]),(9,[(1,2,3)]),(0,[(3,1,4),(0,0,4)]),(0,[(2,0,4),(3,1,4)]),(0,[(2,0,1),(1,1,2)]),(0,[(1,1,2),(1,2,4)]),(0,[(3,2,4),(1,1,2)]),(0,[(1,1,2),(0,4,5)]),(6,[(0,0,1)]),(1,[(0,3,4)]),(2,[(0,0,4)]),(0,[(1,1,2),(3,4,5)]),(9,[(3,2,3)]),(0,[(0,0,4),(1,1,2)]),(0,[(2,0,4),(1,1,2)]),(0,[(2,0,2),(1,1,2)]),(0,[(1,1,2),(0,0,5)]),(1,[(0,2,4)]),(0,[(1,1,2),(1,3,5)]),(2,[(3,2,4)]),(0,[(1,1,2),(3,3,5)]),(0,[(1,1,2),(1,4,5)]),(0,[(1,1,2),(2,4,5)]),(0,[(1,1,2),(2,0,5)]),(0,[(3,1,2),(0,0,4)]),(0,[(2,0,4),(3,1,2)]),(0,[(3,2,4),(1,2,4)]),(0,[(0,0,4),(1,2,4)]),(2,[(0,0,1),(1,0,4)]),(0,[(2,0,4),(1,2,4)]),(0,[(2,0,2),(1,2,4)]),(0,[(1,2,4),(0,0,5)]),(0,[(3,2,4),(0,0,4)]),(2,[(2,0,4),(0,0,1)]),(0,[(3,2,4),(2,0,4)]),(0,[(0,0,4),(1,3,5)]),(2,[(0,0,1),(1,2,5)]),(0,[(0,0,4),(2,3,5)]),(2,[(0,0,1),(2,2,5)]),(0,[(0,0,4),(1,1,5)]),(3,[(2,1,4)]),(2,[(0,0,1),(2,3,5)]),(0,[(0,0,4),(1,2,5)]),(0,[(0,0,4),(2,0,4)]),(0,[(1,1,2),(0,4,5),(3,1,3)]),(0,[(1,1,2),(3,4,5),(3,1,3)]),(0,[(3,1,3),(1,1,2),(0,0,4)]),(0,[(2,3,4),(3,3,4)]),(0,[(1,1,4),(3,3,4)]),(2,[(0,2,3),(0,0,1),(1,0,2)]),(9,[(2,0,2),(0,0,1)]),(5,[(0,3,4),(1,2,3)]),(9,[(2,0,3),(0,0,1)]),(2,[(2,2,4),(0,2,3),(0,0,1)]),(25,[(0,0,2)]),(0,[(1,1,4),(3,3,5)]),(2,[(0,2,3),(0,0,4)]),(25,[(0,1,2)]),(2,[(2,0,4),(0,2,3),(0,0,1)]),(0,[(2,0,1),(1,3,4),(1,1,2)]),(0,[(0,0,4),(1,3,4),(1,1,2)]),(6,[(0,0,3),(2,2,4)]),(27,[(2,0,1)]),(3,[(2,0,4),(1,3,4)]),(0,[(3,2,4),(0,0,4),(1,2,3)]),(1,[(0,3,4),(1,3,4)]),(0,[(0,0,4),(1,1,4),(1,1,2)]),(8,[(0,0,1)]),(0,[(1,1,4),(1,1,2),(0,4,6)]),(0,[(1,1,4),(1,1,2),(3,4,6)]),(0,[(2,0,4),(1,1,4),(1,1,2)]),(0,[(1,1,4),(0,0,5),(1,1,2)]),(0,[(1,1,4),(3,0,5),(1,1,2)]),(0,[(1,1,4),(1,1,2),(0,0,6)]),(0,[(0,0,4),(1,3,5),(1,1,4)]),(0,[(0,0,4),(2,3,5),(1,1,4)]),(2,[(2,0,4),(2,2,3)]),(0,[(1,1,4),(0,0,5),(2,3,6)]),(26,[(1,0,1)]),(8,[(0,0,1),(1,2,4)]),(0,[(0,0,4),(1,1,2),(1,2,4)]),(0,[(3,2,4),(0,0,4),(1,1,2)]),(0,[(3,2,4),(2,0,4),(1,1,2)]),(9,[(0,0,3)]),(26,[(1,0,2)]),(0,[(2,0,1),(1,1,2),(0,4,6)]),(0,[(2,0,1),(1,1,2),(3,4,6)]),(0,[(1,1,2),(0,0,5),(2,0,1)]),(0,[(1,1,2),(0,4,5),(1,1,6)]),(0,[(0,0,4),(1,1,2),(1,4,6)]),(0,[(0,0,4),(1,1,2),(2,4,6)]),(0,[(2,0,4),(1,1,2),(2,4,6)]),(0,[(0,0,4),(1,3,5),(1,1,2)]),(0,[(0,0,4),(2,3,5),(1,1,2)]),(0,[(0,0,4),(1,1,5),(1,1,2)]),(0,[(0,0,4),(1,1,2),(0,0,6)]),(0,[(3,1,2),(0,0,4),(2,3,6)]),(0,[(0,0,4),(2,3,5),(1,2,4)]),(3,[(2,1,4),(1,0,4)]),(20,[(0,1,2)]),(30,[(1,0,1)]),(0,[(3,1,3),(1,1,2),(3,3,6)]),(0,[(1,1,2),(0,4,5),(0,1,3)]),(31,[(1,0,1)]),(0,[(1,1,4),(1,1,2),(3,3,4)]),(7,[(0,2,3)]),(6,[(0,0,3),(1,2,4)]),(0,[(1,1,4),(1,1,2),(3,3,5)]),(0,[(1,1,4),(1,1,2),(3,3,6)]),(0,[(1,1,4),(0,0,5),(1,3,6)]),(20,[(0,0,2)]),(8,[(0,0,1),(2,2,4)]),(28,[(0,0,2)]),(20,[(2,0,2)]),(2,[(2,0,4),(2,2,3),(0,0,1)]),(31,[(3,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,6,8,9,10,11,12,14,16,17,18,19,20,22,24,25,26,27,28,30,33,34,35,38,39,40,41,44,45,48,49,50,51,52,54,55],[0,4,5,7,13,15,21,23,29,31,32,36,37,42,43,46,47,53,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,64,256,512,1024,2048,4096,16384,65536,131072,262144,524288,1048576,4194304,16777216,33554432,67108864,134217728,268435456,1073741824,8589934592,17179869184,34359738368,274877906944,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,36028797018963968]
def stop_QM : List Nat := [1,16,32,128,8192,32768,2097152,8388608,536870912,2147483648,4294967296,68719476736,137438953472,4398046511104,8796093022208,70368744177664,140737488355328,9007199254740992,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 228 228 67108863 38 26 67108864 (ofL [4503599694479361,17592186306560,68719477760,18014398777917444,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,288230380446679104,1125899923619840,4398046576640,17179869440,4503599694479361,17592186306560,68719477760,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[25,40,43,34,24,27,6,33,32,20,31,9,26,36,42,84],[166,21,5,44,41,38,23,39,183,113,35,2,85,82,70,78],[93,47,73,124,63,72,190,110,14,80,77,29,37,120,169,53],[86,1,52,8,22,215,224,56,111,75,98,163,3,108,122,133],[65,30,119,89,150,54,58,221,128,87,134,149,66,123,147,189],[103,48,135,148,153,180,105,139,4,76,125,79,116,143,178,92],[161,173,106,222,46,69,225,49,151,154,130,91,96,10,51,71],[204,206,74,126,168,81,117,121,129,17,55,57,7,50,101,59],[62,191,211,28,64,68,88,99,212,60,45,83,118,136,152,0],[199,102,127,104,112,144,181,210,61,138,184,11,131,140,162,94],[107,132,145,155,164,182,368,67,141,142,242,246,97,114,174,185],[235,306,395,577,95,177,205,234,239,277,278,279,286,299,319,337],[383,385,406,461,109,115,137,228,230,247,248,253,264,280,291,292],[297,300,301,308,320,354,390,414,156,208,229,243,244,262,266,282],[283,284,287,288,290,293,296,298,302,310,316,318,331,341,369,370],[379,384,386,391,415,417,478,546,231,232,241,255,256,257,261,263],[265,267,272,289,294,303,304,305,309,311,314,321,325,333,334,335],[336,344,352,355,356,364,367,377,380,387,388,389,394,399,422,427],[433,437,442,450,454,482,492,515,538,548,619,624,661,662,807,812],[844,1014,18,179,196,200,207,233,237,240]]
def stop_d_3 := dS 155 [0x8f0edb4008f0e2b4ffd9b0864189b9964008592b49b0859648c085964dc7cfd6462edc064dc70f0d4dc05964dc7038461d72838469085964f3d0596404d05964008590b4ab9bd1864e3d05964]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 228 2 [0x2cfe5a]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 19 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 1278 [0xdc14cfd65dc140f0d51008e8e65dc14038561d14283855a00852b55a008db655a9b08565980e1d5659856d40651008d0e6521d118602d540d418602d5ab21d11865ab40d418653088e8a253189b995535d30992545d30992559d11806540d180996530992b2561d730385c0d6c7325a961d73256cd870385300859db539b0859558b00859554800859654c00859653059db2559d1182855100829e6570082b4dcd7008655a0087965980596498008596500859796570082b259805962598028596510085965718282b25b89928625109908657a00859657008c0e657e7d2862578c086478c08625dc7064dc70086570f0d0849527d7008655a0086495008596495700838495dc70625718283849561d7286256c72838256b7284925750d28492534d778282505d778492527d7782825980595653690859553b0085965700858d653b05962530085901d5305901d25f3d305955f3d700865ecd7008655a0085b65008595b6539008596504d30595504d7008655a008e86500859e86571828e83856b728e825880085965700868d6588992862525d30992530085989530990b259c008595570080b470080b25718280b25ab9bd062506d731865ab73c18659a7183865e3d305955e3d7008655a0090865009085965bcd7008650e0d996254871838f85718693865186999625069996257010e62505e70625706964ad57e9d69625,0x31898e8a25da00a2b251aed06255a008db2b5300819edb53ffd9b085522d10e1d6510f0de1d651008d8e655a0082b45a00862b55a9b08645a09b0865980e1d6498008e1d65b1d008796595e0087965008e1d796510e1d38655a0082b25980e1d6250e1d796255a008282b55a9b08286598028e1d65da18282b25b838e28625]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 19) (nx := stop_x_3) (dH stop_P 228 134 [0x6ad5a2fe1c6a29fe2cfe29fe5a5ad6a70fe0e6a2cfe29fe2cfe29fe5a0e6ac0fe6ad6a5a5a2e6a5a6a7efe5a5afefe76fe7dfe6aa0fea0fea1febcd5a6a7dfe170fec0fe70fefdfe6a0a29fe0e26a6a70fe1e6add6a06a5afffe6a6ad0fefe2d1d2cfefefe2cfe0ecf21d29fe2cfe29fed76fe5ad7dfed1fdfe8efed6a8efebffe5a5abffe215a6adbefebefe21d8efe6a8efe8efe6ad0a0fed48dfe5a5a8dfe215a5ad]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 142 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1418 [0x26d8700b2579c0085579c00852679c182852670280b2506d730626ab73c0626ab23d70626abc4e70626ab58736267318093866ab7318626718090a6260bd7306269a7180a5269a7038626589a76259a7186259a71806269a7780626e3d73008565a300908563009085956bcd73008567009086570090862671809286269a71828526fc710086673084d89571058e6266c81d7062681d778049267fed0625f4d484061a648141838f86740b5d62630e0d9952648760d0626c0d487062648770d0626487180386630d487062648099625481809962670e0d6257180e0d6266a2948702629487038264870bc626a958487626a9487186264870610d26487061a5487061a26487038f826487186f8266b487062648750d0626dad778062670b5d6257780b5d626a94831d70264831d778026480dd70626487064ad5487e9d0626487780f5d2670e0d56261958487626194871862648705c626a6d7062548706ba26487186c8264874dd0626487084d65487070e62696d11806519731811d267305c11d2648bbd706263b778062614068e626141869386614010e62626d731852631869995263069995266a7069626706938626ab70696267008d696265876962571869625718069626a9706962677806962631d706962670696f5d26d97069626718695626acd7069626fc7069626487008d6267318041e2673180c4d26d870c4d25,0x7018d625730e810d2604d73008565a30085e863008595e86bb7318e8267028e838267008e8657008e862671828e862677828e825e6d7318026730698d2688700a62688309962688d8703866730380b26730598d2688300859567300868d5688399285268870086588700862688718286268877828626a9887052d2688778052d267052d0b2525e3089253099892525d73180267308988d2673008895730088926731828892673089ba26731889c82673089382639c09952673088d0b26731800b26737800b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 142) (nx := stop_x_4) (dH stop_P 228 357 [0xaaaa11104fc4fe212103fd102f1c3fe01fe22d11ebadd99d01fe1e1d01fe01fe1101febaba0ca2212291fe0faf5a2200c1fe0fbf0f9f0fef6a591fe6ad1e6a90fe211d10e6a08ffe0d71fe23c125a5a3e11e022caca0fcf0faf0d01190fe26a6ad8ffe0ca4171fe00faf220171fe020d200e20220e3a001190fe26a6ad8ffe071fe11dd0e21d221e0a2fe22a1fed43ccaca44d170fed426fe5a270fe414d110ecbbc115a5a10ca0e5a205fffe5c0fe212557efed0eeffefe225ad2e226fe26fe11dd1d5a126fe026fe6a6a0e10e3f0e3f01010d9f0e5a0e2176fe40ecf2215a5a144176fe12a7dfe24caca5abffe0fdfe5a0ecf000e5ad414411476fe4d0caca110e011001012a0fe8dfe01011eaa00bcbc11771e5a1e30e1befe5a7dfebefefdfebffe7dfe0eaa0e15ad1e12e5ad10e5add2d15ad1d016a6a0e3f6a6aca00]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1419 [0x804926711b186267182d06267131838c86ca711862673008db578b00855dcd73008565a30087956aa13008596c8d10085956130085966983059559830085956483008595634c008595673008db2678b0085269830595269830285956f4d73051a67318288a2678b18285260c7182852613c18992856b83992852613099085622d7100866710f0d08669870086570087965ccd71008665a1008651008596571008596671008386698700862670087962610085962698700828665a1008286610082859661028596267170d28626711828386630d7128626b871828626718c9286261189928626109928626297128382671bc286266b71286267150d2862605d717862666d778286267178008667a7008657a70086267a587286267a7182862678c2862570283849267008649570086492671828649266c72862577828492531d710086631d7178282615e7106269870085665a100856610085956671182853866b71285263b300859567300858d563b30595263b7008653b70086263b718286267300801d57300801d2673182801d26f3d7300856ecd73008565a30085b563008595b5670085b6570085b626718285b62617d71008663930085956397008653970086263971828626731b18e8267382d0e82619cb731826cb7305c2673180e83866b730e8266afb73026fb7303826fbd870626cb7038626cb7180626cb7780626,0x40d3180995630998a25309958a2638b0995267308aba2673188ac826b83995c82645d7318026b8aa3099262cd7038626b8700a626731802b260c718062613c180996610990a626b83099626f4d73061a67131838f86ebd7780626d3dd870386629d87103867a3099626730e7d62673188c626d8708c6267360d04926c0d7304926731803849661d7306266a6c730266c7303826a973184926a927d7302673010d49266b73049267350d0492634d737802627d737802634d730626d870384956cd870626d877]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 142) (nx := stop_x_4) (dH stop_P 262 478 [0x142fd548fe48fe0e0e3f0e01fe6a6add1fed1fe6a0144fd6a226aadfe020d1fecbca0e5adacfebc6adacfe5a6a96fed5a212476fe0122ca2abfe142012284fe5a49afea5fe4cdb1fe1119f0e2d13df93fe5ad12281fe280fe27ffe3c113f410d9f225a5a13df4ebcd020042299fe0e26a6ab0fe2299fe26a6ad0fe22133f77fe6a83fe6a83fe6a139f138f6a6acdfe112f4e6accfedddd111f6adaefe0cffeaefe098fed97fe21246aadfeadfed0a6a56a96feacfe52cfe2cfe2a16a1a9fe29fe6a17a2ad2cfe29fe5a0e6acdfeccfe0e6ad26a10e6a26fe26fe2e6a226a6a0e1d77fecbfe6a6a183fe0e7a6a6a82fe6ad6a7efe2a2a83fe2e6a2a2a127f11df47fe47fecbfe6add6ad6ac1fe0eef4a16a6a47fea7fe6a15a5a098fedaa0cb0d5a6a97fe20e12a6a6a92fec8fec5fedd10ef1a5fe6a96feddd5a91fe81fe80fe114f0e126a10e6ad0e2d2295fe10e6a0494fe14d11dd100a7fe4a5fe93fe80fe22d1d0e2d2e1ddd2dd40dd80fe2d9e1dd1d1d1d6a6a0e10112f0e23a6a103fa3fe102fdc3fec2fec8fe10df0ad0f9f10ff6a0a10ef10cf6ad1190fe22d126fe26fe0e6a0d8ffeaa5a71feaa1190fe26a6ad8ffe0d5171fe5a4fe55c7fe212c6fe56a92fedc5fe225a1d221126fe26fe1ddd5a126fe026fe64fe6a1a3fe6ad0e20e3a6a6a04410429fec3fe7ac2fe5a00caaa2120]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1492 [0x70d28626a811828386630da8128626d0d11828626b8418282b2646db81828626dab81828626b8a818286261418282b2633e18c928626b2d18c928626b84c928626a818c92862629a81283826a81bc286266ba8128626a8150d2862605da8178626a81780086647d10086514008c0e6614e7d2862614d7d0865148c0865148c08626dc14065dc1400866140f0d084962a1008649698400864961400838496dc1406261418283849661d14286266c142838266b142849261450d28492634d1478282605d147849261b7d0086514fd00865bdd400865ddd4008652a100821e66b1d100856698400852b6984008db669849b0856636d980085665a9800856698a800856656d14008662a10086f869840086f862a106f82698406f826a8118285386147808f8544d1428256ba812852657d1008651400858d66f3d14008662a10085b669840085b661a7d0086563d100865140a0e6513008d0e5604d14008662a1008e866984008e866141828e83866b1428e8261d1d0086513c418602d621d10602d2640d40602d26a1d1008651400868d6614041d08592e14041d26140080b5140080b261418280b26cbd103a6521d103a6540d403a65ab21d10626ab40d4062606d1341866ab13c41866b84090a6269a141838664a9a118626b89a418626e3d14008662a1009086698400908661c1d0086535d731802664e31808a2659d1318056,0x98409b086636d98008655a980086598a8008651400838d5140082b586d0087965c2d0087965c2d400879662a00879652a4008796600879b4d651c2d008652a10087966100879b4d66984079659840087966a800879657400879664cd1008651460d0865a8100838662a103865b1d1008626984038659840082b269849b0862636d980086265a9800862698a8008626140082b2686d00879626c2d008796262a0796252a1079626984079626a8008796262a22d102866b1d100828669822d4028669840082838d6984008282b69849b08286636d9800828665a98008286698a80082866140082838d6a81]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 142) (nx := stop_x_4) (dH stop_P 327 562 [0xd8fe226a6a1147fe47fe77fecbfe47fe776a0e3d8fe77fe1e47fecbfe47fe3cccc2a83fe226a0e12e6aea2ad77fe4a83fe47fedcc220e16a6a222e6acc6a6acc723b3b47fe77fe6a6a147fe47fed4a73e30ecc3e32230e25ad72e33e5a0ea72e35e5a0ac15ef0accbcb15dfdcbcb98fe0d00aefeac15cf0cb776a0e3cbcb15cfcb6a6aeacbcb0ecc077cb0d2e32a6a2e35a75a6a15bf5a0e315af5a6a159f5a6ad6a92fed97fe5a6ad47d7fe157fd96fedadfe7713e7116a16acafeabfe31ecc0e26acccc0e195fe6a6a0094fe1e2aafe2cfe2cfeb3fe2d19a2cfe12cfeb3fe2cfe9a2cfe1c9fe234a4a6a6ad29fe29fe6aa9fe2cfe29fe29fed2a82fe2cfe29fe29fecc6a782fe153f5a5aa7feda6fe0e9152fa5fed119f93fe81fe80fe7ffe114f2a9a6a0e12e70e20e71ecc0e20e30e185fecccc6a7d6fed5fed4fed6add112fd337a7a4ad3fe1fafa7a377d3772a33775a33771312e31134e13e3116a16a10ff5a5a4efe4efe1a4fe24a4a6a6a5a6aea2a92fe5acccc6a92fe2a4a6a0e11e3110e30e114cf1104f234a4a6a6ad2a103fcc6a7103fc3fec2fe2a9a6a0e14b2fe14afdd3e3116a16a0fef0e72e106acccc0e190fe6a6a008ffe71fe111eaa111eaa1e1149f0f5f148f0f5fa2feda1fed46a70fecb0cb5a5a4efe4efe1fffe724a4a6a6a0e5af9fe2a7efe5a0ecc6a37efe2a4a6a0e10d2fe9d143faffe0a0a,0xe5acccc6a3165f2cfe29fe5a0e6a47fe2e6adafed9fe2e6a2cfe29fe5a0e6add6a77fe0e6add0e6acdfeccfe2e6a2cfe29fe5a0e6add0e6a14e6a46e76a6a0e26a6a9a9a6a6a0e299fe6a6acccc147fe47fe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 907 [0x140f0d51e5b840f8ea4d5b840a4d09e26da3188ac1e26da308ab1e26da35d318026da300a8a26318078e8a26da308aeb26da8b00a52613aed0526da3188ac826da45d318026d0d100a62646db800a626b8400a2b26dab800a626da31802b26b8a800a6260cb2d1806264a0c0c9626d0d30c96264a0c10626b80c4062621d10bc6540d40bc65b8dfa1061a621d1061a540d4061a5fa141838f86a8131838f8615d13438f8615dca1462613028e62629a8d81038613460dc3d26d8140c3d38621d10651d540d40651d561d1340386c0d6c13426a961d13426fa778049266cd8140386a811b18626a8182d062621d106ba540d406ba5a8131838c86a8ca118626984008a4d5984008db2b65a3008db55a30085db65a39b08555a309b08565a8b00855b1d300879565a3008db265a8b008526b1d307952698400828a4d65a300828db65a39b0828565a8b00828569856d34056da318288a26da8b18285260cb2d182852622da8100866147e00865c5e400865d5e40086582e10086572e400865400839e65a810f0d08662a10f0d652a10086f9e6b1d1008653dd1008659822d40659840f0d65982a0086598008b4d6598400838d59840082b598400862b6984dfd08659849b0865]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 142) (nx := stop_x_4) (dH stop_P 361 306 [0x21e30e241e80e4efe771e5a40e8548fed48fe147fcad2fe6a6cfe48fe48feca9147f6a6cfedcfe144f0e6a6cfe6a6cfe06ad7fe0dd1fe6acbca0e5acbcb0cb32e13be148825e1152f9afe84fe1b1fe13df0d5e171e80ecc22e6acc6a716ef50e6a168fd6ad6ab0fe2e6a85fe6ad6fe50e6a166fd5fe0e6a13bf6ad0e6a55165f50e6a168f85fe0e6ad0fe2e6a9bfe15efcffe15ef5a756a15bf15af56a15bfd3fe56ad7fed7fe2cfed1c12e70e20e71ecc0e20e30e12e30ecc0e30ecc331e6a131e13329fe6a1d4ad72e329fe29fe0e30e29fe1e7a29fe2a6a6a9bfeeaea2a2a331eea335a5a0e75e2cfe74e329fe29fe22e29fe71e30e6a32e6a776a332ecc30ecc775a3e76a72e6a2cfe29fe5acccc6a6acc7722e6a168f6a6a2cfe32cfe29fecc6a7167f2cfe3e30ecc36a30e6a2cfe29fe5a6a6acccc0e6a1130e6a166f6a6a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 540 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1475 [0x8140610d274814061a64814061a274814038f8274814186f8276b48140627481450d0627dad14780627140b5d62614780b5d6274847d0625140e0d56271958481462719481418627481405c627a6d140626481406ba274814186c82748309952648318099527730e0d52673180e0d52719584873527194873185274873055c27a6d730526487305ba274873185c8276a4870626487038626584870626487180626294870626a9487062648706f8264877806264831d7062648706f5d26487ded06264870538627d94870626584870562748718056272948705627487780562719487062648706c82648fc706264873084d564870f2d626487178062796d1318056195d41806696d1062549d140386614030e6267308c526191341811d2713405c11d27d973011d2673180511d271973011d2648bbd14062748792d06263b147806273b7062514048d6573001d2526d134185276a1406962714069386273bd14062614020e626ab1406962714008d696275814696261418696261418069627a9140696271478069627d914069627141869562754d4069626a81069626d97306952726d7305267305a1e265873695267318695267318069527706962570695626acd73069527fc7306952774069626710696264814008d62748706962613418041e27134180c4d27d8140c4d265bd7318052724d73180527730c4d2524dd870526,0xd87009626589a735269a73185269a731805279a706257300908567300908527731809285277009286269a7028526713780d5d2774dd130627fc71300857fc71028627fc7308926710fd06267300931e26713084d66713070e627dbd7106268873084d56730f2d892694e73052684e1305262981d71062781d7178062781d706492681d31d1062681d700962673fed052671000e626481460d0627c0d4814062748403865ad27481470d06274814180386730d48140627484180c9627140e0d62614180e0d6276a2948140272948140382748140bc627a9584814627a94814186274]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 540) (nx := stop_x_5) (dH stop_P 228 1402 [0xcaca4e2ad110eca0e0fefe3e00ffeca002e2ad2a21e2a122d2d0eca7e00ecf5a5a112e5a2e12e02e11eca22e2a222e976fe42e241125e9a4fe13a4221c6fec4fe42299ca7dfe0d220e3afe10e2100443add220e90e3ad442e27e9d0e2144d1e21d11221e93e10e2acaca2e2ad22ca00eca0bffe1e06cca0011103fca10a0a2e48fe0e11e0a2e2ad2a1122d2e2a1eca0e05e10103c3c13e8c3fe82e11e3113111e74e10e5ac3fe4e5a2e12e1a5e2ad773130dee00e70e2337e5a1e7be5a2255229e0c2fec1fe0e90e23e940e2aac2fe92299ca1d2e10ecad200e22e0b0fef0e73e5ad2212e02e16c0e191fe880faf5e5a122d07ee06c3e02e722315ee5a5e51e90dee00f9f871fed1011e80fbf3b010f5f111e5a1e72e5a0e4efe1e14e74e5a3b7eaa1a2fe81a1fe3eaa70fe0e5a4e15ad1e12e5a4efe3e5a2eaac0fe5a5a110e5a4ada01fffe17efed120eef76fe40107dfe7e5a6c000eaa3c9e5a6c00276fe3a0f9f10e2991e11eca20e3aaaaa5e1993e3a70fe3a3ecb4e1daa11551eaac0fe7dfe7ecbd155fffe0dd5a5ad2eaad1dd15a5add1d1d4e5ad0d0fdfe0e6cbffe110d5a5a903e3ad0e3a4e9d1d05e5a4a04a04e4a2e5a0eaa3c1e5a2eaa01011e6c0e100e13e0befe13a3a2eaa22d5e5a2eaa03a3a0e17e09a6a6a28efe04a6a6a1a0fe008dfe1e06a6a0ad446a6a0aa0fe442443a3a44d1e68dfe14ee0d201e0a,0x1eca3a3a53e6a2eca77fe3a3a0e0a2e6a2e5d52e3a55998e01eca0e03ecb1eca3e00a0a1e02e3a2e0114a0211cbfe023c0d0d6f221e5ad22d5a5a0d5f0eca0e5a42fe1e21e10e20024e5a1e2ca01e23e5a0e25a5a0e2aefe221e1553e9d24e02a2a13c2a2a220e0100e1000e16e5a296fe801daacfe85a5a10e5a1e8177127f10197fe10e5acafe880fbf29babfe41e71e5aca1aa211e71e03b1e5a773e1aafe5a5a10e5a4efeda5a1c9fea9fe89ba8fe3aaaa9b0182fe10111df0e1daa7fe880e40edaa6fe1e8d2e2a5fe9a11e70e10e2fafa01119f1e3497fefa93fe884dfa481fe1480fe8dada3309ada017ffe801114f811e71e0aaaa771e1113fd110112f4e2a772270bee048fe48fec7fea4fe11dac6fe88aaaadada92fe0e83eaac5fe90eaa5e048fe48fe1a3fe33fac4fe11eca95feca2a1eca58ffe0a0a094fe90fe5adfe22e1aafec7fe4ecb55c9fe5da4fe11c6fec2feaaaa92fec1fe1eaac5fe221e91e0aa3fe01c4feaa40e2a9fe22e5a71fe2a0e2d1125e5a2440e20e2acafea8fe93fe1d17ffe00ee5a0f5f40e111df11e5a70fe15a5a1d2217e5a2ad10e2aa7fe81fe11d227ffe7e2add3e5ac0fefffe2e5add5a5add22e1d4413afe0e10caca2e1dd2122111f1e27efed440e23afe20caca0022660e212a2a11dd22d221d110e21ca1104e1221d44d1122c8fe10cfca0ca01191fe0eef10d0dd102a2add0,0x2e20e4000ebc3e20ecb1184fe40ecb442e0a0e11eaab1fe4aaaad0ecb0e0a10e4551e0a113df99fe0200a0e5244dd144dd122d2ebc220ca1100eaa2e20e01e6c26c6c225d11e26fe1e1cffe3e2dd1d51126fe26feaffe00a40e26fecefe99fe11dd4e202e1d223e010d8f2e3ad000a5e23c3c0104f2001133f6a6a1d1e0155991e00e9caca2e51e92e00e11e2a2200e202004eca1e2552e00eca3a3abc0e16a16a0e1103f2e6a5eca01102f2a2a00e10caca2a2a0e22e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1438 [0x730085b56730085b5277318285b52770285b62617d7130085717d71028627393180995273973038627395873062739731806273929730627397378062739d8706263958b97352739b97318527397383d0527397300856397300852739731828527397028626730f1de8266bd73180527d9fb73026fb73180527739ed0526195873e826197318e82619fb730267305ce82613d730e826731b0e826fbd8730527d9cb73026cb7318052719cb7302673018d5266a730e826730e83826730e83862773180e862773780e82673780e8627fb730626d870e8626cb70625b973185e827a9730e826730085e86730085e827bb730e8267318285e8277028e8626887305eb27887300a527883099526887305ba27d988730c8278873185c82788aa7318027e6d730256a8873062788730386278873180627a988730627887378062788d87062673060b266a887305278873053827d988730627198873062788d870562788730085688730085278873182852788d87028527887028626887052d257308925d8d7308926587308926731808926d8730892625d73025730890b26b97308926730288926d97308926731805892719730892673089c82673089626739c1805277300b2573050b26d879c052679c0285267318090a527da318095265873180956da30095267300938627ab73062658730962673180962673180096277378009627,0x1300859567130085957987300852773008795271300859527987300828575a130082857130082859571302859527713051a6713051a27bb71318527713185f827b87318285277318c9285271318992852713099285277102838627ec710626b0d71028667100865710086267100828667100828627587128626711828626711802862729712862671782862671780286277a702862670286492631d7102862771028538277100856671008562771182856277178285263b73008563b730085273b7318285273b70286267302801d26]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 540) (nx := stop_x_5) (dH stop_P 322 1683 [0xa2eca16bf2b165f5515cfca50e0a55153f44156f44ca4b3fe0ca4416ef144d5e005ee97e022416af40169f0d5a19bfe0d0d85fe445a223a142f1161f06d6fe291fe5ad000e64fe0e3a1e0d5fe2022e025a5ad2e122d6fe201e90025e0200d154f224421e3a0e40e211dafe3a6a6ad1e6a159f0e3ad1e1d4fe1e6ad9fe00ad7fe04d3fe419bfed157f414cf42211dd1661d1d5e0b2fe2002e10e05e5a1d1d04ee0d0045e05e51e60dee00e5990e21e90e4112e21e5d52241e3a2e10e51e3a4e11e50e3a4401fe01fe40e3a21e41115bf85fe01fe157f20205e5d01fe5502e2d5fe20020e02e201fe1123e5174fe74fed5e003ee903e9244d25a5a90e12201fe120b0b201e92e03a3a7e0101fe4e1442e21e11e015511dd3e3ad0020e0b2fe2e24e00e90e25e94112e21e5401feb3fe0e42299ca3a01fe661e2993a4420e42e21e9144d2e3ad115e21e9244d3e03a3a2201fe12200e90e20e3a5e085fe0e4114cf020d25a5ad15a5ad122dd5fe2e092e0b2fe03ee025a5a92e1220b0b03e23a3a9e0d221e0a1e11e011dd11d1e0d24e026fe26fe526fe26fe143fd1fe0e27fe0a0a2b557ecb3ffe3ffe0a0a44550e10e0a2b0e0a3ecb0e27fe0e0a5e00a0e04d1d2fe2449afe146f144f122d22d2ca22d1e12eca11d2e484fe114ebc2e14d44d4115a5a41e26fe44b1fe2eaad0ebccbcb0ebc15a113dfaacefe020ca1db0fe202,0x6a6ad11194f224d126fe11d4fe1e6a88fe0d193faaaad3fe51195f192faaaa14cf15a5a11dd2e21d227e0b2fe1e26c6c0e015511dd3e3ad0020e0b2fe2e24e02251d111e26fe18df2e23e1ddd5126fe26fe2118cf000a426fe64fe178fe99fe3e2dd0e200e1d2202e10dbf00e2fe6a1d0e0100daf5ca20e40440e3a446a9cfe020ca40441e3a042203c3c03c3c220e01e26afe6afe3e241e014422188f21e6ad0e20e3a1e6ab9fe00a0446a9cfe422dd0e23ad221e01e241e3a00447e1baba01fe01fe990a544991e21e901fe01fe86fe49901fe990a544290e10e011222e13e90e17a7a1e3a110e3a441140e01fe11dffe47a7a47a6e01fee1fe92e1993a0e01fe110e426e3ab8fe422baba2201fe1e27a3a3a001e01fe2e21d0e3ad03e3a20e11e01febaba17df86fe4220e9aa1e0a0e42e2dffe24b6fe00aaa211d99111ecad21e0b01e2aa992eaa3e1ddfe92e19986fe1eaa20ebc0e201fe2e2445a1e487fe01fe01fe17ef5eaa173f1ebc2492244defed01fe401fe01fe911b6fe6cfe020ca11d01fe12e01fe1e1dcfe1e10e3c0d9f0d9f129017af202dd1117df11e3a2e90e011990e10e91e2d1ebc3e20efafe244d144d122d06ee9d3e9401fe0101fe3e12c2cd2001e01fe2e2d223a5e1b5fe22babadd23a9224b4fe00a1174f12211e2c3a20223e144d16cfe2d1e2dd0e142292e1d11d22e1baba000e21dbfe1e21e,0x2a2add1c5f19dfd189f175f1e0dfedd6a0dfe6a167f139fdd1c4f0dfe0dfe6a6a47fee9fe01d4fdaaaad01c1fcb0a01c0fd0a56a1bff1d3f20e122a2a1bef6ae3fe0a1bdf19af18efd0a0dfe1bcf198f0a11d2e3a1e9a010aaf174f441446a1b8f89fed4d4411b7fd5d1b6f0ad5de7fe50a165f1c3f44e8fe1b4f1e6fe1a8f015a221e4aeaea220e11e01e211225a3e12a2a10e2aeaea2e2ad22d1221aef2a2a09fe09fe11adf21a7f0e2d6ad16a1dafe1cffe111a2f222add2add2a133f112a0eea22a2ad114412a2a09fe0e12a2a6a1acfe4fe0d0d0d9feaffe4e2ad01c1c1e22a2a221e09fe0e2197f1118df0e1d0e1e2fe112add4a4a12a110e09fe88fe18cf010d11e5fe1e12a2a1d0e12ad2a09fe11de6fe2a2a6a6a1aaf1a5f195f78fedd0e2ad1c1c09fe12a5a9bfecefe010d2d1e13e9ad122e11e2dd112d221a3f1e2d2bbfe29a9ad114cfe191fe161f20122dd0e2dd223e01e241e2d10e00e2d1e2dd193e14411dd3e1d21e10dcf00d9d00d101019cf2b173f0e0b221e3a1e0b188f22b5fe0e2d1e3a222add9a9a22a2a3a3ab9feb4fe00d2b9cfe6cfe1e2d2b2b222b22dcfe1e22b3a3a29a9a11197f2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1476 [0x406267308a25b87305eb27b87300a527731808a267318058a27738b1805270c73180527da30c9526130995eb2713c31809957130990a527b830995267131b1852771382d0527aad7305ba27b873185c8271318995c827ca7131852762d7305ba2762d73185c827b8aa7318027aa13180992771360d0627c0d7130627d3d730386277303865ad2771370d0627713180386730d71306277100a626711800a627b87318062773180c96271309962613180996276a2971302729713038277130bc627a958713627a9713186277130610d27713061a6713061a27713038f827713186f8276b713062771350d06277178094d62766d737806277378080e627d8710386629d8710627d8717806277a730386277a587306277a731806277a297306277a737806277ad8706267308c6266a7304926730384926730386492773180649276c730626a973049267378049267378064927d87064926a931d71302731d713780270dd7130627713064ad6713e9d0627713780f5d27d3d7305382771370d0527713180538730d7130527d9297130277130bc5276b71305271958713627197131862771305c627711b062671306ba27713038c827713186c827ca71062629d87105277a730538277a297305277a737805277308c5627a9587135277130510d27713185a0d2773078d25b973078d26987300856730087956ccd713008575a1300856,0xb83403a5606d1340627c6d1403a6612ed403a6623d1403a66fa1403a66164d403a6613c403a66ab13c40627ab23d140627ab5813462713418093867ab134186274a1318096271418090a627b83418096270bd134062713c1d780627d81403a664a9a13185279a14180a527b89a34185279a14038627589a146269a14186269a141806279a147806279a74062617ed40626c6d140626e3d134008572a1300908579834009085713c1d0085614009086614009086271403a2866141809286271c1d0286269a14182852742d40096261340681e67b140086607d3406261340581e68bd1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 540) (nx := stop_x_5) (dH stop_P 478 1179 [0xbfca95fe2a0eca0d1b6f2adbcdca94fe2a9fe21fbf1b4fa8fe441121b3f82fe111df3a10aaf1f0fa7fe41e5f42201eefa6fe211e3ad220e1a5fe2e214a4a212001119f41fef2493fe4d1ebfe481fe1b2f1edf80fe20e6fe02ecfe017ffe0ca2113c114f921aff0911114f10d212441fbf0e21e8f22d216af22a2a2e1c2e5ad02111e6f0222a2200e4e5fe20146a1aaf020d1f8f0d42203a1e9f2202113c220e01e26afe6afe3e21f7f1e0211d1e2d090e041e11a9f14e0221f2f3eaa22ebc0e2d0e244225a5a41f4f1f1f4decfe1e8f3eaa41eaa1a8f3ebc25a2defe0e4d41f0fd22ecfe1b6fe1a5f020cadd20e11e7f140e11a4f11cacaccfe110e00e191e1caca0e1d110e23e1d21d20220e10e21e1dd1d221e6f2e11a3f1e11e3cdcbfe12d17af202e2d40e2d22d0ebc5e20efafe111f220bbfe99c8fe113c3c10ff0201bcbc22a2a24c0e24c210ef5e4c20220110df221010cf0aaaa400e3a1011e3f119cf587fe44c4c0551219bfb7fe1a4fe3a10aaf4c6fe41e5f40e3a92fe3ad0e2d0e0220e3a00e20e09a9a1201a3fe41e3f4d1ebfe4c4fe1d1e21e4a122e90e10e0220aaaa403c1e2115e20e3a11178f45e51e90dee0101fe4e1552e21e11e050e6a1c9fbafe0e6a1daf1d9f0e6ad26a10e6a26fe26fe0e6ad3e6a226a6a1e11c8f2e2dbcfe0dfe1c7f6a0e0dfe1e2aeafe9dfe6a6a176f6ad6ad0fe1e2a0dfe4e6a,0xfe6b6beefe143f5a5aac6a217f0dcb142f3c3c0200e22e44e35a5a3b1e2218fcbd1fe217f0cb219f3b019afe1e81e484fe0ebc0e14d116a6ad2ebcd0e4b1fecb0eaa5a5a104ada0113df10e5ab0fe3c3c03ecb1e9a0e4a2ecb3e4a12e71e5a4eaa01e1223eaa2e92e2554a216f5113bf824a4a2a2a230e5215ff9fe2ad0fe0e515fe6a214f3d0fe2a0e4a213f26a6a0e12e25ad10e25fe0e225fe25fe11d4aea1e4a213f4a4ad6e1cffe4a111a1a35a5a125fe01c2adada0affe1e21a1a4e70e4a332e125fe1a31c1c2ada0cefe11d2a0e22a2a225e0da99fe5e10e0331e3a3e4c0e35e1223e34e6a0e81e4a4e1000e70e11e05e51e9be001ee90e26a205f1e248fe48fe01fe4401fe01fe4501fe921e46a6ad204f01fe1d1f2020e6ad4e520ef01fe55401fe20af0e4229920df204f0e46a1d0f02020cfedfe1cff12cb0a0e51e27fe04ecb0a1e50a202f1cefd1ccf0a6a0ad1ccf201f50e0a2b552b2b209f556a6a207f200f2b89fe1e5dd0e52e2b55d40aaf1e5fe1fe401e4fe0fe0100a1d4209f4d0adebfe44156f44b3fe40207f44d00dafdca22021f6f0196fe1f5facfe442011fcf401e402d4411bbf02101127f1fef11e8fe21f4f6ad2fe4ccafe2a1b9fabfe440010e20e09fe0e200e201e2dbfe2009a9a0e09fe5a143f205f22a201f6a1b8f0d0200fd445a401d1b7f12cbca1ebc0eca2a2ae7fecaca1faf2eca16,0xe44e6a441e521cf214af1e4222e42e35a5a3b1e21772e3d4a4eaa21ff1e11eaa81e32e6a223ebc1e7111e5a0e71e4a4eaa1774e3d4a4eaad1e121bfd149fd4148f3c146f44d1219f4cd2fed144f42a6a218f0cb25]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1524 [0x66ea141828667cd140286271ced40626fbd1406263914008663914008627391418286271340a0e56131b418e8271382d40e82719cb1341827cb13405c2713c40e5d66134180e83876b1340e827734780e8276afb134027fb13403827140b0e62613d1d780627fbd8140627cb14038627cb14180627cb1478062715ed4062614018d6261340e810d2704d134008572a130085e8798340085e87bb13418e82713d1d0085614028e8382714008e86614008e8627141828e8627147828e8261d1d02862658134602d2713418602d2713c40602d2723d140602d277c1400866a1d1300856a1d1028626581a3d46261a3d418626abd1406261bed40626e6d134180271bd13406271340698d27881400a62788d81403867d814041d26a9134041d271340380b271bd13405271340598d2719134041d2713400868d578814008668814008627881418286278814782862714041d282614041d28627a98814052d27881478052d2714041d52d2614052d0b2625d1341802713408988d27134008896134008892713418288927134089ba271341889c827134089382707d3408926134088d0b271341800b271347800b27d81400b2619c40085619c400852719c41828527140280b2613403a1ad613403ad9e6cbd1303a5613403a89e613403ac9e613403ab9e613403ae9e621d1303a5640d3403a5673d3403a56b834090a5274a1303a56,0x2a100828567984008285672a102856279840285627bb14008661402861a6140086f86140086f8271470d2852614182853861418286f8274a10285627b840285627b0d147828561478082856147828f8266b1428526a8178285267147828527191400866140086c861418286c82765d140086657d130085657d102862613400858d573b14008663b140086273b1418286271402848d6613400801d613400801d27134182801d27f3d134008572a130085b5798340085b5713a7d008561402801e66140085b66140085b6271418285b6271a7d02862642d140086654e34052653d140086612fd4062663d130085663d10286264bd140626ea14008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 540) (nx := stop_x_5) (dH stop_P 546 1059 [0x88f9a3e0b23a20e3a4e6a00b9fe31a1a249cfe41e3233f0e71e1e1fe0e0fedffeb8fe1776e1429fe4c22ef4c87fe22dfb7fe9a9a86fe17ef5a11d3110e33e920217df011defe0e30acac1b6fe1aa2117af2011e70e10e92eac1e11e7aaaa5e9ddfe99178f231f1177f234a4a2a2a23230fd2a176f15fe6a22ff8176f1174f2a0e9a22cf26a6a0e11a22ef00fe173f1e2d1131e1ea1e9a22cf9a9ad9a1e2d0e1b5fe9a111a1a3991c2a00b4fed1a300fe1c2a6cfe1e1d00fe00fe1100fe3e1dcfe9a0e1d2a0e22a2a225e044322bf4d4dd8815e35e24e3228f2a10eea3e1228f24e31e1d3110e3223e11e0113340e36a6a4eda330e41e21e73e2a12e71e04e101e10acac116ef0e5a22016df1dbfe720016af5a72001e7111e023a20169f00168f1e3a6a227f16a166f6a4a6a4e1dafe6a6a226f711effe21771d114e6a00e6bd9fe31a1a77223f006a19bfe77bdfe161f7211d71d13e75e077310e7d8fe3c115ff23e71e1223c3cbe03e5a0e123c3c11de5a15ef0e0acac115bf015af6a0e4aeffe26a6a0e1159f6a6a04a223f01d7fe41bdfe157f156f3b3fe0154f1e0220152f04a4abdfe020185fe202d6fe1e2d5fe0e0220e3a1e06a0e4aeffe26a6a0e1d4fe6a6a0223f6b6bd3fe1bdfe6a14cf11dd0e21d225e0b2fe00111e41e11e41e1221f8aeaa1e17eaa1e11e41e1220f82eaa1e121ff44eaa111e46aeefe331e0a,0x883242f332a7788379fe335a7732a0e83240f0e735a0e8323ff0e723e33e22e34eba2e2110eec3e71e4a1e12241d331e123df21771e4ad4a1e1d1e11a1a0e3430e7dd9eda3e3a6e31e822ef33d19cf1a33779b37e83e31e23e32223df2ae31e230e21e1d3110e3d10e34a4a3e11e3822dfd19bf1e305ee1bfe23e33e22e32eba5e21e84e70e4a0e80e1880e12e815e33e26e323af2a10eea3e123af26e31e1d3110e3225e11e06a0a239f16a1199f6a4a6a0e1197f6a6aec0e2effe0e2d125fe25fe4e6a04a6a6a188fe31a1a88223faa6b6b195f31a7bdfeaa0e22e31a3113e33e49fe4e16a0e4aeffe26a6a0e1194f6a6a04a223f01193f51bdfe192f554a238f551191f824a4a2a2356a237fdb2ae3fe56a15fe6a236fe3fe2a0e4a235f26a6a0e10e21a1a331e70e1332e11e25a1d221125fe25feea1e4a235f4a4ad4a11d0e118df4a111a1a35a125fe1c2a01018cf1a325fe6b1c2ada78fe11d2a0e22a2a225e02e33e25e34e6a000e32e14e704e3234f2a10eea1e12e3110e33e5a11234f3e71e1d333e75e01e5a1e73e5a3e76a6a0e75e34e6a74e36a6a72e31e2a0e733123e30e25e05e45e96a9a9a6a6a0e21]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1518 [0x27b83405f827140c5d6261460d2862614f7d28626eca81062622d1400866bad14008661400868ad6140f0d08662a1008656cd140086698400865981400866400879651400879669dd14008666a14008661400838662a106252a100862698406259840086269814008627400879626140087962722d1400828672a100828669840082866981400828674008287966ec140086622d140286272a1028626984028626402879626b0d14094d6614094d086658140828661470d28626581400866141828386630d14286264a11828626b841828626b8141828627418c9286261418c928627581418286630d140286274a1028626b8402862640c9286266a291428262914283826b0d291428662914082866291494d282614bc2862619d1428626291400866a91400866a929142826b0d1478286614780828666b14286261450d2862605d147862666d14782862714780086629147828261c1402838271c14008661c1478282685e14062647d10286267a14008667a140086277a5814286277a14182862714d7d28626148c2862614028651d6140283849271400864961400864927141828649276c142862614f9d2862614782849261b7d028626f91400866a8102853827e8d14008661400867ad6cad14008662a10085662a140085671008b4d5669840085669814008567400879566a81008566714008567d91400866a810085627,0xb1d130085279834008db2798349b085275a983008527988b4008527134008db2718b400852786d3008795273c2d008795272a30795262a130795279834079527a83008795272a196e0082857b1d130082857983400828e0e7983400828db798349b0828575a9830082857988b40082857b8d134051a7134061a6f4d134051a7a813051a67134051a7a813051a2756d134008572a130085f8798340085f872a1305f827983405f827bba8131852715d1345f827a813185f827d0d131828527b83418288a27dab831828527b88b4182852713418288a2718b418285273b2d18c9285270c418c9285270c141828527b834c9285274a1305f8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 540) (nx := stop_x_5) (dH stop_P 580 1678 [0x1e70e3f0fedada3dd331a31c2ada3dd1b7f2e30e172e31e6a70e31e9b2a0e30e1afe3e77e0da0e30e0afe3e79e01119fe19fe4e21e71e15a5a111e2331eda3e39b39b3d1b4f1e71e1330e9b220e9b221e710e71170e1331a1a2e73e33e17332e70e9b39b3d1b3f1e1331eda0e714e72e12e73e4a2e13224e31131e23e31e9a2e21e11e323cf120e10e31e23e32223df21e30e768fe3e31e230e272e37253fd1b2f0e74e30e71eda30eda77252f33de6fe2e7250fd1b0f1e371aff711e323df210e77e32a4a311330e26a13d1aef3e3113e21e7087710e7220e70e12e72e1263f2a10eea2e10e71771e10e7bfe0e71e1331e2335e011d715e7223e06a9a9a1e6a0e21adf9a0e232d2260f32225ff15e6a001acf31a1a244325efe5fe311da1aaf31a443d22d331e77e011dd11e75e01a9f0011233f333e71e4c1e11a258f4256f254f252f1a8f22d1d11233f132d3e1ea1e9a24ff9a9ad9a3e2d0e11a7f9a111a1a32dd34ea2a00e4fe1a3dd3252f1c2a1a5f2d3e11a4f4a10e34e11e77e1dd1d1d3e11a3f9a0e1d2a0e22a2a225e02e76a6a0e22e733114e6a0e75fe2e73e24e3d9a9aeaea0e9ad0e2d0e24e72e80e9a0e80e2880e209eeea0e79e86a230f1e82ad89a9ad9dfe10eeea0e79e86a0dff1e7d86ad8228ddd86a22ff82dbafe70b0b2288baba9dfe2e21e83a3a3e8220e3a8812eeea2e70e24e743e31e9a2e24eea,0xd6a2cfe29fe5a6a6acc76a259f771f3fef2fe1336a214f6a6ad0e6a1c9f6a6ad76a6ad26a6a111a1a6a6a25fe25fe0e6aea0e6aeafe1e6a0e22e7f3fe0afef2fe12230e11e377227d47fe11dd3ddd47fe331131e26a6a1e1ea14a11d12add4e2dd133e1d47fe111c8fd175e30e6a0e74e3d6a6aeaea0e6a0afe6a6a24e32230e22e740e3d1e32e9a2e27be32a4a328ff32a0e7258f16a1328df35a33d1c3f1e2ad2e2a1afe773240f30fee06e77e32a2a33030284f3283f01e2aeaead2a1e5ad2e5a0afe77323ff313ee06e77e3dada33030ac3ac33dada77d3282f3ddd0ac3dada33282f0de9fe31a1a77d3b3bea2a2e7dada2e70282f5e3dada3ddd3cb3311a1a30ea2ad1dada3dd1c1f33477280f27ef31133188242f3d30e2a72e31afe0e36a237f0e30eea34a4a3f9fed1bef8879fe3d30e6b72e30afe0e36a0dff0e3dd36a236f3113ddd5a6a36a236f31d1bffd2311334a4a1bef6e20e30e22e3113113e30e12e73e4a2e140e73388fafa2a32e2a0eea88240f0e30e1afe77de0da32e6b0e0afe8823ff0e30e0afe7701ee01e119fe19fe2e21e73e1cbcb1e11e2a9e40e79e32e9a1134e2771e31130e1776e1a3eda0e32eda11d1bbf4e72e14e73e4a2e176e30e2a1e7256f6a0e3de8fe0e9b7339b79b7d1b9f3e37331e71eda0e32a2a1c1cd2a7331e70e36a6a0eda77d3f0fedd6a6af0fed1b8f1a77d1c2a770eda,0x28ef02c3feaea0ac28cf22c5f0ac28bfcbcb289fdcbcb2c4f1d4f0ac28cf2d09a287f021d6f0287f6b6b1d5f1e0dfe0cb0a285f6a2e3284f770e0dfecb3283f6a15fe15fedcb0ecc0282f0e3a20a0acbcb1e0dfe0e2a56a27ff57d56a27cf2c1f53327bf32c0f56a279fd6ae3fed2bff1d3f56a27cf33d0e71e4a2e11d2f7231120e14a4a20e7a4a243f12bef1fafa27a7242fd779fe577240f57723ff0e2f710e0c9f56a273f56a272f2bdf56af1fed0a2bcf89fe3272f6ad46a26ef1d1f126ef6a1d0f44126cf2bbfdad33da1cff3346a6af0fe3534321e3224e31e07e2291f1e30e72e31e23e33e22a2aeaea221e10e4a0e70e30e7a77a772aef72cfe77d1cbf1e71a1a7763fe63fe72a2a4a4a6a6a11724e32230e21e7291f33d9a9aeaea0e9ad0e2d0e26e7220e30e9a0e70e2770e22e78e32b2f37a0e3d32aea34a7725bf2adf329fe0e3d36ad313d1caf7a0e7d773242f30e2a1afe1afe776a25af772acf6a29cf298f336a215f372ad70eea32af9fe3d0e6aeafe2a0e35e24e3d2a10eea1119fe11d0e7d77379fe30e6b0afe0afe776a0dff77d6ad0dff336a0dff3d76add719fef3fef2fed36add6a6ad6a6a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1517 [0x140651d6fa140651d6164d40651d613c40651d613460d04927c0d134049271341803849761d13406276a6c1340276c13403827fa14f9d0627a9134184927134010d49276b1340492713450d0492734d13478027fa147804927734780492734d134062713b7d780627d8140651d6d8140384966cd8140627d814780492734e340626134090e66185d4038662bd140626a81370d05271cd140626a813180538730da81305273cd1406264a1305386b83405386d929a813027a8130bc5276ba813052744d13452644d1340527a81305c62716ed406265811b462611b4186262911b462611b478626182d40626a811b0626711b4062714ed4062613c406ba6a81306ba27a813038c8271341838c864a1306c827b83406c82758ca14626ca141862629ca14626ca1478626a8ca10626ca714062713ed4062629a8d8105270cd14062669d140626134090e56e3e130526a958a813527a8130510d27a813185a0d27134fd00856bdd3400856ddd34008562a13008521e7b1d13008563dd1300856982a3008569834008e0e69834008db698340085db79834dfd085698349b0856983409b08575a98300856988b400856134008db618b40085686d300879563c2d00879563c2d400879572a300879562a340087957300879b4d5613c2d008562a1300879571300879b4d5798340795698340087957a83008795673400879574cd1300856,0x69d14061a623d14061a6fa14061a6164d4061a6f4d134061a7a813061a67134061a74b14061a613c4061a6fa14061a27a813061a27fa14038f827a813038f8271341838f8615d1346f8274a1306f827b83406f827a8dca14066ca14061a6ca14186f82744d13462644d13402644d13406276bfa1406276ba8130627fa1450d0627a81350d06271307e780627ebd14780627d3dd8140386729d8140386d8140610d6d814061a6d814038f861c13460d027c0d1c134027fa1c1478027d81c140386fa8dd1406276a1340c3d271340c3d382713478c3d26d8140c3d6271340e7d627d8140671e6134188c627d81408c627d3e140651d623d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 540) (nx := stop_x_5) (dH stop_P 710 908 [0xef253f1edf2252f99ecfe251f3c1ebf2d5f9a9ad121e9f20200e24eaa0e33e5a2d4f4e21e8fbcbc1a223ebcd1e7f0111e6f22e70e9a0e22e30e6a2e11e2a1e2110e70e12e00e3a22331e1a1e02efcfe2a2a1e2335e95e31e4c5e33e4c0123bf1e21e3a1e73e01e23a3a6e7dada34eda0e32d3f1e5f221e30e71e32e272e33e00e32d2f1e4f030333ad0e2d3e09a229a009a0e0332e7a3e11e70e1d4a2e1d2e1242cff0e84e34433d1e3f5e8117e7fa0e7fa0e72cefebfe1e8115e722771d2210e22e11e4a2e01e32e7a2e1022331e1a1e01e2115e90e30e10e20e9a1e324ef0e70e21e324df21e6a2e21e324cf0e70e124bf50e6a2b0f24af6a6a2c6feaea2a2a112aff1e71eea1e32acf0e70e6a34e6a5e8d0e76a74e6a5cccc6a6a0ecc2a9fd6a7722e6a2cbf1e6a15fe6a6a249f6a248f72caf5e32a7f80e6a36a32e6a56a6acccc0e6a2a6f247f0e6a1130e6a2c9f1e6a0e5cccc6a2a5f32c8f50e6a2a3f245f0e6add6abcfe0e6add0e6a2c7f1e6a1daf1d9f4e6a56a6a0ecc2a9f249f2e6a22e6ad1e6a26a6a0e9a2a0f0e26a6a0e21e1f0e6a0e9a2a0f21e6a0e21e0f1e6a8e0dfe226a6a110dfe0dfebcfe0dfe1129ef1e20dfe0dfe6a2e329cf770dfebcfece0dfe2a0dfe11299f1e26a0e13e6a298f6a15fe15fedbcfe3e0dfe3e1f3fe0e0b224e6a15fe6a6accf2fe723b3b0dfebcfe12ae0dfe1e3292f2e70ecc,0x1e2111eec9a0e2110e71e4a0e1d4a1e21e70e10e20e71e4a2e11fff98fe7231122123e1224a210e9a0e10e71e4a1e11e70e1d4a2e1d1e1fafa04a1e321201a2e2ffa242e1f24dada2e0f0e382e3d34433d1fef97fe37d12dff2a0e385a0e381e21e41e5a3efa771e21e70e10e2fa88d1771e9a2e271e323cf0e4a2e1881187220dada33267f20da0acac224a266f099cacad2021fdf3c3c171fcf77233d1fbf9b39b0e3221eaa0e72e20e9a4e24e7fafa0e2dada1e71e21a2e9a2e22dcf5a884a4a70e20e72dbf2eaa4e21125ad4772dbf87712e77bfe10e74a2e1d771102261f11f9f227e06a6a4201f8f1f7f0e1222eaa0e31e5a110e7112e4c5a0e9a2ebc0e3a1e5a0e70e13e5a11e70e1d3e4cd1e1221f6f2d7f1f5f5a42d8f4c256f4c1f4fd2d6f1255f1f3f1e4efe990021f2fd2d4f254f1f1f5a11d11f0f21e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 904 [0x140f0dc5d56140c5d51e2675e340526d0d1305eb27d0d1300a527b840a4d25da308a2546db8305eb2746db8300a527b84180a4d26b834188ac1e27b83408ab1e27b835d3418027b83400a8a27b83408aeb27dab8305eb27dab8300a527da31808a26da318058a27b88b400a527da38b180527b8a8305eb27b8a8300a52735d134180274a303ac9560c3b2d1805274a0c30c9527d0d30c95264a0c130527b80c340527340c98a2613e130526a8131b18527a81382d052721d1305ba640d3405ba613408aba27d0d13185c827b834188ac827dab83185c827134188ac827a8ca1318527ca11b402615d1345c827aad0d1318027dab8aa318027b845d341802745d134180274aaa30c926fa1460d0627a81360d0627c0dfa140627c0da81306272cd14038627fa1470d0627a81370d062730dfa14062730da81306274a1303866d0d131806271400a38664a100a626b83403866b8400a626b8341802b27dab83180627b81400a6271341802b273b2d180c96274a30c96260c4180c962740c90a6264a130c96270c14180627b8340c96276a29fa140276a29a81302729fa140382729a8130382713c40bc66fa140bc627a8130bc627fa140610d27a8130610d27b8d134061a7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 540) (nx := stop_x_5) (dH stop_P 742 489 [0x222fff26e32234e2d3222e31e2a3e2116a2f2f1e5ad1e8778d70fee05e51e9be000ee96a2f1f72e85e74e5a5e4efe0e40e5a548fe82fcf48feac0772fbf0ac22faf6a2f0f2f9f772f7f00a2f7f6a2eff2f9f00a2f6f48fe48fe01fe5501fe01fed501fe901fed0e01fe6a6ad2eef01fe2bdf01fe0d0e6ad0e520ef01fe50a01fe2f4f90a901fed920df6a2f0f02f6f2eef0a00a6a2bcf0d20cf6a2edf0acac2212f50e30a0acb0a2ecf2bbf120e52ebfcb0e27fe2eaf0a52e9fcbcb2e8f00cbcb6e21e52e20e9a40e2f2d3f02d2f00a0ad1e12d1f74e12d0f72e120bf882f4f0ad209f8820af2cef330e1027fe1c1ccbcb2f3f207f0ac4d0acac4208f6a330e27fe224a2202da2a2a4a442206f1e74a4a004a1276f029b9b1e7274f44070e372e35e4c6a273f02f2f02eaf1c1c771e9a1e20e71afe1afe1e73e0d2a70e372e37e4c0e70afe0afe1e70e0772f0f0e6beefed2eff0cccc272f0d22eef6af1fe0ddcbcb5a200f0e6aeefed205f7220e1c2a0cccc26ef0202204f40cbca12ecf26cf12776a2e72ebf0e336fe0ecbda2e8fddca1aa210e20e19fe3e20e35a5a2232e9f6a6a5a5a7cfe7cfedcbd9ada2e8f1edfe10e5a0ecc6a6ad0f0fe172bcbccb5a5a29b31a2ddf269f43112e743e3d4a2e1d1e19b04a4a04a112268f010eda0e32202e5f12]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 985 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1513 [0x9527713c6e0527713000e52783e13405274834180c952081340e0d527134180e0d52081958481345208194813418520848134055c208a6d13405274813405ba20848134185c820813b6e405276a481406274814038627584814062748141806272948140627a948140627481406f8274814780627481c4062648f940626481ded40627481405386208d9481406275848140562084814180562082948140562084814780562081948140627481406c827d948730527584873052748731805271948730527487305c82748706254870562648fc73052748730f2d5274871fd0526487106261395d41805796d130526195d40626195d40562749d140626134030e5277a73052613408c52742e1340527d9134011d27134180511d20819134011d27730511d26581392d452773e1340527134052ae27a81392d052771392d052748192d40627487392d05273b1406263b730526134048d56134001d26d913406952083bd1340527134020e52726d134052713405a1e27581346952713418695271341806952081406962614069562754d34069527a81306952773069526734069527713069527481406962748730695274a134c18052085bd1341805208b834c41805208133fd41805724d1341805208134048e5271340c4d2643e13405275813c9d052713c9d18052724dd814052758734c0527734c18052724d730526d874c0526,0x730e8626b97305e827730285e827d988730527885873052788731805271988730527887305c82788d873052788aa730268873062688730562788b973052788730285278873050e2662d730526730892573058926887308926739c05267130892658730952658730095277318095267318009527d873009527730096269a730526b97300952773009285271dd71318057197130d5d277130d5d62739730d5d26fc7130627fc713028520888fc7352688fc7305277130fd0527f8d73009527f8dfc130527713031e26713084d567130f2d627dbd71305278873f2d52688730f2d52789d7300952789d130f2d52781d71062681d7300]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 985) (nx := stop_x_6) (dH stop_P 228 3145 [0xa4fe5e5a664e05c8e05e51e95e0d910ee0c6fe1e96c8e05e97e59eacd98e013ee51e91eee0d4e0aaaa0fcf90fe411202e1c4fe84eaa3e82e52e07fe2e3b3e14e87e52e3104f85e3b2e50e3b2eaa3a92fe14e28ffe93a3a5526eba6e22eaa0e3aaaaa5e4a9e171fe9954e3ac3fe3a6eaa0f5f0e5107e11eaadaa112e507fe1eaac2fe0fbf2eaa5e52eaaa2fe550e10e54ac1feda01a1fedaaaadd0eaadaa1cfe1d13dfedd1aaaadd1d1d4e5a4a04a04a01101e4a5a5a0e3b0eaa01011e5c11011000faf00f9f0070fe0eeffefe0daaaa9001e71e3a60e3ad0e3a7e98e3ac0fe0e90eaa3e0d98eaa6c001e51e9551e0d94e09e56c00d5592eaad3ad3a3ad155dd0e3a1e95e6cddce6c0e52e90ad1e6cd112e0995e52eac9e4ad95e08e51e9551e0d98eaa3e3a3e6c0e100e19e02eaa66d5e5a0eaa6e076fe03eaa03a3a0e18e01e51e9551e0d94e06e52e90e18e0580e0a00a01afe2a00a0a3ffe2a2a00a0afe6b6b4befe588d1e0a55007fe07fe80e4043ffe3ffe50afe442abe81e46e344885e404a4a6b6b68efe588fdfe449e82e02e0aae6b1e05e42443a3a44d1e69e0bffe13ee0a0fe4e07e17e89e052e3a3e2a2e516e7a7e12e411ae7a0e0a9e2a4e5ae48dfe2e02e4d403eaa56e3a1e44e12e0a8e3a5e2a12e4118e48efe1e40d3e49e09fe55e2a4e0a0e63a3a44d1e68dfe1aee0d600e6be008ee4d00ee0aae2a7e0a,0x3add2294e2a8fe99880e61e3a1e9d1a1a2e2be9d0e211a1ad1e21d66222e96e282fe990e81e90e10e3a1e92e40e295fe223e5111f0e990fe1e0a2e4112e26e50e1affe0e1aefe94fe0e12e50e10f5f0e11e516224e15e510e5cefecdfe1162263e2a98feaafece2add4e5c8fe55a2fea1fe2e5dd551e0add661e2a8fe223e910ff993a3a1ecad550e262e25e9d0e2155d26221d660e24e182fe227e971fe1e20e11ecad2a2add2a2addddd1e2ad0d011df0a6fe2e5ad06610dfc7fe070fe76fe2e0244dd60e2a0e60e0d44dd22d66d6d1dee9c0fe3e91e2ad9005e0a2eca2e00e10e97efe5e06c0a002e5d52eca3e2ad92e02e0a5e91e0a2e11e05e57eca9e0a14ee05e5a122d4e5a6600660066006607ee5a65e0fefe8e09e80e5119f52e193fe5e70e52e11abe5dae7a81fe91cee05e1ad7781802ee5a3efe11c4fe1e5ad0dee5abe1a3e84e90e45e89de5a6e1ad1e1a7722812ee5a65e07ffe8e07e85e0d900eeaa5e51e6be00bee9114f8e01e51e9559907ee0d001e15e80e50a0a3e9a003e10e5994e2111f1e92e544e2aaaa113f9119299acac6c8fe1d7e110ff99d20e90e12e21e9d5e9155d0e971fe0e1d1e603ee0ffe05ee91e86eaa4e1883eaa3e85e55eaace82e9be23e51e907ee03e51e98e01e11e00e3c7e03eaad6612e01eaa2e010df05eaa00e10e05c1e13e55e9d9be02e16c12e05e5a122d0eee5ac7fe0e,0xfdada51cffe9afeaffe1e184fedacefe844113f0eaab1fedada99fe1dada88112f1eaa13df92eaa133f92eaa8e96e2b0fefa0677fe0e101013bffacdfe11aaaa7e89e9be21a0e285fe21a4e2ccfe1e5a2bfe2e2c5fe2e5a0e2d1124e5a66221e5a661e21a1a0e20e1a156fd6fe149f1d1146f3e5a1a1e5a74e5a6d1e5acbfe1e5a80fe5a5a3efe3efe5a5a0e3efe4e5aa3fe1e2a1a0e1d4fe11a112e5aaefe5a5a0e70e5ac3fe13e5a1d2216e5a661e1c4fe111e5a1ad10e1ad3fe148f11d22146f4e5a0e09ef5a5a1a1e5a74e5a6d1e5a98fe5a5a93fe0e5a770e5ac2fec1fe2e5add3e5add20e19b9b771197fe09df10e70e3a09df09df11d1a1a104fe0e109a9a3e11cfe0e1011dd2122da4e283fe9a28806fe2e20fef9a0e2d1a1a0e204fe1e9a002266220022660e211a1a11dd22d221d110e211e9afafa61e103e2adfe9a11261e101e20e10e21221d1a1ad11221e9efedada711760609efe9efe96fe9efea5fe883dfe3dfe13c3c10cf91fe10d0dd109efe9efe332e744772271e5a2e9a11060e5a6603e6d02e62e5a2e20e12e060cfe64e5a7722701ee5a613ee0aaaa112e5a2e10e01eaa3e0cafe00e66e5a3e61e11e03e23e1a06abfe2e8221a4e295fe91e42e20fcf2e92e241124e9661e43e29afe194fe0e3a6229968884fe13bf622999a1a06aafe0e80fbf0d22c9fe3a3a60e03fe3a3a0e260e04fea9fe0e3c,0x665fecaca110015df1e6c1e6d10a0add1e65e6cd63e6c6cfe111e0a2eca1100e6c0a0a2eaa3e60e00e6c66110a0a0e6c0e2112b7e13ffe3ffe1552e204e10a0a010a0a11dd6e21e061e1d1e020e1d1e2d5e10a11010a0f7a7a3e2a7a7a550a0a550a3e2a2e0a110e50a0a0e2a2e33fe1e7a2e272fe72fe0e9221e63e7a0eca0e20e90eca0e28e2a0e2d1224e7a4e0202e21e32fe1e9692e26e99e0abe02e0a13ee01e2a900dbfe0ca000eca11df2e03eca2e2ad22ca3e016af0ca1e0662eca5dd00a0e011e55e00beecace02e0a001e51e94e05e0a2eca2e02ecad990a4e0d9fe0a03e0a1e25e2ad222b2b1e200a0e00e0a9e00e3a0e0a2e00e0a09ff0e0a4e51eca169f0e9db0e17e04e14e55e19bfe0a09e7abe0ae9d0aee05eca1e0a0eca168fcaca0e0a2e1caca8e0a165f2e0aa7fe08ee0a2e2ad2a1122d3e2a99166f11e01e10112e31fe0e01e1a6fe2e01eca4e01e2ad200222e19e0a2e23e10e006ee0a7e0ce0a0fee02e5d52e3a1e51e99e03e0a4e0d991e0a5e11e0a0eca0e0a2e00a0a0e02e0a2e9d0a2b2b4e03e12e3a001e11e2ad12b2b0e05e7ad22d4e0d2e015df5e5ad01ee5a65e015bf004e9c0e20e0a1e0d0e23e0a3e52e9d222b112e09e7a7e02e92b2e062b9e0de7ad94e03e9610e03e17e5118eaa2265e55e11e50a154f110eaa5152eaa2265e511153fd1fe5e3b2e50e3b2e1138f51e12e507fe152,0xfe3e518df991e2552e4112b0bbfe406e51e3a2e10e51e3a4e15e5194f3a3a0a1e13e51552b2be5fe0e3a2bd0e4111aafe4fe2b19af2b0d05e5d2b3e5193f18cf52e0a55188f553a2b2e3a9dfe3e978fe991e2993a552b2e3a2b3a01e90e6155dd1e3ad2e3a4e13e97e6e2fe62e1993e64fe1a3f19df00199f1e00e64febbfe64fe62b112b5e5192f200a0e0e1fe5e0144d5e005ee907e9601ee0d1e9d5a5ad15a5ad1d1dd2e062e0198f0dee0b9fed0e060e0c7feae0d55dd5a5a60e12b12b6d16d01e61e03a3ade09cfe23e0189f9966993e012b1e00e2b11552b62b161e13e0e3fe2112e06c0e15511dd3e3ad00d0e0d3a1e18e018ef22e064e1e0fe1e05e51e65e0d60cee088fe9966be05e51e611ee0d9966be0d559d55d978fe66d550d90b9fed0d0d00e52e916bf0dafe2e01e9d60e52e93a3a55d5e6d6d0e625500e99cfe1e900d66223a3a009ee95e51e9be009ee51e601ee02559155d12295e0dd3e0600dbe0d0cee05e51e6be02e57e96600660dee006ee417df44178f04ee0a87fe7e42e11e0a4e487fe0a2e3a7e14e0a1e3a8e11e0a00ee487fe2e4552e0a26fe1e4defe44177f2e0a2baadaabe0ad5e0a1e4d0a14e455111e42e5114b6fe176f0a2baab5fe2b2b0206e0ad2b2e0a3e4003eaaddfe0e20a0a0eaa22e0a2e22eaa1123e0a244d4e6d1e6d144dd122d0e0d2e6c0e6175f67e6cb4fe11ca440ca220,0xd244dd1e6003e6144d11b6f22ddd2e6d2e0ffe0e6d67e0ffee6fe111e7aca22042fe42fecaca110091e0ffe20e0b1d9e12c2c1552911661e1d0e2663e10a0a021e3a0a0a11dd1911661e1d0e260e3ad3e122e1d24e1baba0a1102e41acf6ba]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1479 [0x5271340591e27d8197d40527197d40626197d40562771305f1d2771393d0527587131805771305eb277131805eb20871300a5277131800a5208b8730526b87318052773180c9527da130526da1318052713099526131809952719587135271971318527713055c2713d71305277131b0527775d3052619775d3052712d713052771305ba2771305bac8208d97130c827587135c827713185c8277131805c8208197130c827ca713052762d7305c82758aa713027aa713180276a7130627713038627587130627713180627297130627a9713062771306f827713780627d87106267a7306267306492631d713062771306f5d276a713052771305382771305386208d971306275871305620871318056208297130527297130562087137805277137805620819713062771306c827d871056277a730562758b9713527b97131852771383d0527b6d7130527a9713052771305a0d2737d730526b937d730527b971ed30527ec7130527b0d71302857713008567130085277130082857713008285208bb713052771305f82758713285277131828527713180285208d87102852771028626710285627b9710285273b73028527730285b52717d71302852087ea13180573958730527397318052739d87305273973062639b97305273973028527d9730e826587305e827731805e827fb73052619730e826d87305e827cb730526,0x13c1d180527d813403a5713400938620813403a6613403a627ab13406271340b8e6275813409627134180962713418009620813478009620813c1d0626d814009627589a1345279a134185279a13418052089a1406269a7340527137ed40527c6d1340527b913403a57b913c1d0527134009085713400908520813403a2857134180928520813c1d02852714009286279a1402852742d34009527d87b1406278cd13406271340691e278cd13405277b134008577b140286277b3400962707d340526aa79d13402779d1340627f3e130526e1e1340527d913402ad2713402ad6278bd134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 985) (nx := stop_x_6) (dH stop_P 449 3887 [0xe2a2b2b1e22a2add1d2a2adddd60e262d12a2addd122dd00112a2a01d0d0e2c7fe1e6f001e1f1011198f0b4fe111e2ad2201dff01100dbfe1100e9c2d22a2a2e0bdd0e262264e3ad22d24e3a0e21d1f22e6fe0e294e3a220e0baba0e12b1e3a3e4a10e204e15511dd3e3ad0020e0d2e28e0d226116c11e0fe1e02e20a0a11dd2e200e1d2e020e1d226cfe6e10a7f0a1100add00a110011e41e6a44550a0a0e50a550a0a110e51e0a4e54e0a53e3a1dcf1d7f3a2e52e3a0e6afe2200e52e3a445543e53a2e43a3a3e40a5f0a5f41dbf1d6f1d2f20207e5cad0e7a0e5441e50e40e54553e6afe1d8f40022e02e26afe3a3a22e51e20e0b45e0244dd44dd22dd2e062e01d1f0cee0662e0662e0667e0dd0e0220e0d551e23c3c0e21e01e15e061e25522dd3e3ad0020e0d2e26e012e062e3a1e07e0a1cef6e0a1c4f0e60e2aa2aace0aae41c7f441c0fae41e11e0a1cbf46e12e0a15e4d45e11e0a3e410e0a89fe1e0a1caf401fe441199d3e41c7f401fe3e4111c3f441bdf1b7f1b2f20200e0a3e7a2e0ad1e63a3a0a0ad661c9f2e61c5f0a0a10e6e8fe62e109ee988fe990e62e9d5e91e6d144d01fe6d3e62441e9fe0e63e11e7a42fe42fecaca1191221d3a44d288fe678fe5e63a3a1b6f2d229caca91e4d2242eaa3e41b9f4aaaa21e0a4eaa1c0f220e4aaaa1123e0ad2e610a0ad6d1e65e0ffe1b8f64e0ffe10ee9d1165e9,0x25a5a0e0bd22d6220b0b01e62e027e00e60ffe0e9d2eca111d7f0e11e1c218f1e10a0a110e2a4e13e2a2b0e6a1d6f1b7f2b2b1e2a2b2b1c1c1552b2b216f3e2a2b2b0e0a2b0a0a110e0b22ce11d5f4e13e2a4a4a2e2a0e22b1e22a2a1e22b2b0e2022660e20e2a0e0a22d0e2b0e4cfe0e21b6f222b1e0b29a9ad55222b2b0e20226622000a0a01550b20e0b1dce101161e2111e0b1104a4a5e51e915ee0d4e96be012b5e1d20e11e01552e21e11e060e12b0e11e20e11e9a10a0a2e21e11e00a0a0111fdf221e3a1e9adbdb1e26e11e2a5e3a1fcf23e11e25110a2e13e2a10e2adbdb4e2a3a222e3a2a2a3e09fe1fbf1edf3e09fe3e11d4f2e7fe0e2d6ad16a119cf1174f111e09fe0e0b223add2add2a16df112e2a0edb22a2a1e3a223a3a2a2a09fe7e2a1fafecfe1e2a112a2a6a1d3f1b4f60d06d6019bf173f7e2a0ad2a2adbdb1e20e2a3e09fe1f9f2e21e11e21e9f111e4f0e1d2e11e0f112add4a4a10e2a10e09fe211f8f201e8f1e3f010d3a204f1224cfe1e21b3f0e3a1e0b2baba3a5520e3a3e4cfe0022661e3a0a0a015511dd221e3aedfe0e10b0b3e101161e22e10a1104a4a52e3a1e2a1f7f3a0e11e3a0a110e2a112a2a105e11e2a09fedd110e2a3e09fe1f6f1ebf2a0e2b2a2a0e6a1d2f1b2f0a1e7f0aebfe0add4e2ad1c1c509fe12a11f5f1e2b50a19afb5fe010d52e21e2a1e20a22199f20a0a0e9c222,0x2e2ad22d2e423df0233f0e21a3f0ddfe409e2a9c5e2a442a2a1fdf5e2a04e2a25a5add5a5add22dd2e062e01f1f09ee062e0d0066e03e6d244dd0e0144dd0e60e1d22ddd2e0ffe1b8f60ffe662e0ffe1f0f11ca440667fecaca220ca110015ff1e0ffe2a2add2a2a9001eff00caca00caacfe2e00eca15ef2e04e2ad11ca0e00e6ca1e0662eca2e2ad2a21e2a122d2d2a2a1e900222e30fe0e00e2002127f03eca4e00e420e2a0e21c0f44bbfe1e0b222a2a0e22b114e21e2a0e28e2a22af12b12b4220f6e2a1eef0e40d4e41bff441a0f47e2a0efe0efe24421e2a0b0b0e421cf4061ddf1befabfe50e2228f20e42a2a0e20e6bafe695fe223e2a1e42fe4e2a4111e244e21e2a218f1225f13a3a511dcf1494fed22162263a3a5d2bedfeeffe21ffd222b622609fe41ebf0250a1dbf1bdf406aafe0cad2e3a21df1e13a3a2e14a4ad550e3a0e04e100116611000a0a01e23a3a21bf11daf1c9fe1e3afe660060e3c1d552b110e01e2b1e3afe1eaf3a1e3afe3e3c1bcf3c3c0e2b02b2e3c3afe3c3cdcfe0a00a008fe08fe1e211003c3c206eefe3c1d9f1bbf06a9fedd210e24cfe0e3a0e20e69dfe6a8fe1e2caca999a9ad44203e2661e4cfed2200221e600caca0144d2d1e20221d660e2121d4e21e101661e20e182fe1e1ca110e94a4a50e23e2ad0b0b220e0b1e41d8f441b9f0e419df42e2a441e2a5e20e43a3a1e0255d,0x1acf0e20a224e7a2b2b2e250e140e3a3e11e40e10a117a7a165e3a1e42b2b110e42b4411266fedfe421ff0e4264f2e4d4cdfe42e7ad1dfe1dfe12b442b2b54e5fe4969ca12b3e163e1caca4a4a3a21e63e20b1d1e121ef211220e11e9a1552e2004e1011661e10a0a0155d21e3ad2e3a4e11e90e6e2fe9961e19944e10e40e2a117a7a111e48e15e7a1440e17e2a0e41aaf1e40d2e47e2acad2a2a46e7a2a1e40e2254f22a2a42a2a0e223bf221a8f2ccfe223e2a22a2a0e2d11243e21e2a2440e20e2a25cf253f24cf1d1249f245f1e2a1e44e2a1fef4c4c4242f23af239f440d06d601a7f86fecbfe2a5a9e2a0efe0efe40e1251f12a2a40e11f7f1179fe0e117df11aefe112e2a112a2a1d221e11fdf112a2a3e12e2ad10e2a250f24bf11d22249f0e2a1e09fe40e2a1f6f1f5f2e2add20e6a240f238f4e4fedefeb6fe440d06d6098fe2a5a7e2add1e2a1c1cdd20e1244f13a0e11f4f1123ff0e197fe1e1161f14a4ad44108fe1e160e1011011661100caca0dd210e24cfe24cfe4cfe0e2236f221a5f283fe1e2232f224cfe9a9ad440e208fe2bdfe22022662200caca012a2a11dd22d221d110e212121ef0e21e101161e20e1adfe1e1ca110214a4a1221d44d1122243f3afe3c0e3afe1f3f1f2f2e3afe6d61123ef235f234f11a4f17af60d06d6096fe3afea5fe3afe3afe231f22dfca0ca0d8fe3afe08fe08fe1e2ad,0xababa1e2a1e26e2a1e24e13e2a4a4a3a3a550e12e3a87fe112b0e10a0a2b2b4e33fe3e6a3e421e40e2b4e2024e41b0f0e21e7a9a9a442b62b2b544276f47a26ff12e09fe2e27e2a25af221e2b0e202260e21aff23e2a9a9a09fe09fe50e09fe259f0e2b54dffe275f22a26df5e51e917ee0d5e9600ee02b552b2b268f52b42bd0e46a6a263f258f2b202f2b0d05e526cf2b3e5dd0e52e455d1e51e412e451e4111e42e5114257fd42b201f21214e0af1fe2b2e0a9e7abe0ae9b7fe0eee02b3e7a2b1e7a8e2a0e6a7a7a55b8fe2b2e5d2b554e2a0e0a0e501ee0a1eca5e0a0eca256f3eca2b2a1fff2a04eeca1aef2e0ad0fe3e0a2b552b2b267f0e0a2b7a2bd1e7a0e0ad262f255f2b200f2b2ad2a0a0abcfe0e0a1e2b1e0ad2b2e0a139f0a4225f441cbf44affe47a7ababa2b2b0e40e3a218f3a3a1e41e7a0e3a0e2b0aaf0aaf4effe1e41caf442b2bcefe41e7a2b2b5bfe5bfe3a1e42b0e40e2bf0fe2b1e40a0a4de3a023a3a223f3e41c8f1e3a99fe43e7ababa42e21c7f442b2244227a7a222b2b1e200222e40e7a0e0a223ad0e3a55d07e3a20e4cfebdfe223a3a1e2eafe2e3a02263e0b20a220baba5e51e605ee088fe993e60fee03a2b663e278fe0e90e21e93a5520e3a2e20e61e90e23e17a7a228e11e7a112e43a3a2e41120204221f0e40d4e41adf477fe43e7a23fe23fe144223a3a44265f49650e21e41e20e6,0xa0ad0a1eaa28df4aaaad1e4d0e4177f0a1eaa2e452eaa100a28cf27ef02da06176f1550e6b3b3b244dd144dd122d4a4401e9a1e4a63b00ee6175f28af66289f0eaa288f23e60e00e5c00e4a003e63e0a1e63e4ad60e4a2e03eca1e4a0a2e4a1e0a8e8004a4a0a0a4e4ad40e15e43b3b4e11e2d40e33e46e81e9a2e22e46e32e15e82e4a4e22a2a4e11e2a2e22e09e25d13e25fe11d4adb1e4a284f1e4a283f5e2d6e1174f4a111a1a86b6b3b3b125fe550adb2a282fdada06173f0e2441e31a3e33e4a281f2e25e1332e1525fe1a341c1c2a1280f27ef0eda0b5fe2e2ad2a2e29e2a27ff2ce1dd1e21a1a11d32e21e05c5c0e1d223e09c1e4ad4a4ada0e127df7e1b4fe4a12e3ad0e3b4e16cfe4a110e26e5c5e1d21e00e11e4a5a1e83e5a7722883e01eda0e82e0278f881a0e80e30e71e3a4e03e72e10e02e95e011a1a11d311e33e12e9a00e91e3a9e00e3775e02e71e04e3a9e01e827bf8334e16e88e6a11d8110e3131e05e11e31220dc0e14e03e10e83e4a0e327af0e12e09e81e54eba2e30e6d65e4a33556e3a00a0aae13e88e04e71e31e3a6e03e72e12e0278f115e09e823ee01e14e81e9a6e1553e34e42e82e20e34493e03e12e9880e95e1be0278f1e27e87e515511d8225e3a3e2cce1002e82e23e84e525a5a2e312239e0d2e065e01a0fee00e35a5a333e3a2e9883e95e3a9e02e45e3aae21d0f0e3a0e23e7,0x12e411ae7a0e0a9e2a4e56e4293f44e33e43e8664e81e0a0e3b3e21a30e4d6329af0efe2a24428ff3b3b0686fe2e7221e37722774431e4a0e6d0e3d11d1281f11d0e4ad12e63b03ee66e77e34433440293f1e3d1e7288f41e3b1e35a333b4e46e629bf299f122d66d0e9a1e617ef9a0e63440e23002e9a4e61e72e12277220e75e60e72277e61e4d4e428ef2e4a4eaa17df4a1e4107e14d1a1e4d4115a5a6a6a44d0acf41e25fe4428df2eaad5a4eaa0d2e4defe0acf0e41a315a1c2a04a4a28cf3b3b280f02dada06b6feda311d08fe294f28bf320617af5e2a122d01ee2a62e027ff0fee0222e3bd42e244002e0abf2a403e480e4ddfe0abf440e22e3b288f2211003b1e21128ef42eaa178f0a9e44e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1595 [0x602d277c134008577c140286271edd34062758a1d130527a1d130626a1d130285275813a3d452713a3d418527abd134052713bed40527d81a3d405271a3d406268813405eb2088813400a52088813405ba208d9881340c820888134185c820888aa134180208e6d1340266a8813406208881340386208881341806208a9881340620888134780620888d8140627134041d26134041d627134060b276a8813405208881340538208d9881340620819881340620888d814056208134041d5278813400857881340085208881341828520888d81402852088814028627887c34062788a1d305268807d34052758134028d57a2e130526aa134028d27134028d62714d1341805713401ad268814052d2613408926d8d1340892758134089271341808927d81340892725d1340261340890b27b913408927134028892754d3408926a8130892673408926d8d1340527d9134089271341805892081913408927134089c827134089627887c3408927139c41805208b3e134052713400b26134050b27d819c4052719c402852714d13403a5709d13403a571300d403a57c6d13403a5712ed3403a5723d13403a57156e3403a57fa13403a57164d3403a5713c3403a575873d34095275813403a5773d340095274a13180952713418090a5208b83409526b83418095271341803a57581341809574a13009527b8340095275813c1d0527,0x13c3405e5d71340f1de8271341805e5d76bd13418052084a131805e8208b8341805e8208d9fb134027fb13418052081340e7e527139ed40527d2e13405271340b0e5271958134e8271913418e82719fb13402713405ce82713d1340e827131b40e8271975d340e8275813d1d052713d1d180527fbd813405208d9cb134027cb134180520819cb134027135ed40527134018d5276a1340e8271340e838271340e83862081340e5d627134180e86208134780e827134780e86208fb1340627134bfd062713d1d0626d8140e8627cb140626f9340e8627b9134185e8208b913d1d0527a91340e8271340085e871340085e8208bb1340e82713418285e820813d1d02852714028e8627587c1346277c13418627d87c1406271f5e3406271340]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 985) (nx := stop_x_6) (dH stop_P 677 2485 [0xa0a3e9a003e20e5994e218df1e94e54111e9a4e22e63a3a4400fe2bcf2e42299acac618cf3a00fe665e278fe93a3a5524eba6e2155d882e60e3ad2e68e4a65e1e2fe99255d24496e03a3a2200fe1e66e9a01e93e03a3a9e0189f3e04e55ebad1104a4a882b8f0e3b44112b3f026a6a1188f3e31e57e80e05e07fe4e25a5ad15a5ad122d9e02b6f2e092e02b2f08ee0b9fe6e0255825a5a90e123c3c1227e2c03e23a3a9e09cfe2e02e2d22441e5e1fe1e01e10e05e211dd11d000e9a0e0d0e2000e11e04e1e0fe00445e37e4d1e88e4a2a8f110e0a3e6a4e3a2e0a8e6a1e4a5e87e4a5e0a442a3f44e33e47e83e0a0e3b2e41e12a2f44e31e4d6e8d4a4abe0a2a9f12e4112a1f3a1e34eaa60e3ad24e38e6a3e11e3cd3e83e4a8eaa50e4a2a0f23e6a4e21e0a0e4a6e6a1129ff0e74ecad3e73e4a8eaa1e129ef44e31e4d2e8664e8d4a4abe0ad9e11e41e52e1445e37e42e8c9e4a2a8f5e1d2e41e13e00e13e0a551e27fe0a0a8a556a6a27fe298f292f3e0a0e50a0a0e53e0ab8fe5525fe25fe6b6b25fe25fe297f291f2a7fdffe06ee40eee00e49e054e48a1e42e07fe1e51e0a0e6a4f3fe290f48a0d03e5881e0ab8fe559e82e0a2a6f81e0a8e34e42a5f86e455118a2e4a0e8a0e187fe0a0a0e8c2e54e12e5d0a0a1e9554e03eda0e011fe0a7e0b7fe002e5d7e45eac03ee01e5885e0ab7fe0051e3a4e4a2e57eba6e1,0x2e75a5a772d2f179e0d6e062c4f3e02c8f0fee08e7d1722134e00e73e961e72c7fbe0244325a5ad0e12231222b7f6e9a01e90029e01a2f1e0bbfe420112d00e4c11a0f8480d882bbfbafe7299440112409dfe2cef22e3a619df0e970b0b220e05e74e01e9d19223c3c4e03e75e93a3abe06a0e4a2ccf3a6a6a4e119cf6a6aec0e3a2c0f3a3a881d4e4a1a0e12b5f2e100a2cbf0e6b119bf81a1a882bff6b6b0e3b2b4f512cafda119af772bef0e3b2b3f4199f5824221a11dd1661d1d1e00eda005e1198f0031a1a0dd002b2f20e10e05c5c0e14e0881e3a1e5a1e08e127af119e815ee00e69e09e51e62baf5eba4e1888e33e14e54e19e823ee05e82e02eac6e6b0e06e74fece74e32e049fe49fe1e5a002e71e5a2e32e5a0e08e5a3e84e6a2e11e44e6a9e823ee05e5a1d1dbe06e68e0197f8e5ad0e0d0e06ae05e51e61eee088fe4e00e5994e2195f1e90e41120e5acac4e9a0e5660e251e3a6e1194f0e57eba6e10e3a5500fe00fe40e3a2444e51e07fe0e6a2c2f2b8f00fe2bef20205e5600fe1e5193f5502e22b6f2000e2192f2e02e200fe1127e5174fe1d10ee0191fce92e03e9255d25a5a90e12200fe120b0b6e9a01e92e03a3a9e0190f1e0100fe5e1e3fe011552e22e04e215511dd3e3ad002e9a0e02b2f2ae118ef005e51e619ee088fe4e05e51e61dee088fe0e05e51e94e57eac00acac1bee00e44e25e80e5,0x1d2001e00fe6e2d11824e3adb1e9a2eaf9a9ad4e9a2e8f5e2d0e1e7fe9a111a1a823a911926db2a00a2e7f011b4f12ebf11e24e11b3f9a3a3a202e3a4e21a30e4d1c2a12e6f1b2f2e2ad2a2e29e2a2e4f2ae12d11a1a33e2dd0e10eab91e190e1d11d24e19c1e9ad1e9a5e2e6fe9a11e45a5eaa2e3f1e12dcf2eaa4e1430eda1e31e7afe40e35aaaaa339e42e2f01a1a3e32dbf1eaa41e85e41e20e82a2a40e9c2e40e20eda1e22daf221a0e20e33e7221e71e311004a4a001ee62442e3dd1220e32e9ad2e6d0e9a7e63e82dff21e34e17e82def2a10edb7e1d8110e3221e05e10e32e22e02ddf010e9c1e14331e70e35a4e72eda4a4a002daf0e309eaa2e84e14e0a2e84e15e55e2a12233e2a62e02ddf9e0660fee02e2ad81e26e3d2ae13e05e42dcf46e13e30eda330a0a1e3440e33e7afe2dbf43eda336e42daf3e27e87e0a8e80e510e0a3e12d9f47e1018e42e82e23e84e42443d0e3d3122334402e9a110d0e3d12e6112edc00e9a0007ee61b0f2e4212d5f1aff726b6b0e3b20aff011adf112e42bdf61acf0e4240aff1e5fe10e42bcf04a6a6a11aaf110e42d8f144d10ee01a9fce9be01a8f725a5a40112d02d4f60e4c11a7f31a72d1f30d0e5a04a4a2caf0d6a6a1e4fe1772b8f445a5a1a5f2d2f2233af2fe12c9f061a4f72b7f210cf35ad0eda2e01a3f000e6b0e3a001e6b2e5a2d3f7002b6f20044e02e6b0e0,0xe11544be82e91e0a6e32e95e42910b0b551220e03e12e9a8e4a1ccf5e912e77e94e0a7e150e3d86e3a0e92e32f7f204ee11cbf7a441e3a112e3a441140e00fe0b0f0b0f4400fe00fe112fff2e400fe0e41caf7a44e00fe301f00fe00fe1e11c9f92e10e3a0e00fe110e648e3a2fef4223e41c8f7a0e400fe6e21c7f7a43a3a001e00fe6e21d2e3ad03e3a22e13e2eafe9a0e13a00fe4e24e3a52e3a3e2a2e516e7a7e12e411ae7a0e0a9e2a4e54e42f5f1c5f2f9f600221a1a1661c4f3e0a2aa4e4223e41e22fff2990a2f3f011c3f1440eaa2121d11e9fe96e1d21e0b0e01e2110e97e80e90e0a3e12f1f3e71e94e13eaa0e3a0e90eaa7e4a2f0f9ae11c1f99442f9f3eaa2e21c0f7a44201e200fe6e21a1e45a1e42fcf00fe00fe2f8f44c4c6eaa2e9f5e41bff7a421a340e4dfe01c1c2a2442f4f771bef4e73e31e90e3d330e91e301e39e9d1a3300fe4400fe00fe91191c2a0ca12f3f1a2e6f02011bdf11d00fe12e00fe3e12e5f1e16e3c1bcfd1132900908fe2f6f2f2f3203c3c1bbfdd112f5f11e3a3e9e8fe1e93443310e06e4a90e14e90e37700332e90e81e1011d11ae95e2a122d01ee2a62e02e4f0fee0221e41e2d4489c1e9a2a9a9a3e21b9f7a0eaa0e91e2922111e0244d144d122d9e92e6be91b8f0e9d2e905e9dbe93e2771e91e01e9a4e91a81c2a1b7f4400fe02a2a4e11e2a2e22e04e2100fe9e11b6f9a,0x5e32fdf41e14e4ce13e403e3abe21d0f7a14e86e48e31e4881e400fe00fe99acac41cff5151e0a0e580a0a00fe90a0a00fe00fe990a3ffe50a7a584400fe9440e00fe11fe550a447a1e61cef1e0a1e21e600fe00fe2f9f0e4994400fe99acac189f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1586 [0x27ec1405627b0d14028567140085661400856271400828567140082856208bb14028627140286f82758142856271418285627141802856208291428562714782852614782856271478028562081914028627140286c827b0db91402857b914008285758b91428527183d4028527140285a0d2765d1340085765d1402862757d130285273b134008573b13400852083b134182852083b140286273b65d34052713402848d5713402801d2713402801e571340085b571340085b520813418285b520813a7d028527140285b62742d14062642d1340085742d1402862742d3405b527b5e1340627134063ae2753d1340085753d140286277dd1340627132fd40527134060e627c3e134052763d130626b963d13052763d130285274bd13405271eed406264aea1318057b8ea3418057ea34180c95719ea1341857ea13405ba7ea134185c87aaea1341807ea13403867ea13418067ea13406f82087cd1340627134064ae27ea13405387ea13406c8208b9ea1341857ea13400857ea13405f8208ea134182857ea14028627ea14028562081913403ad2713403ad6275cd134062713ced405271341800ad5713400ad627fbd134052739134038620839581340620839134180620839291340620839134780620839d81406273958b9134520839b9134185208391383d405208391340085739134008520839134182852083914028627,0x58134082857bb58134527581345f82758193d4285275813400857193d4028527bb13418527134185f82713418285f82084a131828527b8341828527b8134182852083418c92852713418c92852081341805f8208581341828574a13028527b834028527340c9285271913400857191340f8271340085c87bb1340c82713418285c8208ca14028527d8140082857bbd8140527d81405f8276a140286271402838627ec140626ec14028627b0d1402866140086514008626140082866140082862714094d28627581428626581402862714182862614180286272914286262914028627a91402862714782862614780286271c140286277a140286271402864927f9140286276a140285271402853827140285386208d9140286]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 985) (nx := stop_x_6) (dH stop_P 771 3066 [0x2a772233e2a62e030cf1bee0885e14e82e35e02e2ad81e26e3d2e2ae01e330bf3a7eaa7eba6e14e1a7722301ee5a2e611d13ee5a1e83e6a0e853e82a6f1e30e33fe2e588be32a5f85e6a444e51e4551e43e344e81e46e34480e40e8440e30e42e3441e83e31e41163e87a7a1efa0e86e74480e41e87a7a1efa1e83e6a1e43e8443e6a4e741e3772e31e4c0e31e4c4e760e30e4c80fe3e4c0e7334e7309f1e31e6a0e31e6a774e3632e6a2e1a433784110210e4733e7308f07eaa1e31144e0664eaa1e466e7440e30e00e792e729e0ae34e4c5e44e4c4337784110e95e36a6a882e2a0e81e30e6a445e830af2e70e6a4e863e88e6a5774110773e3309f71e30e6a336a6a43e33e2a1a0e3d3360e3d33770e01e32e011d223300e302e34e082e73a220e04e84e402e82e25e72e00e277441e90e71e94e029e0432e40e307eaa772247e0307f4eaa5e42e24e02e3d0e28eaa7e50e86e1880e11e460e4221e34e4a1e4306f11e02e4aaeaa1e4d40e13e49e87e0a2441ddf22444dfe4dfeaaaa43a1dcf3a3a2e4dada009a6a303f02061dbf1e4060421daf1e3a1060221cfe1cfe1d9f0e3c0113c5e21d8f000e4dfe0e3a004e44e0b042e00e43e21d7f441d6f0e41d5f1dada06a0e9a305f0e21e6a0e21d4f9a1e3a23a20e3a8e6a00a304f061d3f81a1a8806056a303f1d2f4422dd0e23ad221e03e21d1f03a3a1a1a5e263e3a4e0,0xe04fe8b22d8220e3221eba1e20e31e204fe04fe4eba2e211a1a2e30e4b1e2d8165e16611d0e18a8a26e4a5e13e3a59e3225e31182e24e5b1e11e85e30e18a8a0e32e85e10e85e0b0e85e13e3325f27e35e26e3324f2a10edb7e1d3110e3221e05e10e32e203e1323f010e9c1e12e2ad31e26e3d2e24e062e15e06a0e4a321f26a6a0e11e9f6a6aec0e231df0e24d125fe3e4a2b5f1e104a320f0e6b11e8f81a1a8831cfaaaa2b4f5131ff6a1e7f31a731bfaaaa2b3f15a5a11dd2e21d223e00eda4e01e6f0031ef300e1a00ab0e22b2f2e25c5c6e01e58e1310f112e250e31a4e34e4ad27e35e15511dd3e3ad002e9a0e02b2f2ae11e5f002e250e31a1e35e4a316f27e34e11e251d1125fe25fedb1e4a317f4a4ad0e4a315f2e24e1d0e11e4f4a111a1a85125fe25fedb2a09a9a1314f0e3b011e3f1a3425fe6b1c2a1313f27efdadaebfe2e2ad2a2e29e2a312f2be11a1a11d34e2dd0e200e1d222e09c1e4ad1e4ada6e11e1f4a15e5a122306ee027dfbe5a65e01a8e01e3311f21e35e25e38e6a15a0e3d31e20e3225e05e11e30e23e34e06e10e3d10e04e72ae5a1e3112e5a9e66e72233e5a62e729e5a1e830ff0e72e14e804e830df2a10edb7e1d333e72e2a4e102e25a0e15a4e130cf010e9c1e11e31e3aae5a7722331e5a000e130ef4e15e56e3a0e52e3d2ae12e5a220e33e4a0e8111e5a2e1be5a3e31e59e87e54e,0x24e3118b1e37e1bfe1110cf332c9f2330101bfe1f2f2d11d70e16227711d211e05e231a1a0e2d11abab4e1d010e9c1e122dd0e2dd221e05e21f1f0031a1a0e260e260e2d300d15e011a1a11d322d1e2dd191e12f7f1e16611dd1e1d1e1d20e19c1e9ad1e9a7e21f0f9a122d723e71e06e21a1a00e200e200e2114e09e31e21e840e28a8a1e80e25e1a5e3332f0e88a8a1e80e1a81a882e9fd1eef222e1a7e71e233df333e71e2a1e21a5e243e31e9a2e22e1a5eba4e3a5b8865e261e81e01e242245e232ef2aeba5e23e1a5b5b2e1a2e7ececd2decec3a3a228ecec328f2f4feecec2e81e9aececd2f9feecec88ddd9a81eba1e2ecec305f22e8fecec22ddd282e3ad9a9a1edfd1e7d882e1aecec3e70e400ee81a1a882a1c89800e81a1a88304f2e7f898088decfe2e24eec337f22335f22ecec0e33a2231a1a2232df22e3a1e75e9ad9a5e2d0e20e31a1a3a3a1a1a883334f0e83a2232e7d9ad0e2d3220e3221eba1e20e32e26eba2e211a1a11d31331e2dd161e1abab11331f03fe1e1f5fe26e4a5e14e1a9eba4e3a77d76e3a1a1ad774e1a78773d1e78a8a3e71a1a2e24fe0e71a77303f2e6f0e724fe1ebf81e78773326f0e33a2231ad9ad22e7be2c4e3a7704fe04fe4e3a2e8d33d80e7bfed22d8e8a8b8a33dada85e9a0e8a88dada87bfe222e5f3e21e8a2d9a9a1eafd4e79e0b5e70b0b74e9a8e0b1e70e0b220b0b0,0xadddd369f368f335f360f1a1a5b5b2eead5eea35df359f351f34afdddddd2dff2ccf283f27bf1eea1fbfead2e1ad1a1a386f1a40e73efe837df2e1a5b778334f83e1aaeeadd7eea30ff2e1a30af77358f350f77dd0ddd0882cbf282f81eea1faf2aecec368f2335f1380f2d2230e1a36df122365f33e1a0e5baeead5eea1e2325f1321f1315f1311f11ddd131e11eea1f9fea21a1a3d333e1a88334f0e3d220e337ff1e30e5b777e1a6eead31eea331a1a33320f314f33d30d310ea1f8f2d0e3d3360e2abab2e312e336cf2111e04fe0e30e04fe5e9a9e25e1ad773139e6bfe0e1a77357f171e16bfe6bfe4a4a1f7f2a1a375f1ad0e736af12e1a1e4a4e1d1a111e3375f1a113135e4a5e10eda2213e1a4e4a2e11e1ad2e1a5b773331f31a375f1ad0e7363f30e1ace24fed1e24fe1e1a309f77356f34ff7331ff313f33dddd31e24fe1f6f2a1a0e30e5b77d2e373331f2e3d2232e1a6e24fed31e24fedada35a332caf280f33d30d31024fe1f5fd0e7d77d9b9bd77367f22d29e5cfe19b9b75e21e5cfe1f4f5cfed0e7d104fe35ff71a0e101e4a2e13311d70e11cfe1cfe119b9b7367f21135ff76e4a5e131a1a0e30e03fe4b4b4e4a2e122d8222e3d22e39a9a3e20e30e262204fe04fe1e9a2e22e7d33d37bfe22f5fe22d0e3d303fe35ff78bd3ce1bfe33dada335cf22f6fe4e2d231e1bfe1f3f1bfe33d3384e3d733f5fe,0x7e837df2e76e3a2e1a5e4a1a7e17e3220e1a5e12eda1e368fe68fe2eda772ebf33d204f0e72e3440efa770e30e7d0e7fa1e71e63fe81efa74477dedfe1a3fa7339b18331f0e2a1e72e33e1afe37af73e30e6a0a0a0eda330e2ad2a0e6b1e72eda1e33e0afe379f75eda77d3433a6f0bbfd3d56a378f6a6a443a6f0bbf202f1a77d441c2a2ad0e3b1e7da3441e33a6f30e0bafd0e33e19fe377f70e3d2e33b3b3441c2a1376fddada344d0baf201f577339b333a5f4a4a3a4f13a3a3e3375f3a1e30e130e11a4eda4e12e2a0e1afe93d6e3373f330f1e300ee02e6b0e0afe43d0e32e02e3372f32ff1e3ce02e3b19fe19fe6e21e3b0e133115111e3371f26e19e8328f3e280e23e82eba6e210e31334e1334b4b2e3de80e4a884e4af4fe4e2880e1331336e188666e3477331e8326f22e3a1e83e11e88e4b225e32281e21a1a9e30e82e21e80e22e0b50e21e30e7882e0b0efa3e21a2e2394f1a222e3370f20e31e2a3e21a0e2d0e240e2d0e3d12e9a2e20e30e21e1a393f334333efe3efe1e33efe1e337cf3336ff70e336af1e3363f1e35e75fe1a335ef352f10105a5a75fe1fef4e1a772281e1a1e9a1e4a1e1a1e22e1d4a4a1fdf2a5b5b386f1a60e2611e2a0e4a2a2a00e1010e1a386f1a1e22e73e4a3e15b5b2e20e1a2e4a2e140e2381f236ef122366f30e1abe60fe2e25a115a2e160fe60fe4a4a1fcf2a3e1a5b5bde1,0x3a3a3e337ff3a1e30e130e11ade31e3a2e7332e3a50e10e3776e17753e11e33e3a3e3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1550 [0x6261911b4062712d134062713406ba2713406bac82086a1340c827134038c8271340386c8208581346c827134186c8271341806c8208291346c827134786c8271347806c8208ca140626ca1406c827d81405386729d814052719d8140627d81406c8277a13405382087a29134052087a1347805208134d7d05620813408c56208134090d527134051ae27a81383d0527a8b6d13052713405a9e27126e30526f4e340526a958134527a9a8130527a97134052081340510d2722e13405271340599e27d91340a0d27581345a0d27134185a0d27a81305a0d27713405a0d208134078d26b9134078d27b9106e30527eca81305271340579e27ec193d40527e8d1340085713400857ad72a13008566cd13400857983400856981340085734008795613400879579dd13400857d913400857134057ad272a1305262a1300852798340526983400852798134008520834008795271340087952082a130082857b6d14008285798340082857981340082850834008287957ec134008572a1302852798340285273402879527bba8130527bb7134052081340569e27e8d1340527b0dbb134057bb134008579ad1340527a8d13405f87134051a6134051a27134051af87134051af8208d91340f827291345f8271367e405f8208ca1405f827a81305f827713405f820813402851a7b0d13405f871340085f871340085f8208bb1340f827,0xa913404927134780492713478064920813b7d0626d814064927d8f9140627f93406492744e134062772d1340627134090d6276aa81305271340f7d52713460d0562081340f7d56208134056ad27d3d13405382086a13405387c0d1340562081340566ad208d913403867134afd06271340efd627185d4062613470d05271340561e271340f1d627134180538730d1340527134058ad2713406eb274a13056271400a5627b83405627d9291340271340bc52719d1340527a929134527a929134052081340561a71340538f82086b1340527134785f8271347805f82081958134627191341862719291346271929134027192913406208191347862713405c62713d134062711b40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 985) (nx := stop_x_6) (dH stop_P 947 2522 [0x3ee0390f918ee001ee82e15fe031e15fe4e338ff4e7dada88d3b3b3c6f3d15fed3d0ac38ef3dada333c6f015fe20df31a1a88d0e3bdb2a2ad2e8dada4e803c6f7e3dada3dd0ad3cb0a30a4e338df3e711a1a315fe15fe2ad0a38cf1dada33d3d20cf833b6f34e2a2e1afe38af33bf7e36a319f0e30edb34a4a3f9fe3dd209f225e32232e21a7e3833b5f34e6b0e0afe0e15fe2e3389f33af6e3dd36a318f3113d15fed3d56a388f36a318f3115fe20af3a21a111a1a4a4a209f17e230e3b12e3113112e3387f0e2ae3386f0e73e20eec3e4a4e12e2a0edb933b4f0e31afe5e3384f339f1e302ee02e6b0e0afe933b3f0e30e0afe2e02e3383f338f1e300ee0112e3b19fe19fe3e22e3b3e10a112e3382f26e13a3b2f1220bcf2e0b22baba5522e3a5e23e9ababa200a0a00eba0a0a02debace0b0e84e24e87a7a9a9a0a0a3e9a0022660e214e26eba5e204ee3337f23e30e231e25e35e9aecec3e21e1ecec5eba4e17eba7e1ecec4efaae8d4a34eba2e30eecd25e4a11d136e3ad4a4a206fd1e102ee8fafa3300a9e3fafa33010d205f0efa1e31e715e2c7e10efa1e31e71e850e20e70e33e233fafa4e30e21e0b4e17701e14e05fe0e23a3a0e83e18801e122ee05fe10efa4eec0e32e4a2e3336f2ae17eba7e1ecec4efa2241d22e3a771e4ad2e4a335f0e26e1d1e11a1a0e34330e7d4a88334f1d110e31334e1334b4b2e3,0x9a222e1cd0e9aae81e2c5e74e29e823ee09e825ee03311d218f3e81e3a331fee10fe5e86eda33dada08eda33dada882effd217f3e10e85e4a6e18e81e2c7e34e0b886e32e2338a8a4e33e85e101ee8fa8e7fa844883f1f216f1550b20e0b1d00ee13e2c224a0a1104a4a2c2c1105e51e91eee0215f4e0100fe5e1214f011552e22e04e22a2a6e11e2a2e21e15e0113a0f222a2adbdb1e25e12e4a2e89ebace0b1e2332e1a7e8348f1e230e25e8d9a9adbdb4e9ad0e2d0e2be80e9a6e7347f2e2880e25e80e2a4e1afe39bf345f7e1afe886a2edf883eaf6a3dcf3d8f336a286f1e6a772ad80edb32af9fe2e2ad0e6a210f2a1e339af0e72e17e8d2a10edb2e119fe19fe115e80e6b0e0afe2e15fed5e15fe1e0afe399f342fce0afed86add819fe3d6f3d5fd36add31e15fed6a0e0afed6a6a56a6a15fe6a6a398f341f6a86a2ecf8813d6f3d5f1336a285f32e15fe213f3e6aecec6a6ad26a0e3a1a1a6a6a25fe25fe6a6a2e15fe210f6a6a1e0afed2e6a0e22e83d6f0afe3d5f4e3a3e8228d47fe11dd3ddd47fe331131e19fe397f340f02ee19fe1e26a6a1e1db14a11d12add11396fae2dd133e1d47fe11212fd2e13e3395f2e70e6a7e8d6a6adbdb3e6a0afe0afe6a6a7e833df1e230e22e863e31e9a6e211eecbe81e9a9e25e51afeae7a392f91eee06e8ce3391f4e72a2a330303c8f33c7f01e2a0edbd2a5e50afe2e8,0x4fe2e30e7331a1a1e340cf3344771e9a0e24e73e240bf220b0b38e13e3ab3a3a131e3a113a3a0b6e70e9a9e201e340af222e77e3dada2e73f7f1e301e37a7a0e4dada0d223fb1fe320e32e70e9a2e20e301e21e309a9a9c9c9a9a000e2d220022661e2dada3d0e3d3d3a22d33dada31e9a1eba3f7f0e3d30e8b1eab2e8b00e9a033dada31e22e3ad9a9abdfed2022023320e3221eba0e21e32e23eba03e20e81e4a1e10e301e28e4ad4e14e71e31efa3304a0e3d33f7fe4e70e37afafa33010d221fb0fe3141e30e77e81e32e2338a8a6e31a9e8402f5e8fa6e3fa344d220f1a1e3da113e71e840e10e32e73fff1e10e7a3e10e766ae7d7732e742e7fa1e71e63fe3fef84e77afafa744770c0f21ff13bf737733433d4a887326f12d17712e73fdf4e21e10e7664e70e32e720e720e73fcf23e70e9a3e217720b8721cfe1cfe2fafa8d0e8d8d122d88fafa81e9a0e4a88fafa81e22e1d4a4a21efdd0e8f7fe20e06fe1e4b2e06fe00e4a0200e1011e80e22e83e9a3e11e81e61e90e1a7e81e2c6e0b6e1a0e23e8d21df4e81e03fe221eaa220e733e20eda0e30e92e31a1e20e31e9a2e2d221a1a0e21e82e22e83e9a3e23e8d0e20e81e9021cf22aaaa421bf03c1e2eefe111e211e3c229920211e3c2261e21e3a219f2e5d51e20e703ee0ae81e9a5e76e2110e0b2201ee14e4a2a2a1e23ffe3ffe11e23ffe3ffe0e20220e60e,0x7991e70e9ad0e22e02e70e36e03e72e35e044e21e70e80e36e01e32e27e0ab4e211a1a11d31e22e73e0202206fe11e01e19e015ee18fe7e85ebabe1da31e20e9b30e9b682029b9bdada9b9bdada1e21e3a1e3ec6e84e4a9e101e822cf4c4c44aa444e32e202e89a9a2e2788420efa20efa0e2113311771e820e32e70e9a2e25e1a0e32e9a41df1e245e37740e1a0e35e7a1e30333a3f330e7a7e44e9b2e34e7a110e43e4a6e11e4d1e4772239e7a8e1a22d6e7a08ee40eda1e713e70e01eda551eda00a4e7333f2eda6771e1010d22bf5e72eda1e9a5e76e27e7004eda0e9a2e7d1e200e70e9a7e25e3402f1e8ec3e81e2a416f32a5e3332f3e35882fcf44415f34c33d22af0e73779b74e9b7d229f3e75e9b117550a0a1e7001101e7ec4e722331e2c0e77e27e70efa0e7220e30e9a0e7d6e70e9a5e22e2ad6e733a5f773401f3e7a3e7330f05ee08e75b5b0e78a8a2264e27722774e9a5e22e6bd6e733a4f773400f5e90e70e93e732ffde01e3d228f553e20e34e78e81e9b3300a08e9b33010d227f0e34e11e8005eba6e11e20e32e2411f72133a3a0e3410f8e72277225e2c0e70eec3e70e9a9e243da2fafa0e75e82e332bf3772fbfd226f3e82eda0a0a02eda110220e30e7d2770e9a1e87bfe2e70e9a3e2da772d12e3a331e7a110c2f225f9afe9e70e340df331e42e71eda1e368fe68fe3e77adada344330c1feffe8,0xe1d112e21e1222e1236f9a0e1d20220e14e21e1dd1d2211420f2e1f6fe1e10e3cd4e1235fd0e1da32d08fe424f2f2f203c3c234f5e2a122d01ee2a62e034bf0fee021a0e4d1e4d40e2d2232d9c1e9a2a9a9a5e2233f9a0eaa1a1e293e2111e02e24e5a0e2023e03e70c3f2e00e21e43e27]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1564 [0x30264aaa1318027b8aa34026b8aa3418027b8aa134180208aa34180c92713460d06271340f7d6276a185d406276a13403867c0d1340627134066ad27d3d134038620813403865ad20813470d06271340661e27ec581406271341803867581341806730d1340627134068ad274a1306264a131806271400a626141800a627b8340626b834180627b81341806208340c962634180c9627134180c962086a2913402729134038271340bc62719d1340627a958134627a913418627a929134627a929134027a929134062081340610d27bad1340627a911b406279ad1340627a8d13406f87134061a6134061a27134061af87134061af82086a1340f827134038f8271340386f8208581346f827134186f8271341806f8208291346f827a91340f827ca1406f827134786f827134780f8271347806f82086b134062713450d06272913478027a9134786271478094d62766d134780620813478080e6208d8140386629d8140627a9d8140627d81406f827d8147806276a1c1340271c13403827a91c1340271c13478027d81c1406271e5e3406278dd13406271340c3d62747d1306267a13403862087a58134062087a13418062087a29134062087a13478062087ad81406277a1c3406271340671e27134d7d062713408c6271340651d61340651d276a1340492713403849271340386492081341806492086c1340627134f9d0627,0x13da81305271337e0526136ed40527cdd34052658131b4527131b4185271382d40527131b40f827a8131b05277131b40520812da813052712d1340f1d27134ed4052713c3405ba7134055ae27aad13405ba20812d13405ba7d91340bac871385d40c827581345bac8758134f1dc8275813405ba71340f1dc8274a13185c827b834185c827b8134185c82083418c95c82758134185c874a1305c827b83405c8271958134c82713405cc827131b40c827d9ca13402758ca134527ca13418527a8ca130527ca713405208133ed40527a9ca13402719ca13402713405c81a713405baf8208134185c8f820862d13405ba20862d134185c8208d811b405270cd134052769d134052758aa13418074aaa1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 985) (nx := stop_x_6) (dH stop_P 1069 3022 [0x7420f20200c5f243f0e71e32bfe331a1eda3da30e7227eaa440f0e22bfe2bfe0e20e7d6e247d74c4c442f6e735ef5aaaaa77beaa1a1a0e743ff0e43efe3efe1eaa77211229e106fe06fe1e10e74e27712e735cf1e10e3cd778e143ef1e102e73dfe3dfe1e122d42273e23e73243df22a2a20e9c0e25e7aaaa1e22bfe221a0e24331e70e35a3e72e304a4a002bfe0e309eaa0e70e31e3ad3e11e3772200e14a4a000e1ab4e1dd144772110017711d74e4ad1611011ab3e4a8e14e2a772273e2a62e035af5e06e6142f0eee0220242f220e4357f79fe203141dada009a6a356f0202240f3dada43af30d04223ff203a425f220223ef113c5e223df0e01e24dfe1e043bf5a5a0e1a1e230439f4e00e42e4dfe2e723e07e641ff224e74e33e0d1e3441e00e70e3be033220e3772235e00e80e0355f32e063de0144772231d26e4ad092e062e1354f18e023cf1e00e71e37722334432e9a113d0e3434f16622d1353f11d0e9ad107ee66e77e34433440423f1e3d3391e300e70e35aaeaa1e442ff5eaa222eaa23bf9a1e4201e2d4e21a1e4225a5a4431f42ef4d429f4c4c44422f3eaa41eaa352f5a6eaa23affafe0e41a325a0efe2a22f4f1e4239f1a3d4442cfd1132429f1c2a09a12f3f34ff0201238fdd20e1421f160e134ef0e4a2e1237f4a0e13443310e06e4a90e103e1220e377001e31100e80e134df0e10112f7f0e1d8e1,0xe77e3fafa3304a0447f1e3d33f7fe31efa0e70e3d33fafa33010d24df14af30efa1e31e70e22e4a455f0e2121e4a7e10efa1e31e72182140e21e70e8330e9a2e20e3fafa6e30efa1e3da0e345af3372e3fa3446f0e3884e3dfafa344d24cf149f31a33da2e72882140e10e30e73fff1774a4a3e10e7fafa6e70efa1e7d7730e7d2e7fa1e71e63fe3fef454f2e70c9ffafa744770c9f24bf148f71a331339b33d4a4a87331f12d110e710e73fdf2e21e10e74b4b2e710e31333e4a3e10e34b4b2e31dfa11d811e81d3fdf110e22e4a4e1202e21e12e20e30e7d20e720e73fcf227bfe0e70e9a3e2110e70e3d10e31332e1f5fe1e1ab34a4a6e1da772d8872127331e733e7364f33d7742afd24af147f4e72eda4a4a002bfe0e300eda1100e730e71eda330309c34a4e7363f0e303360e3ddada77429f10306310d249f146f6e335ff1e11cfe34a4a4e104fe04fe4e16e70e9a5e203340af224e70e304fe3e31cfe7701e33efbfe3c3cd2fe33923fbfe248f361f090e7247f711d2fe3da311008fedd32120e7246f0e1a449f72446f22e39e56fe442f22422f0e2d2332d4f231e56fe245f2ade1a2e56fe2e1a80fe277d0e73770c6f244f4e79b9b79b4e72209a9a002202e9b677220e733e230e20eda0e2d330e1a0e2331e9a2e23f7f221a1a0e22efad30e2d30e21e70e231e9a3e24efaf7fe4e2fafa0e22e732e70e30e0c5f7,0xdada35a33297f247df347af475f32337fe259f1e6bd1e3773457f39e03e6b92e0372f13ee072e34e70e30e7cfe031e7cfe330afe0afe3e7379f32e6bd0e35adada77d3f3fe3b3b472f7cfed5a5a0ac6a378f0dda33f3fe3472f07cfe258f5adada77d3b3b36fe36fe2a5a5a1e77e60e3772231e15e36fe2e62e36fe3e3b1e65e3b371f113e36fe77da2e377443e70472f0e30e36fed3d31e36fe3319fe19fe1e7d0e3377f32e3bd0e336fe36fe1a34401c2adca1d3376f12da30e4d336fe257f154f2e3370f33d3d254f85fe1e32e7220e32e75e39b3449f7e336ff33d9b9b3d253fd6fe3e71e9b32e7444e70e30e71e9b3304a0e3d0e72e9b42e336bf33d9b9b33010d252fd5fe316e736af0e4a1e11e75e4a6119b9b3e11e80cbf0cbf110cbf251fd4fe6e71140df3311332e71eda1e368fe68fe3e70cafdada7742cf330caf250fd3fe2e37331a1a3340cf3344771e9a0e24e71140bf22453f721e3367f0e4aae13e3452f1313872233a451f5e76eda33dada0448f1e33f7f1e300e70e3ddada33dada7742bfd24ff14cf320e32e70e9a2e21e70e309a9a9c9c0e9a40ef22022660e23320e30e81e30e9a2e21e30e240af32e9a03e20e81e4a2e13bcf0e74e4a406f3e122110e22e4a456f0e21e4a6e13bcf14efa0e71e3772233d4a31e9a1e4ad0e345ff1ecec22d1336f11d0e4ad11d131e22e1d4a4a24efd1b2fe11d16,0x1e3de09e92e00bee95e30e9ffe031e9ffe02ee7da331e49ffed8d0ac6a6a1e409ffe263f6a6a0e41c7a7ad4332e411041eda3443d3cbca3ca02ee7da1e3221e37730e1a2e304a00e80e33a2f0e30333a3f0e3d3445f433f1010d261f15af34e9b1e34e4a0e82e9b42e13a1f0e4a6e1441e34e70e7a3e241df0e71e31e9a2a2a4e20e32e70e9a2e21e1a0e30e9a41df1e20e71eda30e80e3ddada3444f432fd260f159f2e31a1a3221e304a4a000e3ab33001101e33bcf0e3112e31e70e4a0e306fe13efa81e4a6e144af401e725ff5a1a7744341a34400efe2a2d3441e725efd7fe0eda1e712e70eda1a1a1eda04a4e737ef0eda07760e7d70e1010d25df157f6e72eda1e9a0e741af2e70e9a7e22e32e12e73e4a2e137df1e70e1a1e5a0e1a1e745af72e33e73bcf331e2a482f32a2e73e1a37cf1e3480f33fcfe77431f6a3329af47ef34c33fcfe25cf156f33114e7375f1e34a0e131e10e71e1a2e4a1a1e10e73779b4e737bf374f7d9b9b7d25bfb3fe4e70e9b1172a2a4a4a006771e9b01101e73bcf6e7220e30e9a0e7417f2e70e9a5e21e2ad1e3773458f33e2a92e0373f1bee072e34e71e31afe1afe3e737af32e2a47ff1eda33298f3030477f3474f5a5a0e2a1c1c0e2ad2a1e1ad0e1a4e5b60e261e3772233e1a01ee37fe1e1a2e20220222d5f231e37fe25af2a0e75b5b0e72e3772e1a3e72e1a2e37fed31e37fe,0xe9a9e823ee02e3ecec1e23e30e9a2e340ef20e37e29e825ee02e72e340df70e33e3a3e32eda0e34332e71e33e68fe40cf73eda77301f3349cff0fe445e806e80e7a30e0a3e3409f4e7300f49bf26af1030631010e310e3fafa2e3492f1e13e23ad0e3a44d07e3a20e0bcf408f223a3a5e23e9a29a000a0a0407f9a1eba23220117a7a4223e100110e63e4a1e133444e12efa1e26e4a2e3406f28e15e3405f82e1ec5e8d4a6e1d1e11e3ec2e72e30e9a1e38e20e3269f4144d441e1443eba2e13e89e27e44e35e23e8be11e87e13e82e36e11ebb5eba2e12e81efb6e86e16e88e77a80a0a881e7a1dfe1dfed7abe80aff6e70aff8848d440d1fd0aff80e40d1f268f410e4d1dfe7a2e83e44e80e4848445e75e83e184e10e7a2e100ee803a5f88401fbe9be82e98803a4f88400f7e95e14e82e34e88a8a0e86e31e3a3310e3664e3492f3e13e20e30e21e31e21e30efa1e21e83fff80e10e84e19e8fa4e73fef1e7fa0e8493f266f3e82e784420b1d1e13fbf21e1442e2009e1222e4a3faf4a000a0a00e4a0a0a01e301e8be4a3f9f8ae1337e11e3492f220e06fe337e13e3d222e06fe7e87eba9e1431a0e3770e84833d0e8265f1142bdf4264f42bcf42e33e2334e21e80e8a1e21e33f7f3e239eba8e2f7fe0e70e26e81e9a4e21e31e130e11e75e2a2e3a9e303ee900bee9ce30e6a0e27fe03048cf327fe7e70e7a0e1cd2a,0x41e20e9a7a7a4223ffe3ffe1e200221e4000e9ad]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 575 [0x140c5d5261340c5d527a3e1340527d9cdd3405272bd1340527a8add305261340c8e5271cd1340527a81305f1d2732e1340527a81393d0527ead73d340527581317e05275835e13052714dfdd3405275813401ad2773d134180573cd1340527d0d1305264a1305eb27b2e4a1318057d0d1318052752e13405274a1300a527b834040e26b83408a26dab830526b83405eb27b84a30526b83400a52714db83418057b83418040e27b8341808a27b83418058a208dab83180527b838b4180520813408a26b813405eb208b813400a52081341808a2713418058a208138b41805208341803ac957340c95eb273b2d180c95274a30c95260c34180c95208340c90a52713b2d1805274a130c95270c1341805208b8340c9527134050ae27a813055c27]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 985) (nx := stop_x_6) (dH stop_P 1182 928 [0x76a6a88550e40e548fe48fe00fe5500fe00fed500fe900fed92e07fe1e51e07fe0e6ad47cf00fe3aef00fe0d0e6a80e549ef00fe0e54abf0e533400fe496f9349900fed907fe55ac824aaf2b552b2b495f52b92bd0e2b6a6a48ff47bf2b3adf2b0d01e5dd0e5b8fe2b5f1fe2b554a8f3e526cf2b0e5007fe07fe8847cf346b6b43ffe3ffe56a3acf0dda2d5e56e906ee006ee9277f4e040404d276f2e4249a7a6a47af30402a7fd275f723220e1c2a2a248fe48fe00fe4400fe00fe4500fe92442e07fe1e51e07fe0e6ad479f00fe3abf2020e6a84e549ef00fe1e5274f55434400fe494f2e42240a559a8802273f007fe07fe88479f0e3b441c1c56a3aaf026a6a2272f33e45e82a5f40e34e0a4a4f31e0a8e33e46e25e82255e21e412e451e4111e40e56e0af1fe2b2e0a114478f4a3f42b3a9f21215e5dfed31e27fe6e8a4e5dfe48cf77477f774a2f0a0a1e31ecb8853ffe51e14fef1fe50e8a2ecbda49ffdd0a476f3a8f1211e3b23b3b12e19fe7e23e3223223e3475f2e20e312e411ae7a0e0a9e2a1e455441e54e0a1e2a1e52a6f32e27fe1e527fe474f4a0f0a0a05dfe5dfe1e52e27fe2e8a3350a314fe14fe3e5d1e5f1fe55d0a473f3a7f12da49ff1271f10e3b000e3b1e42a5f3e412e48e07fe2e50e6a4472fd4408a3a6f442e51e4d250e89e0af1fe5512214e73e31e9a5e37e2de3a023a3a40ff3e43eba7a7a,0x5e4d1e4d0e4ce8ade7a0dee40e20e1a7e39e7a3a3f25e31e7a9e23e37e44e4a4e22e44e24e81e9a6e21e341cf1e74e48eba6e19e427ee03e415e403ee03e841af3e25e806eba4e22e45e3a9e24e9a7a7a24e12e75e4a6e11e1c1e22e1c7e14e4a2a2a3eda2a8f5e34baf11335e72e47eba6e12eda4e140e13e0a1e3a4e15e53eda5e3d11335e72e57eba6e13a3a8eda553e11a1a1eda3e6a3e8417f0e70e24e8fafa2e81e9a4e25e51e920ee0ae85e700a03e7a4b9f7a1e83e6a0e30e51e33fe4e6a3ffe553ffe3ffe497f53ffe93ffed0e7a6a6a490f481f3ffe3aff3ffe04b8f05e54a1f3ffe7e511fe11fe1e51e33e22e71e31e9a6e231e1afe2e78e347ff73e300a03e2ad2a5e57e9de49fed94e00aee95e56e906ee005ee94b6f4e05e51e905ee0d5e9b7fe0fee0ce800a5e704884aef84d4adf9e827ee031e0afe2e73e300a4e347df71e3774aff6b6b4332a7fd4acf34a9f3e85e6a10e51e32a5f34e6abe80e50e80e51e07fe2e7d4e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 954 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1539 [0x8134052088858134052088813418052081988134052088813405c820888d81340520888aa1340278813406278813405620888b913405208881340285208887c340527134028d52714d134052788134050e2762d1340527134089261340589278813408927139c4052713403a5613403a5275813409527581340095208134180952713418009520813c1d0526d813400952081340096279a1340527b91340095208134009285208d97b13405208587b134052087b13405c8208d87b13405208aa7b1340277b13406277b1340562087b13402852087b3400952779d134052765e134052702e1340527134052ad271397d40527887b340527d9713052758713052771318052719713052771305c827d87130527aa713026713062671305627b971305277130285277ea130527397305267305e826887305268871305277300952677b13052774e71305271dd7130527f1e713052771305d5d27fc7130527f8d71305277130f2d52789d713052781d71305277131fd0527d948134052085848134052084813418052081948134052084813405c820848140626481405627487305264871305271395d4052749d13405277a13405271340511d271392d40527481392d4052083b134052713406952748134069520853e134052758134c405208134c41805208133fd4052724d134052713e6e4052713c9d0526d814c40527734c0526,0x53d1340627b953d1340520853d13402852087dd1340527134060e52763d13052613eed40527ea1341805719ea13405208ea13405c8208aaea134027ea1340627ea134056208b9ea13405208ea1340285208134053ad275cd134052713400ad52713f6e4052739581340520839134180520839d81340520839134062739b91340520839134028520812e134052713405e5d27d91340e8275813405e82081341805e8208fb1340527134bfd0527191340e82713d1d0526d813405e8208cb13405271340e8627b913405e82081340285e8208587c134527587c134052087c13418527d87c134052087c13406277c13402852081edd340527a1d13052613a3d40527d98]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 954) (nx := stop_x_7) (dH stop_P 228 5885 [0xfe066002e2afe5e51e65e0d64e04e57e60066003e60dee58e9a4fe0e00f5f00ee05e5d2e800ee5113f0e560e5102f0e58a5d2e512fe2e57e1add01ee1a06ee50e1abe59e803ee0d94e00eee57e98a0e0d00ee05e51e620ee0d9e53e98a0e0d00ee0d90e50e9d5e9155d998a9c1fe1e9d07ee905ee0cfe0eee9d4e91e8d6e8a0e52e91e8adaa0e50e8a60e8ad8a4e90eac0e8a0aeedc1eaa1e98808a8a0e0d00d01edc6aa3e03e59e9d9aeaad09eaa3e90e14e05c3e15e51e903ee0d94e006ee5d4e0d2e51a2e562e9d2e95cde0d559d11e5daa99d3ad199d155dd1e3a4e53eac0000cf00cf02e013f5e5cdd03ee5c550e3b52e9612e5c1101100d0d00ddd2e01e51e9555e0d900eeaad05eaa2e98a0e1be09e809ee00eee55e91e8ade01a0e18e40e1eb1e121fe0e0a7dfe0e0a4e13eebbefe3e0a0e1a2e3a2e0a00f8fef8fe3eeb02e100f8fef8fe2eebf8fe2e4f8fef8fe1e42e0a0d2e0a2e1a7efe6e40eef0eeb8a0eeb0d1eeb8a8aebeb1ffe0e0afdfe0e0a9e5beb1a1a4eeb0d4eeb8efe3e0a1a1a7e4d2e49e09e400ebeb15ee006eeebce1a0e6010f010febebd1e69e0bffe06ee002ee6a0fe4e0d00eeb0e03e6d601e609ee09e89e0d00eeb0e06e635ee01e6debebd0e62e7a2eca00a001ee7b05ee69e49e0ace4d0ceeeb8dfe0e0a04ee1a2eeb0e1a3eeb1e6debebdce6d1e6dce7b67b7b1e2a2eca000df09c9c2e0,0xaa8fe9e0a85fe01ee0a8eca1e00e0ad0e0a3e40fe65e0a9e7abe0ae9d00de2ad04ee562e9d0e90eca7e043fe3e03e0a17fe2e0ad0a6eca4e0a1eca4e2a0ecadcacad2e0a02e19eca2e34fe3e0add4e0a82fe04ee0a149f6e0a9e7abe0ae9d03ee0d4e0de7a0eca7e02dfe3e003ee7ad94e0ae9d007e2a01ee001ee7ad0e0d3e04e9c5e0a1eca4e0a7eca000a0a04ee2a6eca1e01e0a3e9c4e7b11df07e0a06ee02e40e9a98fe9a9a3e5cafe52e25e4112f99885103f1e52e22e4116e9a0e5663e4113f51e41e50e19afe0e1cffe97fe0e1a3e5abfe5113e58851510ef0e10fef13e51a1e5169a9a62e52e10e566111e5102f11d110e510e584fe13bf1169a9a64e52e07fe1e1aaffe83fe5e1a7e56d1e595fe551a0e5a6fe551e1a885111f58a8a5591fe0fcf50e8a1e5dd5e51a0e5dd661e9aacfe9a9a92e694fe91e6334491e6c8fe99883a3a1e92e2d550e9a66e9a4e98a9a9ad9a9a0e9155d9a69a9a1d1e1667e9a127f2294e6aafe93e1449d81e9c1fe15e90e11e92e2d1a1add1a1addddd8e51fe5a5a0e1a5a5ad606d060602e51fec9fe51fea7fe0119f5a1a1a81fe07cd00e6c6fec5fe00fbfa2fe02e51fe00e1a00ff1a1add60e1a0e60e0d1a1add00ff00ffd66d6d08ee92e607ee9a9fe0e993fe2e966ae9663e90faf8e9d556d55d6dd65e7bdd3e7b1e2a2e9d0d00e7bd01e5997ffe010ff9992fea3fe08ffea1,0x8cf7b7b3e67ffed7e6dffe0e6ddfe3e616ef2e6a9fe7b2e62e2acaca00caca006600159f66caca0ca0090e7b1e9c22a2a0bd12a2ad2b1222bae7b78fe7b7b112a2a01b8fe0178f0e216df015df112e7b2e2a0b2202b111e01e9cd11e2ad261d2d1621e7b78fe1d0d06166d11e00a20a10022a2a3ad117fe17fed0e2adddd61d2d162d12a2add1e3a0e0d6e7bdd0e7b78fe7b7bd2e7b112a2a0187fe0177f2261a3fed006d61011dbfe015cf112e7b2e2a3a2200ad000a100156f111e01e9c5e5d2e4be02e57e9661e0de4000a0a1aee01e6d55d1e6d5500e6d66d0d01e50e6d7fe0eca0ca2e05e616af2e67ffe2e62e45fe1e6d5e6d0a0add3e6d1e6d0a0a0ffed5e6d66d0ffed0ffe1e0a42fe42fe3eca90a90a90a9d556d55d6dd6d550d60dd0d0d00e52e9b3fe154f014cfb2fe1e02e5d6d0ddd91e60a3fe0d0e02e2dfe5e51e6be04e5be66e00fee53e6d991e604ee0de6dd0a0add2e62dfe6d0a0a6c0e6d66d2e6d6cd6c1e0a2e640fe0a0a152f0a14af0a147f0a6c5e51e6be0ae9663e07e56e67e02dfe0fee09e7abe2a7eca1e50a0a1e507ee0abe7a0a0a550a0a3e2abe0a5e5d2e7abe09e90a0a1e007ee0a9e7a0a0a000a0a8e04e33fe9e7abe09e9661e06eca07ee52eca00caca8e04e42fe05ee7a1e0a1e9d6e7a1e0a3e9d0e20201e61e42fe6e6d6e9661e90ceeca7e0a1eca1e0a0ecadcaca2b0d08ecadd4e0,0x7a1d0f3a1c5f3a3a1e2a1bff7a2a1bbf1acf2a1a2f11191f112e0a9cfe586fe1e4175f5dafed9fe0a0e1abfe5befe115e7a0a0a50a0a2e2a0e21fe1ffe1dcf17fe7a7a1c9f1d3a7a7a2e2a199f1d12a2a551e0a1e51e0a551e7a1dcf2e17fe7a7a1cff2b1c4f1c3f7a21fed17fe7a7a89fe2bdd7a7a4e17fe09fe2a1bef7a2ae8fee5fe2abbfe2b2a190fe3fe2abafe2b2a2add2a2a1e17feb9fe0a0ae1fe517ef1e4174f59bfe161f0a0a50a0add556d0a0a550a95fe58efe0a51e17fe15bf2e7a0a0a50a0a50a0add55dd0a0a3e2a0e1ffe1e6d3a7a7ad2b0e6e9fe0e627a7a4cfe0e6e4fe0e23a3a2b5e6defe2e6173f2e694fe1e61e7a0e615af0eca3a3a9ca2290e38fed3a1e7ad26e9fe1e6029dfe2d202d0d4e61e91eca99d11e7addd2e6e9fe66d17a7add2e6d1e627a7a1d101192f1010e61a5f62e13e616afdce6b5fe2e6aafe1e61e7acaca99caca992eca119ca2290e35fe5e2a7a227a8e2ae7fe1a4f3e2a18ef2a3eaae0fe0b6fe0e4b4fe0d8fe0a01e2a8dfe2a0a02ee2a9c9c4e2a1b0f0e2a60e2a199f0e2abafe3e2a1e0a06e2ad7a7ad5e7b2e66cfe1e62e7b2e2aca0ca1e00e9c6e67b9e6d2a2add2a2adddddd2e7b62e7b18df7b7b62a2a06d0d606dcfe015ff600c9fe7ba7fe1e7b2e2ad0d0157f0d4fe00148f0e7b1e9cd21e7addd60e2a0e60e0d7a7addd9dfe2192f2dd66d6d0e6d2e7b2e67e7b1,0xe61e0a1e61e4a5e5cd63e5c1f3f2e4a113b00ee615efd5e6d11e0ad25e61e01e5c001e0a008e611a1a11d82e218a009c1e4ad8e4a3b3b6e115df4a11552e204e4a4e210a0a11dd3e21a1a11d32e23e01e5c0e1d5e4a9c1e4ad4a4a20e1d1e2d11e5c2e10e3b61e1d7e115cf4a1663e31e59e41e5f1e81e51e3556e80e52e34e51e6f51e40e52e88e14e80e42e52e14e82e56e10e0abe83e9de11e85e62e93e13e31f1f83e32e06e81e02a2a0e01e1f1e08e8ae51e3f881a880e01e80aee0be61e9f00e40e06ce0be92e0be635a5a2e313139e0d2e062e0ecfe03ee01ebfbe01e8f0e01a0e0d0e0d0e067e01a2e01e0f5e0855335a5a60e18a18a6316e9881e61e03a3a9e03e671a1a0d71e0ebfe21e0661e01e4f991e62e01a0e01dff2e0150e3d81e3a0e32e02e3d3a00ee11e31e3adc0e18e0ae66e84e56e61e4a2e30e6d69e4a550e0a3e8ad62e8a05af6e8a5e58a2e8de5d77d72e112ee51e6f0e560e51a50e0a8e51e3f0e506e59e809ee00cee54e93e8ad2e012feae00bfe0e09e809ee010ee51e90e8a04ee0d90e50e9d4e92e86e68a06ee9885509900ebfe3e9d62e113ee92552e31e3a9e0d00e50e060e0d0e060e01a8e0d6e0dd0e08a1bee09e809ee05e54e8a04ee0667e01e6be7aeafe6e7a1adf0e22a22a5e6b7fe2e6176f2e6cafe1e601ee7a67e7a1c9f0e7a89fe0e7a1b0f0e7a05e46e7a6e17fe1dcf17fe,0x4ee05e51e603ee0d6ae06e68e016bfce523ef996604ee05e51e61eee016afce5d996604ee0d559d55d922ff661e52eac0ac0d550d90229fd0d0d1e01e52e96060d0d00169fd165f2e0d90e50e9d60e52e93a3a55d7e6d6d0aee925509900228f2e900d66223a3a010ee9168f4e95e51e909ee0be5d8e0167fce52e604ee02559155d92299e0d00e50e0661e0dd1e01a0e068e0dbe0d9e00e6bce0166f00ee05e6d0a0a214f1e62e0ad0ad0e620cf66d0a0ad1fbfd1f7fdd0a0ad2e68c14ee6eefe2e0a214f2e4552e8c08ee0a20ef2e0ad1e420bf661fcf2e0a02e32e0a8c8cce0a05ee616ee4208f44202f0aee0adafe5e0a213f2e40e8c2e0a6e4a0d3e0a2e8cd6e4213f0a4e3a21fe1e0a210fde4a2e0a4e1d9fe0e0a2e3a3e8c1e59e4ad112e0a3e8cbe4213f2e45501ee0ad5e0a25fe1e4207f44201f2e0a8aaad8a03ee0add8e0a9bfe4e0a2e8cd3e4d0a14e455111e40e51e0a1ffe1e0a20ff4e0ad8a2e0a114206f200f0a0a1a8aaa1f6f8a8a0208c7e0a0e8ad8a4e0a161f0a0a1e6d55d0e62e7a2eca00a2e2a0e6204f661faf01f5f2e005ee62e3bd5e4009c1e0a2a0a0a3eaaedfe0e21e0a1eaa23e0a80e0ad8fe2e0a2e20e3b3e0a1fcf0eaa118a1e0a2e3b2e0a244d661a1a1e6dd1e6d0e6d6d144dd122d0e0de31fed63e31fed2e5c0e61fff6ae5c1f4f112e31fe113bce61ebf4e615ff31fe9e6d10a0add1,0x661e52a2a220e52e4118a0e500253f400e5663e4232f51e41e51e3a2e154e1175f0e51e3a8e4a0e5660e1245f552e0bfefb0e3a23cf3a3a442e4a4e10e0a6e0bfe1558a8a25ff0e3a8ad64e52e07fe1125ef25af8a24bf8a0d00bfe1e584e568a1e5174f552e0bfe79fe550c0c5523bf230f53e41e52a2a522bf0e53a8a2e3a250f96e3a173f9984491e622ff6eba3221e3a558a6eba8a3a04e6155dd1e3ad2e3a8e4a90e61e95e1b5fe998449de622ef5eba4e13e6b257f24ff0024af0eda2e0b4fe1e00e6b253f6b68a118a7e50e6b2e52bfe2bfe0023af20442e01e6b227f2e022af802e6b1e0144d05ee02e68e06cfece92e03e6243f00e40e0603ee04e6d2e9d6b6bd16b6bd1d1d9e0d2e062e0249f6e00e6b3e0248f8e0dcfe6e0242f00e6b0e0dd1e0229fd1e069e0c5fe2e01a3e0d55dd5a5a60e18a18a6d16e9d01e61e03a3a0e07e62e016ef1e071a1a0d71e0228f21e0661e022df991e63e090e02e918a2e1004e116df011558a68a163e03e181a1a006fe06fe00237f20e18e05c0e15511dd3e3ad3e0d0e0d3a3e10e6b611e05e1dbfe0031a1a0ab0e3a236f0e3a1a1a1e05c5c005e4a1a0e0226f2e09e81e54eba2e30e6d65e4a330e56e8ad08e61e50e622cf1e66e4a1eaf6d66e5232f0e599d0e52e80e42e0bfeae5d0e512feae500d77d7722af2e502e3de50e0bfe0fee5d2e809ee010ee562e9d0e90e40,0x6627cf0276f2e005ee65e4d0a0a8249c1e0a2a0a0a2eaa1e0a2e2280f4aaaa6e2b6fe0a2eaa9223e0a90e228af220e4aaaa1127e0ad2e610a0ad6dde95e0cfe27ff64e0cfe06ee917af6e9d90e0a4e94e68a0e9d8e98e6d244dd661a0e6d62e03e0cfe144d127bf22ddd2e6d6de32fed63e32fed2e0cfe0e6d6ae0cfe275f113e32fe6e6dbe6ddfe32fe5e611a1a820e0b1d3e19c1e9ad9a9a4e18e2178f9a1155291161161190e1d220e06fe111e9a4e211a1a321e3a0a0a11dd191161161190e1d22abab0e3ad5e19c1e9ad4e9a4e1d23e1ae2177f9a102ee4274f441e0a16ee4269f2e0a8a8a2e40e0a2e11e0a2e50e0a8a3e80e0a5e34e0a7e826cf0a0a0e21fe4e14e82e0a5e11e52e0a3e8a7e0a8a8a5e0a7afe1e4273f42e3be0a8a8a11ee41aae8a268f2e0a5e3272f41e34e0a7e82a0a0a9c9c0e0a1edc265f1e28e8ae0a267f881a880e0a2443d0e3d312239e65fed2edc62edc26ef1165fe2edc5e6248f01ee626df0e61a0e6d0e6d0e60e0f0fe01e612fe12fe1e63edc264fdc4e610a0e3d81e23e3112e3d200ee10e32e22e026af010e9c5e15e0a8a2e49e0a4e4d62e31e0aae41a0a0e58e0a267f0e0a010ee0a1e6d558a1e61e2a0e6d668a0d06e6247f5e65e7a0e40fe2e07e6d0e3d8a1e61e0a2eca110d21e0ad15e6003edc001e0a00d6edcd60edc8a6edc12ee62e4260f6251f2e42e5176f56e4231f99,0xe0a53e3a2b1f2acf6e3a9cfe0e52e3a2e5002208e40e3a442e52a2a5451e40e50e41e53a2e43a3a1e44e52e07fe064f064f42b0f2abf2a7f20200e45e54e4e1fe56e4550e40e8a0e50e44e52a2a540e53e4dfe2adf4004e2e0fe2e02e24dfe3a3a2e9aae4041e02a2a0e040e01e40e00e41e0244dd44dd22d9e0d2e062e02a6f5e02e6de0dffe06e60066000e60e0660e0660066ce0665e0dd0e06e2b8fe00d552e22e05e0b1a1a00e0b118e08a8a1e0611e025522dd3e3ad002e9a0e0d1e20e3a8e287fe03a3a1a1a0e2621e061002e3a8e09e40dee00eee4004405ee004ee42a3f0a91e0a4e907ee0ad0a91e0a3e9287f62e31fee0a29ff06ee0a28ff0e60e2aa2aa03ee0ab7fe0a6e61a9e4f2fe3e428af04ee41e11e0a0e1299f1e3a21fe1e0a292f0a0a4e18e3a86fe0e0a19113e0a9111e4d0e3a2e0a6e10a1a0e0ad3e410e0a29ef3e0a8298f400fe441199d3e0a9986f2fe400fe1e41e0a1ffe1e0a291f0e0a9d2e0a1128ef0a0a1a4286f27df277f20208e49d4e0a17ef0a0ad1e63a3a0a0ad66297f00ee9290f0a0a10e6283f62e106ee917df4e9d90e0a5e923ef991e67e900e9d8e95e83e6d90e0a0e96e604ee92e30e6282f663e8a09d16ee91e6d144d00fe6d3e61e72fe2e62e72fe244128df0e63e11e9ade6defe72fe3e6d3a44d223ef622ff6e62e9a27bf2d220d7e6d55d0e62e7a2eca00a2e2a0e6281f,0x103e1a62e1a2d7f115a3e1a08ee61e0d0e6d0e62d6f0e62d4f0e62d2f01e612fe12fe1e63e1a2cef1a4e66e32e17e82d1f010e9c4e16e80e00a0a4e26115115116112e1ad1a1e23e3112e3d25e36e102e251161151163e12d0f010e9c5e12e56e8ade50e6d62e115ee56e67e500e5d06ee54e64e53e608ee50e6d66d2e502e115ee55e17fe1e61e2a0e6d66d0d0ce62e52eca00a2e03e65e51e603ee54e60e5d0e58a6e57e1ad68e1a6612ee542caf82c8f2e81e46e44fed1e44fe2c7f772c5f772bff332bcf3e31e44fe3e450a0a50a0ad5d0a0a51e44feb9fe0a0a50a53e479fe52b5f0a880a0a79fe56214f6882e44fe0a1a0e32e1a44d0e84e39e62b9f3e81e91e3994e82e92e34e93e40e92e4d5e8d3e82e98802bdf882c0fbe40e90e4996e82e94220e91e4d403ee008ee40044de0be92e0be61e1ad2e1ad773d39e03e1a62e02bbf6e01e1a05ee00e6d0e0d0e02b7f0e02b4fae081fe007e1a2e4d774e1a7782bdf773d5e93e43e72baf0003ee40e00e41e0661e02b8f6000e4043e00e95e1ad8e30e06e87e06e82e00e34e00a880a880e02e1ad3363d0e3d332e02e3dd7e34e00e3a2200a31e00a1002e38e004ee491e0a1e9d1e607ee0a91e0a3e9d0e202013ee0abe49e0a4e4d41e32e014ee41e8a5e0a0e00e0ad05ee0a600ee4d1e40e904ee0a4e4d44d2e0a02e115ee0a9e49e000ee4000a0a007e0a04ee012e,0x4e1a772232e1c22031]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1432 [0x40527131b4052719131b40520875d13405271975d1340520812d134052712d13405c820813405ba2713405bac8208d91340c827581345c8275813405c8208134185c8271341805c8208191340c827ca1340527ca13405c820813405c8f820862d13405c820877d134052777d13405c820819d813405208d813405c820858aa134027aa134180276a1340627134038627581340627134180627291340627a9134062713406f827134780627d81406261c13406277a1340627134064927f913406276a13405276a13405620813405382713405386208d91340627581340562081341805620829134052729134056208a9134056208134056f82081347805271347805620819134062713406c827d814056277a134056208f91340527f9134056208d9b91340520858b913452758b913405208b913418527b913405c82081383d40527b91383d405208b6d1340527a9134052713405a0d27b913405a0d20837d1340527b937d13405208b911ed3405208d91340285208ec1340527ec1340285208b0d13402857134008561340085271340082857134008285208bb1340527bb134028520813405f8271340285f8208581342852758134028520813418285271341802852081913402852081340285c8208d81402852714028626140285627b91402852765d13402852083b13402852081340285b520842d134052742d1340285208,0x134afd052712dd9134052081340efd52713dd9134052086ad9134052081385d40527add134052712d581340520813405f1d275813405f1d208ec58134052081393d40527581393d40520873d13405275873d13405208ead5813405208581fdd340520814d5813405208581341805713405eb271341805eb2084a1305264a1318052713400a5271341800a5208b8340526b834180527b81340527b81341805208340c952634180c9527134180c9520819581345271958134052081913418527134055c2719134055c20813d13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 954) (nx := stop_x_7) (dH stop_P 731 6486 [0x8ace1a2bcf772a7f277f70a32e9f0a2e1f33dddd31e28fe190f2a6e1a0e5b43d4d2e373324f0e30e3a2232e1a8e28fed31e28fe333e5b312f2faf1a0e8a0e32e8a4e1a3350a3324bf1f6f33d30d31028fee3fe2fc0e3d331eabd21e36eba2e32f5f23e36e20e30e21cfe6eba0e8a8b8b3e211a1a331e3abbbb11d810eab0e4b4eabd22abab0e3addeba88d15e4b2f4f200ee17e1ad88d2d222e1a2e80e1ade59fe1e1a1e20a220a0e224af2859fe59fe9a9a18ef2a1e1a308f8e1a8a4e1a8a6e1ad1a1adddd1a1addddabab30ff2fdf7cddd1a1addddd2fdfdd0e1a01ee16fe2d7f1a1a2bbfdddd2edfc5fe2e8f2dff2def2dcf26ef249f1f4fecfe1e16fe18df16fed21a1addd20e1a0eab0e1ad2d1a1addddabab8a26eabd2d1eabd3a1a1addd3a8a22dd8adababd2d0eab0e1a09ee16fe21a1a2baf1e2abab2a6f2275fabab2292292e3a1e16fe18cf16fe2e8d1a1ad81e2d6e8a0e1ace57fe881a1a89e3a1e57fe78fe57fed5e8ad881a1aae8a10a0e3d31e23e3112e3d24e12e7f1164e12e32e203e1d010e9c6e15511dd3e3ad002e9a0e0d23e10e6bd14e0e2fe00d300e1a00ab0e2d0e26115c3e4a226f1e011a1a11d33e20a0a11dd2e200e1d2e09c1e4ad4e9a0e1d221f3f5e11eda60e12dbf1e1189f4a15e51e903ee0d905ee01f2f9e04e58e960e01a05ee0150e3d31e20e32e02e3d2e24e0d3e13e31e262e18e0,0x97fdb1e5bd2e1aec1a1a356f1aecec34ff3d8ecec337f2e1a5b2e85e1abedbdd9edb9e1a319f301f02ee1a2d8f2e1a2bef882a8f279f863dd0d6d6d03324cf1f8f31edb88fe2a1e1aecec34df233ef1ec3a3a2231e1a1e3a3e1a0e5baedbd5edb1e5b318f300f0e5b2f2f5b5bd2e5b2f2f7e5b1e22eef12ebf12e3f12ddf11ddd131e11edb195fdb1e121a1a3d333e1a8333df30e3a2230e1a33bf1e30e5b7e1a6edbd32edb322f1a5e5b317f2fff0e38a31e1a4e31a1a332eaf2e2f33d30d310db194f1eab33af0e3335f30eab325f0ebadada35eba321f01ee8b33dada30eab278f4e3ad9a9a193fd1e2d35253d2ab33cf0eab3e8b03a0a20a3a025e8b026262022d0e3d330eab33cf21e34eba2e32fef23e36e20e30e268eba8a22abab3e2d11a1ad0e8afeddddd2eab33cfabab339f18afe8afe334f32dfd1cfe11f4fe0eabbaba8afe8afed0a4a010a106eba320f2e4bdce4b118afe8afe2bdf61016107e3ad4a4a192fd2e11a1a11d3221e3ad8afe11dd11eabd22ab0e3a333f03fe3e16e9a1323f1e12fdf200ee17e1ad77d3d3a3a9e66fe7e1a315f2fcf0e1a2f1f7e1a1e3a0a110a1166fe66fe4a4a191f2a2e1af5fe2e75e1a2e4a1e1ad1a1a2e12e1ad1a1e3a1e3f5fe1abeba2e3314f3a0e12f1f10e1a9e11a2e3a7e1a5e4a1e1ad4e18e1a5b77d3dd31af5fe2e70e1ace28fed1e28fe1a9e5b313f2fbf0e1a1e,0x4a4a1a0f2a61016103e18a8a5e83e1a2e4a02ee11e1a8a3e82e4a1e2a2f0f3e19e81e1a1e9a1e8a9e1a1e8a7e1a1e21e8a2d9a9abafe2a2e1a8a8a60e8ad3e8ad01e8adbdb1e8a1a8a8ad01e8a661e8a1e8d6e8a0e8dada31e9a1e8a7e8b1e8a2e8b33dada30e06fe27bf221e8a2d9a9a9dfed1e2d0e8a50e8a4b2e8a00e8a0a0e8aab8a8a00e8a60e8ad11efad8d2e06fe0e8ad0e8d806fe06fe8a8a2e06fe8a0e06fe88fafa80a8010a102e9a1e4a04ee4b2eff2e4a11fa1861016102e22e1d4a4a19dfd1e17e87e4ade11e81e06fe2e8a4e4a2eff3e15e51e909ee0be58a7e019cf4e07e562e9d2e91a0e0605ee018a2e1002e119bf01e21a1a006fe0e2d26e4a5e1552e24e01e8a1e060e18a4e11a1a31e22e19c0e4ad2e4a3b3b2e119af4a3e10a0a2e25e4a1e03e8a1a0e22e1a364f331eab346f25e30e9a2e3305f23e36e21a0e2422f6fe2242234ff2e33e9a308f221a1a3e29e81e1a5eba5e1a31df304fce1a6e3ad4a4a199f2a1e15b5b356f1a62f6fe1d2612e2a1e1c2a2a1ad1016161011e1a356f1a1e20e32e4a2e331cf2ae15b5b2e21e1a3e4a336f3e14134ef233ff142e3a0e1ade5afe1e1a31bf303f0e1a2f3f1a1a2f3f7e1a1e20a1510a152e15afe5afe4a4a198f2a7e1a5b5b05ee1aecddecec328f326fec1a1a5b5b2edbd5edb1e5b31af302fce5bec2a9f27afecdddddd26ff24df1f9f1edf1edb1,0xdada3d0e3d3ddd2f4fe2d39e52fe38cf2e8b62e8b2f5f332e52fe33dada362260e2250f631e52fee4fe52fe6acfe1e8bd31a21a3d23e8b4bf4fe28b8b0e609a1e42fe023e8bd8bd0e8b021e602d11efaddd2fafadd8a8b25e4bd1fafadd0e6d18a22d8ad03ee3cfe38bf2e4bdd6e4b62e4b2f4f112e3cfe11fafa2c0f66016602e21e11e3cfe1a5f3cfe6127f1e4b3e1adde1ad72320f282bfe2bfed2d0e2bfe03ee22fe2e4220a222bfe2bfe2adf4280f2bfe2bfe4424ff4822fe22fe9a9a1a4f7a5e1a0e44e1a0e2bfe0e1a304f5e1a92e1a91a255d25a5a0e0bd22d6227e2c01e62e00e9a668e01a3f1e071a1a00e60cfe99d0d2e061e05e51e609ee0ae900ee04e55e91a2e98a0e0d05ee08e72277225e90e70e63e722e00e62e027ef5e93e72e61e01a1a000e2022e02e62e91a1a6e34e21e1a1e06fe378f1e81e9a3e25e81e9a6e242237af224228a221e1a5e8bfe00ee1a882acf188bfe8bfe4a4a1a2f2a5e1a0e837ef8377f881e4a1a2f1f110a10a10e8a1e82e4a2e1a2e13e1a8a3e85e4a2f1f6e15e83e4a2e13e83e4a6e15e1a3e8a7e73fe3e8ace1a8a8a8e1a2bff882abf27df83e8a73fe73fe1c1cbbfe2a1e1a8a1e1a3e8a376f882e1a5e8a1a2e8a0a8a8ace82e4ade11e803fe0e10e8a0e06fe3e4a4e25e1a8a2e82e1c2a4a80e4a1e8a6837af1d8611e1a3e2a1e1c2a2ace1a2f0f00ee1a882aaf182e1d,0x41e6049e1a0e737ef78339f71773a6f73396f7134e39fe0e70efb4e72fcf3a1a7a7750a772b1f174439fe1acf97fe0e7d77f6fe77d773aef770efb39cf77d770efb0e7acaca00304f771e1a06602e1ad6e70e1a78a78334f732df773a5f73395f7394f0e7d778a77d778a770e0c39ff77d770e0c1a1a8e20fed71e20fe771e5b0e0c4e72fbf2faf2e1ad0e77a1a1a7750a772b0f286f70e4d70676020fee5fe83fe1ad1e1cfe3a3a9b9b71cfe1cfe3a3f2e1cfe9e13fe38df03ee03fe119b175e3a1e13fe1aaf13fe1e1d75157d10e1cfe5e03feab345f15e13fe5e03fe016161017e73adf23acf345f21773a4f23a2f393f2174e13fe0e70e1cfe4e72f9f3a213fe77389f1772aff1713fe1a9fadfe2e78a770e1cfe6e03fe220caca004e1cfe06602dada33dada0e377d2d28a2806fe226e2c881e06fe2e8b0e9a9e271a1a2ab224b2272e9aab4e21a1a22d722fafad8a0e2fafaab8b1e21e7345f2123a8f23a7f122be2c4b06fe221eab2e4b0e9ade25e82e3dfe0e8ad0e8a50e8a0e3dfe1e04fe4e8a03ee08febe04fe2f8f8a5e04fe3dfe3dfe4e04fe33dada80e3dfe285f3dfe3dfe3e8a08a60e8a1e08fe1a8f08fe04fe04fe3c38e78a28d2d73a1f23392f2391f2e71cfe770e3dfe0771a770e3dfe228e08fe0e70e3dfe4e72f7f2f6f21cfe1cfe71cfe1cfe0e708fe77388f3c772aef284f7706008fe1a7f96fe72,0xe1ad2e1adddd9e22fe1e1a3e8f3def3cdf3ccf272f257fedfe1f1f1e22fee7fe2a4e1a61a1a31df1e1a2e22fe2e1a81fe1ad0e7d774477d22d79e67fed2e62fe62e62fe30cf1167fe1e62fe2eaa3ddf00ee6cdfe62fe3e6d0e61a0e60e0d0e6d0e6d01e612fe12fe1e61a1a1e67c7c4e625a5add5a5add22d9e0d2e062e030bf9e0dce01b4f6e0d00e4dfe0e00e6d0e0d8e063e0661a1a1e6dd66d244dd0e0144dd2e6d11d22dd9e30fed67e30fed2e0cfe27ff60cfe662e0cfe30af113e30fe8e63cbf8e61b3f30fe5e62e75a5a772279e0d2e062e0309fde0dae0ccfe4e0d0e01a0e00e6d0e0d8e00e62e01a3e07e1a0e2bfe399f22e7a2e9a7a9a8ae1a308f7e1a0e2bfe28af0e4253f484d9a9a1b0f7a2e1a3c1f1e1a8a8f6fe2d88a27a7a1e1c2e7a021e4021e1a3c1f6e72277225e2c0e70e2bfe3e70e9a8e20e73e1ad2d1e9a7a7a3e21a3c1f1a3efe05ee1a3b7f1a3aef88a8d88a80e3efe398f8805ee0efe06ee1a307f7e1a2c1f0e40d44080e3efe289f0e4252f481e0efe1aff7a1e1ad771a1a1e70e1a3bef7703ee1a7783aaf77dd773397f3be0efe38ef1e1a3e42e3efe3e7306f7a1a1a7738af47706772b2f288f70efe1aefaefe4e1ad2e1a3b0f72346f239e58fe3e1a62e1a305f1a1a3e58fe2e42260e2251f6358fe58fe9a9a1adf2a2a98fe1e1a669e1ad439cf2d439ff22a2a1e1c2a2a2e1ad1a40e1a,0x7630d6d03325bf20df31e0efe1bcf2a2a138fae1a423f77412f3401f139e39fe3e1afb3e1a315f314f0e1a39fe5e1a773e2f17274f11208f111e39fe1bbf2a2acffe2e1a423f1ad740af1d7413f10e1a3e39fe1e2a31df1ad4e1a016161011e1ad1a423f3e1a7411f3400f3fff31ad1ad740cf3d73f7f30e1ade20fedd5e20fe1a5e5b0c3e1a313f312f6e1add1e1a20fe6e1a2c5f773e1f3d4f7273f325af207f206f363dd0ddd6d031e20fee8fe2a2aaffe1e1ad0e7d779b9b7410f40ff40ef3fef1f7fe79e13fe3f0f2e03fe1cfe3e03fe311f310f0e03fe2e13fe119b9b773e0f171e11e13fe1b9f13fe1cefe1e03fed71e9bd108fef7fe74b3fef15e13fe03fe03fe0e1cfe4e03fe016161012dada3d0e3d3ddd3fdf23f5f39e10fe3eff2e8b06fe2e8b30ff332e10fe33dada33eaf223d1f0e2259f231e10fe1b8f10fe299fe1e8bd31a21a3d24b3fdf208fe3f5f309a08fe208fe9a0239ef8bd202626202d11a1ad0efaddddd2fafadd3fdf8b2d1fafadd3fef03fe1d1d23fbf3faf3f9f03ee05fe3eef2e4b390fd4b4bab2e4b2fdf112e05fe11fafa2c4f61016102e21e11e05fe1b7f05fe1133f1e4b0e72e3f7fe73f5f3dddd31a31a3d303fed78bd303ee08fe3edf2e04fe3dfe3e04fe30ef30df6e04fe7cd1e04fe2e08fe33dada33e9f73dff3d0f3cff73258f205f3630d6d031e08fe1b6f08fe377fe1e04fe1,0x1e8d2e8a0e68e5ffe2e343ff11f4fe6e4a11dada861163e11e5ffee9fe5ffe1e1d2e8a669e8ad3e2d2e06fed0e8d8843ff0e06fe88fafa81e9a1e4a5e4b390f06fe3e4b323f2e4a11fafa81e22e1d4a4a1c1fd1e1d11efa437f20e06fed25e4b3e06fe010a20a1024b343f1016161013e8d6e82e4a0e4b343f2e138ff26e11e81e4b8a220e4b5e4a4e21bbbb11d811fafad00e23a325f22f4fe0e3ad1cfedeba1e8343f10e4bce155d21e3ad2e3a8e4a664e91c0f9984490e622ef9962e4a4e19e809ee0de96603ee5ae605ee0be83e93e10e9665e3a1e87e62e93e10e86e338cf2334e26e81e9a3e25e82e9a1e8bd4e2d221a221a228a22de81e9a5efa320f2e238bf24b4b6e22efaf6fe11efad0e2399f222bfe2bfe2e81e9a4e22e1a436f1a5e8cfebe1a2e4114118cfe8cfe4a4a1bff7a1e1abefb1a3efb1a436f1a2e7a1e1c7a7a5e1a011e4015efb436f4e1ad1e1a9e53fedd5e53fe0bee1a2c7f0e425ef44844dd0d6d440853fe53fe1c1c1bef7a1e1a07ee0c1a3e0c2e1a42cf2e1a416f72404f239e18fe3e1a2bfe2e1a31ff1a1a18fe6e1a3ecf223d7f0e225cf2318fe18fe9a9a1bdf2a2a139f2e1a42cf1e1ad340af2d340cf22a2a1e1c2a2a3bbf1ad1a0262620242cf4e1ad5e1a424f1a415f73403f402f3413f3d3d33f7f305ee0efe3f1f5e1a2e3efeae1a31ef1a1a0efe6e1a2c6f1a3ebf73e3f3d6f3d5f,0x30eab294f4e3ad9a9a1ccfd62026202e23324e31e8bf4fe7eba2e339df20e36e22e3447f5eba1e8b1e8a3e25e51e60fee0ae67e01cbf9e55e923ef995e605ee03a8a661e290e6293f3e3a1caf9224491e622ff8eba0e21e3a5524eba1e21e8a1e90e68e82e7a4eba2e30efb39cf26e4a1e46e3ad4a4a1c9f7a1e1bb457f8fbd22e7a0a10a4a7a7afafaf6fe1d1fafa011e4011ebb457f5e87eba9e1880e4451f2242e4a6e1bb457f8be0c452f2ebb1e45e0c05ee23fe1ebbd8437f8fafad3fafa0e0c39bf72e31e23fe1ebb2c9f0e40d44082e4261f481e23fe1c8f7a4b0fe43d88bbbb1e80e4456f3e88a83e0c454f0e83e0c0ebb3e87e23fe188343df88128839afbb8843bf48896923fe1c7f3ebbd4ebb0e68e6ffe2e3446f22346f22e31e9a2e42260e2260f686ffe6ffe9a9aeafe7a1e2665ebb8a28a488448a3e9a399f2d3e23ebbd4ebb449ffbfb8e6efe2e7445f11339f110efb396f72e4a2e4110a3e3a6efe6efe4a4a1c5f7a1e10c44cf5ebb3efbdfbfb1e4a6e12ebbd6e844cf2e8449f88fb7eba03ee1886ebb4efbd5eba6e19ebb0e8afb44cf82e48a2e0cce1dfed1e1dfe1ebb63fe8444f87334f43cf80e0c395f3e71e1dfe1ebb2c8f0e443af4482e4ddd481e1dfe1c4f7a413bf475e8d5e81e8a1e81e48a0e82e8a8e1dfed82e1dfe1881a32df88394f87324f88121bb8850a8825ff488d8968691dfe1c3f,0xa5514fe0e51d3f551a5d0e5be61e8c2e64e8c6e62e14fe1e8c0e6419f3e68a3b329f8a1e14fe5e8cd2e48a1e8c2e8a44df0e8a3e8c8a8a60e8ad0e8a0bfe46af2e8abe14fed4e14fed8a5e14fe1e8c19fe8430f77418f77d0a0a30e8a32ff1e8a3b3bd0e8a1e14fe2e8c214f3e412e454e8c111e42e54e14fed0e0ad8a2e0a114417fd0a0a1a8a32ef21212e8c2cbf3e43e8a0e0a1e8ad8a50e8a14fe14fe0e0a1d5f0e0a143f0a38e7a2e70efb3a6f771e092f1e40efb299f44092f092fbaba1d0f7a49afe430e8a2efb1eba1e32e3a3efcbb449f3eba37ef8463f333a0e43a3a0e40e88a1e8449f3eba4e35e3a87eba1e31e3a2e84eba2e31e3a0e42efc8a8a64e8a7e5bfe3e8a1efc68fe80e0c3a5f3e71e5bfe1efc2caf40e0c298f443e8a5bfe5bfe3ffe3ffe1cff7a484fe438a3efc0c0c1e8a0efc8e8a462f0e8a0e42e8a5efb7efc8a4efc2efb448f82e7a0a87a7a0aba05eba2e3438f803d3080efb3a0f72e37ababa33e403a44080efbf3fe4e3adbaba1cef7a4b1fe436e81e8afbfb1e8a6eba4e35e3a1efc0e8a0e4448f4eba2e31e3a1e46e8a6e7a0e8a2e30e0c39ff22e31e9a1e40e0cf2fe441e8a4d9a9a89fe7a1e2fb8a8abb2e8ad01e8adbdb1e8a00e8ad0e8ad01e8a661e8a1eabd0e3d30eab447f0ebadada35eba438f25352d34eabd2eab3e8b020a30a203439f6e8b39efab0e8b8a6e8b8a8a22dada,0xffe1dbf7a1e2ae82ebb0e8a3e81e45e8a4e2ffe48af81e2ffece7bb8850a50e4482f8478f472f8482ffe1daf5e54fe98a44bf91e2a435f90420f3b3f08a032bf00e52e98a0212f2e05e7a0e1ffe2e0d0e01d4f01e88a1e54fe2e8a450f8854fe8a8a90e8ad0e8a4e54fe1afe8434f7741ff770e8a332f1e8a2a2a486f0e8a54fe54fe552cdf8852a1f50e8a218f1e8a481f8a55470f8a46cf8a8a33570fe51e1ffed2e7a8a8a3e33fe1e2ad0e51d3f53e1a6e5b62d23b5f261e377228a5e1a03ee2efe9e1a41ef3b2f0e1a1e8aae1a1e2620262022262f28a1e2efe1d9f2a2e1a2e5b2e72e3774e1a4e72e1a4e2efed8a1e2efe333e5b41df770e8a0e30e8a3e1a3350a33217f2480f8a477f46ef8a28a2efe1d8f5e0bfe98a44af99e11fe1e0bfe433f9041cf3b1f08a032af1e02e5d99d990e0bfe216f211f01e11fed2e01e88a1e0bfe2e8a44ff880bfe8a8a90e8ad3e8ade11fed8a5e11fe1e0bfe0afe0afe432f7741bf770e8a331f1e8a6b6bd0e8a1e11fe1e0bfed5d85dd50e8a215f8a8a8c8c46af8a1e11fed535d6e51e909ee06e58e98a1e0216f211f1e05e11fe1d7f5e08e562e9d2e93e0bfe2e0a5e11fe1d4fbe08a558a8a44ef58a98ad94e52e07fe0afe0afe431f41af8a330f8a0d02e0bfe2ccf55852a0f51e8a215f8a51e8a46af8a1e511fe11fe0e51d6f5535fffe52e0bfe79fe550c0c55dd551e8a3e0,0xe7a3bfe3bfe4e9ad222e4bb221a1a5e33e41a3e85e7a4e23efe881a2e81e9a4e20e1aae4455fbe7a6e1a9e4d0e48a02ee7a3bbf44e1a2e7a1a1cee409ee02e5ce92e6d6e000ee61a2e98a0e0d05ee02e86e1880efb45cf5eba6e1452f1e842e4a6e10e4befc45cffbfb7efc2efb451f22e7a0a87a7a0a205eba2edad2023b9f2020efb3b8f22eda1e9a3e40244020efb2a4f4e3adbababcfe7a1e29e82efc2e8453f2eba5e78e3a881e445cf88fb4eba1e72e3a5e8425f84e11a8eba0e1a36ef4e1337f3e81a2e4a4e17e1a772231e1a1e9a1e4a5e1a62d13b9f2611e1a3e2a1e1c2a2ace1a336f3e1a36ef3e1a1e22e1d4a4a1ddf2a61016102e11a1a9e72e1a3e4a4e3338f8e13e73e4a2e2a36ef111a3e15e548df51e909ee001ee5219fae04e56e94e41a1a06ee052e3a5eda21bf1e13eda0e3a1e40e1a3e53e148df52e3a2e52e1492f111e52e0a5e73e0a2e88e4ad111e0aeefe3e40e5d0a0a0e21fe5e10e52eda2e16e40e12e521fe0e0ad56eda0a2e11e0a2e3a2e0a2e10e51e0a48ff11555e73e579fe2e88e4a1e5d11245f55fb0e8d88442e4a4e10e0a0e8a44cf6e8a1eba7e8a436f77423f770e8af5fe2e8a2e4a1e3a0e8a213f5e8a1e69fe1dcf69fe0e12e70e1a6e69fe11a0e11a1ad0e179fe1bebb8a8a2e81e42e0c8a1e0c03ee2ffe1e7d2fafa3b5f2fafa0e0c3b4f0e27281e9a3e4024403e2263f481e2,0xce48ace41a1a2e8a0cee7a3bdf443e8a1a404d4d4e7a11ee43e3ae42e9a6e20c88fc222e7a6e28a2210ee4bb0bee7a3bcf44d2e406e4a0fee43e36e40e83e7a6e2fb88bb222]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 285 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 193 [0xd9134052758134052713418052719134052713405c827d81340527aa134026134062613405627b9134052713402852753d1340527ea134052739134052713405e8277c13405278813405271340095277b13405277130526481340527134c40527]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 285) (nx := stop_x_8) (dH stop_P 228 1398 [0x69e45fed5500e6d66d0d2e003ee610ef45fe5e61a0e6d3e6d0fe0e682fe64e45fe0e6a1fe0e61b3e61a0e6d6d5e6debebdd2e6d66d1e69e41fed67e41fedebeb0cfed2e61b1e6d66d0cfed0cfe1e41fe06ee610df41fe7e6ddebebd8a1e69e40fedebebdc0e6d668adcd8a1e40fe5e6b1fede6d0e61a8e643fe66d40fe1e62afe2afe1e61b0e6d3e6d556d55d6dd69e2dfed550d60dd6d0d1e0550e0bfe62e9d1e6a6fe52e2dfe10cf2dfec7fe2e0d51a51a5d57c7cd6d5ddd92e65e2dfe1b07efe5d01b543fea6fe53e602fe02fe1e6dd7e6dd8c8cdd2e62dfe6de34fed63e34fed8c8c5c0e6d66d2e65c5cd5cd5c1e34fe68cce6c9fe4e6a4fe34fe3e6d556d558a68ad69e43fed550d60dd68a0d1e02e53e6a6fe61fed661e43fec6fe2e0d51a61fe1a5d61fe66d61fed92e64e43fe61fe1b00ecf61fed01b61fe2dfed61fed17fe17fe6d17fe17fed6dd6d17fe17fe7bd67bdd6d7bd7b1efe17fe17fed1efed6d0e6ddd1efed1efe8ffe71fe8dfe1efe7bd17fe17fed6dd6dddd7bdd7b0e2afed1a1a6d1a1ad6dd69e2afe5e1bdd7e1b550e1a552e661fe1efe61fe2e2afed2afed2afe1b0e1efe0e1bd51e1ad61fe66d61fed966ddd61feddd61fe4e2afe61fe1efe1efe1e1b1e6d1a1ad1e69e50fe1efe1efe1e1ad8e6d0e1efed1efe5e50fed50fe1efe1efed02ee1b1efe1b1efe1efe1a00ee1efed50fe5e1efe1e1b,0xe80fe35fe60faf64b5e1a2bfedd2bfe9e4bfe8e1ae8fee4fe3e1bb8fe7e1a2bfedafe157f2bfed5fe144faefecafe1e4bfe7ffe4bfe0e1ba0fe4e1ae7fe0e1a60e1a193f0e1a19bf1a4e4bfe3e1a60e1aa2fe1ad1a1ad5e6dfe9e1b61a1adcfe6143f6abfe1e6dfe114f6dfe1e1b9e7c1b3e7cd1a1add1a1addddd9e12fed2e1b7c2e1b87fe1b1b3e12feddfe1a1a16efddddd4fe142f98fe95fe1e12fe113f12fe1b0f9f1e1bdd1e1addd7c0e1a0e7c0e1bd1a1addd19afde2feddd7c7cd7cd0e7c07ee12fed2e1b2e7c7e1bb7fe1b1b3e12fe61a1a16df66a1fed66dd7c7cd9fe6b3fe7c7c66d1fe694fe1e12fe112f12fe690fe1e1bd1a1a06fedd1a1ad8a06fe8ad8a9e4afeae1b86fe4e1b178f1a1adbfe06fe9bfe154f06fe8a9afe83fe8a1e4afe111f4afe1e1bdd1e1ad8a06fe06fed8add68a0e1b4e4afe8a1b86fe1bdd68a6d0ecf8ad1a1aabdd02fe02fed0e1addddababddddababdd1a1addabddab0e1b03ee46fed6e1bdd0e1b86fe1b1bd7e1b177f1a1a16bfab161f153fab6d7efed6dddd3fe84feadfeaafe1e46fec8fe46fe1e1b5e02fe1e69e5efe1e1a0e6d66d1ad1a0e5efe1a1a07ee602fe7e6d0e6d0e6d5efe1e62afe2afe1e61b0e6d3e65e02fed02fe6dd69e4ffe1e1ad60dd6d0d2e061e02fe4e65651e4ffe10ff2e02e6d8fe5deb66debb0fe5deba8fe54e4ffe51a1aa2fe5d02e1a1e6d55d1e,0x1e02fe7c7c2e02fe0e7c1d2f7c7c9e3bfe1e1a0e7ce6fe7c7c1a2f1a194f1a1e3bfe1e02fe0e7c15ef0e6149f696fe1e3bfea5fe3bfe60fef61a661e02fed41d6fdd41dbfd4e3bfe7a1a1ae7fedd41a1ad41e6d8fe46e02fe1eef02fefb1e0f1dff1d1f1d0ffb9e21fe1e1a1c4ffb1a1c0f1b0f1abbfe1a0f1a188fb9fe1a1e21fe1e02fefb166f15dffb152f85fe148f133f77feacfe1e21fe119f21fe1a91fe76fe1a02fe1eef02fefbfb1d6fdddfbfb0e1a5e21fe1a1a193fddd1a1add6d6db0fed1e02fe1eef3e02fe0cbcfe8a1cff1cef8a02fed02fe0c0c1dbf8add0c0c0e1ade1ffedd5e1ffe1e02fe5b1a1c3f0c1a1bff1aff1abafe8a1a9cfee1fe1a19bf8a1a1add1a1a1e1ffe1e02feb5fe02fe0c165f15cf0cd6fe8a147fcdfeccfe8a68adddddd6da8fe8a1e1ffe93fe1ffe1a0fcf7dfe1a1e7cddfcfcd8a0e7c89fe0e7c9e38feeafefcfc8b0e7c1a8f7c7c8a8be0fe8a1e38fe6fcfcb4fe0e7c159f0e6146f68a1e38fe81fe38fe60fbf68bdd1efcd8a7c89fe1e7c4e38fe8a8b8b19af8add1b8add1e682fe8add1ebbddd2e7c89fe7c7cddbbbbdd2e6d1e7c03ee35fe1c5fbbbb4bdd4b4be2fed4b4b0e7c1a7f7c7c9dfe4bdffe4b1e35fe6bb66cfe66d0fed66dd2e6d2fe6127f1e35f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 22 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x1340526]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (dH stop_P 228 50 [0xd02fe02fe7cd02fe02fed7cdd7c9e55fed02fe02fe1bd7c1bdd1bd1bd1b1e55fed02fe02fed7cdd7cdddd1e55fed55fe1bdd1b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 62825881262841678
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [11, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 5) (p2 := 39) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130665__k13

theorem PEqualNP.Outside.V_meta_130665__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62825881262841678 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62825881262841678 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130665__k13.upper, PEqualNP.Outside.V_meta_130665__k13.lower⟩
