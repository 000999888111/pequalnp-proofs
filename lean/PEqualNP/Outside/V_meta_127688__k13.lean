import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127688__k13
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
def w0 : Nat := 18446462603027742720
def w1 : Nat := 14757395258967641292
def w2 : Nat := 18374966859414961920
def w3 : Nat := 12297829382473034410
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18446744069414584320
def w6 : Nat := 11574427655439708400
def w7 : Nat := 6148914689804861440
def w8 : Nat := 18446744072277895850
def w9 : Nat := 18398892597507587840
def w10 : Nat := 18446687779573189836
def w11 : Nat := 71776119077928960
def w12 : Nat := 14757170082422194176
def w13 : Nat := 3689292520605548544
def w14 : Nat := 6872316418017198080
def w15 : Nat := 18374966859426103210
def w16 : Nat := 2863311530
def w17 : Nat := 11574427654092267680
def w18 : Nat := 17361641477096079360
def w19 : Nat := 13527593556008217258
def w20 : Nat := 18422818335611355050
def w21 : Nat := 5787213827046133840
def w22 : Nat := 17348130476094714048
def w23 : Nat := 6148914692668172970
def w24 : Nat := 18432388630850633676
def w25 : Nat := 18446744073692839680
def w26 : Nat := 4042322160
def w27 : Nat := 71777214277877760
def w28 : Nat := 13889313184910721216
def w29 : Nat := 47851476196393130
def w30 : Nat := 18432107379212156928
def w31 : Nat := 17216961135462248174
def w32 : Nat := 13889366167627297008
def w33 : Nat := 18446742978492890880
def w34 : Nat := 67555025218437360
def w35 : Nat := 12297829379609722880
def w36 : Nat := 18446744073703980970
def w37 : Nat := 17361376567555522560
def w38 : Nat := 18374686483949813760
def w39 : Nat := 18401707390224367360
def w40 : Nat := 281251638476748
def w41 : Nat := 14355223815585792
def w42 : Nat := 4919131752989213764
def w43 : Nat := 18446462598732840960
def w44 : Nat := 225176545447116
def w45 : Nat := 71776995251257548
def w46 : Nat := 17361641478443520080
def w47 : Nat := 18446743854666219468
def w48 : Nat := 5787213825698693120
def w49 : Nat := 12297829383820475130
def w50 : Nat := 14757395255531667456
def w51 : Nat := 14771750482783227084
def w52 : Nat := 17361640450346250240
def w53 : Nat := 11574427654097510640
def w54 : Nat := 18216212550151634124
def w55 : Nat := 18446462600164474880
def w56 : Nat := 18446725308997431022
def w57 : Nat := 12302614457078229674
def w58 : Nat := 3689348595698578176
def w59 : Nat := 12297904441321516782
def w60 : Nat := 12321755120565660330
def w61 : Nat := 6148914691230946560
def w62 : Nat := 18085043209519168250
def w63 : Nat := 11574427652744826960
def w64 : Nat := 12249977907702726400
def w65 : Nat := 264913582878960
def w66 : Nat := 14757395256676992068
def w67 : Nat := 1347440720
def w68 : Nat := 17294086455919964160
def w69 : Nat := 17294086455935693040
def w70 : Nat := 18389322083230547712
def w71 : Nat := 18432332555757604044
def w72 : Nat := 18397485201149198080
def w73 : Nat := 18398892597518729130
def w74 : Nat := 18085043208171727530
def w75 : Nat := 280375465148160
def w76 : Nat := 3472328296227680304
def w77 : Nat := 9838263507123752140
def w78 : Nat := 17339123139404165360
def w79 : Nat := 17723342345244569840
def w80 : Nat := 23925738092625920
def w81 : Nat := 71777214289019050
def w82 : Nat := 4629788722542432336
def w83 : Nat := 9838263505978427528
def w84 : Nat := 18062524867779689130
def w85 : Nat := 3435973836
def w86 : Nat := 6872316418185628170
def w87 : Nat := 18374967735588290508
def w88 : Nat := 3674993371882992384
def w89 : Nat := 12249977906287782570
def w90 : Nat := 14757395259540303598
def w91 : Nat := 17348130682253144304
def w92 : Nat := 17361641479790960800
def w93 : Nat := 18374967890207113200
def w94 : Nat := 18442520853841248000
def w95 : Nat := 18446744069425725610
def w96 : Nat := 18446744072109465760
def w97 : Nat := 723401731075648170
def w98 : Nat := 1084258154755919628
def w99 : Nat := 11574427651397386240
def w100 : Nat := 13527668614856699630
def w101 : Nat := 13816949832134142634
def w102 : Nat := 17361641274979971264
def w103 : Nat := 17578658688232845552
def w104 : Nat := 18432388630837264128
def w105 : Nat := 15728880
def w106 : Nat := 57421771435671756
def w107 : Nat := 67555025202708480
def w108 : Nat := 1080880403494997760
def w109 : Nat := 4557361348983324672
def w110 : Nat := 17316604797654200320
def w111 : Nat := 17361641481122672640
def w112 : Nat := 17361641481306831610
def w113 : Nat := 18374966856562791680
def w114 : Nat := 18374966859430690800
def w115 : Nat := 18422724877122972330
def w116 : Nat := 3689517697150995660
def w117 : Nat := 6872316419611057920
def w118 : Nat := 17361429550272098352
def w119 : Nat := 18446650250148948650
def w120 : Nat := 11141290
def w121 : Nat := 45036683484201200
def w122 : Nat := 2459565878785256106
def w123 : Nat := 6124988953138320640
def w124 : Nat := 6196766166001254570
def w125 : Nat := 11574251046637076480
def w126 : Nat := 11574427655170220256
def w127 : Nat := 12297641736783462400
def w128 : Nat := 12297829383618359022
def w129 : Nat := 14757451334060670924
def w130 : Nat := 18157382278550649594
def w131 : Nat := 18377781652142882730
def w132 : Nat := 18389041707765399552
def w133 : Nat := 18398892593229332480
def w134 : Nat := 18413248040372076424
def w135 : Nat := 18427509951728167594
def w136 : Nat := 18442521884617670400
def w137 : Nat := 18442521884633399280
def w138 : Nat := 47851476185251840
def w139 : Nat := 67553994426286080
def w140 : Nat := 72056494543077120
def w141 : Nat := 3689292524041469952
def w142 : Nat := 6148820867675914240
def w143 : Nat := 6872316420880509610
def w144 : Nat := 11529390972207169280
def w145 : Nat := 12297829379778152970
def w146 : Nat := 12297829382461893120
def w147 : Nat := 14699974363705298124
def w148 : Nat := 14757395257822316680
def w149 : Nat := 17221746210067443438
def w150 : Nat := 17348129651460993024
def w151 : Nat := 18229670572478745804
def w152 : Nat := 18374910784321932288
def w153 : Nat := 18429010879589711808
def w154 : Nat := 18432387754677305088
def w155 : Nat := 18446462599591821312
def w156 : Nat := 18446518678120772352
def w157 : Nat := 18446726485818470400
def w158 : Nat := 4289396650
def w159 : Nat := 264917625139440
def w160 : Nat := 13511005043687472
def w161 : Nat := 54308109123907824
def w162 : Nat := 67818908009165040
def w163 : Nat := 868082074056920076
def w164 : Nat := 1085102528146640640
def w165 : Nat := 2459565876494606882
def w166 : Nat := 3472275313511104512
def w167 : Nat := 3674937296789962752
def w168 : Nat := 5497853134615874572
def w169 : Nat := 5782710158698238016
def w170 : Nat := 6872211556390666240
def w171 : Nat := 9259542124351766720
def w172 : Nat := 13889365961468866752
def w173 : Nat := 14468034567615334600
def w174 : Nat := 14700029562624999168
def w175 : Nat := 14757448241684217084
def w176 : Nat := 17197820837041467118
def w177 : Nat := 17216961134316923562
def w178 : Nat := 17316604797659443280
def w179 : Nat := 18080539541171272426
def w180 : Nat := 18446462598985482240
def w181 : Nat := 18446462601596108800
def w182 : Nat := 18446740556131335372
def w183 : Nat := 2694881440
def w184 : Nat := 1030792151280
def w185 : Nat := 52982716575792
def w186 : Nat := 14580400361032908
def w187 : Nat := 52636550801588394
def w188 : Nat := 72001295623376076
def w189 : Nat := 723401728380766730
def w190 : Nat := 1098596834357477376
def w191 : Nat := 4919131751843889152
def w192 : Nat := 5787213829741015280
def w193 : Nat := 6148895926524396612
def w194 : Nat := 9857404096456984780
def w195 : Nat := 11574251046384435200
def w196 : Nat := 11596945995826503840
def w197 : Nat := 12252792698994076170
def w198 : Nat := 12297923133019193326
def w199 : Nat := 12320347724212513530
def w200 : Nat := 12321755047556786926
def w201 : Nat := 12664028327258860202
def w202 : Nat := 13455254486976735914
def w203 : Nat := 13527612247705893802
def w204 : Nat := 13889154236760993840
def w205 : Nat := 14699973487531969536
def w206 : Nat := 14719114078006070272
def w207 : Nat := 14754017507706719424
def w208 : Nat := 14771525306237779968
def w209 : Nat := 15408456810922770432
def w210 : Nat := 15987178195783288968
def w211 : Nat := 17294087486712115440
def w212 : Nat := 17361429344113668096
def w213 : Nat := 17361588498421825728
def w214 : Nat := 18374911660495260876
def w215 : Nat := 18374966859425447840
def w216 : Nat := 18397485201154441040
def w217 : Nat := 18422818335616598010
def w218 : Nat := 18427603410216550314
def w219 : Nat := 18441865175543753386
def w220 : Nat := 18445336677345591210
def w221 : Nat := 18446463479201071308
def w222 : Nat := 876173328588
def w223 : Nat := 56075093029632
def w224 : Nat := 18102703041302608
def w225 : Nat := 22518341739479120
def w226 : Nat := 23925665083752516
def w227 : Nat := 26740530809405440
def w228 : Nat := 45036683478958240
def w229 : Nat := 45300909872312560
def w230 : Nat := 57420895262343168
def w231 : Nat := 67817877217013760
def w232 : Nat := 70369817935872250
def w233 : Nat := 71776943711649984
def w234 : Nat := 230528005979701248
def w235 : Nat := 1085086035472220160
def w236 : Nat := 4923916827594409028
def w237 : Nat := 5782710227417714768
def w238 : Nat := 5787213483448750080
def w239 : Nat := 6144035793070718976
def w240 : Nat := 6147506951280416000
def w241 : Nat := 6148914618222073156
def w242 : Nat := 6872211556643307520
def w243 : Nat := 6917353101496811690
def w244 : Nat := 8608349213600972800
def w245 : Nat := 8608480565726806016
def w246 : Nat := 8608480568590117546
def w247 : Nat := 11529390971955507200
def w248 : Nat := 11529390972039394560
def w249 : Nat := 11574427655608138490
def w250 : Nat := 11601168184901673120
def w251 : Nat := 12249977907713867690
def w252 : Nat := 12297641733920194560
def w253 : Nat := 12297829380182385186
def w254 : Nat := 12297829674530810606
def w255 : Nat := 12302689515926712046
def w256 : Nat := 12374672051132934826
def w257 : Nat := 12658122850304700330
def w258 : Nat := 12659337081856655360
def w259 : Nat := 12659524727630441130
def w260 : Nat := 12659530243715891200
def w261 : Nat := 12731852758595969184
def w262 : Nat := 12731870420579447024
def w263 : Nat := 13522808481403021994
def w264 : Nat := 13527405910032318464
def w265 : Nat := 13902876966512554224
def w266 : Nat := 14757394382794312704
def w267 : Nat := 14987923264947342540
def w268 : Nat := 16927600444109941482
def w269 : Nat := 17197820544983690922
def w270 : Nat := 17312101198031024208
def w271 : Nat := 17316340571266088960
def w272 : Nat := 17339123139398922400
def w273 : Nat := 17361376563513262080
def w274 : Nat := 17361641481127915600
def w275 : Nat := 17362485906068730096
def w276 : Nat := 17364456273855836410
def w277 : Nat := 17723342343897129120
def w278 : Nat := 18014673391583296000
def w279 : Nat := 18085042865921784490
def w280 : Nat := 18377781652132396810
def w281 : Nat := 18379189044211875840
def w282 : Nat := 18393826782370594816
def w283 : Nat := 18394107449889062656
def w284 : Nat := 18398611856970219520
def w285 : Nat := 18401426606737326080
def w286 : Nat := 18401426606738309120
def w287 : Nat := 18401426606743552000
def w288 : Nat := 18420003542893920160
def w289 : Nat := 18420003542899163120
def w290 : Nat := 18422818335600213760
def w291 : Nat := 18422818679208738810
def w292 : Nat := 18428729679490842624
def w293 : Nat := 18429011085748142064
def w294 : Nat := 18432951804142485504
def w295 : Nat := 18434921944282365696
def w296 : Nat := 18446462598748569600
def w297 : Nat := 18446462600080261120
def w298 : Nat := 18446462600332902400
def w299 : Nat := 18446462601427681280
def w300 : Nat := 18446462601966649344
def w301 : Nat := 18446462603016601600
def w302 : Nat := 18446462603027786410
def w303 : Nat := 18446727310452191424
def w304 : Nat := 18446744069430313200
def w305 : Nat := 18446744070762025040
def w306 : Nat := 18446744072648442048
def w307 : Nat := 5242960
def w308 : Nat := 1145324612
def w309 : Nat := 2868554490
def w310 : Nat := 3941264106
def w311 : Nat := 4031836240
def w312 : Nat := 4283498320
def w313 : Nat := 4294901760
def w314 : Nat := 93750546158916
def w315 : Nat := 187647121205930
def w316 : Nat := 281200098869184
def w317 : Nat := 4785074605195264
def w318 : Nat := 9570295248191658
def w319 : Nat := 14636475454062540
def w320 : Nat := 17732923536900096
def w321 : Nat := 22518341734236160
def w322 : Nat := 33496033329676288
def w323 : Nat := 38281180961571020
def w324 : Nat := 45036687510794480
def w325 : Nat := 47851476201636090
def w326 : Nat := 47851480228229370
def w327 : Nat := 54097002891325680
def w328 : Nat := 57646071807790284
def w329 : Nat := 57702146900819916
def w330 : Nat := 67555025213194400
def w331 : Nat := 67607801776582896
def w332 : Nat := 70369817930629290
def w333 : Nat := 71776849222369450
def w334 : Nat := 71777214288363680
def w335 : Nat := 71833070344287180
def w336 : Nat := 72057370716405708
def w337 : Nat := 360293467831665920
def w338 : Nat := 723401731080891130
def w339 : Nat := 723401732153600746
def w340 : Nat := 845281080519625386
def w341 : Nat := 922126094231669964
def w342 : Nat := 1082006320581971716
def w343 : Nat := 1083695196212432650
def w344 : Nat := 1084522862180368332
def w345 : Nat := 1085102579686248204
def w346 : Nat := 1098610080036621324
def w347 : Nat := 1098613327031897856
def w348 : Nat := 1098613378571505420
def w349 : Nat := 1107620934052741120
def w350 : Nat := 1152640029898506240
def w351 : Nat := 1152654100211371212
def w352 : Nat := 1229782865232859392
def w353 : Nat := 2314885534321799408
def w354 : Nat := 3038287259199220266
def w355 : Nat := 3526371285610278912
def w356 : Nat := 3526371491768709168
def w357 : Nat := 3526372316402430192
def w358 : Nat := 3617008641903833650
def w359 : Nat := 3674993373023860480
def w360 : Nat := 3674993375305596672
def w361 : Nat := 3674993578041422640
def w362 : Nat := 3688504170768249600
def w363 : Nat := 3688504376926679856
def w364 : Nat := 3689292520032894976
def w365 : Nat := 3689345297163694080
def w366 : Nat := 3689349471871906764
def w367 : Nat := 3689572896070696704
def w368 : Nat := 3727573117451567104
def w369 : Nat := 3746713415867891712
def w370 : Nat := 3746769490960921344
def w371 : Nat := 3746770585886794410
def w372 : Nat := 4539644918120845056
def w373 : Nat := 4557374594662468620
def w374 : Nat := 4557414125541470208
def w375 : Nat := 4557430618215890688
def w376 : Nat := 4557430887737720832
def w377 : Nat := 4629718078920331280
def w378 : Nat := 4679329005649809648
def w379 : Nat := 4900009854208333056
def w380 : Nat := 5764695485311897680
def w381 : Nat := 5787213827040890880
def w382 : Nat := 5787213828562004650
def w383 : Nat := 6124988953143563600
def w384 : Nat := 6124989296735704400
def w385 : Nat := 6147507294872556800
def w386 : Nat := 6147507294877799760
def w387 : Nat := 6148914689816002730
def w388 : Nat := 6148914691242087850
def w389 : Nat := 6148914694094258090
def w390 : Nat := 6193951373273333760
def w391 : Nat := 6193951374699418880
def w392 : Nat := 6510615556774341290
def w393 : Nat := 6845575887459454720
def w394 : Nat := 6869501625552080640
def w395 : Nat := 6917353101664586410
def w396 : Nat := 8574984534393648896
def w397 : Nat := 8608480566299468322
def w398 : Nat := 9187201948296675328
def w399 : Nat := 9838263504833102916
def w400 : Nat := 11529390970613309440
def w401 : Nat := 11574515959967314160
def w402 : Nat := 11577242446809702570
def w403 : Nat := 11601168184902328490
def w404 : Nat := 11719107999768421026
def w405 : Nat := 12249977904850556160
def w406 : Nat := 12249977906276641280
def w407 : Nat := 12273903644380408490
def w408 : Nat := 12288259233262643882
def w409 : Nat := 12297641735351828480
def w410 : Nat := 12297829381125593690
def w411 : Nat := 12297829382478277370
def w412 : Nat := 12303740356985334442
def w413 : Nat := 12316969972951591662
def w414 : Nat := 12320347721343959040
def w415 : Nat := 12320347724207270570
def w416 : Nat := 12587190073825341102
def w417 : Nat := 12610271375450504960
def w418 : Nat := 12664032742485241518
def w419 : Nat := 13474957005206628864
def w420 : Nat := 13474975696904305408
def w421 : Nat := 13527611148194265770
def w422 : Nat := 13527612317570695168
def w423 : Nat := 13816954247360523950
def w424 : Nat := 13816967424320191146
def w425 : Nat := 13907046108447621312
def w426 : Nat := 14178673876263027908
def w427 : Nat := 14714329587520883916
def w428 : Nat := 14714384786440584960
def w429 : Nat := 14757170078986272768
def w430 : Nat := 14757170080131579904
def w431 : Nat := 14757395258958728260
def w432 : Nat := 14757450457887342336
def w433 : Nat := 14771750628812115182
def w434 : Nat := 14902075604643794638
def w435 : Nat := 15914838024376868060
def w436 : Nat := 15982393049595305420
def w437 : Nat := 15987159432502824140
def w438 : Nat := 16204198715729174752
def w439 : Nat := 16927600440168677376
def w440 : Nat := 17202605911646662382
def w441 : Nat := 17216978796367773438
def w442 : Nat := 17294086455925207120
def w443 : Nat := 17316604793627607040
def w444 : Nat := 17361640656504680496
def w445 : Nat := 17361641477101322320
def w446 : Nat := 17361641477106565280
def w447 : Nat := 17361641478174031936
def w448 : Nat := 17361641481133158560
def w449 : Nat := 17362485699910299840
def w450 : Nat := 17363048877496791280
def w451 : Nat := 17364456269824000170
def w452 : Nat := 17365019232399323388
def w453 : Nat := 17365862574997893120
def w454 : Nat := 17506321826814554866
def w455 : Nat := 17510262536618963712
def w456 : Nat := 17524614461899665408
def w457 : Nat := 17564303464417259760
def w458 : Nat := 17578658482074415296
def w459 : Nat := 17651002172490708212
def w460 : Nat := 17654379923751630080
def w461 : Nat := 17721934948970067440
def w462 : Nat := 17723342345328457200
def w463 : Nat := 17723342345412999930
def w464 : Nat := 18062524867784932090
def w465 : Nat := 18085043209513925290
def w466 : Nat := 18085324684495944442
def w467 : Nat := 18134583561346022314
def w468 : Nat := 18139367536439589546
def w469 : Nat := 18226345803934399728
def w470 : Nat := 18229705894289796332
def w471 : Nat := 18374386239965949678
def w472 : Nat := 18374742559042843392
def w473 : Nat := 18374966859420204880
def w474 : Nat := 18374967065573392176
def w475 : Nat := 18378344610675883788
def w476 : Nat := 18388477658300219136
def w477 : Nat := 18389266008137518080
def w478 : Nat := 18392683290277441536
def w479 : Nat := 18392699782951862016
def w480 : Nat := 18394107449893519172
def w481 : Nat := 18397485196870942720
def w482 : Nat := 18401706982202474240
def w483 : Nat := 18401707385946112000
def w484 : Nat := 18408182006181724160
def w485 : Nat := 18422799643913678506
def w486 : Nat := 18422799935971454702
def w487 : Nat := 18422818331321958400
def w488 : Nat := 18427584718518873770
def w489 : Nat := 18428723812565514922
def w490 : Nat := 18428746172165263104
def w491 : Nat := 18428994593073721584
def w492 : Nat := 18432123923426184972
def w493 : Nat := 18432163454305186560
def w494 : Nat := 18432369939152957132
def w495 : Nat := 18432388630846177160
def w496 : Nat := 18432388837009063932
def w497 : Nat := 18441958926085455786
def w498 : Nat := 18442521678474969024
def w499 : Nat := 18442521884628156320
def w500 : Nat := 18445336333753450410
def w501 : Nat := 18445336677350834170
def w502 : Nat := 18445899429735890892
def w503 : Nat := 18446462598738411520
def w504 : Nat := 18446462599878148096
def w505 : Nat := 18446462809186172976
def w506 : Nat := 18446537661876225092
def w507 : Nat := 18446650248717314730
def w508 : Nat := 18446674533894045888
def w509 : Nat := 18446686903399861248
def w510 : Nat := 18446727516610621680
def w511 : Nat := 18446743803126611904
def w512 : Nat := 18446744000695107566
def w513 : Nat := 18446744069425070240
def w514 : Nat := 18446744070121990698
def w515 : Nat := 18446744070559908932
def w516 : Nat := 18446744071705233544
def w517 : Nat := 18446744072267409930
def w518 : Nat := 18446744073451663520
def w519 : Nat := 18446744073701752712
def w520 : Nat := 18446744073703325600

def s0_T : Nat := 2170205185142300190
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16]
def s0_QM : List Nat := [1,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1 : List (List Nat) := [[w31,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w3,w31,w4],[w1,w31,w4],[w31,w4],[w165,w1,w4],[w42,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [14]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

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
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w1,w438],[w435,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w1,w31,w4],[w165,w1,w4],[w17,w1,w4],[w21,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w1,w4]]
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
def s2_d_2 : List (List Nat) := [[w3,w1,w4]]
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
def s3_d_1 : List (List Nat) := [[w1,w454],[w434,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w1,w31,w4],[w165,w1,w4],[w1,w4,w62],[w189,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 7668058320836127338
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,64]
def s4_QM : List Nat := [1,4,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_1 : List (List Nat) := [[w3,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w3,w28,w1],[w3,w28,w4],[w3,w28],[w163,w3,w1],[w76,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [14]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [274960]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w3,w426],[w404,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w17,w3,w1],[w189,w3,w1],[w3,w28,w1],[w163,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w1,w4]]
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
def s6_d_2 : List (List Nat) := [[w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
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
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w21,w31],[w42,w62]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w3,w31,w4],[w42,w3,w4],[w3,w1,w62],[w21,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [272]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [12816]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 287671815721845758
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s8_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 570277004552308714
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false),(6148914691236517205,4,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(3689348814741910323,3,[0,3,2],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(1,[(0,0,2)]),(0,[(0,1,2)]),(1,[(2,0,1)]),(0,[(0,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,64,128,256,512,1024]
def s9_QM : List Nat := [1,4,16,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 9 9 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,2,0,3,12,13,14,16,10,11,22,40,9,15,17,19],[21,4,31,5,6,7,8,18,20,23,24,25,26,27,28,29],[30,32,33,34,35,36,37,38,39,41]]
def s9_d_3 : List (List Nat) := [[w342,w3,w1,w2],[w173,w4,w2,w20],[w1,w4,w278,w20],[w108,w3,w173,w2],[w232,w108,w3,w1],[w194,w4,w2,w20],[w1,w4,w467,w2],[w108,w3,w207,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 8 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w3,w1,w4,w459,w2],[w3,w1,w4,w2,w480],[w3,w420,w1,w4,w2],[w42,w1,w4,w2,w20],[w1,w4,w62,w2,w20],[w3,w173,w4,w62,w2],[w3,w173,w4,w2],[w358,w3,w4,w62,w2],[w108,w3,w1,w62,w2],[w3,w1,w4,w278,w2],[w3,w1,w4,w2,w501],[w232,w3,w1,w4,w2],[w337,w3,w1,w4,w2],[w123,w1,w4,w2,w20],[w343,w3,w1,w4,w2],[w123,w3,w436,w4,w2],[w123,w194,w3,w4,w2],[w194,w3,w4,w2],[w3,w1,w4,w461,w2],[w3,w416,w1,w4,w2],[w3,w1,w4,w2,w475],[w3,w1,w4,w455,w2],[w163,w108,w3,w1,w2],[w3,w1,w269,w4,w2],[w3,w1,w4,w469,w2],[w3,w413,w1,w4,w2],[w3,w1,w4,w452,w2],[w386,w3,w1,w4,w2],[w3,w207,w4,w2,w137],[w3,w207,w4,w2],[w363,w3,w4,w2,w137],[w108,w3,w1,w2,w137],[w3,w257,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 8) (nx := s9_x_3) (decHints s9_P 50 [4087072816792410912,3553361625190975923,3680006807623176966,1882700657]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 33 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w42,w3,w1,w4,w2],[w3,w1,w4,w62,w2],[w3,w1,w4,w2,w20],[w123,w3,w1,w4,w2],[w163,w3,w1,w4,w2],[w3,w205,w1,w4,w2],[w106,w3,w1,w4,w2],[w3,w1,w4,w2,w137],[w108,w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 33) (nx := s9_x_4) (decHints s9_P 180 [74652657061596673,5909318675155062848,2306248940185659056,2163205959286770491,11533351731491584522,12880888879953083184,1306100795432820773,2527118775480962098,2556955191685857403,2391473799738299153,12686098301843481500,2439846112526576644,3484638230583839502,12860910797922022161,544]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 9 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 9) (nx := s9_x_5) (decHints s9_P 24 [5846808120562659344,4064952889698]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 864141364252511230
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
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
def s10_P : List (List Nat) := [[1,2,0]]
def s10_d_5 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 17 [144201027578364160,123470]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 1079191527864536826
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s11_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [110]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 1080317444951510782
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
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
def s12_d_3 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 3228004288354331852
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,6,7,10,11,13],[0,1,4,5,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,64,128,1024,2048,8192]
def s13_QM : List Nat := [1,2,16,32,256,512,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [158]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 3381691970726276846
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s14_QM : List Nat := [1,16,256,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 4534631067787607790
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s15_QM : List Nat := [1,16,256,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [94]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 4539134736135503614
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s16_QM : List Nat := [1,256,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 15 12 4 16 18764998447377 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [110]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 9845019008500271264
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [32,128,2048,32768]
def s17_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 10374762997921517562
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(2,0,1)]),(1,[(3,0,1)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,32768]
def s18_QM : List Nat := [1,4,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 10 10 31 11 5 32 1162219258676257 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,10,11,14,12,13,15,16,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s18_d_2 : List (List Nat) := [[w83,w4,w280],[w83,w276,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 2 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w3,w1,w4,w280],[w3,w1,w4,w460],[w3,w1,w276,w2],[w3,w1,w178,w2],[w3,w1,w68,w137],[w199,w1,w4,w2],[w197,w1,w4,w2],[w257,w1,w4,w2],[w402,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 2) (nx := s18_x_2) (decHints s18_P 2 [50]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 9 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w17,w3,w1,w4,w2],[w3,w1,w4,w62,w2],[w189,w3,w1,w4,w2],[w21,w3,w1,w4,w2],[w406,w3,w1,w4,w2],[w3,w1,w4,w2,w20],[w29,w3,w1,w4,w2],[w123,w3,w1,w4,w2],[w3,w1,w68,w4,w2],[w3,w1,w4,w2,w137],[w34,w3,w1,w4,w2],[w108,w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 9) (nx := s18_x_3) (decHints s18_P 42 [84215998183050000,7738592704468815931,12178163580697344769,1]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 12 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 12) (nx := s18_x_4) (decHints s18_P 21 [1360254713147293998,11792784429792]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 12304021926451391168
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s6_B s6_L (by decide +kernel)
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
def s19_d_3 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12460524401540771052
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s20_QM : List Nat := [1,2,16,256,512,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 13762647512626151166
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,15],[0,8,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s21_QM : List Nat := [1,256,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 7 13 3 8 78536544841 549755813887 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w3,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [142]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 18013221692636910
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21],[0,4,8,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152]
def s22_QM : List Nat := [1,16,256,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_7 : List (List Nat) := [[w3,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [7166]) s22_cfg (LevelN_nil true s22_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 54042018719989486
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (3689348814741910323,5,[0,2,4,3],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (23925738098196565,4,[4,1,2],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (1229782938247303441,4,[2,4,3],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(71777214294589695,5,[0,4,1,2],false),(3689348814741910323,5,[0,2,4,3],false),(23925738098196565,4,[4,1,2],false),(67555025218437360,4,[0,1,4],false),(1229782938247303441,4,[2,4,3],false),(3472328296227680304,4,[0,3,4],false),(5787213827046133840,4,[1,3,4],false),(217020518514230019,3,[0,4,3],false),(361700864190383365,3,[1,4,3],false)]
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
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(3,0,3)]),(0,[(1,0,3)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(0,[(1,0,3),(3,0,1)]),(0,[(1,0,2),(1,0,3)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,0,2),(3,1,4)]),(0,[(1,0,2),(3,2,3)]),(0,[(1,0,3),(3,0,3)]),(1,[(3,1,3),(1,0,4)]),(7,[(1,0,2)]),(0,[(3,0,3),(2,1,4)]),(0,[(3,0,3),(1,1,4)]),(0,[(3,0,3),(1,2,4)]),(0,[(3,0,3),(3,2,4)]),(0,[(3,2,3),(2,1,2)]),(0,[(1,2,3),(3,2,3)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(3,1,4)]),(6,[(0,0,2)]),(4,[(0,1,2)]),(0,[(1,0,3),(3,0,3),(2,1,5)]),(0,[(2,0,3),(3,0,3),(2,1,5)]),(4,[(0,0,2)]),(6,[(2,0,1)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,23],[0,4,8,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,8388608]
def s23_QM : List Nat := [1,16,256,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 42 42 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[5,6,7,9,4,10,1,28,26,0,89,31,13,22,90,34],[16,18,14,19,12,17,38,42,45,53,88,29,25,103,27,48],[50,51,77,160,191,192,254,3,21,24,54,56,59,63,161,30],[55,58,61,64,65,67,74,164,33,43,46,47,49,52,66,81],[96,102,104,111,125,150,167,185,190,211,11,15,23,35,44,57],[60,62,72,73,79,80,93,94,95,97,98,101,105,112,127,129],[146,149,156,157,165,178,186,400,37,40,69,75,82,84,85,99],[100,107,108,109,110,117,124,126,128,141,142,144,145,151,158,159],[172,174,175,176,179,202,210,215,245,8,39,68,76,78,83,86],[91,92,106,113,114,115,116,123,132,134,135,136,137,139,140,143],[147,148,152,154,155,162,166,168,177,180,182,193,194,196,216,221],[225,232,237,239,240,242,248,249,252,259,262,264,265,266,267,279],[281,20,32,70,87,118,121,122,130,131,133,138,153,163,173,181],[183,184,187,188,189,195,197,198,199,200,201,205,208,213,222,229],[233,234,238,241,243,250,253,255,256,257,258,260,261,263,268,270],[273,274,276,277,278,280,394,36,71,119,120,169,170,171,203,204],[207,209,212,214,217,218,219,220,223,226,228]]
def s23_d_3 : List (List Nat) := [[w1,w2,w489,w0],[w101,w54,w2,w0],[w424,w1,w2,w0],[w193,w179,w2,w0],[w169,w2,w0,w56],[w418,w22,w2,w0],[w188,w3,w22,w0],[w3,w22,w214,w0],[w255,w4,w2,w0],[w21,w2,w30,w56],[w255,w4,w2,w30],[w59,w22,w38,w0],[w11,w59,w22,w0],[w201,w54,w2,w0],[w11,w176,w22,w0],[w11,w169,w31,w0],[w11,w42,w179,w0],[w237,w149,w2,w0],[w224,w2,w0,w56],[w100,w204,w2,w0],[w377,w100,w2,w0],[w100,w32,w2,w0],[w82,w100,w2,w0],[w270,w2,w0,w56],[w4,w2,w282,w56],[w11,w238,w31,w0],[w11,w42,w279,w0],[w440,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 28 = s23_d_3.length := rfl
def s23_d_4_0 : List (List Nat) := [[w3,w22,w2,w0,w10],[w3,w4,w2,w292,w10],[w3,w1,w2,w490,w0],[w11,w3,w1,w22,w0],[w412,w1,w4,w2,w0],[w101,w4,w2,w0,w10],[w101,w32,w1,w2,w0],[w101,w4,w2,w0,w56],[w82,w101,w1,w2,w0],[w101,w1,w68,w2,w0],[w65,w101,w1,w2,w0],[w3,w32,w2,w0,w10],[w3,w1,w2,w478,w0],[w109,w1,w84,w2,w0],[w109,w3,w54,w2,w0],[w423,w4,w2,w0,w10],[w28,w84,w2,w0,w10],[w3,w28,w2,w0,w182],[w11,w28,w1,w84,w0],[w11,w3,w28,w54,w0],[w374,w3,w1,w2,w0],[w3,w4,w2,w294,w10],[w202,w4,w2,w0,w10],[w45,w3,w1,w22,w0],[w3,w22,w2,w30,w10],[w40,w3,w22,w2,w10],[w3,w179,w2,w0,w10],[w169,w3,w2,w0,w10],[w3,w22,w2,w0,w56],[w193,w3,w22,w2,w0],[w3,w22,w2,w0,w182],[w346,w3,w22,w2,w0],[w3,w22,w38,w0,w10],[w11,w3,w22,w0,w10],[w3,w22,w152,w0,w10],[w45,w3,w22,w0,w10],[w98,w3,w2,w30,w10],[w188,w3,w4,w24,w0],[w3,w4,w214,w24,w0],[w186,w3,w4,w2,w0],[w3,w62,w2,w30,w10],[w21,w3,w2,w30,w10],[w3,w4,w2,w30,w56],[w193,w3,w4,w2,w30],[w186,w3,w4,w2,w30],[w186,w3,w4,w2,w10],[w3,w4,w2,w30,w10],[w57,w4,w2,w0,w10],[w3,w91,w2,w0,w10],[w59,w22,w2,w24,w0],[w59,w22,w2,w0],[w59,w4,w38,w24,w0],[w11,w59,w4,w24,w0],[w59,w4,w2,w30,w0],[w41,w59,w4,w2,w0],[w44,w3,w22,w38,w0],[w44,w11,w3,w22,w0],[w44,w57,w4,w2,w0],[w19,w1,w22,w2,w0],[w19,w1,w4,w2,w30],[w40,w19,w1,w4,w2],[w3,w1,w458,w2,w0],[w201,w1,w4,w2,w0],[w11,w3,w1,w22,w30],[w348,w3,w1,w2,w0],[w57,w1,w22,w2,w0],[w3,w51,w22,w2,w0],[w3,w1,w449,w2,w0],[w190,w3,w54,w2,w0],[w11,w3,w22,w54,w0],[w233,w3,w1,w22,w0],[w201,w1,w22,w2,w0],[w3,w267,w22,w2,w0],[w347,w3,w1,w2,w0],[w11,w3,w51,w22,w0],[w11,w3,w147,w22,w0],[w11,w3,w31,w22,w0],[w11,w42,w3,w22,w0],[w11,w3,w1,w179,w0],[w11,w169,w3,w1,w0],[w98,w57,w1,w2,w0],[w3,w1,w102,w38,w0],[w336,w3,w1,w4,w0],[w3,w51,w4,w2,w30],[w11,w176,w4,w24,w0],[w11,w3,w1,w102,w0],[w319,w3,w1,w4,w2],[w57,w1,w4,w2,w30],[w21,w31,w2,w30,w0],[w239,w31,w4,w2,w0],[w142,w31,w4,w2,w30],[w3,w4,w2,w30,w506],[w42,w4,w2,w219,w0],[w42,w4,w2,w30,w119],[w21,w1,w2,w219,w0],[w21,w1,w2,w30,w119],[w3,w437,w4,w2,w30],[w21,w31,w2,w0,w47],[w241,w31,w4,w2,w0],[w45,w3,w1,w102,w0],[w40,w57,w1,w4,w2],[w198,w31,w4,w2,w0],[w198,w1,w62,w2,w0],[w40,w21,w31,w2,w0],[w40,w142,w31,w4,w2],[w40,w42,w4,w2,w119],[w40,w21,w1,w2,w119],[w40,w333,w3,w1,w4],[w57,w51,w4,w2,w0],[w57,w1,w275,w2,w0],[w57,w1,w91,w2,w0],[w57,w149,w4,w2,w0],[w57,w1,w466,w2,w0],[w237,w57,w1,w2,w0],[w3,w51,w91,w2,w0],[w4,w2,w135,w0,w10],[w161,w1,w2,w135,w0],[w4,w2,w135,w0,w56],[w224,w1,w2,w135,w0],[w161,w3,w2,w0,w10],[w4,w2,w488,w0,w10],[w327,w3,w2,w0,w10],[w11,w3,w1,w212,w0],[w11,w355,w3,w1,w0],[w3,w150,w2,w0,w10],[w3,w1,w150,w38,w0],[w11,w3,w1,w150,w0],[w100,w4,w2,w0,w10],[w3,w204,w2,w0,w10],[w116,w100,w4,w2,w0],[w100,w4,w2,w0],[w116,w3,w204,w2,w0],[w19,w103,w2,w0,w10],[w19,w32,w2,w0,w10],[w19,w130,w2,w0,w10],[w82,w19,w2,w0,w10],[w45,w1,w4,w84,w0],[w45,w3,w4,w54,w0],[w45,w3,w1,w52,w0],[w3,w172,w2,w0,w10],[w1,w4,w2,w486,w0],[w3,w1,w102,w152,w0],[w335,w3,w1,w4,w0],[w42,w200,w4,w2,w0],[w21,w200,w1,w2,w0],[w226,w31,w4,w2,w0],[w45,w21,w31,w2,w0],[w45,w31,w4,w20,w0],[w45,w1,w62,w20,w0],[w13,w100,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4_0 : LevelN true s23_T 4 s23_d_4_0 := levelStep_fast (nl := 28) (nx := s23_x_3) (decHints s23_P 68 [1070925201321737147,5476656147418952479,1111382350730936591,3877545127391251442,420454330069479659,15285055976343866717,15118933934001646656,7058204753378890225,758954877]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_1 : List (List Nat) := [[w13,w59,w32,w2,w0],[w59,w32,w2,w0],[w59,w4,w2,w70,w0],[w59,w4,w2,w71,w0],[w58,w59,w4,w2,w0],[w59,w129,w4,w2,w0],[w1,w118,w2,w115,w0],[w3,w118,w2,w71,w0],[w1,w4,w87,w115,w0],[w3,w4,w87,w71,w0],[w58,w3,w4,w87,w0],[w116,w19,w4,w2,w0],[w116,w3,w32,w2,w0],[w44,w19,w32,w2,w0],[w19,w100,w4,w2,w0],[w44,w82,w19,w2,w0],[w19,w4,w151,w2,w0],[w19,w103,w2,w0,w56],[w19,w32,w2,w0,w56],[w19,w4,w2,w71,w0],[w19,w265,w1,w2,w0],[w19,w51,w4,w2,w0],[w19,w1,w91,w2,w0],[w13,w82,w2,w0,w56],[w82,w1,w2,w0,w56],[w261,w4,w2,w0,w56],[w19,w130,w2,w0,w56],[w82,w19,w2,w0,w56],[w82,w4,w2,w0,w56],[w82,w2,w0,w56],[w4,w2,w218,w0,w56],[w187,w4,w2,w0,w56],[w19,w4,w470,w2,w0],[w1,w130,w2,w218,w0],[w187,w1,w130,w2,w0],[w19,w4,w2,w494,w0],[w378,w19,w1,w2,w0],[w19,w433,w4,w2,w0],[w19,w1,w270,w2,w0],[w19,w1,w4,w2,w282],[w1,w4,w468,w2,w0],[w340,w1,w4,w2,w0],[w19,w4,w54,w2,w0],[w162,w19,w1,w2,w0],[w19,w1,w52,w2,w0],[w57,w1,w103,w2,w0],[w3,w1,w457,w2,w0],[w263,w32,w1,w2,w0],[w3,w32,w2,w71,w0],[w57,w32,w1,w2,w0],[w3,w32,w51,w2,w0],[w32,w1,w2,w115,w0],[w3,w1,w2,w491,w0],[w3,w4,w70,w71,w0],[w3,w428,w1,w4,w0],[w256,w1,w4,w2,w0],[w11,w1,w37,w84,w0],[w139,w11,w1,w84,w0],[w11,w3,w37,w54,w0],[w256,w4,w54,w2,w0],[w139,w11,w3,w54,w0],[w421,w1,w4,w2,w0],[w11,w3,w1,w52,w0],[w21,w31,w2,w94,w0],[w240,w31,w4,w2,w0],[w21,w31,w2,w93,w0],[w31,w4,w93,w20,w0],[w31,w4,w2,w291,w0],[w57,w4,w2,w71,w0],[w3,w91,w2,w71,w0],[w140,w3,w1,w52,w0],[w231,w140,w3,w1,w0],[w366,w3,w4,w2,w0],[w58,w254,w4,w2,w0],[w203,w31,w4,w2,w0],[w203,w1,w62,w2,w0],[w58,w21,w31,w2,w0],[w11,w3,w31,w52,w0],[w11,w42,w3,w52,w0],[w11,w3,w1,w279,w0],[w11,w238,w3,w1,w0],[w11,w3,w172,w1,w0],[w231,w11,w3,w1,w0],[w3,w427,w4,w2,w0],[w236,w31,w4,w2,w0],[w21,w51,w31,w2,w0],[w42,w149,w4,w2,w0],[w21,w1,w149,w2,w0],[w57,w147,w4,w2,w0],[w41,w176,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4_1 : LevelN true s23_T 4 s23_d_4_1 := levelStep_fast (nl := 28) (nx := s23_x_3) (decHints s23_P 33 [15190979720490471213,13527506767555646402,18001749304964677455,12467635437163446320,3206959]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4 : List (List Nat) := (s23_d_4_0 ++ s23_d_4_1)
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := (LevelN_append s23_l_4_0 s23_l_4_1)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 240 = s23_d_4.length := by decide +kernel
def s23_d_5_0 : List (List Nat) := [[w3,w4,w2,w153,w0,w10],[w3,w1,w22,w2,w153,w0],[w3,w1,w22,w2,w0],[w65,w3,w1,w2,w153,w0],[w11,w3,w1,w4,w153,w0],[w3,w1,w4,w2,w292,w0],[w3,w1,w4,w2,w0,w511],[w316,w3,w1,w4,w2,w0],[w320,w3,w1,w4,w2,w0],[w233,w3,w1,w4,w2,w0],[w109,w101,w1,w4,w2,w0],[w101,w1,w4,w2,w0],[w109,w3,w4,w2,w0,w10],[w109,w3,w32,w1,w2,w0],[w3,w32,w1,w2,w0],[w3,w1,w4,w2,w479,w0],[w109,w3,w1,w68,w2,w0],[w65,w109,w3,w1,w2,w0],[w373,w3,w4,w2,w0,w10],[w3,w28,w68,w2,w0,w10],[w65,w3,w28,w2,w0,w10],[w185,w3,w28,w2,w0,w10],[w28,w1,w84,w2,w0],[w3,w28,w54,w2,w0],[w3,w28,w1,w2,w0,w157],[w11,w3,w28,w1,w68,w0],[w375,w3,w1,w4,w2,w0],[w3,w425,w1,w4,w2,w0],[w3,w28,w51,w4,w2,w0],[w3,w1,w4,w2,w0,w505],[w3,w1,w4,w2,w294,w0],[w160,w3,w4,w2,w0,w10],[w160,w11,w3,w1,w4,w0],[w202,w1,w4,w2,w0],[w3,w1,w4,w2,w476,w0],[w166,w3,w4,w2,w0,w10],[w3,w1,w4,w2,w474,w0],[w34,w76,w3,w2,w0,w10],[w76,w3,w37,w2,w0,w10],[w76,w3,w213,w2,w0,w10],[w34,w11,w76,w3,w1,w0],[w76,w3,w1,w2,w94,w0],[w76,w3,w51,w4,w2,w0],[w3,w1,w22,w2,w0,w10],[w45,w3,w1,w4,w24,w0],[w3,w1,w4,w2,w30,w10],[w40,w3,w1,w4,w2,w10],[w3,w1,w4,w2,w0,w47],[w41,w3,w1,w4,w2,w0],[w3,w22,w4,w2,w0,w10],[w3,w22,w2,w24,w0,w10],[w3,w22,w2,w0,w10],[w98,w3,w2,w24,w0,w10],[w3,w4,w38,w24,w0,w10],[w11,w3,w4,w24,w0,w10],[w3,w4,w152,w24,w0,w10],[w45,w3,w4,w24,w0,w10],[w3,w4,w2,w30,w24,w10],[w3,w4,w2,w30,w0,w10],[w3,w4,w2,w30,w10],[w40,w3,w4,w2,w24,w10],[w41,w3,w4,w2,w0,w10],[w3,w4,w2,w71,w0,w10],[w59,w4,w2,w24,w0],[w3,w4,w2,w493,w24,w0],[w44,w3,w22,w2,w24,w0],[w44,w3,w22,w2,w0],[w44,w3,w4,w38,w24,w0],[w44,w11,w3,w4,w24,w0],[w44,w3,w4,w2,w30,w0],[w44,w41,w3,w4,w2,w0],[w19,w1,w4,w2,w24,w0],[w3,w32,w1,w2,w24,w0],[w3,w1,w4,w70,w24,w0],[w13,w3,w1,w22,w2,w0],[w13,w3,w1,w4,w2,w30],[w40,w13,w3,w1,w4,w2],[w3,w1,w4,w2,w0,w303],[w190,w3,w1,w4,w2,w0],[w11,w3,w1,w22,w4,w0],[w3,w22,w54,w2,w24,w0],[w3,w1,w22,w38,w24,w0],[w11,w3,w1,w22,w24,w0],[w3,w1,w22,w2,w30,w0],[w3,w1,w22,w2,w0,w47],[w40,w3,w1,w22,w2,w0],[w41,w3,w1,w22,w2,w0],[w3,w22,w54,w2,w0],[w3,w1,w22,w2,w0,w303],[w190,w3,w1,w22,w2,w0],[w3,w1,w22,w38,w0],[w3,w1,w22,w2,w0,w33],[w11,w3,w1,w22,w2,w0],[w11,w3,w1,w22,w0],[w11,w98,w3,w1,w24,w0],[w98,w3,w1,w2,w30,w0],[w98,w3,w1,w2,w0,w47],[w40,w98,w3,w1,w2,w0],[w41,w98,w3,w1,w2,w0],[w3,w4,w151,w2,w24,w0],[w3,w1,w4,w2,w502,w0],[w344,w3,w1,w4,w2,w0],[w3,w175,w4,w2,w24,w0],[w3,w1,w4,w93,w24,w0],[w3,w1,w4,w2,w496,w0],[w3,w1,w4,w2,w492,w0],[w329,w3,w1,w4,w24,w0],[w3,w1,w4,w38,w0,w47],[w40,w3,w1,w4,w38,w0],[w58,w3,w4,w2,w24,w0],[w3,w1,w52,w2,w24,w0],[w3,w1,w4,w2,w30,w33],[w40,w3,w1,w4,w2,w33],[w3,w51,w4,w2,w24,w0],[w11,w3,w1,w4,w2,w30],[w40,w11,w3,w1,w4,w2],[w11,w3,w51,w4,w24,w0],[w11,w3,w147,w4,w24,w0],[w11,w3,w1,w4,w0,w47],[w11,w3,w1,w4,w87,w0],[w11,w3,w1,w4,w30,w24],[w40,w11,w3,w1,w4,w24],[w40,w11,w3,w1,w4,w0],[w40,w3,w1,w4,w2,w0],[w3,w1,w4,w2,w30,w47],[w41,w3,w1,w4,w2,w30],[w3,w31,w4,w2,w30,w0],[w42,w3,w4,w2,w30,w0],[w3,w1,w62,w2,w30,w0],[w21,w3,w1,w2,w30,w0],[w3,w1,w4,w2,w219,w0],[w239,w3,w1,w4,w2,w0],[w3,w1,w4,w2,w30,w119],[w142,w3,w1,w4,w2,w30],[w3,w4,w2,w30,w71,w0],[w3,w1,w102,w2,w24,w0],[w40,w3,w1,w4,w2,w47],[w3,w31,w4,w2,w0,w47],[w42,w3,w4,w2,w0,w47],[w3,w1,w62,w2,w0,w47],[w21,w3,w1,w2,w0,w47],[w3,w1,w4,w2,w0,w512],[w241,w3,w1,w4,w2,w0],[w58,w3,w1,w4,w2,w0],[w58,w3,w4,w2,w0,w47],[w3,w1,w102,w2,w0,w47],[w3,w1,w102,w2,w0],[w345,w3,w1,w2,w0,w47],[w45,w3,w1,w4,w2,w0],[w45,w3,w1,w4,w0,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelN true s23_T 5 s23_d_5_0 := levelStep_fast (nl := 240) (nx := s23_x_4) (decHints s23_P 427 [12691900228195904971,15060897869048520450,1229285340245733407,2375796966940546504,2681100509368987663,2373974650889093159,16999713977999770096,246912228928999426,3589599929360864543,9068932366367586256,6007153203344494624,11313607554322217171,15208377769668053456,2295701732215250698,2484885216007389687,4585219810350227403,17586316795772147184,10323925173328371475,2170648138500202425,2283871546309039602,17438032246543995388,14636171985682849739,2236916764130622655,2301885600462004730,4554334740103035661,13066051790421634949,17309038777899877068,17438271055465742704,12466572723504738352,16155878079166633535,8212330427981578033,10660185199732731648,2165439578851372335,15827323488111042493,12173241061534082879,283868594465144511,6856799864858816287,3544579404327799031,17294420820462268640,882624096816926579,4547297599382559295,6911052418974171901,17722198894462517069,17300280030916449264,17725762430836825909,1134167206161281391,370180359772598030,247419872629220595,230524016794133488,3647]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_1 : List (List Nat) := [[w3,w1,w4,w2,w30,w0],[w40,w41,w3,w1,w4,w2],[w3,w198,w1,w4,w2,w0],[w314,w3,w1,w4,w2,w0],[w40,w3,w1,w4,w87,w0],[w40,w3,w31,w4,w2,w0],[w40,w42,w3,w4,w2,w0],[w40,w3,w1,w62,w2,w0],[w40,w21,w3,w1,w2,w0],[w40,w3,w1,w4,w2,w119],[w40,w142,w3,w1,w4,w2],[w57,w1,w4,w2,w24,w0],[w3,w1,w91,w2,w24,w0],[w41,w57,w1,w4,w2,w0],[w3,w57,w1,w4,w2,w0],[w57,w1,w4,w2,w0],[w317,w3,w1,w4,w2,w0],[w41,w408,w1,w4,w2,w0],[w41,w3,w51,w4,w2,w0],[w3,w1,w51,w4,w2,w0],[w41,w3,w1,w275,w2,w0],[w41,w3,w1,w91,w2,w0],[w3,w1,w91,w2,w0],[w41,w3,w1,w4,w70,w0],[w3,w1,w4,w2,w70,w0],[w41,w3,w31,w4,w2,w0],[w41,w42,w3,w4,w2,w0],[w41,w3,w1,w62,w2,w0],[w41,w21,w3,w1,w2,w0],[w3,w1,w4,w2,w221,w33],[w11,w3,w1,w4,w2,w221],[w1,w4,w2,w132,w135,w0],[w1,w4,w2,w135,w0],[w3,w4,w2,w132,w0,w10],[w161,w3,w1,w2,w132,w0],[w161,w3,w1,w2,w0],[w3,w1,w4,w2,w132,w33],[w11,w3,w1,w4,w2,w132],[w3,w4,w2,w477,w0,w10],[w106,w58,w3,w4,w2,w0],[w106,w3,w51,w4,w2,w0],[w3,w1,w4,w2,w156,w10],[w13,w3,w1,w4,w2,w156],[w3,w1,w212,w2,w0,w156],[w3,w1,w212,w2,w0],[w11,w3,w1,w4,w0,w156],[w3,w1,w208,w4,w2,w10],[w13,w3,w1,w208,w4,w2],[w45,w88,w3,w1,w4,w0],[w88,w19,w1,w4,w2,w0],[w88,w3,w32,w1,w2,w0],[w88,w3,w1,w4,w70,w0],[w11,w370,w3,w1,w4,w0],[w3,w4,w2,w154,w0,w10],[w3,w1,w150,w2,w154,w0],[w3,w1,w150,w2,w0],[w3,w1,w4,w38,w154,w0],[w11,w3,w1,w4,w154,w0],[w116,w3,w4,w2,w0,w10],[w116,w3,w4,w2,w0],[w3,w12,w4,w38,w2,w10],[w75,w3,w12,w4,w2,w10],[w12,w1,w4,w2,w115,w0],[w3,w12,w4,w2,w71,w0],[w367,w3,w1,w4,w2,w0],[w3,w1,w432,w4,w2,w0],[w3,w12,w51,w4,w2,w0],[w19,w1,w4,w2,w0,w10],[w3,w32,w1,w2,w0,w10],[w13,w19,w4,w2,w0,w10],[w19,w4,w2,w0,w10],[w13,w3,w103,w2,w0,w10],[w13,w3,w32,w2,w0,w10],[w3,w32,w4,w2,w0,w10],[w3,w32,w2,w0,w10],[w3,w4,w2,w70,w0,w10],[w1,w4,w84,w2,w0,w10],[w3,w4,w54,w2,w0,w10],[w3,w1,w4,w2,w0,w182],[w351,w3,w1,w4,w2,w0],[w45,w3,w1,w68,w4,w0],[w34,w45,w3,w1,w4,w0],[w3,w175,w4,w2,w0,w10],[w3,w1,w4,w2,w498,w0],[w1,w4,w2,w115,w0,w10],[w162,w3,w1,w2,w0,w10],[w188,w3,w1,w4,w2,w0],[w58,w3,w4,w2,w0,w10],[w3,w1,w52,w2,w0,w10],[w45,w3,w1,w4,w0,w33],[w3,w129,w4,w2,w0,w10],[w75,w45,w3,w1,w4,w0],[w3,w1,w4,w214,w2,w0],[w1,w4,w2,w485,w0,w10],[w331,w3,w1,w2,w0,w10],[w3,w1,w4,w152,w0,w47],[w3,w1,w102,w2,w0,w10],[w223,w45,w3,w1,w4,w0],[w3,w200,w1,w4,w2,w0],[w226,w3,w1,w4,w2,w0],[w45,w3,w31,w4,w2,w0],[w45,w42,w3,w4,w2,w0],[w45,w3,w1,w62,w2,w0],[w45,w21,w3,w1,w2,w0],[w45,w3,w1,w4,w20,w0],[w45,w123,w3,w1,w4,w0],[w13,w59,w4,w2,w0],[w59,w1,w4,w38,w2,w0],[w59,w1,w4,w2,w0,w33],[w75,w59,w1,w4,w2,w0],[w11,w59,w1,w4,w2,w0],[w3,w1,w118,w38,w2,w0],[w3,w1,w118,w2,w0,w33],[w75,w3,w1,w118,w2,w0],[w11,w3,w1,w118,w2,w0],[w3,w1,w4,w38,w87,w0],[w3,w1,w4,w87,w0,w33],[w75,w3,w1,w4,w87,w0],[w3,w1,w4,w87,w0,w47],[w13,w116,w3,w4,w2,w0],[w44,w13,w19,w4,w2,w0],[w44,w19,w4,w2,w0],[w44,w13,w3,w32,w2,w0],[w44,w3,w32,w2,w0],[w44,w3,w4,w2,w70,w0],[w44,w1,w4,w2,w115,w0],[w44,w3,w4,w2,w71,w0],[w44,w58,w3,w4,w2,w0],[w44,w3,w129,w4,w2,w0],[w166,w19,w1,w4,w2,w0],[w13,w19,w1,w103,w2,w0],[w19,w1,w103,w2,w0],[w13,w19,w32,w1,w2,w0],[w19,w32,w1,w4,w2,w0],[w19,w32,w1,w2,w0],[w167,w19,w1,w4,w2,w0],[w19,w1,w4,w2,w70,w0],[w41,w19,w1,w4,w2,w0],[w19,w174,w1,w4,w2,w0],[w13,w19,w4,w2,w0,w56],[w13,w19,w1,w130,w2,w0],[w13,w82,w19,w1,w2,w0],[w19,w1,w4,w2,w0,w56],[w19,w4,w2,w0,w56],[w261,w19,w1,w4,w2,w0],[w19,w1,w130,w2,w0],[w82,w19,w1,w4,w2,w0],[w82,w19,w1,w2,w0],[w419,w19,w1,w4,w2,w0],[w19,w1,w4,w2,w218,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelN true s23_T 5 s23_d_5_1 := levelStep_fast (nl := 240) (nx := s23_x_4) (decHints s23_P 425 [1175236089868451760,17685377553666217071,17685378928055738628,3443272666959982438,8571000593496208372,17343818668787676207,12732521345668706182,17460333671659212624,12921760210530792420,12907610150269923379,17307627009312772112,9435398497084096898,6003017092498506689,18045645684284281405,15045685586689056809,3698107286061395724,796886925103511282,6120722785645689967,1445378382269903377,2078121296655246578,12879016137486299361,4375861665910104555,5738412771395301600,16640810651885812489,141576686387848944,17698981564246067743,17400214817842044899,3445530858876346233,17410020030042119963,17401636224034279764,12822216470795772240,5832473362725073202,17294704213981002783,17303855557441614313,14959916664816083876,5758993352422050243,12415568543169138197,5629640224238006447,16860525933746933691,18013728926931941104,16497530658756700144,9279332189282791855,13040040021682054391,9005194779288368375,5723213313500261108,8021130310136385307,18072836389500732669,2079805062090903484,12464221528198607585,17566378225708271372,16665556676064110796,17875878595906072400,1475588092]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_2 : List (List Nat) := [[w187,w19,w1,w4,w2,w0],[w379,w19,w1,w4,w2,w0],[w19,w1,w68,w4,w2,w0],[w34,w19,w1,w4,w2,w0],[w19,w1,w37,w4,w2,w0],[w65,w19,w1,w4,w2,w0],[w19,w1,w4,w38,w2,w0],[w19,w1,w4,w2,w0,w33],[w75,w19,w1,w4,w2,w0],[w11,w19,w1,w4,w2,w0],[w13,w202,w1,w4,w2,w0],[w13,w3,w4,w151,w2,w0],[w3,w1,w103,w2,w70,w0],[w41,w3,w1,w103,w2,w0],[w167,w3,w32,w1,w2,w0],[w3,w32,w1,w2,w70,w0],[w41,w3,w32,w1,w2,w0],[w3,w32,w174,w1,w2,w0],[w3,w1,w4,w2,w293,w0],[w3,w32,w1,w2,w293,w0],[w372,w3,w32,w1,w2,w0],[w3,w32,w1,w38,w2,w0],[w3,w32,w1,w2,w0,w33],[w75,w3,w32,w1,w2,w0],[w11,w3,w32,w1,w2,w0],[w13,w263,w1,w4,w2,w0],[w13,w3,w4,w2,w71,w0],[w13,w3,w265,w1,w2,w0],[w167,w3,w1,w4,w70,w0],[w3,w1,w4,w38,w70,w0],[w11,w3,w1,w4,w70,w0],[w13,w57,w1,w4,w2,w0],[w13,w3,w51,w4,w2,w0],[w13,w3,w1,w91,w2,w0],[w41,w3,w174,w1,w4,w0],[w3,w1,w4,w456,w2,w0],[w234,w3,w1,w4,w2,w0],[w13,w1,w4,w84,w2,w0],[w13,w3,w4,w54,w2,w0],[w13,w1,w4,w2,w115,w0],[w162,w13,w3,w1,w2,w0],[w13,w3,w1,w52,w2,w0],[w1,w37,w84,w2,w0],[w11,w1,w4,w84,w0],[w11,w3,w1,w4,w54,w0],[w3,w37,w54,w2,w0],[w3,w4,w54,w2,w0,w182],[w234,w3,w4,w54,w2,w0],[w11,w3,w4,w54,w0],[w365,w3,w1,w4,w2,w0],[w3,w1,w37,w2,w0,w157],[w3,w1,w52,w2,w0,w157],[w3,w1,w52,w2,w0],[w11,w3,w1,w4,w0,w157],[w3,w1,w267,w4,w2,w0],[w11,w3,w1,w68,w37,w0],[w11,w3,w1,w4,w453,w0],[w139,w11,w3,w1,w68,w0],[w184,w11,w3,w1,w4,w0],[w65,w34,w11,w3,w1,w0],[w34,w11,w3,w1,w211,w0],[w3,w31,w4,w151,w2,w0],[w3,w1,w4,w471,w2,w0],[w65,w3,w1,w2,w94,w0],[w3,w31,w4,w2,w94,w0],[w42,w3,w4,w2,w94,w0],[w21,w3,w1,w2,w94,w0],[w3,w1,w4,w2,w500,w0],[w240,w3,w1,w4,w2,w0],[w362,w3,w1,w4,w2,w0],[w3,w1,w52,w2,w94,w0],[w11,w3,w1,w4,w94,w0],[w3,w175,w31,w4,w2,w0],[w3,w1,w441,w4,w2,w0],[w3,w31,w4,w2,w93,w0],[w42,w3,w4,w2,w93,w0],[w21,w3,w1,w2,w93,w0],[w3,w1,w4,w93,w20,w0],[w3,w1,w4,w2,w291,w0],[w384,w3,w1,w4,w2,w0],[w361,w3,w1,w4,w2,w0],[w3,w1,w4,w93,w0,w33],[w41,w3,w4,w2,w71,w0],[w58,w3,w1,w4,w38,w0],[w3,w1,w52,w38,w0,w33],[w3,w1,w52,w38,w0],[w140,w3,w1,w4,w0,w33],[w140,w3,w1,w4,w0],[w3,w266,w4,w2,w0,w47],[w3,w1,w52,w2,w0,w47],[w164,w3,w1,w2,w0,w47],[w3,w1,w102,w2,w0,w33],[w254,w1,w4,w2,w0,w33],[w3,w1,w444,w2,w0,w33],[w222,w58,w3,w4,w2,w0],[w58,w3,w1,w52,w2,w0],[w164,w58,w3,w1,w2,w0],[w11,w58,w3,w1,w4,w0],[w3,w203,w1,w4,w2,w0],[w352,w3,w1,w4,w2,w0],[w58,w3,w31,w4,w2,w0],[w58,w42,w3,w4,w2,w0],[w58,w3,w1,w62,w2,w0],[w58,w21,w3,w1,w2,w0],[w11,w3,w1,w52,w4,w0],[w11,w3,w1,w52,w0,w33],[w11,w3,w1,w52,w2,w0],[w11,w3,w1,w52,w0],[w11,w164,w3,w1,w0,w33],[w3,w172,w1,w129,w2,w0],[w3,w172,w1,w2,w0],[w11,w3,w1,w129,w4,w0],[w11,w140,w3,w1,w4,w0],[w230,w3,w51,w4,w2,w0],[w3,w51,w31,w4,w2,w0],[w42,w3,w51,w4,w2,w0],[w3,w1,w149,w4,w2,w0],[w236,w3,w1,w4,w2,w0],[w3,w1,w51,w62,w2,w0],[w21,w3,w1,w51,w2,w0],[w11,w57,w1,w4,w2,w0],[w11,w3,w1,w91,w2,w0],[w41,w3,w147,w4,w2,w0],[w11,w1,w176,w4,w2,w0],[w11,w356,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_2 : LevelN true s23_T 5 s23_d_5_2 := levelStep_fast (nl := 240) (nx := s23_x_4) (decHints s23_P 315 [9083181478459217071,1634625204513471951,16203812787413127599,9858627158993145339,9185919129595615987,12101269709936635736,3645648844730243827,351553995297433586,15344331815067646335,17834150143074955487,267274760399007626,17356591585536445938,3478660479506722839,17635548523881148160,3315585357546114573,306334869666397055,1023783705141884916,17964577675358696160,1027349408116948749,14042254076753676303,12661865680686240603,846914209408150474,6750645904399864595,1385913356962803507,16929567559616492341,17312046991109328815,17294365933870862107,13767363032098156514,17573634189050882,10306751639449441071,17377404389099021553,134859515283869499,13835372511344151549,6624852909369931019,17852008415403701695,8930999773551128971,8285145162465212607,10310304371440593907,50165]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5 : List (List Nat) := (s23_d_5_0 ++ (s23_d_5_1 ++ s23_d_5_2))
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := (LevelN_append s23_l_5_0 (LevelN_append s23_l_5_1 s23_l_5_2))
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 425 = s23_d_5.length := by decide +kernel
def s23_d_6_0 : List (List Nat) := [[w3,w1,w4,w2,w153,w0],[w3,w1,w4,w2,w0,w508],[w109,w3,w1,w4,w2,w0],[w3,w28,w4,w2,w0,w10],[w3,w28,w1,w68,w2,w0],[w65,w3,w28,w1,w2,w0],[w3,w28,w1,w4,w2,w0,w33],[w11,w3,w28,w1,w4,w2,w0],[w160,w3,w1,w4,w2,w0],[w166,w3,w1,w4,w2,w0],[w185,w3,w1,w4,w2,w0],[w76,w3,w4,w2,w0,w10],[w34,w76,w3,w1,w2,w0],[w76,w3,w1,w37,w2,w0],[w76,w3,w1,w4,w2,w0,w33],[w11,w76,w3,w1,w4,w2,w0],[w1,w269,w4,w2,w0],[w357,w3,w1,w2,w0],[w3,w1,w4,w2,w0,w509],[w369,w3,w1,w4,w2,w0],[w3,w1,w4,w2,w24,w0,w10],[w3,w4,w2,w24,w0,w10],[w44,w3,w4,w2,w24,w0],[w13,w3,w1,w4,w2,w24,w0],[w3,w1,w22,w4,w2,w24,w0],[w3,w1,w22,w4,w2,w0],[w3,w1,w22,w2,w24,w0],[w3,w1,w22,w2,w0],[w160,w3,w1,w4,w2,w24,w0],[w98,w3,w1,w2,w24,w0],[w3,w1,w37,w4,w2,w24,w0],[w65,w3,w1,w4,w2,w24,w0],[w3,w1,w4,w38,w24,w0],[w3,w1,w4,w2,w24,w0,w33],[w11,w3,w1,w4,w2,w24,w0],[w11,w3,w1,w4,w24,w0],[w3,w1,w4,w2,w30,w24,w0],[w3,w1,w4,w2,w30,w0],[w3,w1,w4,w2,w24,w0,w47],[w3,w1,w4,w2,w0,w47],[w40,w3,w1,w4,w2,w24,w0],[w40,w3,w1,w4,w2,w0],[w41,w3,w1,w4,w2,w24,w0],[w41,w3,w1,w4,w2,w0],[w3,w1,w4,w2,w0,w221],[w3,w1,w4,w2,w132,w0],[w106,w3,w4,w2,w0,w10],[w106,w3,w1,w4,w2,w0,w33],[w106,w11,w3,w1,w4,w2,w0],[w3,w1,w4,w2,w0,w156],[w3,w1,w208,w4,w2,w0],[w88,w3,w1,w4,w2,w0,w10],[w88,w13,w3,w1,w4,w2,w0],[w11,w88,w3,w1,w4,w0],[w3,w1,w4,w2,w154,w0],[w3,w12,w4,w2,w0,w10],[w3,w12,w1,w4,w38,w2,w0],[w3,w12,w1,w4,w2,w0,w33],[w75,w3,w12,w1,w4,w2,w0],[w11,w3,w12,w1,w4,w2,w0],[w13,w3,w1,w4,w2,w0,w10],[w13,w3,w4,w2,w0,w10],[w3,w1,w68,w4,w2,w0,w10],[w34,w3,w1,w4,w2,w0,w10],[w3,w1,w37,w4,w2,w0,w10],[w65,w3,w1,w4,w2,w0,w10],[w3,w1,w213,w4,w2,w0,w10],[w3,w1,w213,w4,w2,w0],[w185,w3,w1,w4,w2,w0,w10],[w3,w1,w4,w38,w2,w0,w10],[w3,w1,w4,w2,w0,w10,w33],[w75,w3,w1,w4,w2,w0,w10],[w11,w3,w1,w4,w2,w0,w10],[w3,w1,w4,w152,w2,w0,w10],[w3,w1,w4,w2,w0,w10,w47],[w223,w3,w1,w4,w2,w0,w10],[w45,w3,w1,w4,w2,w0,w10],[w45,w3,w1,w4,w2,w0],[w59,w1,w4,w2,w0],[w3,w1,w118,w2,w0],[w3,w1,w4,w2,w87,w0],[w3,w1,w4,w87,w0],[w3,w1,w4,w472,w0],[w44,w13,w3,w4,w2,w0],[w44,w3,w1,w4,w38,w2,w0],[w44,w3,w1,w4,w2,w0,w33],[w44,w75,w3,w1,w4,w2,w0],[w44,w11,w3,w1,w4,w2,w0],[w13,w19,w1,w4,w2,w0],[w19,w1,w4,w2,w0],[w166,w13,w3,w1,w4,w2,w0],[w13,w3,w1,w103,w2,w0],[w13,w3,w32,w1,w4,w2,w0],[w13,w3,w32,w1,w2,w0],[w3,w32,w1,w4,w2,w0],[w3,w32,w1,w2,w0],[w167,w13,w3,w1,w4,w2,w0],[w13,w3,w1,w4,w2,w70,w0],[w3,w1,w4,w2,w70,w0],[w41,w13,w3,w1,w4,w2,w0],[w13,w3,w174,w1,w4,w2,w0],[w13,w3,w1,w68,w4,w2,w0],[w34,w13,w3,w1,w4,w2,w0],[w13,w3,w1,w37,w4,w2,w0],[w65,w13,w3,w1,w4,w2,w0],[w13,w3,w1,w4,w38,w2,w0],[w13,w3,w1,w4,w2,w0,w33],[w75,w13,w3,w1,w4,w2,w0],[w11,w13,w3,w1,w4,w2,w0],[w1,w4,w84,w2,w0],[w3,w1,w4,w54,w2,w0],[w3,w4,w54,w2,w0],[w341,w3,w4,w2,w0],[w3,w1,w4,w2,w0,w157],[w350,w3,w1,w4,w2,w0],[w3,w1,w68,w37,w2,w0],[w11,w3,w1,w68,w4,w0],[w139,w3,w1,w4,w2,w0],[w184,w3,w1,w4,w2,w0],[w65,w34,w3,w1,w2,w0],[w34,w11,w3,w1,w4,w0],[w3,w1,w4,w151,w2,w0],[w65,w3,w1,w37,w2,w0],[w3,w1,w37,w4,w2,w94,w0],[w3,w1,w4,w2,w94,w0],[w3,w1,w37,w4,w2,w0,w33],[w11,w3,w1,w37,w4,w2,w0],[w3,w1,w175,w4,w2,w0],[w65,w3,w1,w4,w2,w93,w0],[w3,w1,w4,w2,w93,w0],[w65,w3,w1,w4,w2,w0,w33],[w65,w11,w3,w1,w4,w2,w0],[w1,w4,w2,w115,w0],[w3,w1,w4,w2,w71,w0],[w3,w4,w2,w71,w0],[w328,w3,w4,w2,w0],[w162,w3,w1,w2,w0],[w3,w1,w4,w38,w0,w33],[w3,w266,w1,w4,w2,w0,w33],[w3,w1,w4,w2,w0,w33,w47],[w222,w3,w1,w4,w2,w0,w33],[w58,w3,w1,w4,w2,w0,w33],[w58,w3,w1,w4,w2,w0],[w3,w1,w52,w4,w2,w0,w33],[w3,w1,w52,w4,w2,w0],[w3,w1,w52,w2,w0,w33],[w3,w1,w52,w2,w0],[w184,w3,w1,w4,w2,w0,w33],[w164,w3,w1,w2,w0,w33],[w11,w3,w1,w4,w2,w0,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_0 : LevelN true s23_T 6 s23_d_6_0 := levelStep_fast (nl := 425) (nx := s23_x_5) (decHints s23_P 2490 [18361985044658063585,13839558361167880241,9022780882030836,16279125133930971212,59212000264069058,2797051782613025823,17436831421466483998,1225772972332186961,3598413350591341861,14990741699830874624,15146549821228122151,10455384932364832,17387292473248834267,110603572385743621,2234629923080572883,216831523758747683,3676051314837717488,2450826742976422673,158243040924545573,3678916575921975903,1020003876647374626,10516483923763134588,1013328745363089951,1009686132008424192,2395636352643440642,2676019987303501827,14459858327777589,221308816262898467,17980356079909840,2161815650501648798,6775632095766185441,17608795490152876001,6193555337302309784,1225192370072581727,4607728746966875423,8138053321516602356,1153168976090573824,17446414723224502318,17960218910391746403,17969096163058659200,18032179120099164325,3680868406088700072,17450887805413626624,13780662122964857429,2174034586118594063,1009371519449256629,4595345217818981983,3111212405795819771,12694298434869077291,16159745743352713298,8354935917019931313,16785998774377712479,12751377604205860336,17488235878964801570,2237728264377463313,8001191672160460844,8016195337641211634,3832334674416693300,136234164746913135,16178052596031819792,17007403148955862512,8002772451696113199,17559994023045753863,3386959739068486038,15618787313120805623,17658365666182299923,503241385516437395,17599804342145698415,13184621778158317456,1355333833465461519,17300383788569662799,3410343735560441988,17366161845253013744,14119434899550580505,11744102799482744991,17435391975023529787,8787564093590073689,17926067085163825311,12394189448977292496,18027673954611820047,220677595591078151,11741061184984969264,18014011318123608570,3424699511828625999,6867128062916230360,17368126530743254954,7850248439429390090,17357010350779354897,14631975271155954474,17495587062996245754,12630327700451352866,1008189894722259459,1249734471276028174,2451049874577293826,3320472326233929712,16243936236185705490,17411475761425096193,12813005937171099959,306640550247464643,1879882699582477332,16198900285158919183,4613795985552930805,12626719030372471828,15861116037457020919,9151843241882744239,12648349310963683081,356029603256987672,4645445486797651985,8002318320613069828,18122222125883846879,2111947300036193479,18266528680399278529,828382695003001274,12620171318797474991,14407572596918958846,13960910427146807280,644788236435912689,2030581113120420239,9015364086686224670,2157228551339789296,218740154708390145,1639081746861135295,292588909871698433,1018131490221925682,2522314872199180323,17400767885330530098,11238943072241971568,6408669270799091247,12614759689605808545,18163544152687632139,17397671240984988752,17374321182108414689,14920952369555392752,16071758250313191353,2440842085988569377,1085704089370746641,17298619309643469758,16096460956848046621,5042098501662406433,16093883469114767743,16218290267860376337,16118978958218894837,18311110380121619489,17307861073939259918,16285858556624704285,4836288970387161602,18307294087764849119,17740205817828073998,11386473150429609255,2157536417842142705,2157649861120680354,3593637421350261139,2440702586517659131,2160621574768422987,17429807907320229939,224599766214849155,17518423114839765471,17315533383997255971,1171462591497573149,15146132233890167231,17419657385288593667,9386028375912447975,6061269237270528479,17888824884704199135,12978794796228252701,2013623733662637851,4746763349528878577,5899575126002438591,5899492439614414721,8439172108261858804,1756144101509634843,10600895145328973999,16107495562773913371,18181558960138455633,17362816916529337629,4746555508216890909,874857205704326225,8246702185526804959,874264996553825776,6143436704569232418,16101566995167910128,860344768240514625,2158739207975989903,644611172303232870,3612772219834539506,73049482109063713,3617008641480188432,6293540197962708274,4134831339602401111,17480144010795966943,8877121680045765287,18258120406336233951,8205311551309866525,5134630825143426848,4746515220372266480,6205382363757212888,5553471400833085919,18162764519831893201,14191880571989385016,17298327573686874591,8583282989535942429,7052403969726741055,16106875561814924787,2157354092468193857,16111379109783920519,8205307221982055025,16082434885322736412,1252527568906771025,343713876173725170,248224717264871903,2157805252724486623,12665843919952666599,5643537939544088062,7430358916234878448,2161272481673190897,307164180602748999,4746995346511229726,16149422142308349408,3549170913630494194,16081511902385052930,13757158519934065,16071783423701626897,2162907477730787969,252728855157998052,16165703793170576222,4944390471178264050,17387255781837062464,17357022626062563357,829189332710430749,16073703380765237054,4630964862407539841,3819061408689246688,13543170840954265347,16086298219832537824,16210739779243736449,16087104263153520194,1011849792665354881,1391908611278209503,3472333646998999857,13763865987672781024,2165157210845405243,3521853589129585491,3390649295479984352,877953488451596300,544787052165717790,2157666083471820687,1018680557461250617,81382972508529651,1153171437628964671,241256980852986336,10511123560810487280,2157656458168704502,17577890128349491609,13819609860552596977,10511123377763069451,17354935569603571213,17950768872086820893,7778284943350837809,72993210269528626,11664094543437050384,11664087867983535600,5717915599068066051,3810161961590780161,3316797630503690719,16147970856552697347,16128267640454790725,1442810691690827121,3593715258243286036,1273410467893026302,3449896135966253067,11664291277751420144,16445703614373101080,10084436984083645488,4612816599326858739,17357042417360896030,17356043982078978589,16123150607327414813,16119225987499237025,10088540211808960417,16070016777970972047,2157686562981016497,2158545695755281227,2157641065110298459,3459797157533573003,18064464840190112977,5754225920049134365,16137274826015247858,12816966365120166305,3680306212069774174,12816963271665922816,11664099513170257086,766138731667251007,18424752793685307871,3797472045877435421,6103790689730122933,4233155189395284811,16082420866550297055,16070175674271140225,549966143203176641,17632911964231626800,7718591465943875105,16153318880840642784,8053857776]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_1 : List (List Nat) := [[w11,w3,w1,w4,w0,w33],[w3,w1,w129,w4,w2,w0],[w75,w11,w3,w1,w4,w0],[w230,w11,w3,w1,w4,w2,w0],[w11,w3,w1,w51,w4,w2,w0],[w3,w1,w51,w4,w2,w0],[w41,w11,w3,w1,w4,w2,w0],[w11,w3,w147,w1,w4,w2,w0],[w139,w11,w3,w1,w4,w2,w0],[w11,w3,w1,w211,w4,w2,w0],[w3,w1,w211,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_1 : LevelN true s23_T 6 s23_d_6_1 := levelStep_fast (nl := 425) (nx := s23_x_5) (decHints s23_P 140 [16103497846869578464,14047221880480202417,289378353264378335,13969889095922605886,1814846668751888131,11664160435755294192,4615575954672971853,8943573470838567940,631435351478246897,12402334601668248031,15861111372281290225,9193802044018478859,18015243168250854134,17315990781077553360,18108819020888144925,2157454977722682653,310471103310922781,220537702348329439,222105001980314352,62535532483347]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6 : List (List Nat) := (s23_d_6_0 ++ s23_d_6_1)
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := (LevelN_append s23_l_6_0 s23_l_6_1)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 161 = s23_d_6.length := by decide +kernel
def s23_d_7 : List (List Nat) := [[w3,w28,w1,w4,w2,w0],[w76,w3,w1,w4,w2,w0],[w3,w205,w1,w4,w2,w0],[w3,w1,w4,w2,w24,w0],[w106,w3,w1,w4,w2,w0],[w88,w3,w1,w4,w2,w0],[w3,w12,w1,w4,w2,w0],[w3,w1,w4,w2,w0,w10],[w44,w3,w1,w4,w2,w0],[w13,w3,w1,w4,w2,w0],[w3,w1,w68,w4,w2,w0],[w34,w3,w1,w4,w2,w0],[w3,w1,w37,w4,w2,w0],[w65,w3,w1,w4,w2,w0],[w3,w1,w4,w38,w2,w0],[w3,w1,w4,w2,w0,w33],[w75,w3,w1,w4,w2,w0],[w11,w3,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 161) (nx := s23_x_6) (decHints s23_P 1110 [14704794609798400460,1015018447405508110,2220522144082747851,1017171269479767822,1082201329283002326,16217006094232199441,1019714444085567520,7354960867983761935,1089606260919045985,2387296026229673759,6730343900577393441,1644624487260160486,2099206729735477518,16248158514500734993,1851280577175871747,1851432012279323057,11176168120588546320,16145687315937892785,2315023437700407058,9869127512439313167,2891072501733876316,17852654852547346657,6851087806139801381,1301002347979154419,1841706253274716593,1017726724933289214,1225049541393909218,63332292310899456,1243299569643904782,1446799041533903380,17415966220884185618,15128400526873469121,5832409048774938593,16276563074487484641,213146118645571105,13236496163547478801,12760863211414190871,12831559183244531639,17373515150725095198,3178240557861245409,2755964786506147599,2459239446101620543,747480957147346959,17004060617264397151,1595648188968859105,2044573697049162270,2341838249950179358,14120441318935203089,15632470481839584047,1121707545002413851,7131716559201350342,11463614265177300770,4554263195659955968,1275101096703090959,1950534843447188251,6985395416931049761,17439330043725549868,7131009479211151892,5693676946146470415,2162855928893341954,81521122545312228,144713472676989039,16144877861804863730,2368931281059747568,1167826347333529346,2720420543114375392,10092008552347602433,2306390841402454528,2251834181476806688,1365155848889958944,4395548428772312306,13092542851436195330,7089340594468576021,17515095277083930715,17464152734965109289,7842478832705733233,16285092066109239040,3230877698572693248,12946530873809506050,1306311128880650938,631397789833653462,7089346076417400352,68150664332226731,17466069872456902178,7053425788229918802,301182503839880432,296684525458490369,5694607120318850062,17357080900657938696,445299390743580657,670755333056638734,10017284901515605022,5238965374674319536,14989326155369724081,3671048615106723584,17794864837913146991,5695662775374666225,38834337084083973,10732085406473963935,1288219071617997824,1215980627033120832,4746867538133564128,3446371228182765630,17384429685609315846,17527950357293429161,18419474004838052313,7740351717726526628,4641921517406828212,76397670107382891,15127656552467546608,3814725855013629999,1009825617212501760,6425717916]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 18 = s23_d_7.length := rfl
def s23_d_8 : List (List Nat) := [[w3,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 18) (nx := s23_x_7) (decHints s23_P 25 [15975147407705572350,2375303286460514559,15284950391368478390,470]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 256704053538455290
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s24_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (1085102592571150095,5,[0,4,1,3],false) := mkSlice (w := 0) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (18446462603027742720,4,[3,2,1,0],true) := mkSlice (w := 16) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (361700864190383365,4,[4,1,3],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false),(14757395258967641292,6,[0,2,3,4],false),(1085102592571150095,5,[0,4,1,3],false),(18374966859414961920,4,[0,1,2,4],false),(12297829382473034410,4,[4,3,2,1],true),(18446462603027742720,4,[3,2,1,0],true),(361700864190383365,4,[4,1,3],false),(868082074056920076,4,[0,3,4],false),(4919131752989213764,4,[2,3,4],false)]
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
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(7,[(1,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,23,24,25],[0,2,8,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,8388608,16777216,33554432]
def s24_QM : List Nat := [1,4,256,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 10 10 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[6,1,0,4,7,3,8,5,9,10,11,2,12,13]]
def s24_d_5 : List (List Nat) := [[w235,w259,w1,w4,w2,w0],[w259,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 3 [2176]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 2 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w3,w1,w4,w2,w0,w119],[w142,w3,w1,w4,w2,w0],[w3,w1,w4,w2,w0,w510],[w235,w3,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 2) (nx := s24_x_5) (decHints s24_P 83 [3534871622571982896,6994937946150411777,459370658132206048,5940372016213320734,8363538416026050642,123437863556384]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 4 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w3,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 4) (nx := s24_x_6) (decHints s24_P 28 [723111423286227425,3098951670638186513,482]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 538156696484702890
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s25_B s9_B s9_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,7,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,7,9,11,13,14,15,16,17,18,20,21,22,24,25,26],[0,2,4,6,8,10,12,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,128,512,2048,8192,16384,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s25_QM : List Nat := [1,4,16,64,256,1024,4096,524288,8388608,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 : List (List Nat) := [[w3,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [7422]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 1079451012608752378
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,0,4),(3,18,26),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s26_B s13_B s13_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,25,26,27],[0,2,8,10,16,18,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s26_QM : List Nat := [1,4,256,1024,65536,262144,16777216,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w3,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [222]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 1080581327742238462
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,20,28),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
def s27_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27],[0,8,16,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s27_QM : List Nat := [1,256,65536,16777216,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 255 24 8 256 (ofL [72340172838076673,4521260802379792,72340172838076673,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w3,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [14]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 10374886143223857146
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,29,31),(2,0,4),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s28_B s18_B s18_L (by decide +kernel)
def s28_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,24,25,26,27,31],[0,2,16,18,28,29,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,2147483648]
def s28_QM : List Nat := [1,4,65536,262144,268435456,536870912,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 127 25 7 128 (ofL [72624976668147841,580999813345182728,283691315109952]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w3,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [9214]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def stop_T : Nat := 3680390186411949994
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,18,22),(3,0,8),(4,6,22),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,9,[3,0,2,1,5],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,8,[0,2,1,4,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,8,[3,0,2,4,5],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,4,0,1,5],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,7,[3,4,5,0,2],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (57421771435671756,7,[0,2,4,5],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (71776119077928960,7,[0,2,1,5],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,2,5,1,4],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3472328296227680304,6,[3,4,0,5],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361376567555522560,6,[3,0,1,5],false) := mkSlice (w := 20) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085102592571150095,5,[0,3,5,4,1],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (56294136361779,5,[3,0,5,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (23925738098196565,5,[2,5,1,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3689292520605548544,5,[3,0,5,2],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4919131752989213764,5,[3,2,5,4],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (5787213827046133840,5,[3,5,1,4],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4222189076152335,4,[0,5,1,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (361700864190383365,4,[3,5,1,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (868082074056920076,4,[3,0,5,4],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085086035472220160,4,[0,3,5,1],false) := mkSlice (w := 16) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (12297829379609722880,4,[1,2,4,3],true) := mkSlice (w := 33) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (17361641477096079360,4,[1,0,4,3],true) := mkSlice (w := 36) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18374966855136706560,4,[1,0,2,4],true) := mkSlice (w := 40) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (219043332147,4,[5,0,2],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (52982716575792,4,[3,0,5],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (19140590478557252,4,[2,5,4],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (22518341739479120,4,[5,1,4],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (23925373025976320,4,[2,5,1],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (54044020174749888,4,[0,4,5],false) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (67553994426286080,4,[0,1,5],false) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (4629771061636907072,4,[3,4,5],false) := mkSlice (w := 6) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (5787125522518507520,4,[3,1,5],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3377751260921868,3,[0,5,4],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (4222124651642880,3,[0,5,1],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (289360691352306692,3,[3,5,4],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (361695345157406720,3,[3,5,1],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (12249977903424471040,3,[1,2,4],true) := mkSlice (w := 41) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (17294086451893370880,3,[1,0,4],true) := mkSlice (w := 44) stop_B s6_B s6_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,9,[3,0,2,1,5],false),(71777214294589695,8,[0,2,1,4,5],false),(14757395258967641292,8,[3,0,2,4,5],false),(17361641481138401520,8,[3,4,0,1,5],false),(3689348814741910323,7,[3,4,5,0,2],false),(57421771435671756,7,[0,2,4,5],false),(71776119077928960,7,[0,2,1,5],false),(6148914691236517205,6,[3,2,5,1,4],false),(3472328296227680304,6,[3,4,0,5],false),(17361376567555522560,6,[3,0,1,5],false),(1085102592571150095,5,[0,3,5,4,1],false),(56294136361779,5,[3,0,5,2],false),(23925738098196565,5,[2,5,1,4],false),(3689292520605548544,5,[3,0,5,2],false),(4919131752989213764,5,[3,2,5,4],false),(5787213827046133840,5,[3,5,1,4],false),(4222189076152335,4,[0,5,1,4],false),(361700864190383365,4,[3,5,1,4],false),(868082074056920076,4,[3,0,5,4],false),(1085086035472220160,4,[0,3,5,1],false),(12297829379609722880,4,[1,2,4,3],true),(17361641477096079360,4,[1,0,4,3],true),(18374966855136706560,4,[1,0,2,4],true),(219043332147,4,[5,0,2],false),(52982716575792,4,[3,0,5],false),(19140590478557252,4,[2,5,4],false),(22518341739479120,4,[5,1,4],false),(23925373025976320,4,[2,5,1],false),(54044020174749888,4,[0,4,5],false),(67553994426286080,4,[0,1,5],false),(4629771061636907072,4,[3,4,5],false),(5787125522518507520,4,[3,1,5],false),(3377751260921868,3,[0,5,4],false),(4222124651642880,3,[0,5,1],false),(289360691352306692,3,[3,5,4],false),(361695345157406720,3,[3,5,1],false),(12249977903424471040,3,[1,2,4],true),(17294086451893370880,3,[1,0,4],true)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(2,1,4)]),(0,[(0,1,4)]),(0,[(3,1,4)]),(2,[(1,1,4)]),(3,[(1,2,4)]),(1,[(1,0,4)]),(0,[(1,1,4)]),(5,[(1,0,3)]),(2,[(3,1,4)]),(3,[(3,2,4)]),(1,[(3,0,4)]),(5,[(3,0,3)]),(0,[(0,2,3)]),(0,[(0,3,4)]),(0,[(2,3,4)]),(2,[(0,2,4)]),(1,[(0,1,4)]),(0,[(0,2,4)]),(2,[(2,2,4)]),(1,[(2,1,4)]),(0,[(2,2,4)]),(3,[(1,0,4)]),(3,[(3,0,4)]),(0,[(3,1,3),(1,1,4)]),(0,[(3,1,3),(3,1,4)]),(8,[(1,2,3)]),(8,[(3,2,3)]),(0,[(0,1,2),(1,1,4)]),(0,[(0,1,2),(2,2,4)]),(5,[(3,0,1)]),(6,[(3,0,1)]),(0,[(3,1,2),(1,1,4)]),(0,[(0,2,4),(3,1,2)]),(0,[(1,0,1),(3,1,4)]),(5,[(0,1,3)]),(0,[(0,2,4),(1,0,1)]),(0,[(2,2,4),(1,0,1)]),(6,[(1,0,3)]),(6,[(3,0,3)]),(0,[(0,1,4),(1,1,4)]),(0,[(2,1,4),(3,1,4)]),(0,[(1,1,4),(3,1,4)]),(4,[(0,2,3)]),(0,[(0,1,4),(0,3,4)]),(0,[(0,1,4),(2,3,4)]),(2,[(3,1,4),(1,1,4)]),(1,[(3,0,4),(1,0,4)]),(0,[(1,1,4),(0,3,4)]),(0,[(1,1,4),(2,3,4)]),(0,[(1,1,4),(0,3,5)]),(0,[(1,1,4),(2,3,5)]),(0,[(0,2,4),(1,1,4)]),(0,[(1,1,4),(2,2,4)]),(0,[(1,1,4),(0,2,5)]),(0,[(1,1,4),(2,2,5)]),(0,[(2,1,4),(1,3,5)]),(0,[(2,1,4),(2,3,5)]),(0,[(2,1,4),(2,2,5)]),(0,[(2,1,4),(1,0,5)]),(4,[(3,2,3)]),(0,[(2,1,4),(0,3,4)]),(0,[(2,1,4),(2,3,4)]),(0,[(3,1,4),(0,3,5)]),(0,[(3,1,4),(2,3,5)]),(0,[(3,1,4),(2,2,5)]),(0,[(3,1,4),(0,2,5)]),(0,[(3,1,4),(1,2,5)]),(2,[(3,1,4),(2,2,5)]),(1,[(3,0,4),(2,1,5)]),(3,[(3,2,4),(1,0,5)]),(0,[(3,1,4),(1,0,5)]),(0,[(3,1,4),(0,3,4)]),(0,[(3,1,4),(2,3,4)]),(0,[(3,1,4),(0,2,4)]),(0,[(3,1,4),(2,2,4)]),(0,[(0,2,4),(0,2,3)]),(6,[(0,1,3)]),(5,[(2,1,3)]),(6,[(2,1,3)]),(0,[(0,2,4),(2,2,4)]),(8,[(3,2,3),(1,0,4)]),(0,[(0,1,2),(1,1,4),(2,2,4)]),(0,[(0,1,2),(1,1,4),(2,2,6)]),(6,[(3,0,1),(1,0,3)]),(0,[(3,1,2),(0,2,4),(1,1,4)]),(0,[(3,1,2),(1,1,4),(0,2,6)]),(31,[(1,0,2)]),(27,[(2,0,1)]),(0,[(3,1,4),(1,2,5),(1,0,1)]),(5,[(3,0,3),(2,1,4)]),(0,[(1,0,1),(3,1,4),(2,2,6)]),(6,[(3,0,3),(1,0,3)]),(6,[(3,0,3),(1,1,4)]),(6,[(3,0,3),(2,1,4)]),(4,[(0,2,3),(1,2,3)]),(0,[(0,1,4),(1,1,4),(0,3,4)]),(0,[(0,1,4),(1,1,4),(2,3,4)]),(0,[(3,1,4),(1,2,5),(1,1,4)]),(2,[(1,1,4),(3,1,4),(2,2,6)]),(0,[(1,1,4),(3,1,4),(2,2,6)]),(0,[(3,1,4),(1,0,5),(1,1,4)]),(8,[(2,2,3)]),(0,[(3,1,4),(2,1,4),(1,0,6)]),(0,[(2,1,4),(3,1,4),(2,2,6)]),(0,[(2,1,4),(3,1,4),(1,0,6)]),(2,[(3,1,4),(1,2,5),(1,0,5)]),(0,[(3,1,4),(1,2,5),(1,0,5)]),(5,[(3,0,3),(1,1,4)]),(0,[(3,1,4),(2,2,5),(1,0,5)]),(2,[(3,1,4),(1,0,5),(1,1,6)]),(0,[(3,1,4),(1,0,5),(1,1,6)]),(30,[(1,0,2)]),(26,[(0,1,2)]),(1,[(1,0,4),(3,0,4),(2,1,6)]),(5,[(1,0,3),(3,0,3),(2,1,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,40,41,42,43,44,46,48,49,52,56,57,60,61],[0,2,4,6,16,18,20,37,39,45,47,50,51,53,54,55,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,281474976710656,562949953421312,4503599627370496,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,4,16,64,65536,262144,1048576,137438953472,549755813888,35184372088832,140737488355328,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 157 157 1048575 44 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1048577]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[26,20,31,36,8,5,14,37,25,30,27,19,11,53,6,4],[51,68,33,46,67,110,76,80,131,106,52,111,28,122,49,3],[47,13,35,135,0,118,141,79,44,24,48,63,61,119,133,120],[112,45,109,29,9,83,72,59,167,173,174,40,64,150,163,17],[23,50,166,2,57,129,161,15,18,62,148,158,160,164,168,175],[184,269,270,162,172,232,233,240,248,249,250,42,81,107,159,165],[203,247,251,252,255,258,303,319,331,1,43,60,82,95,140,145],[156,169,177,178,192,197,227,228,230,238,260,282,324,337,363,38],[39,58,87,100,132,134,144,157,171,176,182,183,201,213,222,223],[224,235,236,239,263,271,280,295,315,318,348,354,369,428,442,185],[187,195,200,202,204,205,215,220,226,231,237,241,244,246,253,256],[262,272,310,313,317,352,396,406,41,69,70,71,74,84,99,115],[121,143,152,170,179,180,181,186,189,198,207,208,209,218,225,229],[234,242,243,254,264,265,266,267,268,274,275,281,283,314,316,322],[327,335,341,342,344,345,349,350,358,364,377,434,441,641,647,12],[88,93,96,101,125,128,188,194,196,199,206,210,212,214,216,217],[245,257,261,276,287,290,291,300,301,304,308]]
def stop_d_4 : List (List Nat) := [[w229,w3,w12,w39,w5],[w159,w3,w12,w39,w5],[w63,w12,w2,w43,w8],[w63,w12,w73,w0,w5],[w13,w63,w73,w0,w5],[w6,w12,w73,w0,w5],[w13,w6,w73,w0,w5],[w6,w127,w12,w15,w5],[w6,w12,w15,w43,w5],[w6,w12,w284,w5,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [1343]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 10 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w396,w6,w1,w0,w5,w8],[w143,w63,w1,w2,w0,w5],[w144,w6,w1,w0,w5,w8],[w14,w12,w37,w2,w5,w8],[w6,w3,w12,w39,w0,w5],[w13,w6,w3,w39,w0,w5],[w125,w6,w3,w12,w2,w5],[w14,w195,w3,w12,w2,w5],[w243,w6,w1,w2,w0,w5],[w143,w6,w1,w2,w0,w5],[w14,w6,w1,w15,w0,w5],[w125,w3,w12,w4,w39,w5],[w14,w3,w12,w37,w39,w5],[w3,w12,w4,w285,w39,w5],[w3,w12,w4,w39,w43,w5],[w229,w3,w1,w39,w0,w5],[w159,w3,w1,w39,w0,w5],[w6,w1,w15,w0,w5],[w14,w3,w12,w2,w180,w5],[w159,w14,w3,w12,w2,w5],[w248,w6,w1,w0,w5,w8],[w86,w12,w37,w2,w5,w8],[w117,w3,w1,w69,w0,w5],[w3,w12,w4,w72,w43,w5],[w247,w6,w1,w0,w5,w36],[w88,w6,w1,w0,w5,w36],[w6,w12,w2,w0,w5,w36],[w13,w6,w2,w0,w5,w36],[w6,w1,w38,w0,w5,w36],[w400,w53,w1,w0,w5,w36],[w88,w53,w1,w0,w5,w36],[w53,w12,w2,w0,w5,w36],[w13,w53,w2,w0,w5,w36],[w53,w1,w38,w0,w5,w36],[w60,w12,w78,w2,w0,w5],[w13,w60,w78,w2,w0,w5],[w6,w12,w2,w0,w5,w95],[w13,w6,w2,w0,w5,w95],[w124,w6,w12,w2,w0,w5],[w13,w124,w6,w2,w0,w5],[w14,w63,w1,w2,w0,w8],[w63,w12,w2,w0,w5,w8],[w13,w63,w2,w0,w5,w8],[w63,w50,w1,w2,w0,w8],[w63,w1,w2,w43,w0,w8],[w23,w12,w4,w2,w43,w8],[w23,w12,w4,w2,w181,w5],[w63,w1,w73,w0,w5],[w23,w63,w12,w2,w0,w5],[w13,w23,w63,w2,w0,w5],[w23,w12,w4,w73,w0,w5],[w13,w23,w4,w73,w0,w5],[w23,w252,w12,w4,w2,w5],[w23,w12,w4,w2,w43,w5],[w6,w12,w9,w0,w5,w8],[w13,w6,w9,w0,w5,w8],[w6,w64,w12,w0,w5,w8],[w13,w6,w64,w0,w5,w8],[w395,w6,w1,w2,w0,w5],[w6,w403,w1,w2,w0,w5],[w371,w6,w1,w2,w0,w5],[w360,w6,w1,w0,w5,w8],[w359,w6,w1,w0,w5,w8],[w81,w6,w12,w2,w0,w5],[w81,w13,w6,w2,w0,w5],[w53,w12,w2,w0,w5,w8],[w13,w53,w2,w0,w5,w8],[w6,w90,w15,w0,w5],[w6,w66,w15,w0,w5],[w249,w1,w15,w0,w5],[w63,w1,w15,w0,w5],[w6,w1,w15,w55,w5],[w6,w1,w15,w302,w5],[w53,w1,w15,w0,w5],[w77,w6,w1,w15,w0,w5],[w6,w1,w73,w0,w5],[w6,w251,w1,w0,w5],[w6,w127,w1,w15,w0,w5],[w7,w6,w12,w15,w0,w5],[w13,w7,w6,w15,w0,w5],[w6,w12,w1,w15,w0,w5],[w6,w12,w15,w0,w5],[w13,w6,w15,w0,w5],[w6,w50,w1,w15,w0,w5],[w6,w1,w15,w43,w0,w5],[w7,w12,w4,w73,w0,w5],[w13,w7,w4,w73,w0,w5],[w141,w3,w12,w4,w15,w5],[w126,w1,w15,w0,w5],[w128,w12,w4,w15,w0,w5],[w3,w12,w4,w15,w155,w5],[w23,w6,w12,w2,w0,w5],[w13,w23,w6,w2,w0,w5],[w23,w12,w4,w9,w0,w5],[w13,w23,w4,w9,w0,w5],[w23,w127,w12,w4,w2,w5],[w16,w6,w12,w9,w0,w5],[w16,w13,w6,w9,w0,w5],[w127,w3,w12,w4,w72,w5],[w3,w258,w12,w4,w9,w5],[w6,w12,w9,w0,w5,w36],[w13,w6,w9,w0,w5,w36],[w6,w1,w284,w0,w5,w36],[w122,w6,w1,w9,w0,w5],[w6,w60,w12,w2,w0,w5],[w246,w6,w1,w2,w0,w5],[w6,w1,w131,w0,w5],[w3,w12,w271,w4,w9,w5],[w3,w12,w4,w9,w286,w5],[w3,w12,w273,w4,w9,w5],[w3,w12,w37,w18,w9,w5],[w3,w12,w18,w4,w9,w43],[w3,w1,w37,w18,w9,w43],[w3,w12,w4,w9,w180,w5],[w26,w3,w12,w4,w9,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 10) (nx := stop_x_4) (decHints stop_P 79 [17925725834359026211,8935689088677990145,12750006165907432767,11397220466687013151,11599600493241793660,3526915723693781535,4824095114567391759,14055637814267097746,17879062887922405783,10124697859068989232,2188]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 115 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w6,w3,w1,w134,w0,w5],[w83,w6,w1,w2,w0,w5,w8],[w6,w3,w1,w210,w2,w0,w5],[w3,w1,w210,w4,w9,w0,w5],[w83,w6,w3,w1,w9,w0,w5],[w42,w3,w12,w4,w9,w0,w5],[w3,w1,w4,w287,w5,w25],[w143,w1,w4,w2,w0,w5],[w3,w12,w4,w2,w43,w5,w96],[w3,w12,w4,w2,w299,w5,w96],[w17,w6,w1,w2,w0,w5,w8],[w26,w14,w17,w1,w2,w0,w8],[w17,w6,w3,w1,w39,w0,w5],[w26,w14,w17,w3,w1,w39,w0],[w117,w3,w1,w4,w39,w0,w5],[w14,w6,w1,w2,w0,w5,w8],[w6,w1,w2,w0,w5,w8],[w14,w144,w1,w4,w0,w5,w8],[w14,w28,w1,w2,w0,w5,w8],[w14,w12,w4,w2,w0,w5,w8],[w13,w14,w4,w2,w0,w5,w8],[w14,w1,w37,w2,w0,w5,w8],[w14,w6,w3,w1,w39,w0,w5],[w6,w3,w1,w39,w0,w5],[w14,w144,w6,w3,w1,w0,w5],[w170,w6,w3,w1,w2,w0,w5],[w125,w6,w3,w1,w2,w0,w5],[w14,w195,w3,w1,w2,w0,w5],[w242,w14,w3,w1,w2,w0,w5],[w14,w6,w1,w2,w20,w0,w5],[w29,w14,w6,w1,w2,w0,w5],[w16,w14,w6,w1,w2,w0,w5],[w14,w6,w3,w12,w2,w0,w5],[w13,w14,w6,w3,w2,w0,w5],[w170,w3,w1,w4,w39,w0,w5],[w125,w3,w1,w4,w39,w0,w5],[w14,w3,w28,w1,w39,w0,w5],[w14,w3,w12,w4,w39,w0,w5],[w13,w14,w3,w4,w39,w0,w5],[w14,w3,w1,w37,w39,w0,w5],[w3,w12,w4,w39,w0,w5],[w13,w3,w4,w39,w0,w5],[w3,w1,w4,w285,w39,w0,w5],[w3,w1,w4,w39,w43,w0,w5],[w14,w60,w1,w4,w2,w0,w5],[w14,w3,w1,w78,w2,w0,w5],[w26,w14,w144,w3,w1,w0,w5],[w14,w1,w4,w2,w0,w507,w5],[w14,w401,w3,w1,w2,w0,w5],[w14,w3,w1,w4,w482,w0,w5],[w170,w14,w3,w1,w37,w2,w5],[w14,w125,w3,w12,w4,w2,w5],[w34,w14,w1,w20,w0,w5],[w14,w243,w1,w4,w2,w0,w5],[w14,w143,w1,w4,w2,w0,w5],[w14,w1,w4,w15,w0,w5],[w16,w6,w1,w2,w0,w5],[w14,w3,w12,w37,w2,w5],[w26,w14,w3,w12,w2,w0,w5],[w14,w3,w12,w4,w2,w43,w5],[w26,w13,w14,w3,w2,w0,w5],[w14,w3,w1,w37,w2,w43,w5],[w14,w3,w1,w2,w180,w0,w5],[w14,w3,w1,w69,w2,w0,w5],[w159,w14,w3,w1,w2,w0,w5],[w34,w17,w1,w0,w5,w36],[w17,w1,w114,w20,w0,w5],[w17,w1,w69,w20,w0,w5],[w67,w86,w17,w1,w2,w0,w5],[w86,w6,w1,w2,w0,w5,w8],[w86,w248,w1,w4,w0,w5,w8],[w86,w28,w1,w2,w0,w5,w8],[w86,w12,w4,w2,w0,w5,w8],[w13,w86,w4,w2,w0,w5,w8],[w86,w1,w37,w2,w0,w5,w8],[w26,w17,w1,w15,w0,w5],[w6,w3,w1,w277,w2,w0,w5],[w17,w6,w3,w1,w9,w0,w5],[w34,w117,w3,w1,w0,w5],[w27,w117,w3,w1,w4,w0,w5],[w117,w53,w3,w1,w2,w0,w5],[w17,w3,w1,w69,w0,w5,w25],[w17,w60,w1,w69,w2,w0,w5],[w6,w1,w74,w2,w0,w5],[w6,w3,w1,w72,w0,w5],[w3,w12,w4,w72,w0,w5],[w13,w3,w4,w72,w0,w5],[w3,w1,w4,w72,w43,w0,w5],[w48,w12,w4,w2,w0,w5,w8],[w13,w48,w4,w2,w0,w5,w8],[w382,w1,w4,w2,w0,w5],[w48,w1,w4,w15,w0,w5],[w3,w1,w18,w2,w297,w5],[w21,w1,w18,w15,w0,w5],[w21,w1,w18,w131,w0,w5],[w29,w6,w1,w20,w0,w5],[w389,w1,w4,w2,w0,w5],[w6,w1,w9,w20,w0,w5],[w6,w1,w2,w0,w5,w36],[w34,w6,w1,w20,w0,w5],[w121,w6,w1,w20,w0,w5],[w27,w6,w1,w20,w0,w5],[w158,w6,w1,w2,w0,w5],[w7,w1,w4,w15,w0,w5],[w3,w12,w4,w2,w220,w0,w5],[w13,w3,w4,w2,w220,w0,w5],[w49,w12,w4,w2,w20,w0,w5],[w13,w49,w4,w2,w20,w0,w5],[w3,w12,w4,w2,w217,w0,w5],[w13,w3,w4,w2,w217,w0,w5],[w53,w1,w2,w0,w5,w36],[w60,w1,w78,w2,w0,w5],[w3,w1,w78,w9,w0,w5],[w387,w1,w4,w2,w0,w5],[w6,w1,w2,w0,w5,w95],[w120,w6,w1,w2,w0,w5],[w124,w6,w1,w4,w2,w0,w5],[w124,w6,w1,w2,w0,w5],[w124,w1,w4,w9,w0,w5],[w29,w6,w1,w9,w0,w5],[w29,w6,w1,w0,w5,w25],[w29,w53,w1,w0,w5,w25],[w63,w3,w1,w2,w0,w5],[w3,w1,w4,w73,w0,w5],[w23,w63,w3,w1,w2,w0],[w23,w3,w1,w4,w73,w0],[w35,w1,w4,w73,w0,w5],[w63,w1,w2,w0,w5,w8],[w23,w12,w4,w2,w0,w5,w8],[w13,w23,w4,w2,w0,w5,w8],[w23,w50,w1,w4,w2,w0,w8],[w23,w148,w1,w4,w2,w0,w5],[w23,w1,w4,w2,w43,w0,w8],[w23,w1,w4,w2,w181,w0,w5],[w23,w399,w1,w4,w2,w0,w5],[w23,w1,w463,w2,w0,w5],[w23,w63,w1,w4,w2,w0,w5],[w23,w63,w1,w2,w0,w5],[w23,w1,w4,w73,w0,w5],[w23,w405,w1,w4,w0,w5],[w23,w252,w1,w4,w2,w0,w5],[w23,w12,w1,w4,w2,w0,w5],[w23,w12,w4,w2,w0,w5],[w13,w23,w4,w2,w0,w5],[w23,w50,w1,w4,w2,w0,w5],[w23,w1,w4,w2,w43,w0,w5],[w16,w6,w1,w2,w0,w8],[w165,w6,w1,w2,w0,w5,w8],[w6,w409,w1,w2,w0,w5,w8],[w315,w6,w1,w2,w0,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 115) (nx := stop_x_5) (decHints stop_P 753 [16154909886881402371,2237735548280154928,153403999781937264,13999789552111152,17306138332723413807,4044145543344079633,152879459735765807,15496608159311597618,17514261160234041405,18027913137360124961,9673505475954452529,3179125994996520991,17310164107193387258,1219645707100745864,3997844070625837824,2448324267429732576,11529814143272157952,8103962578338710280,153228904663932160,1360161802181271584,1019703236469321954,2386664407420891679,1020862455928332046,15164468902014889551,3317080359342171390,8135672591364974513,9510414113465118727,1155472439499046844,3472328093591481858,10318592927609692208,1238772682653921657,8867037000138230539,12173248152706125579,18230890154534093500,2467411990363115009,152569861497824224,1011234244648768033,13848865416441692419,17650516850230952248,5366941461114975,153368884899159555,8876598786319169456,3709694166230040624,39476660147558320,3319104409691020172,1009661803702006529,16078429020159479809,13443490239773522576,8012969098128067415,3536428577737128949,988761394839941121,1377185713282490385,3679759826427928067,16230195779027234561,988754604850002113,1360104738586301200,2164156642609725984,76808076976464385,17339966984767965712,6859289476930113281,13773467292225437713,1526587169941190398,16255447155202990096,679886184653680384,11601290919368724896,11469253155542669816,13772678418200060513,2456396992951618047,50663198396]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w6,w3,w12,w2,w0,w5,w8],[w13,w6,w3,w2,w0,w5,w8],[w6,w3,w1,w2,w181,w0,w5],[w3,w12,w4,w9,w0,w5,w8],[w13,w3,w4,w9,w0,w5,w8],[w3,w1,w4,w9,w181,w0,w5],[w77,w6,w1,w2,w0,w5,w8],[w6,w64,w1,w4,w0,w5,w8],[w6,w1,w9,w0,w5,w8],[w6,w64,w1,w0,w5,w8],[w6,w28,w1,w2,w0,w5,w8],[w171,w6,w1,w2,w0,w5,w8],[w168,w6,w1,w2,w0,w5,w8],[w247,w6,w1,w2,w0,w5,w8],[w393,w6,w1,w2,w0,w5,w8],[w99,w6,w1,w2,w0,w5,w8],[w6,w205,w1,w2,w0,w5,w8],[w6,w50,w1,w2,w0,w5,w8],[w6,w148,w1,w2,w0,w5,w8],[w81,w6,w1,w2,w0,w5],[w126,w1,w2,w0,w5,w8],[w49,w12,w4,w2,w0,w5,w8],[w13,w49,w4,w2,w0,w5,w8],[w53,w1,w2,w0,w5,w8],[w7,w90,w4,w15,w0,w5],[w23,w90,w4,w2,w0,w5],[w16,w6,w90,w2,w0,w5],[w7,w66,w4,w15,w0,w5],[w23,w66,w4,w2,w0,w5],[w16,w6,w66,w2,w0,w5],[w6,w3,w66,w2,w0,w5],[w3,w66,w4,w9,w0,w5],[w7,w1,w112,w15,w0,w5],[w23,w1,w112,w2,w0,w5],[w16,w249,w1,w2,w0,w5],[w7,w1,w46,w15,w0,w5],[w23,w1,w46,w2,w0,w5],[w16,w63,w1,w2,w0,w5],[w49,w1,w46,w2,w0,w5],[w3,w1,w46,w9,w0,w5],[w3,w1,w46,w104,w0,w5],[w141,w3,w1,w46,w2,w0,w5],[w3,w1,w46,w2,w155,w0,w5],[w7,w1,w4,w15,w55,w5],[w23,w1,w4,w15,w0,w5],[w16,w6,w1,w15,w0,w5],[w6,w1,w2,w15,w0,w5],[w61,w1,w4,w15,w0,w5],[w6,w3,w1,w15,w0,w5],[w7,w77,w1,w4,w15,w0,w5],[w7,w1,w79,w15,w0,w5],[w7,w6,w1,w4,w15,w0,w5],[w7,w6,w1,w15,w0,w5],[w6,w1,w4,w15,w0,w5],[w6,w1,w15,w0,w5],[w7,w1,w4,w73,w0,w5],[w7,w251,w1,w4,w0,w5],[w7,w50,w1,w4,w15,w0,w5],[w3,w429,w1,w4,w15,w0,w5],[w141,w3,w1,w4,w15,w0,w5],[w3,w12,w50,w4,w15,w0,w5],[w128,w1,w4,w15,w0,w5],[w3,w1,w4,w15,w155,w0,w5],[w85,w3,w12,w4,w15,w0,w5],[w49,w1,w4,w15,w0,w5],[w23,w1,w4,w113,w0,w5],[w16,w6,w1,w113,w0,w5],[w23,w1,w4,w2,w55,w5],[w16,w6,w1,w2,w55,w5],[w6,w3,w1,w2,w55,w5],[w3,w1,w4,w9,w55,w5],[w23,w6,w3,w1,w2,w0],[w23,w3,w1,w4,w9,w0],[w23,w1,w4,w2,w302,w5],[w23,w77,w1,w4,w2,w0,w5],[w23,w1,w79,w2,w0,w5],[w23,w6,w1,w4,w2,w0,w5],[w23,w6,w1,w2,w0,w5],[w23,w1,w4,w9,w0,w5],[w23,w64,w1,w4,w0,w5],[w23,w127,w1,w4,w2,w0,w5],[w7,w23,w12,w4,w2,w0,w5],[w13,w7,w23,w4,w2,w0,w5],[w16,w77,w6,w1,w2,w0,w5],[w16,w6,w1,w9,w0,w5],[w16,w6,w64,w1,w0,w5],[w16,w6,w50,w1,w2,w0,w5],[w16,w126,w1,w2,w0,w5],[w16,w53,w1,w2,w0,w5],[w6,w1,w177,w2,w0,w5],[w3,w262,w1,w9,w0,w5],[w6,w3,w1,w283,w0,w5],[w6,w3,w264,w1,w2,w0,w5],[w3,w264,w1,w4,w9,w0,w5],[w77,w6,w3,w1,w9,w0,w5],[w244,w6,w3,w1,w2,w0,w5],[w244,w3,w1,w4,w9,w0,w5],[w7,w12,w4,w74,w2,w0,w5],[w13,w7,w4,w74,w2,w0,w5],[w127,w3,w1,w4,w72,w0,w5],[w7,w3,w12,w4,w72,w0,w5],[w13,w7,w3,w4,w72,w0,w5],[w6,w3,w1,w9,w0,w5],[w3,w258,w1,w4,w9,w0,w5],[w48,w3,w12,w4,w9,w0,w5],[w13,w48,w3,w4,w9,w0,w5],[w195,w3,w1,w4,w9,w0,w5],[w242,w3,w1,w4,w9,w0,w5],[w6,w3,w28,w1,w9,w0,w5],[w6,w3,w12,w4,w9,w0,w5],[w13,w6,w3,w4,w9,w0,w5],[w6,w3,w1,w110,w9,w0,w5],[w6,w3,w1,w37,w9,w0,w5],[w6,w3,w1,w18,w9,w0,w5],[w6,w60,w1,w4,w2,w0,w5],[w97,w7,w6,w1,w2,w0,w5],[w171,w6,w3,w1,w9,w0,w5],[w168,w6,w3,w1,w9,w0,w5],[w394,w6,w3,w1,w9,w0,w5],[w99,w6,w3,w1,w9,w0,w5],[w14,w6,w3,w1,w9,w0,w5],[w6,w1,w9,w0,w5,w36],[w6,w3,w206,w1,w9,w0,w5],[w6,w3,w50,w1,w9,w0,w5],[w6,w60,w1,w2,w0,w5],[w14,w6,w64,w3,w1,w0,w5],[w122,w7,w6,w1,w2,w0,w5],[w97,w6,w1,w2,w0,w5],[w398,w6,w3,w1,w2,w0,w5],[w122,w6,w1,w2,w0,w5],[w6,w3,w1,w104,w0,w5],[w141,w6,w3,w1,w2,w0,w5],[w6,w3,w1,w2,w155,w0,w5],[w6,w89,w1,w2,w0,w5],[w122,w7,w1,w4,w9,w0,w5],[w89,w1,w4,w9,w0,w5],[w53,w3,w1,w4,w9,w0,w5],[w53,w3,w1,w9,w0,w5],[w61,w3,w1,w110,w4,w0,w5],[w3,w28,w1,w18,w9,w0,w5],[w368,w3,w1,w4,w9,w0,w5],[w3,w1,w4,w9,w484,w0,w5],[w141,w3,w1,w4,w9,w0,w5],[w3,w1,w4,w9,w155,w0,w5],[w3,w12,w110,w4,w9,w0,w5],[w13,w3,w110,w4,w9,w0,w5],[w3,w1,w271,w4,w9,w0,w5],[w3,w1,w4,w9,w286,w0,w5],[w121,w3,w12,w4,w9,w0,w5],[w121,w13,w3,w4,w9,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 115) (nx := stop_x_5) (decHints stop_P 766 [16086220230266895548,17568788334131654272,12651389631148316,17397673431378409201,1016635798057513804,3745219306751772400,17536783589382894305,1009182281088119109,6845630725920722978,88365619256307205,10439381379787530766,1215991833105243904,1009324118057198112,2163909398253076514,12965880928532303215,558483741754920449,11682357367114776350,10315089400260829576,9585549953208326,17852271263118737153,387186470961283286,17438019061413027728,1081761125749625027,85586191816106234,1227407782882246926,2378183182806745344,81643144948606706,2247593559359283312,17295404844099502362,155656284355911525,16112045485749043742,1155105305427903008,17952161750870864093,3463321029879537541,11532064365509415039,17298572560793464833,8935159511116284081,8149254987618710019,3396019954800203215,16212115758063429622,18248025076899254817,16150486611432444128,72095046704350195,1162492755641967105,2450257410499054080,18239297984958501127,2162135736176927201,17487230864680220833,8788901108583407490,4031814177112596079,11597136325129406623,17522961050552760847,15272797127508746588,1374512042160689888,7723029807656448704,17441069934161109704,12391987575488457874,14159277148106479627,1234252163698368968,1087462117462745615,13941650241025437954,7851251016770908208,12817579972954552879,17856492361190686490,17501256387685057363,2450290254666596501,14989864583147467235,9944216189655846927,9423830671187251505,11457625428118915116,39593390306359497]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w3,w12,w18,w4,w9,w0,w5],[w13,w3,w18,w4,w9,w0,w5],[w3,w1,w273,w4,w9,w0,w5],[w3,w1,w37,w18,w9,w0,w5],[w3,w1,w18,w4,w9,w43,w0],[w3,w1,w4,w9,w180,w0,w5],[w26,w3,w12,w4,w9,w0,w5],[w26,w13,w3,w4,w9,w0,w5],[w26,w3,w1,w4,w9,w43,w0],[w7,w246,w1,w4,w2,w0,w5],[w7,w143,w1,w4,w2,w0,w5],[w7,w1,w4,w131,w0,w5],[w339,w3,w1,w2,w0,w5],[w353,w3,w1,w209,w2,w0,w5],[w3,w1,w209,w4,w295,w0,w5],[w3,w1,w4,w295,w0,w5],[w3,w1,w18,w2,w300,w5],[w14,w126,w3,w1,w2,w0,w5],[w338,w3,w1,w2,w0,w5],[w391,w3,w1,w4,w0,w5],[w3,w1,w18,w2,w296,w5],[w392,w1,w4,w2,w0,w5],[w3,w12,w4,w74,w2,w43,w5],[w48,w1,w4,w131,w0,w5],[w97,w49,w1,w2,w0,w5],[w49,w1,w4,w215,w0,w5],[w410,w1,w4,w2,w0,w5],[w3,w49,w12,w4,w2,w43,w5],[w388,w1,w4,w2,w0,w5],[w120,w53,w1,w2,w0,w5],[w61,w89,w1,w4,w0,w5],[w61,w3,w1,w69,w4,w0,w5],[w14,w53,w3,w1,w2,w0,w5],[w407,w1,w4,w2,w0,w5],[w89,w1,w78,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 115) (nx := stop_x_5) (decHints stop_P 124 [18131212660574759839,8211785113925710281,1082411636299362810,2368956484231901303,11439451607730853826,128282459866470161,507549968307849379,1162507062378246626,1225593394428977664,14393801334111209632,13837485983527927831,1991]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 335 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w3,w1,w4,w134,w0,w5,w8],[w7,w3,w1,w4,w134,w0,w5],[w3,w1,w4,w134,w0,w5,w519],[w322,w3,w1,w4,w134,w0,w5],[w245,w3,w1,w4,w2,w0,w5,w8],[w397,w3,w1,w4,w2,w0,w5,w8],[w7,w83,w1,w4,w2,w0,w5,w8],[w7,w3,w1,w210,w4,w2,w0,w5],[w7,w83,w6,w3,w1,w2,w0,w5],[w83,w6,w3,w1,w2,w0,w5],[w7,w83,w3,w1,w4,w9,w0,w5],[w83,w3,w1,w4,w9,w0,w5],[w3,w1,w447,w2,w0,w5],[w3,w1,w4,w2,w504,w5],[w42,w6,w3,w1,w2,w0,w5],[w42,w3,w1,w4,w9,w0,w5],[w67,w17,w3,w1,w2,w0,w5],[w21,w14,w3,w1,w2,w0,w5],[w21,w17,w1,w2,w0,w5,w8],[w27,w3,w1,w4,w288,w0,w5],[w3,w1,w4,w2,w0,w5,w520],[w227,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w287,w5],[w3,w1,w4,w2,w0,w5,w513],[w3,w1,w4,w2,w483,w0,w5],[w228,w3,w1,w4,w0,w5,w25],[w99,w1,w4,w2,w0,w5,w8],[w26,w99,w3,w1,w2,w0,w5],[w14,w3,w1,w4,w2,w0,w5,w96],[w26,w17,w3,w1,w2,w0,w96],[w3,w12,w4,w2,w0,w5,w96],[w13,w3,w4,w2,w0,w5,w96],[w334,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w43,w0,w5,w96],[w3,w1,w4,w2,w299,w0,w5,w96],[w3,w1,w46,w2,w0,w5],[w3,w1,w4,w215,w0,w5],[w3,w1,w4,w2,w298,w5],[w14,w17,w1,w4,w2,w0,w5,w8],[w14,w17,w6,w3,w1,w2,w0,w5],[w17,w6,w3,w1,w2,w0,w5],[w14,w17,w3,w1,w4,w39,w0,w5],[w17,w3,w1,w4,w39,w0,w5],[w26,w14,w17,w3,w1,w2,w0,w5],[w26,w14,w17,w3,w1,w2,w0],[w14,w3,w1,w4,w2,w0,w5,w8],[w14,w1,w4,w2,w0,w5,w8],[w14,w6,w3,w1,w2,w0,w5],[w6,w3,w1,w2,w0,w5],[w14,w3,w1,w4,w2,w39,w0,w5],[w14,w3,w1,w4,w39,w0,w5],[w3,w1,w4,w2,w39,w0,w5],[w3,w1,w4,w39,w0,w5],[w227,w14,w3,w1,w4,w2,w0,w5],[w14,w144,w3,w1,w4,w0,w5],[w170,w14,w3,w1,w4,w2,w0,w5],[w14,w125,w3,w1,w4,w2,w0,w5],[w14,w1,w4,w2,w20,w0,w5],[w29,w14,w1,w4,w2,w0,w5],[w16,w14,w1,w4,w2,w0,w5],[w14,w3,w28,w1,w2,w0,w5],[w14,w3,w12,w4,w2,w0,w5],[w13,w14,w3,w4,w2,w0,w5],[w34,w14,w3,w1,w2,w0,w5],[w14,w3,w1,w37,w2,w0,w5],[w26,w14,w3,w1,w2,w0,w5],[w14,w3,w1,w4,w2,w0,w5,w25],[w27,w14,w3,w1,w4,w2,w0,w5],[w14,w3,w1,w4,w2,w43,w0,w5],[w313,w14,w3,w1,w4,w2,w0,w5],[w34,w17,w1,w20,w0,w5],[w26,w17,w1,w2,w20,w0,w5],[w27,w17,w1,w4,w20,w0,w5],[w17,w1,w4,w2,w0,w5,w36],[w17,w1,w4,w2,w0,w5,w95],[w26,w29,w17,w1,w2,w0,w5],[w29,w17,w1,w4,w0,w5,w25],[w86,w3,w1,w4,w2,w0,w5,w8],[w7,w17,w1,w4,w2,w0,w5,w8],[w86,w17,w1,w4,w2,w0,w5,w8],[w86,w1,w4,w2,w0,w5,w8],[w17,w28,w1,w2,w0,w5,w8],[w34,w17,w1,w2,w0,w5,w8],[w26,w17,w1,w2,w0,w5,w8],[w67,w17,w1,w2,w0,w5,w8],[w81,w17,w1,w4,w2,w0,w5],[w17,w1,w4,w15,w0,w5],[w16,w26,w17,w1,w2,w0,w5],[w7,w3,w1,w4,w277,w2,w0,w5],[w7,w17,w6,w3,w1,w2,w0,w5],[w7,w17,w3,w1,w4,w9,w0,w5],[w17,w3,w1,w4,w9,w0,w5],[w105,w17,w3,w1,w2,w0,w5],[w34,w17,w3,w1,w0,w5,w25],[w26,w6,w3,w1,w2,w0,w5],[w26,w17,w49,w1,w2,w0,w5],[w17,w3,w49,w1,w2,w0,w5],[w26,w17,w145,w1,w2,w0,w5],[w17,w3,w1,w2,w114,w0,w5],[w117,w3,w1,w4,w2,w0,w5,w25],[w117,w3,w1,w4,w2,w0,w5],[w27,w17,w3,w1,w4,w0,w5,w25],[w27,w250,w3,w1,w4,w2,w0,w5],[w250,w3,w1,w4,w2,w0,w5],[w27,w17,w60,w1,w4,w2,w0,w5],[w17,w60,w1,w4,w2,w0,w5],[w27,w17,w3,w1,w69,w2,w0,w5],[w17,w3,w1,w69,w2,w0,w5],[w3,w1,w18,w2,w216,w0,w5],[w3,w1,w4,w216,w0,w5,w25],[w3,w1,w4,w2,w481,w0,w5],[w312,w3,w1,w4,w2,w0,w5],[w321,w3,w1,w4,w2,w0,w5],[w307,w3,w1,w4,w2,w0,w5],[w225,w3,w1,w18,w2,w0,w5],[w21,w6,w3,w1,w2,w0,w5],[w21,w3,w1,w4,w72,w0,w5],[w48,w1,w4,w74,w2,w0,w5],[w48,w6,w3,w1,w2,w0,w5],[w48,w3,w1,w4,w72,w0,w5],[w3,w1,w4,w2,w72,w0,w5],[w3,w1,w4,w72,w0,w5],[w48,w3,w417,w1,w4,w0,w5],[w48,w1,w4,w2,w20,w0,w5],[w29,w48,w1,w4,w2,w0,w5],[w48,w1,w4,w2,w0,w5,w8],[w16,w48,w1,w4,w2,w0,w5],[w48,w3,w12,w4,w2,w0,w5],[w13,w48,w3,w4,w2,w0,w5],[w48,w3,w1,w4,w2,w43,w0,w5],[w3,w1,w18,w2,w0,w5,w305],[w3,w1,w4,w2,w297,w5],[w21,w3,w1,w92,w2,w0,w5],[w67,w49,w1,w4,w2,w0,w5],[w67,w3,w1,w92,w2,w0,w5],[w3,w1,w4,w2,w473,w0,w5],[w67,w3,w12,w4,w2,w0,w5],[w67,w13,w3,w4,w2,w0,w5],[w67,w3,w1,w18,w2,w0,w5],[w67,w3,w1,w4,w2,w43,w0,w5],[w260,w1,w4,w2,w0,w5,w8],[w21,w1,w18,w2,w20,w0,w5],[w27,w21,w1,w4,w20,w0,w5],[w21,w1,w4,w2,w0,w5,w36],[w21,w1,w4,w2,w0,w5,w95],[w29,w21,w1,w18,w2,w0,w5],[w29,w21,w1,w4,w0,w5,w25],[w21,w1,w18,w2,w0,w5,w8],[w21,w1,w92,w2,w0,w5,w8],[w81,w21,w1,w4,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 335) (nx := stop_x_6) (decHints stop_P 3160 [2729274094514090720,17308142906305085470,3459294607337074884,5233239804740645344,2428287982802699589,2522893220216823843,1009087999983354290,17295440156867628545,2234681530305814322,16144003545584152816,147124417266245648,2306390430989484290,1216019387516981746,11574298506029708256,7007962347331563536,12556846519421055329,5158758145459295302,12762852872660681745,7016943782576873824,12891021109153915617,1258641296532594961,1274819630307967879,1806524074554366233,2168882417145745438,16249410978813313280,1562764569120080129,2310347905955791888,2162024693807255042,2449980050903142401,75999472090218752,15199867251068944,1191798080511414275,238133402088256992,4818905340472045825,2525397524074595413,7197329439697404338,16288960265221703219,1236766211524673025,879855740269133314,16164877023137772000,54903026741350308,2451684392010909856,9570218196205670,1360123373782326017,1159428427575591168,4891473245122859024,2607067089969766978,13190799504654881412,2604244303411039777,4746862350250026014,4468048168740586581,1235973189032411530,3449864062725304288,1253093658178228512,2355347562778787334,148935652679947838,15925013189038704605,10417072309781160944,1010413459203957472,8296208658629525572,1011215406687731456,723405323151214600,621637969012329475,17365933014240133283,3598394085392572465,1153783599617575152,15559225461971160577,3707586535460122127,17501119054362409023,13373075912570884497,12325102286903283462,7740299076363759439,14479454333721452339,16129918863337784687,3676830176874925744,1157525228523495600,16938055859692432128,13340483891072343728,16947063196686030526,229699455245550097,3208863164565501699,17357058716013101107,536825596868229901,7421016344730924807,7927193172634877747,217138190455488563,217067798044803843,54890931928892206,17917751380629728384,720787254786862312,7998408581533598471,56417041500906295,9430815799377658672,12950851744591382613,16188365332465246371,18156946896020722417,17416175883201606176,2243279233962943224,507412285099122437,9945645623758685966,1009120819807908320,521855496115128071,153369161840815886,17295847732619124832,3315158665951919373,436294073435549703,4639867605757329442,9349718388336144617,3675043132256817408,3336928091631065451,12887316287871956014,3325163587142205278,16497216094945878175,16297667414326405922,7090184392838526706,12892413712290542118,6783925783020072798,5544743134429442600,3463271472163586816,116845109825253856,2317171278464680718,63887101052395294,7721054359659913488,2494731411104345330,13622809513568375008,3530913312568709344,8071312879999979536,14334959121957192455,2315896324713022256,15050752667446876960,12601136839560145405,12114121831661944544,16156087384129702178,2368629567109870240,554239626605621264,1225838949884244334,8094640269202294528,11567214422368350432,9729831311945801736,72237222959030384,1010827249085513744,16145405764171866215,2308429106467889204,13321667640335351298,1155888023232081923,72076286557749264,4174854987133779408,16175592300650885392,16641712390097322992,1036214974356222231,1268241789026788383,614349277520171289,2162009364885275422,1288088811224998659,8133238391532809693,16074949273038429707,1005166502322502512,1241218807491461559,16074366391151259871,537300759961533552,16173271374157088606,16590739722894897215,16315989629847358977,3317498426729300225,16150190361500053521,2234067374174118418,16166216731409243403,723393645903904897,621637969012329473,1215989537479655587,792915090462150676,16154415938768330763,9944007295030943536,1158276888876094176,797472578303167250,6562149282458196747,1192065080813621297,2449977988834459664,2312000416072663296,13757389866225154,282602046920279043,531161081393983758,12751645340484251143,730322973722758922,7345899350662842238,16424874638173016074,6143438138627284752,1011238301533363716,1581573192739581955,45045481740439776,16173339127130223361,17429054557738019696,792645677431062613,225747664614916107,15370223678311751792,1156246432065260507,154605937218031840,16149380502967599934,3314981395789701136,1215989500734349601,1301751513165862160,90442532446208027,75166042287055105,75999403371790606,2162024693573028622,75999347538264321,72339215064367374,3314931904544833806,873541102027342081,2162063219613503758,572819629775003409,1238771420051976209,797913187136637707,3530834274176335999,6076485331451579153,3463321096548285307,85006547545170459,12731676906802446593,1083972684985381687,12695784853223537149,3678094750007692032,864973750474895361,798176906994315601,75065929535328736,8897708787638337806,216454463266763488,1158023247701225643,3542069902129045207,3318342851694104800,4758934874791211025,17847965344739887979,1954758923437935394,12745910574179842850,12829393685923901223,795768206378003232,3452891125234524757,157345727994926002,39132847260574270,4476824183041302274,1236766833804087577,1215990453948649474,3968480658319081728,16184580335104757761,16145598942137749808,1153834132404782406,11187516647871224577,12889953833435837451,2355631716252654368,801840403790426747,796619530977377106,2161922516535479826,1216108174709361419,16146000606172426000,238128942823223351,3521833463769587729,72266213502542013,11236535908701560848,1157479942646139327,1158025300427149792,16155013159082555616,125464176647200784,11233963181965536769,17717194404205243905,220922807383488269,260076002291351870,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w21,w1,w4,w15,w0,w5],[w16,w21,w1,w18,w2,w0,w5],[w21,w3,w1,w4,w9,w0,w5],[w3,w1,w18,w46,w2,w0,w5],[w21,w1,w18,w74,w2,w0,w5],[w97,w21,w1,w18,w2,w0,w5],[w381,w3,w1,w4,w2,w0,w5],[w21,w3,w1,w111,w2,w0,w5],[w380,w3,w1,w4,w2,w0,w5],[w21,w60,w1,w4,w2,w0,w5],[w3,w1,w4,w133,w20,w0,w5],[w29,w7,w1,w4,w20,w0,w5],[w29,w3,w1,w4,w0,w5,w36],[w27,w35,w1,w4,w20,w0,w5],[w35,w1,w4,w2,w0,w5,w36],[w81,w3,w1,w4,w20,w0,w5],[w6,w3,w1,w2,w20,w0,w5],[w3,w1,w4,w9,w20,w0,w5],[w7,w1,w79,w2,w20,w0,w5],[w7,w6,w1,w4,w2,w20,w0,w5],[w7,w6,w1,w2,w20,w0,w5],[w6,w1,w4,w2,w20,w0,w5],[w6,w1,w2,w20,w0,w5],[w7,w1,w4,w9,w20,w0,w5],[w7,w1,w4,w2,w0,w5,w36],[w34,w7,w1,w4,w20,w0,w5],[w27,w7,w1,w4,w20,w0,w5],[w158,w7,w1,w4,w2,w0,w5],[w107,w3,w1,w4,w20,w0,w5],[w34,w3,w1,w18,w20,w0,w5],[w34,w3,w1,w4,w0,w5,w36],[w3,w1,w4,w2,w0,w5,w518],[w349,w3,w1,w4,w2,w0,w5],[w26,w3,w1,w272,w2,w0,w5],[w3,w1,w4,w2,w220,w0,w5],[w49,w1,w4,w2,w20,w0,w5],[w3,w1,w4,w114,w20,w0,w5],[w3,w1,w4,w2,w217,w0,w5],[w27,w60,w1,w4,w20,w0,w5],[w27,w89,w1,w4,w20,w0,w5],[w3,w1,w69,w4,w20,w0,w5],[w27,w3,w1,w4,w0,w5,w36],[w27,w3,w1,w4,w15,w0,w5],[w3,w1,w4,w15,w0,w5],[w158,w27,w3,w1,w4,w0,w5],[w61,w1,w4,w2,w0,w5,w36],[w3,w1,w448,w4,w2,w0,w5],[w81,w3,w1,w4,w0,w5,w36],[w3,w1,w445,w2,w0,w5],[w3,w1,w4,w2,w503,w5],[w3,w1,w78,w2,w20,w0,w5],[w80,w60,w1,w4,w2,w0,w5],[w80,w3,w1,w450,w2,w0,w5],[w80,w3,w1,w78,w2,w0,w5],[w3,w1,w78,w4,w2,w0,w5],[w3,w1,w78,w2,w0,w5],[w80,w3,w1,w4,w9,w0,w5],[w3,w1,w4,w9,w0,w5],[w3,w1,w443,w4,w2,w0,w5],[w311,w3,w1,w4,w2,w0,w5],[w3,w1,w178,w18,w2,w0,w5],[w3,w1,w178,w4,w0,w5,w25],[w138,w3,w1,w4,w0,w5,w25],[w29,w3,w1,w4,w0,w95,w25],[w35,w1,w4,w2,w0,w5,w95],[w7,w1,w4,w2,w0,w5,w95],[w3,w1,w446,w4,w2,w0,w5],[w3,w1,w274,w2,w0,w5],[w3,w1,w4,w2,w301,w5],[w120,w7,w1,w4,w2,w0,w5],[w29,w3,w1,w4,w9,w0,w5],[w29,w3,w1,w4,w133,w0,w25],[w324,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w133,w9,w0,w5],[w3,w1,w4,w133,w0,w5,w25],[w29,w35,w1,w4,w0,w5,w25],[w29,w6,w3,w1,w2,w0,w5],[w7,w124,w1,w4,w2,w0,w5],[w29,w7,w1,w79,w2,w0,w5],[w29,w7,w6,w1,w4,w2,w0,w5],[w29,w7,w6,w1,w2,w0,w5],[w29,w6,w1,w4,w2,w0,w5],[w29,w6,w1,w2,w0,w5],[w29,w7,w1,w4,w9,w0,w5],[w29,w7,w1,w4,w0,w5,w25],[w3,w1,w4,w451,w2,w0,w5],[w29,w3,w1,w4,w136,w0,w5],[w326,w3,w1,w4,w2,w0,w5],[w29,w49,w1,w4,w2,w0,w5],[w3,w1,w4,w9,w0,w5,w25],[w29,w146,w1,w4,w0,w5,w25],[w29,w61,w3,w1,w4,w0,w5],[w29,w61,w1,w4,w0,w5,w25],[w35,w1,w4,w15,w0,w5],[w192,w1,w4,w2,w0,w5,w8],[w192,w3,w1,w18,w2,w0,w5],[w27,w3,w1,w4,w290,w0,w5],[w6,w35,w3,w1,w2,w0,w5],[w35,w3,w1,w4,w9,w0,w5],[w7,w35,w1,w4,w2,w0,w8],[w7,w6,w35,w3,w1,w2,w0],[w7,w35,w3,w1,w4,w9,w0],[w23,w3,w1,w4,w2,w0,w5],[w23,w3,w1,w4,w2,w0,w8],[w23,w3,w1,w4,w2,w0],[w23,w35,w1,w4,w2,w0,w5],[w23,w1,w4,w2,w0,w5,w8],[w23,w1,w4,w2,w0,w5],[w35,w50,w1,w4,w2,w0,w5,w8],[w35,w50,w1,w4,w2,w0,w8],[w85,w35,w1,w4,w2,w0,w8],[w35,w148,w1,w4,w2,w0,w5,w8],[w81,w35,w1,w4,w2,w0,w5],[w35,w1,w177,w4,w2,w0,w5],[w35,w3,w1,w4,w104,w0,w5],[w35,w1,w4,w74,w2,w0,w5],[w35,w60,w1,w4,w2,w0,w5],[w3,w66,w4,w2,w0,w5,w8],[w3,w1,w46,w2,w0,w5,w8],[w3,w1,w4,w15,w0,w5,w8],[w3,w1,w4,w2,w55,w5,w8],[w16,w7,w1,w4,w2,w0,w8],[w6,w3,w1,w4,w2,w0,w5,w8],[w6,w3,w1,w2,w0,w5,w8],[w3,w1,w4,w9,w0,w5,w8],[w7,w3,w1,w92,w4,w2,w0,w5],[w7,w77,w1,w4,w2,w0,w5,w8],[w7,w1,w79,w2,w0,w5,w8],[w7,w6,w1,w4,w2,w0,w5,w8],[w7,w6,w1,w2,w0,w5,w8],[w6,w1,w4,w2,w0,w5,w8],[w6,w1,w2,w0,w5,w8],[w7,w1,w4,w9,w0,w5,w8],[w7,w64,w1,w4,w0,w5,w8],[w7,w28,w1,w4,w2,w0,w5,w8],[w7,w50,w1,w4,w2,w0,w5,w8],[w7,w148,w1,w4,w2,w0,w5,w8],[w81,w7,w1,w4,w2,w0,w5],[w3,w28,w1,w18,w2,w0,w5,w8],[w3,w28,w1,w92,w2,w0,w5,w8],[w3,w28,w1,w92,w2,w0,w5],[w3,w1,w4,w104,w0,w5,w8],[w128,w1,w4,w2,w0,w5,w8],[w253,w1,w4,w2,w0,w5,w8],[w3,w1,w4,w495,w0,w5,w8],[w330,w3,w1,w4,w2,w0,w5],[w34,w3,w1,w92,w2,w0,w5],[w49,w1,w4,w2,w0,w5,w8],[w145,w1,w4,w2,w0,w5,w8],[w26,w3,w1,w92,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 335) (nx := stop_x_6) (decHints stop_P 3314 [6996691845683215840,3315231147263391456,2440971755375823031,72340228672658946,18068161334612132097,81632585440952747,5620789212191253038,5031447112977163,1157427453045507887,1215985098003846165,1153115774901029650,2162010395942851040,90442532261661441,75166317148184878,11239224686825004545,2473904323860446721,2162024698418827488,589691175991238753,9358497763892006401,1153203164536676832,1216031273301084688,1768243401218207968,3710702291231834128,117376177919854752,11749329637586501902,1228920884891227104,770116640088064768,220694042946601712,1166679285483634960,72078347589390352,78496926853518608,1215989495888741280,81311156375956225,3315353971636170800,3460742535507411203,1214582257873847211,1814687912454883827,4228890285405481729,1241499507000408755,9585572670672912,12321984348822372475,8105080419231723744,2368747200901668880,7850683103060031408,904959650492846336,5734472181533916595,17374246688918058937,3475284139067834893,1157604268822956367,1823697272866156304,76808076825335729,1168450780865239595,3418760986563431171,3980405110796583193,216227620576114111,217438333117334302,261455257081487886,220803057507827760,733929375967952703,1157473255114297361,85022207264390928,9944807800429211664,231091162321006816,14051287877450522672,216230919678213050,3459363611036331056,6862926193629344224,3475094240449728003,2385357512876009184,512852171807551712,16186543020538097835,1009107447962968193,12758135896767844593,1360105641909886464,16165661857260241680,80503085038841876,3459345132733718699,224618397376157168,72078348493316113,1288051346981606160,17658967348456994000,80513598900379561,32431461279800080,14753821035311664323,3317080346907906051,6156429151169802247,512855435095780685,1670286545392242183,2164039217384836142,16145556623834882817,6995847403568164991,5766229311562461152,1504381496876603104,3593888018738504074,3536271233594414527,1202654663213866497,1153119281175638752,16245011745044903936,1362523661034310850,792081655282000001,1270067736203159720,76564560940499210,224618200462064143,8133797799482425601,1805965251024461215,66447957655466004,2093924920783600207,10092761799185195227,51023137212173312,16173025164476342448,72339139613884597,8120272706952102145,17343565358567719095,12696506132862852048,72905347836611440,1237108971331983555,12799527035423752384,85006546819133452,3134508299899175169,1237130396709337139,14627980804420022392,4891086339908383651,2368906628204471621,4706593667416186910,16146004860588862977,1009384664177188932,854511154140940033,373243545882397648,2164155554371537438,72075190536379912,1594962497963428001,1271694109572145632,6079299927468659424,4468100992543623508,6995847381277216770,16288110287169531872,1162229982899343715,1153218438231885599,9259647270742222832,3665982944652038880,3521867766238425091,16155596328931045379,3472853665044241954,14664620543158845696,3459789031259440939,14643220865690451457,1768273151684365827,10417072276052697114,3459661921737777376,3467807861716869168,1233406730952581680,3679722593775206047,216454463538150657,17298924312197083307,16278809717470597405,3714611183835754497,1286776052523350704,40534736869815776,505255288402477609,13271836561272488176,12927565850927563274,554549341844257175,10531893885259837232,2158071953719811035,18010794527467155537,261455674432434657,1014175305630399664,197229159281401335,16320484458736584574,774632561450892801,4470872401780092419,3614103646077207380,16189036588846743568,1157952939375985185,1185423142062639955,16186250086040419504,414628070918520855,72075190797983872,1287872130946503562,359728029680800166,18304336856191209279,1811011103965123074,1288049147501216001,80502943133995232,16145651186657189922,76807555306621488,72389650861416238,72354471304302081,72076290047410478,1226685616389982368,6557555526921486864,9295758389737816321,72209330948079632,2157244975888272897,149201394479403121,75999349364031854,2383070532986872078,2378183306606805248,1288065856198545762,16142290850132395542,11386192802581975568,72424838152654849,8205876701389980014,15068465873131672031,1225574972156416479,17370979642252464246,17301650087138693548,441879782241616413,16073936553793144307,17308184392400705825,18216886955128365597,74030126991806940,2386382095020732448,1859821048831163855,9286290550246870513,9301771673876731497,16239991804912864792,152545204233571824,4074128049367483907,10309127769381157377,3767337178791686498,1216115451931146286,85006740082460207,2454483650148338206,5621074147877655649,1332509211466277121,7074942877924598034,1159078911766562321,148937748623988258,122424091426554126,12688643262384185870,2259417260606947584,1239016645521755920,1016457886937788895,74610024331293151,1238894526686502387,8295058213755162685,2157225527456829740,9795618409642856835,13262523521863348550,3095968626379555039,6859290641524791056,2169540659037286685,17800198118918896731,14353952552444196759,65039922712001659,2160653821401884144,5400356643460297476,4746748863348023057,17370752368608801587,14104205243554324275,2158096336416740155,17418816961069038692,4409540767242727205,2198002805916218081,16157493446814404115,1508872932281275154,3734404665243325254,3703117740537548304,10708168026944781568,8439183922548498784,817250575693591829,3764054148807694777,3946052338598496084,1153168898503931667,77438690136488369,5636006449430724878,12818162870130064539,235122993921442609,219281367785153283,16145408022806397710,1166434640001544369,16073643942788275143,224642395681978433,5099540870922542,49842034848674529,285936414]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w3,w1,w4,w2,w499,w0,w5],[w146,w1,w4,w2,w0,w5,w8],[w61,w1,w4,w2,w0,w5,w8],[w81,w3,w1,w4,w0,w5,w25],[w3,w1,w442,w4,w2,w0,w5],[w3,w90,w112,w2,w0,w5],[w3,w90,w46,w2,w0,w5],[w3,w90,w4,w15,w0,w5],[w3,w90,w4,w2,w55,w5],[w16,w7,w90,w4,w2,w0,w5],[w3,w66,w46,w2,w0,w5],[w3,w66,w4,w15,w0,w5],[w3,w66,w4,w113,w0,w5],[w3,w66,w4,w2,w55,w5],[w16,w7,w66,w4,w2,w0,w5],[w7,w3,w66,w4,w2,w0,w5],[w3,w66,w4,w2,w0,w5,w25],[w27,w3,w66,w4,w2,w0,w5],[w3,w1,w112,w15,w0,w5],[w3,w1,w112,w113,w0,w5],[w3,w1,w112,w2,w55,w5],[w16,w7,w1,w112,w2,w0,w5],[w3,w1,w46,w15,w0,w5],[w3,w1,w46,w113,w0,w5],[w3,w1,w46,w2,w55,w5],[w16,w7,w1,w46,w2,w0,w5],[w26,w3,w1,w46,w2,w0,w5],[w7,w3,w1,w46,w2,w0,w5],[w3,w50,w1,w46,w2,w0,w5],[w85,w3,w1,w46,w2,w0,w5],[w67,w3,w1,w46,w2,w0,w5],[w3,w1,w46,w2,w0,w5,w25],[w27,w3,w1,w46,w2,w0,w5],[w3,w1,w4,w15,w55,w5],[w16,w7,w1,w4,w15,w0,w5],[w7,w1,w4,w2,w15,w0,w5],[w3,w1,w4,w15,w0,w5,w25],[w7,w3,w1,w4,w15,w0,w5],[w7,w1,w4,w15,w0,w5],[w3,w50,w1,w4,w15,w0,w5],[w85,w3,w1,w4,w15,w0,w5],[w3,w1,w18,w4,w15,w0,w5],[w26,w3,w1,w4,w15,w0,w5],[w3,w1,w4,w15,w0,w5,w36],[w3,w1,w4,w113,w55,w5],[w16,w7,w1,w4,w113,w0,w5],[w16,w7,w1,w4,w2,w55,w5],[w7,w3,w1,w4,w2,w55,w5],[w3,w430,w4,w2,w55,w5],[w364,w3,w4,w2,w55,w5],[w3,w1,w18,w4,w2,w55,w5],[w26,w3,w1,w4,w2,w55,w5],[w3,w1,w4,w2,w55,w5,w25],[w27,w3,w1,w4,w2,w55,w5],[w16,w6,w3,w1,w2,w0,w5],[w16,w3,w1,w4,w9,w0,w5],[w7,w23,w3,w1,w4,w2,w0],[w16,w7,w6,w3,w1,w2,w0],[w16,w7,w3,w1,w4,w9,w0],[w16,w23,w1,w4,w2,w0,w5],[w7,w23,w1,w4,w2,w0,w5],[w16,w7,w77,w1,w4,w2,w0,w5],[w16,w7,w1,w79,w2,w0,w5],[w16,w7,w6,w1,w4,w2,w0,w5],[w16,w7,w6,w1,w2,w0,w5],[w16,w6,w1,w4,w2,w0,w5],[w16,w6,w1,w2,w0,w5],[w16,w7,w1,w4,w9,w0,w5],[w16,w7,w64,w1,w4,w0,w5],[w16,w7,w50,w1,w4,w2,w0,w5],[w16,w3,w1,w4,w104,w0,w5],[w16,w128,w1,w4,w2,w0,w5],[w16,w49,w1,w4,w2,w0,w5],[w16,w61,w1,w4,w2,w0,w5],[w7,w1,w177,w4,w2,w0,w5],[w7,w3,w262,w1,w2,w0,w5],[w7,w3,w1,w4,w283,w0,w5],[w191,w6,w3,w1,w2,w0,w5],[w191,w3,w1,w4,w9,w0,w5],[w7,w77,w6,w3,w1,w2,w0,w5],[w77,w6,w3,w1,w2,w0,w5],[w7,w77,w3,w1,w4,w9,w0,w5],[w77,w3,w1,w4,w9,w0,w5],[w7,w1,w4,w74,w2,w0,w5],[w7,w3,w1,w4,w72,w0,w5],[w48,w3,w1,w4,w9,w0,w5],[w48,w64,w3,w1,w4,w0,w5],[w7,w3,w1,w79,w9,w0,w5],[w3,w1,w79,w2,w9,w0,w5],[w3,w1,w79,w9,w0,w5],[w80,w3,w1,w79,w2,w0,w5],[w7,w64,w3,w1,w79,w0,w5],[w64,w3,w1,w79,w0,w5],[w7,w6,w3,w1,w4,w9,w0,w5],[w6,w3,w1,w4,w2,w9,w0,w5],[w6,w3,w1,w4,w9,w0,w5],[w80,w6,w3,w1,w4,w2,w0,w5],[w7,w6,w64,w3,w1,w4,w0,w5],[w6,w64,w3,w1,w4,w0,w5],[w7,w6,w3,w28,w1,w2,w0,w5],[w7,w6,w3,w1,w18,w2,w0,w5],[w7,w6,w3,w1,w9,w0,w5],[w6,w3,w1,w2,w9,w0,w5],[w6,w3,w1,w9,w0,w5],[w80,w6,w3,w1,w2,w0,w5],[w7,w6,w64,w3,w1,w0,w5],[w6,w64,w3,w1,w0,w5],[w7,w171,w6,w3,w1,w2,w0,w5],[w168,w7,w6,w3,w1,w2,w0,w5],[w7,w99,w6,w3,w1,w2,w0,w5],[w7,w14,w6,w3,w1,w2,w0,w5],[w7,w6,w3,w50,w1,w2,w0,w5],[w3,w1,w4,w2,w289,w0,w5],[w121,w3,w1,w4,w2,w0,w5],[w6,w3,w28,w1,w2,w0,w5],[w34,w6,w3,w1,w2,w0,w5],[w6,w3,w1,w18,w2,w0,w5],[w6,w3,w1,w4,w2,w0,w5,w25],[w27,w6,w3,w1,w4,w2,w0,w5],[w6,w3,w49,w1,w2,w0,w5],[w67,w6,w3,w1,w2,w0,w5],[w171,w6,w3,w1,w2,w0,w5],[w168,w6,w3,w1,w2,w0,w5],[w6,w3,w1,w2,w289,w0,w5],[w121,w6,w3,w1,w2,w0,w5],[w99,w6,w3,w1,w2,w0,w5],[w106,w6,w3,w1,w2,w0,w5],[w6,w3,w50,w1,w2,w0,w5],[w85,w6,w3,w1,w2,w0,w5],[w6,w3,w1,w2,w0,w5,w25],[w27,w6,w3,w1,w2,w0,w5],[w7,w3,w1,w110,w4,w2,w0,w5],[w7,w1,w4,w9,w0,w5,w36],[w7,w3,w28,w1,w4,w9,w0,w5],[w7,w3,w206,w1,w4,w9,w0,w5],[w7,w3,w50,w1,w4,w9,w0,w5],[w7,w3,w1,w110,w4,w9,w0,w5],[w7,w3,w1,w18,w4,w9,w0,w5],[w34,w3,w1,w4,w9,w0,w5],[w3,w1,w110,w4,w2,w0,w5],[w27,w3,w1,w4,w9,w0,w5],[w3,w1,w4,w9,w0,w5,w36],[w61,w3,w1,w4,w9,w0,w5],[w3,w28,w1,w4,w9,w0,w5],[w3,w206,w1,w4,w9,w0,w5],[w323,w3,w1,w4,w9,w0,w5],[w3,w50,w1,w4,w9,w0,w5],[w85,w3,w1,w4,w9,w0,w5],[w3,w1,w110,w4,w9,w0,w5],[w121,w3,w1,w4,w9,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 335) (nx := stop_x_6) (decHints stop_P 3724 [5622664648672162784,1158797510059426563,4746636644445202207,1026030029026369050,3697983141761465655,16244730219545611319,795822481029188804,506441683459321347,215616503920332286,6995847381277221138,3388393579496878048,215616503920352781,6995847381277221138,14131716196938035168,72078350858969184,936188112761864671,2382970442879165410,4478232674849284064,18303210665526976790,1297878944651141642,16168228593328971809,16168040245614420015,16069125026517097969,294440495686357073,167159856616112430,2306157473836376350,16168226720231327250,3738024086539919412,11664501306115884086,6774348282849001736,2382970442879165410,3449864062725312480,1253093666768163104,5899451771100790278,1153253571376922116,17320809128758704880,3449864062725644426,1253093658178228512,2364354762033528326,148935652679947838,1360239867513347569,72656690867011840,16146214529079839407,75999489755845138,1184761093921202529,5621075152904461808,16213241370484285441,16084200388027291232,8025170895096527697,614197530727757462,1301561213097218065,3537033689531554735,1302349640613146369,1768229574696640002,1878019599759335704,80510872230830362,11529500406411469347,7197418563060497923,16073383431328630289,4746618142017458001,625734280649051662,4726740370125342,17307335708206857985,11543603268134376989,1432165576570195464,437280860420379616,149077550357676878,7052356838667718672,16150226151650820355,4749959335251984,15127949717731868706,17825774931537174000,11969990606242940445,652471430248877825,17735937273993834592,8079494979088461748,1275911780123672592,10456988251932655874,2157233239922313472,17525360400791446230,8205295763851769373,1158277226115891472,2818673792590638866,17429161417751224598,3314968224506409201,17298327328406766050,1360114670045771549,1306340803548676626,1263435825359623648,149077288582073862,215616503920332030,5710006264672559378,96578833909616139,12627537491336897038,8583280416365088268,1360194156724620801,1288305402404347376,9570217946382866,2930295794300554785,9980507343946652454,2189420251620449066,7592508092479238114,2162257983329929575,3315090647291072002,11544661063326769441,11601569522439819656,3463796443334967825,13092491953384065570,9048259902802276357,16156133633628109056,9736204055203547824,85006547276599312,13267043893224869889,16144294167342710786,12898509388081602032,16145680615785340930,117095276641911056,8205278343274565648,2387222311986987274,8205294784325148688,17366478414218894858,1153211844796659485,6920979155005802666,16072788869812979375,16072800964440885073,16077864352926925937,3315101156572726897,17298844167310475298,584904391166846749,2890730492051452688,16082601660397777185,2158492916196973153,9358275645319274328,6205384008862134534,17447191325941240544,16073636242141476637,279634522879692929,9358252454717626640,305983196151873815,604009557374485488,2162335853498603310,553732678743425538,17946072518600881167,16075068881655301405,17439470334762748257,18143647301533376579,4679296097072421184,4540526433079950370,1837995605979448308,2383599578448404625,11969990763808415505,17294279998183536353,2890731529164499213,17298572534194851584,12643009121751173149,4842867009766563326,1025503360309281588,1960029474809504572,4819283430958641947,16101741988439854612,72363859297507969,1360147689186701118,9155819288488328961,17298327465817488899,3521966654328256541,17775955123660660240,3563744444713537975,6560355991087546593,12903332030536827281,7718627762506894109,7715022477566468477,13907961359269528031,1348460719189859094,2158086698649457049,2270340956021592552,1237098018192298766,1527239371793694912,5272356296405933850,6560578183118264447,2480079524776186000,1255234897262580191,9037431555181501403,9806902592034864491,12911868510922146064,1346875601062634178,1347353311563663489,17294122598636058382,1153223962946128157,12754405324700323598,1202775572427638768,8727396639562534015,17348195721435189727,761635115047622941,2058672490849309456,1923060195409268928,1015482207837387546,11033239374586417375,220692939288809696,4626162253210644737,216575268061509939,1158234560325157123,869212389257515744,17492984665947769856,1355319540402032624,54056402674060785,5417359272509703,90512905047449359,11885015639276650923,1004615047206410831,3317551043527246169,2024647352742375425,1789582838101580941,3315546531730753745,13523628816269543,3111988522698063889,13907371964289094111,17950769664489511408,1881924797346810892,881049597008585183,16069055764817185932,3094184101960226209,12284414450126781953,16694852271879217275,10491117744197499649,6563716613887881393,7646532757742542592,16077201777213096129,16222231441834185105,12914830659485294896,14930428866758127626,12912289831760105496,1286776682450694970,3684661587546387371,13232102423114936321,11664098371762519485,12258219909368783097,1377452434739289873,16252385011323318895,15716983772793656816,15820260525592271667,3607342696535814671,16180326394449965964,17516383041228763408,13312942933071175968,12770784753229041165,1166714380158622493,8863383147532487696,2157505827414178779,3472328823711399947,1157442765411323952,8902731461709202351,8868024013781130107,410244805486862153,15819489586674675521,11664053250265116763,801072981401006086,133719646190918416,12816995769116486619,556112310790302513,1959069665494479662,2522863803953972002,3509113397715009714,6165807588881522736,691295374770462731,13335452693862298382,3473366100718742416,14038633990336736,795733058902941730,807004228169240835,17801637997292093451,795895480660685067,16154658201798378288,16081792421912577905,16145417242740458913,220703966991949329,35039309569594383,797717757900722401,795748661580992992,793531195651592345,811838832617982754,1145594048652315545,12686932198258946228,7768975605192917168,15810899191765682433,61760813907324891,63903305241210891,3709694590277857537,3463564994740953723,220677146797108025,14919915439512400654,13763018272658890294,25616431266203904,3611969312448970905,2453952585879565275,15810741019352306651,7714907416089563187,15784576498170268543,3940669018984239067,17448839073169256927,10455629263390993181,85686109669492145,7715001381653704993,16238590489355948507,661766366592884528,1255338318366861297,149054276181703353,225076485860406046,13989044019762082271,15820075750476943368,16244501932148789264,17522149437895503729,4003479586444638477,877104137439679249,14033972983166374367,12687397898914766322,2013537748982612674,8579403598327214467,2163716056491163761,3472521809483399939,11664378820925853744,8071307100465425923,530869648872046784,228337999669301552,1156496717491790192,1225825104142974129,1353207962770989373,1009148878844802945,3105247408722876303,12817168801791524881,3463514480474460172,14645057135349302033,3659315471250948115,14524354720255512051,3111002217022091538,3531104470582635308,2160217953348354755,194437857581018107,17555281417719197713,3110923076210002973,12404175024427059,18060214630817803052,3110917703129898013,1346858932532707608,1351606666270017280,1157450496368913438,4331891607337639415,12059546818874491359,3463550070317515127,7790650811833592888,10096498351679615232,61082120195]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w3,w1,w18,w4,w9,w0,w5],[w26,w3,w1,w4,w9,w0,w5],[w138,w3,w1,w4,w9,w0,w5],[w7,w60,w1,w4,w2,w0,w5],[w7,w3,w1,w78,w4,w2,w0,w5],[w7,w3,w1,w78,w2,w0,w5],[w7,w64,w3,w1,w18,w4,w0,w5],[w7,w3,w28,w1,w18,w2,w0,w5],[w122,w7,w1,w4,w2,w0,w5],[w7,w3,w1,w4,w104,w0,w5],[w97,w7,w1,w4,w2,w0,w5],[w7,w3,w1,w111,w4,w2,w0,w5],[w7,w89,w1,w4,w2,w0,w5],[w7,w3,w1,w69,w4,w2,w0,w5],[w3,w1,w439,w4,w2,w0,w5],[w310,w3,w1,w4,w2,w0,w5],[w3,w1,w268,w18,w2,w0,w5],[w3,w1,w4,w2,w0,w5,w514],[w3,w1,w209,w4,w2,w0,w5],[w3,w1,w18,w2,w0,w5,w306],[w3,w1,w4,w2,w300,w5],[w3,w1,w4,w104,w497,w0,w5],[w318,w3,w1,w4,w104,w0,w5],[w126,w3,w128,w1,w2,w0,w5],[w126,w3,w1,w2,w0,w5],[w3,w414,w1,w4,w2,w0,w5],[w309,w3,w1,w4,w2,w0,w5],[w3,w199,w1,w18,w2,w0,w5],[w3,w1,w4,w2,w0,w5,w517],[w390,w3,w1,w4,w2,w0,w5],[w197,w3,w1,w4,w0,w5,w25],[w3,w415,w1,w4,w2,w0,w5],[w107,w3,w1,w69,w2,w0,w5],[w107,w3,w1,w4,w136,w0,w5],[w107,w3,w1,w4,w0,w5,w25],[w3,w1,w18,w2,w0,w5,w304],[w3,w1,w4,w2,w296,w5],[w3,w411,w1,w4,w2,w0,w5],[w105,w3,w1,w111,w2,w0,w5],[w105,w3,w1,w4,w114,w0,w5],[w105,w3,w1,w18,w2,w0,w5],[w3,w1,w4,w281,w0,w5,w25],[w34,w3,w1,w18,w136,w0,w5],[w34,w3,w1,w18,w0,w5,w25],[w34,w61,w3,w1,w4,w0,w5],[w34,w3,w1,w111,w0,w5,w25],[w99,w1,w4,w74,w2,w0,w5],[w3,w12,w4,w74,w2,w0,w5],[w13,w3,w4,w74,w2,w0,w5],[w332,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w74,w2,w43,w0,w5],[w3,w1,w18,w4,w131,w0,w5],[w97,w48,w1,w4,w2,w0,w5],[w26,w97,w3,w1,w2,w0,w5],[w3,w1,w4,w131,w0,w5],[w3,w1,w18,w4,w72,w0,w5],[w3,w49,w1,w18,w2,w0,w5],[w3,w1,w18,w2,w114,w0,w5],[w385,w3,w1,w4,w2,w0,w5],[w27,w3,w1,w4,w136,w0,w5],[w3,w1,w69,w18,w2,w0,w5],[w61,w3,w1,w18,w4,w2,w0,w5],[w3,w60,w1,w18,w4,w2,w0,w5],[w26,w3,w1,w4,w215,w0,w5],[w26,w3,w1,w4,w2,w298,w5],[w183,w49,w1,w4,w2,w0,w5],[w325,w3,w1,w4,w2,w0,w5],[w3,w49,w12,w4,w2,w0,w5],[w13,w3,w49,w4,w2,w0,w5],[w3,w49,w1,w4,w2,w43,w0,w5],[w67,w145,w1,w4,w2,w0,w5],[w383,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w114,w0,w5,w25],[w26,w3,w1,w111,w2,w0,w5],[w146,w1,w4,w2,w0,w5,w36],[w3,w431,w4,w2,w0,w5,w25],[w3,w1,w274,w2,w0,w5,w25],[w3,w1,w4,w2,w301,w5,w25],[w120,w61,w1,w4,w2,w0,w5],[w53,w3,w1,w4,w2,w0,w5,w25],[w53,w3,w1,w2,w0,w5,w25],[w61,w3,w1,w111,w4,w2,w0,w5],[w27,w61,w3,w1,w4,w0,w5],[w61,w3,w1,w462,w2,w0,w5],[w61,w53,w3,w1,w4,w2,w0,w5],[w61,w53,w3,w1,w2,w0,w5],[w53,w3,w1,w4,w2,w0,w5],[w53,w3,w1,w2,w0,w5],[w3,w1,w4,w465,w2,w0,w5],[w89,w3,w1,w4,w0,w5,w25],[w3,w1,w69,w4,w0,w5,w25],[w138,w60,w1,w4,w2,w0,w5],[w3,w60,w1,w69,w4,w2,w0,w5],[w27,w196,w3,w1,w4,w2,w0,w5],[w196,w3,w60,w1,w4,w2,w0,w5],[w196,w3,w1,w4,w2,w0,w5],[w27,w3,w1,w78,w2,w0,w5],[w80,w89,w1,w4,w2,w0,w5],[w3,w1,w4,w464,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 335) (nx := stop_x_6) (decHints stop_P 2112 [16941970563961589776,1257290180018839031,3675071967886508087,9061769120910721503,1373605663485264144,18166941523151806234,15122823670529053151,85014273476984849,16145719161493064202,3601223792856075792,16158138108572925969,15788970349163118609,1594046693621436896,1166714380041169665,5260621277375990800,16070727396637138692,12816963356596241105,2306441263608618753,17776609617404825138,3946001011283548957,17569068824097317659,1009088122722574369,2333111381823758815,74040211088089090,3958726409060552195,4467889693030413280,13839632990038591243,16222277032733575575,16145757667503116544,8133812166400870160,1153169177680789985,3557032228160094281,16163722675984851436,16150493566291022117,16071044551009967602,10672985767189285073,3549189728841764372,10489325405312250348,10583900652078995225,1275337949242956151,15122937566693915025,12903150599284551961,9287355873581183249,3761477054849045300,6260966867652006131,7812652676028842805,3712060596164434739,1373950898635572495,16216088698380435777,3678084377722608450,1489879973075225467,1015870806310982420,4486486942243820975,3678094808587519195,1518942331395293969,16148937395286423008,1360104684718920977,4962986343641651986,1157073311279051232,6774840190283291789,229125257592578322,16155016457839894576,15122859813172797488,1446464793430597132,14394032252263981077,3678045834352733703,3458961386652285696,12409443720694378675,2057368824877101792,1063377333594752004,16262744407869870559,11388989790243369236,5854701368645456155,2162045697540141073,1216201632375733372,1013328267242900243,16159725850505326087,4467765108366054160,13488333879041101059,49736622694675424,4470600045065931632,12406865515639450675,3472328102649208323,4180110869090284256,8915653039913447648,2348362025257001018,16328677863607763202,13014070941520371889,12861251151551849113,3445780563827322401,6421554773264799125,2163384062624879074,16148538478720729939,2319303088851942454,17428946079788695824,3315531174459830386,17343365523703726562,72073115812818205,288549294771531787,2378060032942927888,2157329637759259872,3449866399187853389,826141211672714784,8119993912295208715,1225278649850136331,90374435049009168,560628892632695824,290261963114668318,294159015921524240,2381842077838934318,16175657739469324721,16146374311962218544,5554372251528240,1009000604874768401,518889292799087409,1167276827390904176,2162539119002070529,2440987424424300897,1302349640612765714,4475998715846467074,3315460623603266016,1288103517692764177,3460954499929809456,16327223078374023184,2865533371336105456,12861251163631248107,1005002067123338785,2493122078759056041,14020864467713253899,16309728460679605031,17445555246397990853,2513030452902710813,2390849749328924690,1225261103972221361,1662170405186769152,4800472330489102,1014169806742548705,94013813416910859,1166679186855566833,5622200188441845776,242633704663485955,1157671621941598346,437280860511674650,1009388649689514830,1215979543901117937,621743137460519168,12686652496999292419,1287801765520015418,7934763155007275286,12383511236364249905,5620687054836924675,3534768327618467595,12938311709944061424,1158195522854326284,1215985098003846169,5738975914493013010,12816963163320946186,12811035669815800587,1157929908703386397,3522160911187493131,16145750725623460625,50138498490193217,12817259979904583550,792932605886466816,8456357633788891,12730268840691113457,16071730646528036874,795884631440235393,3463321099839803099,5842312281270718860,3738007557992643708,76003813748650464,16425156201422909710,15218460103622647671,2158084047779156084,16174782521919332526,74031265695072433,805582780621521153,3108322423081762,16069720464443899915,3537348867733011425,75919908072375051,16275730879796342833,4696700952738459707,80513598795269393,128867965742]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 549 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w3,w1,w4,w134,w0,w5],[w3,w1,w4,w2,w0,w5,w516],[w245,w3,w1,w4,w2,w0,w5],[w83,w3,w1,w4,w2,w0,w5,w8],[w7,w83,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w0,w5,w515],[w3,w422,w1,w4,w2,w0,w5],[w42,w3,w1,w4,w2,w0,w5,w8],[w42,w7,w3,w1,w4,w2,w0,w5],[w21,w17,w3,w1,w2,w0,w5],[w3,w1,w4,w2,w288,w0,w5],[w228,w3,w1,w4,w2,w0,w5],[w99,w3,w1,w4,w2,w0,w5],[w17,w3,w1,w4,w2,w0,w5,w96],[w3,w1,w4,w2,w0,w5,w96],[w183,w3,w1,w4,w2,w0,w5],[w14,w17,w3,w1,w4,w2,w0,w5],[w14,w3,w1,w4,w2,w0,w5],[w17,w1,w4,w2,w20,w0,w5],[w29,w17,w1,w4,w2,w0,w5],[w17,w3,w1,w4,w2,w0,w5,w8],[w17,w1,w4,w2,w0,w5,w8],[w16,w17,w1,w4,w2,w0,w5],[w7,w17,w3,w1,w4,w2,w0,w5],[w17,w3,w28,w1,w2,w0,w5],[w34,w17,w3,w1,w2,w0,w5],[w26,w17,w3,w1,w2,w0,w5],[w17,w3,w1,w4,w2,w0,w5,w25],[w27,w17,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w216,w0,w5],[w225,w3,w1,w4,w2,w0,w5],[w48,w21,w3,w1,w4,w2,w0,w5],[w48,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w0,w5,w305],[w67,w21,w3,w1,w4,w2,w0,w5],[w67,w3,w1,w4,w2,w0,w5],[w3,w260,w1,w4,w2,w0,w5],[w21,w1,w4,w2,w20,w0,w5],[w29,w21,w1,w4,w2,w0,w5],[w21,w3,w1,w4,w2,w0,w5,w8],[w21,w1,w4,w2,w0,w5,w8],[w16,w21,w1,w4,w2,w0,w5],[w21,w7,w3,w1,w4,w2,w0,w5],[w21,w3,w1,w18,w2,w0,w5],[w21,w3,w1,w4,w2,w0,w5,w25],[w27,w21,w3,w1,w4,w2,w0,w5],[w29,w3,w1,w4,w20,w0,w5],[w35,w1,w4,w2,w20,w0,w5],[w3,w1,w4,w2,w20,w0,w5,w8],[w7,w3,w1,w4,w2,w20,w0,w5],[w7,w1,w4,w2,w20,w0,w5],[w34,w3,w1,w4,w20,w0,w5],[w3,w1,w272,w4,w2,w0,w5],[w3,w1,w18,w4,w2,w20,w0,w5],[w26,w3,w1,w4,w2,w20,w0,w5],[w27,w3,w1,w4,w20,w0,w5],[w3,w1,w4,w2,w487,w0,w5],[w3,w1,w4,w2,w20,w0,w5,w36],[w3,w1,w4,w2,w0,w5,w36],[w158,w3,w1,w4,w2,w0,w5],[w80,w3,w1,w4,w2,w20,w0,w5],[w80,w3,w1,w4,w2,w0,w5],[w3,w1,w178,w4,w2,w0,w5],[w138,w3,w1,w4,w2,w0,w5],[w29,w3,w1,w4,w2,w0,w5,w95],[w3,w1,w4,w2,w0,w5,w95],[w120,w3,w1,w4,w2,w0,w5],[w29,w3,w1,w4,w2,w133,w0,w5],[w3,w1,w4,w2,w133,w0,w5],[w29,w35,w1,w4,w2,w0,w5],[w29,w3,w1,w4,w2,w0,w5,w8],[w29,w7,w3,w1,w4,w2,w0,w5],[w29,w7,w1,w4,w2,w0,w5],[w29,w3,w1,w18,w4,w2,w0,w5],[w26,w29,w3,w1,w4,w2,w0,w5],[w29,w3,w1,w4,w0,w5,w25],[w16,w35,w1,w4,w2,w0,w5],[w192,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w290,w0,w5],[w7,w35,w3,w1,w4,w2,w0,w5],[w7,w35,w3,w1,w4,w2,w0],[w35,w3,w1,w4,w2,w0,w5,w8],[w35,w3,w1,w4,w2,w0,w8],[w35,w1,w4,w2,w0,w5,w8],[w35,w3,w50,w1,w4,w2,w0,w5],[w85,w35,w3,w1,w4,w2,w0,w5],[w35,w3,w1,w18,w4,w2,w0,w5],[w26,w35,w3,w1,w4,w2,w0,w5],[w35,w3,w1,w4,w2,w0,w5,w25],[w27,w35,w3,w1,w4,w2,w0,w5],[w16,w3,w1,w4,w2,w0,w5,w8],[w16,w3,w1,w4,w2,w0,w8],[w7,w3,w1,w4,w2,w0,w5,w8],[w7,w1,w4,w2,w0,w5,w8],[w3,w28,w1,w4,w2,w0,w5,w8],[w3,w50,w1,w4,w2,w0,w5,w8],[w85,w3,w1,w4,w2,w0,w5,w8],[w3,w148,w1,w4,w2,w0,w5,w8],[w308,w3,w1,w4,w2,w0,w5,w8],[w34,w3,w1,w4,w2,w0,w5,w8],[w3,w1,w18,w4,w2,w0,w5,w8],[w26,w3,w1,w4,w2,w0,w5,w8],[w3,w1,w92,w4,w2,w0,w5,w8],[w3,w1,w92,w4,w2,w0,w5],[w67,w3,w1,w4,w2,w0,w5,w8],[w3,w1,w4,w2,w0,w5,w8,w25],[w27,w3,w1,w4,w2,w0,w5,w8],[w3,w1,w4,w2,w0,w5,w8,w36],[w81,w3,w1,w4,w2,w0,w5,w8],[w81,w3,w1,w4,w2,w0,w5],[w16,w3,w90,w4,w2,w0,w5],[w16,w3,w66,w4,w2,w0,w5],[w3,w66,w4,w2,w0,w5],[w16,w3,w1,w112,w2,w0,w5],[w16,w3,w1,w46,w2,w0,w5],[w3,w1,w46,w4,w2,w0,w5],[w3,w1,w46,w2,w0,w5],[w16,w3,w1,w4,w15,w0,w5],[w3,w1,w4,w2,w15,w0,w5],[w3,w1,w4,w15,w0,w5],[w16,w3,w1,w4,w113,w0,w5],[w16,w3,w1,w4,w2,w55,w5],[w3,w1,w4,w2,w55,w5],[w16,w7,w3,w1,w4,w2,w0,w5],[w16,w7,w3,w1,w4,w2,w0],[w16,w7,w1,w4,w2,w0,w5],[w16,w3,w50,w1,w4,w2,w0,w5],[w16,w85,w3,w1,w4,w2,w0,w5],[w16,w3,w1,w18,w4,w2,w0,w5],[w16,w26,w3,w1,w4,w2,w0,w5],[w16,w3,w1,w4,w2,w0,w5,w25],[w16,w27,w3,w1,w4,w2,w0,w5],[w191,w7,w3,w1,w4,w2,w0,w5],[w7,w77,w3,w1,w4,w2,w0,w5],[w48,w7,w3,w1,w4,w2,w0,w5],[w7,w3,w1,w79,w2,w0,w5],[w7,w6,w3,w1,w4,w2,w0,w5],[w7,w6,w3,w1,w2,w0,w5],[w6,w3,w1,w4,w2,w0,w5],[w6,w3,w1,w2,w0,w5],[w7,w3,w1,w4,w2,w9,w0,w5],[w7,w3,w1,w4,w9,w0,w5],[w3,w1,w4,w2,w9,w0,w5],[w3,w1,w4,w9,w0,w5],[w80,w7,w3,w1,w4,w2,w0,w5],[w7,w64,w3,w1,w4,w0,w5],[w7,w3,w28,w1,w4,w2,w0,w5],[w7,w3,w50,w1,w4,w2,w0,w5],[w85,w7,w3,w1,w4,w2,w0,w5],[w34,w7,w3,w1,w4,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 549) (nx := stop_x_7) (decHints stop_P 9249 [5693115086111916517,712798357752389388,12833871286466779906,490894567768712225,12559907489382748176,13480359984817261,5781519127488240386,12833881394658360380,12751098900214034867,4991411451756679164,12833881594039849086,16456420099933027107,1081058455441255940,12691144842027183686,1009399098030172929,2314951423874256390,6944823437618513616,6076519390813156832,2445456667920646208,1026825479236155088,14057107297862703,8811512726676053,6944814577454480142,14872544179144159968,5066064345140585824,5061883134879876398,6233289865319684958,13144911563519840486,4279458573817778017,16599781556854218980,16611059375930674763,7918483793440204368,1261490335409770468,40539435052745144,7408674369826723334,388794820632777742,4674479197920519686,4704386205953057121,6058467543442228501,6917810942152807510,1036125200697065824,1217116783335793761,1969499730674570489,6922139693838506786,208380424582480095,2180003207668696128,18005461700407329792,5072287108421443649,361640377584584262,289642278043911428,391257392511347333,1012834025374352654,1010845970758426683,382810495266236479,2441016124738125829,832899894599354767,5692829230285851902,289643514912968207,2368958335399363870,7052643546152590080,17717201480150312416,16168029177954885713,6577208493351116836,7052790446351234272,10309267450176620064,1009336478952664588,72075194854671878,9657407128490540048,1629102356104149424,2315378344513128886,39277891208919216,1215691566909098161,10331554344729513990,2016220591529070077,4746888006938505506,126346178382990852,14695841535285396782,16167467879713770240,7417581437439582255,15848976631602219184,2441210417967571952,2513286770131656734,16169884054755270688,6878951425767252064,992410146531897345,6577143752902262875,17706305846851776603,1869169737150169254,14938507094066983119,440791679140503985,17306471418783182854,373665659478999222,7327361882369244400,15050856655416395872,895941104450102971,6557493602079804914,17313508913018265358,12695612360323473237,5622249388946447875,12967235966141343400,16187873042878212064,11718613431352314354,18306691615424847362,2764653867434902018,5623341573351540198,434049815338158879,13087188315013251662,296971530905454085,7376621720519705134,3314930938265617952,434049815340256977,12708878881848341535,17795331122666041096,11171284878439104395,13158227003194895999,17440294047909845865,2273063306513096935,1008946553840241420,1215698142752606722,16713676213548274677,18303840559928895474,17316305982519222020,2657227556857602108,418586442686002656,17501065549604872075,16199993642363121703,2316222812955614753,2332871613378572304,384565479005495302,445298107645953093,16430367312376260102,434034828552438784,4630971581334610934,3332738494879779118,3370953151573536326,747039733646754540,17717225809523908446,16178609780862345414,2251245970279115332,3431758241207029263,1175985878861849591,10684965001924966447,16280955687693911105,2166090648685346576,5904254445646024772,1168105070692190449,2314861336934154304,17583337249981603600,17302992586138010359,5827694405698457847,4251667363630538880,522155736741974176,16118934885585157918,16200561737392325904,2242236563413041281,720824366354464943,3315391127515442958,17321141031768621535,4746890697648496771,11743592365945652326,5705506596265271968,6993510367351868942,578431394764576240,11520386999295541386,18305048446372077633,152572217824812801,981518691160949262,13177621433794174496,2237732795298483713,10340875869149396487,11388019533946095856,7370334410271494845,16145719056004542484,2316222467999276577,11461680980689949152,11482849418476263614,1287902993767134655,8150935204062633461,1288059227992076624,144127217036943376,12683738654812991746,10532813279783729413,2315378597201514975,16082372068221453744,1818928063889616401,17861364439031234705,2170840438552256668,265750723518394400,1469938950963466379,1288062624269999600,72622872112193552,4709547986452087198,39332798130770265,2427722163508354547,1067370780647164702,626282931320391856,2675665510610831536,2441110537650691986,146560573976916000,3315232625755619587,382253059453550084,12682714902414885902,359734991336398341,16640030550131170,3157180904116194143,143561107379883906,2158034276468793823,2390233691179966642,9059842080657376,7595644191768445103,16191276155588703968,144763925722832416,12762644652285300225,2729253873251327496,100315189170331680,1153451941676834576,144711160759779344,17407008426386523377,10016158715578744836,17952073852396805008,16181743218773955597,13308155508850434081,146560506232249848,3593644684439912707,1338710322580819442,11385999118347591170,7583544865040752779,1161411800201617505,16167943417875259483,12686886513385938980,73886086941926984,103021912153993695,5630607166018080,12245816002563274623,1265232226033903088,288527297426345728,108963732737089296,144363806294941168,669138574270853378,4702197352332476489,2162166672724603657,1153504352925713154,72427995137302608,8210376617513451777,16198587002205173984,72167974848155697,15060334035991703312,233630960933937451,5072212081495969119,5778646899820073440,16090801830123025632,72123409314614049,9164264688431531342,2692605429976059401,16288970298265306597,4471989631134858753,16168319062553153030,17573050272675045519,98518520880436253,9844892976561586462,5400165602389001493,1288048047969800224,72094062522523740,1167591120341861713,1130427421198128368,12961377392246530318,1215989568363687951,1199893234073994752,12790522971250757664,4746518312744869650,41691248647428854,3391457888078929395,16085472184022052893,9419287417460755264,12156356630166966192,2157241472264614584,1184623397187018948,1007129540064967424,75789195576062132,17430089374681206785,332709598803899405,16191558728077729851,13068896645735646135,368714643308306003,160761454283519968,12132143302472699902,16148516293807695906,16155852158651407856,11720301667738312868,11681758955896782338,13499351932858848224,124926571013800080,8624119636980336430,4469578886222471664,17340529840465400287,2337493413775070221,1288182257100550256,527447826768400213,1216097175427023182,98529707074850594,1008314693167614224,90600054983876836,1153204083423773502,17527535469874649775,17721946786571419754,2162822645598105345,802167459948725509,296657117828026453,382893954290282753,8087061618382230453,17298149216094322704,1728823366031373597,18304899577037194245,11608866967373349399,1225137089033541088,724005995836442784,1158515888761794817,15271724001079143163,54870052982026464,2102917217310933249,593490538213834747,9300992922043038812,5692651107756872764,7052478757396859906,14558549960747323393,501522394633034764,3034038641355264460,16160074371193394656,14623997463060734018,315779335237347040,4471583906226636224,2296977728171675144,117404705360240800,6205379825453322588,9082109075358043905,12024762742247788545,12614828919348006928,7057495436583769549,9664151955860495856,18101360697101869535,16148724232167825071,3102997804547575825,3137474789510744064,1184623496241090859,16186250090888432128,7583540467931824383,2157470653314883689,2160286250226999510,2170981341564756214,2368941646157992928,136865149328882432,1009336341289173246,12899221936068756998,3437159123991543311,16151911510284002658,76000314390228753,157078219949764353,8205294643498053634,16094475322859569156,3225633439986259057,4706617603550624866,16100386741610995798,148071651266790769,25913314790195466,12763794857465267651,3315847657414328865,913964670222544388,33528447951417886,2729329936843137116,16149380703797188158,2331792136260837472,3315488514576015392,16211537256323048803,6980612545387290418,12898585312757014624,3459609076732473352,7220787713545363465,447592678300627637,13194969668183258910,18425085906668093952,2376563253761263389,12968974334683721888,14631634108189621439,8205282535146390066,2729457549207600643,1040858184253826622,166076859333861902,2162359008240009474,80507776336376579,3521848039457353998,1161969249969823836,2157280160864666416,16149382563963613431,2315097486728912992,2158846006026842336,2376746059677327368,4067277148675584032,108613060065932899,17618608649363685855,18087415006290270237,432504859382391632,3903261202703364230,3467775041708629510,2534598581046861616,613016704485724384,17356944298295031582,16172549545180329501,2165705712976572275,8071332380727144450,2440984128885628400,12114102669706014944,9358201978324377345,135721531699568139,216456466012571950,16155013296840286704,17649700420975919120,4252440041782898912,16082397278892388411,14047033936402315889,361711492942245680,4252437134760086303,540958690584420097,16725789625756254687,13395177902947926495,1418651956119878403,15998261436880237489,215611136186290655,18304336856191205695,13692365654278136322,16159162144687001090,1818936242463436911,2173514762383974497,12105746527362822112,16186165623378183714,16186183492574977522,1364610558559576144,1173502094852776289,4539661555236150768,17369823022273331457,16311481572113047751,438556464631536385,16179496053061574446,2080731342519148064,10511137716750966800,17374326621900701961,16168228743475761351,16116445659759926829,14407018154409462673,2319319040708716000,2157470537617510430,17414795172551778329,714134990826227997,17735759109623930976,16073639669020090130,2441057730687885729,216735802666807328,11664094422872687361,1365174463899833075,5788550764830786066,10684302005336335376,17366643341898700421,7386150804851384104,653415614584426975,38379681596633232,9685384989129187983,1165044206047486607,17447228083093463297,5855915732828775693,11664060672003630433,1011077225025958161,411430517747876873,157065862540297230,8565963168189274882,16297965347198822656,16166516391418142209,1360120222603351569,161571094893887552,6043850628599251202,72082817849483280,1040858309104566529,11565771695070453249,76001877356020104,12697060419602391457,7502442421058477583,373246961069973638,4252820831616323080,220113714701938736,1364594672839747744,1011236097105516032,2157471174042378379,17438214971644240042,1436932432206019101,6786326921109116450,2805795208458977248,2319319040708716000,16073499906927583518,18022828537779453345,3526565542436913169,15073883790897149169,15163356921307704602,72253167002630874,8426531779852972048,17369247988481465841,16094490630132022045,12817017469372929713,12759538317135031576,3872942810676025525,8426537746300761331,12498394366284116447,15252971858469288663,2158100734463251258,17414594771742207435,10872808120426589971,3487475081588502672,5311029400242920195,11076040749794543897,12817061283251308955,652936046272444829,16150385568768049225,17950774837950418960,1240445599868821983,3513334623194775707,16615201733986336923,5048929742459877810,6096537893088609557,461269002530047292,1351606558873739025,1004901955848372635,5860331354583208357,7897939432603323927,5122652523786933777,1157825399937635649,17738023027361910288,698369867990678301,698968466511301040,6924771858074213212,6996018434957489422,4360781080094131921,17372185594809136072,1158277226176781341,16245910339593494306,8561731299500808628,78462325288416276,72904231648363294,16172972848095289136,6069950905206212082,414858038007226452,3225105257475212078,357772357905997859,8482256183368552843,17780083627098797723,17308179001030187883,627899424601219691,55716150805835793,1009495074522527495,1711894529147264785,1004901955848477462,2265663868008521957,16133316568342921500,1661829998003732048,16082372140716311007,8133537341120650832,2159213720414257547,8546548627125858323,11074983857373257206,1689450464249123223,8696733554328154848,176242879302253809,6560337881075353870,157064281991449344,5141221472867387138,8721654989708982617,8762637052906043824,8773539221370294137,8206151312187113951,2157377320060929819,10018128736852844636,17800203757385686519,12781616093308547619,4469751239488505625,8930885455504768881,850924218812577727,9314784144034576,13969902221711642135,14755414966872903706,1185420944920892355,1517730736231157872,4256407508242788656,414636078834782668,1256508262005608782,3472294241396113955,13639670386445326,4378432389195694337,17357155542156444595,4380977949250097618,74088809057751356,1370713871968108807,149125255024160879,1256508262005608814,3463610259153404451,3730050095922482736,1154875543213246339,18101588811073178716,13969942002827543296,6631255628070723076,6644271512036745651,2157470967116346080,217023529314353187,273789249507271135,14107711427871715456,218154156859360051,14077140562066026544,13969935165500203836,15122856718945431054,16147108847520394752,503844331511209761,437240462722650591,3316165415395263230,15122856667674258948,1004898677201776132,2157231719971938342,2729318941727907978,148935652679947838,622023423277532164,2612162567850217951,2315378104012431170,707591850550116416,17748125497066967519,666266681322040349,923764787447455534,62238895576306206,2729442087030218891,148935652679947838,15122913692663805518,3319102206875274755,2441013610571424223,8061612786364572127,6995847403562474992,292731785633083360,10656112680202994990,292173285022369398,17356909111016459022,2172951902624473207,11105296277047369824,10306593712826621424,7341394303331219699,8642443014794830303,16275738582054739440,160144113296072456,945182105536683790,15122856671969239520,2163150657129754123,17296885667332130034,16194414228577233437,1234038938647543333,454314776660672002,9827464066187472392,1011636468268795446,148068684232778207,2533926664896645646,3683364917168070752,11664051584100213472,6920341707215200010,9580883211774265440,2441058689497493983,17765840952619040,9582445067933518338,16096393200184493298,16081805414918653393,266308349003170017,8061544489658741278,6995847403566734832,2158998842154954720,16081798817852284957,16081793389010226641,4260411783882083041,17428656771133726464,215616503920352775,16069409091982066146,9657407107835562913,12618512359520858544,2157259551380977179,16071660422723137727,151752116432473585,17726215832710225393,16275742995945393437,70665676236197380,1157716414134488514,76545658788382230,76000314389431007,2460919357589581313,206884237366812950,1163882191902023153,3310147937474840086,4476701037975101488,16091411994638227936,15122911820625874577,207692252906909703,18311069707009924592,4548757798024322544,7038324611311596033,8083380904709336561,11542155210755419632,16069336249018286815,6920077700948434178,1438374600038613856,8079494979088417503,1302651902911184912,4927190211013381730,17898815776884843622,7380393076128616221,7593316366320802587,13765534359308394254,2489347137259888440,7389267235566936287,1225266144211404305,1244138381107338772,1233737752729492983,1232608684663378261,99360739813093648,1258208475188637808,16154717602382294550,1011259345226764177,212195908811427332,2157788052469468942,14924368068227395775,16146003444683443727,1360105642292944418,1118332320292356,16158385433443622980,11322051459836485104,3310163390497681920,1302349640612569105,16146004095553969666,940700169169536340,16005213497992278240,2160039225670521056,365319730835230943,9944828883368804686,1157671621941598232,5899816876843801114,76295158322135045,1012095016105008910,1076887664268128261,2463488652196650499,1414131397683277322,12686968986200379729,3311008023177507077,1756649123608531281,4904776309716083041,1359859583364852497,3522126168124502295,12804260777707352545,1028710443576083481,3312557152529814239,3135264807148530593,1225278604354284571,16078531281107484779,17738318910065805664,7722384046888983325,12781709620516282411,1283857890761464598,5697350406142828464,11482789657963075856,1359806841166442767,17366165005408342559,1843125294900326178,17510254131239667385,17375500826044203565,5921653252091294253,16207546922197724865,2157316709132800017,17294032644559929368,16098964800075821101,10454750709240966240,3467772837016642016,17356909369653932048,7735809760118651677,1562850199824591769,16100982152973190576,16071696563850573858,12686937081561135906,12839393320787949158,2157605831491391502,16069883466765950820,16968819420659841026,6623488743384001515,2157578151261971167,3310544977664270155,16105204284848438625,2512975804085508370,3311011239085420031,12758393262077618979,9171895065258168558,16104165570034118930,3310689686732322098,1716226562482704739,12820362212756795155,17387023709350261022,13245995495318298669,12964593466484847598,6557499519644275518,13084527479686368091,75980676215561030,16933714016620589791,12996014142550827547,12707762039406790069,2157369485626343173,2161061375391170632,12911249878665785435,16935426892135859632,12324500150465143531,1059008970336699824,951068054791303771,1058381487766723419,16946692673053274847,6562921066923009010,12336535821775684319,2228062818701427423,8140660340988199647,16083513132002016637,13453802260762851649,2161342851560894958,12388188911626739563,3311252624405356413,12821387332928109956,17202416730096545274,1309967169193774641,18087003857730330416,12944205214536388401,2158132701032427532,3467687107306258792,13598115687417772848,1166648005331468210,3615461487339585457,2279348606302486547,1359852971796927199,16072468757623156218,3310358078661115938,3665791755751710562,12811557165646740272,6421561949096891868,17379685726418022877,14633832809319617581,16075512966670311185,14032727017702421250,6727580920501367472,12758788863634950955,14684933316949650930,14642839291119722333,217031161758814515,1130679415520426798,217020573006453808,194546761451176627,10138365290597329915,54319208165223306,19472316484506335,3490466504961633779,18090031693914176304,16086770698109521075,12905964829360829778,3112543917847741759,3593604276866850603,8443686005171421109,2158791984931392349,3135963249313505274,11902436267983317772,16095068794897915179,5971539756796001106,14684933319937618125,866430490609114973,13257596607237180253,915880772699873275,1237106790867341582,1468981852268201392,1733341464249898451,2512744924801143083,18086795797048012281,13596649862674035105,6668456595753229618,1359826171240743601,17295268285228703503,16118996534571278893,14684895965895922482,3315497060752601824,85006546823611139,15000909853975580673,3110732304527917099,73573679007315985,1218580048814674379,17312005490601126809,16442062466960704045,2428850540656123691,17335118443448238514,2480079526202216475,10860830036551866041,3117645100509192927,7714194144847286613,7747086296655031108,3310902546051646175,1976073201157614517,16098964672558600294,17741638447339018082,3940767323489689645,17448830276002669279,3128650627717404429,1157713251097338134,16073927693941342507,12759895198757950064,1280480191052000758,12817579757853393237,441088978156851894,16167980801675096862,312226324346314802,5971494981844534062,4746580756520967683,4192291312558607884,48]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w7,w3,w1,w18,w4,w2,w0,w5],[w26,w7,w3,w1,w4,w2,w0,w5],[w7,w3,w1,w4,w2,w0,w5,w25],[w27,w7,w3,w1,w4,w2,w0,w5],[w3,w1,w268,w4,w2,w0,w5],[w354,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w0,w5,w306],[w376,w3,w1,w4,w2,w0,w5],[w3,w28,w1,w18,w2,w0,w5],[w3,w1,w177,w4,w2,w0,w5],[w122,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w104,w0,w5],[w3,w128,w1,w4,w2,w0,w5],[w253,w3,w1,w4,w2,w0,w5],[w3,w199,w1,w4,w2,w0,w5],[w197,w3,w1,w4,w2,w0,w5],[w107,w34,w3,w1,w4,w2,w0,w5],[w107,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w0,w5,w304],[w105,w34,w3,w1,w4,w2,w0,w5],[w105,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w281,w0,w5],[w34,w3,w1,w18,w2,w0,w5],[w34,w3,w1,w4,w0,w5,w25],[w99,w3,w1,w18,w4,w2,w0,w5],[w3,w1,w18,w4,w74,w2,w0,w5],[w3,w1,w4,w74,w2,w0,w5],[w97,w3,w1,w18,w4,w2,w0,w5],[w97,w3,w1,w4,w2,w0,w5],[w48,w3,w1,w18,w4,w2,w0,w5],[w26,w3,w1,w18,w2,w0,w5],[w3,w1,w18,w4,w2,w136,w0,w5],[w3,w1,w4,w2,w136,w0,w5],[w107,w3,w1,w18,w4,w2,w0,w5],[w3,w1,w18,w4,w2,w0,w5,w25],[w27,w3,w1,w18,w4,w2,w0,w5],[w183,w26,w3,w1,w4,w2,w0,w5],[w26,w3,w49,w1,w4,w2,w0,w5],[w3,w49,w1,w4,w2,w0,w5],[w67,w26,w3,w1,w4,w2,w0,w5],[w26,w145,w3,w1,w4,w2,w0,w5],[w145,w3,w1,w4,w2,w0,w5],[w26,w3,w1,w4,w2,w114,w0,w5],[w3,w1,w4,w2,w114,w0,w5],[w105,w26,w3,w1,w4,w2,w0,w5],[w26,w3,w1,w4,w2,w0,w5,w25],[w26,w27,w3,w1,w4,w2,w0,w5],[w146,w3,w1,w4,w2,w0,w5,w25],[w146,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w0,w5,w25,w36],[w120,w3,w1,w4,w2,w0,w5,w25],[w61,w3,w1,w4,w2,w0,w5,w25],[w61,w3,w1,w4,w2,w0,w5],[w3,w1,w111,w4,w2,w0,w5,w25],[w3,w1,w111,w4,w2,w0,w5],[w105,w3,w1,w4,w2,w0,w5,w25],[w27,w3,w1,w4,w0,w5,w25],[w138,w27,w3,w1,w4,w2,w0,w5],[w27,w3,w60,w1,w4,w2,w0,w5],[w3,w60,w1,w4,w2,w0,w5],[w80,w27,w3,w1,w4,w2,w0,w5],[w27,w89,w3,w1,w4,w2,w0,w5],[w89,w3,w1,w4,w2,w0,w5],[w107,w27,w3,w1,w4,w2,w0,w5],[w27,w3,w1,w69,w4,w2,w0,w5],[w3,w1,w69,w4,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 549) (nx := stop_x_7) (decHints stop_P 4426 [4468768085524452471,16094688788084710235,9174641073016737074,1063463891277013727,10821577110869471502,17756398892121288929,7740360599780681261,20532437155262481,10324766101647691571,410226783570435588,1013314798983712787,1185279792577057817,17010678327868272115,17613823402730119424,5120013333984659213,16073361368345039329,1276756272182328882,17513956757579477328,1212296301007370269,1347346714232123871,3652437603718998881,12767707219040079888,3541568670970958674,16068899229396250096,5828503215199558754,17522928911040852661,231182074467009247,15284639960623430453,4616207398333329427,289356576777650433,5855823076813881646,4766004966533906912,292176906864890953,2385658764873236561,3310587550173860110,7124483642274910694,1275364231906328847,2314815302737846305,17356880857782034656,3233630575623411501,4702287988430857278,16253932170622802241,1217268105772896515,16471141671416140865,97198906947350007,3679778910321771601,13361073002636122384,4292661697752260497,4991466406413374529,16797459680887588110,16829461121044900096,7812649153251094089,7789851114446589723,7588089708237057051,11354077943001682959,5071861998759681737,16095385354271002430,1102892019888309616,12734226112835464777,1027025060200825019,13482857117343653356,4702111248914619884,14297827201112949022,3543753332212232470,1244061002757128516,14068137151795564772,1274842784484929555,4053546309477567253,4963085610088731448,148058045329719776,3017487480558488334,4768825885789648352,5833819710368505886,13958079487212286687,17348392817750292166,16016399275732758573,13169002382973758491,7007957348155397825,2157472029868778161,1172084072448389404,4618286246176939844,12687400097792922628,1517732526980993457,3116794693953006357,1959368445065762532,2296907141914586129,193901421939187744,16469103919048295470,148935652677850146,15998243850548415742,16178950698927448091,10531898385002606064,752909751415807004,292176789706476958,16072786379324392622,1224429836199398258,15505313043081749474,6143437781921046752,16207366752046272564,16154939835971285043,1009654088012513460,2036471877205437939,17518429902335620405,802521106187356205,30104491738128411,12682333376192120399,12808431656569418496,49551819407571899,13475543248733733639,10168025139861732035,5971843749986250268,16165072900690796624,3310175450799067263,12695679251234611256,1081913958221487627,3665983096039875121,805582142345064496,8210422957828080387,16101724318796103936,1950575971207460226,72372061622899211,72340434827873823,13029705589409710257,2162221582705082544,58564644888948747,18302823588631216899,3666432374851503383,9430429884921807299,10212756696191880712,747327551650696499,4319897279105347652,16536863929286880,289090210337293023,13474775711231442992,4828057211658842160,2036554683371990080,8120195752261448448,17510843203651832635,17296975608675346477,64464191413608692,197933740444038480,3459537713208688688,14992235790959119616,166404694761025536,11408661636357565939,3506102848803024955,936801552786485456,10655581809581699899,16152474455266144320,15577378290039529506,50138376997729760,1009402259921831199,16858962250754883595,11172997155228971287,1713559499802999161,8072458519388036609,522684947579892752,16173677706917380113,17704084502561689616,101926858468286697,1519010017271950833,2515310942312662420,39258138300919289,1009095496716650673,12974589090903325425,3317096018743452177,148927947821089538,1009947647030855950,13478713564597192575,10583303956823285792,10851026413648027139,2171263100277256736,4674829736153719264,16166002858590271456,626246780008325202,434987549069280270,17717201479076667998,5301993632706873645,8120222322497990880,12835465302786872031,4120220876290465280,13092167988506912529,50138486996537520,3310444866389979952,4486096450526507385,6408960640568975153,4679537161642488075,1374885274631401649,812691792084602643,17585246975011189812,13201032436420808536,3678092409214274416,1022369939506918161,14374276222190815163,4303973710546041777,13970175037554798707,10965688344843357562,3677096752864248583,524426278862567280,9358199354630013710,11037745445143252489,3466645934235988016,5891892713111618491,3727778848651914427,3462061952682668060,12899161457791139853,12730603279584079355,13993170896427102267,3723383999627899690,8133581827156799660,2161923675534208503,795860651434107651,8107287706590032055,8120887359893978032,557054441068888880,8627585562675699463,8149625573144767675,521145147681108816,1187484115205044014,557043098174162689,1009495351603816199,6608808673567150815,10583308508532564036,1022370856931823227,13527344038199147447,5797163160178799483,3677096955822192556,10511554433178339072,16158385429752578111,11322051459847630320,16069277850450915840,2390850176091553954,3310164280680243233,1635247697928589578,8940225884201344859,1238737850110894336,90090078481750292,8970063249816862769,17298344503822848001,10011508226643745591,2157506800305839600,6436003068800528492,1012946734845745985,3311160510931210331,1950307204314628122,229841950853042656,12944154097755545451,3311746753054675222,17510280133413441657,4724523459392129581,797717757935345521,1559053619313054176,1301561236171889433,76562340607229963,10475753361588215899,4524353465167361,72340434882266399,16146002875230318593,2368928725275304022,16070248670760550624,18304336856194353089,3256598424025371138,3311009736510594931,1382610392256209000,8318945491308052737,226002545233899568,1220485596536046352,17510027239018590432,3472328545298219162,3759664769087314992,2057331722576577589,1220477492355345709,10162601307827871088,950557502055047024,8803960040840397535,1959783969781002704,2164211844820251104,3569716193861898257,15067936118978687265,101381513588504338,795748451044339997,509699853686673409,17382510281202261809,135461004280979536,1243324644721504513,1191815566399116153,13928810182238917648,3662925145156100382,1216060904990323463,13989044040331662337,230478342431911950,72354476355227696,1157442702578419006,132889113692672016,1768229231241912080,2385236617313181793,16149943311772177888,215616089396142112,437240463528477151,16073397746959254270,14725698871465413026,519973427387382844,17379673550939555585,14745098320739242997,11736239914421861137,52404858242534922,16113883537019363807,85011769549982882,6996493770270044462,9317330536379616,16073361368345039073,1276756273625169570,1014119233137914192,1200192877040770547,1237130674247148255,228277308624941752,725584332578697473,4806771834333331216,16068914024656439281,3311749773109621682,12780419099829403755,2002730924022704898,3111425497138271665,1157428121480135344,3103563842395954960,10138362180998989824,17294579587467098155,906031709310466093,3464025450134810625,1013328200315548383,6294819186472847291,13508472022052337595,13234956425223276305,14424452858711644019,6354000116134778796,826318234661714864,8876022023127281888,3093973837499271936,11974491350960747232,52648261897778187,795919678444669883,961569062468914875,2817858089623729920,843264220708172299,15022530660705284283,8102099356123062128,1355954027821234092,16162596290682549015,15191998147465322003,6354000117249458450,5553800427219243264,3311008941311265553,12889147595228964235,6070381379013262137,16229587334996357457,4264435725854963188,8338198454535787237,4268024018861781271,364231587775200017,3503865396612513288,9467443872962380587,11664501306481979872,12615615194986447624,12889020880881131021,4021489070784524571,16083853742033252145,5770225971889179826,1170034304474133452,6336582340289147152,1154540380863787232,2751119936039284752,16130537016713876540,3873378073388650162,1274846491211202652,229824334621870869,16177233068097588284,3459060913255615681,16361025567840014384,16101214256769447248,14642243991936122802,3513615866953544160,915254444575370040,414385046128734480,2164039204007248670,373246961214742275,217022764927634947,11749339824608118019,5741531033210061576,16180041488246398472,2729381682613313616,10028935896203736638,13065790456680292576,12408458937537607483,1081914200579846624,12910680210623394561,3472481660967103536,16153692538089975280,8579621383236876080,220118753444737759,15336292942708446707,3460800211552764722,202692799739949877,17354041377876533104,815678258771067033,7124420852775059920,12682335610721484988,15114274640132863744,846521558981112530,12858252681094307184,2089766190057633568,13343592853294219728,12889144286776455280,787939269897]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 216 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w83,w3,w1,w4,w2,w0,w5],[w42,w3,w1,w4,w2,w0,w5],[w17,w3,w1,w4,w2,w0,w5],[w21,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w20,w0,w5],[w29,w3,w1,w4,w2,w0,w5],[w35,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w0,w5,w8],[w16,w3,w1,w4,w2,w0,w5],[w7,w3,w1,w4,w2,w0,w5],[w3,w28,w1,w4,w2,w0,w5],[w3,w50,w1,w4,w2,w0,w5],[w85,w3,w1,w4,w2,w0,w5],[w34,w3,w1,w4,w2,w0,w5],[w3,w1,w18,w4,w2,w0,w5],[w26,w3,w1,w4,w2,w0,w5],[w3,w1,w4,w2,w0,w5,w25],[w27,w3,w1,w4,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 216) (nx := stop_x_8) (decHints stop_P 1457 [5480400813789669391,5425679716722625611,5468212375906403573,16479884122618829838,9292248945856807408,17430143449472183883,13479115414925438989,6791961631329942244,16480161197434664421,1030005882987891523,5428228316047926453,3335813760185540366,17734705780539409589,5973098765991736865,2180275823671895086,5508171469950441035,7299194937396215638,1081138541985067023,15645343818876075872,17636347156999065566,5475901488369497712,7511850203892547830,4921384053978495375,5062062904947197510,1102343210800006342,6866947390075849792,5473315333179707200,13903933542913602671,17655455307717625237,9161941177317756864,18266530792582463741,1008437841639608251,17960848856178049019,1100216296365409472,3174763339368414988,13905497013519068175,15561067641424313999,4955169691050441026,14144759073010402380,17901528551580959236,16159460951011619543,4252213142599617520,17340821670435467323,6102629607760957435,116817655740316430,932310009956888324,12890800721984556528,13879033276268490323,823926676319876025,10255228182815634383,17707324635411919344,12950593980721726802,6846421261560344323,16205341372228523508,4251650192629393136,17344485243179216955,268497696222126019,2251325816544948283,13424968762855002,289988515483113035,895941856045932292,18387961710807822085,8015851009837330293,9655224058338176777,44877073811967007,3414413719230252550,144711150925645823,17362203533721405343,2247066618782281820,10053150643745904337,12968800520645754763,18167386748863052892,15916283070504574818,7880293893595660063,18189472019345337660,15328176623194658863,9190540992585477974,13416095114991749300,17856571033783377400,6654057187763325843,17680207420386036063,13902552422389882793,3436792775128867577,15705829079891987215,5496395994264641355,5769425542179057728,17313508830870497776,11241813714306158877,16069676977030283420,434051787757123345,144728778093758863,17343280788785003295,211720895509563652,7787250841341326886,2157454148023362016,16071604344943935713,2297383379399798817,1105087573666955215,17707467351613165398,17663644704002294301,17724903823746490909,14966057471852909085,6188541822011170044,6907638494753722076,6986789124781897463,18428377124347376687,17136113705449132027,13114235695439771121,1106584765391499439,17576922689151500214,13814245481787035628,3593624959435611637,16139527621397247411,1029950872039175473,5425574340780831199,11354108053857190373,16522399917896864185,7137625849611740345,16513275848845889099,6797254435489600689,11320745794150462180,10949574158485003547,12818685194787965771,1943354950376933057,1029988290822627023,16479768237304385108,12818778418093275584,16446676029416377940,1030035804817940053,6103789396612660271,16480330478309871179,4964518260145174976,7634083808139142430,7949189654373069695,6797590375104177483,2157279130186116123,13063224304187404308,2158262831502066611,7214191841380486964,17649640304076064175,4251649879170894848,7949471126185247664,1025417398452806971,16522586358080730304,1099410132961598963,14131721959741100281,2159106465661272543,8571691822643777285,11370855673027688015,18235602025303756189,1102051022705275677,5264501583782474841,5537474023300876559,5713982660990159119,5899492439614414678,14815733149221197044,5497844840375635356,5495733831326056927,17432541638907677764,17432546505469177700,2160232051416986909,5426661307501330341,2662969558402289727,17662551145303055692,11285423623043667375,284259906487295133,15331594812231794751,11376358596389178865,16221396513031327645,1098947854248857551,17583166617356814814,5495733277149121539,18003665142673195599,1087089284646641120,959814164105198046,2178433934462902029,8021788320039695823,16120340617413139952,16534436057341883745,4276803222225441720,7052370556436852510,12656836736808525304,6003085357512736981,8064522951753151733,17734610603975515644,16095391655571354271,16087156116044444273,16408079045459047281,9723569635964440149,17473718318212960085,6032261054201978773,7052374201761414046,16406865458120429809,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 18 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w1,w4,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 18) (nx := stop_x_9) (decHints stop_P 50 [14064462326224976975,17879203651442046148,17595319596974251234,18315999998355955056,9291804809969595776,3425256683012683327,14179899316603316686,16847929028452217321,1]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14766353887297601621
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [15, 8]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 37) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127688__k13

theorem PEqualNP.Outside.V_meta_127688__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766353887297601621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766353887297601621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127688__k13.upper, PEqualNP.Outside.V_meta_127688__k13.lower⟩
