import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130693__k12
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 14757395258967641292
def w1 : Nat := 17506321826814554866
def w2 : Nat := 17216961135462248174
def w3 : Nat := 17361641481138401520
def w4 : Nat := 723401728380766730
def w5 : Nat := 12297829382473034410
def w6 : Nat := 13889313184910721216
def w7 : Nat := 868082074056920076
def w8 : Nat := 12731870419501494448
def w9 : Nat := 16927600444109941482
def w10 : Nat := 4919131752989213764
def w11 : Nat := 3472328296227680304
def w12 : Nat := 17207390840222969548
def w13 : Nat := 18082228416801733360
def w14 : Nat := 18374966859414961920
def w15 : Nat := 12249977906276641280
def w16 : Nat := 17149969068787297792
def w17 : Nat := 18158790778715962368
def w18 : Nat := 14916149568230969088
def w19 : Nat := 15924971278159633664
def w20 : Nat := 17072280789786094828
def w21 : Nat := 6845575888801652480
def w22 : Nat := 11574427654092267680
def w23 : Nat := 18229723555195321596
def w24 : Nat := 14902075604643794638
def w25 : Nat := 17654379923751630080
def w26 : Nat := 4957412933946328268
def w27 : Nat := 5832250510525092080
def w28 : Nat := 6124988953138320640
def w29 : Nat := 3674993371882992384
def w30 : Nat := 17294086455919964160
def w31 : Nat := 1080880403494997760
def w32 : Nat := 216176080698999552
def w33 : Nat := 17577817561837401072
def w34 : Nat := 18216212550151634124
def w35 : Nat := 14973571339666640844
def w36 : Nat := 13892690936171643084
def w37 : Nat := 2459565876494606882
def w38 : Nat := 18446462603027742720
def w39 : Nat := 12587011257156897804
def w40 : Nat := 12297641735351828480
def w41 : Nat := 71776119077928960
def w42 : Nat := 6148820867675914240
def w43 : Nat := 1085086035472220160
def w44 : Nat := 18446727516610621680
def w45 : Nat := 71776995251257548
def w46 : Nat := 17578658688232845552
def w47 : Nat := 71777149870080240
def w48 : Nat := 47850746051952640
def w49 : Nat := 23925373025976320
def w50 : Nat := 18446687779573189836
def w51 : Nat := 3689292520605548544
def w52 : Nat := 18085043209519168250
def w53 : Nat := 11719107999768421026
def w54 : Nat := 220398269789909232
def w55 : Nat := 1085102592585953520
def w56 : Nat := 18085043209513904810
def w57 : Nat := 18374966858559310848
def w58 : Nat := 18446744073708564720
def w59 : Nat := 14468034567611123848
def w60 : Nat := 364515656922583280
def w61 : Nat := 14468034567611387020
def w62 : Nat := 18014673391583276800
def w63 : Nat := 18158790778715950848
def w64 : Nat := 12249977906628968192
def w65 : Nat := 18446744072648442048
def w66 : Nat := 18446744073692774400
def w67 : Nat := 6148914690882814016
def w68 : Nat := 18374966858357981184
def w69 : Nat := 6196766167076454592
def w70 : Nat := 6124988952785993728
def w71 : Nat := 18374966859414896640
def w72 : Nat := 14699973487531969536
def w73 : Nat := 18084954904991541930
def w74 : Nat := 18446744073456906480
def w75 : Nat := 864915429028580352
def w76 : Nat := 18085043209519147690
def w77 : Nat := 864704322796047360
def w78 : Nat := 18062524867779668650
def w79 : Nat := 17938111029653309440
def w80 : Nat := 18374686483949813760
def w81 : Nat := 18446744069414584320
def w82 : Nat := 18442521884633395440
def w83 : Nat := 504534000266671872
def w84 : Nat := 1081144286285725440
def w85 : Nat := 18014585430653053440
def w86 : Nat := 14467963923993233544
def w87 : Nat := 18374686483965604080
def w88 : Nat := 17361641481125769264
def w89 : Nat := 18082228416785984000
def w90 : Nat := 18014673391583275520
def w91 : Nat := 922126094231719116
def w92 : Nat := 14449949525479557256
def w93 : Nat := 6147501797319659600
def w94 : Nat := 67818908009165040
def w95 : Nat := 17940362863835646088
def w96 : Nat := 17870556004450600960
def w97 : Nat := 18446744072850558156
def w98 : Nat := 18085043208672807048
def w99 : Nat := 1080880403444714496
def w100 : Nat := 17361641481122611200
def w101 : Nat := 6196766167431926000
def w102 : Nat := 6148914691236188240
def w103 : Nat := 15790320
def w104 : Nat := 1085102592570163200
def w105 : Nat := 1080880403495059200
def w106 : Nat := 504410854964360960
def w107 : Nat := 18229723555192163532
def w108 : Nat := 18442521884617670400
def w109 : Nat := 868082074069552332
def w110 : Nat := 14482108531197249706
def w111 : Nat := 14469160484702292172
def w112 : Nat := 361700864195317840
def w113 : Nat := 868082074068762816
def w114 : Nat := 217020518517190704
def w115 : Nat := 1080880403495055360
def w116 : Nat := 4971768376804262128
def w117 : Nat := 4539697694678990592
def w118 : Nat := 4278255360
def w119 : Nat := 18428941610357145792
def w120 : Nat := 18446744069427216576
def w121 : Nat := 18446744073705406656
def w122 : Nat := 18429010879589695680
def w123 : Nat := 4899991162510656512
def w124 : Nat := 17365863670214492160
def w125 : Nat := 18446744072837188608
def w126 : Nat := 1080880403494993920
def w127 : Nat := 18446744073709486080
def w128 : Nat := 1085367506102701056
def w129 : Nat := 18442505391958978800
def w130 : Nat := 1085102592519883776
def w131 : Nat := 1085102592571146240
def w132 : Nat := 280375465148160
def w133 : Nat := 17361377598347673840
def w134 : Nat := 18446744069666246400
def w135 : Nat := 18374702976624234240
def w136 : Nat := 17365863670197780480
def w137 : Nat := 18446744073692778240
def w138 : Nat := 18446744073456845040
def w139 : Nat := 18446744069666307840
def w140 : Nat := 18446744073456844800
def w141 : Nat := 17361376567555522560
def w142 : Nat := 1085367506153045760
def w143 : Nat := 16773360
def w144 : Nat := 72057589758750960
def w145 : Nat := 17361641481138339840
def w146 : Nat := 17294086455919902720
def w147 : Nat := 71777214293668080
def w148 : Nat := 4042322160
def w149 : Nat := 18374966859414900480
def w150 : Nat := 4293980400
def w151 : Nat := 18446744069430374640
def w152 : Nat := 9799982325021313024
def w153 : Nat := 18446744073441116160
def w154 : Nat := 18446744069666242560
def w155 : Nat := 57421771435723980
def w156 : Nat := 18446744073441177600
def w157 : Nat := 9838263505978427528
def w158 : Nat := 9838263507865274504
def w159 : Nat := 14757395258954271744
def w160 : Nat := 3963298514892519168
def w161 : Nat := 1085367505901322240
def w162 : Nat := 868294004923223244
def w163 : Nat := 8574984534393648896
def w164 : Nat := 17940239237504338056
def w165 : Nat := 4899986764464144384
def w166 : Nat := 18374950366740541440
def w167 : Nat := 18446744072837185536
def w168 : Nat := 1080863910820642560
def w169 : Nat := 17307386354731069488
def w170 : Nat := 57646071807790284
def w171 : Nat := 18374966859163299840
def w172 : Nat := 922337200464252108
def w173 : Nat := 18062436906849446570
def w174 : Nat := 13421772
def w175 : Nat := 18446744073444274224
def w176 : Nat := 868082074056969420
def w177 : Nat := 1080863910836367600
def w178 : Nat := 251723520
def w179 : Nat := 17908714040105404552
def w180 : Nat := 18446744072849768640
def w181 : Nat := 14754004313567183040
def w182 : Nat := 65280
def w183 : Nat := 18442505391100182720
def w184 : Nat := 17361641481138340080
def w185 : Nat := 1085102592533253324
def w186 : Nat := 723401728391293610
def w187 : Nat := 17510262536618914560
def w188 : Nat := 17577817561821623040
def w189 : Nat := 720586935663372800
def w190 : Nat := 360293467831686400
def w191 : Nat := 216176080699011840
def w192 : Nat := 13474975696904305408
def w193 : Nat := 9838263507119278216
def w194 : Nat := 17361641481390059760
def w195 : Nat := 1148435428713492720
def w196 : Nat := 17941365429469219020
def w197 : Nat := 9857404096456984780
def w198 : Nat := 264913582878960
def w199 : Nat := 18446744072635858944
def w200 : Nat := 18446744070471565056
def w201 : Nat := 1056980736
def w202 : Nat := 18446744073692839680
def w203 : Nat := 71777214290460864
def w204 : Nat := 12297829382825361322
def w205 : Nat := 13907046379013849088
def w206 : Nat := 4557430888794701568
def w207 : Nat := 72057589755592896
def w208 : Nat := 54255126407332032
def w209 : Nat := 12632256
def w210 : Nat := 18442294285726396656
def w211 : Nat := 17365863669392523264
def w212 : Nat := 18446744069667225600
def w213 : Nat := 18374966855388368640
def w214 : Nat := 18446479095702163200
def w215 : Nat := 17365598692207165440
def w216 : Nat := 17365863666171248640
def w217 : Nat := 4294901760
def w218 : Nat := 18446744073658223616
def w219 : Nat := 18446744073708568320
def w220 : Nat := 18374966855388364800
def w221 : Nat := 1085102592570167040
def w222 : Nat := 67555025218498800
def w223 : Nat := 1081091509727579904
def w224 : Nat := 3435973836
def w225 : Nat := 4026593280
def w226 : Nat := 18442240478376099840
def w227 : Nat := 18446744073708503040
def w228 : Nat := 18446744069428006092
def w229 : Nat := 18432332555757604044
def w230 : Nat := 4278190080
def w231 : Nat := 72057589742960640
def w232 : Nat := 18446744073692835840
def w233 : Nat := 18446744073708506880
def w234 : Nat := 61680
def w235 : Nat := 18442241509168251120
def w236 : Nat := 3602051633040396
def w237 : Nat := 18446744073708503280
def w238 : Nat := 18446744072649228492
def w239 : Nat := 864916305201908940
def w240 : Nat := 18446744073457827840
def w241 : Nat := 18446462598984499200
def w242 : Nat := 14757395255733046476
def w243 : Nat := 4043243520
def w244 : Nat := 14757170082422243532
def w245 : Nat := 18442520853841248000
def w246 : Nat := 17510051430386381568
def w247 : Nat := 18446744073491460864
def w248 : Nat := 18374966855338085376
def w249 : Nat := 14469090115958114508
def w250 : Nat := 202165452
def w251 : Nat := 18374966859213583104
def w252 : Nat := 252702960
def w253 : Nat := 18374966859163238400
def w254 : Nat := 14757395258765525184
def w255 : Nat := 1085367506152980480
def w256 : Nat := 14757382013288497344
def w257 : Nat := 72041032660807920
def w258 : Nat := 14699960293392433152
def w259 : Nat := 18446462603011031040
def w260 : Nat := 18446744070471561984
def w261 : Nat := 4539684500539454208
def w262 : Nat := 18374966858357984256
def w263 : Nat := 13889326430589865164
def w264 : Nat := 17361658038221537280
def w265 : Nat := 4919131752921841728
def w266 : Nat := 17293822573129236480
def w267 : Nat := 225176747560140
def w268 : Nat := 71777218304471040
def w269 : Nat := 1080863910820577280
def w270 : Nat := 13892704130311179468
def w271 : Nat := 264913598607600
def w272 : Nat := 1148682818829742320
def w273 : Nat := 1152921500563537920
def w274 : Nat := 1152921500563603200
def w275 : Nat := 4026597120
def w276 : Nat := 17365880162872197120
def w277 : Nat := 14757395255545089228
def w278 : Nat := 17361641477111869680
def w279 : Nat := 17361641481122672640
def w280 : Nat := 18374966859414958080
def w281 : Nat := 17294086455919968000
def w282 : Nat := 14757395258966851776
def w283 : Nat := 13889313184911510732
def w284 : Nat := 12297829383899097770
def w285 : Nat := 202165260
def w286 : Nat := 17361641481139322880
def w287 : Nat := 1085102592570228480
def w288 : Nat := 14754017507706716352
def w289 : Nat := 13892690936171646156
def w290 : Nat := 18374742559042843392
def w291 : Nat := 225176545447116
def w292 : Nat := 13835269164735971328
def w293 : Nat := 18428729679490842624
def w294 : Nat := 4557430887737720832
def w295 : Nat := 4539628425446424576
def w296 : Nat := 13906834177581318144
def w297 : Nat := 18446744073705422784
def w298 : Nat := 18446462601966649344
def w299 : Nat := 1061093376
def w300 : Nat := 18374966856193687296
def w301 : Nat := 3233857728
def w302 : Nat := 6148914691152302160
def w303 : Nat := 18446462602775101440
def w304 : Nat := 18446744069414649600
def w305 : Nat := 13907046108447621312
def w306 : Nat := 17365863605790044400
def w307 : Nat := 18374966855136771840
def w308 : Nat := 3526372316402430192
def w309 : Nat := 3422604288
def w310 : Nat := 251662080
def w311 : Nat := 17361429550272098352
def w312 : Nat := 18442508690493862896
def w313 : Nat := 18442296759627559728
def w314 : Nat := 1081092385900908492
def w315 : Nat := 3234644172
def w316 : Nat := 17294102948594384640
def w317 : Nat := 1148435428713435120
def w318 : Nat := 18442521884633399280
def w319 : Nat := 1081145317077876720
def w320 : Nat := 18442256971050520320
def w321 : Nat := 3602876266761420
def w322 : Nat := 14703351238792891404
def w323 : Nat := 67555025218437360
def w324 : Nat := 18446744073709489920
def w325 : Nat := 281470681747200
def w326 : Nat := 1081145381502324480
def w327 : Nat := 18446744069616749772
def w328 : Nat := 360381428761908480
def w329 : Nat := 252641280
def w330 : Nat := 71777214293606400
def w331 : Nat := 18374966855388430080
def w332 : Nat := 1085350949055099120
def w333 : Nat := 6124983455580180480
def w334 : Nat := 57632877668253900
def w335 : Nat := 18446744072648445132
def w336 : Nat := 3674993372084322048
def w337 : Nat := 280375716806400
def w338 : Nat := 57421774656946380
def w339 : Nat := 868293180289502220
def w340 : Nat := 225176558816460
def w341 : Nat := 14757395255733832908
def w342 : Nat := 14757395258765528268
def w343 : Nat := 18374966859163303680
def w344 : Nat := 18429010879589711808
def w345 : Nat := 1152640029898506240
def w346 : Nat := 14754017507706719424
def w347 : Nat := 281406257299440
def w348 : Nat := 18446463633819894000
def w349 : Nat := 18378908608601456640
def w350 : Nat := 18446744069430313200
def w351 : Nat := 281470681743360
def w352 : Nat := 4042260480
def w353 : Nat := 18446462598985482240
def w354 : Nat := 14757394382794312704
def w355 : Nat := 17361640450346250240
def w356 : Nat := 1085102528146640640
def w357 : Nat := 17361657973812822000
def w358 : Nat := 14699974363705298124
def w359 : Nat := 17294087486712115440
def w360 : Nat := 18446744069431296000
def w361 : Nat := 281470681808640
def w362 : Nat := 18446742978492890880

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[1,0,3,2]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w3],[w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [801]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w6,w0],[w5,w6],[w7,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w5,w8],[w9,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w5,w2,w3],[w10,w5,w3],[w5,w6,w3],[w11,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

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
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 1944458809204022012
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,0,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[2,1,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(1,0,1)]),(0,[(1,0,2)]),(1,[(0,1,2)]),(0,[(2,0,2)]),(1,[(3,1,2)]),(2,[(3,1,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,6,7,9,11,12],[0,1,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64,128,512,2048,4096]
def s5_QM : List Nat := [1,2,256,1024,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 11 11 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1,7,4,6,10,11,13,14,5,12,16,19,20],[37,15,17,18,21,29,30,9,31,32,33,34,35,39,8,22],[23,24,25,26,27,28,36,38,40,41,42,43,44,45]]
def s5_d_3 : List (List Nat) := [[w12,w3,w13,w14],[w15,w16,w12,w3],[w15,w0,w3,w17],[w15,w0,w18,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [4]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 4 = s5_d_3.length := rfl
def s5_d_4_0 : List (List Nat) := [[w5,w0,w3,w1,w14],[w5,w0,w19,w3,w14],[w5,w0,w20,w3,w14],[w5,w20,w3,w14],[w21,w5,w0,w3,w14],[w22,w5,w0,w23,w14],[w5,w0,w24,w3,w14],[w5,w0,w3,w25,w14],[w4,w5,w0,w23,w14],[w4,w11,w5,w0,w14],[w5,w0,w12,w3,w14],[w5,w12,w3,w14],[w5,w0,w3,w13,w14],[w15,w0,w12,w3,w14],[w15,w12,w3,w14],[w26,w15,w3,w14],[w15,w0,w3,w13,w14],[w27,w15,w0,w3,w14],[w15,w0,w3,w23,w14],[w11,w15,w0,w3,w14],[w28,w0,w3,w23,w14],[w11,w28,w0,w3,w14],[w29,w5,w3,w23,w14],[w5,w0,w30,w23,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_0 : LevelN true s5_T 4 s5_d_4_0 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 53 [6967104022674285856,64198723586367553,2442116762588840993,1417634129980]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_1 : List (List Nat) := [[w31,w5,w0,w23,w14],[w5,w0,w3,w17,w14],[w32,w5,w0,w3,w14],[w5,w0,w18,w3,w14],[w31,w11,w5,w0,w14],[w5,w0,w3,w33,w14],[w5,w0,w3,w34,w14],[w31,w5,w35,w3,w14],[w5,w0,w35,w3,w14],[w5,w35,w3,w14],[w31,w5,w36,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_1 : LevelN true s5_T 4 s5_d_4_1 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 9 [62062569363]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4 : List (List Nat) := (s5_d_4_0 ++ s5_d_4_1)
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := (LevelN_append s5_l_4_0 s5_l_4_1)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 35 = s5_d_4.length := by decide +kernel
def s5_d_5 : List (List Nat) := [[w37,w5,w0,w3,w14],[w22,w5,w0,w3,w14],[w4,w5,w0,w3,w14],[w15,w5,w0,w3,w14],[w15,w0,w3,w14],[w28,w0,w3,w14],[w5,w0,w3,w23,w14],[w11,w5,w0,w3,w14],[w29,w5,w0,w3,w14],[w5,w0,w30,w3,w14],[w31,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 35) (nx := s5_x_4) (decHints s5_P 229 [16154888030606462467,14393333644395041,167389788188881170,153275292998379443,5520044256736772622,2314885414948844322,8965577520708640800,12340110009034771522,15837778766996970420,160769699911691211,4590104052105980674,5908764153715212483,4520405343902191843,14209173493036315445,2535865218604684733,5842589646167543840,12812986969017700833,5963259455575634645,225]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 11 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 11) (nx := s5_x_5) (decHints s5_P 26 [12686758487659317251,1246154804488796978,155]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 7596508658203900
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,17,19,20],[0,1,8,9,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,1048576]
def s6_QM : List Nat := [1,2,256,512,65536,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_7 : List (List Nat) := [[w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [118752]) s6_cfg (LevelN_nil true s6_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 1926129950364728572
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,21,29),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(18374966859414961920,7,[0,1,2,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,17,19,20,21,23,25,27,28],[0,1,8,9,16,18,22,24,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,8388608,33554432,134217728,268435456]
def s7_QM : List Nat := [1,2,256,512,65536,262144,4194304,16777216,67108864,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_7 : List (List Nat) := [[w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [126944]) s7_cfg (LevelN_nil true s7_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 12609145457021333244
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s8_QM : List Nat := [1,2,256,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,1]]
def s8_d_3 : List (List Nat) := [[w28,w0,w3,w14],[w5,w3,w23,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 211109453807616750
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512]
def s9_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 1080317444951510782
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 777445748555516618
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,64,128,512,2048]
def s11_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 786453085251308266
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,2048]
def s12_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 49254805221080316
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (3689348814741910323,4,[2,0,4,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (1085102592571150095,4,[1,0,4,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false),(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[1,2,4,3],false),(3689348814741910323,4,[2,0,4,3],false),(1085102592571150095,4,[1,0,4,3],false),(2459565876494606882,3,[2,4,3],false),(723401728380766730,3,[1,4,3],false),(23925738098196565,3,[1,2,4],false),(14355442858917939,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(0,[(3,0,3)]),(0,[(1,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,17,18,19,21,23],[0,1,8,9,16,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,8388608]
def s13_QM : List Nat := [1,2,256,512,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 11 11 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4,11,5,9,7,12,13,6,14,10,15,16],[17,18,8,19,20,21,22,23]]
def s13_d_3 : List (List Nat) := [[w39,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w40,w3,w23,w14,w38],[w7,w40,w3,w14,w38],[w41,w40,w0,w3,w38],[w41,w42,w0,w3,w38],[w43,w5,w23,w14,w38],[w41,w5,w3,w23,w38],[w7,w5,w14,w38,w44],[w41,w7,w5,w3,w38],[w45,w5,w0,w3,w38],[w5,w0,w46,w14,w38],[w47,w5,w0,w3,w38],[w48,w41,w0,w3,w38],[w49,w41,w0,w3,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 3 [2165]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 13 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w40,w0,w3,w14,w38],[w42,w0,w3,w14,w38],[w5,w0,w3,w23,w14,w38],[w5,w3,w23,w14,w38],[w7,w5,w3,w14,w38],[w5,w0,w3,w14,w38,w50],[w51,w5,w0,w3,w14,w38],[w5,w0,w3,w14,w38,w44],[w43,w5,w0,w3,w14,w38],[w41,w5,w0,w3,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 13) (nx := s13_x_4) (decHints s13_P 64 [12759395424500023777,3509758812027467616,7209757995590501043,10016593499486120315,14680393016065266843,28801350144]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 10 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 10) (nx := s13_x_5) (decHints s13_P 37 [2388337030739337505,3797411914325277241,11181884495794135131]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 434041037028460038
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4]
def s14_QM : List Nat := [1,8,16,32,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 63 2 6 64 65 4095 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w52,w23],[w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w5,w3,w23],[w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [16]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12306]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 480203637594392234
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,128,512,1024]
def s15_QM : List Nat := [1,4,16,64,256,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2]]
def s15_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 17 [2306157477627826656,36573664]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 480458724292095658
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,25,29),(3,2,10),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,7,9,10,11,13,14,15,17,19,21,23,25,26],[0,2,4,6,8,12,16,18,20,22,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,8388608,33554432,67108864]
def s16_QM : List Nat := [1,4,16,64,256,4096,65536,262144,1048576,4194304,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_6 : List (List Nat) := [[w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [126944]) s16_cfg (LevelN_nil true s16_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 7957419012188434030
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64]
def s17_QM : List Nat := [1,16,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 7 5 3 8 4681 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,0,2,3]]
def s17_d_1 : List (List Nat) := [[w53,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 1 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w22,w5,w0],[w4,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 1) (nx := s17_x_1) (decHints s17_P 1 [0]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 4 [12801]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 499344228072949486
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,512,1024]
def s18_QM : List Nat := [1,16,256,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 7523657422912186
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,17,25),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,7,9,11,12,13,15,17,19,20],[0,2,6,8,10,14,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,128,512,2048,4096,8192,32768,131072,524288,1048576]
def s19_QM : List Nat := [1,4,64,256,1024,16384,65536,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := [[w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [992]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 1943895850660535034
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s20_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 283445224304213998
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,24,28),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,4,16,20,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,16777216,33554432]
def s21_QM : List Nat := [1,16,65536,1048576,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2528]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 283168147373949934
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,256,512]
def s22_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 7318461065330714
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s14_B s14_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16]
def s23_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 8191 3 13 8192 67117057 549755813887 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [2016]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 7704087667619293930
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s24_B s17_B s17_L (by decide +kernel)
def s24_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384]
def s24_QM : List Nat := [1,4,16,256,1024,4096,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [2272]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 4539134736135503614
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s25_B s17_B s17_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s25_QM : List Nat := [1,256,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 12 4 16 18764998447377 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [1504]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 1925881177268951738
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s26_B s17_B s17_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s26_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 3381691970726276846
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s27_QM : List Nat := [1,16,256,4096,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 768651863144451276
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,25,29),(3,21,29),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,4,2,3],false) := mkSlice (w := 1) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[1,4,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,6,7,10,11,14,15,17,19,21,23,25,27],[0,1,4,5,8,9,12,13,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,64,128,1024,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728]
def s28_QM : List Nat := [1,2,16,32,256,512,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 9838298793429739680
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,7,11,13,15,19,23,27,31],[0,1,2,3,4,6,8,9,10,12,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide)) (by decide +kernel)
def s29_PM : List Nat := [32,128,2048,8192,32768,524288,8388608,134217728,2147483648]
def s29_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_4 : List (List Nat) := [[w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 12103054634188714
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,19,23),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s30_B s9_B s9_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,4,[0,3,2,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,19,21],[0,2,4,6,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152]
def s30_QM : List Nat := [1,4,16,64,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 12316407014408104684
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s31_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 9845019008500271264
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide)) (by decide +kernel)
def s32_PM : List Nat := [32,128,2048,32768]
def s32_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 4095 4 12 4096 68736258049 281474976710655 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := []
def s32_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def stop_T : Nat := 4034944887302418672
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,7,15),(4,8,24),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,8,[4,5,2,0,3],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,8,[4,5,2,1,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4919131752989213764,7,[4,5,2,3],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (12297829382473034410,7,[4,2,5,1,3],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,7,[2,4,0,3,1],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3435973836,6,[2,4,0,3],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18374966859414961920,6,[4,5,2,0,1],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446462603027742720,6,[5,2,0,3,1],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14757170082422194176,5,[5,2,0,3],false) := mkSlice (w := 18) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689348814741910323,5,[4,2,5,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (14699973487531969536,5,[4,5,2,0],false) := mkSlice (w := 10) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4278255360,5,[2,4,0,1],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4294901760,5,[2,0,3,1],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1431655765,5,[2,3,4,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (6148820867675914240,5,[5,2,3,1],false) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6124988953138320640,5,[4,5,2,1],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (2459565876494606882,5,[4,2,5,3],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1229782938247303441,5,[4,2,5,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4919056694140731392,4,[5,2,3],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4899991162510656512,4,[4,5,2],false) := mkSlice (w := 10) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1426085120,4,[2,4,1],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3435921408,4,[2,0,3],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1431633920,4,[2,3,1],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (3422604288,4,[2,4,0],false) := mkSlice (w := 10) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1085102592571150095,5,[4,5,0,1,3],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17361641481138401520,5,[3,1,5,0,4],true) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (281470681808895,5,[2,0,1,5,3],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,5,0,4],true) := mkSlice (w := 12) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (723401728380766730,4,[5,4,3,1],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (5787213827046133840,4,[3,1,5,4],true) := mkSlice (w := 4) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (187647121205930,4,[2,5,1,3],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (12297641735351828480,4,[2,5,3,1],false) := mkSlice (w := 17) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2863311530,4,[2,4,3,1],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (868082074056920076,4,[5,4,3,0],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (1085086035472220160,4,[5,3,0,1],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (225176545447116,4,[2,5,0,3],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (289360691352306692,3,[4,5,3],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (18764712120593,3,[2,5,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (37529424241186,3,[2,5,3],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (75058848482372,3,[2,5,3],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (144680345676153346,3,[4,5,3],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (72340172838076673,3,[4,5,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (5764695485306654720,3,[1,5,4],true) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (723390690314813440,3,[5,3,1],false) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (2863267840,3,[2,3,1],false) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (868068828377776128,3,[5,3,0],false) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,8,[4,5,2,0,3],false),(6148914691236517205,8,[4,5,2,1,3],false),(4919131752989213764,7,[4,5,2,3],false),(12297829382473034410,7,[4,2,5,1,3],false),(4294967295,7,[2,4,0,3,1],false),(3435973836,6,[2,4,0,3],false),(18374966859414961920,6,[4,5,2,0,1],false),(18446462603027742720,6,[5,2,0,3,1],false),(14757170082422194176,5,[5,2,0,3],false),(3689348814741910323,5,[4,2,5,3],false),(14699973487531969536,5,[4,5,2,0],false),(4278255360,5,[2,4,0,1],false),(4294901760,5,[2,0,3,1],false),(1431655765,5,[2,3,4,1],false),(6148820867675914240,5,[5,2,3,1],false),(6124988953138320640,5,[4,5,2,1],false),(2459565876494606882,5,[4,2,5,3],false),(1229782938247303441,5,[4,2,5,3],false),(4919056694140731392,4,[5,2,3],false),(1145324612,4,[2,3,4],false),(4899991162510656512,4,[4,5,2],false),(1426085120,4,[2,4,1],false),(3435921408,4,[2,0,3],false),(1431633920,4,[2,3,1],false),(3422604288,4,[2,4,0],false),(1085102592571150095,5,[4,5,0,1,3],false),(17361641481138401520,5,[3,1,5,0,4],true),(281470681808895,5,[2,0,1,5,3],false),(17294086455919964160,4,[1,5,0,4],true),(723401728380766730,4,[5,4,3,1],false),(5787213827046133840,4,[3,1,5,4],true),(187647121205930,4,[2,5,1,3],false),(12297641735351828480,4,[2,5,3,1],false),(2863311530,4,[2,4,3,1],false),(868082074056920076,4,[5,4,3,0],false),(1085086035472220160,4,[5,3,0,1],false),(225176545447116,4,[2,5,0,3],false),(289360691352306692,3,[4,5,3],false),(18764712120593,3,[2,5,3],false),(37529424241186,3,[2,5,3],false),(75058848482372,3,[2,5,3],false),(144680345676153346,3,[4,5,3],false),(72340172838076673,3,[4,5,3],false),(5764695485306654720,3,[1,5,4],true),(723390690314813440,3,[5,3,1],false),(2863267840,3,[2,3,1],false),(868068828377776128,3,[5,3,0],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(21,[(0,0,1)]),(0,[(1,1,2)]),(21,[(0,0,2)]),(41,[(0,0,2),(1,3,1)]),(28,[(1,1,3)]),(41,[(0,0,2)]),(0,[(3,3,4),(0,0,2)]),(2,[(0,0,2),(3,4,3)]),(2,[(0,0,2),(1,4,1)]),(1,[(1,1,2)]),(3,[(1,1,2)]),(16,[(1,1,2)]),(2,[(1,1,2)]),(15,[(3,1,2),(2,4,0)]),(15,[(3,0,2),(1,0,1)]),(0,[(2,0,2),(3,3,4)]),(0,[(0,0,4)]),(0,[(0,0,4),(0,3,4)]),(0,[(0,0,4),(1,5,1)]),(1,[(0,0,4),(1,5,1)]),(37,[(0,0,2),(1,3,1)]),(2,[(0,0,3),(1,4,1)]),(3,[(0,0,4),(1,5,2)]),(21,[(2,0,1)]),(0,[(3,2,4)]),(1,[(0,0,4)]),(2,[(0,0,3)]),(3,[(0,0,4)]),(0,[(3,2,4),(1,1,2)]),(1,[(0,2,3),(3,5,4)]),(2,[(3,2,3)]),(2,[(3,2,3),(0,0,3)]),(12,[(0,0,3),(3,4,2)]),(0,[(0,0,4),(1,1,2)]),(0,[(1,1,2),(0,5,4)]),(2,[(1,1,2),(1,1,3)]),(5,[(2,0,2)]),(1,[(3,2,4)]),(3,[(3,1,4)]),(2,[(0,0,3),(1,1,2)]),(2,[(1,1,2),(1,0,1)]),(1,[(3,2,4),(1,5,1)]),(1,[(3,1,2),(0,2,3)]),(1,[(3,1,2)]),(1,[(1,1,4)]),(2,[(1,1,3)]),(3,[(1,2,4)]),(1,[(3,1,4)]),(2,[(3,1,3)]),(3,[(3,2,4)]),(1,[(3,0,4),(0,2,3)]),(1,[(3,0,4)]),(1,[(0,2,3),(1,0,1)]),(1,[(1,0,1)]),(2,[(1,0,1),(0,4,3)]),(1,[(2,0,1)]),(1,[(2,0,1),(0,2,3)]),(3,[(1,0,1)]),(10,[(1,0,2)]),(21,[(1,0,1)]),(20,[(1,0,1)]),(21,[(3,0,1)]),(2,[(1,1,3),(1,0,1)]),(16,[(1,0,2)]),(3,[(1,0,2)]),(0,[(0,2,4)]),(2,[(0,2,3)]),(0,[(3,0,4)]),(14,[(3,1,2)]),(30,[(1,2,3)]),(12,[(3,0,2),(0,2,3)]),(1,[(0,0,2)]),(1,[(0,0,2),(3,5,4)]),(1,[(0,0,2),(1,5,1)]),(16,[(1,1,2),(1,0,2)]),(2,[(0,0,2),(1,1,2)]),(3,[(3,0,4),(0,3,4)]),(3,[(3,0,4)]),(16,[(3,0,3)]),(3,[(0,3,4),(1,2,4)]),(16,[(1,2,3)]),(16,[(1,2,3),(1,0,2)]),(3,[(3,2,4),(0,3,4)]),(16,[(3,2,3)]),(0,[(0,0,2)]),(2,[(0,0,2)]),(16,[(1,0,2),(0,4,3)]),(1,[(2,0,2),(1,5,1)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(42,[(0,0,2),(1,3,1)]),(1,[(0,0,4),(1,5,2)]),(23,[(0,0,1)]),(23,[(0,0,1),(1,0,1)]),(30,[(0,0,3),(1,4,2)]),(23,[(2,0,1)]),(1,[(0,0,4),(3,5,2)]),(43,[(1,1,2)]),(12,[(3,0,2)]),(1,[(0,2,4)]),(1,[(0,0,2),(0,5,4)]),(0,[(0,2,4),(0,0,4)]),(1,[(0,2,4),(0,0,4)]),(2,[(0,2,3),(0,0,3)]),(37,[(0,0,2)]),(12,[(0,0,2)]),(3,[(1,1,4)]),(0,[(3,2,4),(1,5,1)]),(3,[(3,1,4),(1,5,2)]),(1,[(3,2,4),(3,5,0)]),(14,[(3,1,2),(1,4,0)]),(1,[(1,1,2),(1,0,1)]),(3,[(3,3,4),(2,0,1)]),(3,[(2,0,1)]),(3,[(1,1,2),(2,0,1)]),(14,[(3,1,3),(1,0,1)]),(2,[(0,0,2),(1,1,3)]),(14,[(3,1,3),(1,0,2)]),(2,[(3,1,3),(0,0,2)]),(3,[(1,0,1),(0,5,4)]),(3,[(0,0,4),(1,1,2)]),(3,[(3,2,4),(1,1,2)]),(3,[(1,1,2),(1,0,2)]),(3,[(2,1,2)]),(21,[(0,0,1),(1,0,1)]),(12,[(1,0,2)]),(3,[(2,1,2),(0,0,4)]),(1,[(3,1,2),(0,0,4)]),(2,[(3,1,2),(0,0,3)]),(3,[(2,1,2),(1,2,4)]),(1,[(0,0,2),(0,0,4)]),(0,[(0,0,4),(1,5,2)]),(3,[(0,0,4),(1,5,1)]),(3,[(0,0,4),(1,2,4)]),(3,[(3,2,4),(0,0,4)]),(3,[(1,2,4),(1,0,2)]),(3,[(1,0,2),(0,5,4)]),(3,[(2,0,2)]),(8,[(1,0,3),(0,2,3)]),(2,[(3,1,3),(2,0,2)]),(40,[(1,0,1)]),(1,[(0,0,4),(0,5,2)]),(14,[(1,0,2),(3,1,2)]),(12,[(2,0,2)]),(21,[(3,0,1),(2,0,1)]),(0,[(0,0,4),(3,5,2)]),(43,[(0,0,2),(1,3,1)]),(2,[(3,1,3),(0,4,0)]),(1,[(2,0,4)]),(1,[(1,1,4),(0,5,0)]),(17,[(1,0,2),(0,4,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,7,12,13,14,22,23,24,25,26,32,33,34,35,51,58],[0,1,2,3,8,9,10,15,16,17,18,30,44,45,59,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,128,4096,8192,16384,4194304,8388608,16777216,33554432,67108864,4294967296,8589934592,17179869184,34359738368,2251799813685248,288230376151711744]
def stop_QM : List Nat := [1,2,4,8,256,512,1024,32768,65536,131072,262144,1073741824,17592186044416,35184372088832,576460752303423488,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 198 198 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[11,10,24,7,6,21,12,38,8,5,35,22,14,28,16,4],[27,15,25,23,51,31,26,0,36,13,1,2,18,29,50,44],[3,47,67,39,20,43,41,141,144,19,17,30,106,70,34,52],[9,108,65,40,145,46,63,66,37,61,71,54,282,32,49,58],[199,206,232,110,55,203,205,33,201,204,211,214,223,226,230,426],[200,202,215,227,231,238,240,241,249,255,317,325,330,355,88,208],[210,212,213,218,219,220,221,229,237,239,253,254,257,121,133,283],[293,339,69,436,154,72,207,209,216,222,233,235,236,242,243,247],[250,256,258,262,265,270,284,295,332,333,334,336,347,350,357,365],[374,401,616,178,198,217,224,244,246,248,251,259,260,261,264,268],[269,274,288,300,307,308,309,312,313,314,318,323,326,329,331,345],[358,362,363,368,380,389,391,392,398,420,421,433,439,143,225,228],[252,263,128,271,278,279,286,116,289,290,291,294,298,299,316,322],[337,341,344,351,359,360,364,370,372,373,378,379,381,383,393,397],[404,417,418,423,431,438,441,125,544,667,148,137,139,234,245,266],[272,273,275,276,277,281,285,287,292,302,306,310,311,315,319,321],[327,338,340,342,343,346,349,352,354,356,361]]
def stop_d_2 : List (List Nat) := [[w54,w55,w5],[w56,w57,w58],[w55,w5,w57],[w55,w59,w14],[w60,w55,w0],[w55,w61,w14],[w55,w0,w62],[w55,w5,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 10 [4358424769872018556,31804]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 8 = stop_d_2.length := rfl
def stop_d_3_0 : List (List Nat) := [[w64,w3,w65,w66],[w67,w3,w68,w66],[w69,w3,w65,w66],[w70,w3,w68,w66],[w69,w3,w71,w65],[w72,w73,w71,w74],[w75,w5,w71,w74],[w72,w76,w71,w74],[w77,w5,w71,w74],[w72,w78,w71,w74],[w55,w5,w72,w38],[w3,w79,w80,w66],[w55,w5,w72,w80],[w55,w5,w72,w81],[w3,w79,w66],[w55,w5,w72,w66],[w55,w5,w72],[w72,w76,w82,w81],[w72,w78,w82,w81],[w83,w84,w3,w66],[w0,w85,w71,w74],[w86,w87,w14,w81],[w15,w88,w74,w66],[w0,w89,w74,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_0 : LevelN true stop_T 3 stop_d_3_0 := levelStep_fast (nl := 8) (nx := stop_x_2) (decHints stop_P 27 [14321707140736926181,14107178128506667971,14106339868724169724,5489612]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_1 : List (List Nat) := [[w0,w90,w74,w66],[w0,w90,w71,w74],[w91,w15,w71,w74],[w92,w87,w14,w81],[w55,w15,w0,w38],[w93,w3,w57,w66],[w94,w95,w14,w66],[w3,w96,w80,w66],[w55,w15,w0,w80],[w0,w89,w81,w58],[w55,w15,w0,w81],[w56,w14,w97,w58],[w3,w98,w14,w66],[w3,w56,w57,w66],[w99,w5,w3,w66],[w55,w5,w14,w97],[w5,w100,w57,w58],[w0,w90,w81,w58],[w101,w3,w97,w66],[w102,w3,w57,w66],[w103,w104,w5,w57],[w103,w95,w14,w66],[w105,w3,w95,w66],[w3,w96,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_1 : LevelN true stop_T 3 stop_d_3_1 := levelStep_fast (nl := 8) (nx := stop_x_2) (decHints stop_P 42 [14761740595224153036,5832655058520296572,14395048471155556575,13221532730657821180,14107179747704066552,1062969036099011]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_2 : List (List Nat) := [[w106,w105,w3,w66],[w55,w10,w0,w14],[w56,w107,w14,w58],[w59,w3,w108,w66],[w105,w59,w3,w66],[w59,w100,w14,w58],[w55,w0,w56,w14],[w55,w15,w0,w66],[w55,w15,w0],[w55,w5,w107,w14],[w109,w55,w5,w14],[w110,w3,w14,w66],[w105,w55,w5,w0],[w105,w111,w3,w66],[w112,w55,w0,w14],[w113,w55,w5,w14],[w114,w55,w5,w14],[w115,w55,w5,w0],[w116,w0,w3,w66],[w0,w90,w82,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_2 : LevelN true stop_T 3 stop_d_3_2 := levelStep_fast (nl := 8) (nx := stop_x_2) (decHints stop_P 49 [14227935330065435845,14755977989603783628,14754856464942064119,8629966452214776775,14109231866592377980,14395698002621363148,32195]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3 : List (List Nat) := (stop_d_3_0 ++ (stop_d_3_1 ++ stop_d_3_2))
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := (LevelN_append stop_l_3_0 (LevelN_append stop_l_3_1 stop_l_3_2))
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 68 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := [[w105,w28,w0,w3,w66],[w117,w5,w68,w38,w74],[w5,w6,w3,w68,w66],[w5,w6,w80,w68,w74],[w64,w3,w80,w81,w65],[w64,w3,w68,w38,w81],[w67,w3,w14,w65,w66],[w67,w3,w80,w68,w81],[w5,w3,w68,w38,w66],[w5,w3,w80,w68,w66],[w15,w3,w65,w66],[w5,w3,w68,w65,w66],[w5,w3,w68,w66],[w70,w3,w80,w68,w81],[w5,w3,w68,w71,w65],[w15,w3,w71,w65],[w118,w5,w3,w119,w66],[w5,w3,w14,w120,w66],[w15,w3,w81,w66,w121],[w15,w3,w71,w122,w81],[w123,w72,w3,w66,w58],[w104,w123,w72,w3,w66],[w5,w3,w124,w38,w125],[w126,w5,w3,w125,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 45 [1106020281106263157,8439558170087584181,13623201066581553935,6293251824393638129,14013901178296973142,247507]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w5,w3,w124,w125,w127],[w84,w5,w3,w125,w127],[w128,w5,w3,w14,w127],[w5,w3,w129,w125,w127],[w5,w3,w129,w125,w66],[w105,w5,w3,w125,w127],[w130,w5,w3,w14,w127],[w131,w5,w3,w71,w125],[w5,w3,w82,w125,w127],[w132,w5,w72,w133,w134],[w5,w72,w3,w135,w66],[w94,w31,w5,w72,w66],[w5,w72,w3,w136,w80],[w5,w72,w3,w66,w137],[w5,w72,w3,w136,w66],[w132,w31,w5,w72,w138],[w5,w72,w3,w139,w127],[w84,w5,w72,w74,w127],[w5,w72,w3,w71,w140],[w5,w72,w141,w71,w74],[w142,w5,w72,w3,w127],[w143,w5,w72,w3,w66],[w144,w5,w72,w3,w66],[w5,w72,w100,w74,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 19 [14323892796439333749,14040180812661962584,966]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w5,w72,w145,w71,w74],[w5,w72,w146,w71,w74],[w147,w5,w72,w3,w71],[w5,w72,w3,w87,w66],[w148,w104,w5,w72,w66],[w105,w5,w72,w3,w66],[w5,w72,w3,w149,w66],[w5,w72,w100,w38,w58],[w103,w104,w5,w72,w38],[w150,w5,w72,w3,w66],[w5,w72,w100,w129,w66],[w5,w72,w3,w151,w66],[w94,w152,w3,w66],[w94,w104,w5,w72,w66],[w152,w100,w3,w80,w66],[w5,w72,w100,w80,w58],[w103,w152,w3,w80,w66],[w103,w104,w5,w72,w80],[w5,w72,w100,w81,w58],[w103,w104,w5,w72,w81],[w152,w100,w3,w66],[w5,w72,w100,w66,w58],[w5,w72,w100,w58],[w103,w152,w3,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 109 [6988248981511540619,4326706150192107580,18194788284490106221,5968339064200638274,2194726490132019030,8455328254490627132,18213072769339112652,14920409057786317906,16628816316550900828,14108876873871188930,2178840878824750275,5773503931915058331,16411631367756266556,838852]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w103,w104,w5,w72,w66],[w103,w104,w5,w72],[w5,w72,w145,w82,w81],[w5,w72,w3,w71,w153],[w5,w72,w146,w82,w81],[w5,w72,w3,w71,w151],[w5,w72,w3,w71,w154],[w155,w5,w3,w71,w156],[w144,w5,w0,w30,w66],[w155,w5,w30,w71,w74],[w147,w5,w0,w30,w71],[w5,w0,w30,w87,w66],[w105,w5,w0,w3,w66],[w10,w0,w30,w129,w66],[w5,w30,w129,w97,w66],[w94,w157,w30,w80,w66],[w103,w157,w30,w80,w66],[w158,w3,w14,w38,w134],[w15,w0,w3,w136,w80],[w15,w0,w3,w136,w66],[w5,w159,w3,w124,w38],[w160,w3,w14,w38,w140],[w161,w160,w3,w14,w38],[w86,w14,w38,w140,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 34 [4340346312853341999,9286148408953552076,15191433660403078140,7784954374720505681,1829]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w162,w5,w14,w74,w66],[w162,w5,w71,w14,w74],[w83,w3,w14,w38,w140],[w84,w163,w3,w38,w140],[w84,w5,w0,w71,w74],[w83,w84,w3,w80,w81],[w84,w157,w3,w66],[w0,w73,w14,w74,w66],[w0,w73,w71,w14,w74],[w0,w73,w87,w14,w81],[w118,w0,w73,w129,w81],[w150,w0,w73,w14,w81],[w3,w164,w14,w66],[w165,w3,w166,w38,w167],[w168,w5,w0,w3,w66],[w5,w169,w14,w74,w66],[w170,w15,w3,w74,w66],[w170,w5,w3,w171,w66],[w172,w5,w14,w74,w66],[w0,w173,w14,w74,w66],[w144,w15,w0,w3,w66],[w174,w15,w3,w74,w66],[w15,w0,w100,w74,w66],[w5,w88,w14,w74,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 35 [11957547457984724495,10590266892124288343,14364103034591953383,15526401268074089974,3430532314152411890,10]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w5,w3,w14,w175,w66],[w174,w5,w3,w171,w66],[w0,w56,w14,w74,w66],[w109,w5,w14,w74,w66],[w176,w5,w71,w14,w74],[w105,w5,w0,w71,w74],[w0,w76,w71,w14,w74],[w155,w15,w3,w71,w74],[w15,w0,w146,w71,w74],[w147,w15,w0,w3,w71],[w0,w78,w71,w14,w74],[w91,w5,w71,w14,w74],[w15,w0,w3,w87,w66],[w0,w173,w87,w14,w81],[w177,w5,w0,w14,w81],[w148,w104,w15,w0,w66],[w3,w95,w14,w38,w66],[w0,w3,w89,w38,w66],[w15,w0,w100,w38,w58],[w55,w5,w0,w14,w38],[w101,w0,w3,w38,w66],[w103,w104,w15,w0,w38],[w178,w157,w3,w80,w153],[w118,w0,w173,w129,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 40 [1092701210070480781,1294438276655019718,1295699253507242847,15868699871863502351,18194788174219996571,14709309724870827041]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w150,w0,w173,w14,w81],[w3,w179,w14,w66],[w5,w3,w14,w180,w66],[w118,w5,w181,w3,w66],[w182,w5,w181,w3,w66],[w150,w15,w0,w3,w66],[w93,w3,w14,w97,w66],[w5,w3,w57,w129,w66],[w5,w3,w14,w183,w66],[w15,w0,w100,w129,w66],[w105,w5,w0,w129,w66],[w177,w5,w0,w14,w66],[w5,w0,w184,w129,w66],[w15,w0,w3,w151,w66],[w94,w5,w3,w57,w66],[w94,w157,w100,w14,w66],[w94,w104,w15,w0,w66],[w3,w95,w80,w14,w66],[w105,w157,w3,w80,w66],[w0,w3,w89,w80,w66],[w15,w0,w100,w80,w58],[w55,w5,w0,w80,w14],[w101,w0,w3,w80,w66],[w103,w104,w15,w0,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 51 [10024209374168662503,13082125145378136012,14228950197182512320,14163782124439357692,3601973463198581501,57475833567322076]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w15,w88,w3,w81,w66],[w0,w3,w89,w81,w66],[w15,w0,w100,w81,w58],[w3,w56,w14,w97,w66],[w105,w5,w3,w97,w66],[w185,w5,w3,w14,w66],[w5,w100,w14,w97,w58],[w5,w100,w3,w57,w66],[w0,w56,w14,w81,w58],[w55,w5,w0,w14,w81],[w101,w0,w3,w81,w66],[w15,w3,w97,w66,w58],[w102,w3,w14,w97,w66],[w5,w3,w57,w66,w58],[w103,w104,w15,w0,w81],[w103,w104,w5,w14,w97],[w103,w5,w3,w57,w66],[w104,w15,w3,w97,w66],[w104,w5,w3,w57,w66],[w0,w3,w95,w14,w66],[w105,w157,w0,w3,w66],[w100,w3,w95,w14,w66],[w3,w95,w14,w66],[w103,w157,w100,w14,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 98 [17951263416998099157,14933779098917390349,5716969323387366391,11672538364530390977,4585211217436233807,9020693522560115455,8697145544693373727,17441212086151666719,2665224763575422064,12332253086261333884,14210254807165070396,15914819744995001846,7812685384613937999,877183433925]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w105,w157,w100,w3,w66],[w105,w157,w3,w66],[w105,w10,w0,w3,w66],[w10,w0,w100,w14,w58],[w3,w56,w107,w14,w66],[w59,w100,w3,w14,w66],[w0,w3,w56,w108,w66],[w105,w0,w3,w56,w66],[w0,w100,w56,w14,w58],[w186,w105,w0,w3,w66],[w0,w3,w89,w14,w66],[w105,w15,w0,w3,w66],[w0,w3,w89,w66],[w15,w0,w100,w66,w58],[w15,w0,w100,w58],[w105,w5,w3,w107,w66],[w5,w100,w107,w14,w58],[w109,w5,w3,w108,w66],[w109,w105,w5,w3,w66],[w109,w5,w100,w14,w58],[w5,w3,w187,w14,w66],[w5,w3,w188,w14,w66],[w29,w3,w56,w14,w66],[w105,w29,w5,w3,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 101 [6869516500597077356,4968534496242011485,2250769312648711775,10123120895982523645,14235663974373741813,2835780953857027159,9003536540042250092,11212692570301582396,15005883442910690428,4387059971043323000,7275499007326817909,6304067595796240245,108]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_9 : List (List Nat) := [[w105,w5,w0,w100,w58],[w189,w105,w0,w3,w66],[w190,w105,w0,w3,w66],[w77,w105,w5,w3,w66],[w191,w105,w5,w3,w66],[w55,w5,w0,w14,w66],[w55,w5,w0,w100,w14],[w55,w5,w0,w14],[w192,w0,w3,w66,w58],[w10,w72,w3,w66,w58],[w26,w0,w3,w66,w58],[w101,w0,w3,w66],[w103,w104,w10,w0,w14],[w103,w104,w15,w0,w66],[w103,w104,w15,w0],[w103,w55,w5,w0,w14],[w104,w192,w0,w3,w66],[w104,w10,w72,w3,w66],[w104,w26,w0,w3,w66],[w193,w3,w194,w14,w81],[w0,w76,w14,w82,w81],[w15,w0,w3,w71,w153],[w15,w0,w146,w82,w81],[w0,w78,w14,w82,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_9 : LevelN true stop_T 4 stop_d_4_9 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 105 [17693929109418949756,15892477926058003462,17856145319263403823,8060446048898142177,15910262458737960689,11170046068476857564,15121314861618511003,2357870926565422840,14757297358074486076,14768134167560736631,14397097371487935356,15260121636348087747,1004422103960613830,2621046636761032]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_10 : List (List Nat) := [[w195,w5,w0,w14,w81],[w5,w3,w71,w14,w180],[w15,w0,w3,w71,w151],[w15,w0,w3,w71,w154]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_10 : LevelN true stop_T 4 stop_d_4_10 := levelStep_fast (nl := 68) (nx := stop_x_3) (decHints stop_P 5 [7502599086044]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ (stop_d_4_3 ++ stop_d_4_4))) ++ ((stop_d_4_5 ++ (stop_d_4_6 ++ stop_d_4_7)) ++ (stop_d_4_8 ++ (stop_d_4_9 ++ stop_d_4_10))))
set_option maxRecDepth 16384 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 (LevelN_append stop_l_4_3 stop_l_4_4))) (LevelN_append (LevelN_append stop_l_4_5 (LevelN_append stop_l_4_6 stop_l_4_7)) (LevelN_append stop_l_4_8 (LevelN_append stop_l_4_9 stop_l_4_10))))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 244 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w3,w196,w14,w38,w81],[w84,w197,w3,w38,w81],[w197,w3,w14,w38,w140],[w28,w72,w3,w66],[w28,w0,w30,w3,w80,w66],[w84,w28,w0,w38,w81,w74],[w28,w0,w3,w14,w38,w137],[w198,w28,w0,w3,w14,w66],[w94,w28,w0,w3,w14,w66],[w182,w28,w0,w3,w80,w66],[w28,w0,w100,w3,w14,w66],[w103,w28,w0,w3,w14,w66],[w5,w3,w80,w81,w199],[w5,w3,w14,w38,w200,w65],[w201,w5,w6,w14,w38,w74],[w117,w5,w3,w38,w65,w202],[w117,w5,w3,w68,w38,w81],[w117,w5,w3,w80,w14,w65],[w117,w5,w3,w68,w38,w65],[w203,w117,w5,w3,w38,w65],[w201,w5,w3,w14,w38,w200],[w118,w117,w5,w3,w38,w200],[w201,w117,w5,w14,w38,w74],[w201,w117,w5,w3,w38,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 91 [13454412477729877036,5488951898355845834,14605950717434497963,12954009278973916356,16090425353014195145,5804153489319713840,10804202078722504044,13194183081000185243,13413516778079306161,13046782233191076083,3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w201,w204,w3,w14,w38,w81],[w201,w5,w3,w68,w38,w81],[w94,w117,w5,w80,w14,w81],[w117,w5,w205,w3,w38,w81],[w5,w6,w3,w14,w65,w66],[w5,w6,w3,w80,w65,w202],[w118,w5,w6,w3,w80,w65],[w5,w6,w3,w80,w68,w81],[w206,w5,w3,w14,w38,w65],[w5,w6,w3,w80,w68,w65],[w203,w5,w6,w3,w80,w65],[w64,w3,w14,w38,w81,w65],[w67,w3,w80,w14,w81,w65],[w118,w67,w3,w14,w38,w65],[w67,w3,w68,w14,w38,w81],[w201,w67,w3,w14,w38,w81],[w5,w3,w14,w38,w134,w65],[w31,w5,w3,w68,w38,w81],[w5,w3,w14,w38,w65,w66],[w5,w3,w14,w38,w81,w121],[w207,w5,w3,w14,w38,w81],[w5,w3,w80,w68,w38,w81],[w5,w3,w80,w14,w65,w66],[w5,w3,w14,w65,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 65 [2025059760461282043,12092431606665252641,17417143022880432123,13479169229853495264,3581482750610754390,2468802156910032399,5979723872299462901,45282]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w5,w3,w80,w14,w81,w121],[w207,w5,w3,w80,w14,w81],[w5,w3,w80,w68,w81,w65],[w5,w3,w80,w68,w81],[w118,w5,w3,w68,w38,w65],[w5,w3,w68,w14,w65,w127],[w70,w3,w68,w14,w38,w81],[w201,w5,w3,w14,w65,w127],[w5,w3,w71,w14,w65],[w5,w6,w14,w38,w74,w66],[w144,w5,w6,w14,w38,w81],[w5,w6,w80,w14,w74,w66],[w144,w5,w6,w80,w14,w81],[w5,w6,w80,w87,w14,w81],[w5,w3,w119,w38,w81,w202],[w118,w5,w3,w119,w38,w81],[w118,w5,w6,w129,w38,w81],[w150,w5,w6,w14,w38,w81],[w5,w3,w14,w119,w81,w66],[w5,w3,w80,w119,w81,w202],[w118,w5,w3,w80,w119,w81],[w5,w3,w80,w14,w81,w120],[w208,w5,w3,w14,w81,w66],[w208,w5,w3,w80,w81,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 67 [14121897759534690743,3679987291397492507,17459589469625592639,5542889839257451362,12732420254209307378,141397106994864880,2241508519795127991,1987518311]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w118,w208,w5,w3,w80,w81],[w118,w5,w6,w80,w129,w81],[w150,w5,w6,w80,w14,w81],[w5,w6,w80,w14,w81,w151],[w94,w5,w6,w14,w81,w66],[w94,w5,w6,w80,w81,w202],[w118,w94,w5,w6,w80,w81],[w118,w5,w6,w3,w80,w66],[w5,w3,w14,w81,w66,w121],[w209,w5,w3,w14,w81,w66],[w201,w206,w5,w3,w14,w38],[w5,w3,w71,w14,w122,w81],[w31,w123,w72,w3,w38,w134],[w123,w72,w3,w166,w38,w81],[w123,w72,w3,w66],[w5,w3,w80,w210,w81],[w31,w5,w3,w38,w134,w125],[w31,w5,w3,w211,w38,w81],[w31,w5,w3,w38,w125,w127],[w31,w5,w3,w125,w127],[w84,w5,w3,w38,w81,w125],[w5,w3,w14,w38,w125,w140],[w128,w5,w3,w14,w38,w81],[w5,w141,w3,w14,w125,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 63 [8212144406474499955,1004796130046486007,3403698935269577110,12257420629108782024,12893816932052111667,18129111734357745215,6854794256181081591,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w5,w3,w14,w38,w212,w125],[w148,w43,w5,w14,w38,w125],[w43,w5,w3,w14,w125,w127],[w5,w3,w213,w38,w125],[w5,w3,w129,w38,w81,w125],[w5,w3,w80,w125,w127],[w5,w3,w80,w129,w81,w125],[w94,w5,w3,w80,w81,w125],[w5,w3,w80,w125,w66],[w5,w145,w3,w14,w125,w127],[w131,w5,w3,w14,w125,w127],[w5,w3,w71,w125,w127],[w5,w72,w30,w3,w38,w66],[w5,w72,w30,w3,w80,w66],[w5,w72,w30,w3,w66],[w132,w5,w72,w3,w38,w134],[w132,w5,w72,w3,w134],[w5,w72,w3,w213,w38,w134],[w31,w5,w72,w3,w38,w66],[w5,w72,w3,w80,w135,w81],[w94,w31,w5,w72,w80,w81],[w31,w5,w72,w3,w80,w66],[w31,w5,w72,w3,w66],[w132,w84,w5,w72,w3,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 140 [2682159257557112715,8703699625614479189,5926273602672075258,9291121744522191349,3389855134879183084,14046933049144595036,13104079686316634624,5917259086347418045,13381250033218806302,2707211700360821168,17523987577463102225,8141873981548109936,2188537880266136331,5695651624186415906,14818897]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w132,w31,w5,w72,w133,w81],[w5,w72,w3,w38,w214,w134],[w5,w72,w3,w215,w216,w38],[w31,w5,w72,w3,w134,w127],[w5,w72,w3,w38,w134,w127],[w5,w72,w3,w134,w127],[w5,w72,w3,w124,w38,w81],[w217,w31,w5,w72,w3,w127],[w126,w5,w72,w3,w81,w127],[w5,w72,w3,w124,w81,w127],[w5,w72,w3,w38,w81,w139],[w178,w5,w72,w3,w38,w81],[w84,w5,w72,w38,w81,w74],[w84,w5,w72,w3,w81,w127],[w5,w72,w3,w38,w140,w202],[w118,w5,w72,w3,w38,w140],[w5,w72,w3,w14,w140,w127],[w5,w3,w14,w38,w140,w218],[w132,w5,w72,w3,w14,w140],[w5,w72,w3,w38,w140,w219],[w178,w5,w72,w3,w38,w140],[w5,w72,w141,w14,w74,w127],[w142,w5,w72,w3,w38,w81],[w5,w72,w141,w3,w202,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 44 [13229646250679400735,13708872567247053565,16352886502573711869,15819782900215757195,12848701559368053311,986938649237813496]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w5,w72,w141,w3,w71,w81],[w5,w72,w3,w44,w66],[w5,w72,w3,w14,w38,w137],[w5,w72,w3,w135,w38,w137],[w198,w5,w72,w3,w14,w66],[w198,w5,w72,w3,w66],[w5,w72,w3,w220,w38,w81],[w43,w5,w72,w3,w71,w81],[w5,w72,w3,w38,w74,w66],[w5,w72,w3,w80,w74,w66],[w5,w72,w3,w74,w66],[w144,w5,w72,w3,w80,w81],[w5,w72,w3,w71,w38,w74],[w5,w72,w145,w14,w74,w127],[w5,w72,w3,w71,w74,w127],[w5,w72,w3,w71,w74],[w5,w72,w3,w87,w38,w81],[w148,w5,w72,w3,w38,w66],[w5,w72,w3,w80,w87,w81],[w148,w5,w72,w3,w80,w66],[w148,w5,w72,w3,w66],[w132,w5,w72,w3,w66],[w5,w72,w3,w71,w38,w66],[w94,w5,w72,w3,w14,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 216 [12732221727443205915,13076404616535196146,824360543924325200,238421403084304907,13190761881029774219,13189671895638051960,10055263290539052464,8457119848254848183,15802416775156141019,4490685166382996379,11185797990390018715,6656227895607019959,17455710231886307178,2187376798188606933,16328757172904857170,15802673261824394480,14317456365954206475,15797732480432337288,13668426939752428843,2185740313843561417,16157802323633025547,17294018146093637201,268228371148144]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w5,w72,w3,w80,w71,w66],[w182,w5,w72,w3,w80,w66],[w5,w72,w100,w3,w14,w66],[w103,w5,w72,w3,w14,w66],[w5,w72,w3,w71,w66],[w182,w5,w72,w3,w66],[w150,w5,w72,w3,w38,w81],[w5,w72,w3,w129,w81,w127],[w5,w72,w3,w66,w127],[w5,w72,w100,w3,w38,w66],[w5,w72,w3,w38,w66,w58],[w103,w5,w72,w3,w38,w66],[w104,w5,w72,w3,w38,w66],[w5,w72,w3,w129,w81,w66],[w5,w72,w3,w129,w66],[w150,w5,w72,w3,w80,w81],[w5,w72,w3,w80,w81,w151],[w94,w5,w72,w3,w81,w66],[w94,w5,w72,w3,w66],[w5,w72,w100,w3,w80,w66],[w5,w72,w3,w80,w66,w58],[w103,w5,w72,w3,w80,w66],[w104,w5,w72,w3,w80,w66],[w5,w72,w100,w3,w81,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 233 [2576269374868753925,10304248711897678791,2442529055926121173,11185827809512792549,801836330778532668,12834783965101011122,16510729517808943280,12731873792566700433,61766944941666313,17506067399022948315,9286141715529007280,15005937724406039550,2277419337076411473,14364045569788702734,15842426678934403272,13839755429255165519,89815309920100858,6301990725852337136,8087509514170343947,13938367015768519927,17565815198636012120,18185296643195522086,14761393145995874257,8121551900277501851,966729424493424]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w5,w72,w3,w81,w66,w58],[w103,w5,w72,w3,w81,w66],[w104,w5,w72,w3,w81,w66],[w5,w72,w100,w3,w66],[w5,w72,w3,w66,w58],[w103,w5,w72,w3,w66],[w104,w5,w72,w3,w66],[w132,w5,w72,w3,w14,w138],[w221,w5,w72,w3,w38,w127],[w5,w72,w145,w3,w202,w127],[w105,w5,w72,w3,w81,w127],[w5,w72,w145,w3,w71,w81],[w131,w5,w72,w3,w71,w81],[w5,w72,w3,w82,w81,w127],[w5,w72,w3,w71,w66,w127],[w5,w72,w146,w3,w71,w81],[w5,w72,w3,w71,w82,w81],[w222,w5,w72,w3,w71,w81],[w126,w5,w72,w3,w71,w81],[w223,w5,w3,w80,w14,w81],[w223,w5,w3,w80,w81],[w224,w5,w30,w129,w38,w81],[w224,w5,w30,w80,w129,w81],[w157,w3,w14,w38,w153]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 209 [4603227952765256989,17993799002110620369,4353938450144644948,14013167103541233861,4367099914718791459,15860899692255314399,10113050234250534348,14022837815666511003,13900839381124521459,4355579753739867075,17502049658434525966,8120682324612911012,7911941007103269787,13299029591616375087,10317403215693075192,2032233629981209543,4383680013189186367,17518892168787374242,3744774099667275867,2025841674276505279,17451619647810077503,13173182818127368315,13957139944239643065,13392257911931941300,14605950717540093405,162221204]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w170,w5,w3,w80,w81,w156],[w5,w0,w3,w80,w156,w66],[w5,w0,w3,w71,w156],[w225,w5,w0,w3,w80,w66],[w5,w0,w30,w3,w226,w227],[w170,w5,w30,w80,w81,w74],[w5,w0,w30,w80,w74,w66],[w144,w5,w0,w30,w80,w81],[w5,w0,w30,w71,w74],[w5,w0,w30,w80,w87,w81],[w148,w5,w0,w30,w80,w66],[w15,w0,w30,w3,w38,w66],[w5,w0,w30,w3,w80,w66],[w94,w5,w0,w30,w14,w66],[w15,w0,w30,w3,w80,w66],[w29,w5,w30,w3,w80,w66],[w15,w0,w30,w3,w66],[w5,w0,w146,w3,w14,w66],[w103,w5,w0,w30,w14,w66],[w5,w0,w30,w3,w71,w66],[w170,w5,w30,w129,w38,w81],[w5,w0,w30,w129,w38,w66],[w217,w5,w0,w30,w129,w81],[w157,w30,w3,w80,w38,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 106 [3047901338076008902,11020560138122271730,16330699114379055020,9303866939570628848,10055318977480671005,12345430694629696939,6462865012068944779,13310318338040025630,827636172611762616,12954537054365086663,800880819128985177,56331]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w5,w30,w3,w80,w81,w228],[w170,w5,w3,w80,w166,w81],[w170,w5,w30,w80,w129,w81],[w5,w0,w3,w80,w166,w66],[w5,w0,w3,w166,w66],[w10,w0,w30,w80,w129,w81],[w5,w30,w80,w229,w129,w81],[w5,w30,w80,w129,w81,w97],[w5,w0,w30,w80,w129,w66],[w5,w0,w30,w129,w81,w66],[w5,w0,w30,w129,w66],[w230,w5,w0,w30,w129,w81],[w231,w5,w0,w30,w80,w129],[w150,w5,w0,w30,w80,w81],[w5,w0,w30,w80,w81,w151],[w94,w157,w30,w80,w81],[w94,w5,w0,w30,w80,w66],[w94,w231,w5,w0,w30,w80],[w5,w30,w3,w80,w97,w66],[w157,w0,w30,w3,w80,w66],[w157,w30,w3,w80,w66],[w10,w0,w30,w3,w80,w66],[w5,w0,w3,w80,w66,w232],[w5,w0,w30,w80,w66,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 96 [10019255132977116779,8768712663018834699,14604122410525133579,15861032413569961898,15687378810557111772,15765625732287551921,13806679368024114370,809588517854663387,13601073978256123356,15910298282346987704,7446900166718544783,626652]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w103,w5,w0,w30,w80,w66],[w155,w5,w30,w3,w71,w81],[w5,w0,w30,w71,w82,w81],[w5,w0,w3,w14,w38,w233],[w198,w5,w0,w3,w14,w227],[w5,w0,w145,w3,w14,w227],[w234,w5,w0,w3,w14,w227],[w170,w5,w3,w235,w38,w81],[w5,w0,w3,w235,w38,w66],[w170,w5,w3,w80,w235,w81],[w236,w5,w3,w80,w235,w81],[w5,w0,w3,w80,w235,w66],[w5,w0,w3,w235,w66],[w5,w0,w3,w80,w235,w237],[w5,w0,w3,w80,w66,w237],[w5,w3,w14,w38,w134,w238],[w118,w5,w36,w3,w38,w134],[w5,w3,w14,w38,w238,w127],[w5,w36,w14,w38,w74,w127],[w5,w0,w3,w14,w154,w127],[w239,w5,w3,w14,w38,w134],[w239,w5,w3,w216,w14,w38],[w5,w0,w215,w14,w74,w127],[w157,w3,w14,w38,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 46 [12815713589607856831,6536631733168503225,2689262853276146546,1147106659706884178,43254551124845564]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w162,w5,w3,w14,w38,w134],[w132,w5,w0,w3,w80,w134],[w5,w0,w3,w80,w14,w137],[w5,w0,w133,w14,w38,w134],[w132,w5,w0,w133,w14,w134],[w157,w3,w14,w241,w38,w134],[w5,w242,w3,w14,w38,w134],[w243,w157,w3,w14,w38,w134],[w5,w244,w3,w14,w38,w134],[w5,w0,w124,w14,w38,w74],[w5,w0,w124,w14,w74,w127],[w5,w0,w3,w136,w14,w38],[w31,w15,w0,w3,w38,w66],[w132,w31,w5,w0,w3,w66],[w5,w0,w3,w135,w14,w66],[w94,w31,w15,w0,w80,w81],[w94,w31,w5,w0,w14,w66],[w5,w0,w3,w136,w80,w14],[w31,w15,w0,w3,w80,w66],[w5,w0,w3,w14,w66,w137],[w5,w0,w3,w136,w14,w66],[w31,w15,w0,w3,w66],[w103,w31,w5,w0,w14,w66],[w182,w31,w5,w0,w3,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 74 [14696803728127462229,13169158358391244165,17922274121089595578,17829589244991686512,8573367944198789931,17702361528918391221,16505967168974162904,6741760598914113057,5570351682078]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w31,w5,w0,w14,w38,w138],[w132,w31,w5,w0,w14,w138],[w31,w5,w159,w3,w38,w127],[w5,w0,w3,w124,w38,w202],[w5,w0,w3,w124,w202,w127],[w160,w141,w3,w14,w38,w81],[w86,w3,w14,w245,w38,w81],[w84,w86,w3,w14,w38,w81],[w86,w3,w14,w38,w81,w140],[w86,w3,w14,w38,w140],[w161,w86,w3,w14,w38],[w86,w141,w14,w38,w81,w74],[w0,w73,w14,w38,w140,w74],[w162,w5,w14,w38,w140,w74],[w5,w246,w14,w38,w81,w74],[w5,w3,w14,w38,w81,w247],[w5,w3,w248,w14,w38,w81],[w162,w5,w80,w14,w81,w74],[w118,w162,w5,w14,w38,w74],[w162,w5,w14,w74,w127],[w148,w162,w5,w80,w14,w81],[w162,w5,w3,w14,w81,w66],[w162,w5,w3,w14,w66],[w162,w5,w3,w80,w81,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 114 [10334891419026353260,10439252038859536078,12322118913742600447,4588003760616045340,12329918223221846725,14036227772492255197,12343271794330588146,12329761494866333468,14036227772492136413,17671872110134610610,12469213186150686656,2590918683310152699,3030347241050039981,12727029298259316556,12383732908213056861,1956016532343]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w118,w162,w5,w3,w80,w81],[w162,w5,w3,w14,w202,w127],[w162,w5,w3,w71,w14,w81],[w84,w157,w3,w14,w38,w140],[w84,w249,w3,w14,w38,w81],[w5,w0,w3,w80,w81,w139],[w5,w0,w3,w14,w139,w127],[w178,w5,w0,w3,w80,w81],[w84,w5,w0,w80,w81,w74],[w84,w5,w0,w14,w74,w127],[w148,w84,w5,w0,w80,w81],[w148,w84,w5,w0,w38,w202],[w84,w5,w0,w3,w14,w66],[w84,w157,w3,w80,w81],[w84,w5,w0,w3,w81,w66],[w84,w5,w0,w3,w66],[w84,w5,w0,w3,w202,w127],[w84,w5,w0,w3,w71,w81],[w250,w5,w3,w14,w140,w127],[w5,w0,w3,w14,w140,w66],[w5,w0,w3,w80,w140,w202],[w118,w5,w0,w3,w80,w140],[w5,w0,w3,w71,w14,w140],[w5,w3,w251,w14,w38,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 103 [13093266898340984503,2159675841709880305,14968479866646408066,14347180523323980474,13997118350200119798,13234771739656839924,11464787503168059072,13901124876130746802,8479059319609538250,15815999066612423532,18355188532615293915,1870897371028352120,2242382499672722267,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w250,w132,w5,w3,w14,w140],[w5,w0,w3,w166,w140],[w252,w5,w0,w3,w14,w140],[w157,w3,w80,w14,w140],[w5,w0,w3,w14,w140,w227],[w5,w0,w3,w80,w140,w219],[w178,w5,w0,w3,w80,w140],[w157,w3,w253,w14,w38,w140],[w178,w157,w3,w14,w38,w140],[w5,w254,w141,w14,w74,w127],[w5,w0,w141,w14,w74,w66],[w5,w0,w141,w71,w14,w74],[w5,w0,w141,w87,w14,w81],[w148,w142,w5,w0,w14,w38],[w118,w5,w0,w141,w129,w81],[w150,w5,w0,w141,w14,w81],[w157,w141,w3,w14,w66],[w255,w5,w0,w3,w14,w66],[w142,w5,w0,w3,w80,w81],[w142,w5,w0,w3,w14,w127],[w5,w256,w3,w14,w66],[w257,w5,w0,w3,w14,w66],[w143,w5,w0,w3,w14,w66],[w165,w258,w3,w166,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 107 [13424257468839168907,17780748667128428976,6252415800826440648,13455261139082855851,17338808116434052080,1004759847390907371,16069720858442194874,13081654819449164081,13067962536810693352,15758347621649282762,5931078722168256214,8578103978066924811,3817003782656166667,521555155995]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w5,w258,w3,w166,w38,w167],[w5,w0,w3,w14,w259,w137],[w5,w3,w14,w38,w81,w260],[w118,w261,w5,w3,w38,w81],[w5,w3,w262,w14,w38,w81],[w5,w263,w3,w14,w81,w66],[w118,w5,w263,w3,w80,w81],[w5,w0,w3,w14,w212,w66],[w148,w43,w5,w0,w14,w66],[w43,w5,w0,w14,w81,w151],[w5,w0,w3,w264,w14,w66],[w103,w43,w5,w0,w14,w66],[w265,w254,w3,w14,w74,w127],[w5,w254,w145,w14,w74,w127],[w5,w254,w3,w14,w140,w127],[w5,w254,w3,w14,w66],[w170,w5,w3,w14,w74,w127],[w5,w0,w3,w171,w38,w66],[w144,w5,w0,w3,w14,w127],[w5,w0,w145,w80,w14,w74],[w5,w169,w80,w14,w81,w74],[w170,w5,w3,w14,w74,w66],[w170,w5,w3,w80,w171,w81],[w172,w5,w80,w14,w81,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 72 [12517715562722277743,12352503024675425163,16995642685127068533,6239937816810966252,6494879447230412119,11208205124291523189,936110386048643295,3499869826391287]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w5,w0,w266,w14,w74,w66],[w15,w0,w3,w80,w74,w66],[w5,w0,w100,w80,w14,w74],[w144,w5,w0,w3,w14,w66],[w5,w0,w3,w80,w171,w66],[w15,w0,w3,w74,w66],[w174,w5,w3,w14,w74,w66],[w5,w0,w100,w14,w74,w66],[w5,w0,w3,w171,w66],[w5,w0,w3,w14,w153,w66],[w103,w5,w0,w3,w14,w66],[w144,w15,w0,w3,w80,w81],[w105,w5,w0,w14,w38,w74],[w147,w5,w0,w3,w14,w38],[w267,w5,w3,w14,w74,w127],[w176,w5,w14,w74,w127],[w105,w5,w0,w14,w74,w127],[w5,w0,w145,w71,w14,w74],[w155,w5,w3,w14,w74,w127],[w147,w5,w0,w3,w14,w127],[w15,w0,w3,w71,w74],[w155,w5,w3,w71,w14,w74],[w5,w0,w146,w71,w14,w74],[w147,w5,w0,w3,w71,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 157 [1006287276701318511,17783235465455577977,18333922088677374221,2186059803633749957,3325797422778244690,13243318056579498703,7799380427335004666,11185803270372213215,8769117301974049253,8947820642199990498,16099496732581665596,7697284311689051184,17636835971652259318,12718002774526069577,9211537578929692152,16510730163559573936,17481569612180761010,213540343423998743,2878221842281581199,17712425340095689807,34659605477]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w250,w5,w3,w14,w74,w127],[w268,w5,w0,w3,w213,w38],[w15,w0,w3,w80,w87,w81],[w5,w0,w266,w87,w14,w81],[w5,w0,w3,w87,w14,w66],[w103,w269,w5,w0,w14,w81],[w148,w172,w5,w80,w14,w81],[w148,w5,w270,w80,w14,w81],[w148,w269,w5,w0,w14,w66],[w148,w15,w0,w3,w80,w66],[w5,w0,w3,w14,w154,w66],[w148,w15,w0,w3,w66],[w148,w5,w0,w100,w14,w66],[w148,w104,w5,w0,w14,w66],[w118,w170,w5,w3,w38,w66],[w132,w5,w0,w3,w129,w66],[w5,w0,w133,w80,w129,w81],[w5,w0,w145,w14,w129,w81],[w94,w157,w3,w14,w38,w66],[w5,w0,w133,w3,w80,w66],[w5,w0,w145,w3,w14,w66],[w157,w100,w3,w14,w38,w66],[w15,w0,w100,w3,w38,w66],[w105,w5,w0,w3,w38,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 112 [17299154602451653990,18065378280722119181,14794160673028880146,13054716494246229725,13452254157638956754,11172955120116004809,6124419875444915308,11190789528774729152,529378267318235317,76346173521505163,13668670411265494939,6864012618404377946,1006361413561658226,219]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w5,w0,w100,w14,w38,w58],[w15,w0,w3,w38,w66,w58],[w103,w157,w3,w14,w38,w66],[w103,w15,w0,w3,w38,w66],[w103,w104,w5,w0,w14,w38],[w104,w15,w0,w3,w38,w66],[w5,w0,w133,w3,w14,w66],[w271,w5,w0,w3,w14,w66],[w5,w0,w3,w80,w14,w138],[w105,w5,w0,w3,w80,w81],[w5,w3,w80,w14,w81,w175],[w5,w169,w3,w14,w81,w66],[w5,w169,w3,w80,w81,w202],[w118,w5,w169,w3,w80,w81],[w5,w3,w14,w228,w66],[w118,w170,w5,w3,w80,w66],[w172,w5,w3,w14,w81,w66],[w172,w5,w3,w14,w66],[w172,w5,w3,w80,w81,w202],[w118,w172,w5,w3,w80,w81],[w5,w0,w3,w80,w153,w202],[w118,w5,w0,w3,w80,w153],[w157,w3,w80,w14,w153],[w178,w5,w0,w3,w80,w153]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 133 [14942034954474774492,12733236390889124470,10055145770618773328,4601651833434803696,13132440073258337270,17079254829346020024,1222383267824241527,18406103432510271373,2941544047222156214,8441540890032724818,9058334610773440475,8555355739344715191,16693567014667315982,6109894601789458113,562800211204420972]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w272,w5,w0,w14,w81],[w118,w5,w0,w266,w129,w81],[w150,w5,w0,w266,w14,w81],[w157,w266,w3,w14,w66],[w94,w5,w0,w3,w14,w66],[w273,w5,w0,w3,w14,w66],[w274,w5,w0,w3,w80,w81],[w5,w3,w80,w14,w81,w180],[w5,w181,w3,w14,w81,w66],[w5,w181,w3,w14,w66],[w118,w5,w181,w3,w80,w81],[w15,w0,w3,w129,w81,w66],[w5,w3,w14,w129,w97,w66],[w5,w0,w100,w14,w129,w81],[w118,w5,w0,w3,w129,w66],[w150,w5,w0,w3,w14,w66],[w10,w0,w3,w14,w129,w66],[w15,w0,w3,w129,w66],[w5,w0,w100,w14,w129,w66],[w182,w5,w0,w3,w129,w66],[w150,w15,w0,w3,w80,w81],[w15,w0,w3,w80,w81,w151],[w269,w5,w0,w14,w81,w151],[w5,w0,w3,w14,w151,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 170 [15792764535432772279,13211537560841664299,13169061508555316474,17108519155604831962,11464892271979621751,8450997792826684807,4340356366381279061,8438980401614737307,6185510851442898,14946126777638843789,15533161044024960507,15038785045065880820,8708476040988530161,8464458836328313015,12865982732745536885,15854862773542058682,11175152497014929567,18068467736637083087,157370810300247317,7427549740916519135,0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w94,w272,w5,w0,w14,w81],[w94,w157,w3,w80,w14,w66],[w94,w15,w0,w3,w81,w66],[w94,w5,w3,w14,w97,w66],[w94,w157,w0,w3,w14,w66],[w94,w157,w3,w14,w66],[w94,w10,w0,w3,w14,w66],[w94,w15,w0,w3,w14,w66],[w94,w15,w0,w3,w66],[w94,w29,w5,w3,w14,w66],[w94,w5,w0,w100,w14,w66],[w94,w104,w5,w0,w14,w66],[w5,w270,w3,w14,w81,w66],[w118,w5,w270,w3,w80,w81],[w118,w5,w0,w3,w80,w154],[w275,w5,w0,w3,w80,w154],[w118,w269,w5,w0,w3,w66],[w5,w0,w3,w276,w14,w66],[w103,w269,w5,w0,w14,w66],[w182,w269,w5,w0,w3,w66],[w174,w118,w5,w3,w80,w66],[w5,w0,w100,w3,w14,w66],[w5,w277,w3,w14,w66],[w5,w0,w278,w3,w14,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 147 [13545344125765801900,13319163903077445671,3346368827137906898,10039943776234823381,8430412969372996053,13226489210710585047,6302080200735240200,8577045775981965863,10195821349935413071,15896365815880350128,15036583117983249791,8042029740294059718,13888479407663095290,12758420422789978806,802329765264874329,1999463014]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w5,w0,w279,w3,w80,w66],[w157,w100,w3,w80,w14,w66],[w15,w0,w100,w3,w80,w66],[w105,w5,w0,w3,w80,w66],[w5,w0,w100,w80,w14,w58],[w15,w0,w3,w80,w66,w58],[w5,w0,w3,w80,w280,w66],[w103,w157,w3,w80,w14,w66],[w103,w15,w0,w3,w80,w66],[w103,w104,w5,w0,w80,w14],[w5,w0,w281,w3,w80,w66],[w104,w15,w0,w3,w80,w66],[w15,w0,w3,w80,w71,w66],[w5,w0,w184,w3,w80,w66],[w5,w88,w3,w14,w81,w66],[w174,w5,w3,w14,w228,w66],[w15,w0,w100,w3,w81,w66],[w109,w5,w3,w14,w81,w66],[w5,w100,w3,w14,w97,w66],[w105,w5,w0,w3,w81,w66],[w5,w0,w100,w14,w81,w58],[w15,w0,w3,w81,w66,w58],[w5,w3,w14,w97,w66,w58],[w5,w282,w3,w14,w81,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 147 [13067952360572033893,17397366010004807514,8973979366513387004,9213464314475140735,17472734400146777846,5715263465598119783,6882891318397828552,12744176444341254132,6870234345826683577,2158874521716326484,7785448262096362982,17342078469917336031,17640456491850759225,17346914716194510621,11487686397358192413,18275386253808893388,8205425608828483357,2132205871110287993,13231300874512366069,2045818704]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w103,w15,w0,w3,w81,w66],[w103,w5,w3,w14,w97,w66],[w103,w104,w5,w0,w14,w81],[w5,w283,w3,w14,w81,w66],[w104,w15,w0,w3,w81,w66],[w104,w5,w3,w14,w97,w66],[w157,w0,w100,w3,w14,w66],[w157,w100,w3,w14,w66],[w10,w0,w100,w3,w14,w66],[w0,w100,w3,w56,w14,w66],[w186,w0,w100,w3,w14,w66],[w15,w0,w100,w3,w14,w66],[w15,w0,w100,w3,w66],[w5,w100,w3,w107,w14,w66],[w109,w5,w100,w3,w14,w66],[w109,w5,w3,w14,w66],[w29,w5,w100,w3,w14,w66],[w103,w5,w0,w100,w14,w66],[w5,w0,w100,w3,w108,w66],[w105,w5,w0,w100,w3,w66],[w105,w5,w0,w3,w14,w66],[w105,w5,w0,w3,w66],[w5,w0,w100,w14,w66,w58],[w5,w0,w100,w14,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 260 [3277661719200149287,18286710018430333359,13188560298232598423,17978339998582140170,9358207475401059626,17684575856610458705,16084639014872426525,7803595653294871681,16072879531804491628,15910212309620278913,13243600886934699996,12114106508996066416,18195069520543080332,8707651290929135434,10511239751617344828,7345379546754937424,8958722632094346395,14012885903338495868,17359608307265292071,12114113140387428637,16093927663092919437,8969133890375763601,8760028530218602975,13972322315017869141,10511186076354082504,17992051868157639772,6665854581038939303,11173698713977555836,2158542983131053180,10511270817073061880,17969193148701191006,6195015720889343989,14374073249825858015,15908955562581695990,14096794256156103135,14829649039327088076,17767227327501760951,16840019415293270301,17868522451855023602,39835]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w10,w0,w3,w14,w66,w58],[w15,w0,w3,w66,w58],[w5,w72,w0,w3,w66,w58],[w5,w282,w3,w14,w66],[w5,w0,w3,w280,w66],[w5,w0,w3,w149,w14,w66],[w103,w157,w0,w3,w14,w66],[w103,w157,w3,w14,w66],[w103,w10,w0,w3,w14,w66],[w103,w15,w0,w3,w14,w66],[w103,w15,w0,w3,w66],[w103,w29,w5,w3,w14,w66],[w103,w104,w5,w0,w14,w66],[w103,w104,w5,w0,w14],[w104,w10,w0,w3,w14,w66],[w104,w15,w0,w3,w66],[w104,w5,w72,w0,w3,w66],[w15,w0,w3,w71,w66],[w222,w5,w0,w3,w14,w66],[w5,w0,w184,w3,w14,w66],[w284,w0,w3,w194,w14,w81],[w230,w193,w3,w14,w81],[w285,w132,w5,w3,w14,w138],[w5,w0,w3,w286,w14,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 251 [13225656873977503517,17428029790892014320,17995475482081331741,11180663754662058525,11203863625585627615,824734379173469388,16684761801012002999,10038717876694200497,13308331201506548565,15856677792716904696,13065143499837592277,6265302865339866312,14829452843111296316,10016158686651073245,8970143203680370477,14396241882848371317,16112643049741113075,11203896140353108897,18036839670616400351,14829734339572128285,13383750174396662268,16099694927217800137,8474591785507290785,15910310213549930274,18132018828594060790,12672228235886971421,13241113136739537865,4358408077555906505,1097876347795770267,6536259139076594433,4587991602889928847,7424774441847]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w105,w5,w0,w3,w38,w202],[w287,w5,w0,w3,w14,w38],[w176,w5,w3,w14,w202,w127],[w105,w5,w0,w3,w202,w127],[w287,w5,w0,w3,w14,w127],[w176,w5,w3,w71,w14,w81],[w105,w5,w0,w3,w71,w81],[w5,w0,w145,w14,w82,w81],[w15,w0,w146,w3,w71,w81],[w91,w5,w3,w71,w14,w81],[w5,w0,w3,w71,w14,w153],[w5,w0,w146,w14,w82,w81],[w15,w0,w3,w71,w82,w81],[w5,w288,w3,w71,w14,w81],[w5,w0,w3,w71,w14,w151],[w222,w15,w0,w3,w71,w81],[w222,w126,w5,w0,w14,w81],[w5,w289,w3,w71,w14,w81],[w5,w0,w3,w71,w14,w154],[w126,w15,w0,w3,w71,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 244) (nx := stop_x_4) (decHints stop_P 90 [13207384214140054636,3742973705625303294,573860678347300636,11194808144537121039,6633223640499412844,1980484291112710623,16099368659273511743,4565275622962361265,17636573164457649912,1948292514798394381,12817013030282182879,626527135809043448,15734466581804055597,17708399046319651574,41770471610]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ ((stop_d_5_9 ++ stop_d_5_10) ++ (stop_d_5_11 ++ stop_d_5_12)))) ++ (((stop_d_5_13 ++ (stop_d_5_14 ++ stop_d_5_15)) ++ (stop_d_5_16 ++ (stop_d_5_17 ++ stop_d_5_18))) ++ ((stop_d_5_19 ++ (stop_d_5_20 ++ stop_d_5_21)) ++ ((stop_d_5_22 ++ stop_d_5_23) ++ (stop_d_5_24 ++ stop_d_5_25)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append (LevelN_append stop_l_5_9 stop_l_5_10) (LevelN_append stop_l_5_11 stop_l_5_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_13 (LevelN_append stop_l_5_14 stop_l_5_15)) (LevelN_append stop_l_5_16 (LevelN_append stop_l_5_17 stop_l_5_18))) (LevelN_append (LevelN_append stop_l_5_19 (LevelN_append stop_l_5_20 stop_l_5_21)) (LevelN_append (LevelN_append stop_l_5_22 stop_l_5_23) (LevelN_append stop_l_5_24 stop_l_5_25)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 620 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w197,w141,w3,w14,w38,w81],[w198,w197,w3,w14,w38,w81],[w117,w28,w3,w14,w38,w81],[w28,w3,w14,w38,w81,w65],[w28,w6,w14,w38,w81,w74],[w28,w6,w3,w80,w14,w81],[w217,w28,w6,w3,w14,w81],[w31,w28,w72,w3,w38,w81],[w28,w72,w3,w80,w81],[w28,w3,w290,w14,w38,w81],[w291,w28,w3,w80,w14,w81],[w28,w0,w30,w3,w80,w81],[w28,w0,w3,w14,w38,w134],[w132,w31,w28,w0,w3,w81],[w84,w28,w0,w3,w14,w38,w81],[w84,w28,w0,w3,w38,w81],[w28,w0,w3,w14,w38,w81,w140],[w28,w0,w3,w14,w38,w140],[w28,w0,w141,w14,w38,w81,w74],[w28,w0,w3,w166,w38,w81],[w28,w0,w3,w135,w14,w38,w81],[w198,w28,w0,w3,w80,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 458 [3196760090962216797,1351855876238416667,14900918876549950478,14034883488236304066,13027447741377331649,1279798299499152858,17013704449616628417,2030028441777871643,14969891635282582700,12770838668152910016,12745772730694050322,7723944625452597187,2648763360568459970,12879959324254908850,2648647563072422434,1664580025274473500,1020277627668711617,2387497974519008299,10097787849782528779,13910506672598467922,1216019671040569568,2000408761107945137,16623262430164680961,279534742829866501,17333297247252821777,3178153477292548304,10019401692404104236,10023758303755035019,1274829930627799915,1274883848667248817,7740305334445640587,1346884988039818011,14028714706299000017,5489328178925268996,1274993704015318059,7740305334302622763,4666784426231861547,14969882469033020588,5834147425701003512,12878254308003097644,14487918009247375602,17802214801536168136,13335031143021120337,5524557937748539576,724869516368849740,12806761529602743372,3106405238495625151,1957811415634615324,4254806175840410411,12401525453769209020,47505509403]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w28,w0,w3,w14,w74,w127],[w28,w0,w3,w14,w38,w66],[w132,w28,w0,w3,w80,w81],[w170,w28,w3,w80,w14,w81],[w94,w28,w0,w3,w80,w14,w81],[w28,w0,w3,w80,w14,w66],[w28,w0,w3,w14,w66],[w217,w28,w0,w3,w14,w127],[w5,w3,w14,w38,w81,w199],[w5,w292,w14,w38,w81,w74],[w5,w292,w3,w80,w14,w81],[w5,w292,w3,w80,w81],[w217,w5,w292,w3,w14,w81],[w5,w6,w3,w14,w293,w81],[w5,w6,w3,w14,w38,w81,w200],[w201,w5,w6,w3,w14,w38,w81],[w117,w5,w3,w14,w38,w81,w65],[w117,w5,w3,w14,w38,w65],[w117,w294,w5,w3,w14,w38],[w117,w5,w6,w14,w38,w81,w74],[w117,w5,w6,w3,w80,w14,w81],[w117,w5,w6,w3,w38,w81,w202],[w118,w117,w5,w6,w3,w38,w81],[w217,w117,w5,w6,w3,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 431 [2648712880210001490,14177859991878873090,6390658803834822148,17994890845342138910,1950535511921699760,12784330660064795409,12875820682579128758,1662193903457733298,1923403666210033947,14467721726102610210,16316662750056334008,18065644116506610690,10255359628121124961,1081428931205976144,17993058217179098637,10023998356728093635,13050395712836119435,4322359545148771342,2860414666784176910,3038309228048683387,2860545191506588466,11248614709964104315,11647207043707441521,1883114946940809442,11653567730729226466,8775154445858909084,18060177379037155996,12838542572483947090,12871892910722196130,1636700153314160318,1346825510253632030,10588227577805154859,14496822863239103409,2266140175636493247,12732718181134875152,12085325761276266896,18248487967440035707,7366547147768668837,7131747048600093666,8210527912920478331,190193216760476402]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w295,w117,w5,w3,w14,w38,w81],[w117,w5,w296,w3,w14,w38,w81],[w117,w5,w3,w14,w38,w81,w200],[w5,w3,w14,w38,w81,w200],[w201,w117,w5,w3,w14,w38,w81],[w201,w5,w3,w14,w38,w81],[w117,w5,w14,w38,w81,w74],[w148,w117,w5,w14,w38,w81],[w117,w5,w3,w80,w14,w38,w81],[w117,w5,w3,w80,w14,w81],[w132,w117,w5,w3,w14,w81],[w117,w5,w3,w38,w81,w202],[w118,w117,w5,w3,w38,w81],[w117,w5,w3,w14,w81,w127],[w217,w117,w5,w3,w14,w38,w81],[w217,w117,w5,w3,w14,w81],[w5,w6,w3,w80,w14,w81,w65],[w5,w6,w3,w14,w38,w65,w202],[w118,w5,w6,w3,w14,w38,w65],[w5,w6,w3,w68,w14,w38,w81],[w5,w6,w3,w80,w14,w65],[w5,w6,w3,w68,w14,w38,w65],[w5,w6,w3,w14,w38,w65,w297],[w201,w5,w6,w3,w14,w38,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 297 [3400151450065179315,2999326648675963640,4288256096641694494,18136833731341590524,2291149118559551039,3396412644602622753,11685501976890714522,3810743645137238818,1737012488353297315,2179987521372035635,1306503630265119409,2425330999536755506,12831354758176030994,12835506572854505150,16319702799599346199,13741294534027817232,16330793470826555806,1006108338271512227,12222416113163767796,3038395502151508706,10340812436568821983,3403591179486479092,2572604837240894391,140334221197113626,8825981300542140818,8210601371704462366,2281671692928329506,10580073982428213497,3599431397729963506,6799520185255]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w203,w5,w6,w3,w14,w38,w65],[w67,w3,w14,w38,w81,w65],[w31,w5,w3,w14,w38,w81,w65],[w5,w3,w80,w14,w38,w81,w65],[w5,w3,w80,w14,w81,w65],[w132,w5,w3,w14,w81,w65],[w118,w5,w3,w14,w38,w65],[w5,w3,w68,w14,w38,w81,w65],[w5,w3,w68,w14,w38,w81],[w201,w5,w3,w14,w38,w81,w65],[w5,w3,w14,w65,w127],[w5,w3,w14,w298,w38,w81,w65],[w299,w5,w3,w14,w38,w81,w65],[w5,w3,w300,w14,w38,w81],[w301,w5,w3,w80,w14,w81],[w294,w5,w6,w3,w80,w14],[w5,w6,w3,w14,w226,w81],[w5,w6,w3,w14,w38,w81,w134],[w118,w31,w5,w6,w3,w38,w81],[w217,w31,w5,w6,w3,w14,w81],[w198,w5,w6,w80,w14,w81],[w302,w6,w14,w38,w81,w74],[w5,w6,w80,w14,w38,w81,w74],[w5,w6,w80,w14,w81,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 395 [18041273303447501883,14969895770801519472,17532758867601965282,5827392165960044292,11669868636786455747,2241520354784098585,3648847032383971227,17416136788347318899,13265953734759488304,18257349055254753456,13406702755753681476,12733015503037926176,13297453271264997617,11035986996396494368,3526920713011929266,3527373774530945103,1293189494504919375,2706658957350387551,12948748406480642322,18429771886896566051,14929187710323331056,14898599220264758446,5542889307015922884,2205113085051268172,18027679713901719738,13231770018830289667,8334205763376096147,4262579616558858170,8120185504967832379,12871893734142419626,2821317417054904496,3073463352743211186,1270474559437081355,9305188559936694951,1709568752873311777,2169750650441204130,12876319892666772108,14898684658773315266,14180626609030226622,3029626206654954418,12827674447250108968,3108175278557622752,11042]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w132,w5,w6,w14,w81,w74],[w118,w5,w6,w14,w38,w74],[w5,w6,w14,w303,w38,w81,w74],[w148,w5,w6,w80,w14,w81],[w5,w3,w14,w119,w38,w81],[w5,w6,w14,w129,w38,w81],[w5,w6,w3,w14,w38,w81,w66],[w5,w6,w3,w80,w38,w81,w202],[w118,w5,w6,w3,w80,w38,w81],[w5,w3,w80,w14,w119,w81],[w208,w5,w3,w80,w14,w81],[w5,w6,w80,w14,w129,w81],[w94,w5,w6,w80,w14,w81],[w5,w6,w3,w80,w14,w81,w66],[w5,w6,w3,w14,w81,w66],[w230,w5,w6,w3,w14,w81],[w5,w6,w3,w80,w81,w202],[w118,w5,w6,w3,w80,w81],[w5,w6,w3,w14,w81,w304],[w5,w305,w3,w14,w38,w81],[w5,w6,w306,w14,w38,w81],[w206,w5,w6,w3,w14,w38,w81],[w206,w5,w3,w14,w38,w81],[w5,w6,w3,w14,w259,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 436 [11683096861474861579,13372927969563123211,11034429500932206768,11560601329582877474,18125986504472977963,12307154339780083639,11777598120009544611,15833445395606258163,12302605695603941584,13514097756534979515,13555749075263486904,2058552380443717811,8037139775949791599,8194514919098742370,3959203387721325339,9034022911683540791,16114903363059587867,5112124939569900289,16336573514491320055,12065914926879157153,1567019062521936427,10096642018796286648,8932721575123612650,6901193888119093439,11238497759633239981,13190520219655165313,10313872007769497776,814714484778838265,2355578486348130059,10732607262924958494,3103439330601989487,2432437621420636095,1255214644095230634,17910549793267315903,795767258976206731,2355958087968039560,1016348738965994376,1216550320372130355,1308438332147636766,14685108066016268514,2454787329116746513,4474073096075223521,155394146579652839]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w5,w6,w3,w71,w14,w81],[w5,w6,w3,w307,w14,w81],[w31,w123,w72,w3,w38,w81],[w123,w72,w3,w14,w38,w44,w81],[w123,w72,w3,w80,w81],[w308,w5,w3,w80,w81],[w31,w5,w3,w38,w81,w125],[w5,w141,w3,w14,w38,w81,w125],[w43,w5,w3,w14,w38,w81,w125],[w148,w5,w3,w14,w38,w125],[w5,w3,w80,w38,w81,w125],[w5,w3,w80,w81,w125],[w5,w3,w14,w38,w125,w127],[w5,w3,w14,w125,w127],[w309,w31,w5,w3,w38,w81],[w309,w5,w3,w80,w81],[w5,w72,w30,w3,w80,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 413 [9375463142175021851,2323622260992814072,795823347178054306,12830204630793915170,13898320707551169408,11247371604398141714,2455040259266784286,1004686569344146459,16843939154751649686,8147660515340850971,5920913164657108254,13766969771689725458,11725894157272759835,13767707433765298731,535672975829043660,10309231869237792143,8448607549575002366,2159411088835807729,2157430932267285378,2666224692285344658,11241022899349404672,13218521277126520878,49646278830354608,13907981038809645727,1950534787479373289,2163929172138750689,3319400229320647073,13108675344552955926,13060288218555690686,17343375069268537520,10426408319394701353,17023050154267358137,17501092356125224021,16071952829714129624,3314985634570866737,16319804496221876402,11264940399773818384,1013506776854864411,8205657226335602076,12878220025490956318,1082108590221]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w5,w72,w30,w3,w80,w81],[w5,w72,w3,w226,w81],[w5,w72,w3,w14,w38,w134],[w31,w5,w72,w3,w80,w38,w81],[w31,w5,w72,w3,w80,w81],[w132,w31,w5,w72,w3,w38,w81],[w132,w31,w5,w72,w3,w81],[w31,w5,w72,w3,w38,w214,w81],[w31,w5,w72,w3,w215,w38,w81],[w31,w5,w72,w3,w38,w81,w134],[w31,w5,w72,w3,w38,w134],[w5,w72,w3,w38,w81,w134],[w310,w5,w72,w3,w38,w81],[w31,w5,w72,w3,w216,w38],[w31,w5,w72,w3,w38,w81,w127],[w31,w5,w72,w3,w81,w127],[w217,w31,w5,w72,w3,w38,w81],[w217,w31,w5,w72,w3,w81],[w84,w5,w72,w3,w14,w38,w81],[w84,w5,w72,w3,w38,w81],[w5,w72,w3,w14,w38,w81,w140],[w5,w72,w3,w14,w38,w140],[w5,w72,w141,w14,w38,w81,w74],[w132,w5,w72,w141,w3,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 403 [1885620551495889259,12988664012266975617,17295180130421539517,425224993793044630,13198883999182856478,144152456279309826,14919576119966609561,7714024608330655745,16221520608993487777,15820423297648110465,1346882714823688880,202634438281075230,13182801554818728863,16721882386566738417,12758698633444213424,4394865314728259090,3109379027159165866,14915959679819561200,2670953510329123507,572038466073499906,17055785666230344448,154532775984104112,296659988925946126,17832284268288671781,2319203124568337225,17293962227732226281,977001717060456215,15823040832953397006,17678614245726498779,16330705224012996610,14387959244239454208,3117840917143166840,8250458306712117035,17488242057233807287,12790099295856475154,9173594898744299379,8897859933870717113,13553570013036022539,14941252172742620942,1365733358725231862,1638026993026687993,25755077807]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w5,w72,w141,w3,w38,w81,w202],[w118,w5,w72,w141,w3,w38,w81],[w5,w72,w141,w3,w14,w81,w127],[w5,w72,w3,w80,w44,w81],[w5,w72,w3,w166,w38,w81],[w5,w72,w3,w135,w14,w38,w81],[w5,w72,w3,w135,w38,w81],[w198,w5,w72,w3,w80,w14,w81],[w198,w5,w72,w3,w80,w81],[w5,w72,w3,w14,w38,w81,w212],[w148,w43,w5,w72,w14,w38,w81],[w118,w43,w5,w72,w3,w38,w81],[w43,w5,w72,w3,w14,w81,w127],[w5,w72,w3,w80,w38,w81,w74],[w5,w72,w3,w80,w81,w74],[w5,w72,w3,w14,w38,w74,w127],[w5,w72,w3,w14,w74,w127],[w5,w72,w3,w213,w38,w81],[w148,w5,w72,w3,w80,w38,w81],[w148,w5,w72,w3,w80,w81],[w5,w72,w3,w14,w38,w66],[w132,w5,w72,w3,w80,w81],[w94,w5,w72,w3,w80,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 502 [18406456965840560011,2878041410065353172,9286165908288408539,9291520321355638002,11485298305177421119,9707257325070028022,8300893569898285163,8659030150861654136,9275164191601134456,9417524071125163035,9461373134346857244,13262585291976609267,2025225104781509698,1985365707743022012,12955584524428450588,13277753044960004924,9286620890404280050,10095975074693133067,8660765366078442191,12808712882110565816,12876038412102693297,718518413502122866,13445299127058133937,8104835274576217336,13095616392540053275,12694287416638740678,13072637666386258829,2368935607076137814,17356920243189061419,16080995114067751049,7203061326462779745,16960194997695593627,11034560824957293291,11178771622064611995,6337954472902062304,17306409489159366578,18283963762065052189,9861716979820453916,3056630692733949403,13031904234698773018,2162403102234575549,2184252962070528043,50073460419883090,11203952023009071586,8642603262663490255,9707559577296957664,4960762824798471019,4042562423477010564,8642533796723365902,12161879357958656768,300621450539]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w5,w72,w3,w80,w14,w66],[w5,w72,w3,w14,w66],[w5,w72,w3,w129,w38,w81],[w5,w72,w3,w38,w81,w66],[w5,w72,w3,w38,w66],[w5,w72,w3,w80,w81,w127],[w5,w72,w3,w80,w129,w81],[w94,w5,w72,w3,w80,w81],[w5,w72,w3,w80,w81,w66],[w5,w72,w3,w80,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 466 [2936434948089127397,679890022734827566,16581673318034648304,5773142337374264816,16560000068581854704,16187889922808487457,11175433958722583026,8574914292248267248,16337417939293746987,16336651101265899792,17488650824281980336,6125428901947547609,826850482336762656,194411909173151499,4674859607199320846,5947976778132766784,15804662391483357045,12829486168873064279,13248341817535439472,8205415246849613040,15850974630983966199,12804228185308131511,2970468282257664801,16857311520139258352,9286516922843170007,13164275884681361280,8266229759364740786,12790630549713005355,16336767153045174034,3100580455019654001,1878997663713264047,16653731065296051057,16895996065742286925,12876562880381706096,2186339847208892285,2834652486731570770,3368413248373876238,12613165369127211520,5560622895220781170,6186606713138896939,8598908210907524311,9057427657487539029,8636516987610232610,9358336747745802623,5196577284175699441,224]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w5,w72,w3,w81,w66],[w5,w72,w3,w66],[w230,w5,w72,w3,w81],[w231,w5,w72,w3,w80],[w132,w5,w72,w133,w3,w14,w81],[w5,w72,w3,w306,w38,w81],[w221,w5,w72,w3,w38,w81],[w5,w72,w3,w38,w202,w127],[w5,w72,w3,w202,w127],[w5,w72,w3,w259,w81],[w5,w72,w3,w71,w38,w81],[w217,w5,w72,w3,w14,w127],[w5,w72,w145,w3,w14,w81,w127],[w131,w5,w72,w3,w14,w81,w127],[w5,w72,w3,w71,w81,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 415 [5766020455637263845,12835261145854108190,17295651111953105072,8073968660059905959,13039984897102503765,2821378004470225093,9358383397295040295,13124068032375168507,6327681161713377456,2224811346763862622,2730630416652689424,13031406829619055422,17434783195701120497,3106941344878101679,12344509372400008,987049496420559835,13108586591520046608,12732239503577329342,698252240641693984,31719369608314239,17016266167523077100,2172402287033474757,9358231544823226601,16176179926027776191,16167477558000053010,521857592559648273,2027096684310421629,9424693388108242056,10156376582418215811,4650041385758216072,7043832161942047647,16976633258769605131,232378071727729436,9291520321355546671,18011285319064691167,107983475042279202,2159961662702951289,14448042501255994153,86095070055600801,1725883469767653408,12621652383925997263,8830687993605]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w5,w72,w3,w71,w81],[w223,w5,w3,w14,w38,w81],[w5,w311,w3,w80,w14,w81],[w5,w3,w290,w14,w312,w38,w81],[w31,w5,w3,w290,w14,w38,w81],[w5,w3,w14,w313,w38,w81],[w291,w5,w3,w14,w226,w81],[w31,w314,w5,w3,w14,w38,w81],[w314,w5,w3,w14,w38,w81],[w291,w31,w5,w3,w80,w14,w81],[w291,w5,w3,w80,w14,w129,w81],[w224,w5,w30,w3,w80,w38,w81],[w224,w5,w30,w3,w80,w81],[w315,w31,w5,w3,w14,w38,w81],[w224,w84,w5,w3,w14,w38,w81],[w224,w5,w3,w14,w38,w140],[w224,w5,w316,w3,w14,w38,w81],[w224,w5,w3,w14,w129,w38,w81],[w174,w5,w3,w80,w14,w81],[w224,w5,w3,w80,w14,w129,w81],[w224,w94,w5,w3,w80,w14,w81],[w217,w31,w5,w0,w30,w3,w81],[w5,w0,w3,w14,w38,w81,w153],[w5,w0,w3,w14,w38,w153]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 339 [2028057015644134172,3035954265628365253,10511170641439458110,9880325363411262965,16176099314395995904,8877715461102043377,12818018662751220603,2160207325266827191,1991076858872834729,11033239550229171278,3703663882811380191,1878981412535194086,12761648713525001011,2067469855186071487,2458431749922874059,15810910197896124945,14662448475033828347,13447091308168338379,16116762101587746221,1417140432628727360,11703566499468315178,1232891258626810410,8903621808698097798,831891357559454011,14659424278583643003,8613481142050786443,1952513976758749499,8276263935083784731,8583333883092476530,13409126071107438347,4426094276639135856,16086062146208906423,8626560208325496209,11941214934632454973,79018571]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w5,w0,w266,w14,w38,w81,w74],[w5,w0,w3,w80,w38,w81,w156],[w5,w0,w3,w80,w81,w156],[w5,w0,w3,w14,w156,w127],[w225,w5,w0,w3,w80,w81],[w317,w5,w0,w3,w38,w81],[w5,w0,w30,w3,w226,w81],[w5,w0,w30,w80,w38,w81,w74],[w5,w0,w30,w80,w81,w74],[w5,w0,w30,w14,w74,w127],[w148,w5,w0,w30,w80,w81],[w5,w0,w30,w3,w14,w38,w66],[w170,w5,w30,w3,w80,w14,w81],[w94,w5,w0,w30,w80,w14,w81],[w5,w0,w30,w3,w80,w14,w66],[w5,w0,w30,w3,w14,w66],[w170,w5,w30,w3,w80,w38,w81],[w5,w0,w30,w80,w129,w38,w81],[w5,w0,w30,w129,w38,w81],[w5,w0,w30,w3,w80,w38,w66],[w231,w5,w0,w30,w3,w80,w38],[w217,w5,w0,w30,w3,w80,w81],[w170,w5,w30,w3,w80,w81],[w5,w0,w3,w80,w166,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 394 [11681029337774821292,12804214343728443559,12830195588678165170,6987649231770100338,190493688615742214,16113912776897997232,3038270702930100385,15143953964463239170,1634854128694521860,12086447650987774315,1270772527082680544,773212053103776187,13051965028932025072,3102419641938617010,1116658573871426306,3036768653973513515,16188767249369772034,10012701126624927648,12683493528981275322,13806380545906695938,16072963623822452159,14380239541163579024,16094635674026462628,6618635559527120033,2184450457180944027,2355946560592817746,11164594029577830923,12817134154777474715,14029240092148631792,4259836399238229418,13406386765704207885,15054035726249962402,13486921591983513082,2159024886004316859,4203632062114456891,1229103618128787519,17877303779414825647,2158588379884546333,12961844069828087098,1046853273838846642,2159118625087337142,124587]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w5,w0,w30,w80,w129,w81],[w94,w5,w0,w30,w80,w81],[w5,w0,w30,w3,w80,w81,w66],[w5,w0,w30,w3,w80,w66],[w230,w5,w0,w30,w3,w80,w81],[w231,w5,w0,w30,w3,w80],[w5,w0,w30,w3,w71,w81],[w162,w5,w3,w14,w318,w38,w81],[w319,w5,w0,w3,w14,w38,w81],[w5,w0,w3,w14,w318,w38,w140],[w5,w0,w3,w14,w320,w38,w81],[w198,w5,w0,w3,w14,w226,w81],[w5,w0,w3,w14,w38,w227],[w321,w5,w3,w14,w226,w81],[w5,w0,w3,w14,w226,w227],[w5,w0,w3,w14,w227],[w31,w5,w322,w3,w38,w81],[w5,w322,w3,w80,w81],[w5,w0,w3,w80,w235,w38,w81],[w170,w323,w5,w3,w80,w38,w81],[w323,w5,w0,w3,w80,w38,w66],[w5,w0,w3,w80,w235,w81],[w170,w323,w5,w3,w80,w81],[w323,w5,w0,w3,w80,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 436 [12878829060630716076,14636123549802638194,15789042718047592269,12817011038813458911,2026040122863721982,4947833239943430623,16117728465056115499,5597313593227527617,2159126235616857517,2158997840097932668,18338652313732165625,17996911120810215965,14371520482035215389,7688172033044120515,18352695815149051803,15861108026000739357,7371573130647486943,16148815308210174507,7349912340904886774,1955096034496659935,1135433920916660763,2157224916742189854,40251377438468621,6700095877706955627,14035669224929938235,4880982533067180923,16116026613840335327,504999437200675537,410621274358488608,1920423159408905006,16505166935903773214,17429493989482233889,16166564894143262842,16293552723919527507,15122839067172930049,3103508575853345203,11534135433662966596,6803582315593928928,13407266768579858912,2159107549433965474,13913667440992720733,7408948571583356401,1953272970993145525,15122821569201511962,707592100491428216,1216179835668976095,16222548231386263921,1303741373204230592,296963938215857665,14780234178422755807,43799193149629696]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w5,w36,w3,w14,w38,w214,w81],[w5,w36,w3,w14,w38,w81,w134],[w31,w5,w3,w14,w38,w81,w238],[w148,w31,w5,w36,w14,w38,w81],[w118,w31,w5,w36,w3,w38,w81],[w31,w5,w36,w3,w14,w81,w127],[w217,w31,w5,w36,w3,w14,w81],[w5,w3,w14,w38,w81,w238],[w5,w36,w14,w38,w81,w74],[w148,w5,w36,w14,w38,w81],[w5,w36,w3,w80,w14,w81],[w132,w5,w36,w3,w14,w38,w81],[w132,w5,w36,w3,w14,w81],[w5,w36,w3,w38,w81,w202],[w118,w5,w36,w3,w38,w81],[w5,w36,w3,w14,w38,w81,w127],[w5,w36,w3,w14,w81,w127],[w217,w5,w36,w3,w14,w81],[w5,w0,w3,w14,w38,w81,w154],[w5,w0,w3,w14,w38,w154],[w148,w269,w5,w0,w14,w38,w81],[w118,w269,w5,w0,w3,w38,w81],[w269,w5,w0,w3,w14,w81,w127],[w5,w0,w3,w14,w38,w214,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 208 [3149068087918017715,12811383944400261599,11216757059908461302,4322325331357465769,3522656163611200459,4679851047938929587,13524908785430047122,9286828821898284587,2390130136635283320,2410330828401942898,16942015237342736818,16222494926638617067,16083476999347027632,3594603827861090529,12858382083732416947,13670409617104055998,2165469850554463164,13198884317048810411,12877405124551881394,958066377583631860,16105146785278588747,14919752232564208097,308019]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w5,w0,w3,w215,w14,w38,w134],[w5,w0,w3,w215,w216,w14,w38],[w239,w31,w5,w3,w14,w38,w81],[w31,w5,w0,w3,w14,w38,w240],[w31,w5,w0,w3,w215,w14,w127],[w5,w0,w215,w14,w38,w81,w74],[w148,w5,w0,w215,w14,w38,w81],[w5,w0,w3,w14,w38,w81,w240],[w5,w0,w3,w14,w38,w240],[w132,w5,w0,w3,w215,w14,w81],[w5,w0,w3,w215,w38,w81,w202],[w118,w5,w0,w3,w215,w38,w81],[w5,w0,w3,w215,w14,w81,w127],[w5,w0,w3,w215,w14,w127],[w148,w31,w5,w0,w14,w38,w134],[w118,w31,w5,w0,w3,w38,w134],[w31,w5,w0,w3,w14,w134,w127],[w225,w31,w5,w0,w3,w38,w134],[w315,w5,w3,w14,w38,w81,w134],[w148,w5,w0,w3,w14,w38,w134],[w5,w0,w3,w14,w38,w134,w127],[w5,w0,w3,w14,w134,w127],[w217,w5,w0,w3,w14,w38,w134],[w5,w0,w141,w3,w14,w38,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 142 [229153557797986061,16086327878253342938,3323083351585955905,16085889901411951071,2158548101171827568,13600228127370144846,12348340203892815283,12415099654605888427,1008448754858177039,14015448242606880759,2161085160784339190,12930080664745368398,12728776940802915002,346588836674793556,11479777420507065358,17302832097634497972,2170154498464538631,6598018702421644635,2000908328434]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w198,w5,w0,w3,w14,w38,w134],[w5,w0,w3,w80,w14,w38,w134],[w5,w0,w3,w80,w14,w134],[w132,w5,w0,w3,w14,w38,w134],[w132,w5,w0,w3,w14,w134],[w5,w0,w3,w213,w14,w38,w134],[w225,w5,w0,w3,w14,w38,w134],[w5,w0,w3,w14,w241,w38,w134],[w5,w0,w3,w14,w38,w134,w324],[w243,w5,w0,w3,w14,w38,w134],[w325,w5,w0,w3,w14,w38,w134],[w310,w5,w0,w3,w14,w38,w127],[w162,w31,w5,w3,w14,w38,w81],[w31,w5,w0,w3,w14,w38,w140],[w31,w5,w0,w14,w38,w74,w127],[w31,w5,w0,w14,w74,w127],[w170,w31,w5,w3,w14,w38,w81],[w94,w31,w5,w0,w14,w38,w81],[w31,w5,w0,w3,w14,w38,w66],[w132,w31,w5,w0,w3,w80,w81],[w5,w0,w3,w80,w135,w14,w81],[w170,w31,w5,w3,w80,w14,w81],[w94,w31,w5,w0,w80,w14,w81],[w31,w5,w0,w3,w80,w14,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 177 [16150442068558636301,18137840808521244145,17489696028880117277,9540496248516125,16091363458506870530,6598018909614324705,10439306681493888498,15640421770872091227,7726916212473691827,2159013610929971679,17992128862406374941,6170599863169535517,13021225956824750882,699465462702874105,16105948554532628912,6586052370979584544,18189809225685736950,9087687322565820189,8032199739252274864,15783113242902126397,18071357052589919655,16094579867952045853,16108845851486151921,16112521539569539057,1058928369]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w31,w5,w0,w3,w14,w66],[w31,w5,w0,w133,w14,w38,w81],[w132,w84,w5,w0,w3,w14,w81],[w132,w31,w5,w0,w133,w14,w81],[w31,w5,w159,w3,w38,w81],[w31,w5,w0,w3,w38,w202,w127],[w31,w5,w0,w3,w202,w127],[w5,w0,w3,w124,w14,w38,w81],[w217,w31,w5,w0,w3,w14,w127],[w31,w5,w0,w3,w124,w14,w38],[w5,w0,w3,w124,w14,w38],[w126,w5,w0,w3,w14,w81,w127],[w5,w0,w3,w124,w14,w81,w127],[w31,w326,w5,w0,w3,w14,w38],[w326,w5,w0,w3,w14,w38],[w86,w141,w3,w14,w38,w81],[w0,w3,w73,w14,w245,w38,w81],[w84,w0,w3,w73,w14,w38,w81],[w0,w3,w73,w14,w38,w81,w140],[w0,w3,w73,w14,w38,w140],[w161,w0,w3,w73,w14,w38],[w0,w141,w73,w14,w38,w81,w74],[w162,w5,w3,w14,w245,w38,w81],[w162,w84,w5,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 300 [11171653873490928101,5917266955293290975,12683155806556724720,17428663315925241353,6624546539851341629,17434783021205163803,2161568721266417139,12758745515991151103,11172867737885093399,3368323097702761183,2184811928630177794,16085674774531685890,13021238023222383681,3472090138242199029,14083001970188553722,17963534133784925380,11175672393721044864,6699121619980217499,5413377285421068767,15950905600795410512,16131081305132440347,3310920752072348418,1007314025897208896,8083387398394489866,2030138467027987500,14180342953135778844,14102811324208297153,12809277159168392657,13679490551420138959,3311185620333768181,13092445402673413024,3183042379292858295,10055266330522203095,11939831892829986683,12804211928074664475,3206613455378823096,12884191272385107756,10389228263477999797,4425816570169843469,4289034003761252411,410610676004662475]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w162,w5,w3,w14,w38,w81,w140],[w162,w5,w3,w14,w38,w140],[w162,w161,w5,w3,w14,w38],[w162,w5,w141,w14,w38,w81,w74],[w5,w3,w246,w14,w38,w81],[w5,w3,w14,w38,w81,w327],[w162,w5,w3,w14,w38,w81,w74],[w162,w5,w14,w38,w81,w74],[w148,w162,w5,w14,w38,w81],[w162,w5,w3,w80,w14,w81],[w132,w162,w5,w3,w14,w81],[w162,w5,w3,w14,w38,w81,w202],[w118,w162,w5,w3,w14,w38,w81],[w162,w5,w3,w14,w81,w127],[w217,w162,w5,w3,w14,w81],[w5,w0,w3,w14,w245,w38,w140],[w84,w5,w0,w3,w14,w38,w140],[w84,w161,w5,w0,w3,w14,w38],[w328,w84,w0,w3,w14,w38,w81],[w75,w84,w5,w3,w14,w38,w81],[w5,w0,w3,w14,w38,w81,w139],[w178,w5,w0,w3,w14,w38,w81],[w84,w5,w0,w14,w38,w81,w74],[w148,w84,w5,w0,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 347 [8912674187432639883,10028543900396141067,8875712441806477158,11939248233172896523,14897542326287621032,9803786191621222066,17586427950795644171,4322224992459663117,16103600390171000059,3313730905837919234,4322571281361485264,854388962133540091,13599940553400517343,8866246247182152627,6968154953362587898,1127885573565386230,12687448338794032628,8897720929496199344,16081471626652957963,13452728990206833170,2049399202797130545,3314371010432277623,4696677248799574049,3702290899282123611,1966976940510328248,13024903462613987123,16086079376315035824,1359894870293988256,1008446068586415543,1359806909395296040,9291839402479104454,17346260600481319853,17345353239013036333,6560350036112736557,3741272945224026123,7785329211797978551,13140196442585729836,3211398545404555976,13199043395752736183,12686424498403934133,18175873661893615866,16095015611617029947,1360000423560460353,1359849553289493324,3432018638797783293,13529603910546828785,81873874865800900]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w84,w5,w0,w3,w80,w14,w81],[w84,w5,w0,w3,w80,w81],[w84,w5,w0,w3,w38,w81,w202],[w118,w84,w5,w0,w3,w38,w81],[w84,w5,w0,w3,w14,w81,w127],[w217,w84,w5,w0,w3,w14,w81],[w43,w5,w0,w3,w14,w81,w140],[w43,w5,w0,w3,w14,w140],[w5,w0,w141,w14,w38,w140,w74],[w250,w5,w3,w14,w38,w81,w140],[w5,w0,w3,w14,w38,w140,w74],[w5,w0,w3,w80,w14,w81,w140],[w5,w0,w3,w14,w38,w140,w202],[w118,w5,w0,w3,w14,w38,w140],[w5,w0,w3,w253,w14,w38,w81],[w5,w0,w3,w14,w140,w127],[w217,w5,w0,w3,w14,w140],[w329,w5,w0,w3,w14,w81,w140],[w250,w5,w3,w14,w38,w140],[w5,w0,w3,w14,w44,w140],[w5,w0,w3,w80,w14,w140],[w132,w5,w0,w3,w14,w140],[w5,w0,w3,w253,w14,w38,w140],[w5,w0,w3,w14,w38,w140,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 341 [13670583737678015259,8195057848793837042,12767129088301053915,12335972897104138975,17705259662835428011,16087471352393490733,12463445881392575778,13093691308104349484,18354071190163381108,7797063644131888928,17735984509489479500,13171193544732340781,8906840062637226618,10031124106795440987,13236868559989935933,207037394044403063,14644974038199315962,8875622394949542623,8698902474820006071,3310246409511864283,1048161333710872482,13022759613861023532,16499135583721323365,13237402827850719967,839016091802448056,5433173134292336463,16598979748630144587,10037216682639582644,8122993491590220555,13310348615032965899,8120190708001764968,9380433024614120588,13900554522938357943,13886392860551919202,17358828092970985403,13308474310898942765,13093576734055823546,462364128817634173,16083249204612444895,13309996565606589490,6848748840211757232,13056744432226840752,13211857925741852272,436747841008]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w178,w5,w0,w3,w14,w38,w140],[w330,w5,w0,w3,w14,w38,w140],[w329,w5,w0,w3,w14,w140],[w5,w0,w3,w331,w14,w38,w81],[w332,w5,w0,w3,w14,w81],[w5,w0,w141,w3,w166,w81],[w302,w0,w141,w14,w38,w81,w74],[w5,w254,w141,w14,w38,w81,w74],[w5,w0,w141,w80,w14,w81,w74],[w118,w5,w0,w141,w14,w38,w74],[w5,w0,w141,w14,w74,w127],[w148,w5,w0,w141,w80,w14,w81],[w148,w5,w0,w141,w14,w38,w202],[w5,w0,w141,w14,w129,w81],[w5,w0,w141,w3,w14,w81,w66],[w5,w0,w141,w3,w14,w66],[w5,w0,w141,w3,w80,w81,w202],[w118,w5,w0,w141,w3,w80,w81],[w142,w5,w0,w3,w14,w38,w81],[w5,w0,w141,w3,w14,w202,w127],[w5,w0,w141,w3,w71,w14,w81],[w5,w256,w3,w80,w14,w81],[w170,w5,w3,w80,w14,w44,w81],[w257,w5,w0,w3,w80,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 366 [16099513466299461815,6586433575303955506,13144236782388621420,8839079166080515512,12948629374559050715,7111949770745558140,13293266122361766326,9347251153583958146,9417274995331015096,12876695718056409614,7362184066691364514,7210134690924131853,8794959113040628630,9452476042850534111,84997337818816699,1048100723122440971,1237920410822806348,3312973065204315711,3311105818265020145,12619418198217821091,17375695550920832189,12745005584744297261,13095266717686674867,13486921280900152757,13500485168219773883,15217095501680683963,8291935104617889675,412399182123556827,3665890014895746544,6581799043374692542,12733288823974835637,9056936843791817509,17703656413201284535,1010413480993301037,7731288547322421083,730391586985079067,17923502842915603167,3311378475975924493,14644400849706414258,3313297886317036724,16963667783198105348,2512734398964431243,8867009004027698950,16071323424000580379,10605409434117994274,1347105946127047515,3110727433304377224,13939518679019382579,12804921698922707393,54714225]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w5,w0,w3,w80,w14,w44,w66],[w5,w0,w3,w14,w44,w66],[w333,w0,w3,w166,w38,w81],[w5,w258,w3,w166,w38,w81],[w334,w5,w3,w135,w14,w38,w81],[w5,w0,w3,w135,w14,w38,w137],[w5,w0,w3,w14,w38,w137],[w198,w170,w5,w3,w80,w14,w81],[w198,w5,w0,w3,w80,w14,w66],[w198,w5,w0,w3,w14,w66],[w261,w5,w3,w14,w38,w81],[w5,w3,w14,w38,w81,w335],[w5,w263,w14,w38,w81,w74],[w5,w263,w3,w80,w14,w81],[w118,w5,w263,w3,w14,w38,w81],[w217,w5,w263,w3,w14,w81],[w5,w0,w316,w3,w80,w81],[w217,w5,w0,w316,w3,w14,w81],[w5,w0,w3,w80,w14,w81,w212],[w118,w5,w0,w3,w14,w38,w212],[w5,w0,w3,w220,w14,w38,w81],[w217,w5,w0,w3,w14,w212],[w329,w5,w0,w3,w14,w127],[w43,w5,w0,w14,w74,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 423 [17528818060334828427,16767095719985721530,825274235316754865,7080467171359969179,12330282502096838838,2025498617671868512,1954827983923560975,2021583090281552939,1984709864288103307,9417525186810026780,3311134520067697436,9764569313084050276,9735713441632530616,7257144108861328267,18307003889838918539,3311990835372231545,10045755897104708468,13117684675898992523,10017864866672345189,13479025792277777163,13812734333006180576,3313730905838501055,16337386177092705156,14966516877001764336,17347228858356580287,12731880703182742573,13527602386326240444,3101585050253894322,2025242947599469323,13414993039818082091,9947936298288132786,13565650404908477944,10677465929136586163,12734368510113931051,11073083466424825264,13455293038434762170,13092494880966554042,3124191520838942133,10055300386056943034,10036908046790032007,7761035117689818028,795882640858893118,13094791010296966027,831870362875965624,824363977743731595,12227477544911997798,10019255084661814091,836346316975704843,15263105196362651]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w148,w43,w5,w0,w80,w14,w81],[w94,w43,w5,w0,w14,w81],[w43,w5,w0,w3,w14,w81,w66],[w43,w5,w0,w3,w14,w66],[w118,w43,w5,w0,w3,w80,w81],[w118,w43,w5,w0,w3,w14,w127],[w43,w5,w0,w3,w71,w14,w81],[w302,w0,w3,w14,w74,w127],[w265,w254,w3,w14,w38,w81,w74],[w5,w254,w3,w14,w38,w74,w127],[w5,w254,w3,w14,w74,w127],[w336,w5,w3,w14,w38,w81],[w5,w254,w3,w80,w14,w81],[w132,w5,w254,w3,w14,w81],[w5,w254,w3,w14,w38,w127],[w170,w5,w3,w14,w38,w81,w74],[w5,w0,w3,w14,w38,w74,w66],[w144,w5,w0,w3,w14,w38,w81],[w5,w0,w3,w80,w171,w38,w81],[w5,w0,w3,w80,w14,w74,w127],[w170,w5,w3,w80,w14,w81,w74],[w5,w0,w266,w80,w14,w81,w74],[w5,w0,w3,w80,w14,w74,w66],[w5,w0,w3,w14,w74,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 389 [13094143636030597755,3102517781240608695,3110910560878484315,3310343835522383134,17995741496002763732,818342017694950445,6583025706167884555,13676790710838188800,13221929383544535736,16075493407748373949,1990602617482951746,17358216265234894619,11190578388212331789,2205440672411741163,5498028642267859851,3183179533579472027,17755877481670434796,16135114024430564141,16112512971325749072,11068611064792463184,3004836496694549350,14105194065699649970,2536568638341627839,8192530524261302210,2819941723156916007,6137828432990579470,12401518141315953122,14623795479585954587,13314750180938681867,13238773157465623408,6392126494159654323,11205850838421863967,5432949027573522299,7276344426615225211,3584626826809630507,7290757874772824799,9596600955351050682,5827617745464587696,18109782492314253766,5971625831376733485,17666465948768480765,11508154940555392301,7124668195349389176,7124437522175342000,7124414119639603970,17297809065862123523,12829441619446071500,6209885406766166560,3311518355486781595,24551332726]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w144,w5,w0,w3,w80,w14,w81],[w5,w0,w3,w80,w171,w81],[w182,w5,w0,w3,w14,w74],[w5,w0,w3,w171,w14,w38,w127],[w5,w0,w145,w14,w38,w74],[w5,w0,w3,w71,w14,w38,w74],[w5,w0,w3,w14,w303,w74,w127],[w5,w0,w145,w14,w74,w127],[w131,w5,w0,w14,w74,w127],[w5,w0,w3,w71,w14,w74,w127],[w5,w0,w3,w71,w14,w74],[w5,w0,w3,w14,w140,w74,w127],[w267,w5,w3,w14,w38,w81,w74],[w337,w5,w0,w3,w14,w38,w81],[w148,w5,w0,w3,w213,w38,w202],[w338,w5,w3,w213,w14,w38,w81],[w5,w0,w3,w213,w38,w202],[w5,w0,w3,w87,w14,w38,w81],[w148,w5,w0,w3,w14,w38,w66],[w5,w0,w3,w80,w87,w14,w81],[w103,w5,w0,w3,w80,w14,w81],[w148,w170,w5,w3,w80,w14,w81],[w148,w5,w0,w266,w80,w14,w81],[w148,w269,w5,w0,w80,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 343 [8428876890403778695,5864495920811434463,2462109016710558238,3765011655733039839,7052749363950792179,14195439531713781806,16144167713727291572,795882640854332243,8866229267668372347,7124548425859075004,11196908903229455210,3313096157608708947,12155333466670209939,10019254854536801785,1048100723122440971,15433266436294609740,18043121280138392111,13145834549020124717,13446353897232316601,12731879215729124532,6969796209981043912,517343909066271158,11238220474526101199,16555845714776874907,11191447766406587681,242915340918514338,2157410813996902832,11193465949281968234,17758502110790988256,3916840525797999917,14180493574066651078,2162324133268249466,13428884291119968991,4873789774774140083,11094817498324163403,3313155853338428127,680852414796951431,15292148747164580015,18065958959880670706,5618818838017452661,3313981782274551280,12498297893750157255,3878550208]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w148,w5,w0,w3,w80,w14,w66],[w148,w5,w0,w3,w14,w66],[w148,w221,w5,w0,w14,w38],[w170,w5,w3,w14,w129,w38,w81],[w170,w5,w3,w14,w38,w81,w66],[w132,w170,w5,w3,w80,w14,w81],[w132,w170,w5,w3,w80,w81],[w170,w5,w3,w80,w38,w81,w202],[w118,w170,w5,w3,w80,w38,w81],[w170,w5,w3,w80,w14,w81,w127],[w5,w3,w14,w38,w81,w228],[w132,w170,w5,w3,w14,w81],[w170,w5,w3,w38,w81,w202],[w118,w170,w5,w3,w38,w81],[w170,w5,w3,w14,w81,w127],[w217,w170,w5,w3,w14,w81],[w5,w0,w3,w14,w129,w38,w66],[w231,w5,w0,w3,w14,w129,w38],[w132,w5,w0,w3,w80,w129,w81],[w118,w5,w0,w3,w129,w38,w81],[w150,w5,w0,w3,w14,w38,w81],[w5,w0,w3,w14,w129,w81,w127],[w217,w5,w0,w3,w14,w129,w81],[w94,w5,w0,w3,w14,w38,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 287 [481704247423065947,16658251865383630171,2355578448421364191,5801444967800222688,9151877496620208670,15813118296792582,4322461939916612069,8339749201000968671,3711872183716578015,9572432349216615196,795880023341629617,5201083729828759057,13821463417700748857,821356247255334847,3545374954693053214,4072285521475318152,819125986591289523,4228526772376744161,5971528746304319667,12734245402467377334,807176688475048736,16072071272998904331,15016696067165369265,3312967466337615537,17706036810329375592,9286287186251438125,10307909088092302834,2377533216897620470,11184552096731037343,13740993504319916955,9430263155067426682,95795064]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w94,w231,w5,w0,w3,w14,w38],[w5,w0,w3,w14,w38,w81,w151],[w217,w94,w5,w0,w3,w14,w81],[w5,w0,w3,w80,w38,w66,w202],[w118,w5,w0,w3,w80,w38,w66],[w5,w0,w3,w80,w14,w66,w127],[w132,w5,w0,w3,w80,w14,w66],[w132,w5,w0,w3,w80,w66],[w174,w5,w3,w14,w38,w81,w66],[w5,w0,w3,w14,w66,w127],[w217,w5,w0,w3,w14,w66],[w5,w0,w100,w3,w14,w38,w66],[w5,w0,w3,w14,w38,w66,w58],[w103,w5,w0,w3,w14,w38,w66],[w104,w5,w0,w3,w14,w38,w66],[w132,w5,w0,w3,w14,w66],[w5,w0,w3,w71,w14,w38,w66],[w5,w0,w3,w14,w259,w66],[w5,w0,w133,w3,w80,w14,w81],[w5,w0,w133,w3,w80,w81],[w5,w0,w3,w80,w202,w127],[w5,w0,w145,w3,w80,w14,w81],[w5,w169,w3,w80,w14,w81],[w5,w3,w80,w14,w81,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 400 [12950019157190357712,13088262748493852156,5201082938959481720,12361068161514648934,685355699782680759,12733172262112024094,14689446761317543408,626089073186645799,6967074529134077520,11197822438920007862,796685674259434315,2163517163315792742,801166066776212998,12684107634496801541,13583665006888804208,413630635202174832,6882309320456664496,9430426618304782251,3310257902174449774,5971657785779347209,16130868022421827057,7307568214278009746,5273141885923625829,12684582211117460998,5792739486043963136,8093564835558301579,801836448622961920,1963012764991462235,12990718304218454955,13011708163264163317,1045083302992026497,16619482426340051578,2186101992377036272,11168939217766837003,8654541530631898779,17835063058308657229,13410490137857463597,1056123407643282801,12147017062417011167,3310403721278581467,10171356645366422425,3075917979995282210,2506585188688661418,15790295442591391928]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w170,w5,w3,w80,w14,w129,w81],[w170,w94,w5,w3,w80,w14,w81],[w170,w5,w3,w80,w14,w81,w66],[w170,w5,w3,w14,w81,w66],[w230,w170,w5,w3,w14,w81],[w170,w5,w3,w80,w81,w202],[w118,w170,w5,w3,w80,w81],[w172,w5,w3,w80,w14,w81],[w5,w0,w3,w80,w14,w81,w153],[w5,w0,w3,w80,w14,w153],[w5,w0,w266,w14,w129,w81],[w5,w0,w266,w3,w14,w81,w66],[w5,w0,w266,w3,w14,w66],[w5,w0,w266,w3,w80,w81,w202],[w118,w5,w0,w266,w3,w80,w81],[w5,w181,w3,w80,w14,w81],[w5,w0,w3,w80,w14,w129,w66],[w5,w0,w3,w14,w129,w81,w66],[w5,w0,w3,w14,w129,w66],[w230,w5,w0,w3,w14,w129,w81],[w231,w5,w0,w3,w80,w14,w129],[w118,w5,w0,w3,w80,w129,w81],[w150,w5,w0,w3,w80,w14,w81],[w5,w0,w3,w80,w14,w81,w151]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 489 [17920350320441010907,814407650839666968,9356560234123005366,17499693585165217621,1004990052199221549,2890795645754466884,6560349769192639323,2482234508877460818,2454929286749973355,12775886895419842827,2653114696135479824,1291119462206607746,12329479033033252642,13190721666438179355,16128848195126736762,3314247863804214386,1886428401260780537,6590505645862778732,1359879979297025520,8578982675274906301,15814349801961204651,3310327947180226318,6498116618705809526,13093003015058336731,15806327502322973365,12877394296829631323,1021010188711097013,4570179651824493279,3314007112940566359,16514119684252889154,6537741918273252139,8842172847322258347,6618925518244461239,13672285794230833887,3310747018781666805,5408254480059685714,189959809164842859,7841098936969110239,3310606280136437983,8192530525805473850,8266259814278722231,8264870016409630763,13222466113573353259,12859935654821965298,12262727302851010037,17816048479590222767,16080997406470233866,5417260487868809137,15914627070587435440,8625202095172280093,8356915872989296027,11736270101024340407,2159961673057398975,13308945432305179404,17994607715369742569,4255321612425927469,13969897177730194843,6560468859979930465,16099150436621271519,11736117514391319984,3313176394750176759,2159655100437872555,1998241380659552060,12889170085267554219,19718310271393276]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w94,w269,w5,w0,w14,w81],[w94,w5,w0,w3,w80,w14,w66],[w94,w5,w0,w3,w14,w81,w66],[w94,w5,w0,w3,w14,w66],[w230,w94,w5,w0,w3,w14,w81],[w94,w231,w5,w0,w3,w80,w14],[w94,w5,w0,w3,w80,w81,w202],[w118,w94,w5,w0,w3,w80,w81],[w5,w270,w3,w80,w14,w81],[w5,w0,w3,w80,w14,w81,w154],[w5,w0,w3,w80,w14,w154],[w269,w5,w0,w3,w14,w81,w66],[w269,w5,w0,w3,w14,w66],[w118,w269,w5,w0,w3,w80,w81],[w174,w5,w3,w80,w14,w81,w66],[w5,w0,w100,w3,w80,w14,w81],[w230,w5,w0,w3,w14,w66],[w5,w0,w3,w80,w66,w202],[w118,w5,w0,w3,w80,w66],[w5,w0,w100,w3,w80,w14,w66],[w5,w0,w3,w80,w14,w66,w58],[w103,w5,w0,w3,w80,w14,w66],[w104,w5,w0,w3,w80,w14,w66],[w5,w0,w3,w80,w71,w14,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 420 [16116810962127729375,6569360268528057522,3110768721457294171,476112392073718747,7790653091237311199,33211516962518127,3310901532731563821,8120191728456379164,17991967501344725851,15259003868327891061,6642237342126714366,17608808968270299871,18132019299210430493,16112804113269354269,3310252272126753442,6266690571565739434,5724139412375913569,8267115442858831130,12878654304428305195,8277350219509366194,16081047689519871421,589399314296130498,15828926512174903387,12877809674456312748,6569392253259593138,12684438860031790635,12406837246284475141,13670525831158967792,3312885102964846073,15783721805958264300,13817852191267593051,13455268532325305786,949679983146415997,13559759559401332635,6971223539136119519,7785354669927332059,17583415822412356523,445279887756589357,12732277465004888799,17706383198220395952,8093564809385499949,5917262755479561984,13380202193290817550,362082789248282105,5045164208592715808,10583210813996474853,14042024823884013357,10173057250188193806,16070444383840886642,3312611791299541458,9358386961567440045,18073754391079924338,7670438361535813165,4043668222100975088,13822356411561071327,3314016981451386885,16112804117323308830,6982301201310113746,96]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w182,w5,w0,w3,w80,w14,w66],[w182,w5,w0,w3,w80,w66],[w174,w5,w3,w14,w81,w66],[w5,w0,w100,w3,w14,w81,w66],[w5,w0,w3,w14,w81,w66,w58],[w103,w5,w0,w3,w14,w81,w66],[w104,w5,w0,w3,w14,w81,w66],[w5,w0,w100,w3,w14,w66],[w5,w0,w3,w14,w66,w58],[w103,w5,w0,w3,w14,w66],[w104,w5,w0,w3,w14,w66],[w5,w0,w3,w71,w14,w66],[w182,w5,w0,w3,w14,w66],[w5,w277,w3,w80,w14,w81],[w5,w0,w278,w3,w80,w14,w81],[w230,w284,w0,w3,w14,w81],[w230,w5,w277,w3,w14,w81],[w230,w5,w0,w3,w194,w14,w81],[w230,w5,w0,w278,w3,w14,w81],[w231,w15,w0,w3,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 460 [3366833373547344,13055376642738796118,12889032801857001648,3313118071121325561,13588168379543283278,16100617449769169072,6286862841901098082,18050284567301382879,8515727032593714733,3310852571805904987,2159264210228288942,16072183984299368296,17346334536546413282,16120633641556368173,140419776994213858,17506300360882422495,16084656619642871751,14263708501002338546,4575426301240749558,17500843752358600535,16072067442505887225,13687248298454756338,17234699370805851072,17444505573651167,4463634437262668000,5782045794077940528,17428312365459305183,13382169076681171005,17816129811164535641,8771246816245809213,12869892938909605787,16840370639012229353,13213290484868333045,3312128194801019737,13475859702790414335,15925818724078246329,4467293613782482418,16075350327863245825,17343888905127316353,4465804739579203357,825754859013922593,3312883166488409867,14128882118941240637,1432034297912359356,1431914453139323318,16510730165403336178,2355957787253792514,9312874180372384240,445300678546460571,16098598502996006486,10017425170989345043,2157470748840561408,2007227805978041311,1732665546583550747,795770244162805938,9976266894466740827,13066581751884963962,1431963653666373045,4466931693505787322,6754756662257429425,17463585014185401943,2822273404625046829,1431901012541299570,17705632616697935290,1144045196479913261,12348348894410034544,43895]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w5,w159,w3,w80,w81],[w5,w0,w279,w3,w80,w81],[w5,w0,w3,w14,w38,w138],[w132,w339,w5,w3,w14,w81],[w132,w5,w0,w3,w14,w138],[w5,w0,w3,w306,w14,w127],[w5,w159,w3,w14,w38,w127],[w221,w5,w0,w3,w14,w38,w127],[w221,w5,w0,w3,w14,w127],[w5,w0,w145,w3,w14,w38,w202],[w5,w0,w145,w3,w14,w202,w127],[w5,w0,w3,w71,w202,w127],[w340,w5,w3,w14,w259,w81],[w271,w5,w0,w3,w14,w259,w81],[w105,w5,w0,w3,w14,w38,w81],[w155,w5,w3,w71,w14,w38,w81],[w176,w5,w3,w14,w81,w127],[w105,w5,w0,w3,w14,w81,w127],[w5,w0,w145,w3,w71,w14,w81],[w131,w5,w0,w3,w71,w14,w81],[w155,w5,w3,w71,w14,w81,w127],[w155,w5,w3,w14,w81,w127],[w5,w0,w3,w14,w82,w81,w127],[w5,w0,w3,w71,w14,w66,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 368 [2163388851976606129,13198767390124794273,12760581667555851778,1500000702748627377,15194864366509253696,3209671303636945670,8916013895198182267,7162573745925583327,12804235167166161819,795920846336144577,3311951562482076700,12731879215729122153,4463261520801539272,16308978897303501505,13742148954234695168,12682944696319410222,3869604733087910768,1432033954210306037,4465517905240530525,7714095236311370721,1117419383287286763,12118608408203043807,49733173276357093,7740330990478408112,2441357388412755383,13083765449642656114,13559331648502478287,13696536603319231199,14897540092122631740,11027920952367464116,795965251961637916,9275218674182005727,5458694772983205867,18330458663601620675,8867008997360603709,16070636989710867227,16091992522807440419,1948370513167253346,1024866451813687067,9273108697377060892,13267798509649773209,1096940909727784320,340507426673261208,6598334019765]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w155,w5,w3,w71,w14,w81],[w5,w0,w146,w3,w71,w14,w81],[w5,w0,w3,w71,w14,w82,w81],[w222,w5,w0,w3,w71,w14,w81],[w126,w5,w0,w3,w71,w14,w81],[w217,w5,w341,w3,w14,w81],[w217,w5,w0,w3,w331,w14,w81],[w217,w5,w342,w3,w14,w81],[w217,w5,w0,w3,w343,w14,w81],[w217,w5,w277,w3,w14,w81],[w217,w5,w0,w3,w194,w14,w81],[w217,w5,w0,w278,w3,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 620) (nx := stop_x_5) (decHints stop_P 170 [13989063560511757083,3441276926426144545,1006204745454678751,17808323118773508987,17330482434858244381,16077176619472491069,17767227724561234467,12741210640005771837,874787958933794873,2584917880841953069,16118141034349977518,9880318362614825011,13371381605394686943,8844716440359592117,7807835138074044075,13371381596233116651,13744351304698146992,17343570761258597054,13365204536653809933,13740729520666415280,12733482241171046077,547031019455909360,177876315]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6))) ++ (((stop_d_6_7 ++ stop_d_6_8) ++ (stop_d_6_9 ++ stop_d_6_10)) ++ ((stop_d_6_11 ++ stop_d_6_12) ++ (stop_d_6_13 ++ stop_d_6_14)))) ++ (((stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17)) ++ ((stop_d_6_18 ++ stop_d_6_19) ++ (stop_d_6_20 ++ stop_d_6_21))) ++ (((stop_d_6_22 ++ stop_d_6_23) ++ (stop_d_6_24 ++ stop_d_6_25)) ++ ((stop_d_6_26 ++ stop_d_6_27) ++ (stop_d_6_28 ++ stop_d_6_29)))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_7 stop_l_6_8) (LevelN_append stop_l_6_9 stop_l_6_10)) (LevelN_append (LevelN_append stop_l_6_11 stop_l_6_12) (LevelN_append stop_l_6_13 stop_l_6_14)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17)) (LevelN_append (LevelN_append stop_l_6_18 stop_l_6_19) (LevelN_append stop_l_6_20 stop_l_6_21))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_22 stop_l_6_23) (LevelN_append stop_l_6_24 stop_l_6_25)) (LevelN_append (LevelN_append stop_l_6_26 stop_l_6_27) (LevelN_append stop_l_6_28 stop_l_6_29)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 671 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w197,w3,w14,w38,w81],[w28,w6,w3,w14,w38,w81],[w28,w72,w3,w14,w38,w81],[w291,w28,w3,w14,w38,w81],[w224,w28,w3,w14,w38,w81],[w28,w0,w30,w3,w14,w38,w81],[w31,w28,w0,w3,w14,w38,w81],[w28,w0,w141,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 414 [1012460047010982749,6731592117013667323,14510434246971841899,7716555886724665594,4268073591273599339,1012217256802466667,4256248247666630203,16407092493292909855,3182656438555889905,7057899464537426987,1496533873306250284,14042497162139537938,13812768415201341664,12762640484336189926,4472551485117046291,13529579412846952720,4642725298457288194,12881950483944682464,1949509655691596209,1012217255240108827,1966966636912778779,1953177055946246942,12806181123332446385,10101998023521203,4259062860752814097,2178350289973349900,16180460992700945120,7715015810695102483,4676636050665621169,1346788546148807345,1958013279936430404,14123335771668622107,6700225243203814388,4806541130521775121,373520251903220523,1237154981718200606,1027577268182233332,3174480220287722496,6659465313623865102,3173976824999533612,10100496495329164044,10111440920096616671,7129973246307080987,8210096394580703023,4551761651887516716,11771512009421]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w28,w0,w3,w14,w38,w44,w81],[w198,w28,w0,w3,w14,w38,w81],[w43,w28,w0,w3,w14,w38,w81],[w28,w0,w3,w14,w38,w81,w74],[w148,w28,w0,w3,w14,w38,w81],[w28,w0,w3,w80,w14,w38,w81],[w28,w0,w3,w80,w14,w81],[w132,w28,w0,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 431 [13957142061545102364,13165642072070668722,14029207365059987121,12737219556458738113,16263264277970923713,11957534961922323120,1948001322273554868,13898589768640741515,4734059135828541872,2018097174547235572,13961635711025949724,13957132208885056194,1986916135411497137,3115185183689313051,3106106309211786764,12322610267906845508,16335332935592494862,10151973316861213361,3110663715652573995,14030332330738101068,7057899740128986805,3115098971350695970,15271707169842203707,17315285336190550059,14028742711220830370,2360928210075956917,1957944614685707276,364426416532204315,2164182687041110722,12784331062690991148,7717834678074324422,4299548690572479518,4823833356477939980,12341202951928463377,770131211614498603,4964076956336130863,7730119460110865120,6780748758406925812,2167045475781579039,5494183442938309392,256424039852138526,13814162944430047775,1207176957873206735,2161978626493066011,1953272793377368849,1232608807738231915,17416593054370647104,503375075]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w132,w28,w0,w3,w14,w81],[w28,w0,w3,w14,w38,w81,w127],[w28,w0,w3,w14,w81,w127],[w217,w28,w0,w3,w14,w38,w81],[w217,w28,w0,w3,w14,w81],[w5,w292,w3,w14,w38,w81],[w5,w6,w3,w14,w344,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 355 [1954018742029216539,16230415484192561963,1288101735556650675,3332947266154651980,2040625144675569423,1971456585313357493,4475201441523067740,12736655575700209692,343612440572903649,18090128096041772,5891361086971703323,5827746844763350300,16150403165519682331,733873441553363401,9366326467523988494,12949473759569819228,13308915025498398920,2184810628416538802,2012018328840589547,10064138808235625355,5766893415004416907,10055390678741308773,5801187040283036587,2513267002637573826,4253366186603892239,1295979220114815995,12952303822061010491,2178415048508259123,14048893544028418427,12256862646336387963,7721156641673056929,12770814434436977003,12668972171961544979,12811359625566894907,18019515714573088700,608174107793651]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w117,w5,w6,w3,w14,w38,w81],[w117,w5,w3,w14,w38,w81],[w5,w6,w3,w14,w38,w81,w65],[w5,w6,w3,w14,w38,w65],[w5,w3,w14,w38,w81,w65],[w301,w5,w3,w14,w38,w81],[w294,w5,w6,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 403 [13236584053898689292,356557990953989052,1217011022699815865,17560584137359995195,13238928292808830740,13977680071103576999,14101825688563589711,16410193120346185663,18257350718605936112,13818098925170483012,14204136697239568323,12952286281731130303,13236844233009207223,6409455663949228834,17501534751041396527,12828212507621073252,13891699652668932579,2574247969616539855,4294643698998791995,16111549649024619449,14631804559829741616,10975033670522346681,12221267082411447951,18189541901168515240,4310774853086551611,13420299242101258811,11776808473236206311,5114683860373294878,1008740069944574442,14105218023262272435,16139770829150458815,6265562336946273072,16834649710262166139,17910706564088043441,7417966413879118683,10579511599087713273,17513277332920007081,13813582091692769565,13456525042789626083,16409212222854345651,8872789587167264706,12758594293527677819,12951764546733908144,16411050950085817278,7184290473668447893,16192612961032058427,739630752180145]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w5,w6,w3,w14,w318,w38,w81],[w31,w5,w6,w3,w14,w38,w81],[w5,w6,w14,w38,w44,w81],[w198,w5,w6,w14,w38,w81],[w5,w6,w3,w14,w38,w81,w74],[w5,w6,w14,w38,w81,w74],[w148,w5,w6,w14,w38,w81],[w5,w6,w3,w80,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 428 [4254794169275476843,15094677796438479793,8867050764820511663,13040755660087081905,12948062410602817560,11135356217695539395,3133304035807574975,17849940342463992107,13509597217657093028,16270590297343142779,12817741416145781958,11578957651797062327,832745783268216331,1045037324025246952,16695373516579302940,1012037828642287233,801220585775986424,12877971441778081464,13525348460454981826,8880702324817246611,12747925876360592162,3110741263799384983,13369982957362224049,12902248641338724039,3236975342056033986,3237168609880883689,6124384369616862607,16790279201449773947,10582316391355902195,11139983197513006878,13373451993422536462,14671805777672912583,13261835054271834041,18358852171107761047,13888752442805490957,6880130769480487630,1051513099169871807,12805397482281092346,13963254254983688385,2159374559291943368,4225941255835237250,8914799220530754467,12748207834994909663,1768481932853611138,3022382264877162385,41560175]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w5,w6,w3,w80,w14,w81],[w132,w5,w6,w3,w14,w81],[w41,w5,w6,w3,w14,w38,w81],[w5,w6,w3,w14,w38,w81,w202],[w118,w5,w6,w3,w14,w38,w81],[w5,w6,w3,w14,w81,w127],[w217,w5,w6,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 491 [11253260312335817628,17960601028086495690,10132150256323892237,13811732875924345500,12824582207437777534,1127517524425912111,16118138833775902497,3108251277745893425,3593627217802801039,17484927734176545777,9959890353733271990,12109318174328924203,3106535627950857227,5520306029670287900,11608767907980135452,13405996096541470783,840726115851088146,869541327929417995,1241651066957336844,15715460122729541563,9301923078965105307,9307548629299470760,14897539102501507624,13910511770630414110,2241700874969355184,1241607772817520238,11027920392368889199,10455791710833938811,11103651462590425369,2466630232823804097,11037111554155868239,16999840830204768114,17449639777644966636,10840050294891803172,10754475722761015081,13972726955782991657,14563693187909332657,2203602454157069809,4585274241210681372,4051165889485711761,11135327004106826410,12739162903924046366,820693899024589744,845284797539661478,9132941094843127566,12056041197459467404,837926447900996363,10523517571184689336,629400]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w217,w5,w6,w3,w14,w81],[w123,w72,w3,w14,w38,w81],[w308,w5,w3,w14,w38,w81],[w5,w3,w14,w38,w81,w125],[w309,w5,w3,w14,w38,w81],[w5,w72,w30,w3,w14,w38,w81],[w5,w72,w3,w318,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 375 [8506069062462933996,8030112435812410891,17000132701628080313,18359746920939699911,11883276451019126285,3044029205453088527,16564152433931570162,6705310213455601857,3319687086493520221,1248101260231409519,5900367689234521591,12770820942287740849,16226804678737473052,12952286230124486945,4322395696893017619,16293595843605380092,13818137044126245137,4322395696928112579,12763115560869903257,16071951823998504479,4474239987639817281,13371502384834736511,9194171065555532188,12948298839719222930,12747758581817861055,2178494908316988339,72595385062789376,8610322993721089,12784451124430190583,8868791291261010198,4819269188553132859,9835813393491038625,5710567286277933355,16623878099815425277,16247599734949887553,13569297371885551937,5714914278439107627,65028206]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w31,w5,w72,w3,w14,w38,w81],[w31,w5,w72,w3,w38,w81],[w5,w72,w141,w3,w14,w38,w81],[w5,w72,w3,w14,w38,w44,w81],[w198,w5,w72,w3,w14,w38,w81],[w43,w5,w72,w3,w14,w38,w81],[w5,w72,w3,w14,w38,w81,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 480 [8867247990422334220,3141128984498291633,1635206444602367472,1100765402832520881,4805623488900372411,7850976599715610670,3151511488074630719,13603998696400300907,7634366419956720763,5184408017218096903,17996697750412700912,7763198314675923958,1346883858715070652,2638846605810976689,3099245938632364335,18144938156093276348,8336381829501268005,8159269578426747963,8302535136079737777,9941430402571268223,14922147364494032079,17489872895982802813,3890475451494677538,17415896679585543551,14415038077081427004,9492612178520015792,10812563819025105843,3135262801319890443,9549035252744759800,14486823306948292788,9490072959626019760,10990893500141029511,2070559731933222923,1012109470793956284,5041984258374679740,14101809199995095944,9816504868889867184,10892847695509531435,8192530526217593311,3978798859738884907,9419294200492727799,1021047947198062379,16999785358899935359,4254840672038683986,7392978484080032555,1302579584926682770,16801691245384575744,10419359449624649472,18003689575241760832,47932565330409]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w148,w5,w72,w3,w14,w38,w81],[w5,w72,w3,w80,w14,w38,w81],[w5,w72,w3,w80,w14,w81],[w5,w72,w3,w80,w38,w81],[w5,w72,w3,w80,w81],[w132,w5,w72,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 430 [2394573026549775116,6848779743842089745,3368329594703153269,2767904145279156309,2160532359950697209,2159319749099698678,13912095454227652743,5094775447501194928,4092431417741306764,63388027280723123,429052866938547057,17327896744418734775,5737447269112780573,1635117903302901774,5278464258045012782,1377839666395638574,3130301006090605406,405093405358731439,1941218496528118814,8193934759257194976,13216788062418964763,14319327417990867830,2142049975090761841,3569062896846287819,1257093570113909624,9789556443829893083,16125684363464510111,2157980097114802033,12790750157675682568,2078764029990078576,7749686724224729521,2265428605900647308,1158405668702459673,2890738189166861553,8205337647820014047,7502427978846826504,9705472353579793279,3135010889383772940,12761961134655048648,1477645464218386705,17784504925543433016,8531795837159660,2056]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w132,w5,w72,w3,w14,w81],[w41,w5,w72,w3,w38,w81],[w5,w72,w3,w38,w81,w202],[w118,w5,w72,w3,w38,w81],[w5,w72,w3,w14,w38,w81,w127],[w5,w72,w3,w14,w81,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 360 [9419300066363672248,9225831986340987359,4748679537000296704,3320424090100162622,136266900906590480,15505413588251870948,3319629130154378315,3321987330713595499,3136998006589569080,16279139025781031648,11051292406100387506,2203017440707690129,9193165814392287972,10584857831766498973,2164484969916915785,10705866413661095039,7721930296223198059,2387445836103243445,13078187861408264481,13740991227376431280,9277917831739736110,2537835026031721228,4049725323082850194,1665760707160174611,9358339475165191583,17872980077953157249,7348055538003085597,16941520033687568873,2026219474017131557,9192460993524014216,2158033614598708882,9408546350437472709,2206059651504086520,10439493852580916992,26105]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w217,w5,w72,w3,w14,w38,w81],[w217,w5,w72,w3,w14,w81],[w5,w311,w3,w14,w38,w81],[w5,w3,w290,w14,w38,w81],[w291,w5,w3,w14,w318,w38,w81],[w291,w31,w5,w3,w14,w38,w81],[w291,w5,w3,w80,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 371 [7183453358235781900,795777087389262049,16960197247205901424,2995639136775308011,14916178298945614603,16802375003710098299,17028310218878351744,51522522359139109,13747631458418982663,17032264552945150814,16797906606085455365,2016235488613969414,3206030750054554491,2158041918374568419,16695941391981425513,2177369332691385905,2016255952585372134,4547258009362627355,12146735392085122619,16400172477921811323,14642270271296446049,1217685274517257827,3537498027699954147,1306354580729770289,1890126118486020289,4292457502101871118,10511299424181359409,8893320239745932796,12739167194879752827,10787024608164889523,1880900268031843741,11360851069255940765,1384735798178460387,1864966211377026531,2158827198917751217,7967395098824915705,297286066299678]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w224,w5,w30,w3,w14,w38,w81],[w224,w31,w5,w3,w14,w38,w81],[w224,w5,w141,w3,w14,w38,w81],[w224,w43,w5,w3,w14,w38,w81],[w224,w5,w3,w80,w14,w38,w81],[w224,w5,w3,w80,w14,w81],[w224,w132,w5,w3,w14,w81],[w31,w5,w0,w30,w3,w38,w81],[w5,w0,w266,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 466 [10561989216235645803,12737218514547376763,21243144666419203,17339385291772858443,13235863330594349162,5330580470983571,13551626202267783586,1999603388592392304,13333913513160466448,9814200591717055347,12948069590213540620,13147029716667500744,8684711718651688564,13419478639914674022,3508505369659513747,1695618708238272566,10127271089796544497,12803987136846526646,10644041737082440609,807097841993412619,626031388138343560,17851259699926034880,338078416847768093,1989533311152166064,2355957722477468757,4030756900444446898,11266253216885563409,16145848926687222213,12612218734990450548,9299371783910981910,12804232170256434787,7054888889292295072,13837310406469118056,16145771905570643025,13494133879576662035,12882178195142196154,13564177770345574631,11826358594901322564,14966238656910540076,14831989335916922805,12950016876644971442,13203810129951569852,16103547748871106791,5425565947700050849,6603886453701180283,374202]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w345,w5,w0,w3,w14,w38,w81],[w5,w0,w3,w14,w38,w81,w156],[w225,w5,w0,w3,w14,w38,w81],[w5,w0,w30,w3,w318,w38,w81],[w5,w0,w30,w14,w38,w81,w74],[w148,w5,w0,w30,w14,w38,w81],[w5,w0,w30,w3,w80,w14,w38,w81],[w5,w0,w30,w3,w80,w14,w81],[w5,w0,w30,w3,w80,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 452 [1066046049981586683,3117822739360725851,5430034562959506299,3110768721457294155,6582902746087381804,13094826675885946298,12682732854098699698,8889027442876676959,12948609450900070402,13004991307308643260,3317376020594576196,6557253280670724171,13814164927959545267,16831097114702775,2442366849895608443,8897720925450042112,1635053650588531200,1709029491028463979,8882226157224597425,557237419287191028,16505140972525320768,3183898850570032417,17346496532818042882,1010134203115493917,17340056897140422719,4950664524344647850,6134435988764901451,12684986494070796800,10349354440166374151,14236124073008176641,4015551555582040228,16089024687269854131,1950457858892236977,4924983010931710827,1736192574785582187,1463194072669819569,13092856212679162612,12890616178555347010,14636119050476101634,13083202853433000160,16882987466795103430,11650208732885871216,16369252080851538222,11664089060693748656,13473395689952099246,2158432051990768555,11727900825916399372,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w5,w0,w30,w3,w80,w81],[w132,w5,w0,w30,w3,w14,w81],[w41,w5,w0,w30,w3,w38,w81],[w5,w0,w30,w3,w14,w81,w127],[w217,w5,w0,w30,w3,w14,w38,w81],[w217,w5,w0,w30,w3,w14,w81],[w5,w346,w3,w14,w38,w81],[w5,w0,w141,w3,w14,w318,w38,w81],[w198,w5,w0,w3,w14,w318,w38,w81],[w5,w0,w3,w14,w226,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 429 [7715045553321503595,11652697562212708252,344161187164531563,11633556027982087861,17645014369153757454,4713847119595781149,12694304073268247054,13969932535471971058,12817010355175808933,13970021037149097893,12905816926774369784,1634823910281361970,12773452208634794347,4900272716744497314,3332666687313806379,12784387811952605995,1346886535843262742,2184423803579531681,2966088884115168946,741697561468732073,735112260145426911,13970063654950840846,13149310342713183755,16094514162001664613,6565107344024249025,13108608407990986166,3067675473692721246,1010125750621303776,18091517559186654239,16149463228934960593,12746536375610886929,8206703129336557852,16159054284413713595,17378295211059179731,2161096562006871069,18166941983367213292,13238538622361934605,4904819214420614651,4691095408330104059,14644398792125387847,3792050373015220961,13478462226712736699,2098097276319958756,33009781394176]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w5,w0,w3,w14,w226,w81],[w347,w5,w0,w3,w14,w81],[w5,w0,w3,w14,w318,w38,w127],[w5,w322,w3,w14,w38,w81],[w5,w0,w3,w14,w348,w81],[w5,w0,w3,w14,w349,w38,w81],[w5,w0,w3,w14,w349,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 317 [4486120359798183601,1449626156476145259,1356110283074237684,13092496534299480110,4647224298959609339,2163084476816678656,9347236626788404195,9358548478356285467,136374757278097034,166649344388359198,12817431499658399890,12758138342265119493,2191948034342893023,2167270588134372324,3320018317444271284,8875323130528326672,7946269350200205355,12891584177302800896,9779599584291340769,2181996116448633886,208131242973856227,13100888032690662195,2067508572499391951,1899162368675787211,6591910287802333953,339089429051520996,3321036848651870299,12762640484386741867,1165898070020595223,16437581976484426212,48275463]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w5,w0,w3,w14,w38,w350],[w323,w31,w5,w0,w3,w38,w81],[w323,w5,w0,w3,w80,w38,w81],[w323,w5,w0,w3,w80,w81],[w31,w5,w36,w3,w14,w38,w81],[w5,w36,w3,w14,w38,w81],[w269,w5,w0,w3,w14,w38,w81],[w31,w5,w0,w3,w14,w38,w214,w81],[w31,w5,w0,w3,w215,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 376 [4486120359798183601,4486114622534852203,3133166414708449761,2162572788339059579,2157556560474127171,4952574480574035037,1707170685011081915,12746328283553661345,9015631016174174641,1635206079545881412,3321635481189476017,4808203568759706026,13034576249825861108,12629339230423633105,1289156375491769423,1288133307855712619,13407266787702038042,13898333978594651042,13524622703038018495,15122849761555512242,13941784536941276094,18239009642610407355,1017245831622539183,16081824244100435499,16411033151758119905,12759749671550787523,3725532232695395260,1025499230659392315,13487079992726327595,16101052692860101087,2422406604350494689,16078341180524207601,12893275733628943585,12748771025868932559,13095256814448260027,13524575625336978356,15182402566963377339,3110706126853486000,17504286529472387931,12894332584642420509,15933164127963258357,9002931290407023547,16121685601965575841,13065187767793612273,644541867915075350,651743]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w5,w0,w3,w215,w14,w38,w81],[w31,w5,w0,w3,w14,w38,w81,w134],[w31,w5,w0,w3,w14,w38,w134],[w5,w0,w3,w14,w38,w81,w134],[w5,w0,w3,w14,w38,w134],[w310,w5,w0,w3,w14,w38,w81],[w31,w5,w0,w3,w216,w14,w38],[w31,w5,w0,w141,w3,w14,w38,w81],[w198,w31,w5,w0,w3,w14,w38,w81],[w31,w5,w0,w14,w38,w81,w74],[w148,w31,w5,w0,w3,w14,w38,w81],[w148,w31,w5,w0,w14,w38,w81],[w31,w5,w0,w3,w80,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 497 [14968470772889148173,12355009532273214901,4277078015722863530,15806328317024918475,12618518514670777399,13527406954912936415,6620042949484829515,2161430812796078939,16073397603328516095,13478941491107049986,13509375650088047792,12988431845699027679,2502694832985615863,5700989448392542527,940501012181016507,11309305295239091189,3471694820772883243,152659106436419115,13543959834167104782,4540202171898654754,3311197627147288617,12718215906720430960,16070163207842712388,49590147714320642,3401050442765284187,962562592418518307,17668454024774431477,13486380047232333106,10662622999703838498,194380404003869682,13619694220597918640,18303437831989489675,77369339777445933,1359808992074928863,1359912462472785396,13816961255085964087,13474835212819942179,2185141971544390576,11322054406753202178,13069077646962192864,843069282492520750,4468167139078923963,16187028579967225602,13847992417948399489,10461282952742301910,1710736597161533372,8866863100464970696,6781843499438668732,12734855586814603451,5765203822145455284,16153198965315207355,1359817788168096689,13588621317363142156,13239389364543816415,6128189915592141579,555879952472465186,206967392095564255,730111050796190467,13437390793456093758,1006186043654124341,10511138059023413732,12614321834052942782,13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w31,w5,w0,w3,w80,w14,w81],[w132,w31,w5,w0,w3,w14,w38,w81],[w132,w31,w5,w0,w3,w14,w81],[w31,w5,w0,w3,w38,w81,w202],[w118,w31,w5,w0,w3,w38,w81],[w31,w5,w0,w3,w14,w38,w81,w127],[w31,w5,w0,w3,w14,w38,w127],[w31,w5,w0,w3,w14,w81,w127],[w217,w31,w5,w0,w3,w14,w38,w81],[w217,w31,w5,w0,w3,w14,w81],[w351,w31,w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 461 [1348854550150998811,12903426415684739551,17306753010792088245,1005546339365728736,17587157836296307940,4806223569229005913,16070007712841138190,1926186107423163682,3654919447755546555,5506495050456964595,8227499609254663887,5597835995701682867,12747457554736159488,193728126078017298,4690131135575954143,5061836054958393012,16999685616725831700,16081022409073830673,12982553136365617137,1269189547511606038,8875192202827874576,4900112304959532532,1365158824103660352,17451095287532649216,17428724666283990557,5405448610810703346,16185130813575877995,16083268092299435921,13263909662898827522,11679511422998625204,18024214584539193773,11060483046094459437,11465585086883864583,2512742762085015387,6012551438258069422,12817431499601980748,2513535320724518238,5777542936422900191,3665731407208001008,3026456217345979184,1011799316237508354,12839184060319133851,16097473360907072224,12913429381243123024,18001658422276140533,11323629898269708845,2516199284842618624,67023970718576873,9540784521675807,296989095962487999,12912628423812205390,10586649819686652676,2442458649047203881,920066]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w0,w141,w3,w73,w14,w38,w81],[w162,w5,w141,w3,w14,w38,w81],[w162,w5,w3,w14,w38,w81],[w5,w0,w141,w3,w14,w245,w38,w81],[w84,w5,w0,w141,w3,w14,w38,w81],[w84,w5,w0,w3,w14,w38,w81],[w43,w5,w0,w141,w3,w14,w81],[w5,w0,w141,w3,w14,w38,w81,w140],[w5,w0,w141,w3,w14,w38,w140],[w5,w0,w3,w14,w38,w81,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 478 [13237122195370220603,4840792097444835779,1978155222502419500,3312315281056725806,17850211328071531363,17921995243899548461,3665783978058289965,13094809265016526778,4375389642744247249,13237134592218185075,13295415359290458051,13239512939996851703,13705262714144141493,8901500947875805111,13284396955564262111,12949489072543348179,3310959035003143055,16072849865557162772,13295439462749418050,1359941729095496419,16083530681111054265,16094470149514966082,16072040249747342914,16107136211649165378,16117407473898404418,3665669244840228146,883513672112768891,17562710829574609755,1093249866959648525,3310910675760655856,18157107378133327828,3314567711958425436,13599938556632709893,16090150595841967155,16074804974012614434,14371231606239441490,3414558385760043258,69749687446910903,3133233455306903466,5971567694574706475,17705658802900956597,17965667777572205869,12915394900525753645,940438390311727803,13236256186546531355,12747355009376760503,16103512700737540786,8915855658829347666,15217083392092987275,5433512364722325309,13525254863301989087,3209708137209525208,8903888836047855483,12959406423883328733,7194354698158288375,17851216550605255638,13144972531653661741,11940965855425619892,12731879215728909219,18112628228571398648,1036022948207229788,12949792822492460555,14644550598850818236,3926001077944921590,7124525312250262347,3311331197055282673,3311944951789413413,13142312286268646998,31588]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w5,w0,w3,w14,w38,w140],[w352,w5,w0,w3,w14,w38,w81],[w161,w5,w0,w141,w3,w14,w38],[w5,w0,w141,w3,w14,w44,w81],[w5,w0,w141,w3,w14,w38,w81,w74],[w5,w0,w141,w14,w38,w81,w74],[w148,w5,w0,w141,w14,w38,w81],[w5,w0,w141,w3,w80,w14,w81],[w132,w5,w0,w141,w3,w14,w81],[w5,w0,w141,w3,w14,w38,w81,w202],[w118,w5,w0,w141,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 505 [795878253243894667,13238527679823555723,7545533976856531192,13238246204741564598,824367430572749776,10444048794254358799,13745513257277730295,17705468686550248951,17705461386781115693,3311758034818471469,7124648628519624630,3311751437746922942,13308389544957359862,12950013784150491071,13149111430991558243,12731879215729282919,13236895191605424840,13128853183109226085,17850226789171376312,3209813003212657453,11471476920434080011,16068978840859773819,9346758661003263554,16264856567207921691,12747574513726862002,17544664581495337858,8915832544142497581,1023006368320611195,17954756513017755830,13786327180440712237,831964416033142372,1007173402362579851,3976107537728441235,3405897728136252939,13002700327017144498,5434634543876939248,8277447113704297183,7454265964162315877,3796736485537592886,13309961517813510987,12253722533755402416,4818705426556915339,12993693594800929733,17764217784243014503,1949493153373787949,13420972474369813275,13452735260940219825,12133873829515713413,3706723865669776826,12988633919625911131,16094464646342585845,13474870534012268642,3313149272889941851,13199476232987795287,16129411123789984479,3916781179903032946,8133397236731197467,8371622360054423996,16088163223495047336,6919334850388952866,3178287807048054966,5971571291277503993,8277409936461671927,589405796074728959,6557895125265576795,3312832842442864819,2751127982210121620,254184594267979]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w5,w0,w141,w3,w14,w81,w127],[w217,w5,w0,w141,w3,w14,w81],[w5,w256,w3,w14,w38,w81],[w5,w0,w3,w80,w14,w44,w81],[w5,w0,w3,w166,w14,w38,w81],[w5,w0,w3,w166,w38,w81],[w47,w5,w0,w3,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 382 [6980475787958925339,9909258049274625727,9843171868082567817,7659379615806922294,17772229650595209951,589403863403362093,13135643742555352566,3703567184573479780,6596624512153488155,13310598399376535775,12983303440146600122,17295426990118472617,7374131975982654765,9870633622341969483,10139887966797655579,3351772267892230926,16581756516864014470,3328694616974352177,3124965462832689974,13420972294117176091,9988750342367420034,13150854179267146510,9430271768531220407,13143336458519764788,3487548917640453938,14965953835900082998,17488569948781793205,10138643691677528997,16374683415117347019,12879084078656865920,5422583833273709243,7125622726947720038,12891584177303335710,2189227583922370273,4049273211566876840,4301706970364241982,13969939433545429727,18321547281106869812,3594350687582009354,2198850763399225374,4273995899776]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w5,w0,w3,w135,w14,w38,w81],[w198,w43,w5,w0,w3,w14,w81],[w198,w5,w0,w3,w80,w14,w81],[w5,w263,w3,w14,w38,w81],[w5,w0,w316,w3,w14,w38,w81],[w5,w0,w3,w14,w38,w81,w212],[w5,w0,w3,w14,w38,w212],[w329,w5,w0,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 469 [13100889744802428955,10140078348072841697,8644236777071674079,8897784329290658696,4675655683011719859,13144743833487204171,7149009086387713204,4043724153631521587,3151169244731978619,3106226019723437755,8915834797960968120,9287408569470268262,2512801063064253875,2169477297230329393,14424450062756776239,12374684574597233144,16638599361532392250,14115336435645002673,9492659905224696767,13275477202836896952,16406774929224878988,13483361375597867696,17703855338310056715,3310902970635790637,9552943000763173689,18112628105442798605,12948609493480713052,12308868556660716476,13527604038207515918,13414898770410948530,16094505663337315252,13432317918154241426,10044373730147741880,13428884565685483702,6967603033637527024,4308550436012821421,12919537309156422586,9884823622383755060,10583228659137064438,13526081708455409258,10019114337554847928,3137616459191766187,10064291223126649739,804749537228929707,13486886294035064331,13527237385822911275,5432945038158313061,13308389562137228891,12951139684057333695,12014314846214141539,13126738418456005515,13487824246049651640,7072453125558]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w43,w5,w0,w14,w38,w81,w74],[w148,w43,w5,w0,w14,w38,w81],[w43,w5,w0,w3,w80,w14,w81],[w132,w43,w5,w0,w3,w14,w81],[w118,w43,w5,w0,w3,w14,w38,w81],[w43,w5,w0,w3,w14,w81,w127],[w43,w5,w0,w3,w14,w127],[w217,w43,w5,w0,w3,w14,w81],[w302,w0,w3,w14,w38,w81,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 458 [10583190547316050827,13021801305192184753,12734122253742289716,804943166429116592,3101778438800860683,4302745872068127590,3906785504853210723,18017671415099602619,5425547048193236765,13136027092687457163,3310961611190443512,13452734128556521177,16130587102209749429,6591878172150805138,12707238344056169486,14821821755076193781,1977838580315894202,3160220561219194411,6591963065534821047,3736067878500078303,6582866473009733467,9359354322936323883,12891587035572942771,16585353025958394498,9417785176793553664,6595251224636196907,3311323431711203219,3310911534012255113,10282194856862474010,17765854029155992,13021853716404915050,13135904484523881380,16723868694965608881,12435247169108412515,3039359883862849190,2198286253713665526,13274986647740854499,16725865309586070401,5432667703635222069,1036028622653405110,13312272039263921787,16072039813316918968,5433924934310245522,800316263085504091,824363977743735691,3164673798994522598,15635288512090860331,3521686863468018619,12902236036162326011,16121739033213385531,13527466576373267248,6608238790704872427,5827458004056858444,842956788855387331]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w5,w254,w3,w14,w38,w81,w74],[w5,w254,w3,w14,w38,w81],[w148,w5,w0,w3,w14,w38,w74],[w5,w0,w3,w80,w14,w38,w81,w74],[w5,w0,w3,w80,w14,w81,w74],[w132,w5,w0,w3,w14,w81,w74],[w118,w5,w0,w3,w14,w38,w74],[w5,w0,w3,w171,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 419 [15831739147710303723,13818098963519287984,16097601382547438515,8277540436897075248,13342805662757395380,3312795746486133426,4304193004680747386,6718239500981198331,11291343806713835067,12950279807940938510,3111586817815821107,17806841159850900258,16801420438705773101,5408426997199810035,16990756806394084171,13525069133145280729,11220323934177819547,3110662756269538171,18007918751255979520,15716991462105139757,11736146807384195003,17792083837089854653,6572352793279265325,28444297331351123,11821371456579089691,151765525070410418,16080983041438347743,12876550955763665314,6980626830368825090,6557323718127463920,16080997496467184427,16153957422556268210,12818761193299505248,3121475145683699024,795971594554732767,12262724201095367424,4890956603308343480,5408268658923450432,308417078377898059,13342846304923262644,17296403576290628594,4912020141961340717,18112628189806089824,12876831657341758300,2013672856016370867,6560543648046691328,18027329088352115507,1011254787695882975]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w5,w0,w3,w14,w38,w74,w127],[w5,w0,w3,w14,w74,w127],[w5,w0,w3,w14,w303,w38,w81,w74],[w5,w0,w3,w14,w303,w38,w81],[w148,w5,w0,w3,w213,w14,w38,w81],[w5,w0,w3,w213,w14,w38,w81],[w5,w0,w3,w14,w353,w38,w81],[w148,w5,w0,w3,w80,w14,w38,w81],[w148,w5,w0,w3,w80,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 444 [7977212945758730731,14465202126608840886,11053591182135896724,12205856400948503263,7666946454940488415,12889134684381680351,10028936240519050857,16097742131879292400,5419588125534337970,10823901492886560587,17640233508163942891,16135118792889693453,8434677752745953104,13145642973965118284,3310965867099564440,17991892260922714490,7407064564145832237,16069013897375067642,554751311743942322,12653820029632037599,2030552828270393534,3800847731397451959,831771250952745695,13428884565689862923,6574071332592094064,13503114718304717627,13167229760057504859,2190074014348567988,14684403655096615547,3311473948502983867,26172074626245948,14042007906978869883,45599315328807860,12716760929816327243,3670470177569747765,720677292780571392,12360985746453793550,8122163546369514747,4277078014380686091,7472398896449588171,7328683134742209627,8902040478291375722,12913426130399576799,13143599243259972437,10583326280883576311,11652309454283353597,3311746624042569970,290746770542223244,16069095404196769860,3310395061755186848,14041975184783508140,3102418907177954811,1063657712209823232,62]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w148,w132,w5,w0,w3,w14,w81],[w148,w5,w0,w3,w14,w38,w202],[w170,w5,w3,w80,w14,w38,w81],[w170,w5,w3,w14,w38,w81],[w5,w0,w3,w80,w14,w129,w38,w81],[w5,w0,w3,w14,w129,w38,w81],[w94,w5,w0,w3,w80,w14,w38,w81],[w94,w5,w0,w3,w14,w38,w81],[w5,w0,w3,w80,w14,w38,w81,w66],[w5,w0,w3,w80,w14,w38,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 498 [13303837925807175267,16574003385016039552,12683632650541204994,10511449144301763232,3310211894115349689,12911547465118803548,10416994292325782942,13474818013403294464,432428349738724848,4445959703967177499,13819255166368166673,13387708312477482947,6610172844120062410,9430356806388789727,16071958972554817011,17883000238813589970,2725486247088831789,1025689571611300575,1385727941210422267,9020131589119068952,4289694291938008635,13296241363630799918,13644512401522815157,11325973667870072712,13534125574031486450,17846388162554572272,2159581056642244485,13093581162821671929,3311340701444025847,15832509072697144573,14967097341917704880,2440875616272501685,12879857187647372217,13527885003764773810,11664188870948980220,6570395593593764790,4846923489207808735,3768300001676897211,11867515943645823931,4303376627988095711,12086603288111493956,17645911873463629754,13240501290690829869,13237131248494490547,5423595312302474295,2950933923195445983,4399589318612160044,17851076890110835835,18343969814411469101,831858054163130920,6557373941163348703,3791518483273966768,15804049461068312048,13220516498014647757,13668624661111069368,12887936255512772016,2158830482905443829,16093663801816243980,16095947729270062466,7557848371120008162,209080677211]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w5,w0,w3,w14,w38,w81,w66],[w5,w0,w3,w14,w38,w66],[w230,w5,w0,w3,w14,w38,w81],[w231,w5,w0,w3,w80,w14,w38],[w132,w5,w0,w3,w80,w14,w81],[w132,w5,w0,w3,w80,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 409 [389086416062165477,799940681292296277,50636955753050123,12735251414804582411,8277558098121323452,16130255528376792683,3882309018894141378,7990193906006668107,12703317821325454832,13607579363125276740,10041538066693928272,15444447264805801421,827173229177648492,36556112131465399,13246817672462404464,17296269940444149536,9430375385366524205,16071708753711521638,3310975716185469170,22287057753561919,7418237118268699359,13812622580896685899,14630853767882401221,8915926025259145998,363417557440073222,504597459740459147,6586051560822694064,224625645926245088,12706320715619624195,52085586838048776,17090586300263739399,7327387508733764319,1959544152909702582,17500762423527964899,3322398801837174839,17575489132521865652,5737384202783894829,17602930071436821636,16163188099662082266,3330515491988127810,13262597545563583199,9252088951406599041,6595009848044117642,16095872079147029215,6319330]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w5,w0,w3,w80,w38,w81,w202],[w118,w5,w0,w3,w80,w38,w81],[w5,w0,w3,w80,w14,w81,w127],[w217,w5,w0,w3,w80,w14,w81],[w170,w5,w3,w80,w14,w81],[w5,w0,w266,w3,w80,w14,w81],[w5,w0,w3,w80,w14,w129,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 502 [13143402288751489387,16077308195010986422,78358764669760722,7410442232264935233,5406820801323092523,4746969026903688779,31718718753162014,3675782043871169290,13744617411554227264,6714288566948550246,16068864249790386911,17757256683662209250,5407102276303329837,2011851310272471136,12912295127943945195,3312066433504610465,4035480456403126717,11813469188253526078,3113024379278798320,1072664899116550963,16185706094658892976,16596017631308407616,7329145561026158768,4674819152723357920,16936660875999404132,795852941777657525,836775487531094201,16347853539494715504,411150485477520823,12806478141770949343,15816007195851082426,13191381369975730911,2931699265021094877,6601339843200723868,8149616329709451164,16094503644015173532,2160513255643938290,17447558465967821116,17497292877038820141,18443048790465133869,16073946320554623037,16130674588515246595,1005915364291951792,12355532511845751716,279042698440629163,1070581120444902020,17677436740134565303,279029928965465389,8087890653633426870,13559760903153015643,13331745063835122267,16918620684148405685,17489637535522719217,3128641761827334157,16081081313497164571,17500722645450276641,3130761170728725373,17897044026407519199,12877765917331393053,6569392156089430709,16080991917521952603,4467293615449570563,5484806770496102145,3099061342808749108,201695]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w94,w5,w0,w3,w80,w14,w81],[w269,w5,w0,w3,w80,w14,w81],[w5,w0,w3,w80,w14,w81,w66],[w5,w0,w3,w80,w14,w66],[w5,w0,w3,w14,w81,w66],[w5,w0,w3,w14,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 420 [9984127955098118939,5351184739331693425,14042013897441029620,13898016266956811273,13111993862366870192,16072236539453759399,1006334742983835378,3124260219895471884,18064465480455772971,1432050339023580189,10465793873315708406,13552421656029959135,6593698344864168625,12746790813973077979,16132243465652743666,13460620126453088019,6565733078511497450,12876555683597376347,13048018128084884349,16094505366606180578,16081047341162688547,1012412913616310819,2455339160409583701,12683227262685864459,2868829110289690656,9849146151718257152,17803819906131035103,4264328338297782845,3310906742229811935,5926156958825851804,514499975191590368,15552431103727059008,6173127449785357612,14829638672862006699,8249105414928422656,17802210210172360114,12858471631802761111,17311270735759556085,2584885321782399967,2157233850285759985,2584927913734496205,13703885372652666361,4463313861402747615,4466765847754305730,923326014772105442,863549965577028958,2729295851978498226,4463666129788864464,3310228386871249906,16074259596887130348,17356936598981046835,15552427930718392893,14771823052963827031,2869494233567666677,9018405526628399058,3310159684209988221,3737797741295951698,3737715234626026998,9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w230,w5,w0,w3,w80,w14,w81],[w230,w5,w0,w3,w14,w81],[w231,w5,w0,w3,w80,w14],[w5,w0,w3,w80,w81,w202],[w118,w5,w0,w3,w80,w81],[w5,w354,w3,w14,w38,w81],[w5,w0,w355,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 361 [7717856549526657819,13094835900036683810,411523016027927986,2481491103696676221,147229271120732683,10465785077221236231,16070444385321475931,1034759048687125795,16094689956345880754,16068950068290764339,360821396093076771,12829513931466916063,15551386776062926880,16070257327082913287,2355957790124408899,4464671281738948619,775145826574130961,16623597024636372526,8003711058012544517,1445706135295188506,3143580653322518004,2611511768676766687,5062292693714993636,77545410655880196,13164272413917089566,6248017885217756502,1304758708342273387,1009089098217038114,13924551790070611441,1010816083092972511,2169478259425382328,4749111236059083748,9800651093115462859,3955343830275731940,6700098522365243438,14667295688090737915,3739122606910454968,3747051258381355806,3158852]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w356,w5,w0,w3,w14,w38,w81],[w5,w0,w3,w357,w14,w38,w81],[w5,w0,w133,w3,w14,w38,w81],[w132,w5,w0,w3,w357,w14,w81],[w132,w5,w0,w133,w3,w14,w81],[w5,w0,w3,w14,w81,w304],[w182,w5,w0,w3,w14,w81],[w5,w358,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 402 [13478934523959598331,723870841237816248,13494060035230446768,3765012811437257800,13100892708323143694,13513256407414191567,16395402596681567035,7358384518512981632,5419030209825031211,1982062539729226598,18094332302516353928,13238554909901331292,12913653261235895475,5419995170718413895,8884277592253658747,17500819355958911711,16364733174413188919,12926090878622229377,9811983690187152257,12876695718050302507,1022429277213341282,3312383091052557099,11651296578263266959,18027492330956419295,3929575521560052797,4890744299230020771,12805537089464567397,1968548789643412817,9275177660519448069,7386150229382791179,18318919380469049448,12891584177299992577,425593363069010401,16118785520680517128,16437693737656721333,2167270588215232179,2069627787094674612,2163338080376066094,8856357046244]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w5,w0,w3,w306,w14,w38,w81],[w5,w0,w359,w3,w14,w38,w81],[w5,w0,w3,w14,w38,w360],[w41,w5,w0,w3,w14,w127],[w5,w159,w3,w14,w38,w81],[w5,w0,w279,w3,w14,w38,w81],[w221,w5,w0,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 362 [13100890736815419755,13478742000972088783,9358270891314760507,6565768544294409291,13525213152676610235,7223193947596959748,14967097296132598528,12811398964792702645,1879198514642275100,5404402407922417216,12758146081567243076,7718679270459009814,1289177512716299110,16437581970897232990,137392794116599813,13272141297132781040,16148502957747870593,6787452533815647793,7736374580494065585,1418948969588057118,1374461875099318558,13227685576774160793,1458593726280675504,7723276728751002340,1460802033932113585,4718588358703135611,13005004064755292692,8867100239123034935,12745367549972030464,1995354880410502607,6571802185027347515,12784394431448005451,5512932889608864022,17346458682074963220,4463212632310348845,148]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w5,w0,w3,w14,w38,w202,w127],[w5,w0,w3,w14,w202,w127],[w5,w0,w3,w14,w259,w38,w81],[w5,w0,w3,w14,w259,w81],[w361,w5,w0,w3,w14,w81],[w118,w5,w0,w3,w14,w38,w127],[w5,w0,w145,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 386 [7975884496033110507,5399974626517379926,3310214545516987625,16069030071226261410,11470094334368282691,16154517442342990304,217155059577466929,12708795220189617849,10765550954618085134,3316312903645655102,4465675131343807199,4890627781745665716,7723119064857398796,6700024235620898481,5134410800226327803,16270163341315525396,6610012923249104482,13021001959584586598,1360192963963026693,5094730524146446699,1288062939114553567,16498970169018553039,16433685743502564882,4746895043098490289,3594009971439632510,1981833438943241406,2162823064024154552,2181996116449552552,729178866897011168,63901740164453087,2203842088669496846,4927184706910957046,6700098522365342896,3178236195616021627,9780890092402609336,4464271965670291644,7472795022816654324,17760924856409811215,4890692535152188205,3552106]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w131,w5,w0,w3,w14,w38,w81],[w5,w0,w3,w71,w14,w38,w81],[w217,w5,w0,w3,w14,w127],[w5,w0,w145,w3,w14,w81,w127],[w131,w5,w0,w3,w14,w81,w127],[w5,w0,w3,w71,w14,w81,w127],[w5,w0,w3,w71,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 451 [13478934523959598331,16479571211424314296,1966778528570227632,13311263028167606712,6981630033837045890,12926231113599970230,1971727113656998785,14666149977536856496,17333426635744971960,13236229105531750685,16083225279860553659,12917453138770654114,428650428847830196,230774494909366397,7416006806856787507,16797193752854356448,12682627696269835954,10835430469884150257,13106550435320861534,17730102305850137473,10995622169541286891,9408546882790350760,11867640185328100200,7654513303880084982,12987811839355957983,12804224893263887862,229106588815628430,5470455891483126272,1960404736007478074,7642107639229439882,16098592834808820447,13742876890651571283,3682537236298055345,16092836981399652891,16393118610958620243,721470919041481347,4463968090971878111,16347794328699745093,14140722300767744014,9823787965762167552,1968553641076988955,11468100161351195397,618468634098041475,16176938659848773378,6043748502751928192,17573252582780255740,3737706276690393901,165707016]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w352,w217,w5,w0,w3,w14,w81],[w329,w217,w5,w0,w3,w14,w81],[w230,w217,w5,w0,w3,w14,w81],[w5,w0,w3,w307,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 671) (nx := stop_x_6) (decHints stop_P 190 [10055145954886989403,13092220350419954571,6043549617522818544,13140164942954980799,10019114487837822565,13742271806804376235,16999834649889732789,449780200954727179,16097467485606927206,6561288044258683538,12734137605460177126,6969051570091634872,13067388792078249990,16072039813316918974,7196571018087215715,5829452195686625380,7327609528892043494,801166182836995675,2163698904959322885,828103668368717285,2191529252227170079,5360972752608]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16))))) ++ ((((stop_d_7_17 ++ stop_d_7_18) ++ (stop_d_7_19 ++ stop_d_7_20)) ++ ((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ (stop_d_7_24 ++ stop_d_7_25)))) ++ (((stop_d_7_26 ++ stop_d_7_27) ++ (stop_d_7_28 ++ stop_d_7_29)) ++ ((stop_d_7_30 ++ stop_d_7_31) ++ (stop_d_7_32 ++ (stop_d_7_33 ++ stop_d_7_34))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_17 stop_l_7_18) (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 (LevelN_append stop_l_7_24 stop_l_7_25)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_26 stop_l_7_27) (LevelN_append stop_l_7_28 stop_l_7_29)) (LevelN_append (LevelN_append stop_l_7_30 stop_l_7_31) (LevelN_append stop_l_7_32 (LevelN_append stop_l_7_33 stop_l_7_34))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 277 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w28,w0,w3,w14,w38,w81],[w5,w6,w3,w14,w38,w81],[w5,w72,w3,w14,w38,w81],[w291,w5,w3,w14,w38,w81],[w224,w5,w3,w14,w38,w81],[w5,w0,w30,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 277) (nx := stop_x_7) (decHints stop_P 400 [12818873324446432780,3318116020507754735,2246747355722335519,1130682847999357126,17317180864776352758,289358437220233200,13871925091739574020,5834379024910045104,11743469434043063820,11762058880710553403,10529199569737028089,12086587706507245599,17579536827012330271,3434580688183148411,2281525247494169085,18090109834670056700,17789443236725197836,17382514877416737873,1806852958135962427,17646776334207931889,18388013657416332497,8428790126219239171,7563882720918958191,17984209258703042292,908125509755318301,16395621504425790715,906127568720845810,8045328503506014062,10512382241343610422,16199360763635407206,6815159197557039024,16196667667393727379,10333114593466944501,17729193444371457210,508333597592432656,508336964732358879,6664196512151239531,4715514462582025067,5777110260537947828,13596810342577975403,12788951680734139314,508327611180612370,17439923410771550652,17852220815690318219,5407625969927400372,8017727626707439403,13236844239577091655,17938093466551528194,17637497196147637695,10528847070041768477,2687103391]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w5,w0,w3,w14,w318,w38,w81],[w323,w5,w0,w3,w14,w38,w81],[w31,w5,w0,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 277) (nx := stop_x_7) (decHints stop_P 314 [5639041864405030577,14149271765352690939,4747155682652972725,14648080114031337281,16243342433122562276,2158628565345583362,784785270863018962,2179797057556836580,4615702194632728051,14145723064519688267,12818647496005535173,16088149731859713212,13182568989987848304,12818402257666785487,2191896318646621364,2168396488041214948,17502131842061308900,4908363631881073862,12889478085004950895,13814428793537879990,18436806463406805947,17599833209051233068,4302053644678399757,11478818587081044943,17294662270673946612,5827655080644135703,15473161879870157076,13695282935216600752,13046155023893138934,18239527617435794694,2296785220696143183,11237322265780551165,6698197283730879153,17473890738231173051,17650984616175304466,5016728919014851039,10157481368636845296,40176]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w5,w0,w141,w3,w14,w38,w81],[w5,w0,w3,w14,w38,w44,w81],[w198,w5,w0,w3,w14,w38,w81],[w43,w5,w0,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 277) (nx := stop_x_7) (decHints stop_P 442 [9828840063866182427,14037633948056493083,13146253581883308533,17417585465190893503,3583474610612233997,14664766804422517171,14936174643024986335,17832992115311496074,7502495842649536600,12746182617850187256,14203777610011358455,5433453171348716495,8925273964210354335,2159393234735817263,6561238191143091154,7682995390496334431,8644197036805050203,16581680183341640607,17933811901129668659,6647229466474111840,18052712528732766131,5636309810232420401,4373245700257996600,4301706970364242123,3595622379142656863,4368264528718084223,16365627436638146100,12919479390683849574,4373808856208464959,16386081107482557619,3905942369009353536,16263316409226382094,2268556501383885816,2198850763227086473,16394261493429795718,7053575944067607026,6633233920431416094,14675045064344558779,16390602301484349643,16081030131659963312,5433154104185960561,6966993830871687082,16102635799382897850,1983850967845078912,12877903355209128891,12932101667779967665,13306555494982749681,9803764829807147659,9477840744061865464,12878228886307004294,16857223157423780539,16094565100429491043,2157987674142752369,2890732075939489288,859315702]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w5,w0,w3,w14,w38,w81,w74],[w148,w5,w0,w3,w14,w38,w81],[w5,w0,w3,w80,w14,w38,w81],[w5,w0,w3,w80,w14,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 277) (nx := stop_x_7) (decHints stop_P 468 [13540967935809396409,16970423149042086111,13145651342452732127,18123344717536158904,9358299765830016187,5710176472379528644,10584788757269339798,12747944067533350905,2881089958916639644,16481344754196018559,6934132199458060273,13511325678289191391,13435210815107764,16482470172602709172,18136946303995223537,14969608366824568330,17977137979021833666,16481376645720881441,2159017800940386224,10511299702550395689,5827550961517196467,13743386132336029338,5767511195462733303,13371720250625537327,13359340141570239479,4031054822428357604,17358194231762132859,6942613241609472951,13227599095038120415,4592856998542549732,12806743910617561226,14249303140372296122,12804941277715083701,13165046401603465462,9763891335052436465,13672009125448080317,8199798806171688435,4312405031867840335,15564871042581380401,16119779139054858427,2160762311300479633,17601545057312136153,17548262740852559830,6556254857561332565,18343688270487227952,12635810761258563869,17524707592903974663,477908502605984743,16098294848041273519,1891438637573421473,4569926527006394033,18218954124125533882,5792463361627799459,13672114628580855915,17325274173336706001,13775333733936481318,11664263790037425946,8017544222077492733,9152882205653001470,2159949921050949630,17560061798373166859,10307243388132257923,65]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w5,w0,w3,w14,w38,w362,w81],[w132,w5,w0,w3,w14,w38,w81],[w132,w5,w0,w3,w14,w81],[w41,w5,w0,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 277) (nx := stop_x_7) (decHints stop_P 373 [4486114862352269752,5743316922212762083,4486122512593568860,16486350789712298979,16365597268948765872,2164738143017480001,4481751091215483716,18101290718232003376,3732127567333569987,16409742587700956107,5418081852995608048,3351162026070172515,16364734346441276955,5210434466285486514,4947312941087602820,7350630154839736143,289108127867895600,3581235945260593204,12817030898683229059,18094889614857725950,2742113493603589619,2814171156502962399,1956266419870031643,1968075196258738399,9399258219796696560,8133364890637332703,5728876741566265346,16116164187270280268,14250602756497737361,13596900520911723589,17358029778720181068,15196337141948099613,16450556456652721115,1015709811193722033,13897899218235517723,2238816897206005315,4048247260167897482,5197680945311258654,4845382680955804446,3460385052279455774,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w5,w0,w3,w14,w38,w81,w202],[w118,w5,w0,w3,w14,w38,w81],[w5,w0,w3,w14,w38,w81,w127],[w5,w0,w3,w14,w38,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 277) (nx := stop_x_7) (decHints stop_P 373 [13742380988597247673,7976689356300938054,6651734165884810934,4512096196962832308,5446176557786305780,1052920286908029230,7383634405686557131,16088185606015699755,2158430118927550401,16479830244703514474,16481698951106141684,3336254588767559489,1130479049538395971,13350069016694472796,1012394064256743836,4574232258175565871,4949456823153328904,6824619395661085003,16937479982997769904,17311444577552741734,289360556956510539,13020049319229257119,17919541503730392564,3335831299951690776,10500683022326481375,7858329512307502,16479149203498934043,14121939007230489008,134877755316894517,9563691001553591963,11293280804029118795,5040492186186781497,13019640763441345251,17502109782457928612,5405132685145476381,5470780584274026254,5422583828744893259,9470589723554919198,16383562243671963675,4123389853117811077,9358249361230774185,1029950156019035698]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w5,w0,w3,w14,w81,w127],[w217,w5,w0,w3,w14,w38,w81],[w217,w5,w0,w3,w14,w81],[w351,w5,w0,w3,w14,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 277) (nx := stop_x_7) (decHints stop_P 251 [16135041304800239289,6980556633562592352,12915956377330864132,5412927007390179217,14916082623283587390,15122821792641889463,13969967355915006771,3950183939207914682,3251023562916240883,18115268143323967414,7595826120578165243,8858833401703441142,13345488538501005376,13312280677738711966,7161826674547361982,8011501657586448566,116880609751834261,17754143996020943344,259552871434631197,3251023556981227619,7127340634203688523,15122921324338991583,16090144437904114681,16818145225512104657,13141749914789609138,2182982433176423934,16479209406184633593,3535295714907138547,13740973613708451513,47825586956013233,6175183]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append (LevelN_append stop_l_8_3 stop_l_8_4) (LevelN_append stop_l_8_5 stop_l_8_6)))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 29 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w5,w0,w3,w14,w38,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 29) (nx := stop_x_8) (decHints stop_P 53 [7997037016964135883,3371877792331315551,2246957362444023071,17730584863211322550,17362701680175755187,4571699114621056559,13416103394719802877,18113216009995482292,35605304]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 14411799186407132943
def wit : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [14, 3]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 4) (p2 := 44) (p3 := 60) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130693__k12

theorem PEqualNP.Outside.V_meta_130693__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411799186407132943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411799186407132943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130693__k12.upper, PEqualNP.Outside.V_meta_130693__k12.lower⟩
