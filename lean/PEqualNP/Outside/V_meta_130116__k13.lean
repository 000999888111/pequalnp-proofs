import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130116__k13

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
    | p :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p then some hs else
      match hs' with
      | h :: hs2 => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none
      | [] => none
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
    | cons p hs1 =>
      dsimp only at hbr
      cases hp : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb p
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs1 with
        | nil => cases hbr
        | cons h hs2 =>
          dsimp only at hbr
          cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hint_sound ht hn ho4 nk sub hi
      · exact hint_sound ht hn ho4 nk sub hp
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
def rdK (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r => rdK tab n r (get16D tab (Nat.add 585 (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def s1_T : Nat := 0x1a1a1a1a1a1a1a1a
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xeaeaeaeaeaeaeaea,0xb0b0b0b0b0b0b0b0]]
def s1_P1 : List (List Nat) := []
def s1_D1 : List (List Nat) := decS s1_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s1_I1 : LevelN true s1_T 1 s1_D1 := levelStep_fast (nl := 0) (nx := []) (decH s1_P1 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_X1 := toC16 s1_D1
set_option maxHeartbeats 0 in
theorem s1_N1 : 2 = s1_D1.length := by decide +kernel
def s1_P2 : List (List Nat) := [[0,1]]
def s1_D2 : List (List Nat) := decS s1_W 4 [0x1063150310431303]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 2) (nx := s1_X1) (decH s1_P2 2 [16]) s1_cfg s1_I1 s1_N1 rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 4 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[2,3,0,1]]
def s1_D3 : List (List Nat) := decS s1_W 1 [4611]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 4) (nx := s1_X2) (decH s1_P3 4 [12816]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0x2e2e2e2e2e2e2e2e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P2 : List (List Nat) := []
def s2_D2 : List (List Nat) := decS s2_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 0) (nx := []) (decH s2_P2 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_I2 (by decide +kernel)
def s3_T : Nat := 0xacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P2 : List (List Nat) := []
def s3_D2 : List (List Nat) := decS s3_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s3_I2 : LevelN true s3_T 2 s3_D2 := levelStep_fast (nl := 0) (nx := []) (decH s3_P2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_I2 (by decide +kernel)
def s4_T : Nat := 0xbebebebebebebebe
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,128]
def s4_QM : List Nat := [1,64]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 6 2 4 1365 4095 s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa,0x5050505050505050,0xeeeeeeeeeeeeeeee,0x4444444444444444]]
def s4_P1 : List (List Nat) := []
def s4_D1 : List (List Nat) := decS s4_W 2 [5514082]
set_option maxHeartbeats 0 in
theorem s4_I1 : LevelN true s4_T 1 s4_D1 := levelStep_fast (nl := 0) (nx := []) (decH s4_P1 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_X1 := toC16 s4_D1
set_option maxHeartbeats 0 in
theorem s4_N1 : 2 = s4_D1.length := by decide +kernel
def s4_P2 : List (List Nat) := [[1,0]]
def s4_D2 : List (List Nat) := decS s4_W 4 [0x2063250310433103]
set_option maxHeartbeats 0 in
theorem s4_I2 : LevelN true s4_T 2 s4_D2 := levelStep_fast (nl := 2) (nx := s4_X1) (decH s4_P2 3 [1]) s4_cfg s4_I1 s4_N1 rfl (by decide +kernel)
def s4_X2 := toC16 s4_D2
set_option maxHeartbeats 0 in
theorem s4_N2 : 4 = s4_D2.length := by decide +kernel
def s4_P3 : List (List Nat) := [[2,3,0,1]]
def s4_D3 : List (List Nat) := decS s4_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := levelStep_fast (nl := 4) (nx := s4_X2) (decH s4_P3 4 [12816]) s4_cfg s4_I2 s4_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_I3 (by decide +kernel)
def s5_T : Nat := 0x2de02de02de02de
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s5_y0 : SliceProp true s5_R s5_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y1 : SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y2 : SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true) := mkSlice (w := 1) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y3 : SliceProp true s5_R s5_T (0xff00ff00ff00ff,4,[1,0,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_y0,s5_y1,s5_y2,s5_y3,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,64,128,512]
def s5_QM : List Nat := [1,32,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xa0a0a0a0a0a0a0a]]
def s5_P4 : List (List Nat) := [[1]]
def s5_D4 : List (List Nat) := decS s5_W 1 [3280965]
set_option maxHeartbeats 0 in
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := levelStep_fast (nl := 0) (nx := []) (decH s5_P4 1 [0]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
def s5_X4 := toC16 s5_D4
set_option maxHeartbeats 0 in
theorem s5_N4 : 1 = s5_D4.length := by decide +kernel
def s5_P5 : List (List Nat) := [[2,3,0,1,4]]
def s5_D5 : List (List Nat) := decS s5_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s5_I5 : LevelN true s5_T 5 s5_D5 := levelStep_fast (nl := 1) (nx := s5_X4) (decH s5_P5 7 [16859936]) s5_cfg s5_I4 s5_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_I5 (by decide +kernel)
def s6_T : Nat := 0xaee0aee0aee0aee
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s6_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s6_P3 : List (List Nat) := []
def s6_D3 : List (List Nat) := decS s6_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P3 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_I3 (by decide +kernel)
def s7_T : Nat := 0x88f088f088f088f0
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s7_y0 : SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_y0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,64,128,2048,32768]
def s7_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s7_P3 : List (List Nat) := [[0]]
def s7_D3 : List (List Nat) := decS s7_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P3 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_I3 (by decide +kernel)
def s8_T : Nat := 0x2eee2eee2eee2eee
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s8_y0 : SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s8_B s2_B s2_L (by decide +kernel)
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_y0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s8_QM : List Nat := [1,16,256,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P3 : List (List Nat) := [[0]]
def s8_D3 : List (List Nat) := decS s8_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s8_I3 : LevelN true s8_T 3 s8_D3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P3 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_I3 (by decide +kernel)
def s9_T : Nat := 0x88fa88fa88fa88fa
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s9_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P3 : List (List Nat) := []
def s9_D3 : List (List Nat) := decS s9_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_I3 (by decide +kernel)
def s10_T : Nat := 0x2cedede02cedede
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0x33003300330033,4,[0,4,2],false),(0xff000000ff,4,[1,0,2],false),(0x5555555555555555,4,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true),(0xaaaa0000aaaa0000,3,[3,2,1],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true),(0xf0f00000f0f0000,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s10_y0 : SliceProp true s10_R s10_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y1 : SliceProp true s10_R s10_T (0x33003300330033,4,[0,4,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y2 : SliceProp true s10_R s10_T (0xff000000ff,4,[1,0,2],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y3 : SliceProp true s10_R s10_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y4 : SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true) := mkSlice (w := 1) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y5 : SliceProp true s10_R s10_T (0xaaaa0000aaaa0000,3,[3,2,1],true) := mkSlice (w := 17) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y6 : SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y7 : SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true) := mkSlice (w := 4) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y8 : SliceProp true s10_R s10_T (0xf0f00000f0f0000,3,[0,1,3],false) := mkSlice (w := 16) s10_B s2_B s2_L (by decide +kernel)
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_y0,s10_y1,s10_y2,s10_y3,s10_y4,s10_y5,s10_y6,s10_y7,s10_y8,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(7,[]),(5,[]),(8,[]),(1,[]),(2,[]),(6,[]),(4,[]),(0,[]),(1,[(3,1,2)]),(1,[(1,0,1)]),(2,[(3,0,1)]),(0,[(1,1,2)]),(2,[(1,0,2)]),(0,[(1,0,1),(2,0,1)]),(0,[(2,0,1),(1,3,4)]),(0,[(2,0,1)]),(0,[(1,1,2),(3,3,4)]),(2,[(3,0,2)]),(0,[(2,2,3)]),(0,[(3,1,2)]),(1,[(0,1,2)]),(0,[(1,2,3)]),(0,[(2,0,3)]),(0,[(1,0,3)]),(0,[(3,0,2)]),(0,[(3,0,2),(1,4,1)]),(0,[(2,0,2)]),(0,[(2,0,2),(3,0,2)]),(0,[(2,0,2),(3,0,2),(1,5,1)]),(0,[(1,0,2)]),(0,[(0,0,2)]),(1,[(3,0,1)]),(2,[(1,0,1)]),(0,[(1,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,6,7,9,10,11,12,14,15,17,18,19,22,23,25],[0,5,8,13,16,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,64,128,512,1024,2048,4096,16384,32768,131072,262144,524288,4194304,8388608,33554432]
def s10_QM : List Nat := [1,32,256,8192,65536,1048576,2097152,16777216,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 35 35 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xcccccccccccccccc,0xffff0000ffff0000,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0x2222222222222222,0x5050505050505050,0xcc00cc00cc00cc00,0xa0a0a0a0a0a0a0a,0x3030303030303030,0xeeeeeeeeeeeeeeee,0xcececececececece,0xfafafafafafafafa,0xf0f00000f0f0,0xff000000ff000000],[0xffffaaaaffffaaaa,0xa0a0a0a0a0a0a0a0,0xfcfc0000fcfc,0xffff2222ffff2222,0xdcdcdcdcdcdcdcdc,0xfffff0f0fffff0f0,0xaaaa0000aaaa,0x3333222233332222,0xccccfcfcccccfcfc,0xf2f2f2f2f2f2f2f2,0xa8a8a8a8a8a8a8a8,0xffffccccffffcccc,0x3232323232323232,0xbabababababababa,0xfcfc0000fcfc0000,0xd0d0d0d0d0d0d0d0],[0x5454545454545454,0x8a8a8a8a8a8a8a8a,0xe0e0e0e0e0e0e0e,0x3333303033333030,0xe0e0e0e0e0e0e0e0,0xdddd0000dddd0000,0xecececececececec,0xcccceeeecccceeee]]
def s10_P3 : List (List Nat) := []
def s10_D3 : List (List Nat) := decS s10_W 2 [0x12b9394139874]
set_option maxHeartbeats 0 in
theorem s10_I3 : LevelN true s10_T 3 s10_D3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P3 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_X3 := toC16 s10_D3
set_option maxHeartbeats 0 in
theorem s10_N3 : 2 = s10_D3.length := by decide +kernel
def s10_P4 : List (List Nat) := [[35,36,29,2,10,9]]
def s10_D4 : List (List Nat) := decS s10_W 8 [0x5123907512b90095,0x95124f9651253e9,0xa995a920a4051087,0x14398352031]
set_option maxHeartbeats 0 in
theorem s10_I4 : LevelN true s10_T 4 s10_D4 := levelStep_fast (nl := 2) (nx := s10_X3) (decH s10_P4 9 [88085281]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_X4 := toC16 s10_D4
set_option maxHeartbeats 0 in
theorem s10_N4 : 8 = s10_D4.length := by decide +kernel
def s10_P5 : List (List Nat) := [[2,9,0,1,3,10,5,8,14,4,6,7,13,11,21,17],[39,12,15,38,35,26,37,36,40,41,42,32,28]]
def s10_D5x0 : List (List Nat) := decS s10_W 32 [0x6124065961408376,0x6124033a61249406,0x679125036124b903,0x36125037612403e9,0x951242965124f90,0x661204a31961207,0x3996255a035120a4,0x37a61246a0661250,0x7661249031961250,0x4066149408361240,0x3596a91240667912,0x8389625039951250,0x3096120319096140,0x24035a9240651408,0x503d9612503896a9,0x125031a612]
set_option maxHeartbeats 0 in
theorem s10_I5x0 : LevelN true s10_T 5 s10_D5x0 := levelStep_fast (nl := 8) (nx := s10_X4) (decH s10_P5 111 [0x930671920181a979,0xd9546c963c94b922,0x1714a935d9057589,0x92e9028098092098,0x3593959f903a790b,0x9139693395933959,0x9994999549856326,0x913130a169391618,0x492f95279091a196,0xa0989050205995]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x1 : List (List Nat) := decS s10_W 16 [0x2038a19679694035,0x4035951242909a61,0x25319512403aa669,0x4290896c91240661,0x309612429009612,0x6512429ba061694,0xda036240399524ca,0xea03612439036124,292]
set_option maxHeartbeats 0 in
theorem s10_I5x1 : LevelN true s10_T 5 s10_D5x1 := levelStep_fast (nl := 8) (nx := s10_X4) (decH s10_P5 64 [0x1410291905450405,0x9809434343067104,0x492a24922a204642,0x2927631929210101,0x7640276191a3e9]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5 : List (List Nat) := (s10_D5x0 ++ s10_D5x1)
theorem s10_I5 : LevelN true s10_T 5 s10_D5 := (LevelN_append s10_I5x0 s10_I5x1)
def s10_X5 := toC16 s10_D5
set_option maxHeartbeats 0 in
theorem s10_N5 : 48 = s10_D5.length := by decide +kernel
def s10_P6 : List (List Nat) := [[4,2,3,1,5,0,6,13,72,12,44,16,8,11,27,37],[52,54,30,19,36,57,70,25,53,45,42,35,59,61,40,65],[20,18,34,33,74,75,73,55,76,67,24,64,7,22,31,60],[23,38,43,39,66,51,48,49,58,46,68,77,69,47,50,56],[62,78,63,41,79,71,80,81,82]]
def s10_D6 : List (List Nat) := decS s10_W 19 [0x1240359612494036,0x351408351240376,0x2429051203195125,0x6124065124290361,0x361694035124036,0x4036125403679124,0x3896c91240362a12,0x3d96124030961240,0x124031961240]
set_option maxHeartbeats 0 in
theorem s10_I6 : LevelN true s10_T 6 s10_D6 := levelStep_fast (nl := 48) (nx := s10_X5) (decH s10_P6 328 [0x99898b1079313691,0x91242a94209b1993,0xab1d9424a942c9b,0xe92a1a0a6f91e961,0x404042a4a893a01,0x709806a5a70cb3bb,0x1c0c2090fbeb3db,0x907a08a28a0207a8,0xaa1aa019a03c12c1,0x10ca1ba1901019a0,0x1901390101316010,0x497c6c502905c4c5,0x5050290b9da4908c,0x50459c1502905063,0x9049ea50f9695190,0xea1d9400b4fa1202,0x42ac10141b425a12,0x3b351a32b011b10b,0x309030c937030830,0x101010903bc2347,0x4b423da139101021,0x5b20dc524b24cc20,0xec325b3a2b25ba2,0x6b320a35ca413593,0x210fc159fa13594a,0x7b426a15151417b4,0x2020239020253b21,0x208206b79]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_X6 := toC16 s10_D6
set_option maxHeartbeats 0 in
theorem s10_N6 : 19 = s10_D6.length := by decide +kernel
def s10_P7 : List (List Nat) := [[8,4,5,42,41,44,43,50,35,51,37,46,52,47,39,53],[40,38,48,49,36,45]]
def s10_D7 : List (List Nat) := decS s10_W 1 [1196085]
set_option maxHeartbeats 0 in
theorem s10_I7 : LevelN true s10_T 7 s10_D7 := levelStep_fast (nl := 19) (nx := s10_X6) (decH s10_P7 29 [0x9292019098765431,0x9910897969594913,0xc9b9a9202]) s10_cfg s10_I6 s10_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_I7 (by decide +kernel)
def s11_T : Nat := 0x3e3e3e3e3e3e3e3e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32]
def s11_QM : List Nat := [1,64,128]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xcececececececece,0xf2f2f2f2f2f2f2f2]]
def s11_P1 : List (List Nat) := []
def s11_D1 : List (List Nat) := decS s11_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s11_I1 : LevelN true s11_T 1 s11_D1 := levelStep_fast (nl := 0) (nx := []) (decH s11_P1 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_X1 := toC16 s11_D1
set_option maxHeartbeats 0 in
theorem s11_N1 : 2 = s11_D1.length := by decide +kernel
def s11_P2 : List (List Nat) := [[0,1]]
def s11_D2 : List (List Nat) := decS s11_W 4 [0x1063150341031033]
set_option maxHeartbeats 0 in
theorem s11_I2 : LevelN true s11_T 2 s11_D2 := levelStep_fast (nl := 2) (nx := s11_X1) (decH s11_P2 2 [16]) s11_cfg s11_I1 s11_N1 rfl (by decide +kernel)
def s11_X2 := toC16 s11_D2
set_option maxHeartbeats 0 in
theorem s11_N2 : 4 = s11_D2.length := by decide +kernel
def s11_P3 : List (List Nat) := [[2,3,1,0]]
def s11_D3 : List (List Nat) := decS s11_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s11_I3 : LevelN true s11_T 3 s11_D3 := levelStep_fast (nl := 4) (nx := s11_X2) (decH s11_P3 4 [12816]) s11_cfg s11_I2 s11_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_I3 (by decide +kernel)
def s12_T : Nat := 0x1e1e1e1e1e1e1e1e
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16]
def s12_QM : List Nat := [1,32,64,128]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xeeeeeeeeeeeeeeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x2222222222222222,0x4444444444444444]]
def s12_P1 : List (List Nat) := []
def s12_D1 : List (List Nat) := decS s12_W 1 [18]
set_option maxHeartbeats 0 in
theorem s12_I1 : LevelN true s12_T 1 s12_D1 := levelStep_fast (nl := 0) (nx := []) (decH s12_P1 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_X1 := toC16 s12_D1
set_option maxHeartbeats 0 in
theorem s12_N1 : 1 = s12_D1.length := by decide +kernel
def s12_P2 : List (List Nat) := [[0]]
def s12_D2 : List (List Nat) := decS s12_W 5 [0x3034301230133012,37]
set_option maxHeartbeats 0 in
theorem s12_I2 : LevelN true s12_T 2 s12_D2 := levelStep_fast (nl := 1) (nx := s12_X1) (decH s12_P2 1 [0]) s12_cfg s12_I1 s12_N1 rfl (by decide +kernel)
def s12_X2 := toC16 s12_D2
set_option maxHeartbeats 0 in
theorem s12_N2 : 5 = s12_D2.length := by decide +kernel
def s12_P3 : List (List Nat) := [[2,1,0,3,4]]
def s12_D3 : List (List Nat) := decS s12_W 1 [803]
set_option maxHeartbeats 0 in
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep_fast (nl := 5) (nx := s12_X2) (decH s12_P3 5 [274960]) s12_cfg s12_I2 s12_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_I3 (by decide +kernel)
def s13_T : Nat := 0xbfe0bfe0bfe0bfe
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s13_y0 : SliceProp true s13_R s13_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y1 : SliceProp true s13_R s13_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y2 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_y0,s13_y1,s13_y2,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11],[0,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,256,512,2048]
def s13_QM : List Nat := [1,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P5 : List (List Nat) := [[0,2,1]]
def s13_D5 : List (List Nat) := decS s13_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s13_I5 : LevelN true s13_T 5 s13_D5 := levelStep_fast (nl := 0) (nx := []) (decH s13_P5 8 [0x10102120]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_I5 (by decide +kernel)
def s14_T : Nat := 0x25e025e025e025e
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xff00ff00ff00ff,4,[1,0,2],false),(0x3333333333333333,4,[0,3,2],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0xff00ff00ff00ff,4,[1,0,2],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y1 : SliceProp true s14_R s14_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y2 : SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,s14_y1,s14_y2,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(1,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,64,512]
def s14_QM : List Nat := [1,32,128,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xfcfcfcfcfcfcfcfc,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xfc00fc00fc00fc]]
def s14_P3 : List (List Nat) := []
def s14_D3 : List (List Nat) := decS s14_W 2 [0x4107424054]
set_option maxHeartbeats 0 in
theorem s14_I3 : LevelN true s14_T 3 s14_D3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_X3 := toC16 s14_D3
set_option maxHeartbeats 0 in
theorem s14_N3 : 2 = s14_D3.length := by decide +kernel
def s14_P4 : List (List Nat) := [[4,0,1,3,5]]
def s14_D4 : List (List Nat) := decS s14_W 3 [0x6130521305524104,2]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 2) (nx := s14_X3) (decH s14_P4 6 [274945]) s14_cfg s14_I3 s14_N3 rfl (by decide +kernel)
def s14_X4 := toC16 s14_D4
set_option maxHeartbeats 0 in
theorem s14_N4 : 3 = s14_D4.length := by decide +kernel
def s14_P5 : List (List Nat) := [[1,2,0,6,5,4]]
def s14_D5 : List (List Nat) := decS s14_W 1 [135940]
set_option maxHeartbeats 0 in
theorem s14_I5 : LevelN true s14_T 5 s14_D5 := levelStep_fast (nl := 3) (nx := s14_X4) (decH s14_P5 8 [0x15014320]) s14_cfg s14_I4 s14_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_I5 (by decide +kernel)
def s15_T : Nat := 0x256025602560256
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s15_y0 : SliceProp true s15_R s15_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_y0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,16,64,512]
def s15_QM : List Nat := [1,8,32,128,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P4 : List (List Nat) := [[0]]
def s15_D4 : List (List Nat) := decS s15_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s15_I4 : LevelN true s15_T 4 s15_D4 := levelStep_fast (nl := 0) (nx := []) (decH s15_P4 1 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_I4 (by decide +kernel)
def s16_T : Nat := 0xeefaeefaeefaeefa
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s16_QM : List Nat := [1,4,256,4096]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P3 : List (List Nat) := []
def s16_D3 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_I3 (by decide +kernel)
def s17_T : Nat := 0x255de000255de
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xffff0000ffff,6,[1,2,3,0],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true),(0x303030303030303,4,[0,4,3],false)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y1 : SliceProp true s17_R s17_T (0xffff0000ffff,6,[1,2,3,0],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y2 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y3 : SliceProp true s17_R s17_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y4 : SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true) := mkSlice (w := 1) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y5 : SliceProp true s17_R s17_T (0x303030303030303,4,[0,4,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,s17_y1,s17_y2,s17_y3,s17_y4,s17_y5,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(1,[]),(2,[]),(5,[]),(1,[(1,0,1)]),(0,[(1,1,2)]),(1,[(1,0,1),(3,0,3)]),(0,[(1,1,2),(2,0,1)]),(1,[(3,0,3)]),(0,[(2,0,1),(1,4,3)]),(3,[(1,0,3)]),(2,[(2,0,1),(1,4,3)]),(0,[(2,0,1),(1,4,3),(1,1,2)]),(0,[(2,0,1)]),(0,[]),(2,[(2,0,1)]),(2,[(1,0,1)]),(1,[(1,0,3)]),(0,[(1,0,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,6,7,8,10,12,14,17],[0,5,9,11,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,64,128,256,1024,4096,16384,131072]
def s17_QM : List Nat := [1,32,512,2048,8192,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 20 20 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xfcfcfcfcfcfcfcfc,0x2222222222222222,0xffff2222ffff2222,0xeeeeeeeeeeeeeeee]]
def s17_P4 : List (List Nat) := [[13]]
def s17_D4 : List (List Nat) := decS s17_W 2 [0x71506571504]
set_option maxHeartbeats 0 in
theorem s17_I4 : LevelN true s17_T 4 s17_D4 := levelStep_fast (nl := 0) (nx := []) (decH s17_P4 1 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_X4 := toC16 s17_D4
set_option maxHeartbeats 0 in
theorem s17_N4 : 2 = s17_D4.length := by decide +kernel
def s17_P5 : List (List Nat) := [[8,20,21,4,7,11,12,10,2]]
def s17_D5 : List (List Nat) := decS s17_W 3 [0x657132066713205,1045]
set_option maxHeartbeats 0 in
theorem s17_I5 : LevelN true s17_T 5 s17_D5 := levelStep_fast (nl := 2) (nx := s17_X4) (decH s17_P5 15 [0x40314203287165]) s17_cfg s17_I4 s17_N4 rfl (by decide +kernel)
def s17_X5 := toC16 s17_D5
set_option maxHeartbeats 0 in
theorem s17_N5 : 3 = s17_D5.length := by decide +kernel
def s17_P6 : List (List Nat) := [[1,0,4,6,19,14,9,22,5,18,16,17,21,20]]
def s17_D6 : List (List Nat) := decS s17_W 3 [0x664138206415205,16690]
set_option maxHeartbeats 0 in
theorem s17_I6 : LevelN true s17_T 6 s17_D6 := levelStep_fast (nl := 3) (nx := s17_X5) (decH s17_P6 44 [0x4101323282328372,0x9104094294010091,0x7190650104939651,1381]) s17_cfg s17_I5 s17_N5 rfl (by decide +kernel)
def s17_X6 := toC16 s17_D6
set_option maxHeartbeats 0 in
theorem s17_N6 : 3 = s17_D6.length := by decide +kernel
def s17_P7 : List (List Nat) := [[3,15,2,1,21,22,20]]
def s17_D7 : List (List Nat) := decS s17_W 1 [4272645]
set_option maxHeartbeats 0 in
theorem s17_I7 : LevelN true s17_T 7 s17_D7 := levelStep_fast (nl := 3) (nx := s17_X6) (decH s17_P7 14 [0x10102160210543]) s17_cfg s17_I6 s17_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_I7 (by decide +kernel)
def s18_T : Nat := 0x606060606060606
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4]
def s18_QM : List Nat := [1,8,16,32,64,128]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 63 2 6 64 65 4095 s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c]]
def s18_P1 : List (List Nat) := []
def s18_D1 : List (List Nat) := decS s18_W 2 [5514802]
set_option maxHeartbeats 0 in
theorem s18_I1 : LevelN true s18_T 1 s18_D1 := levelStep_fast (nl := 0) (nx := []) (decH s18_P1 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_X1 := toC16 s18_D1
set_option maxHeartbeats 0 in
theorem s18_N1 : 2 = s18_D1.length := by decide +kernel
def s18_P2 : List (List Nat) := [[1,0]]
def s18_D2 : List (List Nat) := decS s18_W 4 [0x163501340230233]
set_option maxHeartbeats 0 in
theorem s18_I2 : LevelN true s18_T 2 s18_D2 := levelStep_fast (nl := 2) (nx := s18_X1) (decH s18_P2 3 [1]) s18_cfg s18_I1 s18_N1 rfl (by decide +kernel)
def s18_X2 := toC16 s18_D2
set_option maxHeartbeats 0 in
theorem s18_N2 : 4 = s18_D2.length := by decide +kernel
def s18_P3 : List (List Nat) := [[1,0,2,3]]
def s18_D3 : List (List Nat) := decS s18_W 1 [531]
set_option maxHeartbeats 0 in
theorem s18_I3 : LevelN true s18_T 3 s18_D3 := levelStep_fast (nl := 4) (nx := s18_X2) (decH s18_P3 4 [12816]) s18_cfg s18_I2 s18_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_I3 (by decide +kernel)
def s19_T : Nat := 0x3ae03ae03ae03ae
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x5555555555555555,4,[1,3,2],false),(0x3333333333333333,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y1 : SliceProp true s19_R s19_T (0x5555555555555555,4,[1,3,2],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y2 : SliceProp true s19_R s19_T (0x3333333333333333,3,[0,3,2],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,s19_y1,s19_y2,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(1,0,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,128,256,512]
def s19_QM : List Nat := [1,16,64,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffccffccffccffcc,0x3300330033003300,0xffaaffaaffaaffaa,0xbbaabbaabbaabbaa,0xf0c0f0c0f0c0f0c]]
def s19_P3 : List (List Nat) := []
def s19_D3 : List (List Nat) := decS s19_W 2 [0x1038412074]
set_option maxHeartbeats 0 in
theorem s19_I3 : LevelN true s19_T 3 s19_D3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P3 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_X3 := toC16 s19_D3
set_option maxHeartbeats 0 in
theorem s19_N3 : 2 = s19_D3.length := by decide +kernel
def s19_P4 : List (List Nat) := [[0,1,5,4,3]]
def s19_D4 : List (List Nat) := decS s19_W 3 [0x1204120355412035,6]
set_option maxHeartbeats 0 in
theorem s19_I4 : LevelN true s19_T 4 s19_D4 := levelStep_fast (nl := 2) (nx := s19_X3) (decH s19_P4 6 [262945]) s19_cfg s19_I3 s19_N3 rfl (by decide +kernel)
def s19_X4 := toC16 s19_D4
set_option maxHeartbeats 0 in
theorem s19_N4 : 3 = s19_D4.length := by decide +kernel
def s19_P5 : List (List Nat) := [[1,0,6,2,4,5]]
def s19_D5 : List (List Nat) := decS s19_W 1 [73780]
set_option maxHeartbeats 0 in
theorem s19_I5 : LevelN true s19_T 5 s19_D5 := levelStep_fast (nl := 3) (nx := s19_X4) (decH s19_P5 7 [5517345]) s19_cfg s19_I4 s19_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_I5 (by decide +kernel)
def s20_T : Nat := 0x35a035a035a035a
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x3333333333333333,4,[0,3,2],false),(0x5555555555555555,4,[2,1,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem s20_y0 : SliceProp true s20_R s20_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y1 : SliceProp true s20_R s20_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y2 : SliceProp true s20_R s20_T (0x5555555555555555,4,[2,1,3],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y3 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
theorem s20_Y : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨s20_y0,s20_y1,s20_y2,s20_y3,by simp⟩
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[(1,0,1)]),(0,[]),(1,[]),(3,[]),(0,[(1,0,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Y (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,64,256,512]
def s20_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s20_PM s20_QM (toC16 s20_t.cuts) (toC16 (s20_t.kws.map mkKwM)) := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffaaffaaffaaffaa,0xfff0fff0fff0fff0,0xf000f000f000f00,0xafaaafaaafaaafaa]]
def s20_P3 : List (List Nat) := [[6,1]]
def s20_D3 : List (List Nat) := decS s20_W 3 [0x210744106454104]
set_option maxHeartbeats 0 in
theorem s20_I3 : LevelN true s20_T 3 s20_D3 := levelStep_fast (nl := 0) (nx := []) (decH s20_P3 2 [16]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_X3 := toC16 s20_D3
set_option maxHeartbeats 0 in
theorem s20_N3 : 3 = s20_D3.length := by decide +kernel
def s20_P4 : List (List Nat) := [[5,8,7,3,1,9,0,10,2]]
def s20_D4 : List (List Nat) := decS s20_W 3 [0x1036542104521035,2]
set_option maxHeartbeats 0 in
theorem s20_I4 : LevelN true s20_T 4 s20_D4 := levelStep_fast (nl := 3) (nx := s20_X3) (decH s20_P4 16 [0x5837651040402321]) s20_cfg s20_I3 s20_N3 rfl (by decide +kernel)
def s20_X4 := toC16 s20_D4
set_option maxHeartbeats 0 in
theorem s20_N4 : 3 = s20_D4.length := by decide +kernel
def s20_P5 : List (List Nat) := [[2,0,9,3,4,8,10]]
def s20_D5 : List (List Nat) := decS s20_W 1 [135220]
set_option maxHeartbeats 0 in
theorem s20_I5 : LevelN true s20_T 5 s20_D5 := levelStep_fast (nl := 3) (nx := s20_X4) (decH s20_P5 9 [0x654030210]) s20_cfg s20_I4 s20_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_I5 (by decide +kernel)
def s21_T : Nat := 0x2efe2efe2efe2efe
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s21_y0 : SliceProp true s21_R s21_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_y1 : SliceProp true s21_R s21_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
theorem s21_Y : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨s21_y0,s21_y1,by simp⟩
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Y (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s21_QM : List Nat := [1,256,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff s21_PM s21_QM (toC16 s21_t.cuts) (toC16 (s21_t.kws.map mkKwM)) := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xeeeeeeeeeeeeeeee,0xf000f000f000f000]]
def s21_P3 : List (List Nat) := []
def s21_D3 : List (List Nat) := decS s21_W 2 [0x1502431404]
set_option maxHeartbeats 0 in
theorem s21_I3 : LevelN true s21_T 3 s21_D3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P3 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_X3 := toC16 s21_D3
set_option maxHeartbeats 0 in
theorem s21_N3 : 2 = s21_D3.length := by decide +kernel
def s21_P4 : List (List Nat) := [[2,0,3,1]]
def s21_D4 : List (List Nat) := decS s21_W 1 [200740]
set_option maxHeartbeats 0 in
theorem s21_I4 : LevelN true s21_T 4 s21_D4 := levelStep_fast (nl := 2) (nx := s21_X3) (decH s21_P4 4 [12816]) s21_cfg s21_I3 s21_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_I4 (by decide +kernel)
def s22_T : Nat := 0xabeeabeeabeeabee
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s22_y0 : SliceProp true s22_R s22_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
theorem s22_Y : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨s22_y0,by simp⟩
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Y (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,256,512,2048,8192,32768]
def s22_QM : List Nat := [1,16,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s22_PM s22_QM (toC16 s22_t.cuts) (toC16 (s22_t.kws.map mkKwM)) := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P4 : List (List Nat) := [[0]]
def s22_D4 : List (List Nat) := decS s22_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s22_I4 : LevelN true s22_T 4 s22_D4 := levelStep_fast (nl := 0) (nx := []) (decH s22_P4 1 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_I4 (by decide +kernel)
def s23_T : Nat := 0x3fafba003fafba
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xcccccccccccccccc,6,[0,3,2,4],false),(0x5555555555555555,6,[4,1,3,2],false),(0x3333333333333333,6,[0,2,4,3],false),(0xff00ff00ff00ff,5,[0,4,2,1],false),(0x303030303030303,4,[0,3,4],false),(0xffff0000ffff,5,[0,3,1,2],false),(0x555500005555,4,[3,1,2],false)]
set_option maxHeartbeats 0 in
theorem s23_y0 : SliceProp true s23_R s23_T (0xcccccccccccccccc,6,[0,3,2,4],false) := mkSlice (w := 2) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y1 : SliceProp true s23_R s23_T (0x5555555555555555,6,[4,1,3,2],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y2 : SliceProp true s23_R s23_T (0x3333333333333333,6,[0,2,4,3],false) := mkSlice (w := 0) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y3 : SliceProp true s23_R s23_T (0xff00ff00ff00ff,5,[0,4,2,1],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y4 : SliceProp true s23_R s23_T (0x303030303030303,4,[0,3,4],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y5 : SliceProp true s23_R s23_T (0xffff0000ffff,5,[0,3,1,2],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y6 : SliceProp true s23_R s23_T (0x555500005555,4,[3,1,2],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
theorem s23_Y : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨s23_y0,s23_y1,s23_y2,s23_y3,s23_y4,s23_y5,s23_y6,by simp⟩
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(3,[]),(2,[]),(1,[]),(6,[]),(0,[]),(2,[(1,0,2)]),(0,[(1,1,3),(2,4,2)]),(0,[(1,1,3)]),(2,[(1,2,3)]),(0,[(1,2,3)]),(2,[(1,1,2)]),(1,[(1,0,3)]),(0,[(1,1,2),(1,2,3)]),(1,[(1,2,3),(1,0,3)]),(0,[(1,1,2)]),(1,[(1,2,3)]),(4,[(1,0,2)]),(0,[(1,0,3),(1,1,2)]),(3,[(1,0,1)]),(0,[(1,0,3)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,7,8,9,10,11,13,15,16,17,18,19,20,21],[0,2,6,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Y (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,128,256,512,1024,2048,8192,32768,65536,131072,262144,524288,1048576,2097152]
def s23_QM : List Nat := [1,4,64,4096,16384,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 22 22 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s23_PM s23_QM (toC16 s23_t.cuts) (toC16 (s23_t.kws.map mkKwM)) := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xfff0fff0fff0fff0,0xffffaaaaffffaaaa,0xfffff0f0fffff0f0,0xfff00000fff0,0xffffff00ffffff00,0xf0f0f000f0f0f00,0xfffffff0fffffff0,0xff00f000ff00f0,0xafafafaaafafafaa]]
def s23_P4 : List (List Nat) := []
def s23_D4 : List (List Nat) := decS s23_W 2 [0x6120853120495]
set_option maxHeartbeats 0 in
theorem s23_I4 : LevelN true s23_T 4 s23_D4 := levelStep_fast (nl := 0) (nx := []) (decH s23_P4 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_X4 := toC16 s23_D4
set_option maxHeartbeats 0 in
theorem s23_N4 : 2 = s23_D4.length := by decide +kernel
def s23_P5 : List (List Nat) := [[3,23,8,6,19,22,4,15,14,1,2,7,0]]
def s23_D5 : List (List Nat) := decS s23_W 6 [0x6312041963120486,0x9629312046735104,0x6351206312043]
set_option maxHeartbeats 0 in
theorem s23_I5 : LevelN true s23_T 5 s23_D5 := levelStep_fast (nl := 2) (nx := s23_X4) (decH s23_P5 19 [0x3030190987202651,20529812]) s23_cfg s23_I4 s23_N4 rfl (by decide +kernel)
def s23_X5 := toC16 s23_D5
set_option maxHeartbeats 0 in
theorem s23_N5 : 6 = s23_D5.length := by decide +kernel
def s23_P6 : List (List Nat) := [[1,5,2,25,11,24,27,16,10,7,13,12,26,17,0,22],[9,23,21,18,20]]
def s23_D6 : List (List Nat) := decS s23_W 4 [0x4635120467312046,0x631205093120]
set_option maxHeartbeats 0 in
theorem s23_I6 : LevelN true s23_T 6 s23_D6 := levelStep_fast (nl := 6) (nx := s23_X5) (decH s23_P6 47 [0x9321054040290191,0x5905207072064903,0x2121893087981693,0x1b96a9099909]) s23_cfg s23_I5 s23_N5 rfl (by decide +kernel)
def s23_X6 := toC16 s23_D6
set_option maxHeartbeats 0 in
theorem s23_N6 : 4 = s23_D6.length := by decide +kernel
def s23_P7 : List (List Nat) := [[6,3,1,2,0,4,25,23,22,24]]
def s23_D7 : List (List Nat) := decS s23_W 1 [3219525]
set_option maxHeartbeats 0 in
theorem s23_I7 : LevelN true s23_T 7 s23_D7 := levelStep_fast (nl := 4) (nx := s23_X6) (decH s23_P7 16 [0x3094823721010650,4]) s23_cfg s23_I6 s23_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_I7 (by decide +kernel)
def s24_T : Nat := 0x1a001a001a001a
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s24_y0 : SliceProp true s24_R s24_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s24_B s18_B s18_L (by decide +kernel)
theorem s24_Y : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨s24_y0,by simp⟩
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Y (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16]
def s24_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 8191 3 13 8192 67117057 0x7fffffffff s24_PM s24_QM (toC16 s24_t.cuts) (toC16 (s24_t.kws.map mkKwM)) := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s24_P4 : List (List Nat) := [[0]]
def s24_D4 : List (List Nat) := decS s24_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s24_I4 : LevelN true s24_T 4 s24_D4 := levelStep_fast (nl := 0) (nx := []) (decH s24_P4 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_I4 (by decide +kernel)
def s25_T : Nat := 0x2e002e002e002e
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := []
theorem s25_Y : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Y (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,32]
def s25_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s25_PM s25_QM (toC16 s25_t.cuts) (toC16 (s25_t.kws.map mkKwM)) := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P3 : List (List Nat) := []
def s25_D3 : List (List Nat) := decS s25_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s25_I3 : LevelN true s25_T 3 s25_D3 := levelStep_fast (nl := 0) (nx := []) (decH s25_P3 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_I3 (by decide +kernel)
def s26_T : Nat := 0x205ce000205ce
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xffff0000ffff,6,[1,0,2,3],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0x3333333333333333,5,[0,4,3,2],false),(0x5555555555555555,4,[1,3,2,4],false),(0xaa00aa00aa00aa,3,[4,2,1],true)]
set_option maxHeartbeats 0 in
theorem s26_y0 : SliceProp true s26_R s26_T (0xffff0000ffff,6,[1,0,2,3],false) := mkSlice (w := 0) s26_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_y1 : SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_y2 : SliceProp true s26_R s26_T (0x3333333333333333,5,[0,4,3,2],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_y3 : SliceProp true s26_R s26_T (0x5555555555555555,4,[1,3,2,4],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_y4 : SliceProp true s26_R s26_T (0xaa00aa00aa00aa,3,[4,2,1],true) := mkSlice (w := 1) s26_B s3_B s3_L (by decide +kernel)
theorem s26_Y : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨s26_y0,s26_y1,s26_y2,s26_y3,s26_y4,by simp⟩
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(3,[]),(0,[(1,0,3)]),(0,[]),(2,[(3,1,2)]),(1,[(1,1,2)]),(1,[(1,0,2)]),(1,[(1,1,2),(3,3,4)]),(1,[]),(1,[(3,0,2),(1,4,1)]),(0,[(3,0,3)]),(1,[(3,1,2)]),(0,[(2,0,3)]),(1,[(2,1,2)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(0,[(3,1,3)]),(1,[(3,0,2)]),(0,[(3,1,3),(1,4,0)]),(0,[(3,0,1)]),(0,[(2,1,3)]),(0,[(1,1,3),(2,4,2)]),(1,[(2,0,1)]),(0,[(1,1,3)]),(1,[(2,0,1),(1,4,3)]),(0,[(0,1,3)]),(1,[(0,0,2)]),(0,[(0,1,3),(1,4,2)]),(0,[(0,1,3),(1,4,0)]),(2,[(1,0,1)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,6,7,8,10,17],[0,4,5,9,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Y (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,64,128,256,1024,131072]
def s26_QM : List Nat := [1,16,32,512,2048,4096,8192,16384,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 31 31 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff s26_PM s26_QM (toC16 s26_t.cuts) (toC16 (s26_t.kws.map mkKwM)) := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccccccccccccccc,0xffccffccffccffcc,0xffcc0000ffcc,0x2222222222222222,0xddccddccddccddcc,0x5500550055005500,0xeecceecceecceecc,0xff22ff22ff22ff22,0xaa88aa88aa88aa88,0x22002200220022,0xffff2222ffff2222,0xddcc0000ddcc],[0xfaf8faf8faf8faf8,0xaa00aa00aa00aa00,0xaa00aa00aa00aa,0xffaaffaaffaaffaa,0xcc00cc00cc00cc,0x3300330033003300,0xeeeeeeeeeeeeeeee,0x3322332233223322,0xfaf0faf0faf0faf0,0xffffaa00ffffaa00,0xf0a0f0a0f0a0f0a,0xf020f020f020f02,0xffff0022ffff0022]]
def s26_P3 : List (List Nat) := []
def s26_D3 : List (List Nat) := decS s26_W 1 [1544292]
set_option maxHeartbeats 0 in
theorem s26_I3 : LevelN true s26_T 3 s26_D3 := levelStep_fast (nl := 0) (nx := []) (decH s26_P3 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_X3 := toC16 s26_D3
set_option maxHeartbeats 0 in
theorem s26_N3 : 1 = s26_D3.length := by decide +kernel
def s26_P4 : List (List Nat) := [[31]]
def s26_D4 : List (List Nat) := decS s26_W 10 [0x6531402a53529205,0x8069512406951207,0x1204965120396512,0x559512053517905,238866]
set_option maxHeartbeats 0 in
theorem s26_I4 : LevelN true s26_T 4 s26_D4 := levelStep_fast (nl := 1) (nx := s26_X3) (decH s26_P4 1 [0]) s26_cfg s26_I3 s26_N3 rfl (by decide +kernel)
def s26_X4 := toC16 s26_D4
set_option maxHeartbeats 0 in
theorem s26_N4 : 10 = s26_D4.length := by decide +kernel
def s26_P5 : List (List Nat) := [[0,2,3,5,31,36,37,39,33,8,29,1,10,19,35,34],[28,9,32,38,6,40,7,22,25,30,4]]
def s26_D5 : List (List Nat) := decS s26_W 17 [0x6312194063121905,0x531240e963124097,0x9405312840631280,0x9124060a1240531f,0x1204963512039632,0x31401a5351207635,0x2405512065124065,0x5124066591]
set_option maxHeartbeats 0 in
theorem s26_I5 : LevelN true s26_T 5 s26_D5 := levelStep_fast (nl := 10) (nx := s26_X4) (decH s26_P5 60 [0x9594903902919010,0x410101079010106,0x462c945b9a99989,0x23098320e90d9827,0x31a0a7f93650923]) s26_cfg s26_I4 s26_N4 rfl (by decide +kernel)
def s26_X5 := toC16 s26_D5
set_option maxHeartbeats 0 in
theorem s26_N5 : 17 = s26_D5.length := by decide +kernel
def s26_P6 : List (List Nat) := [[0,1,2,3,6,13,20,27,26,7,24,14,12,11,15,16],[23,33,42,18,32,31,37,38,21,34,43,39,46,36,35,17],[40,41,45,47,44]]
def s26_D6 : List (List Nat) := decS s26_W 10 [0x3124099631240896,0x63120b953a912406,0x6312d940631240c9,0x531240096312407,0x35124063512]
set_option maxHeartbeats 0 in
theorem s26_I6 : LevelN true s26_T 6 s26_D6 := levelStep_fast (nl := 17) (nx := s26_X5) (decH s26_P6 136 [0x20e980d9701c9b90,0x2020202020208070,0x10190090f902020,0x5029531191a0090a,0x390490390310529,0x590169059010491,0x23a6202a27921269,0x5a4a061996892791,0xa040a98906a0a901,0x2499019a31438a7,0xbaaa31431014102]) s26_cfg s26_I5 s26_N5 rfl (by decide +kernel)
def s26_X6 := toC16 s26_D6
set_option maxHeartbeats 0 in
theorem s26_N6 : 10 = s26_D6.length := by decide +kernel
def s26_P7 : List (List Nat) := [[9,4,1,36,37,31,33,32,38,40,39,34,35]]
def s26_D7 : List (List Nat) := decS s26_W 1 [3220485]
set_option maxHeartbeats 0 in
theorem s26_I7 : LevelN true s26_T 7 s26_D7 := levelStep_fast (nl := 10) (nx := s26_X6) (decH s26_P7 18 [0x9190920187650432,1053586]) s26_cfg s26_I6 s26_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_I7 (by decide +kernel)
def s27_T : Nat := 0x2ee02ee02ee02ee
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := []
theorem s27_Y : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Y (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,64,128,512]
def s27_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s27_PM s27_QM (toC16 s27_t.cuts) (toC16 (s27_t.kws.map mkKwM)) := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P3 : List (List Nat) := []
def s27_D3 : List (List Nat) := decS s27_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s27_I3 : LevelN true s27_T 3 s27_D3 := levelStep_fast (nl := 0) (nx := []) (decH s27_P3 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_I3 (by decide +kernel)
def s28_T : Nat := 0x2efefe002efefe
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,4,20)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s28_y0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s28_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y1 : SliceProp true s28_R s28_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y2 : SliceProp true s28_R s28_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y3 : SliceProp true s28_R s28_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s28_B s25_B s25_L (by decide +kernel)
theorem s28_Y : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨s28_y0,s28_y1,s28_y2,s28_y3,by simp⟩
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,2,3)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,21],[0,8,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Y (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152]
def s28_QM : List Nat := [1,256,65536,1048576,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 7 7 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s28_PM s28_QM (toC16 s28_t.cuts) (toC16 (s28_t.kws.map mkKwM)) := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xff000000ff0000,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0x3333000033330000,0xee00ee00ee00ee,0xc0c0f0f0c0c0f0f0,0xfafafafafafafafa,0xf0f00000f0f0000,0x5050505050505050],[0x5555000055550000,0xf0f00000f0f00000,0xdcdcdcdcdcdcdcdc,0xf3f3f0f0f3f3f0f0,0xff50ff50ff50ff50]]
def s28_P3 : List (List Nat) := []
def s28_D3 : List (List Nat) := decS s28_W 1 [218004]
set_option maxHeartbeats 0 in
theorem s28_I3 : LevelN true s28_T 3 s28_D3 := levelStep_fast (nl := 0) (nx := []) (decH s28_P3 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_X3 := toC16 s28_D3
set_option maxHeartbeats 0 in
theorem s28_N3 : 1 = s28_D3.length := by decide +kernel
def s28_P4 : List (List Nat) := [[7]]
def s28_D4 : List (List Nat) := decS s28_W 11 [0x2450319945038165,0x15195031509503a9,0x124295015229503,0x6750152750b91245,0x323945012]
set_option maxHeartbeats 0 in
theorem s28_I4 : LevelN true s28_T 4 s28_D4 := levelStep_fast (nl := 1) (nx := s28_X3) (decH s28_P4 1 [0]) s28_cfg s28_I3 s28_N3 rfl (by decide +kernel)
def s28_X4 := toC16 s28_D4
set_option maxHeartbeats 0 in
theorem s28_N4 : 11 = s28_D4.length := by decide +kernel
def s28_P5 : List (List Nat) := [[0,1,7,2,10,4,11,15,16,8,14,6,12,13,5,9],[17]]
def s28_D5 : List (List Nat) := decS s28_W 12 [0x6034912460381246,0x6031246960312459,0x5031892460312479,0x1265031524603152,0x312409601247503,51528086]
set_option maxHeartbeats 0 in
theorem s28_I5 : LevelN true s28_T 5 s28_D5 := levelStep_fast (nl := 11) (nx := s28_X4) (decH s28_P5 32 [0x6054010293190092,0x8590210149317395,0x67969487]) s28_cfg s28_I4 s28_N4 rfl (by decide +kernel)
def s28_X5 := toC16 s28_D5
set_option maxHeartbeats 0 in
theorem s28_N5 : 12 = s28_D5.length := by decide +kernel
def s28_P6 : List (List Nat) := [[2,1,0,3,14,13,15,8,10,11,7,17,18,12,9,16]]
def s28_D6 : List (List Nat) := decS s28_W 1 [201285]
set_option maxHeartbeats 0 in
theorem s28_I6 : LevelN true s28_T 6 s28_D6 := levelStep_fast (nl := 12) (nx := s28_X5) (decH s28_P6 25 [0x1920931087126541,0x6905934903932029]) s28_cfg s28_I5 s28_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_I6 (by decide +kernel)
def s29_T : Nat := 0x3f7f2a003f7f2a
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0xcccccccccccccccc,6,[3,0,4,2],false)]
set_option maxHeartbeats 0 in
theorem s29_y0 : SliceProp true s29_R s29_T (0xcccccccccccccccc,6,[3,0,4,2],false) := mkSlice (w := 2) s29_B s14_B s14_L (by decide +kernel)
theorem s29_Y : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨s29_y0,by simp⟩
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,8,9,10,11,12,13,14,16,17,18,19,20,21],[0,2,4,6,7,15,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Y (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,32,256,512,1024,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152]
def s29_QM : List Nat := [1,4,16,64,128,32768,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s29_PM s29_QM (toC16 s29_t.cuts) (toC16 (s29_t.kws.map mkKwM)) := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s29_P6 : List (List Nat) := [[0]]
def s29_D6 : List (List Nat) := decS s29_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s29_I6 : LevelN true s29_T 6 s29_D6 := levelStep_fast (nl := 0) (nx := []) (decH s29_P6 1 [0]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_I6 (by decide +kernel)
def s30_T : Nat := 0x7f007f007f007f0
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false)]
set_option maxHeartbeats 0 in
theorem s30_y0 : SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3],false) := mkSlice (w := 1) s30_B s1_B s1_L (by decide +kernel)
theorem s30_Y : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨s30_y0,by simp⟩
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Y (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,64,128,256,512,1024]
def s30_QM : List Nat := [1,2,4,8,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff s30_PM s30_QM (toC16 s30_t.cuts) (toC16 (s30_t.kws.map mkKwM)) := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s30_P4 : List (List Nat) := [[0]]
def s30_D4 : List (List Nat) := decS s30_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s30_I4 : LevelN true s30_T 4 s30_D4 := levelStep_fast (nl := 0) (nx := []) (decH s30_P4 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_I4 (by decide +kernel)
def s31_T : Nat := 0xeac8eac8eac8eac8
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := []
theorem s31_Y : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Y (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s31_QM : List Nat := [1,2,4,16,32,256,1024,4096]
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s31_PM s31_QM (toC16 s31_t.cuts) (toC16 (s31_t.kws.map mkKwM)) := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s31_P3 : List (List Nat) := []
def s31_D3 : List (List Nat) := decS s31_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s31_I3 : LevelN true s31_T 3 s31_D3 := levelStep_fast (nl := 0) (nx := []) (decH s31_P3 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_I3 (by decide +kernel)
def stop_T : Nat := 0x33007770737f70
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffffffff,8,[3,2,4,0,1],false),(0xaaaaaaaaaaaaaaaa,8,[3,2,4,5,1],false),(0x5555555555555555,8,[2,1,4,3,5],false),(0xcccccccccccccccc,8,[3,2,4,5,0],false),(0xff00ff00ff00ff,7,[2,5,4,0,1],false),(0x1111111111111111,6,[2,4,5,3],false),(0x2222222222222222,6,[2,4,5,3],false),(0xffff0000ffff,7,[2,0,1,3,5],false),(0xcccc0000cccc,6,[3,2,5,0],false),(0x4444444444444444,6,[2,3,4,5],false),(0x505050505050505,6,[5,1,3,4],false),(84215045,4,[3,1,4],false),(0xf0f00000f0f,5,[0,1,3,5],false),(0xc0c00000c0c,4,[3,0,5],false),(0x101010101010101,4,[4,5,3],false),(0xaaaa0000aaaa,6,[3,2,5,1],false),(0x111100001111,4,[2,3,5],false),(0x11111111,4,[2,3,4],false),(0x55005500550055,5,[2,5,4,1],false),(0xff00ff00,4,[0,1,4,2],true),(65535,4,[3,2,0,1],false),(0xa0a00000a0a,4,[3,1,5],false),(0xaa00aa00aa00aa00,4,[5,1,4,2],true),(16711935,4,[2,4,0,1],false),(0xaa00aa00,3,[1,4,2],true),(0xffff0000,4,[1,0,3,2],true),(0xf0f00000f0f00000,4,[1,5,3,0],true),(0x404040404040404,4,[3,5,4],false),(0xa0a0a0a,4,[3,1,4],false),(52428,3,[3,2,0],false),(0xcc00cc00,3,[0,4,2],true),(0xcc00cc00cc00cc,4,[2,5,4,0],false),(0x5000500050005,3,[5,4,1],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0xffffffff,8,[3,2,4,0,1],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[3,2,4,5,1],false) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0x5555555555555555,8,[2,1,4,3,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[3,2,4,5,0],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[2,5,4,0,1],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0x1111111111111111,6,[2,4,5,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0x2222222222222222,6,[2,4,5,3],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (0xffff0000ffff,7,[2,0,1,3,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (0xcccc0000cccc,6,[3,2,5,0],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0x4444444444444444,6,[2,3,4,5],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (0x505050505050505,6,[5,1,3,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (84215045,4,[3,1,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0xf0f00000f0f,5,[0,1,3,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0xc0c00000c0c,4,[3,0,5],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0x101010101010101,4,[4,5,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (0xaaaa0000aaaa,6,[3,2,5,1],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0x111100001111,4,[2,3,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (0x11111111,4,[2,3,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (0x55005500550055,5,[2,5,4,1],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (0xff00ff00,4,[0,1,4,2],true) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (65535,4,[3,2,0,1],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0xa0a00000a0a,4,[3,1,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,4,[5,1,4,2],true) := mkSlice (w := 9) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y23 : SliceProp true stop_R stop_T (16711935,4,[2,4,0,1],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y24 : SliceProp true stop_R stop_T (0xaa00aa00,3,[1,4,2],true) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y25 : SliceProp true stop_R stop_T (0xffff0000,4,[1,0,3,2],true) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y26 : SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[1,5,3,0],true) := mkSlice (w := 20) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y27 : SliceProp true stop_R stop_T (0x404040404040404,4,[3,5,4],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y28 : SliceProp true stop_R stop_T (0xa0a0a0a,4,[3,1,4],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y29 : SliceProp true stop_R stop_T (52428,3,[3,2,0],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y30 : SliceProp true stop_R stop_T (0xcc00cc00,3,[0,4,2],true) := mkSlice (w := 10) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y31 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,4,[2,5,4,0],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y32 : SliceProp true stop_R stop_T (0x5000500050005,3,[5,4,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,stop_y23,stop_y24,stop_y25,stop_y26,stop_y27,stop_y28,stop_y29,stop_y30,stop_y31,stop_y32,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(26,[]),(13,[]),(11,[]),(30,[]),(19,[]),(32,[]),(28,[]),(14,[]),(25,[]),(10,[]),(21,[]),(12,[]),(5,[]),(20,[]),(23,[]),(4,[]),(17,[]),(29,[]),(8,[]),(16,[]),(18,[]),(22,[]),(31,[]),(8,[(1,1,2)]),(24,[]),(15,[]),(6,[]),(1,[]),(7,[]),(3,[]),(0,[]),(4,[(1,0,1)]),(27,[]),(8,[(1,0,2)]),(19,[(0,0,1)]),(5,[(1,0,2)]),(9,[]),(6,[(1,0,2)]),(2,[]),(0,[(1,0,1)]),(8,[(2,0,2)]),(0,[(1,0,2)]),(4,[(1,1,2)]),(4,[(2,0,1)]),(0,[(1,1,2)]),(8,[(1,1,2),(2,4,3)]),(11,[(0,1,2),(1,3,0)]),(11,[(0,1,2)]),(3,[(1,1,3)]),(20,[(0,2,3)]),(4,[(2,0,1),(1,1,2)]),(10,[(1,0,3)]),(18,[(1,0,1)]),(5,[(1,0,2),(1,4,1)]),(0,[(3,1,2)]),(10,[(1,2,3)]),(15,[(1,1,2)]),(0,[(2,0,1)]),(4,[(3,3,4)]),(0,[(1,0,2),(2,5,1)]),(12,[(0,0,1),(3,4,3)]),(8,[(1,1,2),(0,3,4)]),(5,[(2,0,2),(1,1,2)]),(9,[(1,0,3)]),(4,[(3,0,2),(1,5,1)]),(4,[(1,0,2)]),(1,[(1,1,3)]),(2,[(1,0,4)]),(0,[(3,1,2),(1,0,2)]),(0,[(2,0,2)]),(3,[(1,1,3),(3,4,5)]),(4,[(0,2,4)]),(13,[(0,1,2)]),(4,[(0,3,4),(1,0,1)]),(0,[(3,0,2)]),(4,[(0,2,4),(0,3,4)]),(7,[(0,1,2),(1,0,4)]),(7,[(1,0,4),(2,3,4)]),(1,[(1,0,1)]),(10,[(2,1,2)]),(5,[(1,1,2)]),(0,[(2,0,2),(1,5,1)]),(4,[(3,0,2)]),(3,[(2,0,1),(1,1,3),(2,6,4)]),(7,[(0,1,2),(1,3,4)]),(5,[(1,0,1)]),(12,[(0,0,1),(1,4,2)]),(4,[(0,3,4),(1,0,1),(3,5,6)]),(4,[(3,1,2)]),(0,[(0,3,4),(2,0,2)]),(11,[(3,0,1)]),(0,[(0,0,2)]),(3,[(2,1,3)]),(0,[(0,3,4)]),(5,[(2,0,2)]),(4,[(3,1,4)]),(14,[(1,0,1)]),(0,[(3,3,4),(2,0,2)]),(1,[(1,1,2),(1,0,2)]),(4,[(1,0,1),(3,3,4)]),(2,[(1,2,4),(2,5,3)]),(0,[(2,0,1),(1,0,2)]),(13,[(3,1,2)]),(11,[(3,1,2)]),(0,[(0,3,4),(0,2,4)]),(0,[(3,3,4)]),(0,[(1,1,2),(3,1,2)]),(0,[(3,1,2),(2,0,2)]),(8,[(2,0,1),(1,4,3)]),(7,[(0,1,2),(1,0,4),(3,5,6)]),(2,[(1,2,3)]),(2,[(1,2,4)]),(1,[(2,0,2),(1,5,3)]),(2,[(1,2,3),(2,5,4)]),(3,[(1,0,3)]),(2,[(1,0,4),(1,2,3),(2,6,4)]),(7,[(0,1,2),(2,3,4)]),(0,[(0,3,4),(0,2,4),(1,6,0)]),(0,[(1,0,1),(2,0,2)]),(4,[(0,3,4)]),(0,[(3,1,2),(1,5,0)]),(6,[(1,0,1),(1,4,2)]),(0,[(0,2,4),(1,5,0),(1,1,2)]),(5,[(1,2,3)]),(10,[(1,0,3),(0,1,4)]),(0,[(0,2,4),(1,5,0),(3,1,6)]),(2,[(1,0,4),(1,2,3)]),(1,[(2,1,3)]),(1,[(2,1,3),(1,2,3)]),(5,[(1,0,3)]),(3,[(1,0,3),(2,5,1)]),(1,[(1,1,3),(2,0,2)]),(17,[(3,0,1)]),(10,[(1,2,3),(1,0,3)]),(7,[(0,1,2),(1,0,4),(2,3,4)]),(0,[(1,0,1),(3,2,5)]),(0,[(0,3,4),(0,2,4),(1,6,0),(3,1,7)]),(3,[(1,0,1)]),(0,[(1,0,4),(2,0,1)]),(2,[(1,3,4)]),(1,[(2,0,1)]),(0,[(3,1,2),(2,0,5)]),(6,[(3,0,3)]),(2,[(2,0,4),(1,2,3)]),(2,[(1,3,4),(1,5,2)]),(0,[(0,3,4),(3,0,4)]),(1,[(1,0,3)]),(6,[(1,0,1),(1,0,2)]),(6,[(1,0,2),(1,1,4)]),(1,[(0,2,4),(1,5,0),(1,2,3)]),(0,[(0,2,4),(1,5,0),(3,1,6),(1,1,2)]),(4,[(3,2,4)]),(1,[(1,0,3),(2,5,2)]),(0,[(1,2,4)]),(1,[(1,0,1),(1,5,2)]),(4,[(3,0,4)]),(0,[(1,0,1),(2,0,1)]),(0,[(1,1,2),(3,0,2)]),(9,[(1,2,3)]),(2,[(2,0,4),(1,2,3),(1,2,4)]),(2,[(1,3,4),(2,5,2)]),(2,[(1,2,3),(1,5,0)]),(1,[(2,0,3)]),(5,[(3,0,3)]),(0,[(0,3,4),(0,2,4),(1,6,0),(3,1,7),(1,1,2)]),(4,[(2,0,1),(3,3,4)]),(1,[(1,1,2)]),(5,[(3,2,3)]),(9,[(1,1,2)]),(3,[(2,0,1),(1,5,3),(1,1,3)]),(0,[(1,1,4)]),(3,[(2,0,1),(1,1,3)]),(3,[(2,0,1),(1,5,3)]),(0,[(2,2,4)]),(1,[(0,2,4),(1,2,3)]),(0,[(1,0,4)]),(3,[(2,0,1),(1,5,3),(3,2,6)]),(3,[(2,0,1)]),(9,[(2,1,2),(1,4,0)]),(1,[(3,0,2),(1,5,1)]),(0,[(0,3,4),(2,2,4)]),(0,[(2,0,1),(3,0,2)]),(1,[(1,2,3)]),(4,[(1,0,1),(3,3,5)]),(2,[(0,1,2),(1,5,3),(1,2,4)]),(16,[(1,0,2)]),(2,[(1,0,4),(1,1,3)]),(4,[(1,0,1),(3,1,2)]),(14,[(2,0,1)]),(3,[(1,1,3),(0,0,5),(1,2,6)]),(21,[(0,1,2)]),(1,[(2,1,3),(1,2,3),(2,0,6)]),(0,[(3,0,2),(2,0,2)]),(0,[(3,0,2),(1,5,1)]),(1,[(1,2,3),(0,5,0)]),(6,[(1,0,2),(3,2,3)]),(1,[(1,0,1),(2,5,2)]),(6,[(1,1,3)]),(3,[(2,0,3)]),(3,[(1,0,3),(2,5,2)]),(5,[(1,1,2),(2,4,0)]),(2,[(1,2,3),(1,2,4)]),(1,[(1,1,3),(1,2,5),(3,4,6)]),(3,[(1,1,3),(2,0,5)]),(1,[(1,1,3),(1,0,2),(2,6,3)]),(1,[(1,2,3),(1,5,1),(3,4,6)]),(9,[(2,1,2)]),(2,[(1,0,2),(1,2,3)]),(2,[(1,3,4),(2,5,2),(1,0,6)]),(0,[(0,1,3)]),(0,[(0,1,3),(3,0,2)]),(0,[(0,1,3),(2,0,2)]),(0,[(1,1,2),(0,0,2)]),(0,[(0,1,3),(1,0,2)]),(0,[(0,1,3),(0,0,2)]),(1,[(3,1,2),(1,5,3),(3,0,6)]),(2,[(1,2,4),(2,1,3)]),(1,[(3,1,2),(1,5,3),(2,0,6)]),(0,[(2,1,3),(2,0,2)]),(1,[(3,1,2),(1,5,3),(1,0,6)]),(1,[(3,1,2),(1,5,3),(0,0,6)]),(2,[(2,1,3),(1,2,4),(3,5,6)]),(2,[(0,1,2),(1,5,3),(3,0,6)]),(2,[(0,1,2),(1,5,3),(1,0,2),(3,0,6)]),(3,[(1,1,2),(1,1,3),(2,6,4),(1,0,2)]),(1,[(1,2,3),(2,0,5)]),(3,[(1,1,3),(0,0,5)]),(1,[(2,1,3),(1,2,3),(0,0,6)]),(1,[(2,1,3),(1,0,2)]),(0,[(2,0,1),(1,2,5)]),(0,[(2,0,1),(2,4,5)]),(7,[(0,1,2),(1,0,3)]),(5,[(3,1,3),(1,4,0)]),(1,[(2,1,3),(1,0,2),(1,2,3)]),(1,[(2,1,3),(2,0,2)]),(1,[(1,0,2),(2,5,1)]),(0,[(2,1,3),(1,0,2)]),(0,[(0,3,4),(3,0,4),(1,1,2)]),(1,[(1,0,2),(1,2,3)]),(9,[(2,0,3)]),(2,[(2,1,3),(1,2,3)]),(2,[(2,1,3),(1,3,4)]),(0,[(2,1,3)]),(1,[(1,1,3),(1,0,2)]),(0,[(1,0,1),(0,2,5)]),(0,[(0,0,4),(1,1,2)]),(2,[(0,1,2),(2,3,4)]),(2,[(0,1,2),(2,3,4),(1,5,6)]),(2,[(1,2,4),(0,1,2)]),(0,[(3,0,4),(1,1,2)]),(3,[(2,0,1),(1,5,4)]),(3,[(2,0,1),(1,5,4),(1,1,3)]),(6,[(3,0,3),(1,0,1)]),(2,[(1,3,4),(0,1,2)]),(3,[(1,1,3),(2,0,5),(1,4,6)]),(3,[(1,1,3),(2,5,4),(2,0,5)]),(0,[(3,2,4),(1,0,1)]),(0,[(1,1,2),(2,2,4)]),(0,[(0,2,4),(1,1,2)]),(0,[(0,2,4),(1,0,1)]),(0,[(0,2,4),(1,0,1),(3,5,6)]),(5,[(1,0,1),(1,0,2)]),(0,[(0,3,4),(0,2,4),(1,0,1)]),(2,[(0,1,2),(1,5,3),(1,4,6)]),(2,[(0,1,2),(1,5,3),(3,4,6)]),(2,[(0,1,2),(1,5,3),(1,2,4),(3,4,6)]),(2,[(0,1,2),(1,5,3),(3,0,3)]),(2,[(1,3,4),(0,1,2),(1,6,3)]),(1,[(2,2,3)]),(2,[(2,3,4),(0,1,2),(1,6,3)]),(1,[(3,1,2),(1,5,3)]),(1,[(3,1,2)]),(2,[(0,1,2),(1,5,3),(1,0,4),(3,4,6)]),(1,[(2,0,1),(1,5,4)]),(1,[(2,0,1),(1,5,2)]),(2,[(0,1,2),(3,0,3)]),(2,[(0,1,2),(3,0,3),(1,5,6)]),(0,[(0,3,4),(0,2,4),(2,0,1)]),(1,[(3,0,2),(2,5,1)]),(1,[(3,0,2),(2,5,1),(1,3,6)]),(2,[(1,2,3),(0,1,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,8,9,10,11,12,13,14,16,17,20,21,22,28,29,30,32,33,34,36,37,38,48,49,52,53],[0,1,2,3,7,15,18,19,23,24,25,26,27,31,35,39,40,41,42,43,44,45,46,47,50,51,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,256,512,1024,2048,4096,8192,16384,65536,131072,1048576,2097152,4194304,0x10000000,0x20000000,0x40000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000]
def stop_QM : List Nat := [1,2,4,8,128,32768,262144,524288,8388608,16777216,33554432,67108864,0x8000000,0x80000000,0x800000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 281 281 0xfffffffff 28 36 0x1000000000 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xffffffff00000000,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xfffffffff0f0f0f0,0x8888888888888888,0xf0f0f0f0,0xffffffffffff0000,0xffccff00ffccff00,0xfffffffffffff0f0,0xffffff00ffffff00,0xfffff0f0fffff0f0,0x4444444444444444,0xcccc0000cccc0000],[0xffffffff0f0f0000,0xffffffffff00ff00,0xfff0fff0fff0fff0,0xf000f000f000f00,0xf0f0f000f0f0f00,0xcc00cc00cc00cc,0xff000000ff00,0xffffffff0f000f00,0x7777777770707070,0xff00ff00fff0fff0,0xccccccccccccc0c0,0xffffff00,0xffff0000fffff0f0,0xff00ff00ff0000,0xfff0fff0,0xfffffffffff0fff0],[0xaaaaaaaaa0a0a0a0,0xff000000ff0000,0xf0f0f0f0f0f0000,0xffffffffffffff00,0xff00ff00,0xffff0000ff00,0xffccff00,0xff00ff000f000f00,0xff00ff00ff00f0,0xcccc0000cccc,0xf0f00000f0f0000,0xffff0f00ffff0f00,65280,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f000f00,0xfff00000fff0],[0xffffffff0f0f0f00,0xffff00000f0f0000,0xc0c0c0c0c0c0c0c,0xf000f00,0xf0c0f000f0c0f00,0x7777777777777070,0x5555555550505050,0xffffff000f0f0f00,0x444444444c4c4c4c,0x888888888c8c8c8c,0xff00ff000f0000,0xf0f0fff0f0f0fff0,0xcccccccccccc0000,0xcc00cc00cc00cc00,0xfffffff0fffffff0,0xffffffffff0fff00],[0xf0f00000f0f0,0xff00ff00ffccffcc,0xff00ff00ff000000,0xff00ff00ff00f000,0xfffffffff0f0fff0,0xcccccccc,0xfffff0f0,0xffffffff0f0c0f00,0xf0f0fff0,0xffffff00fffffff0,0xf000f000f000f0,0xcccccc00cccccc00,0xffffffff0000ff00,0xffff0000ffffff00,0xf000ff00,0xaaaaaaaaaaaaa0a0],[0x8f888f888f888f88,0xf0c0f00,0x8f8c8f888f8c8f88,0xffff0000f0f0,0xff0fff00ff0fff00,0xf0f0f00,0xfffff000fffff000,0xc0ccc0ccc0ccc0cc,0xffff0000fff0,0xcfcc0f00cfcc0f00,0x8f8f8f888f8f8f88,0xffff0000,0xff000000ff000000,0xffffffffcccc0000,0xffffcc00ffffcc00,0xff00ff00f000f0],[0xff00fff0ff00fff0,0xffc0ffc0ffc0ffc0,0x5555555555555050,0xffffff00fffff000,0xf0f0fffff0f0fff0,0xf0fff0fff0fff0f0,0xffccff00f0c0f000,0xff00fff0fff0f0,0xf0f0f0f0fff0fff0,0xffff00ccffff00cc,0xffffffffc0c0c0c0,0xffffc0c0ffffc0c0,0xccccccccc0c0c0c0,0xff00ff00f000f000,0xffff0000ff000000,0xffff00000f00],[0xf0f0f0f0f0f0f00,0x3333333333333030,0xffffff00ffff0f00,0xff0fff0fff0fff00,0xffffffffffff0f00,0xbbbbbbbbb0b0b0b0,0xffffffffffccff00,0x7777777777707770,0xf0f00000f0f00000,0xf000f000f000f000,0xfcfcf0f0fcfcf0f0,0xf0fff0f0f0fff0f0,0xffff0c0cffff0c0c,0xffffffff00ff0000,0xffff00f0ffff00f0,0xf0fcf0fcf0fcf0fc],[0xf0f0000,0x3300ff003300ff00,0xff00ff00ffffff00,0xf0f0f000f0f0f000,0xffff00ffffff00f0,0xffffffff0000fff0,0xffffaaaaafafaaaa,0xffffff00ff0fff00,0xcccc0000ffccff00,0xcc00ccc0ccc0cc,0xff000000fff0,0xffff0f0fffff0f00,0xffff0000ffff0f00,0xffccffccffccff00,65520,0xcccc88888c8c8888],[0xbbbbbbbbbbbbb0b0,0xf0f0f0f0f0c0f00,0x3333ffff3333ff00,0x888888888f8c8f88,0xff00f000ff00f0,0xf0f0f0f0f000f000,0xffffffff00cc00cc,0xffff0000ffffcccc,0xffffffff0000f0f0,13369548,0xffffffffff000000,15728880,16711680,61680,0xfffcfff0fffcfff0,0xff00f0f0fff0],[0xffc0ffc0,0xffff0f00,0xff00ff000f000000,0xf0f0f0f00000f00,0xf0f00000f00,0x5555555555505550,0xff00ffffff00fff0,0xaaaaaaaaaaa0aaa0,0xfffffffffff0f0f0,0xfffffffffffffff0,0xfffffffff0fff0f0,0xff00ff00ff0fff00,0x3f3f3f003f3f3f00,0xf0f00000f0f0f00,0xcccc0000cfcc0f00,0x8888888888888080],[0xff00ffffff00f0f0,0x3333ffff3333f0f0,0x888888888f888f88,0xff00ff00fff0f0f0,0xff33ff33ff33f030,0xfcf0fcf0fcf0fcf0,0xf0f0f0f0fffff0f0,0xf0f0f0f0f0f00000,0xffffffffcc00cc00,0xffffffff0c0c0c0c,0xffffffff00f000f0,0xfff0ff00fff0ff00,0xf0000000f0000,0xfff0f0f0fff0f0f0,0xf0000000f0,0xc0c0c0c],[0xfff00000fff00000,52428,0xfff00000fff0000,0xff0cff0cff0cff0c,0xfffffff0,0xfff0ff00,0xcccc0c00cccc0c00,0xffffff0033333300,0xc0ccc0cc,0xcccc0000cccc00cc,0xffffffff000000f0,0xfffffffff0fcf0fc,0xfffffffffcf0fcf0,0xfffffffffcfcf0f0,0x3330fff03330fff0,0xccccccccc0ccc0cc],[0xffccffccffc0ffc0,0xffff0000ffff00cc,0xff00ff00ff0cff0c,0xffff0000ffff00f0,0x3f3f3f3f3f3f0000,0x3333ffff3300ff00,0xff33ff33ff330000,0xffffff000000ff00,0xf000f000f0c0f0c,0xff0000000f00,0xf000f000f0f0f00,0xfffffffffffff000,0xffff0000ff330000,0xff00ff00ff00fff0,0xf0f0f000,0xc0c0ffc0c0c0ffc0],[0xf0f00000fff0,0xa0a0a0aaa0a0a0aa,0xf0ff0000,0xafafafaaafafafaa,0xf0f0ff00,0xffff00003f330000,0xff00fff0ff0000,0x3333ffff3330fff0,0x8888888888888c8c,0x4444444444444c4c,0x4444444444444040,0xccff00ffccfc00f0,0xff00ff00fff00000,0x555555555f505f50,0x888888888f8f8f88,0x7777777770707770],[0xccc0ccc0ccc0ccc0,0xf0f0f0f0fcfcfcfc,0xcc000000cc,0xc000c000c000c,0xf0000000f00,0xcccccccccc00cc00,0xfffffffff000f000,0xfffffffff0f00000,0xcccccccc0c0c0c0c,0xffff0000f0f00000,0xfff0fff033303330,0xff0cff0c,0xff00fff0,0xff0fff00,0xf0f0f0f0f000000,0xf0f0f0f0fffffff0],[0xf0f0f0f000f0000,0xf0f0ff00f0f0ff00,0xf0f0f0f0f0fcf0fc,0xf000f000f0000,0xf000f00ffff0f00,0xf0fffff0f00ff00,0xf0f0ff00fff0,0xf0f0000ff0fff00,0xff00000fff0000,0xf0f0f0f0f0fff0f0,0xf0f00000fff0ff00,0xcccc00cc,0xc0c0c0c0c0ccc0cc,0xfffff0fcfffff0fc,0xffaaffaaafaaafaa,0xf000f000f000ff00],[0xffffffc0ffffffc0,0xffffff00ffffffcc,0xffff0000fffffff0,0xffffffff00ff00f0,0xffffffff000f0000,0xfff0fff0fff00000,0xfff0fff0fffffff0,0xff0fff0fff0f0000,0xfff0fff0fffcfffc,0xc0c0c0c0ffc0ffc0,0xfffff0f0fffffcfc,0xfffffcf0fffffcf0,0xccccc0ccccccc0cc,0xfffff0f0fffffff0,0xfffff0f0fffff000,0xfffff0f0fff0f0f0],[0x3f3f3f3f3f003f00,0xf000f00cfcccfcc,0xff00ff00fffffff0,0xff00ccccffcc,0xfff0fff00000fff0,0xf0fff0fff0ff0000,0xf0f0fffff000ff00,0xffffccccffffc0c0,0xff00f000ff00,0xfff0fff00f000f00,0xffffffffffff00cc,0xffffffffffc0ffc0,0xffffffffffffc0c0,0xffffffffffffcc00,0xffffffffffff00f0,0xfffffffffff0ff00],[0xffffffffff00fff0,0xffff0000ff0f0000,0xff00ff00ff000f00,0xffccffcccfcccfcc,0xffffff00fff0ff00,0xffff0000ffff0c0c,0x33ff33ff33ff0000,0xfff0fff0fff0000,0xcccc000ccccc000c,0xc0c0c0ccc0c0c0cc,0xffc00000ffc0,0xff000000ffcc,0xffff0f0fff000f00,0xf0f000f0,0xf000f000f000f0f0,0xffccff00fcccf000],[0xf0f0f0f0fff0f00,0xffff00f0fff0,0xffff0000ffff0,0xfffff000,0xcccccc00ccccc000,0xffffffffc0c0ffc0,0xffffffffcfcc0f00,0xc0c0ffffc0c0ffc0,0xffff0000ffffc0cc,0xf0f0ff00f0f0ff0,0xaaaaaaaaafa0afa0,0xaaaaaaaaafafa0a0,0x3f3f3f00,0xccccffccc0c0ffc0,0x3f3f00003f3f3f00,0xcfcf0f0fcfcc0f00],[0xafaaafaaafa0afa0,0x5f555f555f505f50,0xafafaaaaafafa0a0,0x3f3f3f3f3f3f3f00,0xfff0fff0fff0f00,0xffffff000f0f0000,0xcfcc0f00,0xfff0fff0fff0f0f0,0xff00ff00ffff00,0xffff00ffff00,0xffffffff3f3f3f00,0xffffffff3330fff0,0x8c8c8c888c8c8c88,0x333333003f3f3f00,0x4c4c4c444c4c4c44,0xfff0ff00fff0ff0],[0xc0ffc0ffc0ffc0c0,0xccffff00ccf0fc,0xf0ffff00f0fff0,0xfff0ff00fff0f0,0xfff0f0f0fff0f00,0xf0f0f0f0ff00ff0,0xf0f0f0f0f0ff0f0,0xff00ff00fff0f0,0xc0ccc0ccc0ccc0c0,0x4f4f4f444f4f4f44,0x77707770,0x8f888f888f8c8f8c,0xfffff0f0ff00,0xffff00000f0fff00,0x8f8f88888f8f8f88,0x7070777770707770],[0x7077707770777070]]
def stop_P3 : List (List Nat) := [[1]]
def stop_D3 : List (List Nat) := decS stop_W 4 [0x21990d424919a4d4,0x19a4d429ec197429,658]
set_option maxHeartbeats 0 in
theorem stop_I3 : LevelN true stop_T 3 stop_D3 := levelStep_fast (nl := 0) (nx := []) (decH stop_P3 1 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_X3 := toC16 stop_D3
set_option maxHeartbeats 0 in
theorem stop_N3 : 4 = stop_D3.length := by decide +kernel
def stop_P4 : List (List Nat) := [[283,282,86,46,281,284,60,134,17,1,34,164]]
def stop_D4x0 : List (List Nat) := decS stop_W 32 [0x19f9a952319f9bb5,0x970d56231990d523,0xd52491990d46231,0x319f980d52491978,0xa6d0452319f9ab52,0xa4d56ec3197509eb,0x6d56e93197562319,0x491990dbb5623199,0xf9da524919190d52,0xf9523101df956319,0x5649197da523156d,0x3b6d1f95291957da,0x95cb509219590d52,0xd5092195cb52921,0x9ec195750921957,0x9164d8509e919575,0x50d5296197da56c7,0x296219cb579164d8,0x304e1dfc5]
set_option maxHeartbeats 0 in
theorem stop_I4x0 : LevelN true stop_T 4 stop_D4x0 := levelStep_fast (nl := 4) (nx := stop_X3) (decH stop_P4 15 [0x687302612350421]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4x1 : List (List Nat) := decS stop_W 12 [0x579ada523195a4d5,0x4da5091794d8519,0x753195f9da529d1d,0x4919784d5ec24919,0x1904529219780d52,0xb509eb04e1d529ec,0x292197bb50919783]
set_option maxHeartbeats 0 in
theorem stop_I4x1 : LevelN true stop_T 4 stop_D4x1 := levelStep_fast (nl := 4) (nx := stop_X3) (decH stop_P4 11 [0x29011909005034]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4 : List (List Nat) := (stop_D4x0 ++ stop_D4x1)
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := (LevelN_append stop_I4x0 stop_I4x1)
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 44 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[1,46,34,0,49,60,17,286,324,292,300,321,62,323,299,109],[290,3,307,318,284,282,319,47,306,35,320,288,309,314,305,315],[96,316,86,124,294,223,285,296,287,308,283,281,295,10,133,102],[136,293,7,289,297,298,272,134,302,265,310,303,4,304,301,2],[72,311,312,317,322,12,150,164,291,76,84,11,45,224,108,77],[13,313,9]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0x2491975249197bb5,0x15f3d7662319f956,0xb66c79d3d1086249,0x623197a96623197b,0x44d17866310f92a6,0x4d62919504da6093,0x2319575b62319578,0x957da66310c2d2a6,0xa62491917bb62491,0x3913c7862491957b,0x5a6249190480d609,0xa629eb104563100c,0x11a66ddc663100c2,0x854d609eb0a04563,0xd6ec23195763041c,0x9231957662319780,0x197ab6624919176e,0x9046631059fc6623,0x62a1d190466ec31]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 44) (nx := stop_X4) (decH stop_P5 77 [0x8ec0ca7a90dacaba,0x169faea101075910,0x9c909b982b791b0b,0x893b19597d919068,0xe96b303035b4b076,0xafcf9079a95b4b0,0xa8b099091a7bfa79,0x1299b792a090]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x2d04da66e9319046,0xb2a66310fb5a6634,0x900d3ad04866310f,0x4860930a04e1d60,0x623191f960939a6d,0x56975a6623101d76,0x2d662316970d6091,0x3169f9ab6623169e,0x69f9a9663197da52,0x966310e2d12e6231,0xc9d1046249120d7b,0x96d66e93169766e9,0x6623156d76623169,0x21957bb629219157,0x57a96091957da509,0x609215794d609219,0x1904da62310f9c0d,0x5a6793a1ac046649,0xb579164d84631697,2184860]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 44) (nx := stop_X4) (decH stop_P5 63 [0xb920bb2a16ab9b09,0x3a1eadb212db2acb,0x9fbcb8b090c9bbeb,0xc24200c27b802f93,0x6a0299395a44a190,0xc0b67a00d7a23594,354641]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0x60dfa62310f9b96,0x73b6292195757931,0x9ec195046092195,0x19504663d1d04da6,0x4579311a4fa609e9,0x93a104fa6793a11a,0x9cb6092156970d67,0x921569cb6292156,0x7b31076623105ad6,0x310fb667b3105966,0x462979d5d10466e9,0xc2310fb66c793a10,0x19576097b30a046b,0x60921501d7629092,0x23b6d1766e93100c,0xcbc9629231f9c966,0x9609e91569766231,0x2311acb6292311af,0x1d046bc2310c2d66,2396573]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 44) (nx := stop_X4) (decH stop_P5 42 [0x4910d01914082c13,0x9998a120d293cf92,0x94c52c9a5a037a38,0xa6b995c5c0404c3,109161]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 32 [0x3910f966231022e6,0x11d6623106ad6292,0x662311a74d662310,0x1569e2d667b3041c,0x11d62394910f9623,0x1520d11d62394910,0x9c962962169cb623,0x9169783b624931f,0x483b629219d1d046,0x5304e1d83b609190,0x22b310f960919178,0x5041c6234d310f96,0x90d5219579a5792b,0xd523195f9523195,0x6296219176231957,0x8b1046249190484d,0xa860910432e8667b,0x95049ada609eb044,0xc8679d3d10850d61,3163311]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 44) (nx := stop_X4) (decH stop_P5 52 [0x50d6c40d27c6c30d,0x3c498a014498958c,0xa10414492439069c,0xac152b1fb1bda9a4,0xd4a3bcd905ab99a,0x39c70d1c6]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x4 : List (List Nat) := decS stop_W 32 [0x62197523195780d6,0x4860942e1048629,0x319590dbb609eb9c,0x1579a63150f92a62,0xd60910494d86219,0x231915f962319159,0x916978667b3ea046,0x4da662169cb5aa0,0x992d04d9d8629619,0x9784093904e1d860,0xdc962315cbc96091,0x2d24919576231511,0x190468924919576d,0xd635041cfc6ec249,0x41c62d6395041cb9,0x52e6231506ad6250,0x623151a74d623150,0x3151acb6631957da,0x480d623153ccb62,168473]
set_option maxHeartbeats 0 in
theorem stop_I5x4 : LevelN true stop_T 5 stop_D5x4 := levelStep_fast (nl := 44) (nx := stop_X4) (decH stop_P5 50 [0xab01a3a8c17cc80d,0x90dc953b6a0bacc3,0xc8a3a0e9695e96a2,0x29a9d9049243906b,0xaa5aa519eb59ac7c,14424617]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x5 : List (List Nat) := decS stop_W 5 [0x505ad62921904bb6,0x72e62315062e6231,0x793a10450d623150]
set_option maxHeartbeats 0 in
theorem stop_I5x5 : LevelN true stop_T 5 stop_D5x5 := levelStep_fast (nl := 44) (nx := stop_X4) (decH stop_P5 3 [903209]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := ((stop_D5x0 ++ (stop_D5x1 ++ stop_D5x2)) ++ (stop_D5x3 ++ (stop_D5x4 ++ stop_D5x5)))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append stop_I5x0 (LevelN_append stop_I5x1 stop_I5x2)) (LevelN_append stop_I5x3 (LevelN_append stop_I5x4 stop_I5x5)))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 165 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[1,0,2,3,10,34,17,11,12,13,7,45,5,6,24,35],[47,50,8,49,46,16,61,32,4,96,87,53,36,9,23,62],[72,76,75,14,27,83,52,19,117,51,300,18,116,55,84,103],[77,190,342,115,331,40,334,347,22,420,37,441,282,122,298,313],[287,312,290,329,409,296,310,21,85,297,303,389,308,372,337,393],[348,102,359,360,79,425,391,108,322,185,25,429,299,204,365,309],[401,311,286,125,340,336,68,445,294,437,326,281,289,410,159,307],[351,284,295,315,321,323,327,109,325,415,374,366,381,149,335,370],[397,373,33,378,384,63,292,363,361,355,367,169,368,318,90,60],[388,266,107,428,438,436,20,129,301,320,376,314,424,405,406,264],[430,431,432,28,433,302,353,343,285,407,408,392,283,306,288,293],[233,305,349,440,195,330,188,317,304,319,412,333,316,423,15,382],[332,184,324,255,395,387,357,338,165,350,390,394,369,371,121,422],[124,345,414,386,385,375,291,402,416,346,364,339,254,352,419,403],[341,354,38,380,186,356,344,251,421,86,400,418,399,396,120,222],[94,426,439,101,148,133,383,427,89,97,135,118,147,269,176,200],[252,150,134,362,247,138,379,73,358,106,141,377,328,202,273,180],[221,276,71,443,444,413,398,136,434,178,26,411,191,163,417,261],[435,205,29,263,267,442,64,404]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0x9195762355d19576,0x987aa09310787239,0x310db5a6aa093105,0xc5d5a66310db2a66,0x6d0930a04876310,0x10487aa0930a0487,0xbb762319176096c3,0x6249190466231904,0x42d0476231904a97,0x66236fd104762319,0x211a48a72eb49104,0xca70939044a86296,0x919504da623157c9,0xd4b97238c2c50470,0x3104850d72491020,0x8a72962107a8a779,0x1957da629621060d,0x7f0d7231957ba623,0x723150785d723150,0x15079a723150762d,569]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 165 [0x5e4d50505050e4d5,0xbdfad66a0c505050,0x34931f4d41d31d20,0x1d1bd00a40a51d49,0x58a05d696162bd75,0x58a71d58a61d5b9,0xd91df981d190191c,0x1d4c03bd3c192ca1,0x90191c04c05c15db,0x5d78cb9497cf96c1,0x1b9904b407797792,0x96596145d59635d0,0x9cc1dc97375b82b5,0xe1d09d1d0ac0955d,0x1d65d53bbc5065d4,0xc1d53b12d502d3bf,0xa59a59a59a59a59a,0x4a838353bcc4bd59,0x6bd05bd]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x7a5d723150772d7,0x72315059f0d72315,0x5962d7231505985d,0x239150599a723150,0x59fc7231505972d7,0x2315059a5d723150,0x504fc72491904bb6,0xd779315045a77931,0x5042a779391504b9,0x7b2150462d779391,0x5045b77b315042a7,0x72315047fd7239d1,0x50472d72315048fd,0xa709317c986252d1,0x9313c7862491507c,0x4d9724915059ca70,0x215049fd662381d0,0x11a4860931e0d486,0xa0466311a4dc6293,0x862eb3a10462eb30,0x293a11a4]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 98 [0x5d0190197bddc04a,0x102c8bd022d195c7,0xd109ea3ea1285d12,0xa06a0ecb5d1a5d95,0xa034afc56aa96a06,0xc901c90300d632d6,0xd998b1010a10a10a,0x590998b998b18bc5,0xb4010d590390594b,0xad5d10a10a1b9904,16845328]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x311a48679d3d1085,0x319753044a83b609,0x7b5d7631075a662,0x786631072a62315,0x609310783b709391,0x5059b5d76310595a,0x59866310592a6231,0x93105983b7093910,0xd104866310475d60,0xd7ec231950470951,0x3195047623190480,0xab76249191047e92,0x663104da66231904,0x92b1048663104b7d,0xc7d6e92c9d150470,0x86639104dc663104,0x79104a0d62939104,0x4afd663104fc629,0x930aea0466a1d1]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 202 [0xdf5d0940e5d405a0,0x16116dc901c90406,0x58a36d696161626d,0xafa8a46d5b912dfa,0x39239339339042d8,0xab3ab0ab3833939b,0x52d352d039bd356d,0x20d36a600d36a303,0x6d41d341d4934936,0x39636376d376d036,0x86dc93c930349393,0x93191c96d781d75d,0x62da6da1d46d81d1,0x90191c030d72d26c,0x3b6dc9373261d6c1,0x7c6d10491013125d,0x4101410104939339,0xd5a21410140141b1,0xc39139214925a2ab,0x2099d6d4921391d,0xf98908904894]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0x854d70900d0a0486,0x9390a04860930a04,0x483b70900d104860,0x992d104860930a0,0xd104862900d10486,0x7609399c048609e3,0x231069d472315f3d,0x6947bc23104b476,0x62a1d1069476e931,0xbfd476231056d47,0x728b164d8562a1d1,0x7a5a624919104bb,0xa2a663107adc6631,0x66310e5d5a663107,0x101d047631060ddc,0x9766231697a97623,0x63104b42a7624916,0x4d9d8763106945a7,0x7623169f96093ea0,0x95d5046623104e9d,31033]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 150 [0x6d3593710d597597,0x10d597597f6df92e,0x5905905920935937,0x141b14104046f910,0x7d0904f901410140,0x33b3bbd361617d10,0x8c79aa6cbb382d3b,0x6daa8c797127d7aa,0xde5d49449419494d,0xab27a17a27aa2d92,0x97a27a239339137d,0xb2dc2d191b2d27a9,0xc30d0797cd2da9bb,0xaa893939b0790793,0x36d05de2d798947d,0xb6cb6779e2df2d79,108]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0x1569777b235041c7,0x722b315d7d77e923,0x31504712d2312c04,0x741de9315047cfd2,0x1d04b47dfd231504,0x7231c1d04b47231b,0x915047793995041c,0x6e93104f7d72e7d4,0x520d776231697ab7,0x23150efd47239491,0x915762b3d1506947,0x476a623169770921,0x310f9ab629219150,0x569772962310cb72,0xa092156977290921,0x89d7296231074d7a,0x30a059a967b23150,0x4a9709219504bb72,0x9150f3d470921950,0x504722b38c504724,0x230a04b96e92ffd1]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 116 [0xd0bb62db5d67d57d,0xbd4985d267ba3940,0xb27d77d19c6d1aac,0x79ba39ac061df2db,0xdb60d5050d5087d3,0xd6905a970d5a903d,0xa7d1a21a0db9b597,0x7df2d1a21ab7d269,0xd6a80d2913dc7d2a,0xce7d30a906b23dd7,0xa17ad933d493ba90,0xa2bea43d3493f7d4,0xda1d2c753df996de,0x50df972dea0ea43,0xf94bec1999182d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0x3104b9623a104b96,0x772e8d1504b9718d,0x2315077231f1d569,0x5977b2315077c3d,0xb23150597c3d2315,0x504724919504da77,0x24919504ba7ec231,0x3150477922b15047,0x477b7931504779e9,0x2d1504762319d1d0,0xd70931404d86793a,0x9157c977b23150a9,0x472310f9a962394,0x62317c97239498c5,0xac97231575bc9729,0x7709219575231579,0x2311a5972962311a,0x4da6292195046296,0x92195043b763190,0x100c709e91506947,435747]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 125 [0xd3830991ec09914,0xcb1df1d5c7a0d4a9,0x7120901cc57df919,0x18d08d19378cb91,0xa21a04591c9089c9,0x2d1a21a28d269ca1,0xb0d63d38d58a2cad,0xa0fa53d5087d048d,0xa73da9eb23d0c0df,0x83d0fa70d5a9c1df,0x2a033d6908a13d69,0xc4c0902a2c058deb,0x8d3b6d12dc919309,0x9d0d70d93d7b68d0,0xdca19ca1972d40d0,49]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0x10f9d729623100c7,0x962311a66d729623,0x107724940d150772,0x7bc6231077296239,0x15011d72393150f9,0x24940d1505972393,0x1059729623910597,0x231950484d7bc623,0x93104723195045b7,0x46793a1045296c7,0xc679310477931c1d,0xfb7298979310476,0x2962310fb76a6231,0xad7296276d1047,0x62311a1ad7296231,0x975a72310400e629,0x723156975b723156,0x486d7292150486d,0x92150494d709215,0x31060d66e93107a6,0x6793107a62979]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 129 [0x292a494ca2aca2a2,0xde97913d83d4292a,0x2a5aa3d39fcc5d78,0xd29692939dbdda02,0xda8de0d98d88d2b3,0xdcc3d49c8d024ab8,0x904016d3de8dd8d,0x6161616160e1de3d,0xe919a2de919e9191,0x919e91975a7ae919,0x5050998b2933d7ae,0x76b02a6bd3df0d9b,0x91d9f3d209f8de7d,0x1d909d1d91d910bd,0x92d921d91d92d90b,45]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x31010e6bc23107a6,0x20e6623107afa762,0x6231060dfa762310,0x91d7231508d7ca7,0x9215697a976231ac,0x107c0d76e9310760,0x5966231096d6623,0x6231059c0d76e931,0x104fa72979391046,0x9767939104629793,0x310fbab762310fbd,0x4662378d04d9762,0x629793a104667b31,0x15042a709793a104,0x4723150430e712d3,0x9219504729621950,0x4741d315045a7290,0x12ad0470921501d0,0xa462931ac0487623,0x23100cd972979311,6]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 144 [0x2d92c939da119dda,0xd6a04d13632d91d9,0x224d2050da940d14,0xdfbd224dbbebd24d,0xdda2da39dda29d90,0xa0d49c3d49239d77,0xd091095a15a1415a,0x1415a49d09d1410c,0xe9219d412091095a,0x1a0d90df3d19e919,0x40b14069d67d59d,0x1089d179d010d5d1,0x9dba300910904090,0xa23d009058d2ab99,0x17114d0090ea43de,0xd49d101d101d101d,0x2919290101]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0x40e047623100cab7,0x6bc231032d476231,0x1a4fa7623191d82d,0x76231ac482d76231,0x3ad0487631ac04dc,0x930a9c04870930a,0xc0487293a1ac0487,0xc798b10487093a19,0x4870939eb104876,0x9344d1048729319c,0x76b7093a6d104870,0xb7623107b9762310,0x31059b9762310596,0xdb6623b6d104762,0x762310fba976e931,0x31ac047293104fa8,0xa87623104ad62979,0x63104fadc763104f,0x44a870930a041c87,0x93a104fa870930a0,0x93a1044a872]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 90 [0x9da4234d19ca19ca,0x92e6df9299719912,0x5de3d14161779d1f,0x141752d591591cdf,0x6107d7689165932d,0x3d88d390da9d6931,0x9134d2138da0d49c,0x914172f3d19e919e,0x4df6d5944d99712c,0x161789d15974]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0x4fa872931044a87,0xe76231f9c960931,0x31560e0472315045,0xd42a7623100ca972,0x6231ac1a47631032,0x569760939103c487,0x7092156973b72921,0x6945a762310c2dd9,0x24915697ba709150,0x10f9d976231070d6,0xe2d6292310f96623,0xe662310cb662310,0x76231080e6623107,0x1090e6623b0d107a,0xd662326d107a7623,0x31569f9623156970,0xa0e72391504b8d72,0x231504e9d7231504,0x487b2d093ea0487,0xb1d5048a7aa093ea,33]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 119 [0x9e2d69b9d6915917,0x39ba54d63d1a54d6,0x9ab234d19ca192cd,0xdc9d790989300d15,0x79a90796bebdb0d9,0xc8da920d370d5b30,0xddacc2b82d3f0d72,0x292e9dc2dda2dae9,0x3d63d29d92291a69,0x80d2291aa3d29698,0x2294cd297d323cd3,0x92f9d48d2922980d,0xcd2d91d92d92c921,0xdc2d0ad1ad9a0ad5,0xd2d3ad2ad64d7904,698489]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0x9106948709169785,0x4a76239916977aa0,0x249310f9623507a9,0xa94a7231520d7b97,0x96210486d7235059,0x91c7793504a91c72,0x3504b0e4a723504a,0x4d86231ac51a472,0x23504b91c7093ea4,0x8d15762319c51a47,0x7b97231501d7623d,0x491059b972394910,0x852319d1d5047239,0x39c0e15047091904,0x15777b28b1504779,0x7231b1d507762319,0x1d50597231c1d507,0x7231c1d50597231b,0x5091d72491504c8d,0xe7296216976231ac,0x231504d0]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 112 [0xca96cdc0d60d6a0,0x292a99bf8d30c20d,0x21ab3d296964d74d,0x14ad72a6bac08a8d,0x890a890a890a890a,0x8cda9fba97cd1aa0,0x9acb8d014db9b2d0,0xc90c9a5d9cd15d3b,0x1ea11dd0df909c0d,0xc502ad84a69d1617,0xdb59a5b908a30d7,0x3aba6bcd82bacd39,0xf9dc7d791683a82b,0x796b42d71d8a]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0x4850d7793e0e1046,0x79395041c6798b10,0x1957bb623504f0e6,0x91786231957a9623,0x1e6791504ca6231,0x52923157c9721504,0x923151a772491957,0x3c7709239153c772,0xaa23153c77292315,0x910472923151a597,0x2923150f9d729621,0xc72923151a66d7,0x29231500c76a2315,0x3150770922b15077,0x7709e9315077b2d2,0x3107f0d729239150,0x1507762312c07762,0x70922b150597bc23,0x150597b2d2315059,0x2923915059709e93]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 137 [0x6d7be1d5ad61616,0xccd6ad6195d67609,0x506adbc86d505dcd,0x4d053decd91d22d0,0x2d9a09a1ad84d9a8,0x7ad550d7c084d56,0x3d193d111d60d505,0x8ad8fb8030994d19,0x1da4db93c22d0fc0,0xd800d630b4d8eb0f,0x27271d0c4d8fb09a,0x878d3a79b4d42984,0x6a4e984e98e98e9,0xd02a0fb240d4a383,0x94a30fcd393693d4,0xd4d02b4]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 32 [0xc05976231059f0d7,0x7bc2315059762312,0xd150476e9310499d,0x29231500ad729276,0x50d72923151a1ad7,0x7931048729793104,0xd76c7939150476c,0x93104ba767931045,0xb789793915047297,0x23150fb76a23150f,0x4870979391048729,0x97b310487aa79310,0x4a8709276d150470,0x3a2d10487093ea04,0xd7292315074d709,0x9621904623195048,0x486098b10483b72,0xd709eb1504609eb1,0x3150cb7092315070,0xda70923150cb7292,0x49107a8a76319504,98]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 122 [0xaaaad3aba3dc0dd,0x10a29c4d0b3a83a8,0x5ad0994d6e3d7b09,0x83a8aa27b9939091,0x4d10910b3a83a83a,0xc4d491aa717151d9,0xd2a5cbc82b81dd7a,0x5a2a5abad2abad42,0xd2dd7a6d18d68d4c,0x1b141410df94093d,0x40245d17d0cad404,0x4d101b101010cad,0xb29b4dc9d0bfb4dd,0xd02d00b299add7d0,0x7a9c7bb1]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x13 : List (List Nat) := decS stop_W 32 [0x57bb7623107ab4d7,0x7724919157623191,0x9491059762394910,0xb762b3d106947623,0x23ea50476239910f,0xc7231049bfc77b,0x72156979a6623991,0x9310fb76239310f9,0x860992dea0486624,0x49317c970939ea04,0xc2d76a2315697762,0x1e23150476239310,0x1504721915049a71,0x91069483b721e23,0x31978562493100c7,0xd31077622b310772,0x97622b3105976234,0x95d50476234d3105,0x76239310fb779399,0x1569770929915697,561737]
set_option maxHeartbeats 0 in
theorem stop_I6x13 : LevelN true stop_T 6 stop_D6x13 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 111 [0xd92d0fc92d5085dd,0xdb3ddb0cc21db930,0x59d2a2d37920206d,0x90a979a979231d39,0x969297973d03da97,0x8947a29d56d2a3d2,0x247d890890489404,0x9890890489404894,0x6d25dad874d02890,0x9209d0d20d303d06,0xfa07adfa080dca1,0x69b7d06928dc0dfa,0x21df0da90537d20]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x14 : List (List Nat) := decS stop_W 32 [0x10486092344d1577,0x9662393100c70919,0x2310436d72315f9c,0x47d2d2491950476,0x8c5046b789249195,0xd8a7238c504b9723,0x1507a8a729215060,0xd72315031eb97292,0x505979d723150746,0xa6231505946d7231,0x2310441e735044a5,0x51eb97231504ad66,0xb623150e2d623150,0x23150f9d9723150c,0x95049a62315011d6,0x9d7292151a48a721,0x3104fc87631042a5,0xc97093104e1d8709,0x9315075a723157b9,0x595a76315072a70,37653]
set_option maxHeartbeats 0 in
theorem stop_I6x14 : LevelN true stop_T 6 stop_D6x14 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 106 [0xdf90960dc906332d,0x69f4d229192909d0,0xd1ab0d6964d69b9d,0x4d4a49b0d69b0d74,0xe0d8e0d421de8d7a,0xa284a43ba3a37dd8,0xad298dddad383a83,0xe0d291a69292d9d8,0x3d0b90094ba9dead,0x9aad59055d090097,0x4d16d717189597b9,0x26d35d2626c94264,0x998d4af0d3239ead,52]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x15 : List (List Nat) := decS stop_W 32 [0x475d763150592a7,0x97631504da709315,0x1504ca72310461eb,0x789791504ca76c79,0x53c73b7224d31507,0x47224d3150597231,0x591d82d623152ad0,0x4623151a4fa7231,0x7231500cab76eb31,0x231957623151a44a,0x19576d2d23195766,0xd7231507c0d78923,0x59c0d7231505954,0x47230aea05962315,0x310481e72315071e,0x91e762310458d762,0x7792b15046231504,0x1504fa7231504a1e,0x41c7793910486793,0x940d150467939150,7]
set_option maxHeartbeats 0 in
theorem stop_I6x15 : LevelN true stop_T 6 stop_D6x15 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 106 [0x9929839dd809ec0,0x8e98e91b101014b4,0xb991d53adb969b9,0x9bc502db90b98a3c,0x5ba4dadd50ebb90b,0xb21dbdd55bd8d505,0xd4dcdd55bd3d5055,0xa803f7d349ba3a4a,0xdd01049101954d8b,0x4010111d1494add,0x1d1cb11d1cb67109,40125]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x16 : List (List Nat) := decS stop_W 14 [0xd1048623a10465d6,0x7aa098b1048779e3,0xa12c04679310483b,0xc1e6231504b1e723,0xe723104d1e623104,0x5f1e44a7231504e1,0xa72315011db97231,0x507afa72315060df,0x2315002eb97231]
set_option maxHeartbeats 0 in
theorem stop_I6x16 : LevelN true stop_T 6 stop_D6x16 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 24 [0x9090405a03999039,0xa99039091d1dedd5,0xba99d023a]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := ((((stop_D6x0 ++ stop_D6x1) ++ (stop_D6x2 ++ stop_D6x3)) ++ ((stop_D6x4 ++ stop_D6x5) ++ (stop_D6x6 ++ stop_D6x7))) ++ (((stop_D6x8 ++ stop_D6x9) ++ (stop_D6x10 ++ stop_D6x11)) ++ ((stop_D6x12 ++ stop_D6x13) ++ (stop_D6x14 ++ (stop_D6x15 ++ stop_D6x16)))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x0 stop_I6x1) (LevelN_append stop_I6x2 stop_I6x3)) (LevelN_append (LevelN_append stop_I6x4 stop_I6x5) (LevelN_append stop_I6x6 stop_I6x7))) (LevelN_append (LevelN_append (LevelN_append stop_I6x8 stop_I6x9) (LevelN_append stop_I6x10 stop_I6x11)) (LevelN_append (LevelN_append stop_I6x12 stop_I6x13) (LevelN_append stop_I6x14 (LevelN_append stop_I6x15 stop_I6x16)))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 526 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[0,1,3,2,5,10,6,8,17,7,4,16,23,11,12,14],[24,19,20,33,13,21,9,18,27,40,34,26,61,43,15,90],[37,52,31,50,64,73,47,68,28,59,99,36,35,29,53,56],[22,75,25,32,51,81,104,55,42,70,63,45,89,97,30,38],[372,106,145,80,54,156,185,113,58,118,101,487,790,95,85,98],[107,782,77,141,123,376,159,132,713,76,94,657,664,642,578,121],[148,71,116,79,120,100,84,389,401,550,569,138,349,779,660,130],[350,780,354,781,667,355,402,404,371,333,601,352,128,357,388,39],[380,582,603,727,427,143,512,459,434,655,513,662,516,520,700,701],[712,468,728,203,131,189,171,88,49,165,135,117,192,126,213,337],[359,282,294,422,303,305,563,283,284,602,291,463,464,793,497,758],[759,351,659,498,160,300,334,444,707,312,760,761,356,178,666,152],[336,318,364,293,426,367,370,792,304,797,328,374,335,353,358,413],[348,410,415,471,395,285,396,340,534,560,754,115,379,711,577,385],[299,41,718,347,421,696,739,461,606,112,528,403,581,451,631,425],[436,730,470,757,721,654,172,656,476,723,661,663,481,360,368,677],[342,343,440,441,524,618,619,462,465,621,579,477,482,687,308,339],[502,504,558,430,431,553,555,554,556,181,673,638,604,607,699,643],[234,624,210,646,645,647,768,125,122,144,219,640,773,639,720,776],[735,236,778,235,281,400,306,298,398,287,399,341,543,564,346,570],[289,599,795,681,295,365,366,649,702,329,767,510,625,320,769,627],[742,762,763,309,315,310,316,176,311,317,456,220,725,408,217,672],[676,313,319,705,314,321,331,330,469,688,363,414,411,397,286,575],[187,377,383,526,547,568,549,690,680,381,689,796,332,387,338,419],[438,420,412,527,416,531,390,485,744,437,129,262,406,716,174,532],[302,540,542,240,737,472,506,83,473,508,183,511,576,741,228,743],[445,447,326,382,345,384,496,442,446,448,207,168,418,453,452,610],[297,458,433,736,491,562,492,507,509,435,530,752,301,386,541,466],[467,794,161,658,585,154,665,307,449,695,324,48,478,483,505,539],[443,246,211,521,522,592,600,685,584,722,428,580,724,260,785,169],[668,574,518,486,489,675,726,514,517,230,613,571,529,731,536,537],[523,545,566,583,460,590,218,684,479,197,733,551,714,708,559,214],[595,629,275,593,617,277,616,626,628,417,193,636,641,738,804,678],[746,679,805,732,119,216,729,142,637,322,292,734,753,612,772,644],[648,706,719,652,774,653,615,775,750,201,238,674,490,766,703,709],[799,800,692,158,771,630,457,697,777,424,394,229,710,605,698,594],[243,801,691,196,787,609,250,108,791,635,215,157,493,682,69,199],[147,407,633,200,153,572,455,362,544,288,378,565,525,344,546,567],[755,191,391,533,439,369,280,423,296,573,65,202,91,474,393,704],[409,623,327,480,323,179,279,614,231,494,237,557,499,475,495,548],[634,586,429,587,432,515,717,589,503,535,561,519,373,392,375,257],[500,501,538,552,227,756,715,248,180,588,591,239,611,632,208,802],[764,82,786,670,241,361,651,671,748,693,749,686,206,57,789,765],[232,290,163,608,650,798,783,770,205,212,683,784,598,405,253,173],[745,194,167,803,751,694,806,450,270,454,788,747,669,596,620,484],[597,622,325,488,740]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0x19504762381d1047,0x823991950472355d,0xd1504762310694a9,0x6b76210497d6231b,0x915020d48215041b,0x48a76310db862394,0x76a6310487296210,0x63104876a631045a,0xd9872963104dc729,0x290931048728b104,0x7d1047aa09310487,0xb8623191047623a,0x15048a8623142d04,0x92491504ca889249,0x42bd762b3d310478,0x2315045bc9823150,0x65d872315049ac98,0x315045b05d823104,0x5a7231504ca05d82,0x72315072a7231507,0x2312c507]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 393 [0x9675d2021665d262,0xd09212092092bed0,0x7a21209209209285,0xb9e1d091090ced09,0x848484846995df1d,0x1416414146396396,0xab093093b5d10a5d,0x397396b53535ab09,0xdded6bc5d300f393,0x3639a03496939ee,0x9023202030310096,0x3903032020fdfed7,0x1303050353bb313,0x3d5d04303101009,0x151fd05010130101,0x134fd03fd1012fd0,0x141470d4141470d,0x5fd0105bb0510539,0x6fd0aa12d002d501,0x3afd9fd08fd7fd3,0xd50379f5de5d400f,0xb90aa7901029006,0x11917aab7a10500f,0x3927a16d29101619,0xdfd229239cfdbfd2,0x101049239efd2023,0xffd63197fa669610,0x212ab23204920290,0x10597b26d597b27b,0xd144a41436d15910,0xd1414cb41414cb46,0x4b24a908a900e022,0x4242424342342592,0x92ec66d32d24256d,0xa2ec2ec20a42d2d,0x41414140a86d276d,0x4352d496d1]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x1507ca72315075b7,0x79a7231f1d507723,0x723150595a723150,0x50592a7231ea0598,0x5b72312c50597231,0x315059ca72315059,0x99a7231f1d505972,0x23150475d7231505,0x4da72399163d047,0x4862491069472315,0x504b7d76a6231069,0x1d7231504f0d7231,0x150485d722b15042,0xc7d723150462d723,0x2391504dc7231504,0x504ba72315043bd7,0x72315044bd7f4d31,0x95d504779315049a,0x7793150450d77931,0x50465d77931504ba,561]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 478 [0xd372d10ee93262d3,0x6d32a6d26d62d362,0x72d30ed95920ea9b,0xa9b6d3ca92a93ca9,0x9d6d600fc6da9b6d,0x424e6d24243c23ca,0x3831899283838242,0x2626807d3f6d36d8,0x7d292d62682d2e96,0x9ab0960980d2091,0xd2622b2616161091,0x37d227dec20a26a2,0x7df947df947d990a,0xc40eb2d357d1fc14,0x2d50ee962592596f,0xd60ed9a967d6236c,0x967d4ca92a92a9c2,0x264c24c77da967da,0x28686870e2e92626,0x424887d686861899,0x90980e75d2424246,0x202d929190919091,0xd090adfd90e20a29,0x9161a7d97d700fd2,0x27a09b7d13913910,0x9e2d109800f2099a,0x2025c2025c2f925,0xa19059259f90c7d2,0x7019702b0ea0e70f,0x97f9759717167171,0x7fa75a707fa74b75,0x59e0e59f9d0ec0e,0xe001ef0e6906905c,0x7d3202fa323690e0,0x1f2d71715717102d,0xd646474242464247,0x2025a2c926c64690,0x11e039015025a2fa,0xb821e801010101ba,0x898e9821e8898899,0x31e8bc8bc900f808,0xe8ba8898bc8ba8ba,0xba0a8951eba8ba41,0xaa9bae7d0aba490,0xab9baf7d61e0a51e,0xa60ba0a36baa0d0,0xa60aa9bae7d0aba,0x141460ab9babc71e,0x14cb141414cb414]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0x5045bd72312c0487,0x9a72391504ca7231,0x91d6d50472391504,0x504723150472d723,0x15042ac0d82316bd,0x4a5d7231504fc723,0x82315047bd723150,0xb35d8231504ca25d,0x9381d50472315045,0x4823902d1504723,0x1504ca78923113d5,0xd723918bd5047249,0x9bd5048093104887,0x5b80931078689231,0x31507ca889231507,0x598663105986892,0x8923150595b80931,0x4b48892315059ca8,0x31504b4830d23150,0x694862319046240d,0x10461d0b8e923150,1571]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 278 [0x1414cb08d145a414,0x9169169156914cb4,0x990202990206916,0xf1587d07d09bea,0xe99b0e90ea05ea0a,0x594b59c907490490,0x9091e81e0b05ac90,0x79d9202027920b0c,0x4d94594b40218dec,0xa1e40e404d9404d9,0x94b04f90428dcb47,0x519c1eb1e6906905,0xdd1e1191191191,0x191619110de1ea90,0x9891901989191191,0x300909b024919891,0x70c9702077dd6d30,0x8298298040404e94,0xc98082918b00f829,0xd03d1bb1bb10c9d9,0x148de5d823d38d13,0xd16161628b0d2323,0x8df5d843d133d133,0x453d768d42862615,0x7a78d29c00f040a0,0xf19d00ff1e2939,0xe88d492902e3929e,0x1d694998d22e6912,0x102010a8d49e]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0x1504abd7631045a6,0xd722b3150d7d4823,0x1504cbd7231504bb,0x31048663104dc623,0xdbd7231504b5d729,0x231504ebd7231504,0x2104fbd6631042a6,0xa0486631048ab76,0x486293a10486093,0x8615d310486093a1,0x9310483b70939104,0x488923123d50480,0x504f0d8aa2315c4d,0x923150472d889231,0xd98892310cd50488,0x10694ab8623104b4,0x76231069461d8623,0x37d6b7231045b10d,0x823151cd04721504,0xc150486231507a8a,149816]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 413 [0x6242624246263d24,0xb8d646492d6232d4,0x424202620e2d2c8d,0x819086cf90624262,0x717f976c7132e8fa,0xd513563035980371,0x1539535303f2d1d8,0x9d0f8d7ce8d15bb5,0x90690594b59f9350,0x424242424c2d72d6,0x2fa242fa20242c92,0x9519d7907990d279,0x927986d29dd97907,0xe29d7907990d37d7,0x2090d252e7907942,0x72e7907990d2062e,0x3d46396396079079,0x4040409414094646,0xf82e151c0d5046,0xf53210f110f010ff,0x410f15bb5120d310,0xe535610f0510f92e,0xe0b2e73d15120da2,0xd212514a1515c5c2,0xed2e73d2549daa39,0xdd0d30df2e7c05e2,0x2d0d52d0d43d5223,0x212125d0d5d0d525,0x9daa52059d229229,0xf029025c079d2026,0xd0aa029129505710,0xd23e13e0aa03e089,0xaa099d810f58d48,0xc9e1e04902492a9d,0x2033ec93c93c9769,0x53d09143e0fa02d9,0x910f097a1ca65d6,0x69cfdb9de1d7a17a,0x699a2daffd1a10f2,0x941419453e19429a,0x3030324242424241,0x19e9d0d9d53ac9d5,0x804989040d]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0x5049b82e7d315047,0xd2315049b8e9231,0x40b8202d3104873,0x2b31504cc8e92315,0xcd8e9231504f7d82,0xa0598630d2315042,0x504823ea5059623e,0x935044a789202d31,0xa8231503cd45b823,0x520d772315008d4c,0x2d231504d9823931,0x4ca8231504b42a81,0x33d315048231504b,0xa82315049b5a8892,0x6945a82315049b2,0x623142d069482315,0xb5a8231506945b8,0x62491040b7231504,0x504a9824cd315047,0x23995044a741d231,0xbba8249150694ba8,0x9915697724915040,35]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 253 [0x863e89889f98898,0x1010601010828d9,0xe90e92912917291,0x922d87599973e049,0x83e697bc10fb10f6,0x6180d677b2769809,0x109fc091610916ab,0x19b97e961609fc09,0xe720808080849087,0xe92d10f272769820,0x912e92e9f9d21a5d,0x10ad4668d4193e5,0x10f02ada3e1ad22a,0x7197697a90b3ed9e,0xd492424012030420,0xda3ade2d2c3e4256,0x1d3e69bfdda1f10f,0x69e3ea6d2a0020f,0xd910910910490e92,0x1710101009109109,0x92a71718971f9789,0xd098de0d22e0910,0x20202d9202e0d09e,0xe94ad83d4904ef3e,0x3d18b185d1a14e37,0x3d56df0d24e124e9,26]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0x2191504762316976,0x86239491504cc809,0x3104b988235cdea0,0x8231504c4a0d8239,0xc9a0d8231504c49a,0x31504c9ca8231504,0x47092150694a982,0xc504cc8239491a3d,0x6296231482d72312,0x6cd049a8091048a8,0x472393157c972315,0x22d1504727cd3150,0x4723938c5047239,0x230a04a9628cd315,0x2310db723a1041b6,0x5d72962310db76a6,0x231091d76a62310c,0x46296231ac048296,0x22b31507723a8b10,0x9310787e92315077,0x30d231507723]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 375 [0x1d78d16d34e3b01d,0xdb01db9db7ddadb0,0x496ad291db5ad01d,0xeb3d8ad29497ad19,0xd4929b99ad19b944,0xa64a6163e7120fe9,0x71956564a6560964,0x25a125a20575c3d5,0x16a10197b6a1015a,0x4e8954ec6da90a92,0x17add3db9a8d8916,0x974e805901717157,0xc01c039029039109,0x94e3984e0220f01,0x5320f589d1510392,0xba019b9aa19b9151,0xe1ae91ae91aa4e50,0xae9aad1a4e9e3da4,0x91191f919411ae91,0x490490490e960e91,0x892898b4e2e9d86,0x9cc4ad94ad988908,0x4191cc109109f3dd,0x8c15120d8c1cc4a1,0x3e4e029d4e0c4e3,0xb05e0f4e3c8d0303,0xb00c00c07a07a306,0x262530379015e036,0xf6260fd26202623,0x2c07a07a06bd9042,0x560679025e6b84e0,0x1939094e35e25e8a,0x8c58c15153fdf8d0,0x932e1991998c520d,0xe04d31cad99bad15,0xad88d99dad3dadc0,0x9ead3993214d399d,0xc3d212993f0e04de,0x121211d21212c3d2,0x3ca999a99923d212,0x99a999b1e52d4]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0x596b8240d315077,0x22b3150597239915,0x105987e923150597,0x730d231505972393,0x310487240d315059,0x47c3d2315047251d,0x2b31048729cd3150,0x15047acd23150472,0x723d5d1504779239,0xa0487200d30a048,0x87200d3104872393,0xd3a10487292d3104,0x862393a10487200,0xe3d3104872d3d8b1,0x5047200d30a50472,0x200d31504723930a,0x15047200d3a15047,0x25c31a3d0472393a,0x1504718d39315047,0x9823949150777b23,0x23931507b]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 406 [0xfad0a25920a99299,0x2bf9992129945e24,0x1bd991990bd12bf9,0x62592596d0e24d31,0x24de92bd6996234d,0x55e255e21299601e,0x2bf99943d2121212,0xc1eb2dd94ca92bf9,0x2b2f999a94ca9992,0x929965e2d90a3bd2,0xe75e4bd210920920,0x19740759274f9785,0x25c02f9242741947,0xbd71716741712020,0xeae99be95252525,0xea7030dea4944dea,0xab9baeaba6bdea9b,0x9bea4ea95e0eab9b,0x2525202fa2023232,0x82e25252525257bd,0x5252525257bd2525,0x25252525252539d2,0x75a5e7571517573d,0x7592e757151758bd,0x6167c757151758bd,0x9b5e616161520f61,0x7917917917917917,0x21219bd212c92c5e,0x91c921219bd212c9,0xabd71517c91c917c,0x17171abd71517171,0xc91c917c917d5ec9,0x6ef5e7c91c917e5e,0x7259259795979590,0x620fba0b79bbd0b0,0xfb90720f79ba795a,0x16e920f0b90fa820,0xd150da5de3d116e1,0xf3121d9919954dcb,0x2cbdf9d199199a20]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0x1505972399105987,0x39315059b9823949,0xd50472355d150472,0x79399150472399b0,0x45b72399123d047,0xbcd3991504723991,0x3d504723ccd15047,0x723dcd1504723999,0xd1504723953d1504,0x8e92315041b823ec,0x91048779231504a9,0x4723949150472394,0x4b97c7239371d50,0x9823104b957d7231,0x2d150477b231504b,0xc982399157c9723a,0xcd15047239491504,0x7a723998c504723f,0x9623107a76a62310,0x60d76a62310e5d72,0x9eb3104882962310,35]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 339 [0x12126262121fc212,0x9964ddbd160d160d,0x9160d26e3131d991,0x19119019092dbd19,0x160301191191191,0xb20f0b936e31e101,0x1191191c20f19101,0x1d20f19892602019,0x8484848419119119,0x96c1191191191191,0x1916191191191f91,0x9871983838191191,0xfa60700b046e3681,0x6046e656e891360,0x75666e5a610b900b,0xe97c7571517576e,0x917490490490e99b,0x575c907c91c917c,0xc9e5e71c9d5e017,0xf49070796e86e17,0x2fa2025a02c920e2,0x41a41a4f20f1a420,0x98098189e3d1011a,0x3a6e209209209280,0x303ab029c6e0b6e,0x905b6b0d6e3b8d03,0x6e08ac5d01c01c02,0x67902d8d03bb303e,0xf30fed7907907902,0x1c01c02905b60030,0x3bb303f6e08aded0,0xe475c3d507791fd0,210]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0x57c97239eb315048,0x4728b10598624931,0x23104c48231500dd,0xc9828d6231047296,0x9219504629623104,0xf3d4729215069470,0x921506943b823150,0x1504721dd3150470,0x49315e0d47249e4d,0x11a472493151a472,0x29623101a4829623,0xc315077798b10486,0x310776a623107725,0x9725c31505972962,0x623105976a623105,0x504722dd31504729,0x8d623104724951d1,0xda78923163d50483,0x319504ba72319504,0x1504748d62310472,9667]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 401 [0xd150d15040507895,0x41ae3d74d150d150,0x961091a141d130f1,0xa092424241610910,0x291390920093907,0x9031902907a0297a,0x90390902902901,0x291397a09ebd230f,0x29492907e1949fbd,0x27eb984d17e490cd,0x49299ad19b937e29,0xb684db3d61d51d5b,0x7e291b915b1330f5,0xa04e20a29202d94,0x2b999d29ad1cda92,0x1897891891209209,0x101010109718917,0x101010101090101,0x29071d530f430f01,0x3971d7a071d0290,0xe8d070757e35eeed,0xa5b77e67e6302fd7,0xd1395b395b395b7,0xfb987e1b5e51392,0x297e297e31730f63,0x30f2323212125921,0x32d23a7e2123b7d8,0x30f930fb7e339323,0x393b67e5adebd39a,0x7e133932ca2ca2cd,0x1c262621212c7e2c,0x62692d26d7e21262,0x3b77e391cb30f639,0x1639621b21b3cd39,0x1717891891209209,0x202622902789189,0x2961961929629092,0x7ee7e2920a4cd249,0x37e20af1e208e0af,0xd2920a281d281d29,0x297a02920a4ad5c,0x902901906902907a,0x191191f919414]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0x104872315041b5a8,0x725c77d1504725c3,0x312c0472492b1504,0x472493153dd47249,0xd31504724940d150,0x4a824931049a724d,0x31504fa824931504,0x723915041b2a8249,0x2391047f5d623104,0x4706d6231047296,0x16d6231047bc6231,0x921d829623104fa8,0x504b92a82391504b,0x9872315697ba7231,0x2371d1047093104a,0x7aab7623107ad976,0x623107a73d762310,0x5059809239915078,0x3949150480923991,0x8a7215048aca7892,0x3a2d15048215049a,146]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 382 [0x10618e46fa060420,0x1911916194119119,0x17167153e1941914,0x9717171717171717,0x99b3bdfad7171718,0xf92427009049b700,0x9010101010120202,0x9404904904904904,0x50d90d9039095eb,0xd2cd506069390396,0x60693905b390603c,0x79020f2d77c07060,0x20228e2292679229,0xe08a48e38e0c7d20,0x9068e6060d908a58,0x28d0cb0cb09a0100,0x290396b0306b039,0x6903950190319039,0x4fd09d0257e79f6e,0xdec797497089578e,0x1d8b91d88e8b0718,0xb91d8b1e6d8b47e9,0x1d5cd8b91d88edb8,0xbb0101db8bdb83d9,0x5bd06cd101bb033d,0x119096d901010101,0x93a8a61971916719,0x8a358e08a98e08a0,0x4e3098e08a3a0a8e,0xe307cd3032901c0d,0xac8e3a05e33a30b8,0x3a33a33a8cd33a8,0x24114ea3d33a303a,0x17d62fc1242466d3,0xd8e2693749382d28,0x5869858085820269,0x790798e8e58]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0x7d9789249315078,0x598623107ab76231,0x1059d97892493150,0x8d76231059ab7623,0xf1d5069482315045,0x504862d0d1046231,0x6e93104689253d31,0xd1504862310dba97,0x2979310468924952,0x62310fb667931046,0x4c0d7623910473d7,0x4662a1d104662310,0x623104fa7623168d,0x31504823ea404d86,0x26dd3150488925dd,0xd3104662317c9689,0x69486230483d6607,0x9215069482962150,0x6aa0921506948290,0x623100c66231e0d4]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 428 [0xa72d2d6d12b0d94d,0xc8a398a3b398a398,0xf8e8a398a338e8a3,0xf3ca31398a398a39,0x33ba4dcaa4dcac30,0xd3ca14d3ca109eca,0xa3a4db9dca19e3a4,0xbb4d1bc2d277d13c,0xd648e1b4c21b3b11,0xb611b129eb4dcab4,0x1b63b1b1c1b61c61,0x1b361b34d61b139e,0x59e1449ed30f4146,0x6d9642404e6d49e4,0x7496161016109109,0x34d63614d3719749,0xa9cd7cd63636039a,0x83e69e6969e0e1d9,0xa79e06939a39a303,0x37a00c0e30f3039,0x30303089e309cd3,0x40f39f30f6b3919,0x140f61ea9eb999e,0xbb340f398c39240f,0x9eb944d398cd6b39,0x339339339303c9eb,0x9a8ed9e3a3293295,0x3ad6e329b8eb6e32,0x9044dea0690d9293,0x9060ea0ea0390503,0xbbd0b061900910d,0x9a6300b019f9ee9e,0xf39a3c4d7c4d440f,0x9290299a7a29540,0x79e6e26902690279,0xae094a09d5d2020,0xe0ae4a094a094a09,0xb69d90697fa7691a,0x1a392ae3b393b393,0x9c1aca1aca9c39ca,0xb7a1a1d9c6aebd39,0x9392917a130317aa,0xa492939297a299a2,0xd1b91da3ae61d5bd,0xf640f17e54e89ac,0x840f2bcd1b918974,0x299a7a290ab906d,0x90c290c293290929,0xc4e3295ae4ae2c32,0x92932cf4e3296ae]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0x1a466231032d4d98,0x870930a104876231,0x23107a9709319c04,0x150486231059a976,0x9215040b789222d3,0xd10476231046b72,0x9762391041b7623b,0x310dbab762310dbd,0xd98762378d104762,0x762326d104763104,0x3104d987623104b9,0x50480931044a8709,0x3931507889288d31,0x6d76239315059862,0x93104c4872315043,0x15048093104c9870,0xde923150486ae923,0x4829792315048b2,0x398d10476c792315,0x5048093103c48762,0xbc30d231]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 461 [0x8a668e09396940f0,0x397a29398a7aeb4d,0x929029da0da29390,0x9d5191515c0daa50,0x5199ae03e7fd8ae3,0xa40f8195b90b973d,0x3502d8b2eaa8ae85,0xaa8585c8aa8b40f8,0xcaaae3ca38aa69d8,0xbadca33bd4dcad4d,0xe3d4d3ca14d3ca31,0xb63ca3d4df1dcaba,0x1b63b1b1c1b61c61,0xd961b34d61b610bd,0x17104904904961b6,0x1900910967171717,0xb20719dcdccd0701,0x9052026926b2cae6,0x3905039044dea06,0x6b0292c06b0ea0ea,0x6b02c05ae6b0dae0,0x37a00c0c6e30dae,0x23030306ae309cd3,0xd232024937ae2623,0x1041404141404375,0x24902492c8e79214,0xd90650492026920,0xb0bbd0b05190091,0x10500b0190fcdecd,0xc40f8050151089d0,0x3512dc2eeae9ae85,0x79d8198798385808,0x9789789789a9d8aa,0x3954d13b1fae9978,0x2d276d321d1ecd21,0xcd213964d26e60d4,0xbea2d227d331d1f,0xe0be11add40f21eb,0x80294bd12912911b,0x9802912912912291,0x70460606319103d2,0x18953e4d690ddfb,0x8b1d1ddb9e530305,0x92792920a70d8b1d,0x9202692024902022,0x1291aa2be38d2910,0xad9929159d29129,71]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0x4816d43d2315048,0xd3150486a2352d15,0xd6092156976892a8,0x762310f9662310c2,0x107a1b7623107aa9,0x87623131d07a7623,0x15047dd7231059a9,0xc8d7231504b8d723,0x2315048dd7231504,0x3104b97231046b87,0xb872493104b9725c,0x23104b9872391041,0x1504879239915048,0x315697a97c3d2399,0x94a7e92493150482,0x724915697623504a,0xa150597230a10598,0x7d4d249315048230,0x501d04723d8d1504,0xb972399104b97231,0x23949104]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 368 [0x1e9b891791897989,0x9719749719749c9d,0x40ffbd6ade9e40fe,0x13ddb1dbd3da3d1f,0xddbf6df4d51dacd1,0x3b33b3e91cdbcdf4,0xe3be3a33b33a3b3a,0x2c34e2ae0c30c329,0xf30b7e19e3f8e4be,0xcd303290901c0050,0xa150f33a305be307,0xa33a8cd33a8acae3,0x8a3a33a303a03a33,0x8a303a6be3a8a3a5,0xf3d05d605d56be3a,0xd105d16250f605d6,0xfa3b0d316161611,0x8383b0d62db0d3fa,0x692987be38385a19,0xa98be29a96929d90,0x480980984b809829,0x249014147414147,0xea17171717171052,0x575ea15130dea141,0xb1eb50babd59bdc9,0x40418e0619461010,0x9be8b19419419460,0xd8b18bbbe18b1abe,0xb12dd8b19becbe88,0x301d3dcbe8bf1d18,0xdd350f049049049,0xdd50d14dd3dd0dd0,0x83d94ddad2d16dd5,0x2626212180d251d1,0x21209f3d20912121,0x8dbe8907b1908921,0x91bbe092987b8d90,0xed09450f98de0d10,0x202d9020164ee0dc,0x50b5d15dbdcbd70,7]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0xd10487239dd15047,0x72e3d8b1048723b0,0x8d150472398b1048,0x59723107d987239e,0x1059d9872371d150,0xb4a82312c049b723,0x2319150482315049,0xdd7238c1504f8d86,0x3bdd15047231504a,0x4b98231cdd50472,0x31ddd504723b0d15,0xd987230a0414d872,0x2310414d87230a04,0x4d98723a10409d87,0x7231b1d504723a10,0xd5044a8231c1d504,0x93d150419d8231c1,0x86092381d1504823,0x23931504841d3104,0x49a76233d310477b,0x29621040b7215069]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 367 [0x2525252121212c92,0x7eb1d1414151b1d5,0x30dea1414151ea18,0x43c4199b78e190e9,0x414143c41411d141,0x4c12121212626141,0x217dd17dd4c217dd,0x1a1e010101010101,0x194922a098dd1010,0xd493997d0194995d,0x1990e31981d1981,0x19098092a49b3d19,0x471414889808d989,0x899b808080808741,0x9a969d9f969a9191,0x1415d469a969d906,0x1400d4141415d414,0x414147141400d414,0x94547146d414147,0xd414147414091414,0xe14147414147146,0x90f90590550f60e3,0xcb06904b0590b3ef,0xed8e0cb0cb019069,0xc9059059c9fbeeb,0xb04b05905900cef9,0x1901905a1ce01904,0x50fc9c1dd9191ce0,0x1911949899b01986,0x10919019480e6194,0xb7fa07999707129,0x1916910ab17d918d,0x4ef6d1da61b91071,0x390390391b927e4,1282105]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x4fdd8762edd31047,0x76202d3104728b10,0xb910d723990ed104,0x7235044ad9723104,0x46bcc8235044a3b,0x7231504b9cc82315,0x20d4b98623107a8a,0x21504ca35d723150,0xe5d762393104b48,0x150410dca86a2315,0xd86292315060d723,0x6a231507a73104a0,0x44a8829231507a7,0x315a3d042a809315,0x157c97623157c972,0x770923157c978923,0x31c6d0470923153c,0x4729231504c4862,0xed231504728d2315,0x4c9889d4d3150471,0x23113d0472923150,6]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 373 [0x6939029039603393,0xd41414a0d143190,0x49190290291414a,0x24d9424029029019,0x9191c9750f102d94,0xce80808080119ebc,0xe25927a9d8080802,0x50fb4e25925924a6,0xdc9dddc0dc592a8,0xc5d9dddc8adc5dc3,0x9d1591592a59dddc,0xa2023ce692b5d10f,0x2ad3391be0493909,0x90950f20232f9232,0x5905b50a50f3a901,0x94ce0bb3032b02b0,0x6ce31313035ce09,0x30303032b0597ce,0xb02b05905b508ce3,0x9ce099d9d0bb3032,0x707512d0490b903,0x1aace6a3b6a13b6a,0x6aa1d6a3974d6aca,0xabce6a141d6aca1a,0xb50f1a4bce1ad1d1,0xec6d1ae926d1a41a,0xb59f4d1ae91ae9cc,0xc1ccedbef4d7b1a7,0x1a36d41d103d9c19,0xace91ae91a7b1a7b,0x81add38d81818dce,0x920092dddcddbdd,0xa092092092092092,0x900912a22a22a102,0x90907b009009009f,0x29890897b8902908,0x7b597b5901192919,0x292a02912a5941d,0x290291290290101]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0x1950462319504bb7,0xd472319504a97249,0x2315e0d4762315e0,0x1a482923151a4709,0x6231500c72923150,0x1503c48623151a47,0x89288d1504709239,0x3c4889224d315048,0x231503c482923150,0x50770923151a47aa,0x982923150776a231,0x239150776231507d,0x73b8aa231507709,0x6a23150597092315,0x59d982923150597,0x923915059762315,0x593b8aa23150597,0x2ed2315047092315,0x436d83ed2315047,0x38d2315047239315,0x9251d15047]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 401 [0x91091909109ece09,0x919fce094cdc50f1,0x9107eedd1de0de10,0xefdda7d490de6dd0,0x9ece0984d49f7e2d,0x1d12e19109190910,0x17ad395d2dd09198,0x6a06a06a2a6a096a,0x6a06a06a096a06a0,0x89fb8906cd29089,0x5961d0e50fd50f89,0x70161d2a061d0590,0x5375de4de3de0e8d,0x15b15b2a5b7de6de,0x30c090c09309315b,0x932c9de89e8de309,0xda32ccdebdeade30,0xa0da0da0da2ada09,0xddda0da0da09da0d,0x20929259db9fb2b,0x9add7b9769202892,0x97bcdd15901012a5,0xde7dde8905fd7078,0xe923f0df50f2323e,0x1160f060f313a0e2,0xd8131596de51d41d,0xd13b131299299121,0xe1fde4352d41ca96,0xbdd2ac2e920ee20e,0x1232807d21d23d21,0xb2592d1d20ed20ed,0x92ac823c81e2d924,0x626848d7bddd1cda,0xf616b0e2e92622b2,0xd8161597de12b260,0xb57d161299299131,0x1360f0ad6b2d1b11,0x31d43d2121ee21ee,0x2b2f90ed1262887d,0x858da92a991e2d92,0x60313202fa326232,0x31905a1013105901,0x2f920921019960d0,0x9204bd2028920209,35112]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 32 [0x3150474ed2315047,0x47d2d231504748d2,0xd1504729d2d0d150,0x729d2315047092d0,0x31045b706d231504,0x475ed23150476a2,0x22b150478917d315,0x5047b2d231504709,0x709e93150476e931,0x39150476ed231504,0xfa829231049a7292,0xd231504729231504,0x4709f4d3150477e,0x29793150476c2315,0x3150476c79315047,0x2a78979315047679,0x6393104876393104,0x150fb7623104f0d7,0x47f5d2315047623,0xbc231504762312c]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 472 [0x9f9009289202892,0x92920901905a0090,0x1313132024b202d,0xb101313130303fb1,0x5a101313130303f,0xf92f9259259203b9,0x13260202024b2592,0x203031905a101313,0x71bdcad232492323,0x76799105bd717896,0x4b759f975924d04d,0x30637b975a75a07,0x2bdead0303030303,0x6fb0460f0fb0a8d6,0xd2032320fb0690fb,0x7c705b105031d21,0x8508398503030995,0x5ce5a05080808080,0xa23232009d25dec9,0x925754575751272f,0x1202d92d9202d92c,0x189015089051010,0x9301560f0ba10101,0x9ea91ed31ed31eda,0x9baa92ee03031dda,0x660fa9b1da9b9bab,0x3015389313ba2ed,0x636a913130310303,0x6bd0606bc3eea963,0xea96a9b95ab95aa9,0x9205c795a0a2ed4e,0x53ed05079027907,0x9109797c0501051,0x702d7ea7e0701790,0xe5be5ee309309070,0x8ce3996ce3093a6e,0x5a1010150305133a,0x90450d957d96d130,0xcb09a760f102909,0xd52d0cb09a028dcb,0x53df90f905908ab2,0x409a0cb09a4b0590]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x17 : List (List Nat) := decS stop_W 32 [0x315047623123d047,0xa86231568d4716d2,0x393104876231504f,0x5047097931048709,0x30d315047092399c,0x478943d31504709,0x31c4d04789239d15,0x47892a8d150476a2,0x2d150478928ed150,0x829231e6d047aa25,0x504fa8292315044a,0x92349d504709231,0xc504709239ed5047,0xa9823169786aa239,0x15059a9809231507,0x23113d504ba80923,0x1045a72962106947,0xb709399104876399,0x315046b8215048a6,0xa76a23150c5d7892,0x315091d762491048,658]
set_option maxHeartbeats 0 in
theorem stop_I7x17 : LevelN true stop_T 7 stop_D7x17 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 348 [0x9010101010150101,0x1015901503051011,0x2a6a096a11903010,0x96a06a06a06a06a,0x5a019d906a06a06a,0x1015101d5d0799ce,0xe15139b91b9a2e10,0xeafdb9aa860fb9f2,0x808069d8083b9123,0xa9099a90a90a980,0x2492492492c920a9,0x7ee232a900e24929,0x2a92323272492323,0xe0303133ce26933e,0x8edec9c1d405038e,0x30196fd5a019012d,0x3030319041013131,0x8080303fb1013131,0x4ed11d1db1082ce0,0x39ee13ddb1db15ed,0x4d993ead1cadac1,0xee3dd991960fd3d8,0xd9962bd11bdac16a,0xb197b194dd991824,0xeefd71d5b71d5ad5,0x9395b39a60f5b302,0x4242424242404244,0x9419401016031012,0x262b919719141941,0xc9d161015202626c,0x7b60f51391391695,0xbee72c72a72a756c,0x75c97cee575]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x18 : List (List Nat) := decS stop_W 32 [0xdb78923915041b8,0x2923150db76a2315,0x1504b98231404d86,0x2315042a59d88923,0x1d0b82315045b8a8,0x23104b4d72315046,0x15069d4723195756,0x44a82312c04b4723,0xd31504ba8231504b,0x694823190486233,0x15069461d8623991,0x8a8292315482d723,0x98b1048629621504,0xd972909215048a80,0x5041bca82381d504,0x5976239910778921,0x104c4a0d86239910,0x7623104c9a0d8623,0x9491047249191504,0x48762347d1047623,0x93ea0487292d3ea0,35]
set_option maxHeartbeats 0 in
theorem stop_I7x18 : LevelN true stop_T 7 stop_D7x18 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 316 [0x92a9979ade3696bd,0xcde379079079ab7,0xc00c02a02a053089,0x903c9015e5053030,0x3c93c9dee294a290,0x9d700ae4d79049c9,0x20e9069019c60f1,0x595eee26025252e9,0x6ed1e96ddfcebed1,0xee25de925d5ed78d,0x968d414fbde9e7ef,0xf53d493e141443e1,0xfb2d90ce2b2a2d60,0x912915ed29129197,0x59e2099a293d0cd2,0xfeb9492e60fb9e2d,0xb72b1759719a2da0,0x77b171bee7f60f72,0x33d51b95d9d61712,0x3113e9fdb9c5e151,0xb9189589170f070f,0x4ee65d1419414141,0xccd212393d2323c9,0xddcd21262632332d,0x9270f6a109262692,0x91fe5dd0916a3901,0xd494ad7edfdd97d4,0x5064d54d49b3dfd,0x70f2d70305069091,0x199101010101503,0x54a512fe54a10101,0x3fe2fe54a54a14a1,0x14a154a5110d54a5,0x49d10d54a54a]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x19 : List (List Nat) := decS stop_W 32 [0xd1504862493107a7,0x6239310db7092371,0x1d504823aedea486,0x762493107789231b,0x1504bb8624931059,0x4762399107a72319,0x253d31047625c310,0xc50488093ea04866,0x92395044a709319,0x156977aa235044a7,0xc488923156977623,0x93104c9862493104,0xb86091069486624,0x9762393107709104,0x51d3104762393105,0x104762d0d3104762,0x76ae9231047622b3,0x923104762327d104,0x4762a1d31047297,0x2bed310476234d31,6]
set_option maxHeartbeats 0 in
theorem stop_I7x19 : LevelN true stop_T 7 stop_D7x19 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 414 [0x8ac9d0ab0096ee3,0x47530d8d30303eee,0x292c04ae6b197419,0x8ed06b06b06b2c0,0xa14a108ed052e8ed,0x9914a14aab14aab9,0xfe31369c969469c9,0x4d28e13bd2d74d14,0xd1631313131ca215,0x92a616161611b264,0xee31fe195fe09e90,0x30b8d30303ab0095,0x60c7d26202062d92,0xc0d5610101610202,0x70faa3fe1ae1bb51,0x502d0850835470f3,0x835d08079d808080,0x16feda3bda0835d0,0xdd2df1d93d6ed8dd,0xa1da8bf0dda1da01,0x9ed2d1d570f151dd,0xba6df0d1db94dd1d,0x10108bdbd1ddb8bd,0x13d29120974d1009,0x6db929670f0cd8ad,0x8129129129199d0,0x923924be45d245d8,0x392cd23923923b23,0x27fe1e9e2386d232,0x3cd23923923be7fe,0x921f9e2637d26239,0x101610202020202,0x9060090bdbad6161,0x9207070701069100,0x91196324a2029a6,0xbb5878d7d6060610,0x8788c71e3ee87878,0x4d009c4d0d3e6357,0x39e09e3493039ac,0x7070705069100905,0x3d7d23203202320]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x20 : List (List Nat) := decS stop_W 32 [0xd15048623d5d1047,0x76222d3104762398,0x9910db762350483d,0x4829231ac5048623,0x1032d48623b0d150,0x862ced3104762393,0xd1504862326d1504,0x92319c5048092344,0x7a8092349d150482,0x3191576623131d50,0x5040b82319104872,0x6249310db7892491,0x4ded762393107a7,0x8231504b9c982315,0x694809299150694,0x38c504a978924915,0x15047231504f8d72,0x472eb3104872b3d3,0x2315076b72eb3150,0x7b9724931507ba8,0x290923150782315]
set_option maxHeartbeats 0 in
theorem stop_I7x20 : LevelN true stop_T 7 stop_D7x20 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 395 [0x7909320249320232,0x25a020902090209,0xa2919a1610101612,0x3e4e0298de312917,0xdecee9930c8d3030,0x1958901950f8d7b4,0x945d190196910191,0x939770f233909a7,0x690392902962e339,0x9589029029029190,0x90195a0195019501,0x790a29082bedce1,0x2d8dde870f9979,0x1974197457508fe5,0xd1a1593050ab0ab5,0xe95fe1a12dd8b185,0xa4ed116d8dd1a5dd,0xd9ed1a25d1ae9591,0x96ade91ae925d5c,0x78ad2121214ed092,0x5030505059de3e9,0xe45d303530303035,0x3a08a3a0093a0d9,0xd042e55d055d055d,0x2a1828d908898055,0xdb9492a3daad2a2b,0x40d8befa7ed94d3a,0x22d40d73e0940d09,0x9009f90900922d09,0x900919100900910,0x34b05900fe63090,0xd57bd1953190fa19,0x41eb513ed0b5198b,0x91eb5eb1e2e0b545,0x1413ed0b11976e11,0x4145914149fe0b14,0xde94ccd1414275e,0x70f83d2424e9fad5,0x2121b70fa70feb29,0x2aad1eb1eb42df5e,0x1addacdc70f3ecd1,20453548]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x21 : List (List Nat) := decS stop_W 32 [0x596b7aa092315078,0x49315059ba823150,0x505982315059b972,0x9231505982909231,0x5048231504bb7aa0,0x1504eed741d23991,0x6b7249315045a823,0x2315046b72391504,0x15041b7231504b97,0x9723b0d504a9722b,0x3d504a977931504a,0xc72371d504d97239,0xd15041b72312c047,0x4823150dbab7240,0x479d7f5d15d2315,0xa823150446d72315,0x419d723a2d15049,0xf962315070d62315,0x6d24931504823150,0xbca72315044a7c8f,0x931049a87215041]
set_option maxHeartbeats 0 in
theorem stop_I7x21 : LevelN true stop_T 7 stop_D7x21 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 337 [0xa3ce5d8ac2cddbcd,0x1afe82d85e21afe0,0xd299299e93bd2dcd,0xe2121aed2bd70fae,0xe6fcd121aeda2d06,0xa4c8f5d1681acae,0x9109009f909009,0x9009edde70f009,0x42c3eb92409edd09,0x68fb3838fb838382,0x4242992420490490,0x5940f90471474141,0x56e14101010b0101,0xf061010610160bfe,0xe010891018930f70,0x10101b9080f01bf,0x4d1e4d01cfeba101,0x714741410d110d1e,0xe7dea04071471414,0xce300aea00a9b00a,0x30bde30302a00c07,0x4745924185993030,0x4b5940f97904770e,0x65e45e0b0479059,0x9505011e5a00b079,0xfe99101010b01015,0x999abedfe99d999d,0xc3efe9ee399aaed,0x4febae36feace0c3,0x2490893fdefae2c,0xa909b0fbc9b9180f,0x2ed70d0c90a90a90,0x8aae8e858570d0a9,32901]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x22 : List (List Nat) := decS stop_W 32 [0xc96b82315089db97,0x76315045a7231504,0xfed46b889315045a,0x76a315045a723150,0x15048a709315045a,0x2a7231049a7c7292,0x931ea0487631504,0xfd4b980939150487,0x89315042a7231500,0x42a7093915042a7,0x7aa21504ca709315,0x317c986aa315042a,0x4ba82315041fd72,0x38c504d97222d315,0x4d972315042fd72,0x7231e0d4862e4d15,0xd31504723fd31504,0xa7231503c43b8224,0xd0d1505962315074,0x105986230a059862,570]
set_option maxHeartbeats 0 in
theorem stop_I7x22 : LevelN true stop_T 7 stop_D7x22 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 323 [0xeb0eb0592b05eb0,0xeb0eb0280feb396e,0x9920404064604641,0x3d02423214710242,0x6d89019019063d06,0x190aa03ad6017d6,0x380f161015f3e019,0x199b913913de54ce,0x7905019d8585398,0x79029d27d76d5079,0x5079079072e22ad0,0xabbaa515c0daa5aa,0xaaa5e5aa1deeaa1a,0xe8fdaa49d5aa5b90,0x519b059fe05695ea,0x1592a057c050150,0x92020272029925eb,0x70a070a70a702027,0x26c235d20235d779,0x111d1a1d9ca1d020,0x403d9c141a1a1d9c,0x8497497471474141,0x8080840d840d74e,0x9092892089280808,0x594b69636cd294a2,0x50e10e69fa769369,0x905a704b059f9059,0x4b2592c1dddd270b,0xdd282c1d82d9ebe2,0x16180d6161616183,0x16109616]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x23 : List (List Nat) := decS stop_W 32 [0xa150596230a50596,0x504823150594a723,0x91504b4812d23931,0x7aa231504b480923,0x2319504762319504,0x9488923195047d2d,0x915046b76a231506,0x54d725c15046b724,0x23150499d8231504,0x10486231504fa7e9,0x41c7793915046793,0x23150450d8793150,0x4c0d72315041c779,0x86230aea04623150,0xa50414d743d3104,0x14d7230a504d9723,0x3a150409d7231504,0x9db9723a1504d972,0x2315044fd823150a,0xd7231045b25d730d,0x231049a45]
set_option maxHeartbeats 0 in
theorem stop_I7x23 : LevelN true stop_T 7 stop_D7x23 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 370 [0x2b616109616f3d09,0x84dd2c1d826fbe26,0x1ad0a3e310160d99,0x80f2449e97be0fb2,0x9397a6ed094b594,0x2909a7d39091de19,0x39294cd19580f08e,0x2defee290984d3ae,0xd292a9680f2492a9,0x29e3e2492a97ed9e,0x22a9a22a2bf0d2a9,0x147414142b2a780f,0x474d945924242140,0x4979e06910d4782d,0x2025a025a02c9269,0xb930d1513920d120,0x49e99be931f7d1dd,0x30d4999e0490490,0xfffe2ee41ebae9,0xf8bc980f0bc880f0,0xa98498a80f083100,0xfe36e8100f838498,0x9b9ea8ba000fffec,0x8a0db9a0df7dc9ea,0xc98fa8c985c808c9,0xb590f97908c9866e,0x2d42d0b05a790594,0xd94a80dd90b0790a,0x91cc4acc1091094a,0x9b9151c0dcc4a141,0x15d41415d4141411,0xd41400d4141414,0x4541471474141414,0x414108d409141409,0x474108d414147147,0x502aefe06c501471,0xd50505b80f686e0,0xc27ee69270a97690,0x85838c838ee832c]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x24 : List (List Nat) := decS stop_W 5 [0x44a82315044a45d8,0x30483d8623155fd0,0x9a0b7623163d0472,136452]
set_option maxHeartbeats 0 in
theorem stop_I7x24 : LevelN true stop_T 7 stop_D7x24 := levelStep_fast (nl := 526) (nx := stop_X6) (decH stop_P7 49 [0xf0c90200ffbc98fe,0x291291291c9b9200,0x90290292a02960,0x9190290929029009,0x8081808080802]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := ((((stop_D7x0 ++ (stop_D7x1 ++ stop_D7x2)) ++ (stop_D7x3 ++ (stop_D7x4 ++ stop_D7x5))) ++ ((stop_D7x6 ++ (stop_D7x7 ++ stop_D7x8)) ++ (stop_D7x9 ++ (stop_D7x10 ++ stop_D7x11)))) ++ (((stop_D7x12 ++ (stop_D7x13 ++ stop_D7x14)) ++ (stop_D7x15 ++ (stop_D7x16 ++ stop_D7x17))) ++ ((stop_D7x18 ++ (stop_D7x19 ++ stop_D7x20)) ++ ((stop_D7x21 ++ stop_D7x22) ++ (stop_D7x23 ++ stop_D7x24)))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 (LevelN_append stop_I7x1 stop_I7x2)) (LevelN_append stop_I7x3 (LevelN_append stop_I7x4 stop_I7x5))) (LevelN_append (LevelN_append stop_I7x6 (LevelN_append stop_I7x7 stop_I7x8)) (LevelN_append stop_I7x9 (LevelN_append stop_I7x10 stop_I7x11)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x12 (LevelN_append stop_I7x13 stop_I7x14)) (LevelN_append stop_I7x15 (LevelN_append stop_I7x16 stop_I7x17))) (LevelN_append (LevelN_append stop_I7x18 (LevelN_append stop_I7x19 stop_I7x20)) (LevelN_append (LevelN_append stop_I7x21 stop_I7x22) (LevelN_append stop_I7x23 stop_I7x24)))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 773 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[1,0,3,6,2,16,7,18,5,11,23,9,8,19,31,15],[10,33,4,20,44,25,41,39,12,17,40,43,14,57,58,42],[54,21,24,69,74,65,48,568,30,82,95,71,37,105,88,55],[13,93,56,29,28,27,32,67,66,63,70,155,112,78,26,91],[167,160,383,51,128,98,168,59,154,799,126,114,100,92,964,152],[522,151,965,119,161,131,123,201,144,140,206,137,198,368,113,819],[647,1032,22,110,274,207,111,1026,170,162,990,1038,127,1002,130,800],[1001,809,992,1022,35,36,153,555,780,558,786,1028,172,468,776,782],[570,808,680,755,759,545,777,783,898,209,52,640,242,175,142,132],[139,146,158,903,177,68,440,508,259,872,942,802,801,561,791,794],[530,548,807,454,589,950,505,674,955,1029,987,377,988,382,745,1037],[998,1000,81,573,824,511,826,384,512,347,576,378,577,516,855,301],[457,741,1021,289,291,389,293,296,365,369,656,657,908,909,829,394],[650,833,401,441,435,359,757,460,443,788,789,793,795,438,439,626],[326,166,572,756,758,456,529,503,653,910,471,779,506,654,911,477],[785,798,509,804,805,611,811,812,816,615,813,489,143,462,497,832],[528,880,595,881,596,851,885,521,597,523,822,517,245,906,249,538],[907,668,450,689,894,601,895,604,583,625,602,605,943,937,637,638],[284,643,857,420,434,461,590,682,695,963,681,702,704,686,904,845],[905,1003,1027,750,751,752,328,778,846,784,847,996,225,194,196,79],[145,97,283,960,430,610,404,743,754,760,360,848,1039,315,473,691],[1017,418,1018,323,479,310,317,428,433,962,569,991,336,446,448,318],[888,995,349,587,311,319,425,429,994,387,312,320,868,705,452,971],[823,345,825,193,396,313,321,305,432,863,314,322,426,449,199,361],[983,598,608,340,316,324,447,306,727,1053,993,348,599,157,358,458],[1020,865,407,875,635,390,900,392,876,663,363,636,297,395,651,423],[288,739,835,397,366,370,308,1047,357,367,371,309,302,879,356,740],[839,984,1048,281,923,299,374,627,431,329,402,403,849,726,427,870],[731,412,419,459,737,417,424,373,1005,981,436,724,566,298,300,376],[728,408,549,256,531,736,550,687,1041,1044,639,692,941,1008,504,951],[507,956,562,912,480,792,913,797,684,510,287,474,405,469,475,414],[966,914,483,803,332,470,476,410,375,413,519,806,916,338,520,485],[817,343,492,718,488,700,499,472,478,372,411,575,972,949,954,679],[451,696,524,886,525,445,588,986,442,544,629,630,547,539,899,969],[556,559,532,463,557,560,533,464,541,543,582,290,673,939,592,738],[593,594,853,437,603,606,1052,564,609,286,613,578,644,633,645,617],[882,883,928,631,671,612,591,642,672,891,226,649,861,666,838,1009],[698,500,944,1006,571,924,1051,967,712,927,690,715,295,393,496,515],[703,970,890,935,866,104,763,897,889,934,746,747,884,762,258,753],[773,770,774,1012,952,953,781,1013,957,958,787,1019,973,831,902,999],[734,1049,735,748,840,764,765,688,982,925,938,858,859,878,1023,871],[641,850,706,936,864,818,723,901,932,844,707,1025,733,852,1033,580],[628,683,877,749,89,1014,1015,1016,869,873,968,607,518,381,482,697],[486,860,490,701,862,351,352,353,421,1011,422,719,975,977,527,455],[790,655,197,484,830,623,772,893,600,567,409,444,892,622,887,540],[546,285,344,685,135,379,333,415,658,915,659,1030,334,335,660,917],[661,1035,1036,536,947,416,664,1046,354,665,355,976,732,513,278,501],[725,173,493,699,730,554,330,380,268,574,385,386,534,465,820,292],[535,466,553,552,634,453,467,586,621,294,616,514,670,669,551,579],[584,620,919,203,303,648,563,542,646,729,662,929,171,632,581,918],[619,388,624,708,945,1007,244,339,716,494,1042,722,978,337,307,694],[678,406,821,940,693,922,364,652,771,834,931,980,961,742,854,331],[744,856,767,766,874,926,810,1031,585,921,827,930,974,346,350,667],[836,837,400,933,842,843,182,711,1010,713,768,709,867,282,761,1024],[565,618,920,1004,325,304,896,959,327,979,163,179,989,481,710,362],[769,828,1045,985,997,526,502,398,399,775,841,675,676,80,677,796],[814,614,341,815,342,1034,946,487,714,491,717,391,495,1040,498,1043],[537,948,721,720,1050,271]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x410d823991506948,0x3150410d88923150,0x723991507ad48092,0x13d5047231c6d504,0x482318ad5047231,0x1048a87892315f2d,0x5987231507ba723,0xa72315059ba72315,0x231504dc72315045,0xea0487231504a0d7,0xa7239150421d7231,0x2312c50472315042,0x5045b723123d5047,0x5047231504ca7231,0x72315049a7231f1d,0x15048a7231d6d504,0x48231505910d7249,0x504b4d723931504b,0x5048a86310486231,0x93104866231]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 773) (nx := stop_X7) (decH stop_P8 1014 [0x692b09fd99d4d60,0x4dafd0260f80e4d1,0xdf4d0f4d05d02b0f,0xfd24242015dbfde1,0x42e9242e925d289c,0x209dfd2424242e92,0x7b435d1404104efd,0x6a99046a0404360f,0xd828280404996a99,0x2826221d28282821,0x5d669ffd66962828,0x14914969555d6494,0x5d0969e4d00e09f9,0x1d60920e10e50956,0x1d64985d66975d6f,0x4894894f1d49149f,0xf3a495d248943a2,0xba79848948489446,0x907930eba79d9079,0x9a5dba79ba792a07,0x40ea9f931da931da,0x1da98ba91a50ea94,0xa9b5d31da931da93,0xe038ba98b1ac5d4,0x3790e0380e5a70e6,0x3041d3e5dd5d030,0xe5a7c5a1a5a02d5a,0x2d4b5a1ab0e5a3a0,0x5a1a7c1a7c02da90,0x1a3f5d1a5a4b1a7c,0x98f9838f984b5a4b,0x92a8e9f92ab8ab2f,0x206d8560f2bb838e,0xd0e32c0e812de9bb,0xa8f0ebfde0e23838,0xde911e01e82a8e92,0x1e36de9282826d16,0x9069660f0b907902,0x1e046db90790b90b,0x4b94f94194b90b93,0x1941e34b9469760f,0x41911956d419451e,0x94a2922d2a292a29,0x2a02a2932d2a61e2,0x62a0860f2a62a40d,0x2a0960f2a294a02a,0x981e4a2a071e2a4a,0xc9d9a60fc96991ec,0x1e99095b99097c97,0xcb9a51d9ad9c9d9a,0x1a9af9251d9acb9a,0xc60f9a29b60ff99a,0x91a9ad92966dd60f,0xb1e51d42dd95b39d,0x1d9a51dc1e9a1a9a,0x1ad1e9a399a1a9a5,0xb9a5bd91a9a5be1e,0xa02ef1ed91a391a5,0x986dd976d9a39d91,0xa91a922e79012ea,0x90106979a91791a9,0x9842e032e79a979a,0x52e096d0690f910f,0x2e072e162ea6d069,0x196d050dea106918,0x106996d1e60f8b6d,0x6d09709c9097c910,0xa2ed6d09caea92ec,0x434109a2eb2eca09,0x62d1f9f60f52df91,0xe6d070f1bb134ae9,0x34d2e343c2e44abb,0xee2e52d3a3131434,0xfd3f6d134a52d1f2,0xc14a03e13a4a14ad,0x9170f89f918c60d8,0xaa29e6d270f1291f,0x913e8caad972d189,0xd8c60d18c23e60d8,0x3eaa8918960d8c60,0x9153e43e893a8913,0xe63eefd13aaa53e8,0xa83e8907d189aa73,0x31f98a0e38340e8a,0xb1f9813186938f91,0x912193e69ab8f91a,0x70f17d1bb169e916,0x9147941e969e9bb3,0xf691b982d1f90a0f,0x9670f27d1570f470,0x47abba3e7a7917a6,0x94794c3e79479b3e,0xe3e0d3e791379137,0x7d1791797a04ef3e,0x24e1797a797a14e3,0x9c9097c97a34e79,0xb9096947d09b9097,0xd097c909b991e09,0x9709c9097c944e7,0x944e67dca09ca57d,0x5a030304c03092d0,0x54e26b76b76b3030,0x77d26b64e76b696b,0x6b274e870f770f6b,0x7d878787d6b970f7,0xfea0790d1ea2d479,0x909984e0790faa70,0x60606a7d41d29fa2,0xc7db7d471d61d060,0xe0307956d409cd7d,0xd6d10ba010301992,0x9990794994e79030,0x590590ba01957d05,0xc92da4e0ba995999,0x4ed4e81ec4eb4e0a,0x81db70f9ce7df4ee,0xcbcac08dbc0f7dac,0xcbcacbc0acbc0bca,0x48d38d28d018dbca,0xd78d68d58d15e05e,0xfa55e45e35e25ea5]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x48a8239315020d48,0x315c4d0488923150,0xa8892315045b8892,0x5e6d04889231504c,0x92315049a809231,0x3106947623104b47,0x49b8233d31504762,0x2d3150472393150,0x9ad823931504cc82,0x23ea048623931504,0xd231504723ea5046,0xba8231504b4ba812,0xd23150472315049b,0x4ba841d2315047f6,0x15040bba82315069,0x40b76231049b723,0x23991504aad86231,0x49b824931504cc8,0x39915040b8239915,0x4a9823991504cc82,0x31504d9882493150,2]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 773) (nx := stop_X7) (decH stop_P8 772 [0x2492727249265e49,0x924985e2075e4927,0x88d28924b2e28a24,0xa2d92892d92892d9,0x8903e20928967d28,0x603a4523483e2892,0x4a3a489c70f3a43a,0xa0a5e3a495e3a43a,0xf3a8a3a5893a48a3,0x43c5eb5e43a89d70,0x62d3a13ad5e52d3a,0xa3af5e13a4e5e3a4,0x8a3a4e70f3a58958,0xc60d3a16e06e893a,0x6e36e26e893a23a8,0x72d3a393a56e13a4,0x14104140466e3a89,0x476e10417a140404,0x70f10a4797b17b01,0xa10a790ac90a6af,0x96e82d186e0a10a1,0xb2d3b2d30a40a10a,0xab2d319b6e359a6e,0x8d5398d87d19b2dd,0x95e6e59d6ec6e3ba,0x6e51951953080f51,0x537e1927e17e07ef,0x949db4947edb4909,0x1db49db4967e57e3,0x1049104910101010,0x1e15010101049010,0x6496b8d49161649e,0x57c8d49187e677e1,0x5d8d49549591d97e,0x8d24969a7e249249,0xf8d27249180f249e,0x149249249b7e2049,0x17249272c8d49272,0x294a22d292492492,0xf6380f06280fc7e,0xe4a02a580f04a048,0x4a069296980e29d4,0x3f934a694a296929,0x3da3293f9daf93cb,0xd36909d3d7e74e09,0xc83869680f830919,0x8381ae7e87c8c2d7,0x8387c381af7e87c3,0x2c5012c52c052c53,0xa67e52c51a52c1a1,0x8e66956952c5851,0x4929d5695655d549,0x28e509518eafd095,0x5756939d5750965d,0x993e2b52b780f52b,0xb5420eb5d52b1a50,0x2b549d1a51a538e2,0x580d1a56180d51a5,0x9d1a51a51a51a51a,0x947e55948e580d55,0x933b5fa351969d51,0x1952951531351911,0xe5193b5195195195,0x9d6578e19568e158,0x21262621d2621027,0x5d0698e060ca88e6,0x1b20f8db90606068,0x6060606060606b90,0x101010e0e1404010,0xe010601010610610,0xb8e260f0e1a8e0a8,0x26880f2675d26269,0x291c8e2026262626,0xd101d8e01029189d,0x104e8e1069ea1099,0x140101010101010,0xe8082a80980f8081,0x8aa8c909e082af8,0x808aa808082a82e8,0x871daa080]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0x315047222d315047,0x98d4d231504707d2,0xd31504723931504c,0x5972393150772e4,0x251d315047239315,0x5041b82d0d315047,0x239915046b823991,0x31504717d2315047,0x5047e9231504722b,0xf4d23150472327d1,0xa310487792315047,0x1504723931048723,0x4723931504723a3,0x3d231504730d2315,0x15077240d3150474,0x8723991505972399,0x9150437d82399104,0x5047239915047239,0x39315047c8239491,0x2347d150472]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 773) (nx := stop_X7) (decH stop_P8 1038 [0x96977d64eb6e09f9,0x19d09409f7e19e40,0x50505fa069d5054,0x9d54929e691d9965,0xb9d54991d994956a,0x1492549d8d5fa5ab,0x9d4927c8d4927209,0x9e2649d9d272492c,0x98e1616492492493,0x49e49d2d49685d49,0x7d2d49d2d4969e8d,0xf965ec9d7a1d7a1d,0xe2d20e9d7a92a97,0x21ad0adf9d69e59e,0xd2422ad7a9727a97,0xccdccca1d74b1ef2,0xdc2cc7dc2dc2ccdc,0x5a2072ccdc2dccc2,0x89e79e003d203ad7,0x7275a726ad5ad4ad,0x3c1e13d2327ad75a,0x649645d99e496949,0xe4969491b9e6a9e1,0x69d9e0290fa29dc9,0x4c29048ad04e9e0,0xea106909ad99029,0x910e940aef9e0691,0x1e141ae104010102,0x99a80f1808608101,0x3d18b80f81812ae8,0x606329318183ae2,0x3e93293593630363,0x3593e925d305920,0xeb1d04aea93035d3,0x90390690a9b1d05a,0xd39b1da939b1d39a,0xf9c80f069039a9b1,0x696ae0390f939039,0x90d10ea397ae99d0,0x3969399ae08ae139,0x80faad39fabaeaae,0x9dae3a93caea9fad,0x33d3a93a93a93a96,0x4a0be33dfae69eae,0x33df9e80f33df93a,0xad4abad1bee8e369,0xa694a090fe9f80fc,0x190fbb3a2be4a694,0x94a390f3a290faad,0x49973be297297296,0x490f95d994997499,0x3193196196329374,0x939193b932931936,0xb9ead369dad4be31,0x5bef9e097c973193,0x81d7a090bdfad7a7,0x6be77a690fb9590f,0x790f697b8be7be7a,0x7a7990f7b890f1bd,0xbe0290b943d077a7,0xeb90b902a2bdabe9,0xabbe202799cb90e4,0x2bd2cbe9be7971e2,0xd61dd9b90fa90f79,0x7922a6ad7921ad3b,0x9792793bd27923bd,0x792026202620202d,0xdd922a27922a792a,0xb94bd07907968d58,0x95bd09edbe79b979,0x7697c97b979b9796,0xd990d109ea10970d,0xbea9d97697d97697,0x3ca93ca9fbe3c89e,0x3ca939aa89398969,0x691ce890ce3c39a9,0xf9c90f89f939aa89,0x2939aa8939896989,0x90f39e90fb6dd90f,0x69aad9396bdaa69f,0xa09ba76a99097c97,0xf99d6d0a0f0930eb,0x7bad99988dba71a0,0xa1a9b0e9a1a50ea9,0x9aa91cb1a91a11a9,0x921a691a1e7ed9cb,0xce169d91af911a1f,0xa0f12917d1293ce2,0x1d2921d29d969d92,0xbd29a0d29d4d7bd2,0x2d204242a0d2a0d8,0xc0e53d242024ce8e,0xf9204c294c209bd4,0x5a025a0202f9202,0x32325a20d5dabd3,0x3d23205ce2ae03d2,0x29692920bbd3d0e6,0x60606d5d29e93a0f,0xd20e9082029e9060,0x4c0cbde906ce873,0x90ea9ad99c6d0298,0x5a0f99490e94a0f9,0x9993ae0990990990,0x929e9060669294c2,0xea10e969029e9296,0x97c9e9dc1de9050d,0xc1dc9ca091093adc,0xc91c91c1d09109c9,0xa09109c9c1dc9c1d,0x61675e09109d9d7c,0x1c9109109f8d7397,0xd1098ce10917ce09,0xa109ca091ebd09db,0x91690939fbdca09c,0x131e0983d109ca10,0xd99171c914391439,0x9ea10970d16910c,0xce10917c97391691,0x7c939c91c91c9399,0x969097096909c909,0x9fa1cd0969ace0]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x4b982393150457d8,0x991504c982393150,0xc9824931504c4823,0x2150694724931504,0xb1504628b1048609,0x5059724931507728,0x4725c31504724931,0x4a921d8253d3150,0xd982493104872315,0x1504bad824931504,0xba82493150472493,0x5041bba82315047c,0x10476a6231047231,0x48623107a629623,0x2399150486239915,0x486a23991504889,0x6623107609239915,0x3163d50476231059,0x15048623103d0472,0x8924931504862493]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 773) (nx := stop_X7) (decH stop_P8 1029 [0xa992cd00cd9908a0,0xbce9908a0d96a0fe,0x1d6b1c98a1990990,0x10b1c9108a14901a,0x6b79e59eec7a0f10,0x8ce18a10185e0791,0x1e1010bccebce93d,0x622979d62dce1eca,0x27bd620122926202,0x6ece2026262ab26,0x8e60645d0699e06,0xd3cd0ca4cd0603cd,0x6b8d0606063cd0a3,0x70606cd65cd29e60,0x5cd06999d9d7cd06,0xdefce8cd55cd0b3d,0x959cd15d0958a0f0,0xe7bc3d1de0938d50,0x290953de2de7b5f3,0x69a0f4de297a43d,0xf7aba0faa0f07a06,0x9729729729729ca0,0x6cd02902977a77a2,0x2de9dbcd070f9acd,0x3d040c5dccd40a9e,0xaddcd089d089d04d,0x30f5decd305a03d3,0x3dfc2e2db0d3e3d0,0xb0d010fc2b0d0100,0x2b0dfc2fcb0d2fc2,0x20202f9202f92020,0x73d0f3d1293d90d1,0x1223d50d12021202,0x90fada0f00d2fa20,0xfd40caea2cd5de02,0xf5b0435d0404cac,0xa06de5b04305b0ea,0x5b0495bfa0f35b4,0x4a5bbae05b05b49,0x794a04a5b4a05b03,0xdebd079079b979c9,0xb979b979b9792a73,0xd109a6d171c919c,0x1739109169ea1097,0x1091091091709109,0x9029793979109109,0x9d39a6d0390b0f03,0x390390390390ea9,0xb909709c9097c939,0x909b90969ea70d09,0x61a838ca1b0f838b,0xe38ca851a381a398,0xa0b1a3831a38fa4b,0x1a2930b1a0b2b0f1,0xa0b3ce1a0b1a310b,0xca1aa981a02d31a7,0xa31a31a8be7a1a0b,0x8de327de47a0b7a1,0xf4ade9de3134324,0x2fb4b0f34232eb3b,0x252192521232107e,0x5913593232125919,0x119fcd21913e9132,0x6d6b0fb7de935b0f,0x34cde319bde45912,0x4ededde319431434,0xfb8b0f3431eb7b0f,0x9478e37e0ee19fde,0xb0f59b0f41194b91,0xacb0f195119bb0fa,0x4b942ee191ee119d,0xf59fcd159db0f41,0x1941941914fb0feb,0x946d0c0f9cd7db94,0x50c50c5fb1c0feb1,0xee0c50c504d0c50c,0xde404d6ee5ee4ee3,0x4d8eedde404d7ee9,0x30163134c3293290,0x1313132931359131,0xa92313591e9116d3,0x923269269232a932,0xe99ee2893f6d2122,0x3242120932e936d2,0x25912124c2322924,0x1412d2e92142f6d1,0x149314314bbd9bd2,0xcbde916a016115d0,0xe19916916a399131,0x2c0f121ee91e93ae,0xebda01327d06d00d,0xa8d0ddda3c0febda,0xee7de48b1dd0ad19,0xbda298b4bde198bb,0x5ad19da4c0ffbdaf,0xe34bcee8de34b2dd,0x5c6f9641d4b319cd,0x6696abdee79d65c6,0x5491495a9d649b8d,0x932931491591deee,0xeed9e59306593531,0x29479435930fe19f,0x9141479179179179,0x7917914791979417,0x79b9479479479414,0x343434343ecdccd4,0x68968958954dd3dd,0xbd1313b989389389,0x93cab92ca2ca67df,0x63e36e1891091fe8,0x900d21093a09b93,0xcab9e6d3a1092]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0x1504809249315048,0x7623104d97292493,0x310461d7623104ab,0x4c4762310473d762,0x47623104c9762310,0x310467d76231032d,0x4a9709215040b762,0xb76231047c762310,0x762310db66231041,0x142d047623131d04,0x486239315048623,0x3931504889239315,0x48aa239315048092,0x5040b7892352d150,0xb8723104a9872491,0x3939915048231041,0x504725c393150482,0x39977d15048238c1,0x83d6239493150482,0x23b0d1504723504]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 773) (nx := stop_X7) (decH stop_P8 924 [0x7091091c90910917,0xe1ca0910937d1091,0xb91091091b91092f,0x7903903901b91091,0x5c0f39079392939,0xa039037d39039019,0xd590439046c0f39c,0xd9595591959559c0,0xdd14d37c0f59aa59,0x19119592ddc0d191,0x93fec0d15ee14daa,0x91914feaa1959195,0x35971daa1aa59195,0xf559da59eb459fb,0xad4a59199c0f598c,0x9cee343bee4e959c,0x117e595fe7ee3145,0x4594594144a4ac0f,0x54194c7d4a4144a1,0x27e23419bc0f4e94,0x194594259259468e,0xcc0f19eb9b19fb9b,0xb19b9190bd7a1959,0x194147a6fe198ee9,0xe5193b5097a4197a,0x195da53dc0f519a9,0xe19523a23a5193a2,0x1977e5195657fefd,0xa5593b0dd53ec0f5,0x599959519599919d,0xeb4658fe0ee19599,0xf459fc0f5454fb4,0x19454da5da54190d,0xf5eb5fb544fe9fe,0x969d5192d0f5591d,0x1541451911943b51,0xd505101075757565,0x50a10a504e24d148,0xda59eb2959fb3597,0xa59198ae59afe559,0xdd294a59e959cad4,0xe31329596dd32935,0xa3d0f17dd59cfebf,0xa134a3594a593134,0xb9459dfe454da294,0xb194040104060634,0x59efe19eb9b19fb9,0x97a19b9190bd7a19,0x3137a8dd19ffe9b1,0xd0ffb297a3197a19,0xb1c3b1c3b1c3beb4,0x9b1c3b1c3b34d1c3,0xfeade434d3fe000f,0xa7d34d4ede9b34d5,0x96c1959193ee9b19,0x195919591935d0f1,0xe59454100f34796c,0x6d0f59458e100ff6,0x5945948d0f197d0f,0x10d9a110d4adf9d4,0xc919a1a1d110d791,0x159014901602187d,0x14f3d148dddbd19a,0x15961dd91d9200f,0x91c983d1d919a159,0x66d00d141f1ed91d,0x249ddfbd28a21d94,0x926926921209300f,0x76d2d907d212bb20,0x97c93972d92092d9,0xc939c9158d391c93,0x9add399939693969,0x6939d986d39d939c,0x21212128a239d939,0x42d2d9207d121add,0x3a49c93a48a892d9,0x3a891fe3a49d0f89,0x3aaa3a893a09400f,0x60603a89500f3a89,0x9d4dd39bdd060670,0xcdd2a292a29024d5,0xa2932d292a294a29,0xae2a600f62a40d02,0x4a02ae5d294a2a09,0x2907a4bd0ddd4a2a,0x7a02a700f029032d,0x27a07aedd029081d,0x229121232a9cc2a9,0x90ed12bb1212fdd1,0xf128a21209ea22,0x920ed10921293d8,0x6900f1bb8e996f92,0x8ebd0fad0f675d0a,0xba7e990af944d0a8,0xa490a44d0aa00f1,0x180844d49cd0fe8d,0x18150d8dd0f81818,0x1091718180b00f18,0x91ed1091717c909,0x1091091091091091,0x93910910969109ea,0x9e6ec00f57f969f,0x9ad99097c975d00f,0xf00f09ea99e00f0b,0x99700fefe010f90d,0xd0f1bd99fa997997,32686]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 32 [0x8b10487230a10487,0x504723131d048723,0x82393d15047230a1,0xd150472315049bd9,0x97623104d9872371,0x8723104c48723156,0x93991504823104c9,0x4825c3991504824,0x504a99b825c49315,0xb823150694a98231,0x4a9cc8231504a90,0x2315f2d04ba82315,0x1504c486231507a7,0x9809231504c48623,0x31504c986231504c,0x4709231504c98892,0x150467d824915069,0x88923150cad48623,0x3c488923150405d,0x23150487d8092315,0x6231507709]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 773) (nx := stop_X7) (decH stop_P8 895 [0x10f29e92922d2a29,0xe2029e9060606061,0x2bd20e90210f2abb,0x43d79b4ee90fd0f8,0xf0297932d790797a,0x7a310fcbe792a0e0,0xc0f4e7a7981d7a79,0xa0410f6c02a07906,0x6060660e2902a02,0x92a29cdd2a29e906,0xf8e2a510f2029e92,0xe901e0f85bd20e90,0xde5b610f99097c97,0xf2e0f0947d99096,0x910491d97d97d93e,0x10141ce1042e104,0xf29010101010101,0xdfe2920262026271,0x204242810f80cd20,0xfdad2420250d8ea,0x5e0f2a20910f44e,0xfabe0210f2a0802a,0xa62a792a71daa310,0xed8aa2ad92a62a02,0x2aaa7902a3ed7902,0x8daa02a02aaa02a0,0x4d07b10fa10ff977,0xda8d5ed07acd4edd,0x5d7edc10f7c10f6e,0xd560b9e60568cd7b,0x605618d503a20640,0x990640d8ed56087e,0x10101029028d502a,0x14069ea109ed1040,0xfc2b0d210101001e,0x12092fdd1212fc28,0x3902120923db00f,0x903901ed39079039,0x606060390699ed3,0x16065c616060606,0x2b54d4010104eae1,0x4d02b6e0f02b654d,0x54d064dfae2b02b5,0x3a18e0d10f2b04ed,0x9cd64d2b7dd02b0,0x101010101061061,0xe1016010615c6101,0x60164d0101064d0b,0x900f1b61b67e0f1b,0x1b65c61b64a60916,0x4a1b76ae1b61b676,0x81a84a61b64a61b6,0xa8381a81a8698e0f,0xe0f3831a31a81a81,0x50c50c54540c4cb9,0xee10f4540c40c50c,0x20f429ffef10fbf,0x220f4a9120f494e1,0x196365ffd63b6449,0x26da63655d156191,0x23a23a56194cd63a,0xe490149641ea3d19,0xf7b4929d15497c9,0x3d018d50549749ae,0x495492692692d3ea,0x1916da6365dee656,0xa63baed636a9d156,0x7cd659996da6da6d,0x3d19995999595619,0x997e23eee52651eb,0xa25289252fab9d28,0xe2e262ab252bed5f,0x549549014943e289,0x9be0f7b49d8d1549,0x28d505497497ced4,0x969996999e3eb3d0,0xf320facd6495499,0xfded096520f0942,0x313c3d0949d3dd52,0x603159ce0f1f1d14,0x31363131313135c3,0xd220d2525252531,0xe0f523a23a23a522,0x9fe0fee0f244d24d,0xd25289b9d20f0f8,0xf4926e289d5e2622,0x7496a1f0f4901620,0x977b574977b49549,0x7b0720f05e7b07b4,0x10a1a20f920f820f,0xa170ad2d0a10a10a,0x5e0a10a70a490a10,0xf4294da40a10a11,0xdd8bd45edaedda2f,0xdf9d19429419bcd5,0x419d3d4a953d4ee]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x6 : List (List Nat) := decS stop_W 32 [0x2315077892315077,0x5059762315059709,0x7092315059789231,0x503d048dad231504,0x476a231504709231,0x92315047ead23150,0x4a0d76231048a72,0xb86231504d986231,0x150473d86231504a,0x4715d2315047623,0xaa23150470923915,0x425d809231504d98,0x3150435d88923150,0x80923150445d8892,0x5044a8092315043b,0x86231504a9809231,0x5047c809231504a9,0x92315047c889231,0x5041b862315041b8,0xc8623150db789231,0x231504d9c]
set_option maxHeartbeats 0 in
theorem stop_I8x6 : LevelN true stop_T 8 stop_D8x6 := levelStep_fast (nl := 773) (nx := stop_X7) (decH stop_P8 1178 [0xd20d74d20d74d20d,0xb89ccd4a9247edbe,0x2a9c2eb5e453d248,0x9f2d2898ba98b2a9,0x7d1d7a98b13e06e8,0xf9620f8cdced7d1d,0xf7d8b08bfed9bd07,0xad7b3e0ad3db20f0,0xff2dc20fa90a8b2,0x3da378b7e20f0ad2,0x6ddabd3da3c2d3cb,0xfd4ad1941d319dcd,0x4d319e3d35a63d30,0x4b892d0d2384d8b8,0x23892d0d2892d0d2,0x3d234b893ecd895a,0x4b25a289d2ec5e36,0xe16e8913d2894b5a,0xd394d3d1d75a4b23,0xd3794d394d373794,0x308d4b04b371fdbb,0x7ad7c3e0ae3df20f,0xf13d030f5a0a4b3,0x93293737230f0a13,0x3fa3293693630306,0xe06a0404308ad369,0x43f0f7b48ad147e9,0x3253d404046a046a,0x94f0f4313432463d,0x2123cb5f0f34232f,0xab2f92ab2f921e1d,0x4a1e932135912593,0xb1e913232125962d,0xde926f0f1bb00d2b,0x73fa329373737312,0x3d30d3d4736995d3,0x7f0f43013103434e,0x3d0cb8f0f34131f9,0x9f0fb924dc3db3da,0xbbf0f0f910af0ff9,0x90b9190b9191010a,0xd083d1082d7a19cb,0x6900d169cf0fb992,0x90b941b9ef0fdf0f,0xf0f19ba19d9199b1,0xa1959196ee9b193f,0xe19ba1999599959b,0x1f45419409ba2e,0x48fe197fe34b9459,0x9c0d56d419419119,0x2915972e15916012,0x159b6d1591aa1591,0x4dc0d114d0fdeed3,0x9198dc91c0d1a911,0x71daa1aa15901491,0xa143131aa1591591,0xbad313e91101f61d,0x3131330f3a934e91,0x904303131c7d3131,0x30fad30359201f0b,0x30313107934930b9,0x6c7697c973031301,0xcd301f09410f6c09,0xade0d7697401f7b1,0xe0dc91e0d7adc972,0xc91c91e0dc9e0dc9,0x76a7197dc91e0dd9,0xa71820fd97515272,0x83d168d2fdd91216,0xa1d9430f6ad9724e,0x96a1630fd9530f26,0xd13d8a2f2df0d7d,0xad98a28a1f0d8a1f,0xdcb8af0d2cb2f0d8,0xf92892f9289212a2,0xd2291d912126a892,0xba21289501f12900,0xd9272daa1d912a4d,0x9c9139739c93942d,0x396a39d96bd39d93,0x7c9397d9396a39d9,0xf396ac9178d39139,0xf601f2e924242730,0x2e925d2801f89701,0x28a56e209e5e2424,0x988d2892d924901f,0x6e289f5e20928a2d,0x1f6ab01fa01f046,0x404b91ead4b914c,0x414830f18096e104,0x396a139497493fd1,0x30fd20fd96bd39d9,0x3de3fd39a93fd391,0x5e3913991da20f39,0xa4c90a930f396a14,0xa0a40ac90a10a410,0xa10a30d9a0a9a0a6,0x830fb30f55ea30f0,0xaa4d0a9a530f0a9a,0x1da129313930f0a6,0x91bad313e91c30f6,0x1301d3293293691e,0x3131313293131313,0xf491701d1d41d01f,0xbe4a17aae16a1d30,0xde01f16aaad16a12,0x1619cd31431fdfe,0x6a4a6a1ddd4a16a1,0x4589414a14ae30f1,0x3a4dad8a4b943a8a,0x489489689634f01f,0xf474843989398948,0x914b9ead4146a910,0xe1094147474b914b,0x3031414f30f18714,0xd30359010f0b9029,0x793293030b930fa,0x3893031301303131,0x989b98974d48984d,0xbd99897be7a890b9,0x3434389011f3a891,0x899dd13137a89389,0x7a73e46e897a0b7a,0x43b41c429111f40b,0x1c3b1c3b1c3b1c3b,0xfcfe040f43b41c4,0xf49b19ba7d49b14,0xb4949b340f330f24,0xb4901491b49211f1,0x91b49749e49a00f1,0x1b491b052e1b4974,0x91b49aa4971b49aa,4]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x7 : List (List Nat) := decS stop_W 32 [0x4b4d9862310410d7,0x7d62319504623150,0x6231f2d047215049,0xfad487623991047,0x49b8624931047231,0x8231049b87623150,0x5049b8892315049b,0xb823106948709231,0x31040b8762315040,0x1047892315040b82,0x76230bd104762393,0x31d50482381d1504,0x7092319c50486231,0x191504723a7d1504,0x972393150410d823,0x315059a97231507a,0x48a823150597c72,0x82315046b7239915,0x421d8239915045a,0x4931504ba8239915,2]
set_option maxHeartbeats 0 in
theorem stop_I8x7 : LevelN true stop_T 8 stop_D8x7 := levelStep_fast (nl := 773) (nx := stop_X7) (decH stop_P8 972 [0x34195de4e9454194,0x4594995999040996,0xc78784869311f848,0x87840ce878432e85,0x39d7e87869440f87,0x9b10ff9798d8787,0xf097420f511f411f,0x11f575640fd6e540,0xfe297290de7711f6,0x93593be193193690,0x2938bd2931931931,0x913129329329abd3,0x59040fe10f312932,0x32105d1925119152,0x91e93593e9215931,0x919740ff3d119135,0xe91e959126d840fe,0x606060606295629,0x9329dcd30bcd2905,0x3029132903013032,0xd7cd04cd140ff10f,0xb9190501905bddde,0xd15957d0dbd10103,0xb9313b984e059f3,0x19046db90b930b93,0x303030101da030b9,0x101030305c36306,0x506060606050313,0x50258957e52c2525,0x1052c5101053503a,0x505050505052c510,0x940f12c010505050,0xa640fa40f6ed5050,0x5050fa28e50d00f2,0x505051905019038d,0x19bdd10105c15050,0x24d10b40f180d50,0x958948d505050505,0x8958958958958958,0x9580d510910954dd,0xad9a20ad10d80d58,0xa10d23210d9a1195,0xf9a14ee10d9a239,0x2521925219219200,0x91195919219fe219,0x9125912125921925,0xec40fd926fe1ee1d,0xd93811f1fcd23102,0x459911f19419461d,0xe29f929419419419,0x99440f854e9909a6,0xa11f877d99094994,0xb11f09d994990999,0x20f7909909d40f4,0x5903ace059079a9,0x9301cd106c05906c,0x4fd0a44fd0a05905,0xf0a10a410a84fd0a,0xa6a0a8f40f25ee40,0xf0a6aba0aba0aba0,0xa6a050f0a6a430,0xf0fa0990f948e0f9,0xfd9909a10ff97c11,0xe4d9909d10f2b099,0x97320fe11fd11f09,0x99a40f09c6e150f9,0x97538e250f995997,0xfce75f11f39d9959,0xea20272cd02028a2,0x350f202028a2720,0xb4da929021fa9202,0x4aea929a9f9b4da9,0x29a9b4da94caea90,0x95dd29a94edb4da9,0xac2d01d5a40fed4a,0xaf95ac2d05a01d35,0xd3dae5a05ae5a4c5,0x5a0301d35a3a901,0xd3035a35a3121f03,0xf37301fd35ae5d6d,0x373737373735a710,0x99099029c6d0a930,0xf99a9099029990ea,0x990990990990221,0x5fd8f9899450f099,0x808f9321f0f98f98,0x9082986980869869,0x6d421f39faea23d3,0x985ce5fd04ce8fa0,0xece08083985fd803,0xf11ae9ed08c8e039,0xed398396ce8740,0x8e9828399ee8450f,0xa8282828e98e982a,0x12d2828e9840f282,0x5b0610f9904301e9,0x90521f8047d99069,0x3990e95b034340e,0x3161aca43ca30e93,0xd1ca091aca2ce1ca,0xf5dc5db9ca09ca17,0xa51a559d49d34343,0xb93cab91a31a31]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x8 : List (List Nat) := decS stop_W 32 [0x31504823915041b7,0x9729623150486a62,0x892315048231504b,0x48aa8923150486a,0x9231504829092315,0x48231504d97c8aa0,0x150487239315a3d0,0xc9609215048a7093,0x862315e0d4623157,0x97231507d9723107,0x3105986231503d05,0x4b482315059d972,0x9231504b48892315,0x694862315069480,0x62d0d15046892315,0x3150461d77931504,0x3a10486230a04862,0x3a15046230a50462,0x42a823931504882,2331413]
set_option maxHeartbeats 0 in
theorem stop_I8x8 : LevelN true stop_T 8 stop_D8x8 := levelStep_fast (nl := 773) (nx := stop_X7) (decH stop_P8 892 [0xf6be621f70b70d7,0x91091091097c955,0xd71edd098dd1c4d1,0xd650f1c4d0b9ddc4,0x1314240f120f34c4,0xa1b7d41414016414,0xf344a16d1414144,0x1750f41314340f22,0x414da10721f16414,0x9414a4e17a1d7d41,0xf796b10414821f15,0xf9a21f6b791cb921,0xea93d1f9b21f0f91,0xb1691791bbf00f0b,0x1d21fc21fec17910,0x796b7969e6bec66d,0xb796b796b796b89e,0xe0ec39e00b791796,0x1ed1350f79fdd1b7,0x850f79200f1799ce,0xec0b300fec791791,0x84d8a274d8a21791,0xf423a62d2195e242,0x436de21f28912400,0xbaf21f241a5e28a2,0x23a72d239500f289,0x339f20fb20fba76d,0x97939d1d39479394,0x9490720f391dec93,0xd3979397390031f3,0x950f82d176e394e7,0x131f396ab30ff40f,0xa39030fc20f79394,0xdec939499a39f0d9,0x390a39492920f392,0x50f396a9a135e391,0x39aa390aa4d399a0,0x980950d80986a86d,0x87839869810f8786,0x398398783980962e,0x10c9069101079010,0x800f17ce0101090d,0x979a50f140101010,0xe7ddddcbd079079c,0x30f1e40f2fd86e9c,0xc9bac9d97c9fa79a,0xba6a99097c97c96c,0x92d950f09a5dba09,0x9ba6a996aba34e7b,0xd7bd6fdf97f97f9c,0xaed6fd76fd6cd7a0,0xa0dc9d77fd8ed0dd,0xfd7ced7fdbeda0d7,0xf6496d8e4969f97,0xf49695600fafec3,0xd2940d298b295d3,0x8b2ed1ad06ed8ed4,0x12ea9f97a97a9f7d,0x7a9b50febea97a90,0x1ddeed07a97a97a9,0x307a97a9b50f2ed,0x305a307c50f05a03,0x7e61ed50f110f630,0x9641d4b4dee50f0c,0x64bdb6db6db6db62,0xad04bdb6db6db6db,0x5a11d5a08d4b3ed6,0xe5a75a7022e5a73c,0xd3c11d3ca978fdfb,0xc11d3c75a11d5a11,0xdd0fd8fd75a711d3,0x475a75a78fd3ed02,0xd248919e43a24d0d,0x20d4d0d231f3a409,0x8433ea2d89484d0d,0xd14746ad40f47474,0x431f747331f7b419,0x4f50fa2d897d0947,0x500e03b5ed50747,0xc00f59540f150f03,0xdd05d0503065d150,0x60fe1d2b5019ded7,0xe7ed5c3d750f050,0x895692b5250f2531,0xd895531f3a539d25,0x952b5f2ee1d0953d,0x606069c50f292b58,0x974631f069fee290,0x1f097160f0ae097c,0x50f7a3e81d831f73,0x31fb31fa31f931f5,0x4e94e94f94ab47ac,0x40f060f234bbd31f,0x2d2942592594594b,0xe90606d50f29e92,0xd29c4ee9f31fe31f,0xb90606e50f29b943,0x9241fb9141f041f0,0x9cdd29e9060670e2,0xe29e9441f341f0e,0xf0b94bd29b906069,0xf990790b9641f541,0x90c9dbe0692a0510,0xd9841f741f05bd9,0x99eddebd02a99079,0x61dd9850fcce073d,0x929a2fdd902a02a0,0xd92a9392d9392120,0xcea50f650f3929a2,0x630f39239c40f21d,889901]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x9 : List (List Nat) := decS stop_W 2 [0x41ba982315044a7,8981]
set_option maxHeartbeats 0 in
theorem stop_I8x9 : LevelN true stop_T 8 stop_D8x9 := levelStep_fast (nl := 773) (nx := stop_X7) (decH stop_P8 113 [0xd8acb8acb8a30d8a,0xaab8aab0af98a30,0x8aa41f941f298af9,0xd9a4d8a29b41f27d,0xae20f30dba6a0aba,0xd8a30d230f8a0a8,0xfba8a30d8a0a8a3,0x6a0a8a6a940f0af5,0x2fe0ae30f6aaee8a,0xf6aadd8a0abaf30f,0x29100b90d10ba730,0xe10149010291c41f,0x9001d29041be107a,0x160f5be0e00f0b02,0x40b0101010104a4]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := (((stop_D8x0 ++ stop_D8x1) ++ (stop_D8x2 ++ (stop_D8x3 ++ stop_D8x4))) ++ ((stop_D8x5 ++ stop_D8x6) ++ (stop_D8x7 ++ (stop_D8x8 ++ stop_D8x9))))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append (LevelN_append stop_I8x0 stop_I8x1) (LevelN_append stop_I8x2 (LevelN_append stop_I8x3 stop_I8x4))) (LevelN_append (LevelN_append stop_I8x5 stop_I8x6) (LevelN_append stop_I8x7 (LevelN_append stop_I8x8 stop_I8x9))))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 290 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[9,18,15,12,30,1,25,7,6,29,28,66,16,20,78,67],[139,146,110,166,2,162,111,140,11,44,137,39,48,92,38,27],[127,310,74,41,114,177,57,54,69,387,480,198,490,482,91,93],[105,369,370,340,379,281,341,342,452,354,399,510,371,434,532,400],[402,535,403,404,415,416,321,337,424,521,411,483,373,307,505,528],[282,283,291,514,432,390,433,567,344,547,365,306,311,289,314,548],[290,292,330,331,334,335,459,536,394,395,389,297,350,351,308,323],[348,325,438,374,375,537,426,363,427,428,489,509,288,385,386,380],[381,466,431,339,343,407,512,391,408,409,455,513,336,446,515,516],[457,518,519,520,419,458,504,320,506,556,557,449,456,558,517,559],[382,524,443,472,475,461,463,406,497,420,421,501,422,485,473,476],[464,499,502,474,477,182,462,465,479,498,500,312,491,450,549,451],[529,530,570,393,531,545,551,552,553,554,555,448,284,338,437,453],[355,533,372,401,534,293,398,423,417,418,425,396,412,413,522,397],[414,484,388,356,444,565,328,364,566,384,300,367,303,368,305,445],[313,326,546,435,377,378,540,429,568,298,359,481,454,392,309,410],[294,526,322,346,287,436,349,523,345,329,286,527,507,439,333,376],[488,460,503,467,538,486,562,539,487,295,468,469,315,541,492,316],[301,430,542,493,317,302,470,471,318,543,494,319,304,525,544,495],[496,569,285,352,332,405,324,347,550,357,358,447,360,440,361,561],[353,560,508,478,511,441,563,296,327,362,564,442,383,299,366]]
def stop_D9 : List (List Nat) := decS stop_W 29 [0x6231046239915047,0x15048723150410d7,0x4ba72315048a723,0x4723150421d72315,0x315f2d0472393150,0x5049b72493150472,0x4cc72315040b7231,0x47231504b4723150,0x3131d50472315069,0x2315047623150472,0x4c4709231504789,0xa97231504c972315,0x72315047c7231504,0x623150762315041b,0x31503d0472315059,0x31504d9723104862,2]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 290) (nx := stop_X8) (decH stop_P9 1229 [0x5905909b590598b0,0x590590590590590,0x338dbb1a2ab1a059,0x1a2adbcb1a348d1a,0xc2c1c0cfb02020eb,0x2a26c2a5c4c202a3,0x88d78d0b68d1958d,0xc8db8d1ba8d2a98d,0xac2969299c698c7c,0x2969296929692969,0xce8d296929d8d694,0xd3af8d4ecdccc3ab,0x9d420d10d00dfc09,0x69d59d49d39d29d1,0xd0300908a89d79d,0x740d04a9d01999d3,0xd550d0205757575,0xb9580db970d2526,0xd9d2c9db9d0304a,0xd0400ad19f9de9d,0xd3c045757a0d04a9,0xde0d58a4d0dc0db0,0x1d101ad16101d4f0,0xd125cf91619a2ad1,0x19a41d20d31df921,0x9261d19a251d9a12,0xad203ad2322b232c,0xc949c971d4942194,0xc9492c949c94981d,0x1d2a1d2b91d4c949,0x1de1dd1d24c1d2bb,0xd105ad16142402df,0x412d8cf91614126a,0x2d6132d9941422d1,0x9612996996996994,0xd152d69969969969,0x38ad137ad72d1262,0x2d160d4c282d1aa1,0xad09adc2db2da2d9,0x2daadadcadbad0ba,0x212121e2de0d00dd,0x22d13d03d12aaf2d,0x100bdfad3beadaa,0xd01042bd1021bd01,0x43d01d1d33db9123,0xa95a90a90553da95,0xa90a950a905a950,0x393d83d73d63d5a9,0x3dfba3d50a153515,0xdd3dc3d5150510b,0x21de3da2d92d50ac,0xd0a5bd54bd0b3bd2,0xa504d0a505e1df3,0xd30930a7bd54b6bd,0x934abd3199bd328b,0xa0d34d24d14dab50,0x1d54d3944d62d539,0x31313131339564da,0x793d174ddb713131,0xa4d3913994dec84d,0xcbd30bbd3b4d1c1d,0x4deb7430931dbd32,0x304d4d82d141a3dc,0x40cd01fbd02ebd0,0x4d52d1e4d0309303,0x3b9115d91d05db9f,0xd23cd2cd301cd25d,0xbf9319345cd1934c,0xdc45df91983d35dc,0x9b1d65d39193955d,0x5b12106cd16175d1,0xd1215b95df9fc85d,0x808a5d0121215b7c,0x8029869829869b5d,0x82985a8cd0808080,0xd3ae4d86a9cd2980,0x4d45dd5dc5d34d24,0x5d83a83acd3a3848,0x3d06df5d50d2c1ce,0x36d26d16dd3dc3d2,0x1d46dd2d85d8a404,0x4dcd8ccd1bbcd283,0x40dd8fcd4becd198,0x966d89798956d790,0x9897989798979897,0x8979897948979897,0x5d76dba254dba05d,0xa32ddba31dd4a4d6,0x86df3d33d70d6c2b,0x5dd1b4dd03dd496d,0x42451df2d27dd6dd,0xbddadd3b9dd198dd,0xb6d616a6dd924cdd,0x6c6d6d96d96d96d9,0x4d115d6d96d94c6d,0xdd4b4d75de6dd6d6,0x80d7cf6d13edd13d,0x27d01d417d04d07d,0xd2ed1ed4b0ed0fdd,0x461d37d13d03d63e,0xd7ed6ed3b5ed24ed,0xaed2309ed364648e,0x1763d123234bed31,0xd6d123947dbcc5d7,0xd31ded3130ced339,0x23093230957d34ee,0xccd5d71773d127bb,0x976d21272d13967d,0x5a026ae92391e6d3,0xfd30d2fed3209ca2,0xe977d0da1fd2190,0xe90e90e902087de9,0xdca35d214dca0e90,0xb3d0202c4dcada74,0xa2dab0d06df5d97d,0x22fd0301012d07dd,0x1717b7d043fda7d0,0x7db2d116d0101717,0x1b9117df1d86db9c,0x124fda7d15a616a6,0xd0c01614ea6fd5fd,0xad0d36d26d010197,0xea102d96deac2d1e,0x25d57d095a095a09,0x9ca5d0143d77d8b0,0x6d6be7d32d16bd7d,0x96a096b1a6d71d5,0x187d40d9bf7d096a,0x90dacb5d7bb7d53d,0xd66d7b18d42d108d,0x3009f7d07b1b6d81,0x98fd7fd205757520,0x2e5d0204afd09fd1,0xcfd0bfd4a0b9f6d5,0xe10e00effdefddfd,0x7a4ad7d08a430e20,0x47a07a07a07a008d,0xd494d55d67d4a47d,0x6227d41d28de2d95,0xe11d2040e2321232,0x4918d61e7d49fa50,0xf4d6496496126496,0x12d4d1fa121244d1,0xd10d46dfac7de3d,0xfa37d121228df]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 29 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[38,27,29,30,305,306,294,291,300,301,295,292,293,307,281,283],[302,289,290,303,304,297,282,284,308,296,288,309,285,298,286,299],[287]]
def stop_D10 : List (List Nat) := decS stop_W 1 [36786246]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 29) (nx := stop_X9) (decH stop_P10 53 [0x1010101010510140,0x2919098726101010,0x9989796959493923,0xa0af9e9d9c93b9a9,0x7a6a5a4a3a2a1]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 18432388336909582479
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 18) (p3 := 22) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130116__k13
theorem PEqualNP.Outside.V_meta_130116__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388336909582479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388336909582479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130116__k13.upper, PEqualNP.Outside.V_meta_130116__k13.lower⟩
