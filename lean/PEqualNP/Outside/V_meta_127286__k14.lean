import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127286__k14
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
def rdK (raw : Bool) (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK raw tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK raw tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK raw tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r =>
        let v := Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z
        rdK raw tab n r ((bif raw then v else get16D tab (Nat.add 585 v)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK true tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK false tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def goG : Nat → List Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | n + 1, o :: i :: j :: bs, acc => goG n bs ((o, i, j) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])
def goC : Nat → List Nat → List (Nat × List (Nat × Nat × Nat)) → List (Nat × List (Nat × Nat × Nat))
  | 0, _, acc => acc.reverse
  | n + 1, x :: y :: g :: bs, acc => match goG g bs [] with | (l, r) => goC n r ((Nat.add (Nat.mul 16 x) y, l) :: acc)
  | _ + 1, _, acc => acc.reverse
def decC (n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) := goC n (unpack16 ws) []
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
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : (Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 && T.testBit p0 && !(T.testBit p1)) = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt2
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
theorem tooSmall_any {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [8451]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 7378697629483820646
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s1_P_2 : List (List Nat) := []
def s1_d_2 : List (List Nat) := decS s1_W 1 [258]
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)
def s2_T : Nat := 550573455530264484
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (3855,3,[3,1,0],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
theorem s2_s_1 : SliceProp true s2_R s2_T (8738,3,[2,3],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
theorem s2_s_2 : SliceProp true s2_R s2_T (204,3,[0,2],true) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(3855,3,[3,1,0],false),(8738,3,[2,3],false),(204,3,[0,2],true)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_2
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,5,7,8,9,10],[0,1,3,4,6,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,32,128,256,512,1024]
def s2_QM : List Nat := [1,2,8,16,64,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaa00aa00aa00aa,0xa0a0a0a0a0a0a0a,0xfff0fff0fff0fff0,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c,0xffa0ffa0ffa0ffa0,0xff0aff0aff0aff0a,0xa000a000a000a,0xf0faf0faf0faf0fa,0xaaa0aaa0aaa0aaa0,0xaa0aaa0aaa0aaa0a,0xa0a0a0a0a0a0a0a0],[0xf000f000f000f0]]
def s2_P_4 : List (List Nat) := [[2,1]]
def s2_d_4 : List (List Nat) := decS s2_W 10 [0x9519203150920315,0x7015520354520312,0x8560314523903152,0x3159520314956201,32]
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_4 4 [4112]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 10 = s2_d_4.length := by decide +kernel
def s2_P_5 : List (List Nat) := [[2,1,0,5,6,7,9,10,3]]
def s2_d_5 : List (List Nat) := decS s2_W 7 [0x1452031552031695,0x3152018427014203,138268988960]
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 10) (nx := s2_x_4) (decH s2_P_5 63 [0x400f012108210212,0x413800f21054123,0x7210101051206101,0xf12027031b00f60,137977995456]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
theorem s2_n_5 : 7 = s2_d_5.length := by decide +kernel
def s2_P_6 : List (List Nat) := [[1,2,3,4,5,6,7,8,9]]
def s2_d_6 : List (List Nat) := decS s2_W 1 [131860]
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 7) (nx := s2_x_5) (decH s2_P_6 13 [0x8716051401320]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)
def s3_T : Nat := 16782920098433788136
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,128]
def s3_QM : List Nat := [1,2,4,16]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_3 : List (List Nat) := []
def s3_d_3 : List (List Nat) := decS s3_W 1 [8451]
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_3 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)
def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P_2 : List (List Nat) := []
def s4_d_2 : List (List Nat) := decS s4_W 1 [8451]
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_2 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)
def s5_T : Nat := 12608019539934359288
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
theorem s5_s_1 : SliceProp true s5_R s5_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
theorem s5_s_2 : SliceProp true s5_R s5_T (17476,3,[2,3],false) := mkSlice (w := 2) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(3855,4,[0,1,3],false),(13107,3,[0,2,3],false),(17476,3,[2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536870928]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,9,10,11,13,15],[0,1,2,8,12,14])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,64,128,512,1024,2048,8192,32768]
def s5_QM : List Nat := [1,2,4,256,4096,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c,0xfff0fff0fff0fff0,0x5500550055005500,0xffaaffaaffaaffaa,0xfafafafafafafafa,0xf300f300f300f300,0xf000f000f000f00,0x5504550455045504,0xcc88cc88cc88cc88,0xff0cff0cff0cff0c,0xf3a2f3a2f3a2f3a2,0xf5f0f5f0f5f0f5f0],[0xfcf8fcf8fcf8fcf8,0xfa00fa00fa00fa00,0xfffafffafffafffa,0xfa00fa00fa00fa,0x500050005000500,0xf0a0f0a0f0a0f0a,0xaeaeaeaeaeaeaeae,0xfcf0fcf0fcf0fcf0,0xf0fcf0fcf0fcf0fc,0x5550555055505550,0xafaaafaaafaaafaa,0xfcfcfcfcfcfcfcfc,0xcc00cc00cc00cc00,0xcc00cc00cc00cc]]
def s5_P_2 : List (List Nat) := []
def s5_d_2 : List (List Nat) := decS s5_W 2 [354673842435]
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := by decide +kernel
def s5_P_3 : List (List Nat) := [[4,3]]
def s5_d_3 : List (List Nat) := decS s5_W 12 [0x5920412396458364,0x9044179204570441,0x3041232945064416,0x4549044122944509,329988]
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decH s5_P_3 3 [1]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 12 = s5_d_3.length := by decide +kernel
def s5_P_4 : List (List Nat) := [[2,0,1,3,4,6,9,8,11]]
def s5_d_4 : List (List Nat) := decS s5_W 29 [0x2305518305182365,0x230a959912305189,0x457123651230b951,0x2390471239057120,0x9572301955723051,0x64516923051230c,0x5230619552306512,0x451092305491230,0x91204512d9045513,0x3055104410920454,0x300a51f923051e92,0x1231a05513019512]
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 12) (nx := s5_x_3) (decH s5_P_4 54 [0x5500f14201013302,0x627701501700f404,0xf018801a00f063,0xd00fe00f202d00fc,282579426140175]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 29 = s5_d_4.length := by decide +kernel
def s5_P_5 : List (List Nat) := [[2,1,0,9,30,6,8,3,4]]
def s5_d_5 : List (List Nat) := decS s5_W 10 [0x3065712305182305,0x4412304512a20412,0x2304a51233a05120,5119434940362833]
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 29) (nx := s5_x_4) (decH s5_P_5 107 [0xf5500f18017010,0xfb00fa00f33067,0xf00f51e00fd00fc,0xf110f3706010f13,0x10f2020101310f21,0x610f0202020510f4,0x910f810f20710f21,0xa10f1110fa00f01,0xc10f2020201b10f2,0x50210fd00f180201,0x202a10f610f1d10f,0xf142026f10f04410,1125187072]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 10 = s5_d_5.length := by decide +kernel
def s5_P_6 : List (List Nat) := [[2,1,3,4,5,6,7,8,9]]
def s5_d_6 : List (List Nat) := decS s5_W 1 [74500]
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 10) (nx := s5_x_5) (decH s5_P_6 16 [0xa00f876501430120,51556057329]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)
def s6_T : Nat := 10272304543006887566
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,128]
def s6_QM : List Nat := [1,16,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_3 : List (List Nat) := []
def s6_d_3 : List (List Nat) := decS s6_W 1 [8451]
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_3 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)
def s7_T : Nat := 629387651618441404
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
theorem s7_s_1 : SliceProp true s7_R s7_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
theorem s7_s_2 : SliceProp true s7_R s7_T (85,3,[1,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(52428,4,[2,3,0],true),(43690,3,[1,2,3],false),(85,3,[1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536870928]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,7,11],[0,1,6,8,9,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128,2048]
def s7_QM : List Nat := [1,2,64,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0x4444444444444444,0xc0c0c0c0c0c0c0c,0xf000f000f000f0,0xfff0fff0fff0fff0,0xb0b0b0b0b0b0b0b0,0xcc00cc00cc00cc,0xc0c0c0c0c0c0c0c0,0xf400f400f400f4,0xf4f4f4f4f4f4f4f4,0x5550555055505550,0xbbb0bbb0bbb0bbb0,0xcc0ccc0ccc0ccc0c],[0x888c888c888c888c,0xff44ff44ff44ff44,0xc8c8c8c8c8c8c8c8,0x8c8c8c8c8c8c8c8c,0xffc0ffc0ffc0ffc0,0xc000c000c000c0,0xff0cff0cff0cff0c,0xc000c000c000c,0xf0fcf0fcf0fcf0fc,0xf030f030f030f030,0xccc0ccc0ccc0ccc0,0x8888888888888888,0xfafafafafafafafa,0x5050505050505050]]
def s7_P_2 : List (List Nat) := []
def s7_d_2 : List (List Nat) := decS s7_W 2 [23978070675]
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_2 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := by decide +kernel
def s7_P_3 : List (List Nat) := [[4,3]]
def s7_d_3 : List (List Nat) := decS s7_W 12 [0x3945408354123294,0x454084541242940,0x6944012594045647,0x9412496435609401,295]
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decH s7_P_3 3 [1]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 12 = s7_d_3.length := by decide +kernel
def s7_P_4 : List (List Nat) := [[0,2,1,8,9,12,13,4,5]]
def s7_d_4 : List (List Nat) := decS s7_W 29 [0x4550128350391235,83392474728648723,0x1245014548901245,0x5012993501246570,0x23501193550123a9,0x219350123c95b901,0xd901235021936570,0x5501350950123e95,0xf912350235657023,0x51236095010a2350,0x1a35012494701249,82915645329920018]
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 12) (nx := s7_x_3) (decH s7_P_4 52 [0xf12807712300f10,0x43700f82700f1260,0x10104b00f23a00f0,0x651210254351020,0xb00f6061e00f]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 29 = s7_d_4.length := by decide +kernel
def s7_P_5 : List (List Nat) := [[2,1,0,14,30,16,20,5,9]]
def s7_d_5 : List (List Nat) := decS s7_W 10 [0x12440123450122a4,0x501234a503a12350,0x3095012355012193,5126296889937938]
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 29) (nx := s7_x_4) (decH s7_P_5 105 [0x400f300f20201010,0xf600f20710202010,0xfa00f0810800f700,0x12012c00f0202b00,0xf031202020d00f,0x3020210f110f315f,0xf510f38716310f01,0xf6810f50710f610,0xa10f010510f10191,0x110fc10fb10fa00f,0xf1544061d10f610f,0x10f210fb00f40f10,4854007]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 10 = s7_d_5.length := by decide +kernel
def s7_P_6 : List (List Nat) := [[2,1,3,4,5,6,7,8,9]]
def s7_d_6 : List (List Nat) := decS s7_W 1 [4660]
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 10) (nx := s7_x_5) (decH s7_P_6 17 [0xf1081765043120,824896917258]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)
def s8_T : Nat := 10995706271387654296
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (240,3,[0,1],true) := mkSlice (w := 4) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(240,3,[0,1],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,128]
def s8_QM : List Nat := [1,2,4,32,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s8_P_3 : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := decS s8_W 1 [8451]
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_3 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)
def s9_T : Nat := 434041037028460038
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (15,3,[0,1],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(15,3,[0,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4]
def s9_QM : List Nat := [1,8,16,32,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s9_P_3 : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := decS s9_W 1 [8451]
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_3 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)
def s10_T : Nat := 16999096179132787688
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
theorem s10_s_1 : SliceProp true s10_R s10_T (255,4,[0,1,2],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
theorem s10_s_2 : SliceProp true s10_R s10_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s10_B s9_B s9_L (by decide +kernel)
theorem s10_s_3 : SliceProp true s10_R s10_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
theorem s10_s_4 : SliceProp true s10_R s10_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(21845,4,[1,2,3],false),(255,4,[0,1,2],false),(65280,4,[1,2,0],true),(13107,3,[0,3,2],false),(3855,3,[0,3,1],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 5 [4505799724564480]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5,6,7,8,9,11,13,14,15],[0,1,2,4,10,12])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,64,128,256,512,2048,8192,16384,32768]
def s10_QM : List Nat := [1,2,4,16,1024,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 5 5 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0x5454545454545454,0xfcfcfcfcfcfcfcfc]]
def s10_P_3 : List (List Nat) := []
def s10_d_3 : List (List Nat) := decS s10_W 1 [135236]
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_3 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := by decide +kernel
def s10_P_4 : List (List Nat) := [[0,5,1,3,4]]
def s10_d_4 : List (List Nat) := decS s10_W 1 [2428981]
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decH s10_P_4 5 [274960]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[3,4,0,1,5,2]]
def s10_d_5 : List (List Nat) := decS s10_W 1 [135220]
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 1) (nx := s10_x_4) (decH s10_P_5 8 [269505586]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)
def s11_T : Nat := 1880844493789993498
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : SliceProp true s11_R s11_T (51,3,[0,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(51,3,[0,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16]
def s11_QM : List Nat := [1,4,32,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P_3 : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := decS s11_W 1 [8451]
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_3 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)
def s12_T : Nat := 13744632839234567870
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : SliceProp true s12_R s12_T (85,3,[1,2],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(85,3,[1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,128]
def s12_QM : List Nat := [1,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 3 6 2 4 1365 4095 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s12_P_3 : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := decS s12_W 1 [8451]
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_3 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)
def s13_T : Nat := 10083150472395262958
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
theorem s13_s_1 : SliceProp true s13_R s13_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s13_B s6_B s6_L (by decide +kernel)
theorem s13_s_2 : SliceProp true s13_R s13_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
theorem s13_s_3 : SliceProp true s13_R s13_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
theorem s13_s_4 : SliceProp true s13_R s13_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(3855,4,[0,1,3],false),(13107,3,[0,3,2],false),(65280,3,[2,1,0],true)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 5 [4505799724564480]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,8,9,11,15],[0,4,10,12,13,14])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,256,512,2048,32768]
def s13_QM : List Nat := [1,16,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 5 5 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xbbaabbaabbaabbaa,0x3300330033003300]]
def s13_P_3 : List (List Nat) := []
def s13_d_3 : List (List Nat) := decS s13_W 1 [135236]
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := by decide +kernel
def s13_P_4 : List (List Nat) := [[5,0,3,4,1]]
def s13_d_4 : List (List Nat) := decS s13_W 1 [2163541]
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decH s13_P_4 5 [274960]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := by decide +kernel
def s13_P_5 : List (List Nat) := [[4,3,0,1,2,5]]
def s13_d_5 : List (List Nat) := decS s13_W 1 [135220]
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (decH s13_P_5 8 [22294786]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)
def s14_T : Nat := 9114861777597660798
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64]
def s14_QM : List Nat := [1,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 3 6 2 4 1365 4095 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xcececececececece,0xc4c4c4c4c4c4c4c4,0xdcdcdcdcdcdcdcdc],[0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xa2a2a2a2a2a2a2a2,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xc0c0c0c0c0c0c0c,0x3030303030303030]]
def s14_P_2 : List (List Nat) := []
def s14_d_2 : List (List Nat) := decS s14_W 15 [0x1319213092130433,0x4913625323913292,0x179306913059130,0x9302993028938713,45690922]
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_2 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 15 = s14_d_2.length := by decide +kernel
def s14_P_3 : List (List Nat) := [[5,10,0,1,2,3,4,6,7]]
def s14_d_3 : List (List Nat) := decS s14_W 12 [0x21c940421402134,0x6021402154021d94,0x2714021f94021e94,0x11a40210a4802140,2]
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 15) (nx := s14_x_2) (decH s14_P_3 17 [0xf800f870065432,0xfd00fc00fb00f119,3584]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 12 = s14_d_3.length := by decide +kernel
def s14_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s14_d_4 : List (List Nat) := decS s14_W 1 [531]
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 12) (nx := s14_x_3) (decH s14_P_4 12 [0xf900f876543210,721146]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)
def s15_T : Nat := 10068900775926164456
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_s_0 : SliceProp true s15_R s15_T (1431655765,7,[2,3,1,4],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
theorem s15_s_1 : SliceProp true s15_R s15_T (16711935,7,[0,2,4,1],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
theorem s15_s_2 : SliceProp true s15_R s15_T (4278255360,7,[4,2,1,0],true) := mkSlice (w := 8) s15_B s7_B s7_L (by decide +kernel)
theorem s15_s_3 : SliceProp true s15_R s15_T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
theorem s15_s_4 : SliceProp true s15_R s15_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s15_B s13_B s13_L (by decide +kernel)
theorem s15_s_5 : SliceProp true s15_R s15_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) s15_B s14_B s14_L (by decide +kernel)
theorem s15_s_6 : SliceProp true s15_R s15_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
theorem s15_s_7 : SliceProp true s15_R s15_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
theorem s15_s_8 : SliceProp true s15_R s15_T (983055,3,[0,4,1],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
theorem s15_s_9 : SliceProp true s15_R s15_T (808464432,3,[0,4,3],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
theorem s15_s_10 : SliceProp true s15_R s15_T (4042260480,3,[3,1,0],true) := mkSlice (w := 20) s15_B s0_B s0_L (by decide +kernel)
theorem s15_s_11 : SliceProp true s15_R s15_T (4278190080,3,[2,1,0],true) := mkSlice (w := 24) s15_B s0_B s0_L (by decide +kernel)
theorem s15_s_12 : SliceProp true s15_R s15_T (5242960,3,[1,4],false) := mkSlice (w := 4) s15_B s1_B s1_L (by decide +kernel)
theorem s15_s_13 : SliceProp true s15_R s15_T (21760,3,[1,2],true) := mkSlice (w := 8) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(1431655765,7,[2,3,1,4],false),(16711935,7,[0,2,4,1],false),(4278255360,7,[4,2,1,0],true),(65535,6,[0,1,2,3],false),(4042322160,6,[0,1,3,4],false),(572662306,5,[2,3,4],false),(3855,3,[0,3,1],false),(13107,3,[0,3,2],false),(983055,3,[0,4,1],false),(808464432,3,[0,4,3],false),(4042260480,3,[3,1,0],true),(4278190080,3,[2,1,0],true),(5242960,3,[1,4],false),(21760,3,[1,2],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 105 [0x1120030040000020,9043483678543921,0x2100503211102121,0x410321220410301,0x2330121040332122,0x1103021001001204,0x321120202150211,0x2030121221030111,0x2202031503211032,0x421303210412322,0x1221030311032212,0x2203221032203032,0x1110312120403311,0x1012041220321020,0x4332112203101102,0x1100211120211100,0x321122032211032,0x3122104012132204,0x1220412320210421,0x2311020312041020,0x3222104013222103,0x3220401212210412,0x5001020115043110,0x3104213022002001,0x1103320543301212,0x2313032314054332,0x1403201102111403,0x2210421103220313,0x220021113043121,0x3121102121202112,0x1212220433202200,81629951666814992,0x1204322122104231,0x3130321210210103,77127584443400241,0x4312102102131202,0x212110422103220,0x1010112032130220,0x2112400b00802101,0x1220103212220430,0x1324006009010321,0x2104213132304013,0x322212210321212,0x200700a040321123,0x2123105334211033,0x22500d00c0503431,0x31220225031120]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,6,7,8,9,11,13,14,15,16,17,19,20,21,23,24,25,27,31],[0,1,2,4,10,12,18,22,26,28,29,30])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,64,128,256,512,2048,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,134217728,2147483648]
def s15_QM : List Nat := [1,2,4,16,1024,4096,262144,4194304,67108864,268435456,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 105 105 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f00000f0f0,0xccccfcfcccccfcfc,0x3030303030303030,0xffffccccffffcccc,0xffccffccffccffcc,0x3300330033003300,0x4444545444445454,0xff00fff0ff00fff0,0xff000f00ff000f00,0x3333000033330000,0xfcfcfcfcfcfcfcfc],[52982716575792,0x8888a8a88888a8a8,0xfffff0f0fffff0f0,0xf0f00000f0f00000,0xffff3030ffff3030,0xf0f0c0c0f0f0c0c0,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xffccfffcffccfffc,0x3300030033000300,0xffcc0f0cffcc0f0c,0x3300f3f03300f3f0,0xfcfc0000fcfc,0xc0c0f0f0c0c0f0f0,0xcccc0c0ccccc0c0c,0x3300333033003330],[0xffcccfccffcccfcc,0xc0c0c0c0c0c0c0c0,0xfcfcccccfcfccccc,0x3333303033333030,0xcccc0000cccc,0xcfcfcccccfcfcccc,0x4444f4f44444f4f4,0xc0c00000c0c0,0xaaaafafaaaaafafa,0xf0f00000f0f0000,0xcccc3c3ccccc3c3c,0xeeee0e0eeeee0e0e,0xaaaaeaeaaaaaeaea,0xb0b0b0b0b0b0b0b0,0xffff4444ffff4444,0xffffc0c0ffffc0c0],[0x3030000030300000,0xcfcf0000cfcf0000,0xfffffcfcfffffcfc,0xf0f0c0c0f0f0c0c,0xf0f03030f0f03030,88304527626320,0x5050505050505050,0xffffaaaaffffaaaa,0xffc0fff0ffc0fff0,0x3f000f003f000f00,0xff00fffcff00fffc,0xff000300ff000300,0xffff0c0cffff0c0c,0x3030f0f03030f0f0,0xbb88bbb8bb88bbb8,0x7744474477444744],[0x3f0c3f3c3f0c3f3c,0x3300cfcc3300cfcc,0x8888e8e88888e8e8,0x8888282888882828,0x7744575477445754,0xbb88aba8bb88aba8,0xff44fff4ff44fff4,0xbb000b00bb000b00,0x8888b8b88888b8b8,0x3300fffc3300fffc,0xcfcf3030cfcf3030,0x3f0c0f0c3f0c0f0c,0xf0f3c3c0f0f3c3c,0xff003f30ff003f30,0xff00cfc0ff00cfc0,0xffffe0e0ffffe0e0],[0xe0e00000e0e0,0xf0f01010f0f01010,0xe0eeeee0e0eeeee,0xeeeee0e0eeeee0e0,0xe0e0eeeee0e0eeee,0xffffb0b0ffffb0b0,0xb0b00000b0b0,0xf0f04040f0f04040,0xf4f44444f4f44444,0xbbbbb0b0bbbbb0b0,0x4f4f44444f4f4444,0xfcfc0c0cfcfc0c0c,0xff00ff30ff00ff30,0xff00cf00ff00cf00,0xcfcfc0c0cfcfc0c0,0xf0c0ffccf0c0ffcc],[0x3f0f33003f0f3300,0xf0fcccc0f0fcccc,0x3333f0f03333f0f0,0xffcfffccffcfffcc,0x3000330030003300,0xe0e0e0e0e0e0e0e0,0xeeee0000eeee,0xfafa0000fafa,0xffff5050ffff5050,0xf0f0a0a0f0f0a0a0,0xa0a0f0f0a0a0f0f0,0x5454545454545454,0xf3f30000f3f30000,0xfcfcf0f0fcfcf0f0,0xbbbbaaaabbbbaaaa,0xfafafafafafafafa],[0x5555000055550000,0xc0c0c0c0c0c0c0c,0xcccc0000cccc0000]]
def s15_P_4 : List (List Nat) := [[103,104]]
def s15_d_4 : List (List Nat) := decS s15_W 25 [0xc521606c52165c05,0x55690596a5521607,0x5b94168957a69059,0x52f912975b941629,0x524c9629524c9689,0xa52f92975521a607,0xa55821290a581602,0x69c521608c581290,0x1bac52411b895241,0x296a5216896a5241,0x1629527a16895216,0x163cc52163bc527a,2]
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_4 2 [16]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 25 = s15_d_4.length := by decide +kernel
def s15_P_5 : List (List Nat) := [[104,103,101,85,102,86,17,97,87,115,117,100]]
def s15_d_5 : List (List Nat) := decS s15_W 114 [0x91d96062391d9606,0x600a62f91d960624,0x30623912b30621d9,0x6239130da624912b,0xdc130da6249130da,0x160e96213ec0da62,0xfc6249160e96239,0xa62f9160e962416,0x624168a8962160e9,0x1a6930562f9168a0,0x9302a5621a693052,0xd3a6269302a526,0xc62fb6934a062130,0x6930595626934a00,0x93a6496930595639,0x2c130593a61c1305,0xa693056269306a56,0xa107621306a3a627,0x16054110d3052099,0x6897620916076b94,0x1607624162976241,0x68979624c96052f9,0x3076241629796241,0x7562096075621a1,0x2a7521a307521a3,0x3930756846075623,0x4689756849307568,0xf960756246297562,0x7a307562395a0752,0x34a020d681a13052,0x305951a130595621,0x6389621a163061a1,0x2a68210aa1962091,0xa568216019682130,0x195681302a581302,0x2a5130592a568160,0x196216302a613059,0x9682416896216389,0x56821600a6824162,0x5684162956841689,0x5684915a0581600a,0xa6243030d581306a,0x21600aba6241689b,0x596a5627a134a06,0x163b57a130595613,0x9133b5239133b524,0x411b0524161b0624,0xd1305241689ea62,0x132956250d130524,0x3296239163896239,0x6a62391329523916,0x295621606a521630,0x9624916389624913,0x6249132952491632,0x5627a160527a1630,0x213290a562f91329,0x63890a62f9163896,0x132952f916329621,0x90a52163290a62f9,0x5a05215a06a52132,10145]
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 25) (nx := s15_x_4) (decH s15_P_5 250 [0x3454340212402124,0x60f12a60f4960f67,0xf721323950f0808b,0xf0c60f12d60fc60,0xe60fb50fa50f32d6,0xfe60f6a50f35f60f,0x170f070f5070ff60,0xfe60f170f63270f,0xf080940968f60f27,0xf470f0161323850,0x5450137470f091c5,0xf240950f50904054,0x50f1e50f21936d50,0x30f1d50ff50f619d,0xf170f6241219312e,0x60f3670f270f670,0xf5715770f019770f,0xc60f1450870f260,0x53673536970fd60f,0xf63573a70f63031,0x4a70f970f67353b7,0x101d70f24c70f102,0xd70fc70f3142360f,0x2901f70f24e70f01,0x5f70fe70ff30f02,0x80f1770f41470f2,0x404e70f180f2c70f,0x12360f10d70f180f,0xf70f080f360f070f,0x50670f2902940292,1281]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 114 = s15_d_5.length := by decide +kernel
def s15_P_6 : List (List Nat) := [[17,102,85,101,97,86,90,98,91,103,104,62,63,53,54,51],[95,89,81,94,73,88,59,64,75,100,61,136,138,139,143,165],[167,96]]
def s15_d_6 : List (List Nat) := decS s15_W 193 [0x13070d660d241306,0x90d624180d30624,0x57241a0d3062413,0x57241d9606241d96,0x72412b3062412b30,0x1d930572391d9305,0xd306241d9ca06249,0xd6c0d241306241b0,0x992434b0624130d0,0xb41a93062434b056,0x1e0d3065b4130565,0x1d0624f0d130624,0xda624130da572413,0x9624160e95724130,0x239130e95724160e,0x3011d6249130e957,0x1306241ca0e96241,0x75624130796b924,0x30566b41a9306243,0x8a06241c93066b41,0x5624168a06249a1,0x62091303a6209693,0x130193a626930195,0x69c9306846930562,0x934a06841303a624,0x3059562416306246,0x30574130593a6469,0x562421d305624696,0x2496930562396930,0xc1303a62416303a7,0x1307722c1303a621,0xa076249a1076249a,0x7b7b941307b62434,0xb941307962091307,0x92091306b9430756,0x941306b92130196b,0xa9306b941305968b,0x3077b9413056b941,0x9307624160762416,0x7797418b3079624c,0x6241630797209130,0x24c9307962416079,0x130796231d130796,0x796209130796241d,0x7748b30756213019,0x920930762091a930,0x9307562091307579,0x1975699230197620,0x3077841a93077230,0x7578413075799824,0x9756843075682430,0x7572451d30764305,0x756246075624630,0x75623930756245a,0x568091a93062493,0x62091c930680913,0x91305956209134a,0x9130aa62099a1306,0x1630620916305720,0xa130521a13056209,0x1d3052091ca30621,0x19781a930196216,0x6821301957998213,0x21c9301968130195,0x197979b82130197,0x9562134a01968213,0x629a130196130591,0x21302a562130aa19,0x21630195721302a5,0x213071d521630196,0x841305621ca30196,0x4130aa78413081d6,0x4c930682410aa682,0x4160682416307992,0x16305724c9305682,0x415a056841605684,0x4913056839130568,0x430ab5684c930568,0xab7969b24c93068,0x30569924bb306243,0xba62410aaba624bb,0x6241634a0724160,0x2134a00c62fb134a,0x6305957413091d56,0x595639130595641,0xa057241630574913,0x723913fa0623913f,0x913fa0624913fa05,0x30cb6239130cb624,0xea624133b562491,0xea6239130ea62416,0x6239163057249130,0x2491630572391630,0x4163895724916306,0x1329562416329572,0xa572f916305724,0x3296241638962163,0xa62f9163062416,0x7962415a07962163,0x7249130796239130,0x9135a06239135a05,0x5a06249135a05723,0x5621306a5624913,0x62a1d1ca30627a13,9070381853]
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 114) (nx := s15_x_5) (decH s15_P_6 1763 [0x4321201404054569,0x3691491412424920,0x9a60f960f4059038,0x42c60fb60f05905,0x13031249e60fd60f,0x9960f109830f730f,0xa60f3193d60f0940,0x1313161e60f19419,0x212040546913610f,0x2012320202683053,0x4249145047401449,0xf60f059683831449,0x1170f2059131070f,0x594059059063270f,0x70f0142470f370f0,0x670f590590594025,0xf09109f60f4770f,0x319070f842124337,0x3138435231470f19,0x691373616610f137,0x8020105321204054,0x5204740144920123,0xf2084870f078249,0x9b70fa70f8970897,0x510891319903d90d,0x3c70f53503c30f51,0xe70f31023037d70f,0x4040474030303031,0xf40474740894a940,0xff70f71a05404300,0xe90205912023080,0xf180f7406e939292,0x801a0891a10e9280,0x4480f380fe906790,0x4747038914203705,0xf4580f892434097,0x3680f23419894218,0x3392914343280f4,0xf53414291091035,0x4194394353380f78,0x22a7413480f43513,0x8020120204242137,0x140f062980f62420,0x262426143a64602a,0x92669a20f5656569,0x6246268606841466,0x24a03610526143a,0xfc80f3a80203240f,0x84982e80f020d80,0x40f74a16980f8627,0x440f6392976340f2,0xf090f3a5a4025250,0x410925145a725190,0x2512394319253229,0xb925269951575050,84607979548057650,0x540f0369763072a6,0x6290f240f04a1060,0xf490fc9390f010d9,0x3c902016199d9590,0x3620690f20203637,0x7343067046020212,0x990f890f790f0108,0xc980300f61a9403,0x8630c90879080808,0x390f0640f108610f,0x90f80832c98790f2,0x20281a2c90fb90fa,0x92092120246d90f,0x890f2c912482d90f,0x1232192192b20f28,0xa40f028990f2e90f,0x150f90f575016101,0xf107c20f5249535,0xa0f1a0f10610130a,73343105415328002,0x6740f536951740f6,0x5390f013a0f2905,0x5394a05014a0f031,0xf511912906392910,0x3490fa70f51193a0,0x50f1195750f1a0f5,0xf750f1911951197,0x599519590f290fb7,0x52a0f1f90f51840f,0xd9131b95b95151b9,0x7149a40f1631613,0xa800f6a0f0306a76,0xfa98a0f32f90307,0xf90a95037aa0f09a,0xa0c40f7249272737,0x7267a800fd40f076,0x10f9021030fe40f2,0x179106ca0f79ba0f,0x9f40f1031310f979,0x6a30613693702124,0x213209da0f230936,0xd50fba0f8a0fc70f,0x9909b92050f23093,0xf30930930999232,0xa0f6a0f09690f2d7,0xda0f323ca0fd50f9,0x310aa0f20310239,0xa203ea0f03929329,0x761313f931313107,0x5161701450474073,0x7a501474698766a,0xb0ffa0f740800f1,0x45a75a40401b0f50,0x790f40250f054741,0xb0f403a9510aa0f5,0xf5404b0f5e93b0f2,0x920f5409409505b0,0x1914516b0f5890f4,0x5990f43545b0f194,0x47a95745475458a9,0x75477b0f7b0f4757,0x4804652040404369,0x4015409b0f508b0f,0x2092292121023929,0x92ab0f1212f70f13,0x1686080f83239211,0x1098791080140686,0xbb0f18180f184179,0xb0f8280f58481198,0x131420139290479c,0x3141091091209314,0x932093193194319,0x2db0f04021931195,0xb0f05204fb0feb0f,0x202c0f41c0f0c0fd,0x2091eb0f09520425,0x93fb0f1920943c0f,0xf1390921944c0f21,0x370f960f131425c0,0xc0f7c0f091096c0f,0x2314ac0f9c0f2928,0xf329194291413929,0x70fa60f831352bc0,0xfdc0f19119cc0f34,0x4390d0f5fc0f2ec0,0x2c0f391313929232,0x90fcc0f6c0f0090f,0xf190f013132b0fa,0x3b0fb90f1dc0f7c,0xa0c50f2d0f1d0f8a,0xf8c0f360f5c0f0a8,0xa0c50fec0f0abc0,0xf095360f8ac50f8a,0x8952c90f1d0f13a0,0xd0f35192da0f1531,0x59059793234b0f22,0xc80f870f090f440f,0x8b0ffa0fea0f4a0f,0x3134d0f13d0f3131,0xb0fd80f190f05901,0xd0f360f5d0f0a490,0xf06908d0f0a7d0f6,0x91093d0f1670fb60,0x970f5296d0f5d0f0,0x15ac0f299c0fe80f,0xf39291513910989,0xfc60f39290d0ffc,0x7d0f193194d0f377,0x9239b0f1b0f28d0f,0x91041c0f0407931,0x94119254c0f22941,0x21419429253c0f23,0x9050f1093094214,0x91093920f4091992,0x4099d0f209d90f20,0x8352309439050f09,0xfb919b20f193195,0xf519219119319184,0x840f195b0f419ad0,0xf9c0f2109132992,0xf21350f29d0f09ac,0x31931bb0f6b0f580,0x5ad0f190d0ffc0f5,0xf680f3b9515450f,0x613613153cb0f5e9,121069873]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 193 = s15_d_6.length := by decide +kernel
def s15_P_7 : List (List Nat) := [[102,101,17,97,85,9,91,86,2,3,90,98,81,73,53,51],[59,136,75,64,15,61,66,63,22,8,62,54,135,137,140,89],[151,77,235,84,95,67,83,41,166,68,179,180,181,184,185,88],[43,94,263]]
def s15_d_7_0 : List (List Nat) := decS s15_W 67 [0x130d1d6241c1d306,0x9307241a9d930724,0x7241d9305799241d,0x4134b06241d9300b,0xa930e975b2413062,0x9579924130e97241,0x24130e90b724130e,0xd24130624130e1d6,0xdb57241a930db7f1,0x799eb24130724130,0x4102d306eb241305,0x4130762413012d62,0xa938a076b2413062,0x22d524138a057241,0x1962096913062413,0x7824691307269130,0x4693056246913059,0xc241306241303a62,0x432d13053c413053,0x24130772413077b7,0x307797b9241306b9,0xb307724130796241,0x1976209130762418,0x5977824130772130,0x76241a9307724130,0x5624130757992430,0x5968209130624307,0x62091a9306209130,0x2091305699209130,0x21301962091300b6,0x9301962130591968,0x195699213019621a,0x3052130190b62130,0x4c5241304c62442d,0x1307841a93062430,0x568241305799824,33811]
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 193) (nx := s15_x_6) (decH s15_P_7 1545 [0xf960f6041b00f15,0xf6a00f1a00f10a6,0xf3131a60f3561b0,0xf030d00f51701b6,0x60f059059c00f0c0,0x903016901020414c,0xb921210169d60f16,0xfa60f23f60fe60f2,0x10f270f10170f070,0x41421310f1370f2,0x510f010410f0302,0x570ff90f90470ff9,0x101f90310f0210f1,0xf670f6041710f150,0xf970f870f6450770,0xa70f30810f561710,0x71770f31c70fb70f,0x402d70f295901301,0x90a70f29aa029041,0x169010229590b905,0x91690301da870f19,0x10169b91691e70f1,0x70f23080ff70f212,0xf10280f180f2b97,0x1a10f1480f910f38,0x23912492970f4282,0xf2b92b92092b70f3,0x80f190c10f010b10,0xf12680f19b90f905,72514512540862736,0xf0851018501291f9,0x5915915d10f0d10,0x4212b94145915901,0x914212121421e10f,0x202310310306906,0x50307202b91f10f7,0xf1020f15b910150,0x893a604d92150902,0x80f3765d94a85850,0x317089315ab80fa,0xa4040425a4590713,0x859d80f290a80f6a,0xf242894094246429,0x421220f4120f4e80,0x2809b80f6394494a,0x5320f1320f185464,0xf51795795420f79,0x9079520ff80f7952,0x700f151520f090f7,0x90f199190f151515,0xf3a953535620f352,0xf309300a1490f390,0x956a318931309590,0x9a9690fc9a9c931a,0x50c9516a17ac9a9c,0x90ba890fa9c95356,0xf2121990fa9c90c,0x90f6a18b90f323a9,0xa24a823182d90f1c,0x390f32190f1f80f6,0x6a31808391890fa9,0x8937ae90f21216a1,0xf103490f90f7182,0x90f728123121390a,0xfa9590f32290f10,0x185820f7820f7899,0x185071031ea71ea3,0xf145894085ea1ea,0x93a0f2a0f1a0f460,0x904a0f64a9405901,0x61961965a0f42945,0x196190fa4a0f6197,0x619121987a0f6196,0x636697a20f63669,0x20f8a0f719690323,0xa0f6aa0f3199a0fa,0xca0f37681923130b,0x303170323135da0f,0xa0f41210fa896071,0x19ca4d90b0ffa0fe,0x2321b0ffa6430b24,0x7a2b1b0b2062b0f4,0x34906b0f415a3b3,0x3423afa33917b0f4,0x325b44b743236274,0x19063a1961907346,0x519819f9121b0f60,0x95ab0f6ca119d919,0xf8a0f1905a0fd927,0xfd95d9579504b2b0,0xb0fdb0fcb0f19bb0,0xa0f19994215cad9e,0x515cad9599195b49,0xa23510c0f4fb0f14,0x919aa0f31900a00,0x5350919893413104,0xc0f3c0f2c0f1c0f6,0x291410b0f295c0f4,0x968619042d91d918,0xba0f6ba062c9508,0x3a0f68656600f165,0x1596c0f6565621d9,0xca0f64598945404,0x322a0f31a0f59121,0x44a61c0f4bb0f845,0x9060616191619146,0x128616916987c0f1,0xf19fb0f1cb0f540f,0x4a861540f18262c0,0xfea0f41210425894,0xf64121ca4d945fa0,0xf4db0f8282409da0,0xf2404250948463c0,0xf249c0f8c0f2640,0xf248cc0fbc0f4ac,0x7a0f604394394864,0x40f2626b2420ab0f,0xf20c0f4eb0f6b26,0x6b46b6c0f65c0f4c,0xc0f7dc0f08a050a5,0x294b7797fc0f290e,0x79050420f058a79,0x2d0f1d0f05050d0f,0xc0f0aabb0f792902,0x792790169079049d,0xd0f792190701cb0f,0x79497da790790da3,0x24b75d0f4d0f2020,0x202797d0f6d0f490,0xfdb0ff80f792020,0x91d0f0ec0f7039eb,0x7928d0f04907904,0xa507901199d0f049,0xfbd0fad0f9950a8,0xfd0fed0f29dd0fcd,0x720f21295b0e0f1,0x5995700f1995720f,0xf9959951e0f99199,0x20120159aa0aa2e0,0x9941499023e0f991,0xb0f179199139ad0f,0x4e0f12199bd0f19f,0x6e0f5e0f39139199,0x25b48e0f7e0f2121,0x90f1212123949199,0x9dd0fcd0f20c0f41,0x1399e0f19912e0f9,0x991991019912ae0f,0x7b4509140145085,0x905097b07b5097b4,0x235930593009205,0xfdc0f0291c0f329,0xfce0f9a09ad0fa4,0x930302913130a4,0xbd0f72c0f3230693,0xee0fde0f75320309,0x3231359a701fe0f3,0xa351f0f0f0f30289,0x2309589313230a78,0x209cd0f74c0f3230,0x2782f0f309309709,0xf234f0f3f0f2250f,0x327f0f6f0f7095f0,0xf278b23250f25831,0xf3c0f390f323250,0x9dd0f8bec0f725c,0xf1318f0f38b378b,1232377759]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := decS s15_W 25 [0x41c93068241c9307,0x1307979b82413072,0xb306824130ab7824,0x30ba78241306241b,0xd5241305ba799241,0x5624134a06241352,0x56249a1306413059,0x5724130aa624130,0x7241305cb72413fa,0x24163057241305ea,0x2413057972416306,0x391305624135a057,0x41ca306249130562,2]
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 193) (nx := s15_x_6) (decH s15_P_7 785 [0x930293293295930,0x43baf0f8f0f31323,0x4342403230459293,0x2309359364c20f59,0x20f0b0f4490f3404,0x93b429ed0f4fc0fc,0x323530313c20f18,0x6936342f0ffe0f34,0xf75323620f306931,0xe0f3de0fa9319fd0,0x289590f731af0fe,0xf30a78a1f0f0f0f3,0x320e0f7230b21aa0,0xa3290207bf0f3b36,0x93295a3093530a38,0x2931bf0f319f0f32,0x893a303130403145,0x5634df0fcf0f340,0xa189315a39a090a,0x132317dacf0f3169,0xef0f76909693a369,0xdf0f382893283273,0x3ff0f2329a339749,0xf573723e20f7d20f,0x20202009f20f0f20,0x4028947a001f2040,0x91201f4049101f01,0x3a0f4690fc92093,0x30f4091e0f40d0f,0xf2020301f09030f4,0x1fba501f06026401,0x20209490919a0960,0x26c0f6890fc92020,0x59ba02e0fba1d0f0,0x80f2905902305930,0xf02902a0f1a0f3d,0x15a3093e0ff40f2d,0xf40f0930f40f2893,0x28937a9b2b909130,0x939494a8b9139490,0x81691390109399a0,0x169893a6061740f1,0x13d0f740f1916169,0xfee0fde0f194e0f,0x2b9061740f186ef,0xa01f901f0801f102,0x23104b92342b01f1,0x94020230f010130f,0x1fc01f42b9213944,0x2b9e01f2897421d0,0x2b80f339449df0f4,0x3111f011f4f01f23,0xb3f01f232a22a742,0x1f1a211fe9a922b1,0xfc9511fe9411f31,0x202b9611f0180fe6,0xc0fa90f4811f711f,0xf0f7e0f4d0f9c0f8,0x8a90f4401f4f0f33,0x391a11f49911f1a9,0xc9a9e909401f3c90,0xf2a280ff60f21aa9,0x2a5c11f22a2b9b11,0x22a2a921a2e922a2,0xea0fc9e80f2b891b,0xe0fe95d0f1a2fa0f,0xa9ff0f1f0f0f0f28,0x1f1ae9a9c909001f,0x9239e11fe91a49d1,0xa9e91ae9a98e90fc,0x2021ae91ae99bc9,0xa0f3394492f0f9b4,0xf4f11f22b1b30b2d,0x243634743121f021,0x840f29f11f237a9b,0x421f321f050f221f,0x20928219521f840f,0xc0f4209282391249,0x1929840f25f0f32a,0x3901f801f0050f29,0x1f211f011f30c01f,0x90321f221f021f31,0x3380f270f0930f33,0xf49bc0f4c90f3404,0x49501f06f0f30621,0x1fa01f1490930f0,0x411f111f31d01f3b,0x521f421f121f511f,0x3480f370f149a30f,0x21f39cc0f4d90f16,0xf339601f67f0f367,0x470ff939a30f1a30,0x18012190f90680f,0x1f01809ae0f18d0f,0x980939921f104982,0]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := (s15_d_7_0 ++ s15_d_7_1)
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append s15_l_7_0 s15_l_7_1)
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 92 = s15_d_7.length := by decide +kernel
def s15_P_8 : List (List Nat) := [[9,3,2,101,102,81,73,0,52,1,15,67,8,66,77,6],[38,37,36,7]]
def s15_d_8 : List (List Nat) := decS s15_W 20 [0x24130e96241d9306,0x4130db62462d1306,0x13072d6eb2413062,0x69130624138a0624,0x130762413082d624,0x2130195209130524,0x8241306241392d06,0x2413059624130ba6,0x99241306241a9306,0x241300b62413056]
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := levelStep_fast (nl := 92) (nx := s15_x_7) (decH s15_P_8 553 [0x60f01060502960f0,0x60f310f210f310fa,0x10fe60fd60fc60fb,0xf60f020210f310f2,0x900901070f0807,0x170fa10f910fa10f,0x910f470f370f270f,0x6052009910fa10f,0x400f3400f3570f01,0x1670f053e10f0190,0x10f870f770f30090,0xf4f10f0090e10f3e,0xb70fa70f970f4f10,0x6c70f02009605420,0x500f4500f0100950,0x1e70f0807d70f01,0xff70f2120f220f02,0xf220f120f220f080,0xf202092193020120,0xf893d70f20303180,0x80f480f0380f3280,0x780f212895680f25,0x880f080720893893,0xf32020a80f1980f,0x290269069e40f3e4,0x80fc80f1b80f2949,0x690090ff80fe80fd,0x2069069049029020,0x290f29190f49020,0x90f24929490f390f,0x929890f790f690f5,0x997099099049294,0x90f08190f280f099,0xfc90fb90f7a90f9,0xa90a90878e90fd9,0xf290f380f0a90a9,0xf2a0f1a0f0a0ff9,0x6a0f05a0f24a0f3a,0xf4c30f1018077a0f,0x5903907907901c30,0x480f079079079010,0xf90f39990f59390f,0xf8a0f13959391010,0xfca0fba0faa0f9a0,0xf80ffa0f2ea0fda0,0x3959391395910b0f,0xb0f08071b0f02059,0xf1e20fd20fe20f12,0x1e20fd20f4b0f3b0,0xf122b0f10915b0f0,0xf0104040405166b0,0x720fa90f4490f580,0x720f4720f1010a0f,78548793117094129,0x8b0f14770f241194,0x4450f590f2f70f10,0xa0f11a0f450fb90f,0x450f154e00f9b0f8,0x70fc60f31e00f124,0x690f2021931970f2,0xf12a0f3c90f350f3,0xfab0f2023b0f9a0,0x625313350f321201,0xcb0f0bb0f199b0f2,0xffb0feb0f0db0f19,0xf6511c0ff80f0c0,0x60f19283c0f5672c,0xf1565870f2370fd,0xf680f2080f119a7,0xa0f5d90f65890f79,0xf4b0fba0faa0f13,0x910161561215657b,0x60f31817204c0f11,0xf3e90f4324470fe,74058]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_x_8 := toC16 s15_d_8
theorem s15_n_8 : 20 = s15_d_8.length := by decide +kernel
def s15_P_9 : List (List Nat) := [[0,52,1,105,106,107,108,109,110]]
def s15_d_9 : List (List Nat) := decS s15_W 1 [2364165]
theorem s15_l_9 : LevelN true s15_T 9 s15_d_9 := levelStep_fast (nl := 20) (nx := s15_x_8) (decH s15_P_9 32 [0xff60f8721065432,0x370f01270f170f07,0x70f670f570f470f1,0xfa70f970f10870f7,4503698288]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 10 := lowSearch s15_B s15_l_9 (by decide +kernel)
def s16_T : Nat := 12609145457021333244
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_s_0 : SliceProp true s16_R s16_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
theorem s16_s_1 : SliceProp true s16_R s16_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s16_QM : List Nat := [1,2,256,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0x5500550055005500,0xfcfcfcfcfcfcfcfc]]
def s16_P_3 : List (List Nat) := []
def s16_d_3 : List (List Nat) := decS s16_W 2 [90248905284]
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 2 = s16_d_3.length := by decide +kernel
def s16_P_4 : List (List Nat) := [[0,2,3,1]]
def s16_d_4 : List (List Nat) := decS s16_W 1 [66100]
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decH s16_P_4 4 [12816]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)
def s17_T : Nat := 13599952493558414524
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (85,3,[1,2],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(85,3,[1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,128]
def s17_QM : List Nat := [1,2,64]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 7 5 3 8 4681 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s17_P_3 : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := decS s17_W 1 [8451]
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_3 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)
def s18_T : Nat := 3182967604875373612
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_s_0 : SliceProp true s18_R s18_T (170,3,[1,2],false) := mkSlice (w := 1) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(170,3,[1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 100000 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32]
def s18_QM : List Nat := [1,2,16,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 31 3 5 32 1057 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s18_P_3 : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := decS s18_W 1 [8451]
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_3 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)
def s19_T : Nat := 7957419012188434030
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_s_0 : SliceProp true s19_R s19_T (240,3,[0,1],false) := mkSlice (w := 4) s19_B s1_B s1_L (by decide +kernel)
def s19_Z : List SliceD := [(240,3,[0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 100000 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64]
def s19_QM : List Nat := [1,16,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 7 5 3 8 4681 32767 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s19_P_3 : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := decS s19_W 1 [8451]
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_3 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)
def s20_T : Nat := 550837613198899172
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8),(4,6,22)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_s_0 : SliceProp true s20_R s20_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s20_B s2_B s2_L (by decide +kernel)
theorem s20_s_1 : SliceProp true s20_R s20_T (65535,5,[2,3,1,0],false) := mkSlice (w := 0) s20_B s16_B s16_L (by decide +kernel)
theorem s20_s_2 : SliceProp true s20_R s20_T (3435921408,4,[3,0,2],true) := mkSlice (w := 18) s20_B s17_B s17_L (by decide +kernel)
theorem s20_s_3 : SliceProp true s20_R s20_T (2863267840,4,[2,1,3],false) := mkSlice (w := 17) s20_B s11_B s11_L (by decide +kernel)
theorem s20_s_4 : SliceProp true s20_R s20_T (13369548,4,[4,0,2],true) := mkSlice (w := 2) s20_B s18_B s18_L (by decide +kernel)
theorem s20_s_5 : SliceProp true s20_R s20_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s20_B s19_B s19_L (by decide +kernel)
theorem s20_s_6 : SliceProp true s20_R s20_T (3855,3,[3,1,0],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
theorem s20_s_7 : SliceProp true s20_R s20_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s20_B s0_B s0_L (by decide +kernel)
theorem s20_s_8 : SliceProp true s20_R s20_T (255,3,[2,1,0],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
theorem s20_s_9 : SliceProp true s20_R s20_T (2852170240,3,[4,1,2],true) := mkSlice (w := 9) s20_B s4_B s4_L (by decide +kernel)
theorem s20_s_10 : SliceProp true s20_R s20_T (3422604288,3,[4,0,2],true) := mkSlice (w := 10) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(4294901760,7,[0,1,2,3],false),(65535,5,[2,3,1,0],false),(3435921408,4,[3,0,2],true),(2863267840,4,[2,1,3],false),(13369548,4,[4,0,2],true),(572662306,4,[2,3,4],false),(3855,3,[3,1,0],false),(808464432,3,[0,3,4],false),(255,3,[2,1,0],false),(2852170240,3,[4,1,2],true),(3422604288,3,[4,0,2],true)]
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := decC 63 [72067493938593792,0x5031210031010021,0x2004311002000100,72110516627046656,0x41220020020015,0x2003201004312002,0x432202200431202,0x32210030010008,0x2004223022003021,0x313302200311302,9324959240425504,0x3113222004322122,0x2320200313322200,0x2220040032120041,0x1004023232004023,0x311100302300321,0x6004020210020010,0x1405311033133000,0x2200202302200200,0x220032310021120,0x1104113022004302,0x30433200200303,0x1230220010113002,0x2111104213022004,0x431212200210150,9309715813171732,0x706311034023134,0x31304023202000a0,16]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,5,6,7,8,9,10,12,13,14,15,18,21,23,24,25,26],[0,1,3,4,11,16,17,19,20,22,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,32,64,128,256,512,1024,4096,8192,16384,32768,262144,2097152,8388608,16777216,33554432,67108864]
def s20_QM : List Nat := [1,2,8,16,2048,65536,131072,524288,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 63 63 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f00000f0f00000,0xffff0000ffff0000,0xa0a0a0a0a0a0a0a,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa,0xffccffccffccffcc,0xfcfcccccfcfccccc,0x8888888888888888,0x3300330033003300,0x4444444444444444,0xcceecceecceeccee,0xc0ccccc0c0ccccc],[0x88aa88aa88aa88aa,0xf000f000f000f0,0xf00ff000f00ff00,0xff44ff44ff44ff44,0xf0cffcc0f0cffcc,0xecececececececec,0xf050f050f050f050,0xc0c0c0c0c0c0c0c,0xf0fa00aaf0fa00aa,0xcc44cc44cc44cc44,0xa8a8a8a8a8a8a8a8,0xaaa0aaa0aaa0aaa,0xff550000ff550000,0xffaaffaaffaaffaa,0xfafafafafafafafa,0xffa0ffa0ffa0ffa0],[0xf5f50000f5f50000,0xfff0fff0fff0fff0,0x4c4c4c4c4c4c4c4c,0xff0aff0aff0aff0a,0xa0f0f000a0f0f0,0xf0faf0faf0faf0fa,0xff0cffccff0cffcc,0xfcfcfcfcfcfcfcfc,0xf4f4f4f4f4f4f4f4,0xfafaaaaafafaaaaa,0xaa00aa00aa00aa00,0xf000f000f000f00,0xf000f000f000f000,0xf0500000f0500000,0xfff0ff00fff0ff00,0xfcccfcccfcccfccc],[0xff0cff0cff0cff0c,0xa0aaaaa0a0aaaaa,0xcaeccee0caeccee,0x7744774477447744,0xb3a0b3a0b3a0b3a0,0xfdccfdccfdccfdcc,0x3b0a3b0a3b0a3b0a,0xf8f8f8f8f8f8f8f8,0xaa88aa88aa88aa88,0xa8a88888a8a88888,0xf500f500f500f500,0x5050505050505050,0xf0fa0000f0fa0000,0xf0a0f0a0f0a0f0a,0x5f005f005f005f00,0xff50ff50ff50ff50],[0xaa0aaa0aaa0aaa0a,0xa0aaa0aaa0aaa0aa,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xf8f88888f8f88888,0xf04ff440f04ff44,0xe4e4e4e4e4e4e4e4,0xf4f44444f4f44444,0x5454444454544444,0xf5a0f5a0f5a0f5a0,0xa0aa00aaa0aa00aa,0x80a080a080a080a0,0x80a080a080a080a,0xa2a0a2a0a2a0a2a0,0x2a0a2a0a2a0a2a0a,0xff88ff88ff88ff88],[0xe0e0e0e0e0e0e0e0,0xe0e0e0e0e0e0e0e,0xb0b0b0b0b0b0b0b0,0xbb00bb00bb00bb00,0xf0c0f0c0f0c0f0c,0xfa00fa00fa00fa,0xf0c0f0c0f0c0f0c0,0xffcc0000ffcc0000,0xf0a0f0a0f0a0f0a0,0xddccddccddccddcc,0x88cc88cc88cc88cc,0xf5f0f5f0f5f0f5f0,0xa0f0a0f0a0f0a0f0,0xffc0ffc0ffc0ffc0,0x5454545454545454,0xf300f300f300f300],[0xbbaabbaabbaabbaa,0xf3f0f3f0f3f0f3f0,0xc0f0c0f0c0f0c0f0,0xfaaafaaafaaafaaa,0xf5550000f5550000,0xccc0ccc0ccc0ccc,0xaaa0aaa0aaa0aaa0,0xf3003300f3003300,0xeeeeeeeeeeeeeeee,0x2222222222222222,0x5500550055005500,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xfff00000fff00000,0xf0400000f0400000,0xb0f0f000b0f0f0],[0xa08ffcc0a08ffcc,0xc0eccee0c0eccee,0xfcf4cc44fcf4cc44,0xfcfecceefcfeccee,0xc04cc440c04cc44,0xfc54cc44fc54cc44,0xfafa0aaafafa0aaa,0xff54ff44ff54ff44,0x88f888f888f888f8,0xe0eeeee0e0eeeee,0xf040f040f040f040,0xff440000ff440000,0x5a5a5a5a5a5a5a5a,0x5f4c5f4c5f4c5f4c,0x5f505f505f505f50,0xafa0afa0afa0afa],[0xf5c4f5c4f5c4f5c4,0xf0affaa0f0affaa,0xa00aa000a00aa,0x3c3c3c3c3c3c3c3c,0xa2a0a2a0a2a0a2a,0xa0a2a0a2a0a2a0a2,0xf8faf8faf8faf8fa,0x7050705070507050,0xff00ff00ff00ff0,0x4c444c444c444c44,0xfa00aa00fa00aa,0xff0affaaff0affaa,0x7070707070707070,0xa000a000a000a0,0xfafa0000fafa0000,0xa000a000a000a],[0xfaf0faf0faf0faf0,0x50f050f050f050f0,0xfcfc0000fcfc0000,0xf3f30000f3f30000,0x8a8a8a8a8a8a8a8a,0xfcf0fcf0fcf0fcf0,0x30f030f030f030f0,0xf0ff0000f0ff0000]]
def s20_P_2 : List (List Nat) := []
def s20_d_2 : List (List Nat) := decS s20_W 1 [10066787]
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_2 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := by decide +kernel
def s20_P_3 : List (List Nat) := [[63,62]]
def s20_d_3 : List (List Nat) := decS s20_W 13 [0x9840729b94047ab4,0xbb494a914794129b,0x404b5964cb468404,0x49b6443db843b968,0x412999b499696840,45738377]
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 1) (nx := s20_x_2) (decH s20_P_3 4 [1]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 13 = s20_d_3.length := by decide +kernel
def s20_P_4 : List (List Nat) := [[69,63,73,59,64,65,66,67,68]]
def s20_d_4 : List (List Nat) := decS s20_W 111 [0x50431a75509eb185,0x955017ab504c9729,0x2950bc4375090472,0x855091d929501947,0xb950142ab5091429,0x38550fad93501229,0x1794019fa4250fa4,0x32cc5a91423955a9,0x152d3255a911a401,0x132cc5a9191425a9,0xdc375a913262d5a9,0x1bb49504c9749504,0xec43750474939550,0x1479495019474950,0x56a0436504c92650,0x56a0429a504c91a7,0xb750f93275045927,0x3bb250327b95043f,0xb37995043779504,0x1940c750430c750,0x279969501947fc5,0x850432a65aa43685,0x42651c436855cb16,0x272d507a159250cb,0x19465000d4365013,0xf9326504592654a0,0xa01596550d959650,0x5040a68504596853,0x68504b368503c368,0x39685513db850943,0x1946850f9368543,0x855b436850469685,0x2db5032b96543996,0x6b42650437965043,0x4310d65029969650,0x3c15925019424c50,0x1592ba5014b59250,0x14282d50f9159250,0x10a2ba5014b0a250,0x92d14250f910a250,0x9132ba50ca32ba50,0x132b98513239ba50,0xf912695019f9125,0x912b2d50a2df9125,0x2d14250b1399850f,0x299698501429b50c,0x42e98957b1914251,0x2b9895012b9e9509,0x132b95012b969513,0x930d50437920d5da,0x50d5043240d50437,0x4250d2d132a50432,0x5da1299695e2d191,3658660201]
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 13) (nx := s20_x_3) (decH s20_P_4 51 [0xfa30f654154113,0x887467173c30f362,0x40f640f0000e30f8,0xf640f22840f740f7,0xf840f640f502740,0xf820fb40f2a40fa4,0x820f620fb40fb40]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 111 = s20_d_4.length := by decide +kernel
def s20_P_5 : List (List Nat) := [[38,59,48,40,11,37,49,17,2,6,60,46,41,53,64,108],[52,164,67,71,78,86,88,91,92,93,43,123,124,126,140,144],[55,161]]
def s20_d_5 : List (List Nat) := decS s20_W 230 [0x90eb12650eb1386,0x131a7660d0143265,0x17296501c9729650,0x9329604372955090,0x298650912985501d,0x422965012ab50143,0x32650132f2d60901,0x250191422960bc14,0xd6043280d50470d3,0x550fa13860143203,0x9504390d250fa432,0x25a90143265a9123,0x5a9113d3265a9ea1,0xa923d1325a914325,0x501dc376143a0d25,0x1749396501c97496,0x1d93496043749550,0x11a4950143498650,0x2493965017949550,0x424960ec14326014,0x2766501c92660191,0x4376556a01366043,0x1c91a7604c932760,93610565847643472,0x125c9a656a0129a6,90804612004160848,0x6a0143266a043276,0x501333d5043275c6,0x5015927604321b76,0x6043278650ca3276,0x5013243d60ea4327,0x327b0d65013fb76,88860745470781285,0x4327396501377965,0x432765013253d60,0xb4375043272b68a,0x4378b5043278b60,0x5019427501943276,0x965b043276042769,0xa605a14386043279,0x506b5a126505a132,0x95a14265013263d6,0xa132601432c0d601,0x32665aa13686aa07,0x2a66aa014326aa04,0x126651c136865013,0x136601c4326650cb,0x28607a136864a07a,0x660907a132607a13,0x6604321b6656c013,0x54a0143665000d13,0x66501592664a0436,0x863a01326650d932,0x6865015968604326,0x68650ca36865010a,0x6863a01368650d93,0x6865133968650913,0x3d13260436850143,0x326650d0d3266507,0xdb6e0d0132660904,0x9665013796650132,0x266506b126604323,0x26604326896043b3,0x2650194326601914,0x4326604269650194,0x14326043299665b0,0x324c504f0d3256c0,0x914264a01438b604,0x9260143283d64a01,0x5501d9592650ca15,0x5014592863a01592,0x5501d90a26014592,0x50140a2863a010a2,0x63a0ca13260140a2,0x6014b328603c1328,0x1d9323965091d932,0x93a132501328ba65,86336211222935888,0x1432398609143286,0xf9143260f913286,90961761074221861,91069825131037574,90750966773662342,0x143299865b143286,90654549047516453,0x43231d5021d4325,83946974532944678,90945348716075621,0x7b014326014351d5,0x661d143257b14325,90891562654034313,0x42e960432e989609,0x289601432fb60191,0xd650132b3d609143,0x9014269650132c3,0x50132b9501432b96,0x601432796014371d,0x3d1379650137920d,0x3d650137930d650d,0xd60143795501379e,0x6081d43255013240,0x4391d255013250d,0x323989651327c396,0x1322a60a1d143514,0x32a5014322a60b1d,0x142501432a50b1d1,0x2f3d50142c1d506b,0x142601432d1d6513,0x4d6014327c68a019,0x6014328c650128c0,0x143214d600b13299,0x4320c624d0143260,0x1420c60191269501,0x4326019142fc6019,0x14325da14325da01,0x2695da0142696e1d,0x695e1d142695da14,355284214092441]
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 111) (nx := s20_x_4) (decH s20_P_5 701 [0x40f5591f30f5f30f,0xf440f159998240f1,0xf8640f99540f140,0x5220fa9509f30f64,0x6840f85240f09a96,0x440f940fa999840f,0xa40f613202540f31,0xc40fb40f212b40f5,0x20fb91d40f095021,0x50f109f40f0b9187,0x1250f2150f152190,0x30f19350f150f2b9,0xf17232450f150f86,0xfd9750f240fc9550,0x3d9a50fc9950f550,0x51050f51b40fa40f,0x91e9840f6e9d40f8,0xf0c40f20950fd9b,0xa4f92f906a50f325,0xf159c9140f40a020,0x3c9e50f04f90e50,0xf0140104f50f6f9,0x150af50f0a0104f5,0x90160f4060f0060f,0x60f9950260f55943,0x60f750f09360f022,0xf20460f560f0954,0x660f02010201d956,0x760fa50f540f0212,0x960f860f0a20f042,0xf1aa60f01404104,0x560d30f039a60f66,0xf102b60fb60fa20f,0x76e60fd60f690d30,0xfe60f694f60fd60f,0xc20f1070f390f60,0x70f202270f39170f,0x70f6582394370f2,0x70f290f20f29470f,0xf670f5229570f14,0xfa70f970f870f77,0x3a0952a770f02a67,0xf069204a09d70f5,0x60f22af70f970f87,0xa3a180f080fe60fb,0x3a29205380f280f4,0x80fd70f52906480f,0x1580f680f7619095,0x692780f064a680f2,0x30f010230f01780f,0x9129101080f370f2,0x80f880f29180f412,0xa0880f380f980f22,0xf370f021a80f2041,0xa670f56b80f41a80,0x80f5a19770f81965,0x60f6870f5ae80f1d,0x330f6a5f80f470f0,0x6a290f3190f6a198,0x90f330f390f4970f,0xaa70f0791b80f204,0x54915640f2a796a5,0x80490f190fd80f27,0x819590f498630f19,0x149690f590f690f7,0xe80f4a27790f3aa9,0x90f890ff70f0290f,0xfa90f570f160f139,0x9039c90f07916b90,0xf080fd90f30890f3,0x90f180f0990f1e90,0x90f380fc90f280ff,0x9101a0272343272f,0xf42132631359135,0x2a0f368a31747a0a,0x1260f630a0f68a8a,0x93189715023a0f8a,0x60f940f35a0f2898,0xa0f2a0f790f480f3,0x80f560fe93106723,0x7651909676a0f096,0x77a0f6a0fe937a0f,0xf178a0f138a0f16,0xf690102019a0f09a,0x369aa0f0830fd30,0xf1030407a3780f03,0xf660f79121301930,0x760f01079131ac90,0x7ba0f0c40f860f34,0xa0f37a714943960f,0x9489ca0f49731745,0x7134da0f497a4714,0xfa60f0ca0f897174,0x80f79130f90f3880,9]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 230 = s20_d_5.length := by decide +kernel
def s20_P_6 : List (List Nat) := [[59,37,38,48,6,2,40,7,49,11,17,60,36,61,41,66],[103,105,151,55,33,51,282]]
def s20_d_6 : List (List Nat) := decS s20_W 153 [86189437958689574,0x137296560d013265,81793013909128784,0x2965013229897509,0xd650170d32601432,94326219478217344,0xfa13260143202d6,0x901326501390d265,0x13a0d255a913255a,86861852406401381,0x24939650ea124965,0x3276701432496501,0xc932775013766501,0x1c925501c9276501,83779831408993872,0xa0132656a0132775,0x275c75013244d656,0x1b77505a13765013,0x2775013278750132,0x750901327750ea13,0x8a01327750132739,0x1432765013272b75,0x7505a13860432750,0x5a14326505a13b32,0x4d132550132c0d60,86243123712386821,0x32675013264d65aa,0x32507a13266501c1,0x1b6750132c6607a1,0x68754a0136650132,0x3267501368650132,0x6750132396750901,0x5013268975013b32,0x3260432650143266,0x6501322c2b756c01,0x5074d1326014322c,0x14321b65013284d6,0x1324c6501f0d3260,0x1592864a01432650,74916758084461904,0xca132875010a255,0x1d9328750ca13265,86279021525149264,0x9132863a013253a,90960832055449701,0x501211d550101d25,0x13231d65021d1326,86236982729168464,0xc2650ea19c26541d,0x1a5501321a601439,0x4326501351d55013,0x1326094d13250ea1,0xd132557b132557b0,0xace960a4d1325561,0x897509012e965012,0x601432e9650132e9,90963448712866637,0x132d4d650c4d1326,0x32fb6014322d2650,0xd326509132896501,0x2650132b0d6501d0,0xd6e0d01325090143,0x6501371d50143232,0x2650137955013279,0x501391d265081d13,0x1432396513239896,86177956323201872,0x5506b12550132a55,0x58a13b3265012c1d,86362059947881254,90958579580963173,0x13258a42d013268a,0xb896501327c642d0,0x8c60143289651322,0x2b60e4d132550132,0x8b600b1432601432,0x4250191432601432,0x2695014326960191,0x329965b014326014,20]
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 230) (nx := s20_x_5) (decH s20_P_6 1724 [0x10040ff30f410104,0x2514021514230705,0x1800f0800f140f05,0xf0440f293340f069,0xf4640f291540f900,0xa00f840f740f1f30,0x440f940f541040f4,0x40f518a40f51740f,0xf02c40f0951290b,0x840f09540f009614,0x12124148a40fd40f,0xf301470314e40f2,0x50f32609609609f4,0x986f40f03e40f20,0x360960962026092,0x51250f30150f403,0x41350f3021514037,0x550f0521514450f1,0x50f450f650f43753,0x3141950f850f3057,0x541c50f0b50fa50f,0xf50f51e50f3d50f0,0x1043060f141150f4,0xf410160f1408650f,0xf450f50260f41940,0x2460f08360f51d50,0x50f550f350f250f0,0xf3e50f009a50f68,0x60f23360f0560f06,0x40f489860f207946,0x660f2a60f69c50f3,0x24c50fb60f212914,0xf8181660f421c60f,0x60fe60f204124d60,0xc00f02024070f24f,0x12e60f29860f170f,0x15229860f529270f,0x52421532d00f370f,0xf60f152295229723,0x415105570f0470f2,0xf4770f101670f515,0x970f154159232870,0x2514132a70f36904,0xf23c70f440fb70f1,0xf32f70f13e70fd70,0x180fd50f29141080,82000630175138032,0x170f02d60f62480f,0xf897923206370f2,0x979480f380f209a7,0xf09c60fa60f2398,0x9470f270f2320f07,0x580f092e50f540f0,0x970f670f780f680f,0xf092a80f980f880f,0xc80fb80f2180fe70,0xe80f5d80f3594525,0x903492090f0f80f,0x90390393190fd80f,0xf0431014290f363,0xf00f101952374329,0x95590f23490f390f,0xf0f00f690f05102,0xf050703504015f0,0xf990f890f9941901,0x3019390f0302a90,0x72020939c90fb90f,0x19e90f070d90f319,0xf20570f401920237,0xf55919315151f90,0xf2b90f31a0f140a,0xf02103593a0f32a,0xf3156a0f35a0f4a,0xf8a0f129917a0fd9,0xf593ba0faa0f29a0,0xf59890f490f14ca0,0xffa0fea0fda0fc90,0x90f1b0f8015140b0,0xf3b0f02b0fda0fe,0x198129415b0f034b,0x4957b0fea0f6b0f3,0x90f9b0f8b0f9942,0x90f030ab0f2310f2,0xa0f2a0f038907966,0x9ab0f09b0f3bb0ff,0xf590f030320f897,0xa0f09393e20f09a9,0xb0f0b0f7a0f3a0f0,0xf0e20feb0fdb0fc,0xffb0fe20f7b0f3b,0x531c0f152f90f40c,0xf3320f2092280f37,0x53075015232061c0,0x320196410f621521,0x419361960a0f670f,0xc0f2531514121232,0x3c0f305470325142,0x963a0f2a0f4c0f09,0xf326c0f3235c0f0,0x5453410f3c0f302c,0xfd20f588c0f7c0f,0x20fac0f18a0f519c,0xf8184a0f5770f1d,0xfc95c95cc0f051bc,0xc9ec0f459a0f4dc0,0x507c0ffc0fc91514,0xf13aa0f0d0f430f2,0x10504010870f31d0,0x5cc0f8c0f430f703,0x32d0fba0f132510f,0xf2121201f50f640f,0x134d0f3d0f2015a0,0xf9c0f29525510f72,0xca0f529320d0fdc0,0x52630f5d0f2d0f29,0xf29630f29276a0f,0x8d0f7195277d0f6d,0xd0f530f533d0f295,0xf1415da0f740f46,0x4d0f294129610f9d,0xd0fea0f4147d0f19,0xbc0f6ac0f06710fa,0xfbd0f7fc0f0ec0f,0x22d0fed0fdd0fcd,0xffd0f060f840f32,0xf7a0fd80f970f0e,0xe0f1e0f6360b0ffa,0xf3e0f3ad0f9d0f2,0xe0f313145e0f314e,0x213137017e0f3016,0x196e0f5e0f098e0f,0x319368e0f237e0f0,0x752810f9e0f12414,0x209021ae0f04810f,0xf481412020269e0f,0xf8be0f1814069160,0x4ce0f81814069160,0xfbe0fa70f0de0f81,0x910f860de0f63ce0,0x18781820216910f0,0x514a90a9ee0f1514,0xfa10f1414fe0fa90,0xf019202874740f0,0xf0f14841414212ae,0xf1521a98182f0f21,0x8093f0f1f0f2310,0xf090f0f6fe0fee0f,0x143f0f082f0f04f0,0x1420202620320108,0x1909012142307010,0xf5c70f850286060,0xf15530f5451585f,0xf321b10f6f0f101f,0x872121212b0f27f0,0xf7081408f0f4021,0xfe70f6a40f010d7,0x9f0f635f0f9d0f3b,0xaf0f676530f82f0f,0xf5210626f0fbf0f,0x609602060987184b,0x812024cf0f814860,0x1816b0f080f260f4,0xf0fef0f260f8df0f,0x1f8181101f001ff,90106627485605634,0x1f2181501f428701,0x1f50119701f2960,0xdf0f6cf0f36c10f8,0x1f26401f019201f,0xf7b0f180f360f66,0xf314801f198619ad,0x17a01f4912051901,0x9b01f149199e80f2,0xc01f49199e80f214,0x8b0ff80f2d01f491,0x1fd10f14e01f8181,0x901f232011f021f0,0x1f69b0fd01fb01f,0x51410620262f01fe,0x1e10f111f50e10f,0xb90211f3111f380f,0x5052060b20f0b20f,0x527607502060b920,0x2f10f50101027370,0xf12f10f311f701f5,0x202060311f320011,0x801f6f0f3f0fab0f,0x10020f1204411f16,0x37172021020f511f,0x80f20b90511f3012,0xf3580f237601904,0x932611f7373097fd,0x9602711f36393033,0x232ed0f811f63930,0xf4c0f239780f680f,0xf560f6d40f370e0,0xd97073911fcb0f88,0xf276062084f0f62,0x1fdb0fbb0f190f98,0x81e0f5c0fc11f6b1,0x962211f4f0f62d97,0xf11f6e11fd11f080,0x968199f0f0d9709,0x1f19121f021f0d97,0x192eb0f0a80f2722,0x2321f7a972e0f09,0x33e0ffb0fb80f192,0x219b9760607ed0f,0x11f20b96421f3193,0x64e0f0c0fc80f196,36950156452343]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 153 = s20_d_6.length := by decide +kernel
def s20_P_7 : List (List Nat) := [[37,6,48,59,2,49,38,36,19,33,20,85,86,35,7,198]]
def s20_d_7 : List (List Nat) := decS s20_W 25 [0x1f1d32650132296,0x1324965013202d65,0x5a1326501327650,0x501322c650132665,0x54a01326501321b6,0x5013212d65013286,0x50ea132650139c26,0x50132ac650132e96,0x901326501322d26,0x1323965013232d65,0xa013265013b32650,0x1322b65013289658,21177680]
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 153) (nx := s20_x_6) (decH s20_P_7 530 [0xf0140f040ff30f1,0x440f340f240f110,0x101640f100f540f3,0x940f502840f740f0,0xf1a40f5015010101,0xe40fd40fc40fb40,0xf150f050f12f40f,0x29450f2040350f25,0x50f0850f750f1739,0xf06b50fa50f1069,0xf50fe50f6d50fc5,0x9060f050f240f149,0x60f12260f160f392,0x60f62560f460f163,0x1960f49860f760f6,0x34b60f27a60f060f,0x7e60fd60f20c60f2,0xf031030314939292,0x270f170f3070ff60,0xf39291470f370f70,0xf870f770f670f570,0xf72b70fa70f32970,0x70fe70f7d70f3c70,0x570f120080f2491f,0xf0190280f2180f46,0x160f1210f480f380,0x1580f210f020670f,0xf680f204010770f,0x980f010219880f78,0xf4c80fb80f1a80f,0xf170fe80fd80fe5,0x90f190f192090ff8,0xf260f150f340f12,81100626465329062,0x904019490f390f01,0xf790f690f1590f1,0xa90f201020990f89,0x90f1300f0b90f101,0xf0d90f300f0630c,0x90fe90f013360f25,94796659789197359,0x101072a0f501a0f5,0x10f5a0f04a0f3a0f,0xa0f7a0f16a0f5919,0xf910f9a0f30910f8,0x636501ba0f010aa0,0xa0f1ca0f507a0f50,0xf400f0400f0ea0fd,0x70f4460f440f0fa0,0x8a0f520b0f390f0a,0xf53b0f2b0f1b0f0,0xf0101075b0f504b,0x106b0f500f010150,0xb0f9b0f8b0f07b0f,0xf1560f350f5bb0fa,0xf5cb0f05490f0b70,0xffb0feb0f020db0,0xe00f0c70fb60f60c,0xe00f082c0f1c0f0,0xf3034c0fe00f3c0f,0x92170f425c0f4660,0x3c0f009013013030,0x969847c0f090694,0x262e50f49c0f8c0f,0x69401c30f01ac0f4,0x8d70f4640540f809,0x8cb0f1b0f9a0f06,0x20cc0f8bc0f0694,0xf590b20f009dc0f,0x20f0180f3760f0ec,0xffc0fb20fbc0f0b,0x59450fa40f940f64,0x960f860f1d0f0d0f,0x280ff70fe70fc60f,0xa90f590f880f580f,0x5d0f4d0f3d0f2d0f,0xca0faa0f1a0fd90f,0xdb0f6b0f4b0ffa0f,0xf4c0f7d0f6d0f597,0xfc0fcc0f7c0]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 25 = s20_d_7.length := by decide +kernel
def s20_P_8 : List (List Nat) := [[63,64,65,66,67,68,69,70,71]]
def s20_d_8 : List (List Nat) := decS s20_W 1 [5247781]
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 25) (nx := s20_x_7) (decH s20_P_8 26 [0x40f840f876543210,0x40fb40f000fa40f9,0x50ff40fe40fd40fc,0x50f350f250f150f0,0x750f650f550f4]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)
def s21_T : Nat := 9150891124380827390
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_s_0 : SliceProp true s21_R s21_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s21_B s14_B s14_L (by decide +kernel)
def s21_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxRecDepth 100000 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def s21_QM : List Nat := [1,256,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 7 13 3 8 78536544841 549755813887 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P_5 : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := decS s21_W 1 [205060]
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_5 1 [0]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)
def s22_T : Nat := 13834706206192484350
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_s_0 : SliceProp true s22_R s22_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s22_B s14_B s14_L (by decide +kernel)
def s22_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,15],[0,14])
set_option maxRecDepth 100000 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,32768]
def s22_QM : List Nat := [1,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 3 14 2 4 89478485 268435455 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P_5 : List (List Nat) := [[0]]
def s22_d_5 : List (List Nat) := decS s22_W 1 [205060]
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_5 1 [0]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)
def s23_T : Nat := 13834776566346743804
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_s_0 : SliceProp true s23_R s23_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
theorem s23_s_1 : SliceProp true s23_R s23_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(1431655765,6,[1,2,3,4],false),(4294901760,6,[0,1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := decC 68 [0x2100210110100100,0x1010110010310010,0x2131102121102111,0x2100310110200100,0x1020110020310020,0x3131103121103111,0x2100320110210100,0x1021110021310021,0x3231103221103211,0x2200101100200000,0x1041220220040221,0x2032004022132000,0x2200211210210412,0x41120220040121,0x4112032004012132,0x2102200401212210,0x1221042110220042,0x2004322122104312,0x401213210432102,0x2110320042210320,0x2132104312132104,0x200432103200432,0x1031131021020120,0x4213122104013122,0x2202200422312210,0x1321040131321043,0x2004223132104213,0x211210200432203,86168795828396065,0x3222104113222104,0x3210432212200412,0x1041132321040132,0x4322132004123232]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,31],[0,1,16,30])
set_option maxRecDepth 100000 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,2147483648]
def s23_QM : List Nat := [1,2,65536,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 68 68 15 28 4 16 (ofL [76861433640456465,300239975158033]) (ofL [1152921504606846975,4503599627370495]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xf000f000f000f0,0xcc00cc00cc00cc,0xf000f000f000f00,0x3300330033003300,0x3030303030303030,0xc0c0c0c0c0c0c0c,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00],[0xf000f000f000f000,0xff30ff30ff30ff30,0xccfcccfcccfcccfc,0xff0cff0cff0cff0c,0xf0fcf0fcf0fcf0fc,0xf3f0f3f0f3f0f3f0,0xcfcccfcccfcccfcc,0xccff0000ccff0000,0xcfcf0000cfcf0000,0xf3f30000f3f30000,0xf0ff0000f0ff0000,0xff330000ff330000,0xff0f0000ff0f0000,0xaeaeaeaeaeaeaeae,0xbbaabbaabbaabbaa,0xc0f0c0f0c0f0c0f0],[0xbabababababababa,0xf300f300f300f300,0xafaaafaaafaaafaa,0xc0ccc0ccc0ccc0cc,0xcf00cf00cf00cf00,0xaaeeaaeeaaeeaaee,0xf030f030f030f030,0xaafaaafaaafaaafa,0xcc0ccc0ccc0ccc0c,0xc000c000c000c000,0xfffcfffcfffcfffc,0x3c3c3c3c3c3c3c3c,0x33cc33cc33cc33cc,0xff00ff00ff00ff0,0xbfaabfaabfaabfaa,0xc0ff0000c0ff0000],[0xbafabafabafabafa,0xcf0f0000cf0f0000,0xaeeeaeeeaeeeaeee,0xf3330000f3330000,0x3f003f003f003f00,0xfc00fc00fc00fc,0x30f030f030f030f0,0xf0c0f0c0f0c0f0c,0xccc0ccc0ccc0ccc,0x3330333033303330,0xc0fcc0fcc0fcc0fc,0xff3cff3cff3cff3c,0xbebebebebebebebe,0xc300c300c300c300,0xc3c30000c3c30000,0xcf0ccf0ccf0ccf0c],[0xf330f330f330f330,0xf3fcf3fcf3fcf3fc,0xbbeebbeebbeebbee,0xc030c030c030c030,0xcc330000cc330000,0xcffccffccffccffc,0xaffaaffaaffaaffa,0xc00cc00cc00cc00c,0xf00f0000f00f0000,0xaaeaaaeaaaeaaaea,0xff3f0000ff3f0000,0x3f0c3f0c3f0c3f0c,0x3f303f303f303f30,0x30fc30fc30fc30fc,0xcfc0cfc0cfc0cfc,0xaafeaafeaafeaafe],[0xff030000ff030000,0xabaaabaaabaaabaa,0xfcff0000fcff0000,0xaeaaaeaaaeaaaeaa,0xf3ff0000f3ff0000,0xaaaeaaaeaaaeaaae,0xfff30000fff30000,0x5151000051510000,0xbaaabaaabaaabaaa,0xcfff0000cfff0000,0xaabaaabaaabaaaba,0xffcf0000ffcf0000,0x4545000045450000,0x33f033f033f033f0,0xfcc0fcc0fcc0fcc,0xafaeafaeafaeafae],[0xf0f30000f0f30000,0x5511000055110000,0x4455000044550000,0xbbbabbbabbbabbba,0xcccf0000cccf0000,0x5505000055050000,0x5055000050550000,0xffc0ffc0ffc0ffc0,0xc000c000c000c0,0xfc00fc00fc00fc00,0x300030003000300,0xc000c000c000c00,0xc000c000c000c,0x3000300030003000,0x30003000300030,0xfcf0fcf0fcf0fcf0],[0xf0c0f0c0f0c0f0c0,0xfcccfcccfcccfccc,0xccc0ccc0ccc0ccc0]]
def s23_P_3 : List (List Nat) := []
def s23_d_3 : List (List Nat) := decS s23_W 52 [0xb041255b411b0b04,0x12c5904121c04256,0x5c04154c041253c4,0x12994a418934a425,0x41a96a041a945a4,0x6c041a947a4a94e9,0x18a9904a94f90414,0x904890a30417c304,0x939a412b97a420a9,0x891a304189aa0418,0xb42b9f9041b9ba04,0x8c6904648b041647,0xc0416ac041649c41,0x4d9ca41c93ca464b,0x42b9e90412b95a41,0x9042ac93041dad90,0x9fa041c93ea42a4d,0x41739b43ac93041c,0x3dc4179cc047ab30,0xa47fc30417ec0417,0x990412999a414d9e,250409402906]
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_3 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 52 = s23_d_3.length := by decide +kernel
def s23_P_4 : List (List Nat) := [[71,82,85,69,70,76,77,78,79]]
def s23_d_4 : List (List Nat) := decS s23_W 198 [0x189359051a945905,0x51640b051250b05,0x305124300d51730b,0x6b0512435b510d24,0x2302b51250bb5243,0x125902b512402b51,0x511b2590512502b5,0x5124020d512590cb,0x9512b95905165908,0x5123030d5175900,0x30512534a5129959,0x547a5250a305158a,0x254f905154ba0512,0x15690195124040d5,0x512545a511b46905,0x295254e9051256a0,0x305123050d515790,0xaa0512539a511b79,0x4360d5251a305125,0x4380d570d2430512,0x9434a5290d430512,0xa434a518a434a51a,0x7234a51234a39520,0x1243a0d51234a851,0xa90a43052b0d4305,0x1a9402951a946905,0x1a94fa051a940395,0xd0d243051243c0d5,0x5178a3050a8a4305,0x518a3039518a308,0x520a43e0d51c98a3,0x85720a30520a3039,0x4951893049520a30,0x49514ba04951247a,0x4951769049524f90,0x495126a04951245a,0x7a51299049524e90,0x7a514ba37a518943,0xa09516247a524f93,0xd3051243f0d51247,0x9305894f93052401,0xa305189301951897,0x4305124311d5189d,0xba054f9ba30521d2,0x9ba0514ba0095164,0xf90524f9331d514d,0x9039524f90095624,0x9a39512b90395167,0x3039512aa0395123,0x437b512b9690521a,0x1640db5248b30512,0x514303b51c936905,0xb5146903b512403b,0x1d514690eb516403,0xca514d9690514304,0xa430516da3051643,0x1626a0516245a562,0x5143051d5624e905,0x305164fa051643ea,0x4305124361d563a4,0x3ca512b93ca5271d,0xa2952a243ca512da,0xca1951743ca5143c,0x9aa052a2b9305143,0xda30512b9029512b,0xa3019517da3052a2,0x4381d51da302951d,0xa43052a4302952a2,0x9300952a43019572,0x6a00951245a0951c,0xd9009524e9009512,0x36a5a512c935a514,0x9e930524e935a512,0xc930851c9793052c,0x2996a052e936a051,0x3ea29524e9391d51,0x43029514fa029514,0x2ab430512439b53a,0x5127999051730fb5,0xb514304b51479d90,0x4b5179300c512304,0xa1d517304b517930,0x3ea524b1d3051243,0x3a4305174fa05174,0x5172aa0517239a57,0xa512499ea5721a30,0x953a243ea5124fae,0x953a249905143ea1,0x953a24fa05129901,0x53a243c1d514fa01,0x8514d90853a43019,0x308512aa0851239a,0xaa9a5124d99a521a,0x4d90521a439a5124,0x3d1d521a4aa0521a,8612]
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 52) (nx := s23_x_3) (decH s23_P_4 103 [0x40f840f40343440f,0xf87650b40fa40f9,0x2450f350f1150f05,0xf650f25750f650f,0xf6050f87350f115,0xf950f850f750f45,0xfd50fc50fb50fa5,0xf950fd50fc50f85,0xff50fe50fb50fa5,0xf160f060ff50f1e5,0x560f460f1360f260,0xf2860f760f0660f,0xf960f2460fa60f96,0x860f560f760f0660,0xd60fc60fb60fa60f,0xe60fd60fc60fb60f,0xf2f60f2e60ff60f,0xf370f270f170f07,0x770f1670f0570f47,0xf0570f770f1470f,103]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 198 = s23_d_4.length := by decide +kernel
def s23_P_5 : List (List Nat) := [[20,62,52,66,56,61,51,65,55,39,46,45,40,28,70,71],[72,82,98,104]]
def s23_d_5 : List (List Nat) := decS s23_W 131 [0x3590396124590496,0xd2430612430b0612,0xbb612430f1d61e1,0x5906125359061243,0x4590612559051254,0x5906124590096162,0x496123590861723,0x6906125403961253,0x9306125402961254,0x4306125301961257,0xcb611b243061202d,0x961243012d612430,0xd612434a512434a4,0x1a94304961243022,0x61a943051a924306,0x8a4304961243032d,0x18a4305128a43061,0x20a430520a430496,0x4039496123039496,0x2949612469049612,0x4986172304961240,0x7a512437a3961230,0x3961243042d61243,0x518924306189430,0x961243052d618943,0x5124ba30614ba303,0x524f93039614ba30,0x961624039624f930,0x1279303961240390,0x4690096123039196,0x30db61262d430612,0x6906143690296124,0x6905162469061643,0x9019617436906164,0x296164300961436,0x3086164793061624,0xeb612472d306164,0xca51243ca0961243,0x30612b9300961243,0x9612b930512b94,0x305124da30612da3,0x3052a243009612da,0x961430290962a24,0x9617430096124029,0x12435a2961430190,0x12c93029612435a5,0x612c930512c94306,0x12436a061236a029,0x24e9302961236a05,0x14793029624e9305,0x282d430614302986,0x279308612430fb61,0x4793061479301961,0x7793051727930617,0x4300c6124392d061,0x7230196174308612,0x1243ea51243ea861,0x1249930612499086,0x6124fa0861249905,0x86124fa051243fa0,0x9863a243053a2430,0x1961230198614301,0x19612439a512439a,0x5124d9306124d90,0x6124aa0196124d9,0x196124aa051243aa,591825104643120]
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 198) (nx := s23_x_4) (decH s23_P_5 564 [0x6959540f440f910f,0xb40fa40f21940f79,0xfe40fd40fc40f430,0xf050ff10f910ff40,0x9350f89d40f59150,0x650f389550f450f6,0x89750f850f79750f,0x10fa50f550f950f4,0x50fd50fc50fb50ff,0x9160f060f59f50fe,0xf560f5460f360f9,0xfa9760f660f5966,0x9160fb60f6a60f96,0xd60f650c60fa9998,0xf60f870e60f350f,0x420f170f070fa50f,0x470f370fa50f270f,0x770f3930670f570f,0x939440f620f070f,0x20f1a70f970f870f,0xfc70fb70f440f096,0xfe70f0960d70fa70,0xf3909b50f520f170,0xf39180f080f8f70,0xf180f380f280fb5,0x870f49c50f920f27,0xc50f480f920ff70f,0xe40f780f680f580f,0x880f580f280f370f,0xa80f980fb70ff40f,0x50fc80f970f1b80f,0x80fe80fd80fa70f4,0xf680f8080f470ff,0xf570f090f760fc8,0xf190fd50f0780f18,0xfd50f390fa20f290,0x690f590f490f980,0xfc20f190f790f194,0xf990f890f2919540,0xf540f29c20f2a90,0x50c90fa90fb90f88,0xfb20f290fd90f29,0xff90f7e90f1929e5,0x50f0a0f1a0f190a0,0x50ff20f390fa80fe,0xff20fe90f890f49f,0xf3a0fb80ff50f2a0,0x3a0f7f90f490f4a0,0x590f6a0f060f5a0f,0xa0f990f24a0f0a0f,0xa0f8a0f7a0f850f5,0xa0f030faa0fa90f9,0x30fda0fca0f191b,0x130f0b0ffa0fea0f,0x992b0f1b0fda0f69,0x99c80f4b0f793b0f,0xf6b0f160f5b0f19,0xf9b0f8b0f7b0f13,0xcb0f5a0f69bb0fab,0xfb0f09eb0fdb0fa9,0x1c0f09700c0f550f,0xb0f3c0f2c0f03b0f,0xc0f6b0f4c0f230f6,0x20f2c0f7c0f6c0f5,0xf650f8c0f62aa0f1,0xa0f9c0f6120f36a0,0x10f3c0fac0faa0f6,0xc0f29bc0f27b0f6b,0xfec0f7b0f2dc0fc,0xf530f4c0fdc0fb9,0x530f498b0fbc0f8c,0x1d0f0d0f8b0ffc0f,0xec0f5c0ffa0f2d0f,0xac0f0b0f3d0f0d0f,0x6c0f6d0f5d0f4d0f,0xf750f1d0f29cc0f,0xf2d0fdc0f7c0fcb,0xf9d0f8d0f9b0f07d,0xfd80f360fad0f630,0x4320f8d0f4d0f9b0,0xd0fcd0fbd0f8ea0f,0x3d0fea0f8320f39d,0xe10f9d0fdd0f380f,0xf460f5ed0f4ab0f8,0xab0fe80ffd0f4e80,0xbb0f930fad0f5d0f,0xf930fed0fbd0f49,0xfbb0ff80f560f0e,0xf660fcd0f520f6d,0xf3e0f2e0f1e0f4b,0xe0f5e0f3924e0fdd,0xe0f8e0fa30f7e0f6,0x96e0f79b30fae0f9,0xe0fde0fce0fbe0fa,0xf0fbe0ffe0f2980e,0xf0f2f0fa30f1f0f0,0xf0f6f0f5f0f4f0f3,0xb0f8f0fc30f0f0f7,0xf0f9f0f0f0f1e0fd,0xfaf0f57e0f1020f6,0xd0f5020f4090f950,0xf0fbf0f7e0f090ff,0x9cf0f11f0f5a10f7,0xfc70f12e0feb0f0,0xf8f0fdf0f1f0f2e,0x492f0fcf0faf0ff3,0x3e0ffb0fef0ff30f,0x9f0f9e0fff0f2f0f,0xae0f001fff0fdf0f,0x301f201f101fbf0f,0x40f3f0f501f401f,0x3f0f7a0f960f601f,0xe0f3220f401f101f,0x197d0f5b0f701f78,0xe0f7d0f1a0f7220f,0xf7d10f501f001f8,0x8a0fa60f6801f34f,0x1f4f0f8a0f9c0f3,0x1f701f340f601f2,0xf901f340f495f0f8,0x301f5f0f9a0fb60]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 131 = s23_d_5.length := by decide +kernel
def s23_P_6 : List (List Nat) := [[5,13,1,68,6,69,7,81,82,9,125,14,128,15,134,135],[17,168,22,169,23,175,176]]
def s23_d_6 : List (List Nat) := decS s23_W 12 [0x6125430612435906,0x6124303961243049,0x9616243061243690,0x612430296124300,0x861724306124793,20078998721091]
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 131) (nx := s23_x_5) (decH s23_P_6 291 [0x40f640f65432000f,0xfa40f2940f840f7,0xe40fd40f53c40fb4,0x40f0400f050ff40f,0x50f8687c40fb40fa,0x650f550f740450f3,0x50f950f850f750f0,0x723c50fb50f200fa,0x60ff50fe50fd50f0,0x60f360f260f160f0,0x34200f660f560f44,0x60f960f860f760f7,0x60f300fc60fb60fa,0x70ff60f2508e60fd,0x70f370f270f170f0,0xf770f6670f570f4,0x60f760f856300f87,0x70fb70fa70f970f8,0xf640f291909800fc,0x94939f70fd50fe70,0x80f180f960f350f0,0x80f480f3919380f2,0xf970fd40f1c00f5,0x496959380f280f18,0xfa80f980f880f169,0x15929b80f370f850,0x919d80fc80fa00f,0x90ff80fe80f840f,0x390f290f190f160f,0xf590f490f29159,0xf5919a70fe40f29a,0xf990f890f790f690,0xf169b90fa90fb00,0xfe90fd90fc90ff6,0x391a0f0a0ff90fa5,0xb00f3a0f2a0f4909,0xf6939a60f450f49,0xf5a0f4a0f790f69,0x7a0f6a0f640f7901,0x880fb70f550ff60f,0xf79b9a999894a0f,0xfa989ca0fba0faa,0xfb60ff40f510f41,0xf850fda0f890f48,0xfba0faa0fea0f16,0x99510fd9b9d9c9ca,0xf1b0f210f510fc9,0xf4b0f3b0f840f2b,0xf7b0f6b0f370f5b,0xf99410fc979898b,0x50f99210fab0f9b,0xc9895a0f980fc60f,0xdb0f310fcb0fbb0f,0xc0ffb0fd50feb0f,0x3c0f2c0fa50f1c0f,0xb979a9410fd94c0f,0xfb9310f6c0f5c0f,0xa9990f580fc70f65,872142278617]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 12 = s23_d_6.length := by decide +kernel
def s23_P_7 : List (List Nat) := [[24,28,68,69,70,71,72,73,74]]
def s23_d_7 : List (List Nat) := decS s23_W 1 [1196805]
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 12) (nx := s23_x_6) (decH s23_P_7 14 [0x40fb40f876543210,0xf40fe40fd40fc]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)
def s24_T : Nat := 624883983270545580
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_s_0 : SliceProp true s24_R s24_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s24_B s6_B s6_L (by decide +kernel)
theorem s24_s_1 : SliceProp true s24_R s24_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s24_B s0_B s0_L (by decide +kernel)
theorem s24_s_2 : SliceProp true s24_R s24_T (255,3,[0,1,2],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
def s24_Z : List SliceD := [(52428,4,[2,3,0],true),(43690,3,[1,2,3],false),(255,3,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [131088]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,7,11],[0,1,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,128,2048]
def s24_QM : List Nat := [1,2,16,64,256,512,1024,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c,0xff0aff0aff0aff0a,0xaaa0aaa0aaa0aaa0,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xfff0fff0fff0fff0,0xf000f000f000f0,0x4c4c4c4c4c4c4c4c,0xcc0ccc0ccc0ccc0c,0xaa00aa00aa00aa]]
def s24_P_2 : List (List Nat) := []
def s24_d_2 : List (List Nat) := decS s24_W 2 [373510211]
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_2 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 2 = s24_d_2.length := by decide +kernel
def s24_P_3 : List (List Nat) := [[4,3]]
def s24_d_3 : List (List Nat) := decS s24_W 8 [0x5230410744120294,0x419409104410484,20036090738241]
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 2) (nx := s24_x_2) (decH s24_P_3 3 [1]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 8 = s24_d_3.length := by decide +kernel
def s24_P_4 : List (List Nat) := [[2,4,6,7,8,3,5,1,9]]
def s24_d_4 : List (List Nat) := decS s24_W 6 [0x495123085123075,0x5091230512044123,1191961]
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 8) (nx := s24_x_3) (decH s24_P_4 17 [0xf843210276150,77598467]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 6 = s24_d_4.length := by decide +kernel
def s24_P_5 : List (List Nat) := [[2,0,1,3,4,5,6,7,8]]
def s24_d_5 : List (List Nat) := decS s24_W 1 [74500]
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 6) (nx := s24_x_4) (decH s24_P_5 12 [0x872605124130]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)
def s25_T : Nat := 10299326553094262510
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_s_0 : SliceProp true s25_R s25_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(61680,4,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5,6,7,9,10,11,15],[0,4,8,12,13,14])
set_option maxRecDepth 100000 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,32768]
def s25_QM : List Nat := [1,16,256,4096,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P_4 : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := decS s25_W 1 [205060]
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s25_P_4 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)
def s26_T : Nat := 3093457196460944110
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 100000 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s26_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s26_P_3 : List (List Nat) := []
def s26_d_3 : List (List Nat) := decS s26_W 1 [205060]
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s26_P_3 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)
def s27_T : Nat := 10083260423558066158
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,10,26)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_s_0 : SliceProp true s27_R s27_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s27_B s13_B s13_L (by decide +kernel)
theorem s27_s_1 : SliceProp true s27_R s27_T (4278255360,6,[4,2,1,0],true) := mkSlice (w := 8) s27_B s24_B s24_L (by decide +kernel)
theorem s27_s_2 : SliceProp true s27_R s27_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) s27_B s25_B s25_L (by decide +kernel)
theorem s27_s_3 : SliceProp true s27_R s27_T (858993459,4,[0,3,4,2],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
theorem s27_s_4 : SliceProp true s27_R s27_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) s27_B s19_B s19_L (by decide +kernel)
def s27_Z : List SliceD := [(4294901760,6,[0,1,2,3],false),(4278255360,6,[4,2,1,0],true),(4042322160,5,[0,1,3,4],false),(858993459,4,[0,3,4,2],false),(84215045,4,[1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := decC 15 [0x1110030000010020,0x2211004010110032,0x1102111101031003,0x211100213100212,0x40032121020014]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,13,14,15,17,18,19,21,22,23,24,25,27,31],[0,4,12,16,20,26,28,29,30])
set_option maxRecDepth 100000 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,64,128,256,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,16777216,33554432,134217728,2147483648]
def s27_QM : List Nat := [1,16,4096,65536,1048576,67108864,268435456,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 15 15 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xeeee0000eeee0000,0xfcfcfcfcfcfcfcfc,0xeeeeeeeeeeeeeeee,0x4444444444444444,0x3030303030303030]]
def s27_P_4 : List (List Nat) := []
def s27_d_4 : List (List Nat) := decS s27_W 1 [2511109]
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s27_P_4 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 1 = s27_d_4.length := by decide +kernel
def s27_P_5 : List (List Nat) := [[15,12,13,6,14]]
def s27_d_5 : List (List Nat) := decS s27_W 3 [0x524751063267106,9297]
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 1) (nx := s27_x_4) (decH s27_P_5 8 [1107370243]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 3 = s27_d_5.length := by decide +kernel
def s27_P_6 : List (List Nat) := [[6,3,4,9,5,0,7,12,10]]
def s27_d_6 : List (List Nat) := decS s27_W 4 [0x532410863247106,3440278581857]
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 3) (nx := s27_x_5) (decH s27_P_6 49 [0x10f2042f00f04210,0xf6051012110f40,0xf06800f16101018,0x8703537307351f0,9109752]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 4 = s27_d_6.length := by decide +kernel
def s27_P_7 : List (List Nat) := [[1,6,2,15,16,0,17,18]]
def s27_d_7 : List (List Nat) := decS s27_W 1 [3293445]
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 4) (nx := s27_x_6) (decH s27_P_7 15 [9042870653813809]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)
def s28_T : Nat := 12608105301841345784
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,9,25)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_s_0 : SliceProp true s28_R s28_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s28_B s5_B s5_L (by decide +kernel)
def s28_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,19,20,21,22,23,25,26,27,29,31],[0,1,2,8,9,16,17,18,24,28,30])
set_option maxRecDepth 100000 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,32,64,128,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,2147483648]
def s28_QM : List Nat := [1,2,4,256,512,65536,131072,262144,16777216,268435456,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s28_P_7 : List (List Nat) := [[0]]
def s28_d_7 : List (List Nat) := decS s28_W 1 [4399365]
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 0) (nx := []) (decH s28_P_7 1 [0]) s28_cfg (LevelN_nil true s28_T 6) rfl rfl (by decide +kernel)
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)
def s29_T : Nat := 36181560424172272
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,0,4),(3,1,9),(4,4,20)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_s_0 : SliceProp true s29_R s29_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s29_B s7_B s7_L (by decide +kernel)
def s29_Z : List SliceD := [(2863311530,7,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,6,7,9,11,15,23],[0,1,2,3,8,10,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,32,64,128,512,2048,32768,8388608]
def s29_QM : List Nat := [1,2,4,8,256,1024,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s29_P_7 : List (List Nat) := [[0]]
def s29_d_7 : List (List Nat) := decS s29_W 1 [4399365]
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 0) (nx := []) (decH s29_P_7 1 [0]) s29_cfg (LevelN_nil true s29_T 6) rfl rfl (by decide +kernel)
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)
def s30_T : Nat := 36216538637839040
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,6,22)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_s_0 : SliceProp true s30_R s30_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s30_B s24_B s24_L (by decide +kernel)
def s30_Z : List SliceD := [(3435973836,6,[0,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[6,7,9,11,13,15,23],[0,1,2,3,4,5,8,10,12,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [64,128,512,2048,8192,32768,8388608]
def s30_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s30_P_6 : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := decS s30_W 1 [4399365]
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s30_P_6 1 [0]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)
def s31_T : Nat := 16999100542819561440
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,3,19)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
theorem s31_s_0 : SliceProp true s31_R s31_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s31_B s10_B s10_L (by decide +kernel)
def s31_Z : List SliceD := [(4294901760,6,[0,1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,19,21,22,23,24,25,27,29,30,31],[0,1,2,3,4,12,16,17,18,20,26,28])
set_option maxRecDepth 100000 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384,32768,524288,2097152,4194304,8388608,16777216,33554432,134217728,536870912,1073741824,2147483648]
def s31_QM : List Nat := [1,2,4,8,16,4096,65536,131072,262144,1048576,67108864,268435456]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s31_P_6 : List (List Nat) := [[0]]
def s31_d_6 : List (List Nat) := decS s31_W 1 [4399365]
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s31_P_6 1 [0]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)
def s32_T : Nat := 16764905425042204840
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
theorem s32_s_0 : SliceProp true s32_R s32_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s32_B s3_B s3_L (by decide +kernel)
def s32_Z : List SliceD := [(65280,4,[0,1,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxRecDepth 100000 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s32_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s32_P_4 : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := decS s32_W 1 [205060]
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s32_P_4 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)
def s33_T : Nat := 13762647512626151166
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_s_0 : SliceProp true s33_R s33_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s33_B s19_B s19_L (by decide +kernel)
def s33_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,15],[0,8,14])
set_option maxRecDepth 100000 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s33_QM : List Nat := [1,256,16384]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 7 13 3 8 78536544841 549755813887 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s33_P_4 : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := decS s33_W 1 [205060]
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s33_P_4 1 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)
def s34_T : Nat := 12304021926451391168
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_s_0 : SliceProp true s34_R s34_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s34_B s4_B s4_L (by decide +kernel)
def s34_Z : List SliceD := [(52428,3,[0,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 100000 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [64,128,512,2048,8192,32768]
def s34_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s34_P_3 : List (List Nat) := [[0]]
def s34_d_3 : List (List Nat) := decS s34_W 1 [205060]
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s34_P_3 1 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)
def stop_T : Nat := 16131697039201861616
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,0,8),(4,3,19),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,10,[1,4,5,3,2],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,9,[5,3,4,2,0],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,8,[4,2,3,5,0],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[1,4,3,2,0],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,8,[1,5,2,4,0],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,2,5,4,1],true) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (17361641481138401520,7,[0,3,5,4,1],true) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (1085102592571150095,7,[1,4,5,3,0],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (12249977906276641280,7,[2,5,4,1],true) := mkSlice (w := 9) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (47851476196393130,7,[1,5,2,4],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (9838263505978427528,6,[4,2,3,5],false) := mkSlice (w := 3) stop_B s22_B s22_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (12297829379609722880,6,[1,4,3,2],false) := mkSlice (w := 33) stop_B s13_B s13_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (17361641477096079360,6,[0,3,4,1],true) := mkSlice (w := 36) stop_B s24_B s24_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (17294086455919964160,6,[0,5,4,1],true) := mkSlice (w := 12) stop_B s24_B s24_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (225176545447116,6,[2,3,5,0],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (1229782938247303441,5,[4,2,3,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (71776119077928960,5,[1,5,2,0],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (4222189076152335,5,[5,1,4,0],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (93823560602965,5,[1,2,3,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (71777214277877760,5,[1,2,4,0],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (281470681743360,4,[1,2,0,3],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
theorem stop_s_21 : SliceProp true stop_R stop_T (3472328296227680304,4,[0,3,5,4],true) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
theorem stop_s_22 : SliceProp true stop_R stop_T (12249977903424471040,4,[1,4,2],false) := mkSlice (w := 41) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_23 : SliceProp true stop_R stop_T (17294086451893370880,4,[1,4,0],false) := mkSlice (w := 44) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_24 : SliceProp true stop_R stop_T (14355442855575552,4,[2,4,0],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
theorem stop_s_25 : SliceProp true stop_R stop_T (2459565875921944576,4,[4,3,2],false) := mkSlice (w := 33) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_26 : SliceProp true stop_R stop_T (216176080698999552,4,[0,5,4],true) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_27 : SliceProp true stop_R stop_T (72340172838076673,3,[4,3,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_28 : SliceProp true stop_R stop_T (11574427651397386240,3,[3,4,1],true) := mkSlice (w := 37) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_29 : SliceProp true stop_R stop_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_30 : SliceProp true stop_R stop_T (252641280,3,[1,3,0],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_31 : SliceProp true stop_R stop_T (11141290,3,[1,2,4],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_32 : SliceProp true stop_R stop_T (14355223815585792,3,[5,2,0],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_33 : SliceProp true stop_R stop_T (16711680,3,[1,2,0],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_34 : SliceProp true stop_R stop_T (5519032976645,3,[1,3,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,10,[1,4,5,3,2],false),(3689348814741910323,9,[5,3,4,2,0],false),(14757395258967641292,8,[4,2,3,5,0],false),(18446744069414584320,8,[1,4,3,2,0],false),(71777214294589695,8,[1,5,2,4,0],false),(18374966859414961920,8,[0,2,5,4,1],true),(17361641481138401520,7,[0,3,5,4,1],true),(1085102592571150095,7,[1,4,5,3,0],false),(12249977906276641280,7,[2,5,4,1],true),(47851476196393130,7,[1,5,2,4],false),(9838263505978427528,6,[4,2,3,5],false),(12297829379609722880,6,[1,4,3,2],false),(17361641477096079360,6,[0,3,4,1],true),(17294086455919964160,6,[0,5,4,1],true),(225176545447116,6,[2,3,5,0],false),(1229782938247303441,5,[4,2,3,5],false),(71776119077928960,5,[1,5,2,0],false),(4222189076152335,5,[5,1,4,0],false),(93823560602965,5,[1,2,3,5],false),(71777214277877760,5,[1,2,4,0],false),(281470681743360,4,[1,2,0,3],false),(3472328296227680304,4,[0,3,5,4],true),(12249977903424471040,4,[1,4,2],false),(17294086451893370880,4,[1,4,0],false),(14355442855575552,4,[2,4,0],false),(2459565875921944576,4,[4,3,2],false),(216176080698999552,4,[0,5,4],true),(72340172838076673,3,[4,3,5],false),(11574427651397386240,3,[3,4,1],true),(168430090,3,[1,3,4],false),(252641280,3,[1,3,0],false),(11141290,3,[1,2,4],false),(14355223815585792,3,[5,2,0],false),(16711680,3,[1,2,0],false),(5519032976645,3,[1,3,5],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 969 [0x3100010401100000,76564505353547840,0x1002011001031001,0x432100430100203,0x1210041310041010,0x1004201003231104,0x310100423100421,0x1311031310021011,0x1003231003201002,0x201110213100210,0x1320020311021210,0x4012003201104014,0x1200513401200510,0x1320030011052040,0x1103204012004013,0x3200401213200100,0x51240320051140,0x1103021105224032,0x2403200311110312,0x32211041110043,0x2003011104214032,0x320403200313403,0x2340320010111003,0x1001021101031103,0x3200211403200211,0x1320031011040321,0x1104203012003014,0x21d0301213200303,0x320054130320021,0x3032003131105423,0x3200512303200511,0x41130320052230,0x3034202004133032,0x3303200421303200,0x320042230320042,0x2002133032002113,72412882323641392,90408444197142816,0x1012005401012001,0x1423200311120543,85904844302393360,0x3232001013202001,0x1101200323120101,81065897656188961,0x2000202001105201,0x542103200541103,9043553235829536,0x2002101204301032,0x433103200431103,0x43210320021312,0x2003211104111032,0x420103200103413,0x2310320042110320,0x1032001034222004,0x211110212110311,0x2010320031310320,0x3211032003201203,0x323103200322120,0x1110320032210320,0x4302001032132002,0x1200201413200201,0x54320120054020,0x5102012002013132,0x1203200513201200,0x320054220320054,0x2005122032005112,0x431203200203430,0x3220320043320320,0x4132004112032004,0x3200420203200203,0x31120320042220,0x2033202003132032,0x3213200203322200,0x1021051143020020,0x2005124302005213,0x210430200522430,0x3021120021043320,0x2132004302122004,0x3200431410200430,0x5043142020043141,0x2104314222002101,0x311212210311302,0x2331121031110021,0x4312005003112105,0x2210431213200210,0x42043320031120,0x3023132104224332,0x3213200313103210,0x3220031320221043,0x2005124322005114,0x432410200522432,0x1043220041343220,0x4132002134322002,0x210531410200410,0x1053241020051132,0x5402102005123202,0x1410200522410200,0x1020050132021052,0x2004214102004114,0x311410200410422,0x2041020041031320,0x3232003214102003,0x200410322200410,0x41021320021141,0x4114132005034112,0x1313200411310200,0x1020041132020041,0x2004112132004112,0x501413200520411,0x3241320053141320,0x4132005224132005,0x3200413412200521,0x41342220042141,0x3114132003104132,0x413200413313200,0x1320032141320032,0x2004133222003234,0x211413200210413,0x1321320021241320,0x3222105224122004,0x3412200323140502,0x1320032041220031,0x2105114202004122,0x512420200521300,0x2142020042042220,0x4202003104202004,0x2200420313200311,0x32042020042031,0x2104202004203222,0x202210420213200,0x1020042221320030,0x2004213132004213,0x421213200421320,0x1342120051042120,0x3032105324232005,0x3210511423200512,0x51242320052130,0x3104232004224232,0x422100423313200,0x3142220050142220,0x4222005324222005,0x2200310422200512,0x32042220031342,0x2104222004223232,0x1302210211422200,0x1020054131020020,0x2002113102005423,0x211103210310213,0x1121320031121020,0x3132005413132003,0x3200532212210542,9292054907920945,0x2123132002113132,0x2213210313213200,0x2020054132020050,0x2005123202005423,0x200100210210320,0x2310121032021320,0x3232005413232005,0x3200532103210542,0x51232320051132,0x3222132002103222,0x2210200541210200,9294382796767316,0x2105322102005112,0x210213200512200,0x321120054020121,0x2112005402112005,0x2200541212200543,0x50121320054221,0x5422132005032132,0x2202210541213200,0x1320053021320053,0x2005332132005312,0x502320210532213,0x400c054021320,0x3000e06104013203,0x2131e0622313401,0x2215065340121330,0x4034213003231c03,0x612403431300611,0x343230053121221,0x2105312022106124,0x2403321300533201,0x1061240332330061,0x2102111e05113022,0x1522403300512302,0x1130052130221061,0x1003022106224033,0x3210622403323300,0x2240321130030210,0x2006224032133006,0x22102021e0411403,0xd142240320030220,0x2006324224033000,0x1422403300511422,0x218030120221061,0x3101e05402112103,0x500211210310140,0x53110021032015,0x3204033005113202,0x3300521100210611,0x3110321065140332,0x3006413234033005,0x1103210611323403,0x133003031b005152,0x4133013006514032,0x653301213300622,0x1214061154230330,0x3006225423033002,0x3421300642303422,0x1130342230061130,0x3006123034213006,0x3411300611522303,0x5130341330062230,0x3006534213033006,0x3423300421303213,0x1130342230065130,0x4003212d02001a12,0x311420210210181,0x121a01011e02111a,0x4201012001031a02,0x1101200101422200,0xa02031a02011a042,0x3031a03221a03201,0x1300622430101300,0x3142030064010143,0x4314201033001014,0x2300101431422300,0x2010330043110342,0x6204311033004313,0x1210620101431300,77407890935250993,0x2106114331033001,0x522313210521313,0x1053121222021212,0x4331033005013132,0x2220502313210622,90639560396321313,0x3001014224333001,0x3323300103422433,0x1143210330010343,0x2006224321013006,72410618880074769,85573891318222946,0x5401013006224131,0x421101320300622,0x122d042110121330,0x6504211013003212,0x1312220520301210,0x330051130321052,0x4231033006324231,0x653101423300611,0x4230221052230321,0x3006314221013005,0x1313220632422101,0x2230052230221050,0x3204223006531014,72411787696275713,0x1330021110142230,0x3003211801014222,0x3101300620101311,0x4231310130064131,0x3006223131013006,72391872436371713,0x2010132030064232,0x3211205201012106,0x3300642323103300,86187419664187698,0x6432111013006201,0x1300620101211300,81402345041302288,0x3101203131206201,0x2432250523301210,0x343130010313052,0x3005332022106221,0x3422300622103421,0x2243010330062210,0x3003214301033006,0x1310220653431103,0x314021131322021,0x2204311033133003,0x432322250211320,0x3215065110343330,0x1033005012122204,0x313212220621433,0x343230020231321,0x3005012132206511,0x2213220622432103,4560989821534291,0x3212106534111033,0x3300521300210540,0x2110330062241310,0x4213201033006534,0x3213300311320220,0x5110342330042110,0x3006314231033006,0x3300002651103422,0x2210330063142210,0x3201034223006324,0x2313220320313220,4560921103106098,0x2133002111034223,0x3311103300103422,0x62031110330064,0x1033006413131033,0x1103313300622313,0x64132010330032,0x1033006533211033,0x513321220643321,0x330065110332330,0x5113222206413231,0x3300611323103300,0x1110330064132210,0x6412131033006432,0x3300653201413300,0x343130065320131,0x6112034333006112,0x1300611203422300,0x321330061220343,0x6534312033006122,0x3431203300422150,0x62243320330061,0x4222006224322033,0x631422203300500,0x1330061142220330,0x1402111306512033,0x622430213300430,0x315224103001001e,0x3004314203133004,0x422300431422313,0x3142221330043132,0x3003113022023104,0x213130622313431,0x1330043131321030,0x1003113104312133,0x601513431300621,0x3130062051343130,0x5233113106225134,0x613431210300602,0x1030063221043130,0x4312133006534312,0x620511433300653,0x3330060052131331,0x4332103006225124,0x622433213300622,0x3330060231320231,0x5224333006035224,0x613522433300610,0x1320231031021222,0x4224332133003023,0x21e0641323433300,0x1065121043330010,0x2133006512003133,0x1432210300651433,0x62051143230061,0x1031e03114322103,0x300531532410300,0x1132021053152241,0x3006314102133005,0x2410300522532410,0x2141031330052153,0x4104213002101e06,0x622410313300622,0x1330062241032330,0x5224103006224102,0x622410411300632,0x322065342141030,0x3005033112203113,0x2410300631422410,0x1142241030063242,0x3003114103233006,0x410300321410313,0x1332141030061132,0x3006514103233006,0x3410300641323410,0x50132222061132,0x4103006113224103,0x12003011d0653211,0x54321320050041,0x5214112005314112,0x3411300522310200,0x2231341130064231,0x3006204112133006,0x2413300521501413,0x50232321053152,0x4133006315224133,0x1522413300632522,0x62241331130060,0x3233006224133203,0x1522413300622413,0x62241321130061,0x4133006224132133,0x2422413300631422,0x64131341330063,0x4133003214133133,0x1413323300653321,0x64132341330065,0x4133006513224133,0x1213413300603211,0xe065342142030064,0x5424222133002001,0x3300421310213300,0x1321330065342131,0x4215012133004213,0x3300421532213300,81103346617032993,0x4223002111016533,0x1423422300632423,0x65131342330061,0x3022023105024222,0x3021602011d0642,0x2230064230210031,0x5014223005315014,0x511501422300532,0x2230061050142230,0x4222133006135014,0x511531422300601,0x2230052151130231,0x3022023105315124,0x631422213300611,0x2230063142221030,0x5324223005115324,0x612302202310512,0x1030063242221330,0x5114223006324222,0x621302202310603,0x31061142221030,0x5224103006213022,0x622302202310612,0x2230021142231030,0x3134223006423134,0x611320422300211,0x2230062110030231,0x3234223006423234,0x651302202310611,0x1330050142221330,0x3022023105414222,0x641323311300532,0x1330062031121330,0x3133213006225423,0x622313213300642,0x32113133002131b,0x3006135413203006,0x2320220611542320,0x64251332130051,0x3233006135413233,0x541323300603541,0x64051132330061,0x2103006405113223,0x1322213300611322,0x4061232221330061,0x5322103005213102,0x641210213300541,0x1330053153221030,0x5322103006312102,0x210211200091641,0x1330050154021330,0x5432133005415012,0x501542213300501,0x1330050153021330,0x5322133005015332,0x541540213300501,0x4121330051130322,0x3005223032205325,0x3213300631543213,0x4254321330063254,0x3006315422133005,0x213300632542213,0x3253321330053153,0x2002011402121c05,0x510422200513422,0x2054221224042317,0x2202111405213132,0x34003201c0522313,0x201e074132351240,0x5224034000800123,0x1103302310711323,0xf063110321131062,0x1706125023233100,0x642302313310410,8445006341866286,0x1013000a02111213,0x4012122a0641323,0x322122a054010123,0x3005003212123d04,0x3101300632423101,0x132a03131a061142,0x2a04223132a04213,0x2323101300411322,0xd061132310130064,0x4002111f00113211,0x2310101431320422,0x1110031031110030,0x3105204312506533,0x1433400602313103,0x331331074132310,0x6403212003106311,0x3320511542302310,0x4230231052154231,0x5225423133205125,0x3320521542302310,0x1142230050154231,0x6124221013001015,0x3220653420302310,0x2254230231054231,0x6116314221014006,0x631612422101400,0x75310153142240,0x4006126324221014,0x2400753101532422,0x31071132310142,0x2001003106402112,0x611532202310611,0x214301034003221d,0x2122403221c07633,0x1320103422400303,0x2021132031332043,0x1034006532113203,0x3323400763431320,0x332340076110343,0x1033234007114331,0x2313202310722433,0x23133100a102260,0x6215023133106235,0x1323103433400041,0x5110353142240074,0x7511035324224007,0x3300611422103300,0x2210340061242210,0x4221034006316114,0x1422103400631612,0x1242210340063261,0x3234224000816326,0x3103422400761103,0x103222122d071132,0x3021c06423022013,0x23023113102001c0,0x1063350221335064,0x4007211003113024,0x3400711433541323,0x2232072243354132,0x4221022e06322123,0x2213320541322250,0x2240007106163221,0x2032e07614332134,0x1622410311300412,0x4132352241040002,0xd06534114103007,0x631601522413400,0x224134004112032e,0x4132114006016325,0x4112022e0731622,0x314224133003021d,0x3134223002001d06,0x2542511302410651,0x1164230220241072,0x4106324224133006,0x2300722542512302,0x2130241065110042,0x4222133007225425,0x611422413300602,0x2230061242241330,0x4122002c06325124,0x3300611422213300,0x220241061242221,0x5423133207634203,0x2302502210410603,0x1050153142240074,0x4222134003201d07,0x1532422400631601,0x2230220241071050,0x6124222134006116,0x2210531422400631,81383927082770550,0x7115323022024105,0x731542422213400,0x72264231332140,0x4007316225423134,85973228238152467,0x1260354132340031,0x7315425012134007,0x3400501533213300,0x1340076354154021,0x2c00e17635315302,0x3211320001400321,0x54332225064231,0x8224336413231015,0x702313531103410,0x211c064231321232,0x7534205113024103,0x753420512302410,0x7110343354132350,0x7012125113224208,0x2433641323103500,0x3221251132242082,0x4302123222900b17,0x3400761510323430,0x2240076131342241,0x2d00f17513132114,0x2122d00c1412200,0x2061130220251020,0x4004312022c08634,0x753313211422]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,19,20,22,23,24,26,27,28,30,31,34,35,36,37,38,39,42,43,46,48,49,50,51,52,54,55,56,57,58,59,60,62,63],[0,1,2,3,16,17,18,21,25,29,32,33,40,41,44,45,47,53,61])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,1048576,4194304,8388608,16777216,67108864,134217728,268435456,1073741824,2147483648,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,4398046511104,8796093022208,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,65536,131072,262144,2097152,33554432,536870912,4294967296,8589934592,1099511627776,2199023255552,17592186044416,35184372088832,140737488355328,9007199254740992,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 969 969 524287 45 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,35184439197824,4398054899728,288230925908574210,36028865738571776,4503608217321472,562951027165184,70368878395648,8796109799456,576461851817148420,72057731477143552]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffffffff00000000,0xffff00000000,0xf0f0f0f00000000,0x3333000033330000,0xa0a0a0a0aaaaaaaa,0xaaaa8888aaaa8888,0xffffccccffffcccc,0xffff000000000000,0xfff0fff0fff0fff0,0xff0fff0fff00ff00,0xf0fffff00000000],[0xf000f000f000f0,0xf0f00000f0f0,0xff0fff0f00000000,0xff000000ff00,0xffff0f0f00000000,0xff00ff0000000000,0xf0f0f0f000000000,0xffff0f0fffff0000,0xf000f000ff00ff00,0xffffffffffff0000,0xccccffff00000000,0xaaaaa0a0aaaaa0a0,0xfffffffff0f0f0f0,0xccccffffcccccccc,0x3333333300000000,0xffffcccc00000000],[0xf0f00000f0f00000,4278255360,0xf0f00000f0f0f0f0,0xffffff00ffffff00,0xfffff0f0fffff0f0,0xf000f000f000f00,0xf0f0f0f0fff0fff0,0x3030303030303030,0xff00ff00ff00,0xaaaaaaaaaaaa0000,0xf0fff0f00000000,0xa0a00000aaaa0000,0xf0f00000ffff0000,0xffff00ff00000000,0xff00ff00000000,0xcfcfcfcf00000000],[0xffffffffff00ff00,0xf000f000f000f000,0xaaaaaa00aaaaaa00,0xffffff0000000000,0xf0f000f0f0f000f0,0xf00ff000f00ff00,0xff000000ff000000,0xffffff00ffff0000,0xf000ff00ff00,0xffffff00ff00ff00,0xfff0ff00fff0fff0,0xffff0000ffffff00,0xffff00f0ffff00f0,4042322160,0xff000000ff00ff00,0xf0f0fffff0f0f0f0],[0x3300330033003300,4294901760,0xffffff00000000,0xf000f0fff0fff0,0xffffff0fff00ff00,0xf0f0c0c0ffffcccc,0xcfcf0000cfcf0000,0xf0f000000000,0xfff0ff00fff0ff00,0xffff00ffffff0000,0xa0a08080aaaa8888,0xa0a00000aaaa,0xff0000000000,0xff0f00000000,0xffffcfcfcccccccc,0xfffffffff0f00000],[0xf0f0f0f0f0f0,0xf0f0f0f000f000f0,0xff000000ff0000,0xffff0000fffff0f0,0xcfcfcfcfcccccccc,0xffccffccffccffcc,0xfffff0f000000000,0xf000f0f0f0f0f0,0xffffffffcccccccc,0xf0f00000f0f0000,0x5f5fffff00000000,0x2020202022222222,0x3333333333330000,0xffffffff0000,0xffff3333ffff0000,0x5f5f4c4c55554444],[0xff0f000000000000,0xffff00f000f000f0,0xf00ff000f000f00,0xfcfcccccfcfcfcfc,0xfffff0f0f0f0f0f0,0xf0f00000000,0xfcfcfcfcfcfcfcfc,0xfff0fff00000000,0xf0f0f000f0f0f000,0x5f5f000055550000,0xf0ffff00f000f0,0xf0ff0f00f0ff0f0,0xff00ff000f000f00,0xdfdfccccddddcccc,0xffff0f0ff0f0f0f0,0xffff3030ffff3030],[0xaaaaaa00aaaa0000,0xc0f0c0f0c0f0c0f0,0xcccc0000ffff0000,0xffffa0a0ffffaaaa,0xf0f0f000f0f0f0,0xffff0000ffff00,0xf0f00f0ff0f0f0f0,0xffff0000f0f0,0x3f3f0f0f33330000,0xececececeeeeeeee,0xffff0000ff00,0xffff0f00ffff0f00,0xf0f3f3f00000000,0xffffff0fffff0000,0xccccececcccceeee,0xf0f000f000f000f0],[0xf0f0f000f000f0,0xaaaa8888aaaaaaaa,0xccffccff00000000,0xf0f0f0f0f000f00,0xf000f000f0f0f0f0,0xf0f0f0f0f0f0000,0xf0f0c0c0f0f0c0c0,0xc0c0f0f0c0c0f0f0,0xffff000f00000000,0xff0fffffff00ff00,0xf0000000ff00ff00,0x3333030333330000,56294136348672,0xfff00000fff0,0x3f0f3f0f00000000,0xa0a08080a0a08080],[0x3303330300000000,0x5f00ff005500ff00,0xfff0fff000000000,0xf0fff0ff00000000,0xf0f0f000f0f0f00,0xf0f0fff0f0f0fff0,0xf0fff0fff0f0f0f0,0x3f3f0f0f00000000,0xffff0f0000000000,0xf0fff0f0000ff00,0xf00ff0000000000,0xf00ff00000000,0xccccfcfcccccfcfc,0xff0f0000000f0000,0xff00ff00ff00ff0,0xfff0fff0f000f00],[0xf0f0f0ff0f0f0f0,52986758885616,0x33f300f033f300f0,0xdfdf0000dddd0000,0x5050f0f05050f0f0,0xafaf0f0faaaa0000,0xffccffcc00000000,0xffff3300ffff3300,0xa0a08080a0a0808,0xffffffff00f000f0,0xff00ff00fff0fff0,0xfff0fff0f0f0f0f0,0xf0f0f0f0f000f000,0xf0f0f0f0f0f00000,0xffff0000cccc0000,0xffff0f0fcccc0c0c],[0xffff00f000000000,0xcfcf0000cccc0000,0xff0f0f0f00000000,0xff00ffffff00ff00,0xfffff000fffff000,0x30003000ff00ff00,0xaaaa8a8aaaaa0000,0xafaf8f8faaaa8888,0xa0a08080aaaaaaaa,0x8080a0a08888aaaa,0xfff000f0fff0fff0,0xecec0000eeee0000,0xa0a0ffff00000000,0xaaaaaa0aaaaa0000,0xfcfc0000fcfcfcfc,0x3030ffff00000000],[0xffcfffcfff00ff00,0xffffcfcfffff0000,0x3300ffff00000000,0xffffccccf0f0c0c0,0xffffffccff00ff00,0xfffffcfcf0f0f0f0,56079371271936,0xc0c0f0f000000000,0xfcfcfffff0f0f0f0,0x30300000f0f0f0f0,0xff0fff0fff0f0000,0xffff0000cccc,0xaaaaa000aaaaa000,0xfff00000fff0fff0,0xffff0f0ff0f00000,0xeeeeececeeeeecec],[0x2222202022222020,0xff000f0000000000,0x3333030300000000,0xf0f0ffff00000000,0xffff0000f0f0f0f0,0xcfcf0000cccc,0x5f005f0055005500,0xf0f000f0f0f0f0f0,0xf0f0f0f0fffff0f0,0xaaaaa0a0aaaaaaaa,0xccff0000ccff0000,0xffffffff0000f0f0,0xc0c0c0c0f0f0f0f0,0xff000000ffff0000,0xff00000000,0xaa20aa20aaaaaaaa],[0xa0a0a2a2aaaaaaaa,0xff30ff00fff0fff0,0xccfcffff00f000f0,0xffff00f0fffffff0,0xccccffcfcccccccc,0xf00f00ffff00ff00,0xffff00000f0f00,0xcfcf0000cccccccc,0x3333330333330000,0xcf00cf0000000000,0xcf00cf00000000,0x30303030ff30ff30,0xcfcfcfcfcf00cf00,0xaaaa888800000000,0xff0fcc0c00000000,0xffffccccff00cc00],[0xf0f0c0c000000000,0xf0f0c0c00000000,0xff00cc0000000000,0xff00cc00000000,0xc0c0f0f00000000,0xcc00ff0000000000,0xffccffffff00ff00,0xcc00ff00000000,0x33000000ff00ff00,0xcc0cff0f00000000,0xccccf0f0ccccf0f0,0x3333f0f03333f0f0,0x33330000f3f3f0f0,0x33330000ff33ff00,0x3333ffff33330000,0xffff00f0fffff0f0],[0xccccfffcccccfffc,0xf00000ffff0000,0xf000f0ffff00f0,0xaaa0aa00aaaaaaaa,0xf0fff0000000000,0xf0ff0f000000000,0xf0f00000fffff0f0,0xf0fffff0000f0f0,0xf0f00000fff0ff00,0xf0fffff0f00ff00,0xffff5f5f00000000,0x55555f5f00000000,0xff000f00000000,0xffff0f0fff000f00,0xffff00fff0f000f0,0xff000000fff0f0f0],[0xffffff000f0f0f00,0xff00f0f0fff0,0xff0fff00ff00,0x3333000033333300,0xf0fff0fff00ff00,0xf0f0c0c0f0f0f0f0,0xcfcfffcfcccccccc,0x3333330033330000,0xc0c0f0f0c0c0c0c0,0xff00ff0fff00ff00,0xff00f000ff00ff00,0xaaaaaa00aaaaaaaa,0xf0f0f000f0f0f0f0,0xfcfc0000fcfc0000,0xfcfcfcfc00000000,0xcfcf00000000],[0x3030ffff30303030,0xf0c0f0c0f0c0f0c0,0xffcc0000ffcc0000,0xffcc0000ffcc,0xffcc0000ffccffcc,0xf0f0c0c0f0f0c0c,0xfffff0f0ffff0000,0x3333f3f30000f0f0,0xfff0fff0fff0,0xffff0f000f000f00,0xf0fffff0f0f0000,0x3333303033333030,0xf0f0fffff0f0,0xff00fff0ff00fff0,0xff000f00ff000f00,0xf0fff0f0f0fff0f0],[0xff0000ffff0000,0xf0f00000fff0,0xf0f0f000f000f000,0x30cf30cfff00ff00,0xa0a08080ffa0ff80,0xff0aff080a0a0808,0x55507770fff0fff0,0xa0a08080aaa08880,0xff0fcc0c000f000c,0xf0f3c3cf0f0f0f0,0xff33ccff00ff00,0x3c3c0f0ff0f0f0f0,0x33cc00ffff00ff00,0x33f300f0fff3fff0,0x3f3fff0f33330000,0x5f50fff05550fff0],[0xccfc0000fffc0000,0xf0ff0fffff0000,0xa0f000f0aafa00f0,0xff0fff0f0000,0xf0ffffffff00f0,0xf0ff00ffff00ff00,0xf00ffff00ff00,0xfff00fff00ff00,0x5f0fff0f5500ff00,0x5000f0005500ff00,0xa8a888a8aaaaaaaa,0xfff0ff00ff00fff0,0xfcfccfcffcfcfcfc,0xfff0ff0ffff0fff0,0x303ff0300000000,0xfcfc00fcfcfcfcfc],[0xfcfcfc00fc00fc,0x3030ffff3000ff00,0xcfcf0000ffcfff00,0xcfcfcf0000000000,0x30303000ffffff00,0xcfcfffcf0000ff00,0xcfcf00cf00000000,0xcfcfcf00cfcf0000,0x3030ffff3030ff30,0xcfcf0000cfcfcf00,0xcfcf00cfcfcf0000,0xff303030ff30ff30,0xf0c0ffccffcc,0xaaaaaa88aaaa0000,0xaaaa80a0aaaa80a0,0xffffc0f000000000],[0x3f0f3f0f3f0f0000,0xc0f0ffffc0f0c0f0,0xaaaa88aaaaaa0000,0xbbaab3a0bbaab3a0,0xb3a0b3a0bbaabbaa,0x5f5f7f7f00000000,0xf5f5f7f700000000,0xfaf0f8f0faf0f8f0,0x50f070f050f070f0,0x55ff77ff00000000,0xf0faf0f8f0faf0f8,0xf050f070f050f070,0xff55ff7700000000,0xfafaf8f8f0f0f0f0,0x50507070f0f0f0f0,0xf0f0f0f0fafaf8f8],[0xf0f0f0f050507070,0xf333f00000000,56285545431024,0xf033f300000000,0xffffccfc00f000f0,52987011526896,0xf0f3f3f0f0f0000,0xff0fcc0c0f0f0c0c,0xff0fff0cff00ff00,0xf000f300ff00ff00,0xf0f0f3f0fff0fff0,0xf0f0c0f000f000f0,0xff3fff0fff00ff00,0xc000f000ff00ff00,0xa2a2a0a0aaaaaaaa,0xff0cff0fff00ff00],[0xf300f000ff00ff00,0xcf00ff000f000f00,0xaa22aa00aaaaaaaa,0x333f000f00000000,0x33f300f000000000,0x3f330f0000000000,0xcccc0f0fcccc0000,0x33f300f0f3f3f0f0,0xffff00f0cccc00c0,0xffff00f0ccfc00f0,0xff000f00cc000c00,0xf0003300f300,0xf0fff0f0c0ccc0c,0xaaaa8080aaaaa0a0,0xc0c0fffff0f0f0f0,0xccfc00f0ffff00f0],[0xcfcf0f0fffff0000,0xbbbbb3b3aaaaa0a0,0x55555fff00000000,0xccfcccfcfffcfffc,0xffffcccfcccccccc,0xffffccfccccccccc,0xffcf0000cccc0000,0xffcf0000cccc,0xffff3303ffff0000,0xccfc0000ffff0000,0xff0fff0f0f000f00,0xffffcfcccccccccc,0xf0fff0f0f00ff00,0xf0f00000ffffff00,0xf0fffff0000ff00,0xf0f00f0f00000000],[0xf0000f00ff00,0xdddddfdf00000000,0x55ff5fff00000000,0xaaffa0ff00000000,0xccccececccccecec,0xdddddfdfcccccccc,0xff33ff03ff00ff00,0xcc00fc00ff00ff00,0xffffff0f00000000,0xccccfcccffccffcc,0xf0f0ffff0000,0xffffccccf0f0f0f0,0xffff00fff0f0f0f0,0xffffff00fff0fff0,0xff000f000f00,0xdfdfdfdf00000000],[0x5fff5fff00000000,0xffff5f00ffff5500,0xa0ffa0ff00000000,0xa0a0ffa0aaaaffaa,0xfffff000ff00ff00,0xcfcfffcfccccffcc,0xf0f0f000ff00ff00,0xc0c0f0f0cccccccc,0xaaa0a0a0aaaaaaaa,0xf0f00000f0f000,0xffff0000000000,16776960,0x303330300000000,0xf0fff0f0f0f0000,0xa0a0aaa0aaaaaaaa,0xffff00f0f0f0f0f0],[0xf0fffff0f0f0f0,0xffaaff00ffaaff00,0xcfcf0000cccf0000,0xf0f0f0f00000,0xf0f000000000f0f0,0xff00ffffffffff00,0xff00ff0000,0xf0f05050f0f0f0f0,0xff0000ffff00ff00,0x303ffff00000000,0xfcfc00000000,0xfcfc00fcfcfc00fc,0xfc00fcfcfcfcfc,0xcfcfcf00cfcfcf00,0x3030ff303030ff30,0xff30ff3030303030],[0x30ff30ff30303030,0xcfcfcfcfcfcf0000,0xffff0f0cffff0f0c,0xffcc0f0cffcc0f0c,0xffccffcc0f0c0f0c,0x33ffff00000000,0xffcc00000000,0xffffffccffff0000,0xffccffccffcc0000,0xf3f00000f3f0,0xffffc0f0ffffc0f0,0xccff00000000,0xffffccffffff0000,0xccffc0f0ccffc0f0,0x3300f3f03300f3f0,0xccffccffc0f0c0f0],[0x33003300f3f0f3f0,0x3f0f3f0f33003300,0xccffccffccff0000,0x3300ffff33003300,0xaa008800aa008800,0xaa008800aa0088,2863302792,0xfff0ccc0fff0ccc0,0xff0fcc0cff0fcc0c,0xf0ffc0ccf0ffc0cc,0xffffcccc0f0f0c0c,0xff00ccffffcccc,0xffffcccc00ff00cc,0xff00cc00ffffcccc,0xccc0fff0ccc0fff0,0x3f330f003f330f00],[0xccccffffc0c0f0f0,0xff33ff0033330000,0xccccffffcc00ff00,0x33ff00ff33330000,0xff0fff0fcc0ccc0c,0xffff0f0fffff0c0c,0xffffff00cccccc00,0xffff00ffcccc00cc,0xf3f30000f0f0,0xffffc0c0fffff0f0,0xccc0ccc0fff0fff0,0x33f333f300f000f0,0x3f333f330f000f00,0xccccc0c0fffff0f0,0xcccccc00ffffff00,0x3333ff330000ff00],[0xfffff00000000000,0xf000ffff00000000,0xffff0fffffff0000,0xfffff000f000f000,0xf00fff00f00fff0,0xfff00f00fff00f00,0xfffff00000000,0xfff000000000,0x3333003033330030,4294902000,0xf0ffff00000000,0xffcfffcfcccccccc,0xf0ff00000000,0xf00ffff00000000,0xf00ffff0f000f00,0xf0fff000f0fff00],[0xfff0ff00f0f00000,0xf0ff00fff0f00000,0xaa00a000aa00a000,0x55005f0055005f00,0xa0a00000a0a0,0xaaaaa0a000000000,0xfff0f000fff0f0,0xff00f0fffff0f0,0xff00fff00000f0f0,0xf0f0ff00fff0,0xfff0ff0000f0f0,0xa0a0aaaaaaaaaaaa,0xff0fff000f0f0000,0xaaaaa0a0aaaa0000,0xffffff00f0f0f0,0xccccffffccccfcfc],[0x3333000033333030,0xff0000f0fff0f0,0xa000a000aa00aa00,0xa0a0a0a000000000,0xff0f0f0fff000000,0xf0f0f000000000,0xf0f0f00000000,0xffffff00ff0000,0xff00ffffff000000,0xff00ffffff00,0xffffff000000ff00,0x3333330000000000,0xf0f000f000000000,0xf0f000f00000000,0xfff00000f0f0,0xffff0f0fffff0f00],[0xccccffffccccffcc,0xf0f00000f0f000f0,0x3030303033303330,0xf0f00000fff00000,0xf0f00000f0f0f000,0xf0ff0000f0f0,0xf0f000f0f0f00000,0xff00fff0fff0fff0,0xff000f000f000f00,0xf0f0f000f000f00,0xf0f0fff0fff0fff0,0x2222222222220000,0xa0a0a0a0a0a00000,0xaa00aa00aa000000,0xaa00aa00aa0000,0xaaaa00000000],[0xa0a0a0a0aaaaa0a0,0xfcfc0000fcfc,0xf0c0f0c0f0c0f0c,0xf3f0f3f0f3f0f3f0,0xf3f3f0f0f3f3f0f0,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0c0c0c0c,0xf3f3f3f3f0f0f0f0,0xfff00000fff0000,0xfff00000fff00000,0xff0f0000ff0f0000,0xf0ff0000f0ff0000,0xf0f0000000000000,0xf0f000000000000,0xf0f0000ffff0000,0xffff0000f0f00000],[0xffff00000f0f0000,0xfff0f0f0fff0f0f0,0xf000f0f0f000f0f0,0xff00ffff00000000,0xffff0000ff000000,0xffff000000ff0000,0xf0f0f0f00000f0f0]]
def stop_P_5 : List (List Nat) := []
def stop_d_5 : List (List Nat) := decS stop_W 2 [0xa0195545d2019ac6,6557]
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_5 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 2 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[942,962,889,788,367,904,859,878,944,958,957,964,965]]
def stop_d_6 : List (List Nat) := decS stop_W 157 [0x69dc6d651203aed6,0xd6426b0d6d665120,0x2019bed714200b54,0x7514da01964d7514,0x19ded751ced42019,0x651201955d651420,0x94010d651201965d,0xac6149c901976514,0x19920198a6512019,0x10d7961992019ca6,0xd651da0197965140,0x2d20197614201975,0xe6d6a0d420197613,0x512f90e6d6515920,0x10d75159201910d7,0x592010d6512f9019,0x1976512f9010d651,0x62c42019761480d0,0xa019eed71420191b,0xd6514940f6d6514d,0x9c9cc03651494061,0xc752945d203ac714,0x1203ac651fed203a,0xd79629199da0366a,0x14200b33d6514061,0x10d75295920092b7,0x592061d651592009,0xd75292f90092b751,0x9061d6512f900910,0xd65e942061d6512f,0xc42cc0365423b061,0x9d85d6514030fd62,0xd6512031fd651407,0x89d1a0376514032f,0x9d0376512033fd61,0x3615921a0096149,0xb149038775923b1a,0x8ac7512034fdac7e,0x5d2038ac75a9d203,0x38651da0395d654,0x87199da038653cda,0x200907d754b4202a,0x755920092b875159,0x98675592009820d,0x12f900907d715920,0x20d752f90092b875,0x35fd1b752f90098,0xd643d420381b7142,0x400911d65140096f,0x965149453d096149,0x3730d75149442d0,0xc7117d037661494a,0xd24a0375127fd03a,0x6199da0374d65117,0x340d619971dda03,0x1995c24a037199da,0x2b9d037142038fd6,0x651409fd0961995c,0xd0979651453d0979,0x6581d14009651442,0x4203bfd614203afd,0x203696512c9d0361,0x96120369dfd61cfd,0x1da03fb712c9d036,0x50d163d03fb7550d,0x24a03751203efd65,0xd751203d9d652d14,0x7d009751203c2dd9,0x592a5d0097515922,0xd7159200921d6751,0xbffd751590092bb5,0x92b11d75120092,0x7159200911d61592,0x92b6615920092b6,0x65159253d0965920,0x42d096592009620d,0x1592037d09651592,0x96615924a00967,0x12f927d00971599a,0xe7512f9a5d00975,0x92bb5d75120092b0,0x90092b11d751f900,0x9612f900911d612f,0x942d096512f953d0,0x5e942a5d0097512f,0xd0965e914242d097,0xc5d0984d75e94242,0x420c5d0911d75120,0xd77420c5d092b671,0x4009665100984db5,0x71592e9d036752d1,0xb036652d14b0d036,0x124a03791d752d43,0xd0367144a03773d7,0xca1d0376752d14a1,0x1d1b614200b1b611,0x6142010e1b614233,0x3f9d1b6142047d1b,0xd6b1d1031bfa6142,0x20341d6120e20341,0x37511c2083d611c,0xed2d03651430ed2d,0x514a1dd2d0375140,0xd03696511cd2d036,0x11ca1d03c1d714d2,5]
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 2) (nx := stop_x_5) (decH stop_P_6 249 [0xf80fa3f0791f0801,0xac3ffa3f0bd1f9c3,0x303ac3f080791f03,0x2029c3f06b3f0310,0xac3f03b3f042b3f8,0xb3f0053f06873f01,0x18b3f317b3f34106,0x2f863f1013431313,0xfab3f9b3f0033f41,0xbb3f0412f033f412,0x60bb3f6020053f0,0x3f0381f7b3f10806,0x9190381f8b3f1011,0xfa53f1023f050950,0x2421803f863f1023,0x3f10206cb3f10210,0xfb3f5195021026cb,0x1201a53f1a53f030,0xc3f524070c3f5202,0x933c3f071211c3f0,0x1394701291012022,0x291b33f313396c3f,0xc3f09521240f1031,0x713c3f207095218,0xd73f51f33f1d33f3,0x139472913c3f0121,0x240f010090c3f39,4552691554564]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 157 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[942,962,859,889,788,944,893,858,872,367,66,957,848,338,793,532],[387,475,816,862,943,898,800,846,835,888,891,776,904,804,442,929],[964,335,406,799,950,885,789,797,781,407,801,827,896,849,878,829],[782,877,815,828,787,809,817,826,831,902,785,408,784,780,958,852],[923,830,647,644,340,795,979,980,982,984,985,993,994,995,624,879],[796,374,1026,1037,609,1047,918]]
def stop_d_7_0 : List (List Nat) := decS stop_W 164 [0x330d851420350e7,0x460e2036851457d2,0x8514d1d0373d6851,0x42009751420370e6,0x562d1592037562d1,0x67d773a1420367d7,0x542dc03e2d714203,0x9dc03751592dc037,0xe75e942dc037512f,0x4290e03751420380,0xd037514dadc03751,0xc926b0375177d20a,0x751426b069d7177d,0xd6d751203c6d1ad,0x7d426b036751426b,0x6b09b751420d6d68,0xe75142a0e0375142,0x26b038a7514203b0,0x37ab1426b037aa1,0x142d0e0375142c0e,0x6b037eb1426b0375,0x5aa12032ad72c142,0xe0375123ad03a97,0x5142072dea75142e,0x1e037514203f0e7,0x68514211e0375142,0xd203fb85121e4203,0x91420331e85b91c0,0x1e6b91d5d420375b,0x75142051e6514204,0x20354d7561e14203,0x70a1420354d75159,0x82d0961420354d6,0x670a14082d377514,0x2082d0b714082d37,0xe3751420371e7514,0x5d14200975142081,0xd773a1420397d75e,0x5142091e61420397,0xd0097514293d02a7,0x1420a1e2a7514293,0xc1e751420b1e0975,0x9401964d75142019,0x851401964d797514,0x197514201964d8a,0x94019f5d7514d1e2,0x8514019f5d797514,0x197514c92019f5d,0x42019f1e7514e1e2,0x197514201902e751,0x222e019751412e20,0x975132e420197514,0x1952e751442e201,0x149420194ad85142,0x19751462e201975,0x42019e1d7514272e,0x197514928b019751,0x94d901977b5128b0,0xa975149401977514,0x9c92019751492019,0x965194d420197514,0x6d142019653c4201,0x2019651994201970,0x7512019ca7971994,0x197797514d901979,0x7512019798a75140,0x9ca5b7514a4d2019,0x5d0d142019751201,0x9019775b91420197,0x73a142d90197142d,0x2019673a14c92019,0x965116d201963a14,0xd4201965132d201,0x6d7714201974c75a,0x4201910d7851420e,0x10d65142010d7751,0x6515920197751420,0x2f90197751592019,0x1977512f9019651,0x714201978a714c92,0x20197670a1420197,0x4d75142f1d019714,0xb14201975142019b,0x197514c4d201975a,0x4b14201975142bb0,0x1977b512019a975,0x42019e0d75126d42,0x3d7514236d019751,0x4da201975142019a,0xd0197514da019651,0x51480d0196514280,0x4d2019752c420196,0x75142b3d0197514d,0x19c3d7514246d019,0x75146c2019751420,0x20355d751429a019,0x7529120365d75291,0x940097514940333d,0x751494cc03752914,0x203ac729149c9037,0x76a149c920375291,0x4d4203751420382e,0x56a1420392e86a19,0x3a2e7515ad42037,0x7291992038a75142,0x9203ca76a1994203,0x71995ad420372919,0xc037975291400979,0x5291da03797514c]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 157) (nx := stop_x_6) (decH stop_P_7 1060 [0xc940797323832421,0x904940490a902c90,0x9979079202790790,0x99ac1060210797c0,0x42101c99379213f0,0x3ac3f42149939c3f,0xbb0bb48ac3f9c3f1,0xc3f01bc3f4040bb0,0x24306da05650559b,0x2020430164314050,0x187961da10990810,0xa10ac613f10494bc,0x909979060da0303d,0x9790602791029032,0xa083030302790609,0xcc593590a2036922,0x87031431507a2f15,0x909080212032cc3f,0x1042404f903b1712,0x301608cc3f03529,0x2404ea0605ef2f09,0x67a0855942406a20,0x7a59aaa9a403159a,0x9010610959159159,0x9d949ad940459405,0xf05dc3f0479a750b,0xd940405904b96ec3,0xb7b9d90b1bb950b,0x29b97b90fc3fb940,0x565059460529b954,0x598908929b968959,0x940609a2900b2940,0xbb960b29670d3f8,0xb2c1b0b909a29b96,0xb901d3f892900b50,0xd94049ad92d3fb90,0x8904b9ec40454dc,0xb9089052a1f89d9,0x90b905d3f890ecb9,0x323f05294059490b,0x9295890589002f07,0x894a0896b1f4a78,0x48905a07523f061b,0x7523f08929fc089,0x50fc8907d3f895a7,0x9a50b97d3f01d3f,0x545000d704a0b47,0xb9fc0510db95d3f,0xa2f7b902d3f49ab9,0x5890506a061b0507,0xb9ad3f0b929404a0,0xf02c07c1f02c04a0,0x9bc1f4a789290623,0xa59a4a5290894a08,0x9a4a5295bd3f4a54,0xad3f05cd3f4a54a5,0xbcb6cbcd3f0bd3f4,0xb01b404ed3fdd3f0,0x20d0bf90e3ffd3fc,0xddc0b5940430d,0xdfd3f0dd3fa23f4,0x90b907b4045407b2,0x890897b0b908908,0x30d0e3f0ed3fb23f,0x9053c0408940691a,0x40489053c0b9050b,0xb89b94e3f440d0ec,0x46a06a0404940400,0x9a1b060505492940,0xd9489050d061b050,0x4a0529054b91f0b9,0x540bc0689055e3f0,0x490b90b905048904,0x7890490529054059,0xf404899a1b42909a,0x2f1bb96c23fb9ec3,0xb9505b910d50582,0xa5c23fb96e3f822f,0x294a5b910d5822f4,0x9a4a52940d0504a5,0xb90ac540d4a54a5,0xb9054e3f4a5ac4a5,0x2c05089298902c9a,0x56a01b060504a529,0x92905059490b9050,0x891d3f0892049058,0x202892d3f0892072,0xbd942992127e3f10,0xd960d8e3f41dc4d,0xe3f4099dc4d94ba4,0x233f9e3f0ba4ba9,0xba0ba039020a01ec,0xf089be3f03ae3f50,0xf0ba9903902895d3,0xce3fba0305093ce3,0x4914ba49061da030,0x5a05a0918031540,0xe3fba01402491431,0x910390289fc0894d,0x4205a09913105a04,0x5a1072897d3f089,0x100d02979b499131,0xd479b4770dee3f0,0xf10d0733fde3f050,798923695923]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 207 [0x420376a1203798a7,0x756a14202a75b2e1,0xf6d33d7514203c2e,0xd751420f6d651420,0x333d670a1420333,0xe75142d3d00b7142,0x420375d7514203d2,0x67a7d14c92037291,0x32d20377a7d14203,0x9729a0d420377291,0x2f90097529159200,0x7529e94200975291,0xcc0097529423b009,0x529420092b785142,0x1d77514200910d78,0x14200961d7514206,0x4200975142061d65,0x7529e959203756a1,0x2cc0375295923b03,0x3756a15920375159,0xccf903752923bf90,0x3756a12f9037512,0x42cc010d756ae942,0x38a714c92cc03751,0xa142cc037142cc0,0x80d0377142cc0367,0xb7292c4203772914,0x6a14203756a14209,0x3a9729142031b7ab,0x1e2e4203756ad120,0x8a8b7d6a1c920375,0x7ad0376a1420385d,0xd14203d7d85c7d14,0x7514038ad85d75c7,0x2e203756a142079d,0x56a1203e03756a1f,0xe0375b7d19ad2037,0xa1423e03756a1413,0xd751203aadd7d756,0xe3e4d75133e203e4,0xa14203e4d7512043,0x3d0b714203e4d670,0x40e3d3c3d751420e,0xd375146c0e3d3751,0xd1a0377514f7d0e7,0x751421a053e714f7,0x21a0375163e21a03,0x75e9421a0375173e,0x1a0375140308dbad,0x1283e1a0375189d2,0xad37141a0308d775,0x21a093e751dad20c,0x751203fadead7514,0x1a03771421a03e1d,0x37514299d0371494,0x9421a037514200bd,0x2a7141a03779719,0xd1421a03751421a,0xa0097b91421a037d,0x7515921a03751421,0x1a00977512f91a03,0x37715921a0377142,0x9421a037712f91a0,0xa09b7423b1a0377e,0x7ab1421a03751421,0x3855d74b1421a03,0x3e751203865d7512,0x9d9038a98514203a,0xa985149400987514,0x9c90387751490387,0x388149403876814,0x512038ac754b1492,0x203885eb14920388,0x514203b3e75f3d14,0x5d8a75120395dca7,0x53c2038ca7512039,0x388a753c20388a7,0x80a1994203881992,0x200bd37199420386,0x881992038ca71994,0x3840d843d1994203,0x5140098797199420,0x779680a140387798,0x851da03879714038,0x3c3e75118d42038,0x85f4d14203885142,0xbd02a75ab12038ca,0x754202a889751421,0x202a86754202a8a9,0xbd85ba4b42038854,0x91203885b9142032,0x85b912038fb85bcb,0xb88975e9b942038,0x8814203875d75420,0x33bd773aeb14203,0x877132d203877142,0x42009f2d7a0d4203,0x2d75159203f2d751,0x7d3f2d78512f903f,0x14203f2d7681420e,0x9009875159200987,0x75e914200988512f,0x907d785e9420098,0x5420092b87851420,0x87685420098720d8,0x14c9200988142009,0x3875e9159203885,0x55923b03875e9592,0x2038681592038768,0x875e92f903875159,0xf9038768523bf903,0x7ec8e94203876812,0x9420d3e37e942038,0x878514203805d85e,0x40387e0d8514bb03,0xbd77eb1420387851,0x1480d03877142034,0x2038772c14203878,0x67142035bd7682c4,0xf1d0388a854209b8,0x1b85aa1da0387512,0x1420381b75142038,0xe3e7512038a3da98,0x56bd420387514203,0x9420375f3e142037,0x199420328d7156d9,0x4e2038504e142037,0x1420324e8566d141,0x7f0d142031b7566d,0x42044e651420334e,0x20375142054e3751,0x1d142009751d1994,0x767551d159203755,0x14264e03751d4203,0xe03719942092d375,0x1592092d37514274,0xa7975142038d5a75,85196949]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 157) (nx := stop_x_6) (decH stop_P_7 1291 [0x1f00900905ce3f05,0x933f030533f0506b,0xc61f750aa067a0aa,0x59401f9140f9da14,0x2fe3f07047e3f4c,0xba52910421209942,0x5056a01605fe3f0,0xe13f00aad3f02972,0x7200980308009272,0x272e13f01bd3f029,0xf3f2beb7cd3f070,0xeb2f3f0120d1f3f0,0xf03f3f6bab404390,0x90ab5f3f0130d4f3,0xc6f3f0106fb8c043,0x47f3fea60ba43908,0x43f49bf9da01f90,0x3f3f0f3f59ea843f,0x94f3f1f3fcb1243f,0xf40443f590f9da1f,0x17f3f6f3f5f3f2f3,0x109f961591096404,0x3f01096f91616596,0xf7a0f9443f159644,0x1f901401ee3f08e3,0x39020543f44c0ba,0x743f09bc9643f09b,0xb0149b7bda0120d0,0x943f041a843f407,0x80109b3c5c0130d,0xf40340f9cb506a01,0x4040409b8f3f9e3,0x72e13f0140d02972,0x94e3f0a43f8f3f02,0xda080d580db43f43,0x50d15533f080d06,98585522206692401,0x522910710102ca5c,0x3f0ba1340c43f010,0x3f19f3f03030329f,0xb01af3f4ba1f90af,0x5bf3f10810801407,0x81bf3f4080145ba8,0x10103c2140512180,0x690690692910102,0x69140969cf3f049,0x6910408104069104,0xa930bc1f09cf3f0,0x3f40df3f1081df3f,0xef3f104069098ef,0xf090391991050908,0x691ff3f03a9306b1,0x30991305a1069430,0x49104069601ff3f0,0x40f910540691030,0xf910808140407b14,0xb004f14090004f10,0x1013c409104f0107,0x104f1049104d1f10,0x1034069140406964,0x43f2027392720569,0x39491802f43f820f,0xa1d9e94d92449131,0xe93960dd913d939f,0x3f39808d94b239d9,0x53f2394b3353f025,0xb84b90d394b02022,0x304f38032b63f134,0x4f404faf1f433f6c,0x39230553fff1f250,0x9390d8390202553f,0x9209049102491526,0xf0269604fe96970e,0x4fe9502752e9653,0xf39e90690753f257,0x203030853f392804,0x1f7953f02020853f,0x305a124b2085a28b,0x70302739205a0991,0x5a28b1f7c53f2020,0x37e907e94b20d53f,0x8a9e52f39070d70,0x9704f5e9604f69e9,0x92390f53f804f39e,0x24969020202f53f3,0xe902969252080821,0x60ba639529696395,0xe906904f57529690,0x4f3963065769669,0x25e9030305230379,0x3952969e908692a0,0x2739723982727390,0x396e9f9160273927,0x97b063f39e908cf9,0x923969163fe9432e,0x4f12b06a06a6903,0xb004f02b3979e90a,0xe902bc04fb04feb2,0xe04f16ba0d39e939,0xff04fab6b3979e90,0x7901079e90ab0014,0x4fcb39e90598cfb0,0xf363f263f0e04fa0,0x363f243f1f04fb04,0x60014fc04f263f79,0x7939739030a0d1c,0xc9e9024463f079e9,0x63fc9104f0c91793,0xa0dc91c2e9c94c95,0x502663f0795c908,0x1a763f1a01a79e9,0x20690691c6a81ae9,0x576984b032492049,0x3f993990d8087803,0x39082727394b3996,0xa90494b39084a63f,0x63f0635652696690,0xa98e9690aa969e9b,0x49204969a95e9069,0xb207114f084b2030,0x27030272727214f4,0xa73b0d7520272769,0xd705a00a35a0a35,0xca3137282523523b,0x8095cc593232616,0xf9c63f403ca075a8,0x98010c984043ea06,0x40870878104751fc,0x9482408084810607,0x3010fa1313059035]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 147 [0x35a675142084e2a7,0x7142035a1b715920,0x8d94e75142072d5a,0x49403d0097514203,0xb75149400921d751,0x4940097514940092,0x149400920d75a2d1,0xa965149400902d75,0x490376a975149009,0xa03768eb14903761,0x149037630d714944,0x920367148d403767,0x7512a4e03ac74b14,0x203ac75a9d1203ac,0x3d1427bd0385145d,0x75b4ef3d1420385f,0x330d85f3d1203fa,0x117d20367514924a,0x14203853c1da0365,0x6d1203fa75c4e76d,0x3519920374d8a757,0x971d2038a7199da0,0xd619920340d8a719,0x999203fa75142047,0x331d61994200b613,0x199424a036819942,0x9420371995c20367,0x1994203e4e71d4e9,0x5e037f4e19942037,0x920374dca7199420,0x3ca7115e99203619,0x3ca40d719971d20,0x19971d203fa71992,0x2037171d420340d7,0x942047d643d171d4,0x40d8199423f9d619,0x340d719942b9d03,0x2038bd40d71995c2,0x2d7581d14d903714,0x3d009797514d9031,0x51400921d7975140,0x97975140092b797,0x97920d75a2d140,0x751400902d797514,0x979675139400979,0xd7581d1403775140,0x3712d6751403712,0x779681403712d614,0x15c0377967144a03,0x20367581d1203fa7,0xa81d14203781d14,0x12d781d1420340d7,0x918d420371394203,0xd67142037941d713,0x20312d8c7142039b,0x98171d420312d714,0x142038515c24a037,0xcf4d12037525ef4d,0x2acb651fc200b650,0xe63a1203cb675120,0x512009cb65120335,0x200bcb612037cb67,0x15d760d14209b651,0x36915d75104d203,0x104dc92036977b12,0x325d751420abd697,0x36925d8a751214d0,0x71214d03695b7120,0x96961420369e2d,0x3696159203696142,0x7e91420369712f90,0x209b697514203bbd,0x97aa1203698a7514,0x14203697ab142036,0x6977b120369a974b,0x2036913d7eb14203,0x369714da0369614,0xd142036972c142,0x36915d714200b696,0x4d20369a97104d20,0x25d71420abd69610,0x4d036971214d0369,0x1420369cbd7aa121,0x2a696142dbd03697,0x71420369bbd71420,0x9b69614245e0369,0xd61420355e697142,0x322dcbd751402a22,0x51465e0322d75140,0x375e714203ebd67,0x58d1420367558d12,0xcda975aa12fbd037,0xc9268d02a8512030,0xd8514285e02a7514,0xa95e7514c9202a78,0x1420a5e2a7514202,0x202a75142b5e2a65,0xc5e02a2cd851cd14,0xa6514202a9c75142,0x4b14202a7514bb02,5]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 157) (nx := stop_x_6) (decH stop_P_7 937 [0x5350aa590aa0aa7a,0x3142120aa7a57aaa,0x1099128212020101,0xdb363593059030a0,0xdb19c09141d99cd9,0xd971d979d913d90c,0x3ad93afa1d93db8b,0xdb414f1d95b1314f,0x1d95bd93adb4d93a,0x60d514fdb47a10d9,0xb3f10d9414073f34,0xfa13160d791614f1,0x1d97147a1d91d97a,0xd93b1d91d92a3bfa,0x12a01902ad90d92a,0xd99390d0173f0a3,0xc0d13814f190191c,0x92a01918a12a0198,0x14f36c433f0a2380,0xf00a030350a36c09,0x6c20a03036c02404,0x32493504fae3f6c2,0xf20849132c905230,0x2a08a14f09c0da14,0x4f53b273f0814f09,0x8491324902a52a70,0x73f031031b14f320,0x4b3fb14f34b3f8a3,0xf3c14f8a804fde3f,0x73f1651f0c14fd14,0x3f1d14f3971f1024,0x50ca13590a090247,0xf2030a5a370830a0,0x1f08e14f1e14f673,0xa35a0a35a0a09065,0x3ca075ad53f05a00,0x210212320405a740,0x202773f1320320a0,0xca1309302773f13,0x5a370730af14f073,0x4f1024f673f2030a,0x2a1f14f009030802,0x290c10717299c191,0x124f78b172903713,0x4c07371fa173293a,0x71015b3a2907429,0x740470d224f2947,0x291324f5b3f71707,0x424f03101717170d,0xf10fa031295b3f13,0x108a130fa13295b3,0x909431313030424f,0x9a90a9091914a90a,0xa90a919a73f1901,0xd73814f103809a93,0x7373524f073080b0,0x497524f624f524f0,0x19624f0624f4738,0x820e14fa14f69073,0x92aaa653bb65021,0x2a6296fa0210c920,0xf40268bb68101020,0x499299824f202724,0x130724f42621924f,0x9190824f1019924f,0x961929ea09192490,0x1a1210c920211961,0x9101a8a11a120192,0x421196a1060191a9,0x20419c73f4262603,0xbc10bc1994212020,0x50d1c0f010606010,0x28a199921a912199,0x9919a94299e73f1,0x6099490a901060a9,0x48abb68a40bb6210,0x621014190a24fa90,0x2c73f02190a24f12,74486448022160409,0x19aa619aa64c61f7,0x2626021060202421,0xaaa605aa61924914,0xa06f73f040424978,0x9299090a90503b06,0x98a99099021a099,0x301012029952da0,0x303635953034059,0x59565cc594357aaa,0xb2903aa63aa65940,0x53bcc03059a03053,0x59aa904f067a053,1066]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 188 [0x42039c751202afa6,0x85d0d14bb037d0d1,0x3fb75b91235d03fb,0x120389fb851235d0,0x85b9140322d7550d,0x2038550d1488d203,0xd120375bc50db91,0x550d14203fb85bc5,0xfb7550db91203fb8,0x14c92038550d1203,0xdb9142038a850db9,0xe375b91d5e203750,0x120398d75b9120e5,0xc75120398dfb75bc,0x914209b7b9142039,0x2037abb91420375b,0xbc1203fb75bc188d,0x38a7bcb91c920375,0xbcb912037bcb9120,0x2037bcb91203670a,0x33cdfb7bcf5eb91,0x5b91206e03fb8512,0x3fb75b91da03fb7,0xcb9120375b9163d,0x316e75b91203fa75,0x4cd1203a97b91420,0xc2d74b14a8d20375,0x11cd90367512d903,0x3ec85cd14203675,0x142083d673a1424a,0x36726e14203673a,0xa120391d6752d142,0x2036736e14203673,0xd203656e746e1b8d,0x375aa16cd20371b8,0x3c2d4c757cd1db20,0x5120390d8cd75120,0xd85a2d142b0d0098,0xc8d75142b0d00920,0x9203d00975142009,0x75159200921d7515,0x920097515920092b,0x59200920d75a2d15,0x665159200902d751,0xf903d00971592009,0x7512f900921d7512,0xf90097512f90092b,0x2f900920d75a2d12,0x98512f900902d751,0x921d85e914203d00,0x420092b85e914200,0x5a2de94200975e91,0x2d75e914200902d8,0x924d85e9420090,0x4227d009785e9142,0x685142a5d0097851,0xd092b814200921d7,0x92bb5d7851420c5,0x120092b84d785140,0x1d7851200984d775,0x911d771420092b1,0x71420092b7681420,0x53d0977420092b76,0x7420097620d75142,0x7d0977514242d097,0x8142009696714203,0x97671424a00976,0x8514266e0097149a,0x76e7514c9200921d,0x6e14200975142009,0x8d75142096e09758,0x2dd8d7514202bd,0xd751200984d65142,0x911d6514200911,0x7514c920092b8142,0x253d0965420092b6,0xd751cd1420097514,0x242d096542009620,0xd65142037d097514,0x420099c7514009b2,0x6e0971420099c651,0x7514bb009651420a,0x9e0d654b142009,0xfa651400970d6514,0x1424a00968512009,0xc8d75159286d0375,0x92b0d03675159203,0x37512f986d03715,0xe9d037685e94286d,0x8149ab0d03768142,0x36975e915920324d,0x5923b036715923b0,0x369675923b03661,0x715924a037681592,0x2039cd71599a0376,0x367512039cd65139,0x5924a03681395920,0x367123bf90369751,0x2f9036967123bf90,0x376712f94a037681,0xb6e139203719af90,0x4d768e9423b03675,0x324d7ec8e942032,0x768e942036967142,0x49a03767e9424a03,0xfa750ce9392037e9,0xb9a037675e939203,0xd670a14037b2d743,0xc6e0305d814037b2,0x70a1420305d75142,0x4bb03771420305d6,0xd6714bb037670a1,0x14203acd7814037e,0xd750c103770d72c,0x92d6e03751037fa7,0xa75139203bcd7513,0x51203bcd6120376f,0xa037ec8511c03767,0x81429a4a03781424,0xa03781424a03730d,0x420e6e3768145c24,0x3767142083d7671,0x71203791d6714ccd,0x49a036752d140376,0x14a1d9a0376852d1,0xc0376611c9a03767,0xb6719a03791d6711,0x14e8d03767142031,0x6d20371403773d67,333209]
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 157) (nx := stop_x_6) (decH stop_P_7 1269 [0x2402a1549150aa65,0x21a12096902321a,0x2a03a13f1a203052,0x1a53b056a06f73f0,0x92c921183f21a202,0x13f1a2025352ba24,0xfa13f53c24fb24fa,0x45212301a8030383,0x1a1208202106a531,0x5206da0535049150,0x342321d24f421542,0x83f0521421202521,0x50210c912040c904,0x6908381a202d24f1,0xf1052a18b24f1530,0x6a15315302102c24,0x9102745409012050,0xe24f00980191320a,0x2e24f0900980092c,0x90809808a0909930,0x190583f70098080,0x75f24f07f24f0807,0x60607502f24f034f,0x7940ea1079f979f9,0x4f9c2beb18b12b10,0xf02b0c17917a1013,0x1eb2b17917903234,0xb790334f8b0c8b0c,0xf3a783f434f3a792,0x4f634f5b1983f534,0xf3f01013a7b3f73,0x34f5b13a5b3ab04f,0x4012b079101934f8,0x40eb790a34f2b03a,0x34f2b1b34fc04f41,0x4f1313a109eb791c,0x34f17a1010a83fd3,0xb83f3f34f19b83fe,0x934f834f1334f09,0x9a0d0b83f191b34f,0x4f9c6bab18b16b11,0x144f06b0c1791004,0xc8b1ab6b7917903,0xafa244f3a796b790,0x444f5b1c83f344f3,0x3f01013a8b3f544f,0x6b0791013af04f3f,0xab790644f6b03a01,0x1744f6b1014f4104,0x91d83f13a091ab79,0x4f01059fb59fb100,0x314303fbe83f0684,0x8c944f0301fb1010,0xf03a09a44ffb103a,0xf01b059391010f83,0xb13044f134f60263,0x144f234f60e83f01,0x5a1f093f6031844f,0x44f3a193f3a0334f,0x6244f3a6c44f5b1b,0x434f293f193fd44f,0x905be44f3a3344f,0x393fb44f244f534f,0x983f1493fe44f3a3,0x4743a59ea15c1fa1,0x444f634fec2fc44f,0xa01c0f13c3f05b13,0x544f734f3c3f59e,0x1834fd0d593f7a64,0x93fd44f17a101303,0xc3f095b0934f1095,0xf9cb05c3f793f15,0x10d0d40644fa34f4,0xf109f91bb34f1090,0x6a44f944f744fc34,0x34f10617a1091f91,0x10901929ea14090d,0x1f44f090e34fea16,0x303404059119f34f,0x60306363598b78b0,0x47af9103404f9059,0x4596364d0d045943,0xfa414b03f0159131,97179619156432473,0x36414f4c5940594,0xea1615b73a031303,0x595c3f1d0d109636,0x4224f0514f7c3f0,0x101893f163401594,0x4f7614f7a1f96f96,0x47af90616096132,0x9143063b603b2961,0x993fea063131329f,0x1594096019619619,0x71329171291609f9,0x910fa3b4c3b03070,0x732934fa32a3059f,0xaea3164c32937073,0x3f17902a62a6fa48,0x793c97c1cc947ba9,0xc947940c910c97c0,0x19019c93f319054f,0x7c01a3cd93f179c9,0x90396a30797c031a,0x19154f054f05a1f4,0xf4319c90c98a4239,0x8ae93fc9119c9f93,0x192c9119c9f93f19,0xe34fc918a19c910,0x50c9131191f34f09,0x40c91312a52a0a3f,0xa1193191a01a0c92,0x11909101a1031921,0xa08a6a849190501a,0x6a106a119106a108,81205737360086256,0x202a3f30cae92101,0x4310804010994083,0x9349601039130109,0x3531a1496121049,0x494202ac912a3499,0x1320a910210c9210,0x54f03e24f4930303,0x4902454f13c0dca3,0x192354f12101040,0x54ff44f10400f101,0x54f0901901254f01,0x654f09654f554f05,0xa90a911901903a3f,0xa90a9194a3f19319,0xca1190919012a030,0x191094090991192,0x482101018454f12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 70 [0x203670a196d42037,0x514200bb2d7196d4,0xd07e751420f6e9c7,0x3c2d17e751203c2,0x651203c2d27e7512,0xcd031b851429b31d,0x651592031b75142d,0x942031b77b12031b,0xb8c70a142031b713,0x42dcd031b7142031,0x31b6142031b37e71,0x43d142031b715920,0x31b7142031b40d7,0x75142bb00b71423b,0x347e75142bb331d,0x754b142057e75142,0x20377e7567e14203,0x65142072decd7514,0x2072d65187e2072d,0x37542072d665394,0x142031b7514da97e,0x75b1d1463d03700d,0x3675b1d163d03fa,0x92031bfa7b1d149a,0xa7e71391c2036713,0x7e0341d71420341d,0x1c7e420341d7142b,0xb71420341dd7e7,0xf8d9a03675142e7e,0x41d7142dbd036714,0x1c20368c71429a03,0x9d75146c0fcd371,0xdd24a03751424a0,0x37511dd24a03751,0x24a0391d7511c24a,0xd75142e8d4a03851,0xdd4a03851424a02d,0x1424a0373d851423,0x83d75146c2083d75,0x1c20334d751429a0,0x373d7514d2d03651,0x14d2d9a0375146c0,0x7514a1d9a03c1d85,0x9c1d7511c9a03c1d,0xca1d20368149a036,0x51a1d20391d68511,0x991d6711c2036967,0x51f7e203612036]
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 157) (nx := stop_x_6) (decH stop_P_7 476 [0x1052908609021040,0x30502731031329ea,0x35380a04050d6da0,0x2a3f202030a80d35,0x3f29902109921421,0x1210190ca103025a,0x8285c01754f07099,0x3f2027038703854f,0xf15c12ca2017172a,0x9210120991282954,0x1a54f07026a3f209,0xf3ca0202214f05c0,0x90991192ca1b54,0x84754f0352919ca7,0x4854f03507a3f0a0,0x8a3f10819080160,0x2490902a0249742a,0x63590a3030a530a3,0x9a3f1a930a536363,0x9721070a91c99379,0xb0d72a030319024,0xca1050210497c54f,0x8308497073c54f0,0x1f0a45d54f408497,0x29603438490a5316,0xf50849708a019705,0x16149019e54f0e54,0x1c9169395395ea16,0x1a11a169395395c9,0xaa3fa9daa978395,0x5a917175a9673f03,0x53030849354fa930,0x50305ba3f1616ca,0x4fa969490a930303,0xf529095059490945,0x9f54f09da0490f54,0xca3f16900909930a,0x164f58a5069064f0,0x69264f09a903050,0x4f264f464f0364f5,0x193564f09364f56,0x903564f2a919464f,0x20a909a9030654fa,0x20a9140901901920,0x50585030da3f1810]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 776 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[942,944,859,889,872,338,335,962,893,788,816,858,896,848,862,929],[367,888,66,532,475,846,789,776,793,801,377,950,496,342,4,835],[393,511,411,624,799,442,804,340,375,492,781,506,616,387,433,609],[782,798,784,565,815,957,943,465,866,372,787,679,958,964,576,356],[552,374,437,877,785,336,364,421,365,441,468,121,780,406,493,97],[193,904,123,407,87,574,891,923,89,849,573,584,680,348,93,885],[895,902,795,522,644,898,886,618,647,418,343,208,408,432,517,352],[534,621,918,484,512,254,533,658,1443,892,353,354,409,413,1071,821],[435,438,459,707,467,832,440,531,43,1411,622,632,649,659,794,660],[797,878,779,1624,1632,733,809,1118,1126,1132,519,1140,470,1172,291,802],[383,813,498,1234,1236,1237,1238,1248,514,1256,1257,1258,1264,1308,373,551],[766,328,1333,1352,1357,594,604,1388,1427,1440,1441,1442,1451,1452,1453,1510],[1520,1521,53,693,706,1654,1657,1671,742,751]]
def stop_d_8_0 : List (List Nat) := decS stop_W 61 [0xdd203851420308e7,0x51420318e7514c94,0x20375145dd203a98,0xb14d1d203851428e,0x36851420338e754,0x1457d203751457d2,0x9514d1d203630d95,0x20385145cd1d2036,0x2d142038562d1494,0x8562d14203783a56,0x35b87b562d14203,0x142036dd7562d142,0xdc03851420367d75,0x142dc03ca8514942,0x3783a5142dc0385,0x14c92dc0385142dc,0x38a87b5142dc0385,0x42dc035b85142dc0,0x3851426b0ad03851,0x31ad85177d426b0,0x426b03c6d851426b,0x37587d1426b03851,0x6b036dd8587d1420,0x85aa1426b0385142,0x26b03851426b03a9,0x714c926b037514c9,0x6b035b81426b038a,0x680a1426b0375142,0x426b036751426b03,0x3ea68514202aea71,0x4203eae2d83a1420,0x3ea75142009ea751,0x512f903ea7515920,0xea7685e914203ea8,0x7514248e03714203,0x3ea8a8514209bea,0x5ab14203ea85aa12,0x203ea851420358e7,0xb51203eaa9854b14,0x3ea85168e420377,0x51423ad0375eb142,89343975363544]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 959 [0x6876517310658ec8,0x232151f5260965ec,0x26125281ec13aa31,0x92094d9270923270,0x2325202d3cb5282d,0x3ea4351f53e99c3f,0x894ea3e93420ea34,0x3f65551f32895312,0x5913165551f593ac,0xeabc3f303652551f,0x3f34359314ac3f30,0x294b24a1dc3f31cc,0x152100929a19a192,0x4b851f12d112d119,0x2d50105012193040,0x94bec3f2900a0101,0x50301069101fc3f0,0x7113d09009690690,0x290a012509209229,0xc102ea0ea0501202,0x157179512131581e,0x71020bc2058ec810,0xbc0578779517303,0x51f5091d3f0d3f07,0xd24b2bc1921924b9,0x9252192bc199a0e0,0xc192b51fbc3b2521,0x344b05908905902b,0xd041d0bc50d3f030,0x69800a2d3f050e0,0xf3d3fe0d5030d51f,0x34b069055d3f04d3,0xaa0190e0d1d3f030,0x9aa3010aa080a070,0x2e51f7590201901,0x59206d3f2025594,0x7d3f591990d80a59,0x75905a8d3f195593,0xbc19301990df51f,0xa0ea025240280a02,0x3f4020192470202e,0x9439d3f7270909d,0xf70a09635ad3f093,0x92719095a042bd3,0x95a07672473cd3f,0x90919cd3f0947672,0xa07dd3f0361f091,0xd3f090510509056c,0xc361ffd3f1361f5e,0x905751512a12156,0xf0561f0905174b75,0x31e3f01020a070e3,0x64e3f3e3f092e3f0,0x9096e3f045e3f047,0x70190904d9747601,0x77920d0609043434,0xf1953519661f70aa,0x5a627c7e3f190ad3,0x19861f761f8e3f19,0x46451d73e3f1909,0x11f6961f03042719,0x5765619356509658,0x576090517057090,0x5a61f6197190202,0x61f56060ed3f5706,0xd0ba6ba3991d6f9b,0x9639a1dba6293991,0x79fc043037940203,0x2579201041d01099,0x92d3f01013037939,0x6a3930d6f9e61f67,0x6a629393cb68ec3f,0xffc3f20c039639eb,0x1939071f020c63d3,0x3d19071f64d3f191,85623858122482578,0xd51f06915d3f691,0x39039506c00a029,0x7303790371f01902,0x231e3f2520c06790,0x20c0e3f238c20c0,0x20c30390c39e3f19,0xfa23279033e3f030,0x24e3f7931e3f03aa,0x519a51f81902d803,0x504051956e3f0419,0xf794ea41a0479019,0x20c0419404046e3,0x20d892020cae3f24,0x303c71f89031319,0x97e3f03be3f03aa1,0xd71f00a00ace3f02,0x6ae3f26212520c03,0x20c7020c21de3f02,8384]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 57 [0xa03ea75142032ad7,0x752c14203ea8514d,0x4d03ea751420378e,0x500d14203ea8514d,0xbea7514288e037,0x75142037dd685142,0x203ea695142037dd,0x45c203ea6951a6d4,0x3751428dd036851,0x1a8e42037598e142,0x8985b91c0d420385,0x42d903851d5d4203,0x142d903add8519dd,0x4203851b8e420375,0x4203c8e75a0d1c0d,0x2037514203d8e751,0x1d5d4203685e8e14,0x203751c0d4200b75,0xd429a036951f8e4,0x3751bdd42036851c,0x420309e751bdd420,0x54d7519e14203751,0x514082d377514203,0xd3680a5142082d38,0xe5d1420385142082,0xe75e5d14203783a5,0x420397d751420329,0x783a514219d03851,0xe142037514219d03,0x85ba14293d038539,0x3d0368514293d037,0x7514249e03751429,0x42037c8514202a7c,0x851420359e75d0d1,0x69e0375b9142037c,0x73a142037c685142,0x20389e751420379e,0xc7851420097c7514,169091127]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 801 [0xe71f65191196e71f,0x96081f69e3f1990d,0x97c081f68d3f1911,0x20193181f8906193,0xf8e3f06ee3f01910,0x2420c019281f0181,0x20cd9020c42020c4,0x5020cfe3f04ea4d9,0x4346d94b80d9084b,0x81f8065654346565,0x1c43cb61c4346f94,0x579561c6e31f1c0,0xc805593057959059,0x35910203041d859e,0x4b05581f79515930,0x40215910590504b0,0xf3f031915973130,0x96a9579343479674,0x54242626d9181209,0x9341f3f2681f4394,0x363f3f342f3f3406,0x323f3f7934032791,0x2342c7032c232290,0x2894346289309230,0x7954324d948314a9,0x3481891549940487,0xf891994041795120,0x575313d71f3d94f3,0x1c34895103475053,0x4343593135346489,0x514a59315781f995,0x81f591994034781f,0x13c1549945324347,0x1f53915611956158,0x55a5881f5f3f188,0xa5a0ba81f136f3f1,0x501010507a67f3f7,0x8f3f07a5a0ba81f2,0xb4af3fb81f399f3f,0x6970b5a539cc390,0x3fbf3f0390b30397,0xadf3f02930889cf,0x3f0328f3f03040a0,0x13902bf3f01524ef,0x390521ff3f01790,97377080694896914,0x2450402c81fcf3f,0x7a202004fd81f00a,0x1090269069050230,0x158ec127125281ec,0x104f015717951213,0x4f5942e81f1204f,0xa09859e0d2101421,0x7a242e0d10928090,0x204f093092097209,0xf81f304f1f81f092,0x822d04143120464,0x2020a07404f0091f,0x20b504f70a090403,0x905730943270423,0x932912120941057,0x31398604f1213212,0xba09309139404fba,0xc1f7273137139a1d,0xf3c0912121212133,0x1272121271212191,0x59424242291f242,0x499391f894dc3194,0x62424574391f4590,0x42491f89dc242424,0x27a21252392d9282,0x8704f6a092709769,0x4f1baf3f396a39,0x97f939504f6a36a8,0xf890930939eb6a70,0x7309bf3f043591]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 52 [0x99e037142037c768,0xe7514200b7c75142,0x201964d7514203a9,0xe75142019f5d7514,0x19c9e75142019b9,0x751420194ad75142,0x8b01975142019d9e,0x9751494201975142,0x42019ca751420197,0x98975ba142019751,0x5142d90197514201,0x194c73a51420197,0x1975142019775142,0x142019a975aa1420,0x20197514c9201975,0x751420198a77b514,0x142019751420195b,0xe1d85142019670a5,0x4928b03852914203,0x7b529128b0385291,0x3d03756a1428b038,0x91494d903851494d,0xa985291494037852,0x9c92038529149203,0x851e9e4203752914,0x42038529194d4203,0x5293c4203756a149,0x14203751f9e42037,0x5291994203806d29,0x3ca7982919942037,0x914d903798529120,0x8a85291403779852,0x4203798529120379,0x752923d4203756a1,21811094019]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 1136 [0xf079975990919727,0x5264121299709cf3,0xf94df3f134818912,0x712521214141c893,0xf8da818b980af912,0x4f40df90a80a804,0x8b04f40d080a04f9,0xac04f8da818b980a,0x8db8e04fd04fa0d0,94568488531390543,0x1f91214f8da1114f,0x14f314ff90932d29,0x8b90a514f8da8b94,0xff98b9a0d29a0d29,0xa80a818b9714f614,0xff909009814f0f9d,0xa80a818b9a14f914,0x8db8db29db290a80,0x2d01291810a1cbda,0x14f1da1b91860f03,0xd42dd14f10c14fb,0xb940dd04fdb904f4,0xdb814fb91b90ab98,0x9a1c14fb942da91f,0x24fb9f14fe14fdb1,0x9da224fb915124f0,0x829c91fb91db19ab,0xb95b90324f1b919c,0x624f524fb9424fda,0x1f29b9e04fa04fcb,0x4f0724fb99c029c9,0xa10a24fb9924f82,0x24f1da1b91b60f81,0x9140ddb40db60fb,0x1db724f1b60f09db,0xa133d181295c24f,0x1510515150db00a1,0x1da15843d1dad24f,0x5150843d01cbe24f,0x90a08290a298cb10,0xda50d0db290940d2,0x1050109b90b90910,0x14f40d0b53d05010,0x3d09da034f0824fe,0x2da0d32d0db0b0d5,0xada8da0a1f00a1f3,0xbda034f0a0db0d0,0x1134fdaa0d032dda,0xda1da5234fdab9da,0xda50dda0f0d8da0a,0x1da434f1da334fb9,0x2d40dcbda5da534f,0x4fda040df0dda293,0x4fd4d80da2902963,0x8934f834f0a00a73,0xb34f0910da0ba34f,0x1d34f09b90c34fb9,0x53d050101050e34f,0x9a0d090db00b50d,0x4fa0d0b0db069069,0x634fda53d0924ff1,0x4f144f044ff34f09,0xc0d181b90a0d0524,0xb95081a1f00a10a1,0x151b910444f344f1,0x44f15802d1da544f,0x2d05844f1da744f6,0xf15032d0102d1080,0x1f020d944f105024,0xda01810a1f04f3a,0x124fb44fa44f120d,0x1da1b91f34f134f0,0xb91b940ddb40da2d,0xd14fb9a2d0ab98da,0xd44fb9c44fdb140d,0x1f1b9509b9da944f,0xf44fe44f190d814a,0xb915254f154f054f,0xa14a1fdbb04f4a1f,0x1044fdaa24f190dd,0x4fb951d8b90ab9da,0xd051d1501454f35,0xb951d0da0b90b90a,0x10db050dab90c24f,0xd150a10a133d18da,0x4f554f144fda1533,0x754f158ec81da165,0xda015108ec05854f,0xf51244f234f05150,0x6a1f413041bb46a1,0xb04045f1f07b14f0,0xf2292b9c14f0b90b,0xb9d14f0b902a0954,0x860f474a54f20202,0x1f14370703013010,0xa19a19219b54f27a,0x9097e14f098a1f12,0x920902a20920928,0xf092a109c54faa1f,0x97f14f09aa1fd54,0xae4d090094909289,0xb9024f0b90b90092,0x9190b9039019019a,0x4902b9124f0b90b,0xf54fb90e4d2a1901,0x942db903064f02a0,0x64f192a192119b91,0xb9224f0b912a19a1,0x12a1909049020250,0xa1fea1f03264f02a,0x63d02a272a1042df,0x2a19019505064f2a,0x2a5b264f2a19364f,0xb2d73db9324f1b91,0x9cb91b91b90121b9,0x4f02b909c29c4b1f,0xf83db9564f030346,0xd20283d7b1fb9424,0x24f0b95b2b95b383,0xb909b90ca00db95,0x764f030ca464ff4d,0xdb9624fcab9ca303,0x93ca20864fb9ca00,0x54f23ca964f0f4db,0x724f0b902864f019,0x4f0bb1f0210292b9,0xbb09302292890782,0xbb10a64fcb1f05b,0x907924f0cb1fb64f,0xd2af54f0109c9028,0xb9a24f0b9f4d0105,0x93d64f02a1904902,0xf03e64f0302a0457,0x109c0764f795b464,0x4f01019063d03020,0x2d20401f9252d2d6,0x1209409121216125,322]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 57 [0xa5b852914a4d2038,0x14203ca85291203c,0x3752914202a756a,0x6a1420385ba14d3d,0x85d0d291420385ba,0xcdd897529b914203,0x56a1420389851403,0xd3d03851420333d7,0x142d3d03680a5142,0x903829142d903785,0x142d90383a29142d,0x83a2914c9203856a,0x1420373a29142036,0x7529116d20375a7d,0xd42037529132d203,0x851ae142037529a0,0x200978291420374c,0x8529142009752914,0x5920375291592037,0x752912f903785291,0x942037852912f903,0x78529e942037529e,0x2cc0378529423b03,0x3785142cc037514,0x1420378a82914c92,0x7680a29142037829,0x6a14203782914203,0x1d03852914209b75,0x14203b4d8529142f,0x385aa6a142038529,0xc4d20385ab291420,0x529142bb03852914,0x3a985294b142038,0xa14203a987b52912,0xd8529126d4203856,0x32ae752914203e0,0x756a14c920385142,0x236d0386a14c9203,0x2914203a3d852914,5]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 1073 [0x2602f07b24f00c1f,0x2410a54f4120215d,0x470202b9c24f0b94,0x12a704172012712a,0x133d181ba10ba809,0x1ba02a01c1f11c1f,0x64f1ba12a191d1ba,0x1051502a0129513f,0xd050a07f64f02c1f,0x9074f0160d090560,0xd0f07d24f02902c2,0x12a60d0102c02a06,0xad0f07e24f04c1f0,0x150401601b901069,0xd505791561501615,0xf010579601301060,0x5a0b274f174f5c1,0xc1f2501010301721,0x1971909b54f5a0b5,0xf029088925d374f0,0x2a152050a00a574,0x90101674f012374f,0x601579102130157,0x3d0cb29205b0125d,0x2920922923f0f075,0x22928b089034f0cb,0x50d050d702774f0,0x1f09020302a50d09,0x404046c1f134f06c,0x7c1f0404874f040,0xc1f059047c1f234f,0xd9c1f06974f03048,0xab0d0bbb0dac1fb0,0x74f5b304bb4bb042,0x34f93db9974f5b48,0x93d20293dcc1fb93,0x34f1723f5b2b95b3,0x21413a1601f723f4,0x823f5b1a74f5b2a1,0x413a1801f5b534f1,0xf0315b1b74f5b121,0xd202f0d0d1f2fc1,0xf05b25b24242040f,0x292b74f0a74f2774,0x22928b089634f0cb,0x74fbbebf906ad4d0,0xa3f74fe74f0d74fc,0xf0184f6aeb084f06,0xaeb384f07934f284,0x9bb802a06a809bb6,0x4fa34f6a8f90f980,0xbb6aeb02a0584f48,0x2a6a30d0a64fc54f,0x684f0f90936a1b09,0x4f2d1f02d1f6a02a,0x4f0109062d207bc7,0x1f984f07b3884f78,0x7b02a3d07b34f02d,0x2db9c34f7bb909bb,0x4f02b92a7b2027b6,0x4fb3d0b3d7b02aa8,0x10b909023d409bd7,0xb3dc84f09b3b84f0,0x9490472d07d34f0,0xb23db3de34f1b3d0,0x3d13d84f12a11919,0xca9010de74fc3d0c,0xd03030501784fbb6,0xc3d02a00949020c3,0xf1612a110d6cc3d1,0x69f74f80143fe84,0x4f884fbb105d1f69,0xd09bb69143f069b8,0x4fbb0b084f35d035,0x7934f035d0c84f98,0xf35d09009bb0b8b0,0x10910300ba34ff84,0xbb0b20305d1f10bb,0xf094f090b64fd54f,0xbbb90394f294f194,0x7f34f07d1f094f0,0xd009e4dbb0c9023c,0x92ab9094594f0945,0x7044f098d1f194f0,0x9bb09490928b09,0x44f09d1f294f02a5,0x905090096909d1f1,0x44f0ad1f394f0600,0x70a0900969c2d072,0x84f09060d405684f,0x7200b5e84fd84fa,0xd1b90905a02a70b,0xf18c10312128cb9c,0x5cb9344f0b913694,84319489495212473,0x23bb9444f0b90213,0xa07694f0cd1f010,0xa010913010560d05,0x4f0b905b794f041f,0x41fa09b90aab954,0xf644f0dd1f03794f,0x2a1212a19019add1,0xbed1f744f0ed1f01,0xf05b0030f0120126,0x40ea402039021894,0xa55d07844f0fd1f0,0xb90411a0409140e,0x994f09013db9944f,0x11a01301060d4574,0xe1f014d90105710,0x490a71f0e1fa44f0,0xb902a119012a1901,0x1fb9a94f01250128,0x22921e1fb44f01e,0x20d891320d890203,0x3763d20d1020d473,0x4f120d120d2e1f14,0xb9b94f151303006,0x2a21202292b9c44f,0x122a2109b92b9090,0x92b9d44f09b9092,598162]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 60 [0xda203856ad142037,0x852914da03752914,0xd03752914280d03,0x5292c42037529148,0x2038a753ae142037,0x52914d4d20386a14,0x2037529142b3d038,0x144ae203752900d4,0xb756a142035b85,0x914246d038529142,0x3752914203c3d852,0x146c20380a6a1420,0x685291429a038529,0xa142036756a14203,0x3856a1427ad0386,0x20385d85c7d6a142,0x6a142038ad856a14,0x3856a149ad20385,0x203d7d85b7d6a142,0x6a14203aad856a14,0xe3d38514203e4d75,0x420e3d3680a51420,0x3851421a0e7d3851,0x3bad8514f7d21a0,0x421a0308d851421a,0x3851421a0cad3851,0x3ead851dad421a0,0x421a03fad851421a,0x3851428b1a03851,0x21a037985149421a,0x3851421a03ca8514,0x1a038985ba1421a0,0x75142d91a0385142,0x21a03783a1421a03,0xa0381421a0377514,0x421a03a985aa1421,0x5b8514c921a03851,0xd142038851421a03,0x885142038e1d85b6,0x28b0388514928b03,0x88514205ae377b51,21820135683]
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 1140 [0xa22a12a2d3e1f2b9,0x65d5b1994fb92a22,0x1017c75d65de44f1,0x1191012a1191205d,0x4f165d2a1012a119,0x1905d17c75d65df4,0x54f085d5b15b12a1,0x10b92a12129285d0,0x54f185d0145d2a12,0x121413a1231f85d1,0xf1e23f5b145d5b2a,0xf5b1b1d281f5b254,0x90d6e1f0315b1594,0xd17c5b12a12190d1,0x4f175b190d7e1fa2,0x54f0b91c94f2a7d6,0xb942420420202b93,0x1202b9292b9454f0,0x41b94141b9420302,0x47421404234b94b9,0x4370407151d40470,0x3d1811c102a01c80,0xf11c11c5b8b18913,0xb02a02925b12a574,0x1212c8b089554f0c,0x1698e1f0101052a,0x1f654f08e1f02013,0x1519e1f010bb698e,0x4f0ae1f512a03015,0x120105941dae1f75,0xf0cb08b90292012a,0x1b92dc641f079854,0x5701050030f0120,0x515b5105751060d5,0xd751606015be1f51,0xf070b0309050d050,0x94f0b0d079092d94,0x2a02a0e94f302ad,0x79b0d0463d045792,0xf0192f94f020f0d0,0x60d4050a4f70ac94,0x5060d02a4f1a4f70,0xf092a70b0750d020,0x51d0301020d47f94,0x20a2da31f713a4f7,0x963d3a4f0902a723,0x4f2a4717571b94f0,0x471713715a4f014a,0xf710919e94f7090d,0x460d0704570916a4,0x86a4f0937051d071,0x7a4f2105a0b87d4d,73478994310165209,0xa0b706975a0b2503,0xa4f9a4f019719095,0xa00aba4f080889a,0x56c04929a4f03a95,0x1790a9ca4f020520,0xda4f0a92030ee1f0,0xaa4f0605a9579a92,0x4f0a90b0903a9705,0xea4f0b0d790092ea,0x9049fa4f05930203,0x2a90b4f70a0503a5,0x53b4f2b4f1b4f090,0x94b4f03a9750d0,0x5b4ffe1f0304579,0xf0d79503a06b4f7,0x477b4f05924b4f02,0x8b4f40451d09030,0x9009438b4f723a97,0x1a99b4f70a095975,0x930a9720d050470,0x709049037470ab4f,0x40ab4f0945975974,0xa090430430304709,0x942d1f1f04bb4f03,0x5949190fe1f19104,0x50cb4f49709a3419,0xdb4f03045799a490,0xb4f793a049eb4f03,0xc4f0701910309cf,0x4494709492042747,0x8050822d09400937,0x95a03a90a071c4f0,0x3a2c4f0903a04920,0x9095d0303a01a979,0x9206a93c4f793a0,0x9204950d3050d705,0xb0d3f1f070b0900,0x3af0d3a40594202,0x50459043a0b04049,0x90200b4c4f70a73a,0xb753b4f6c4f5c4f0,0x4f1f093a095a0490,0xf8c4f73a200b7c4f,0x1f5bc4fac4f059c4,0x27b4ffa4f0200b4f,0xb4f4906030197190,0x1f08d909070c4f0c,0x50a07cc4f08051a,0xc4f0903a03040103,0x3a0902043a0473ad,0x470904d905ec4f7,0x51d709043743020d,0x2907043047404704,0xa90a298290302c90,0x8c94c94291291c90,0x5f1f41452bc940a4,0x25f1fbb4f0a94c90,0x29492c902914c940,0xf1f4929fc4f20202,0xc924026f1f42c906,0x1f819d919490d4f4,0x2d7f1f9aa99a19a9,0xd1d4f1949198a194,0x99a1fa9499a1942,0x929a1f492198f1f2,0x49a5d24924920]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 76 [0x38a985149403878,0x5149c92038851492,0x20388514203844d8,0x14942038695194d4,0x2038851420395d75,0x8753c42038753c14,0x9942038806d14203,0xca79819942038751,0x14d9038798512038,0x798a851403877985,0x5142038799512038,0xae7514203879690a,0x3d14203885142036,0x388523d42038752,0xa12038ca8514a4d2,0x38512038ca5b85a,0x4202a885ba1421bd,0x898514202a875ba1,0x42038a985ba42038,0x3885ba42038685ba,0x2038c1d85d0d1420,0x85142032bd898514,0x20388995142038ec,0x914203889929d514,0x88995b914203885b,0x203878993a514203,0x880a542038898514,0xd9038785ddd14203,0x993a142d90388142,0xd903895142d9038a,0x142d903869514c92,0x2038851427ae0375,0x3a142038683a14c9,0x33bd75142038e2d8,0x75116d2038751420,0x14203885132d2038,0xc85a0d4203875a0d,0x203f2d7814203874,0x878514203f2d7514,0x5142009875142009,0x9203875159203878,0x387512f903878515,0xe914203879512f90,0x203885e942038785,0x785e94203875e914,0x20387a995423b038,0x78514c9203879514,0x203878a814c92038,0x87690a1420387814,90638822606455299]
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 1587 [0x493ac93d4f023f49,0x97a79f1fc909ba1f,0xa1fcb4f79f1f4924,0x5d49b5dc9092092b,0x1f7d4f2b2292d5dc,0xabf1f03028a030bf,0xf48a5b5da5dc9109,0x2492b3cf1f030ca1,0x5d49120202ca1f49,0x92b9d4f8d4f492bc,0xad4f413b9a80a124,0x99a030a930a9d99a,0x8a030da1f491c90a,0xa1f492190a949505,0x9158a4902025252d,0xa93513592122b144,0x29653f829df1fd5d,0x3a9bd4f2928a29c8,0x92292caeb4fa9329,0x9cd4f8a9cef1f29a,0xa929dd4f8ac92c92,0x90302a929029a929,0x12918a1290516b12,0xa2b2d2b1f1429129,0xd73db2d2b1fb2d28,0xac92c929ed4f8ab2,0xd102f129129fd4f8,0x3d102f3a28a24983,0x598a3a2923a7b1f8,0x4f0ca3ca8a030d3d,0xd3dfb4f0ca3ca2eb,0x92449ca000dca00d,0xd498a498ac92c924,0xd2e4f1e4f29152e5,0x4fca3ca8a2c9cad3,0xdca00dd3d00d3e,0x8a29c92c924e4f8a,0x4f26e4f5e4f29e5d,0x9ed4f292cd4f29fc,0xa20229492294e4f4,0xc920229030229423,0x97e4f29c93ac9492,0xd02c90db1f2c92bc,0x2db1f0c4f0f5d3f5,0xf8a16d06d49c9020,0xd4fa98a026d498d4,0xd498afd4f18a18ad,0x2eb1f49230eb1fe5,0xe4f45145a9049020,0xd3d29302fbe4f121,0x2042159c9206dca2,0xd2e4f595a95a902b,0x3ce4f22b2d928216,0xf143b2402f3b13b2,0x52dfb1f030420fb1,0x2d14de4f143b1202,0xf252d2fb1f52d425,0xd402602f42420602,0xa9d93b12c9241215,0xf13b120a93b03042,0x2f492420d4f4ee4,0xe4f29402802f4208,0x15294952495902ff,0x1803fe4f29c90849,0xa84936d1c9baa90a,0xf84981c9891d849b,0x36d8c9baa1dba1c4,0xf4f8c94911f4f849,0xd294922949152292,0x8a129a9822914936,0xfa981c92a953f4f1,0xa12a98a941c901f4,0x92f4fa983a90a953,0x2492c1329029414,0x3c1f292c4f029492,0x10a16c6912912149,0x291fb12b18ac9a98,0x9a9690369c9a9769,0x302294f4fbc15296,0x229b02f291252290,0x9120229030229691,0x4f4f490303691bc2,0xc02f7691512a9601,0x95d069669131030,0xc02f693c4f069669,0xf4f2124924249069,0x4f15122b6f4f18a5,0x306924b14969fb7f,0x3d5a9024b5949030,0x49158a9490351284,0x28f4f49815490fb1,0x9492a92902914921,0x93a49149a90a2982,0x292292292490294,0x9292492022949249,0x8a0324924929f4f4,0xc9498a43030a5d51,0x5103596910449249,0x90859d95980b0d69,0xb0dd02f594c9479d,0xaa90c93a4c942030,0x2f43f02f030e02f3,0x9420af4f4c9402e0,0xf59434030012f895,0x63f5969490404012,0x24921a9180a1459b,0xa959a930a989591,0x29d929d9298294c9,0xf0d3a23a4242f0d8,0x292f0d112f294229,0x3d212f3aa9bf4f3a,0x93d212f3a28a2499,0xf598a3a2923acc1f,0xc1f3a22b24921dc1,0x4f3a2923a601f12d,0x592a929029592bcf,0xc1f59129591dc129,0x2ec1f3a2a922921e,0xdf4f3a2923a801f1,0x2bf4f299f4f493a1,0x922949df4f29cf4f,0xef4fe3d49e3d6922,0x69a9005fff4fc90b,0x105f492c90be3d49,0x3d205f49c949c902,0xc1a9c91a90b490be,0xc0be3d2a90b69496,0x949a949a969c90b6,0x9ef4f6a49a94969c,0x405f305fc96afb84,0x5f76a298605f505f,0x7c4f06a494bc9070,0xeb0905f805feb6a,0x96a8a05f49c949c9,0xf84981b8c9830d84,0xf3d4fc96aeb6a4c4,0x8c949b05f84987e4,0x9d2d7b49ff4f7b49,0x492bc97b305fd2d4,0x2e05fc1dd05fc05f,0x8c4f07b492c90d2d,0x49c949c907b09d2d,0xb28a2497bd2df05f,0xb62dd2d5c4f7b497,0x1d8a4924927b62d7,0xd49005fa9015f49c,0x405f72d4972d9bd0,0xd49115f1498ac99b,0x94c9072d49215fd0,0x9040472d9c4f09b4,0x9b2b172d315f494c,0x6c4f9b49b419a949,0x1d0d2b9b23d9b72d,0x5ffb69a9014d0d49,0x9034b69491c05f50,0xfb6949a9492415f4,0xd05fc96c605ffb49,0xd4904b04969115f,0xc949c902fbac4f01,0x95da930fb515f49,0x1691690a910dfb03,0x910d169149169169,0x6cfb3b4f615f10d4,0xfc949149169c910d,0x363f8496914917f4,0x5fc9fb694969849,0xf0694b36929215fe,0xc969069363f69bc4,0x5f492491715fc949,0x18a802d5a9001d81,0xfaaa90401db5d035,0xaa18a18a1b05fca1,0xac93a915f4903030,0xd3812f030712fc98,0x1dc90202712f201,0x2f49a15f01dc5dc9,0x5f01d46d49b15f91,0xa12f498ac9e15fd1,0x2092a12f201dc909,0x89692954901dc909,0xfc4969434030b12f,0x406d496949b12f69,0xa95904515496901d,0x93a03051015f8ec5,0x920811f69f15f526,0x12f69205f4901d25,0xf315ff05f59a05fc,0x737030c12f769415,0x3f16dd5d69c12f69,182]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 57 [0xf1d0388514209b87,0x85142038b4d85142,0x2038685aa120388a,0x885ab14203885aa4,0x2bb0388514c4d203,0xa9854b1420388514,0x8ae420377b512038,0xd85126d42038851,0xb14203885142038e,0x38851429ae0375e,0x42038a3d8514236d,0xbd7514203813d851,0x14da203885142034,0xd0388514da03875,0x851480d038751428,0xc42038752c142038,0x388514203aae752,0x42b3d0388514d4d2,0x387500d142038851,0x420385b69500d420,0xd0388514200b8751,0x142038c3d8514246,0x3885142035bd685,0x51429a03885146c2,0x20385156d428b038,0x19942037f0d53c14,0x79851bae42037f0d,0x37928d85156d4203,0x66d1420389851420,0x42037566d1420375,0xf0d514209b75cae1,0x2bb0385dae142037,0x5eae142037f0d514,0x142037514203fae7,0x68514039d37750be,0x49420385142039d3,0x51d14203798551d1,0x551d142d90385]
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 1080 [0xccc4f8388a2c98c8,0xc92c9282128c56d8,0x2c92c9229025f88a,0xc942928a05c29030,0x25249282425125f2,0x2490d12fd93b493b,0x492c903bd12f3b49,0x2151225fc911a1f1,0xa9594a930a9d959,0x2a984591c91125f2,0xfa981df1f3a953a1,0x9b63f491df1f0025,0xa8a030e12f7aa415,0xaadc4f0a93a9043a,0x4f8a0871f0aae12f,0x2592598ac92492ee,0x2190a9490f12f1aa,0x499af12f4943199a,0x3929229499ac9491,0x25229030239292c9,0x23a298a25206bf3d,0xb2815f29425f325f,0x4ea4030022f7ea42,0x22feaec4f0a94202,0x42ea3f4f7d4f4ea0,0x22f421414542b449,0x9c9413d122f42301,0xf32b3d71f89525f5,0x190a949505c90222,0x91020a71f222f492,0x82625f2924915c94,0x725f293a2f3d2529,0x2290302298a2425,0x930a989aa49915f2,0xa10a18181aa0304a,0x49121aa19d4f0a90,0xa1aa1591a15faf4f,0x28a2492a2d322f2a,0x924922909490923a,0x4924929249202294,0x9212c98a24928492,0x27a2522f209422f4,0xf242492092422f49,0x9113d180a1249525,0xa959a930a9759124,0x4925990d622f4c90,0xb90d622f3a42b2a9,0x592bb15f3a491592,0x497c192a9497c66d,0x7c66d4922bc919a9,0xb4915926dc92b491,0x66d492bc94915c92,0x42b3937c19a9497c,0x6d2b3a75d7c66d3a,0x293a225f2b491592,0x4920229492492492,0x46d492924923a292,0x1f3a22b249215e1f,0xd3a2923a231f125e,0x94a930a989592b46,0x1591b1d1b1d922f5,0x922f591d15f59159,0x81fb1d922f3a4b1d,0xe15f3a491592b3a2,0x8a43424d9484592b,0x48a4eaa9ea42c924,0xf42420a22f4c9a92,0xc922941242402a22,0xa4242928a4022942,0xea1ea42a930a9d9e,0x12c91218a4140a18,0x921a9eaa9ea41449,0x48a4842c92424a9c,0x91c8ea4045904241,0x3a1c83a483ba4f84,0x148498f4f8129491,0xc29492492492293a,0x6c694929492c2492,0x269fb1c96980a849,0x4ca4fc969490b22f,0xa41c9069b22f6949,0x8159159154815983,0xf4510a954a930147,0x59490c22f7959f15,0xee1f594976dda4f0,0x1076d41dc22f59c9,0x924962922959c949,0x202086d522959262,0x259295593a22b28a,0x3d8935c434342949,0x130825f32936b307,0xc89a25f925f3ca89,0x293458900d313539,0x9c925f8966b3b25f,0x603458939c891503,0x62d22f3ca0a25f89,0xe2dd22f62652d22f,0x5631d25f31c25f56,0x6d8963956d918139,0x353871f898c3ab35,0x3e947932932f9892,0x32f25f3232e25f32,0x4e94e22f46b33932,0x158143d145434245,0x5129563956153956,0x5040d91d9035f181,0x706946461460d15a,0x5794041135f01794,0x9af22f04660f0604,0xf4112d19a4012d13,0x35f0450130104032,0xd40401036b032f2,0x432c029012d0a05,151072066]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 56 [0x20367551d1420378,0x14942092d38551d4,0xd385142092d37985,0x92d3785142d9092,0xa8542092d3675142,0x1be375b6d142035,0x51492035aa985142,0x2be75142035a44d8,0x3c142035a8514203,0x35a7519942035a85,0x4d9035a798199420,0xbe7514035a779851,0xd142035a85142033,0xa814a4d2035a7523,0x4be375aa12035ac,0x98514202a5a75142,0x3edd7514203edd8,0x85142035aec85142,0x95a75b9142035a,0xa751592035a75142,0x142035a8512f9035,0x6814c92035a785e9,0x4205be37142035a7,0x35a8514209b5a751,0x142035a85142f1d0,0x5a85142036be75ab,0x35ae0d85142bb03,0x85eb142035a85142,0xa035a8142035a5b6,0x385142038d651429,0x1420375b6d139420,0x3751428be03757be,0x4203e1d859be1420,0x80a14203e1d75139,0x3e1d67514203e1d6,0x5d65120355d61420,0xbe13942038512036,0x50c13928b0385a]
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 902 [0x469335f132f0132f,0xf050811f01435f09,0x396d09040b69132,0x2f96d45179545141,0x90bc419434243423,0x5f032949a0bc49a1,0x429735f040404363,0x20bc42942904203,0x835f04800a009409,0x9040404935f0943,0x7053a070904f3d03,0x35014340404332f5,0x400a07a35f0f95c4,0xf899a19484d9435c,0xab04ab6454146432,0x7e909a404e94040,0x9a632f501040104,0x32f096632fd90904,0x14549c4d94803606,0xc47906b4799c4ab4,75875315801407529,0xf906b73d04010105,0x370906b73db2d070,0x6ab6037202ab7a7,0xab7acaab23ca732f,0xa732f735f235fca2,0x4096ab06abca00dc,0x3406307019737640,0x30707a7374b35f76,0x973b241252d9287,0xf93b423b24040427,0x5d46423b452d0270,0x9893215d2832f21,0x80d94303b2040402,0xc35fba4045465464,0xbaa1dba1093ba68,0x795096ba6ba09309,0x945454d948027902,0x2425752420904547,0x72e2d09672070270,0xf780947ab76e2d69,0xf6a1b736a686a932,0xeb70f9766aeb8335,0xab6a32f09b35f66a,0x32f62d935f435f7b,0xb0d35f6ab67b62da,0x679b4149b0643c49,0xb32ffb049b470d0d,0x40691691010d096,0x96c10d6970f9696c,0x37ab3ab04040906,0xc050960470197373,0xf0940ec7fc09027f,0x9409796d09067d35,0x404523458930480d,0x6d8cab238cf98980,0x890390fab89308c5,0x19302327909038c,0xafa7379302535c79,0x9480ab3534aa723a,0x4c32f704543424d,0x7901942425042794,0x43009e35f046b26b,0x194389ca0628950,0x8943aa1438963089,0x411d3aa400af35f,0x9074740947109272,0x2ab2dc7902504027,0x5f38c0d39f920504,0x39a35f3f98183904,0x40135c8b29829138,0x43d9382937929740,0x5134fa3393532290,0x8139413535383131,0x401fa64741394d91,0x4134134301434740,0x199474164743473,0x99f32f1991991541,0xfc4f954f2d939991,0x760d4fa54f2d9396,0x205c7010950fa35c,20303779]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 55 [0xb331d751428b00b7,0x7514203bbe751428,0xbe42037149420369,0x965149d903a9751c,0x149037a975149400,0x403767149c903765,0xa9854b1492037149,0x2036a98513949203,0x203751203ac65149,0x514203dbe75eb149,0xbe751427bd0344d8,0x1420344d8514203e,0xd85f3d1420375f3d,0x203fa85139420344,0x394203fdd8513949,0x368514203fdd751,0x9424a03691394942,0x85149203630d8514,0xd420375148d42036,0x53c14203fbe85148,0x2038a753c1203ca7,0x853c1394203853c1,0x14203853c142038c,0x576d14203753c76d,0x40d753c142030ce8,0x5142031ce7514203,0x38a65199420374d8,0x19971d4203819920,0x340d8543d1420375,0x3999420385199420,0x2037139994203751,0x19942038c70a1994,0x4203675199420368,0xd712ce9942037199,0x9203ca6199420374,0x3719971d4203719,1137809730]
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 962 [0x1313134313413134,0x2f61261265a21213,0x42f6192192196214,0x3bd9282192192621,0xe931961925a263b1,0xff63fe9a5d02242f,0x45f345f39245f145,0xf63f396645f545f4,0x6745f3963d4fc54f,0x5f342fe97a397a39,0x439342fe9cc3974,0x67a442f6a6de9b5d,0x7a67a3c5de4d333f,0xf7642fa45f76945f,0x542f6c45f997ab45,0xa6d99d5d09642f99,0x4e947d4f04e9742f,0x290fab6de93e921d,0xe99a942fd907e903,0xd9b6d04a03e90190,0x2f0190e929a0a42f,0x3fe45f890a6de9a4,0xd9055ff45f3cc643,0x8968d4ff54f433f6,0x9945f39d4f0b42f3,0x5687654a65889831,0x11921c42f0a154a6,0x1190a99aa9155f49,0x1192151818919030,0x2f716119d42f7a96,0x61319f42f155f0e4,0xe42f11a029a0e42f,0x55f2ad4f0f42f1a6,0x5355f1a650f42f52,0x2fd906109a87161a,0xa152f03011a09a05,0x31e99a199a1a5e99,0xac6d61a9a69ac6d1,0x9a69a69a199a1a69,0x6195192199a19c6d,0xf316191a69a19c6d,0x19a0619a19a76023,0x93159491d1d455f2,0x3555fe903a45f53a,0x190e94455fb6d79,0x591352f0b45fe979,0x4352f594a1916591,0x352f594ac45f6545,0x4a65915919219519,0x28a290296194a19,0x918a129016b12903,0x9ed4f12d9e912912,0xd4f1e9d9655fe91e,0x3011a06b29e91e9f,0x36b891a036b29160,0x9029026b29029130,0x30452f1013011a2,0x52f5755f2290291a,0x320320e91a030505,0x1031ae91a5855f1a,0x290891a090302910,0x312151d6d109290,0x301030d6d1a14a2,0x889814a99099014a,0x52f577954a203205,0xa737509990990356,0xf0ab3ab030372027,0x3f6d96d9a55f6955,0x5df4d633f955f363,0x2ca0c55f89b55f6e,0xf01a31a7a0303030,0x55f8903034a01b55,0x135353f3d3213d9d,0x507a732ca089d93,0x5f04ae94a030371a,0x360302ca03703c5,0xa030303101a61a7a,0x20301a030752f034,0xa61dca0261dca61d,0x5f1a61a032032061,0x10130314a01a7ae5,0x31e4f043d9f55f89,0xa35065f3ca300d32,0x61d3891a323ca894,0x504a7a732ca08913,0x31064a6030371a0,0xca0ca165f20852f3,0xa265f4a20320952f,0xa030852f31a504a7,0x64a2e4f0952f0304,0x9530350964a06060,0xa465f365f3ca00d8,0xcaab23caa52f789c,0xd665f565fca27a,0xa00dca7061d779ca,0x60955fab0765fabc,0x64f2765f32d9865f,0xfa65f3965f64e4f8,0xdca61d201a030b52,0x65f1a61d30ca0261,0x7ab65f1a03203209,0x65f34ae6d0b55f1a,0x3f3d9e65f89e6d0d,0xca300d3235e4f0d5,57919345223155]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 54 [0x38bd7199420340d7,0x394d903798199420,0x796514d903796851,0x1394037798514009,0x779680a140377975,0x9614037796751403,0xd1394203851da037,0xfa8581d142037581,0x2037968513920379,0xa13942037981394,0xb7975118d42037,0x75142331d7975142,0x37968c85142039bd,0x751420312d681420,0xa03796951420312d,0x515c203796851424,0x2038523d13942038,0xd142037523df4d14,0xce75142033ce75f4,0x420369ca75142034,0xca75aa139203ca81,0xd1203ca75ab1203,0x3750ed1394203850,0x39203ca850ed1420,0xb75142035ce750c1,0x1fc4203751fc203c,0x9751fc420369860d,0x51fc20371fc42036,0x69760d1fc203660d,0x1fc20369651fc203,0xc203670a51fc2037,0xb860d14203cb751f,0x369cb751420369c,0xb660d51203cb7142,0x20369cb760d1203c,1237866821201]
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 835 [0x3fca0ca075f20d6d,0x7a175f4a20320c5,0x304a030d6d31ae6d,0xa65f4a6e4f0c53f0,0x6d0c55f4a0990990,0x891a323ca275f89e,0x375f036275f361d3,0x5f0190372d52f089,0x6019732d52f08947,0x575fc13f39099389,0x5f875f775f39675f,0x39fa0f330da75f97,0x35f37e4fa64fc13f,0x5f0c75fb75f3639b,0x2f5d7fab75f763d7,0xd04893099097a037,0xf5d73e75f0399306,0x371c75f76307a734,0xf7085ff75f993067,0x993285f99e52f185,0x916d09e52f99f52f,0xf6062fa55f6655f3,0xa06b29626d05d833,0x485f030501a04d01,0x206b1a030262f106,0xe91a03050362f6b,0xd1ad75f375f31032,0xf585f031ae91a504,0x9309a1685f01a485,0x1d06b1a04d01a452,0x31785f06be55f792,0x1296b485f06a9529,0x5f891585f6b34529,0x4532389985f0388,0x885f89d93153be4f,0x3f55f8968013431c,0x9650138953432904,0x3235893899c065f8,0xa85f36b389d93531,0x85f0996a85f985f0,0x905979329345291b,0x504a145785f79105,0x55920462f0f75f79,0xf04a14a132025950,0x594a030462f5c85,0x99099475f0303059,0xf785f04a085fe75f,0x5fd1d20591591b85,0x5f165f59a95a95d8,0x10304d85f7910118,0xc0285f265f79555f,0x2f03120303b562f3,0x4f02662f20131266,0x5ffa65025e85f2de,0x1261281d916fa5f8,0x65616516581d9126,0x9272626262626261,0x38919270973b2621,0x403b0762fd90120,0x323ee4f02d9311d3,0x763b74394d9e9131,0x8713b2091093bfa2,0x3b576fa52fa26d92,0x21217133b73b3273,0x52962f612612615a,0x21951952962f2319,0x192e1d3535289524,0x195352e1d5193193,0x92e1d52621952192,0x58952e1d51921921,0x5355a58938895a53,0xe1d51931905a5e1d,0xd52193219055a525,0x25e1d5192195a5e1,0x5b62f35d9095f895,0xa203205889835353,0x9035c62f58979534,0xd45214d5354a9909,0x2190927321945214,0x1909275172172726,0x75282d2621952192,0x14d45282d5192192,0x5a514d45214d5e95,0x9721905272172105,0x55a582d55a582d21,0xa582d5282d219219,5778773]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 49 [0x203cb75ba1203cb7,0xcb7512037cb73a51,0x51203cb670a51203,0x4203760d14203697,0xd14203a9760daa1,0x6985142036915d86,0x36925d85104d4203,0x14214d0369851420,0x369751420369685,0x981420369773a142,0x369a985aa142036,0x7514c92036985142,0x420369714c920369,0x5b814203698a77b1,0x203695b751420369,0x69670a1420369714,0x142036915d714203,0x925d7104d4203697,0x4214d03697142036,0x3697ba142036971,0x71420369a97aa142,0x20322d751427a02a,0x2a75420322d6514,0xa140322d75ba147a,0x3ebd75140322d65b,0x3a1427a036851420,0x9751427a03e2d8,0x558d14203751427a,0xaf9037515927a037,0x85e91427a0385127,0x27a09b71427a0376,0x5142036ce7514]
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 947 [0xf13c195f18152951,0x59394e91395e9eb0,0x45295fe943c48790,0xf3c397af6d39241,0x1394692495f839eb,0x9027069796972539,0x5f1848e94595fe96,0x95fb0f4eb0f13c69,0x120e915813c1415e,0x5f295f0571579518,0x658890895985159,0x570d681938651934,0x795f8952619055a6,0x319488943435238b,0x257345194f62f194,0x1895f702aa72019,0x727019995f702aa7,0xa95f72709173895f,0xf770d71091925092,0x7c95f09271902b95,0xf091927597d95f02,0x95a0767597257c95,0x95f0919091951920,0x57670578090578e,0x926995a205979609,0x95a65625902172f7,0x7d8670d62f95f659,0xf2d27d17d9926960,0x969726995a626975,0x203d996902706977,0xf080926034a5f010,0xf6a5f0209203d5a5,0x90195736192627a5,0x17d9058a5f71961,0x2aa70199a5f09057,0x2090303701732310,0x5f192535192aa706,0x8370d3879aa720a9,0x19aa19253270aa19,0x196995f27095aa5f,0xa5f270d287097592,0xd62656372f37d259,0x927597557d195a47,0x959092372f6d95f1,0x271902719536a5f1,0x70d2192520627047,0x20e95f275ea5f282,0x56096580590270ea,0xd670dfa5f6809386,0x26193565d41f6570,0x9190206205472f65,0x72f5670605761979,0xa281970d19259954,0xf192aa75aa5f192a,0x270aa779aa7200b5,0x209190b5f2719aa0,0x1b5f270975970d28,0xb5f8270d21937d25,0xa203b5f275ea5f22,0x93b5f1927597270e,0x90921925192572f0,0x19557d195a47d195,0xf6095a65672f4b5f,0x7b5f6672f6b5f5b5,0x203d2995a995672f,0x3d9b5f28b5f04b5f,0x5f1925203dab5f20,0x19572195272f99bb,0x9ba8195272f51b5f,0x97b5f686195f3983,0x1d639571d63991d3,0x5271d63965653957,0x5f6ba686271d6392,0xf171d053952918cb,0x391571d61571dcb5,0x1571deb5f6db5f51,0x859d90d959805396,0x2f7925a392505592,0x90fb5f6396590277,0x95f990990424d795,0x9135957906fb5f02,0x5f0613904972f793,0x83930df986a801f9,0x686495f3983930d6,0x7969203930d3907d,0x879d97987906939,0x39650269269026d9,0xd921c5f639cc0c5f,0xd626f6d2392a72f2,0x19429b19b72f0217,0x619619cc19396d0d,0x3969c72ffb01927d,0x9062010101f2d061,0xf9909969791c5f01,0x5f38c0d239280595,0x92828ab5f5a5f279,0x38ce0f234a5f252d,3911525664]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 56 [0xa0385aa127a038a8,0xb1427a0385ab1427,0x377b5127a03a9854,0x1427a038517ce420,0x3d85142030cd75eb,0x2fbd03751427a031,0x38514da7a037514,0x48ce203752c1427a,0xb7500d1427a03851,0x42031ed751427a00,0x85ba14268d02a851,0x2ed75ba14202a78d,0x14202a897514202a,0x78d7514268d02a75,0x4202a9ce7514202a,0xce7514202aace751,0x202acce7514202ab,0xa7514202a2cd7514,0x4202aa97514db202,0x2a7514c9202a751,0x7514202a67513942,0x42039c8514203dce,0x5d0d14db20385ba1,0x1420385ba14bb037,0xd0d14203a985ba4b,0x3fa7514203ece75,0x75142033ed75ba12,0x14203675ba149a03,0xd0385142009d6d0d,0x235d03829d514235,0xb914ed420385b914,0xec85b9145ed20385,0x1420389951394203,0x140301d898550db9,0x75bcb912038985b9,0x389fb85bc120389,0x85120389fb75b912,0x398d8550db914203,96015392]
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 987 [0xd9013932c5f1903d,0x796a5f03e902d72f,0xf034a5f03aafa232,0xa401a0ea790327a5,0x1019038a5f04034e,0x5f0e92e72f720390,0xaa3289203c5f249a,0xf72f89035315353,0xe0f013aa70d07908,0x52d928203aa5f03c,0xc5f2709759265239,0x2082f70392879063,0x192182f337d061d9,0x9619519659121925,0x19282f62c5f19651,0x939196591219427c,0x19391947d6196cc1,0x5904b1d0382f8906,0x2019157d0614a050,0x904543952790ea24,0xa5f04031d92582fd,0x18095f3811c8021e,0x86108fa5f686695f,0x316513165682fd90,0xa4cba85616565681,0xaa1dbaf1dbaa1d80,0x1dba84ccbf1d84cb,0x298a98ac882f2988,0xbaac29ac29acba0a,0xa1dba6ba398ba22d,0xa122d6396ba62939,0x622d1cb6191df91b,0x3f9baf96391636d1,0xaf93f9ba3ba1baf9,0x4c4c5fba4cbaf1db,0x83891d8acf9baf1d,0xdbaf985c5ff9ac81,0x881dac6c5f8ac881,0x39f917c5f83139f9,0x3122d139f91ba131,0x394c18139f98c5f1,0x5ff9139139093091,0xc5f8314c0f1a1d9c,0x18386f918191df9a,0xc5ff903096f96868,0x81093106f9ba0bab,0x34d809386f981010,0x96808093096834d8,0x82fcc5f13139ba80,0x5f39139f91ba181a,0x39a9ba8ec5f031dc,0x390301f4f1390301,0x136c5f4c5fa90e91,0x86ba831313131313,0x2f1616fc5f813983,0x9ba816f91ba181b8,0x162f4f1615d0f16a,0x2093821321212123,0x54032035822d0139,0x358c82f07cc5f080,0x93273132c740d5f0,0xd82f12926b20d5f0,0xa0301212030dc5f1,0x2f1d5f1395a15a15,0xf4f055d07ec5f0e8,0x31a09e90ea040253,0x1d5f033c1f2c7040,0x318901390371a031,0x1815295131389131,0xe95e9b31f13cfc5f,0x13158d929d908e91,0x2509056568131656,0x65a15a61261292dc,0x792972916161615a,0x6839f961616f82f1,0x2f89279639681839,0x4924924025020209,0x2697279151512502,0x692026920acb0acb,0x5f2d5f2023269232,0x2192fd909131693d,0x7091313131091313,0x457091272673212,0xae2d69012702c737,0xd5f04d5f20260302,0x39016908cd0f0095,0x4d21027920232791,0x212039244d323924,0x91014054d2d5f791,0x3d5f164d1024d5f7,0x10e901264de91194,0xa2069e2d592f0119,0xd5f6d5f230306922,0xd5fad5f9d5f8d5f7,0x269dd5fcd5f3131b,0xfd5fed5f09069730,0xf0e5f090e2d06972,485]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 59 [0x420385b914db2038,0xb914203a985aab91,0x385b91420390d85,0x91420385b91488d2,0xb85bcb9120375bcb,0x1203fb75b914203f,0x85b9142033cd85b9,0xc920375b914c9203,0xb8b9142038a7b914,0x39420385b9142035,0x75e9b91420385b91,0x14203680ab914203,0xd897b914203675b9,0x1420368985140322,0x389751420098973a,0x512f903897515920,0x39c8981420376898,0x7514209b89751420,0x20389851403b4d89,0x514c4d038975ab14,0xa989854b14203898,0x1fce420377b51203,0x30de754cd1420375,0x7514da0389751420,0x12038975142031de,0x89751203fa89750c,0x42331d897514200b,0x89851403c3d89751,0x6c038975142033ed,0x3a98514202de6514,0x420301d8514a8d20,0x68513de4203754b1,0x4204de65142031ed,0x39c81420375d651,0xa1db2d90385142d9,0x90385142d909b75a,0x90390da9854b142d,0x500d142d9038512d,0x70d851449d2d9038,21803358467]
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 928 [0x2e5f096736119697,0xf0692f08d90131d9,85903927860556773,0x60269764e5f04036,72716270592791968,0x63131692173171d9,0x26971312098d981,0xe5f72064d1026d5f,0x5f367d5e5f092715,0x4d135a31098e5f7e,0x8d5f7d5f25f4f024,0x20232320320e5f7,0xae5f9e5f0933901a,0x8e5fbe5f7267d64d,0xf3f71215a0161269,0xd7119729d5f754d1,0xde5f709171ce5f67,0xd71fe5fee5f1954d,0xe9064d017144d67,0xd5fad5f46f4f054d,0x40190e91e5f054db,0xe91fa019019e9190,0xf09271044d271010,0x32310302aa037ce5,0xd5fa919792f72061,0x15a27e5f15a1190c,0x1197dd5fa92892f2,0x2714030271d98e5f,0xa87d77d706970940,0x992ffb06109fa71,0x3069020a9697f4f,0x6a969a9101316139,0x160a969016a92f01,0x5a0626972f5f9e5f,0x61314a7060457691,0x92f179697a916121,0x606010a96901060b,0x6158171d16ae5f1,0x5060150215295d5f,0x1c5f0990424d7961,0x908ed0f060679019,0x930df9cb6a06acbf,0x839683930d6cb63,0xc92f2d9209630d68,0xf13c10392c92f262,0x2f792619419b1d92,0x69fb5f79616119d9,0x10097901902090fc,0x1952e5f794157934,0xe5f231281d910580,0x261262139203013,0x5f7936031fa13279,0x1941e92f1093924e,0x9019161611929a26,0x5796013411a04ea7,0x2f92f70390910902,0x920092023f5f09e9,0xf5f20a2f23131328,0x962151813c162393,0x16121a2f3c261cc1,0xc19417c12a2f6119,0x139161192a2f639c,0x2023a2f243942426,0x92877d23239282d9,0xd1e91583c1093927,0x8189105157929587,0xf4f161cb618411c1,0x4a2f143d15616168,0x9016161616165615,0x9529816161a969a,0xf79a963912901529,0x68395039161395a2,0xf730920310575395,0x3ea07309133954f5,0xea4f5f0402034ea,0x3238903e90ea084c,0x105805903ce0f3aa,0x81316f9050515078,0xf26a2f6168181316,0x4343247399f4f774,0x9032c32293990470,0x296f0f232325f5f0,0x9342041a34732323,0x9135f5f09197193e,0x4d92702903022903,0x6303232293e93420,447670353315687]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 57 [0x903750c1392d9038,0x392d903fa850c12d,0x368512d903fa751,0x2d94a036913942d9,0xc7514d99a0368514,0x42035de73a142039,0x373a14db2036851,0x142036a9855cd142,0x3683aeb1420373a,0x4203634d83a1424a,0x683a142036ec83a1,0x3630d83a1429a03,0x3a145c203683a142,0x3e2d81b8d420367,0x132d2037651426de,0x3775a0d142037de8,0x146cd2037a0d1420,0x375aa1db2034c85,0x14209b4c757cd142,0xa94c85142038cd75,0x42038de75120390d,0x965142b0d009751,0x7512f90096515920,0x23b00975e9142009,0x8514203d00978514,0x92b78514200921d7,0x2d14200978514200,0x785142009720d85a,0x9767514200902d,0xd7514203d0097142,0x99de7514200921,0x75142009d8d75142,0x142009751420092b,0x7514200920d75a2d,0x9ade7514200902d,0x7514db2009751420,0xc9200975142009a9,0x9675139420097514,5325312]
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 1179 [0x32030303203202c7,0x3732323292320197,0xe90e90501e9502c7,0x19e9872974190190,0x1911942c19e94729,0x6106170673060e9,0x5976951030596912,0x5f70679096103590,0x4994994031d0106f,0x9484599488905999,0x240479059394394d,0x9949949a2f895943,0x3f4394aa2f39459,0x3047f5f21d321df,0x47f5f09904ba2f89,0x43890990ba2f4990,0x5940ca2f343af4f0,0x34030ca2f5948f5f,0x99f5f798b0596959,0x79404af5f794305,0xbf5f793430424d79,0x7906790992028f5f,0x424d79099259059,0x31d050cf5f99099,0x4994df5f79340479,0xf59304994da2f079,0x5905979594994da2,0xf060ea2f65999060,0xdcfa2fdc0dc99fa2,0xb2fef5f990505099,0xa197d290290ff5f0,0x59a9541549141590,0x2f64959103015989,0x297a6cf4fa74f21b,0x1dc1295923aa9290,0x9992298b26591290,0xf4f29b74f022b2f2,0x9484d9194299290d,0x29006f4314641942,0x3106f8939006fdc2,0x11d106f289206f04,0x13c0d339289411d3,0x4619484894328983,0xf41943b2f19421d3,0x22983131306f306,0x2891628903206f89,0x6f74d39e01feb6a1,0x4b396eb6a6506f40,0x3f6396396606f6a8,0x906f39806f706fa3,0xf396c06fb06fa06f,0x96396305fc74fa33,0x6fe06fc33fd06f63,0x216f116f016f39f0,0xfd74fc33f396316f,0xf416fe33f6396405,0x6f716f0616f39516,0x6171f8616f916f81,0xf505fe74f0e33f39,0x16ff906a0e33f605,0xf906a863963966aa,0x7d686396f74f8398,0x976aeb6a0a768390,0x416fe06f706ff1df,0x6ff1d6aeb6a76a78,0x2f6aac74c77970b1,0x6f806f81d6ad4d4b,0x6a81d74b29516ff0,0xd7eb6a76a03c16f0,0x80dd16fac81dac81,0x74df992d171fe16f,0x16f016f906f80df9,0x16f80d4b6a4b0296,0x126f026f80ded0ff,0x243f326f226f84d7,0xd805f184f070780d,0x426f84d780d84d80,0xf9406f034d7526f,0x8716f116fa06f09,0x9076a04b707a03f3,0x626f6a080d0111f0,0x9506f0fb090eb4b0,0xf097216fb06f090f,0xd3794d726f090905,0xfc06f779f974d794,0xf6a78916f816f316,0x3780d779eb4b7826,0x7797070443f926f7,0xb26f707d6a26f74c,0xf99c2d6c26f99a7d,0x6f7d16f79a7d8d06,0x7d997726f0526f42,0x93f96af999a05f0a,0x8f96a86af93f96af,0x5f145ff1d6af93f9,0x787f1d74c794c857,0x1b83830d8acf974c,0x1d6af98d26ff9ac8,0x26f8ac8675f245f8,0xf39839f9881dace,0xf981bf26f8381bfa,0x1b39f91b6a1b3839,0x6f731b8036f1bc2d,0xf236f8381b39f913,0xb397378098397336,0x83938ed0f86f9091,0x6f536ff968436f1b,0xf9111f236f892d63,0x884d8775f345f80d,0x6f880d84d80d736f,0x6a876b2f704c083,0x5f0445f4c04c08f9,0x81b038088b038787,0x38eb936ff9a03f87,0xa36f8381b83830d8,0x975f0545f7b2f0f9,0xc36f6ab36f809009,0x1b838c2d838ebf98,0x894d8443fd36f838,0x4d7294c2994d336f,0x645f4c74c774df97,0x6f98787987a75f29,0xd6f968681b7388b,0x781bf986a8398093,0x681b39e36f1b3973,0x1b81b39046ff36f8,0xb39f91b6a1b8146f,0x6f031b31b246f391,0x839781b39787834,0x1b391b745f390308,0xf1b38e26f798b2f0,0x1b31b3411f370736,0x6446f36b05f08b2f,0x986a87376831b383,0x8380546f8b75f68f,0xd78686646f81b739,0xa746ff908a03f094,0x61b731b06a7d6a06,0x6b36f836f8779878,0x9c75f68087376c2d,6855008]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 55 [0xd03751592b0d037,0x9142b0d038512f9b,0x8d8514286d03785e,0xb0d037685142037c,0x375e91592037142,0x159203767515923b,0x9203675139592037,0x375e912f9037515,0x12f9037675123bf9,0xf9036751392f9037,0x795e91423b038512,0x37685e91420324d,0xc8e94203767e9142,0x20324d8e9142037e,0x5e9139420385e914,0x4203675e93942037,0x681423b0369785e9,0x23b037671423b037,0x367514c923b0384,0x751bde420375423b,0x20379c8514037b2d,0x3781420379c7514,0x4db2037680a14db2,0xb037751420305d71,0x9854b1420378514b,0x376a980a142037a,0x378514037e0d7142,0xc92037681394c920,0xd0376eb142037714,0xd82c14203771480,0x3770d7513940377,0xa850c13920378514,0x2037fa751392037f,0x3769139420376851,0x149a0376851424a0,5]
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 1048 [0x7b39662d7b399b2f,0xa46f6396946f846f,0x9b39623d9b39ab2f,0x3bb2f63969b1b46f,0x6f69396696c10d69,0x6396396696c691c4,0xcf3d4b6984b0a4b8,0xf69b46f846fe0d5b,0x690bcb2f76929c46,0xd1d3f069369e0dbc,0x30269369e0d59e0,0x6fdb2f00a090697,0xb050101946f094b6,0x99d46f6906690904,0xa46f99fc6ec6e46f,0x2f996699903eb2f5,0x5f784f00c2f39fb,0x6f207b00c2fd05fc,0x2c1d1c2f63967bf4,0xfc1d397bc1d207b0,0xd056f6396e05f884,0x56f256f156f63917,0x6f99b7d456f717d3,0xa46f99d06fa3d655,0xb7d99a3d256f156f,0x201a64c2f99f05f0,0x6c1d7b02c1d7bc1d,0x4da4d6756f656f1a,0xd7b07b956f20a3da,0xd4a6a3da4d64a6b7,0xd64ad35f6015f0b7,0xb14115f1395c2fa4,0x4d0d396c2f63969,0x84fd0d69bd0d409b,0x27da56f6396215fb,0xd56f727dc56fb56f,0x56f996e56f997c2f,0x315f07c2f998c2fb,0x49bd0d4649c2f99,0xfa39f56ffa6d0d9b,0x161419b18c2f1616,0x69316161648c2f6,0xf2d09396992d0869,0xc2f69a905b4d0390,0x549f46fa969a16fa,0x266f49166f03249,0xf593f5b4d0609f2d,0xf99690fc415f0bc2,0x6f99bc2f466f7366,0xbc2f99593fb4d656,0x90609f2d099166f0,0x9266f092515f0702,0x2a91fba930ac2f9,0x1691016910ac2f03,0x69cc2f169169149,0x16cc2f0610313903,0xdc2f10d6910d6973,0x16766f666f096690,0x6593f61616110d16,0x2d06980ec2f06161,0x9060a56f056f99f,0xd090605099690696,0x56f156f990698092,0x9765996992db4d0b,0xfb4d99866f6fc2f6,0x3070aa996992d256,0x7093190910310aa0,0x97499656592d5765,0x69d9787d97873976,0xa394694694397097,0x5a409277a397a397,0x690e36f8395a3239,0x706976972539cc39,0xa66f966f03946902,0xf7c82f704347197a,0xa049947044a34f36,0x6f89939949947197,0x9779697459969004,0x2f89093996999706,0x999093966f4340d,0x999697599093275,0x505b66f4983fa66f,0x9983f207a397a394,0x7a397a394715f043,0xf1d2f39d66fc66f0,0xf23910cc39439246,0xa65a394815f021d2,0xd7f66fe66f07a395,0x97a041a34346f755,0x19097a343e93471,0xf0342d2f8903c66f,0x30e9343031909e66,0xc6976d66f0399019,0x1970509f66f099f,0x3446f89307a6d997,0x76f3915f02893cc,0x3602812f70171a04,0xf719019030999037,0x4a01973799032812,0x30376076f3603709,0xf3a15f04d2f33d2f,0x6d45d25d2f619945,0x713f996d2f63964,0x713fe15fd15f594f,0x5658030399176f0,0xa0376f276f096975,0x696546f865a35a65,0x6690270697697256,0x77d036987931f709,0x476f71a35666f053,0x9990e930276f7369,0x87b31f737fa576f0,0x766f069187d0e969,0x7ac7d376f0e96975,0xb31f3ce97a776fe9,0xe91e94694646f8e9,0x9e97069796974195,0xd31f767050c7de96,0x6910161a4d706987,0x5169c7d799767697,0x6fa950746fec5920,0x905971063a030595,0x96876f7067100935,96]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 54 [0x3697685149a0377,0x7681420376ec8142,0x2037634d81424a03,0x3768146c0376714,0xd8149a037671429a,0xc203768142037630,0x2d85196d42037145,0x3b2d680a514203b,0x5142039ccde85142,0x9c685142039cdde8,0x751203c2d6514203,0x203ede7514db200b,0x9b751fde42037514,0xa514209b75139420,0x9b67514209b8c70,0x8512f1d038a75142,0xd0368513942f1d03,0x75aa1da0365142f1,0x39420385142030ee,0xd75aa14200b75ab1,0xb1420375aa142331,0x36851ee1420370aa,0xab14203675ab1420,0x31b75ab142032ee8,0x37142031b651420,0x3942bb0387b512bb,0x8c80a5142bb03851,0x42bb03685142bb03,0xe854b1423ee03851,0x94203854b142034e,0x80a4b14203754b13,0x142036754b142036,0xa97516ed203a974b,0x4200ba9751203a3d,0x5142331da9751]
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 1019 [0xa26590231d6165a6,0x631d6095a65a3935,0x2f7095a062697620,0x6f997d2f5a26f747,0xc6975366f0c56f35,0xfc697576731d06f,0x92062d7d7203731d,0xc6908d2fd7d69700,0x6fb76fa76f59d7df,0xf690b26f8d2f49c7,0x66fd56f456f59d76,0x5f69370308d2f694,0x7c2d7625d0185fa4,0x6d09f76f0669e76f,0x5976097009069759,0x9999d2f69931d590,0x2a76f7920995905,0x60fc6979bf5f0992,0x5a0990086f990990,0x6f31d67659059720,0x186f0ad2fe46f0c2,0x6fe56f556f09286f,0x2f386f031d866f56,0x6f995905979970ad,0x7d090686f7586f48,0x37886f099fc6976e,0x97990994b76f7190,0x76f7197b45f99701,0x99909197997994c,0x90986f7997fc697,0x7d9787796972285f,0xa46926927069d908,0x2310507a6a86f7a5,0xf034889c86fb86f0,0x79d86f0839032b86,0x2966f01524a11f0,0x390579339010139,0x15c86f7960157912,0x19477a0473a66f0,0x34e86f7c82f72094,0x780940434719044a,0x5d90947510578105,0x196f096f1391f86f,0x485206f395f5f5d9,0x4d91841414d86f13,0x9199414889385132,0xa08203838c851358,0xc0d8983181ac0d81,0x38c356d32313d989,0x8c89838c8131296f,0x2031218c18891313,0x1f14a89308988981,0x30025f1030891f1,0x9339339319909901,0x290193193125f02d,0x302035c43531a5c,0x1913203125c79019,0xbd2f099601503790,0x9225f1813f398939,0x4889411dcc3911d3,0x1a4841a893045203,0x1091afa3aa714504,0xc34138b89c0d8903,0xa296f8958913131,0x3871f32313891313,0x2aa089511d535891,0xd34a03037aa1fa13,0xa914a13021314111,0x301030cd2f179aa7,0xa737314a606014a0,0x6f2c4d095323720f,0x37a6496f7a450539,0x32325f02c4d25010,0xe97a5ae35f02e25f,0xf796f696f07a596f,0x6f996f2c4de7d896,0xc96f99b96f7a5aa9,0x894f2c4de96fd96f,0x2ed2f3927a5a425f,0x239f6d2596fe9239,0x339020fa06b29e9,0x2030203901696f06,0x9f96f029308890fa,0x3e90a6f424c4d07,0x66f011a6f032796f,0x23390429033902e,0x96f03e9429032039,72375569449812120,0x601040457901912,0x41a747f66f01e7d,0x55d7091927407a03,0x34719041a342a6f7,0x9fa41a04719097a4,0x341e941893040410,0x7047ea141a047414,0xea741541413121d1,0xd14104ea0fd2f179,0x5d914121d16060b6,0xe927af6d397ae910,0x9525f02d9e9539d9,0x9304f96f1348891e,0x1894141e9410e2f8,0x893040a6f1311e2f,4484458876973]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 59 [0x35ee7514200b90d7,0x856bd14203751420,0xe0d6851394203e0d,0xeb142072d7514203,0x3ecd85142072d65,0xeb139420385eb142,0x203675eb39420375,0x38542037ed675eb4,0x14203750c139c920,0x1427ee0313d856ee,0xd751428ee0313d85,0xda039ee75142038e,0xd7514daaee037514,0x203acd8514da038e,0x2c142bee03852c14,0x3d038514203cee75,0x42b3d0368513942b,0x8500d142dee03851,0x42037500d1394203,0x500d420367500d39,0x35bfa85449d20367,0x3942035b68513920,0xb6851424a035b691,0x14203fa8515c2035,0x75b1d1203fa75b1d,0x20370d9b1d142036,0xe20370d95139eee4,0xc120370d751394fe,0xd851203fa70d750,0x429ed03851420367,0x3850c1203fa75139,0x30fe850c13929ed0,0xc12036750c13920,0x3850cab13920385,0xe203fa851394263d,0x9263d03fa851391f,0x754b139203fa8513,0x9429a038512036fa,0x6813946c20368513,0x20341d6139429a03,0xfe7514200b2fe714,1363280051]
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 914 [0x18913131c89831c8,0x2e2f89a963921518,0x2f12922989216119,0x5a030512725f123e,0xf0364529131a1e91,0x24e2f291a0533a6,0x2f08914a6f010fa3,0x60645890191324e,0x13d9890076f3794a,0x6f893f9315a6f3f9,0xdce3f3f989c0d6a,0xd318f35f3f9818c,0x93898a6f137a6f8c,0x913aa30a5a6f892a,0xaa104013aa8b8988,0x9143fa3aa37a6f89,0x7389138a6f891518,0x812713035fa1a0aa,0x24921590a1626d91,0x10301597597a9541,0xf701232cb7904159,0xf7d337d061d925e2,0x16119f7d61962151,0xa6f1911967e2f039,0x6193975d7c7e2f69,0x159194197c198e2f,0xd6196cc193919659,0x17c1f7d619391947,0x16119f7d639cc194,0x3aa930a989596139,0x901b1d1591591594,0xe2f89591176f5915,0x14a05905904b1d09,0x6281d91019157d06,0x4305434642902612,0x9960647943434790,0x6f0431d92ae2fd90,0x41a04be2fd9021aa,0x41a4847794ea103,0xf17941514141341a,0x54305749944a4ce2,0x1fa04734de2f579,0xa10a957375047404,0x450592054170ea7e,0x47121d10304741ea,0xa6f0ee2f3508d010,0x508d31a01a31013b,0x8d3531a3e9135353,0x4de9105ca6fe950,0x6f99579e95e9508d,0x50f2f5998597d6da,0x7303619323105656,0x7d232582d9219260,0x930276f257922987,0x87d19e91958193c1,0x376f19579298195,0x2065791064305796,0x271a5c7057901930,0x8898019032035c13,0x73851afa52fa3fa5,0x353e91a19351f2f5,0x35c203205c71fa1,0x3b32733b57019732,0x889809e9732733b7,0xf2f57954a3203205,0xa74a11d59911d352,0xa06b290934a0fa0a,0x1696f06031a020f,0x30fa0fa20302ba6f,0x79a199ae99a3f2f0,0x9131e99a199ae99a,0x4d0506b7920fa0e,0xa6fea6f021d06b19,0x13c10410471a019c,0x57157951190e9158,0x1a0dc2951c7d21d,0x9012030206506fa1,0x506010606793101,0x97d0fa6f10a95296,0xb6f588b8da6f0dc,0x853b6f2b6f11b6f6,0x5985f615188b18b6,0x8b848984f2f8acf9,0x98b88b848948b8f9,0x8b711f686818386f,448431323496]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 40 [0xb5fe7514200b4fe7,0x14200b6fe7514200,0xd20367514207fe65,0xc81420341d6714f8,0x4a03ec81429a0368,0x85146c24a0385142,0x4a03851424a03c1d,0x424a0330d851429a,0xd851a6d424a03851,0x24a03851424a0359,0x51420fcd3685145c,0xcd03685142083d67,0x146c20334d85142c,0xec751429a0334d85,0x6c20330d85146c03,0x675145c6c2038514,0xdd203675142009d,0xc1d7511dd2036751,0x1d29a03695149a03,0x511c429a0369514a,0x20367511c29a0368,0x5129a0391d68511c,0x369685120391d67,0x5142e8d03681429a,0xdd6751a6d20330d7,0x1423dd0368514202,0x3d68515c20359d75,85205047]
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 776) (nx := stop_x_7) (decH stop_P_8 806 [0x83f94148891893f9,0xf8b4b6f13f93f989,0x8b6f918101f985f2,0x88b06396ba396839,0x8b6536b6f5b6f995,0x161588b156599599,0x7d0960508b087b6f,0xb6f7b6f015106059,0xb6f10452905b6f66,0x159195da96f2f0a8,72903309380757865,0x7f2f491d7d8f5f03,0xd9b6f495905041d0,0xd491491593120541,0xab6f8f2f10a159d1,0xdcb6fbb6f1492a9,0x1491697697a94911,0x4925986ddc9f2f49,0x159310659325986d,0xeb6f159db6fd1d59,0xaf2f0a1a76f59559,0x7a941fb6f4912a94,0x6f455f40301aa7aa,0xd15915917597a9b7,0x91d1d1d1d1232713,0xf10a1591591d1d15,0xc6f4914a90c6fbf2,0x1ea7ea7a9aa1411,0x97a9591d1d030103,0x60f45a9cf2f0a175,0x14a5935159319596,0xd85f42c6f4944aa9,0x30660f017959c76f,0x9579a929b6f0a920,0x41f105aa4f06051a,0x517954c6f3c6f155,0x951e76f9f5f01571,0x57910101213086d7,0x41ff76f0125d0601,0x1d79120493c6f797,0x594c6f79641f0104,0x5c6f10dc791041d0,0x2f7a9616c6f61050,0x1204b76d791616df,0xff2f04014a990379,0xf1314b76d1003f34,0xa314a131995937c6,0xb6f134d159134594,0x6134d17987816f9a,0x162bb6f1103f3161,0xf1203f31616103f6,0x61616203f6164cb6,0x3f7a9616c6f8c6f,0xac6f1610a99c6f03,0x39c6f22a591bc6f6,0x524ddc6fcc6f4590,0x991593193013386f,0x3ac6f02035905979,0x9010d43fcc6f7959,0x20403f486fec6f09,0x202595c6f0db6f59,0x3f1afa6f034a203,0x3030590594a0304,0x86f876f990996f5f,0x7918b6f3fa6f04a5,0x94a010101e959059,0xffc6fcf5f04dc6f7,0x912eb6f1503f1686,0x10e90503f1fa120e,0x597941086fcf5f04,0x6592bc6f0206590,0x6f9907d2f579031d,0x2fb6f790fc6f70ec,0x4579019120101213,0x886f01e7d0601040,0x603f741a0d6f121,0x14a99099014a4103,0x81203120c6f1b41f,72909832619915655,0xc6f7931990990103,0x379019131203121,0x1910990996014a03,0x30703f74fa0d6f1,0x6f7934a013101341,91612487734985260,0x86f01cc3fc86f796,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 1014 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[338,335,944,859,889,4,896,872,942,789,336,816,53,43,496,377],[342,375,511,475,506,433,393,492,102,848,493,565,962,437,888,121],[846,98,66,584,788,432,93,862,573,193,87,801,929,893,107,104],[798,254,97,123,950,89,333,776,372,484,858,522,208,369,236,110],[118,624,218,365,15,777,38,27,411,69,649,1650,465,356,35,220],[783,326,117,45,50,1152,1283,1297,1469,1513,190,1566,1568,1578,334,1673],[1722,1827,1845,1859,1876,1915,315,366,56,78,64,616,1287,1289,340,1414],[146,441,609,1537,1559,196,658,222,679,371,352,272,354,1791,275,276],[376,381,383,312,1927,317,325,331]]
def stop_d_9_0 : List (List Nat) := decS stop_W 35 [0x2037514d1d203898,0x5142038fe75144dd,0x203a985145dd2037,0x4c9d1d2038514d1d,0x37514d1d2036851,0x5142dc037562d142,0x4203ea851426b037,0x8514203eaca85149,0x203ea85ba14203ea,0x8514203ea783a514,0x3eaa985aa14203ea,0x514c9203ea851420,0xea8a87b514203ea8,0x14203ea5b8514203,0xea680a514203ea85,0x51428dd037514203,0x2038985142039fe7,0xc0d42d903851c0d4,0x3751c0d42034c851,0x4203add7519dd420,0x203851d5d4203751,0xd4203680a51c0d4,0xd37514afe203751c,85205122]
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 1014) (nx := stop_x_8) (decH stop_P_9 811 [0x3e10f13f10f3e10f,0x65310020f031031,0xf9c3f01019360101,0x190bc120f031ac3,0x130120f01bc3f009,0x19150d220f031210,0xcc3f40bc3f101091,0xc3f0cc0cc60420f1,0xd420fec3f74cc74d,0x4eb607cc3f06090,0x3fcc11946adc520f,0xf4cc4042ac3f4fc,0x3f0d3fbc3f021072,0x1cc3d3f4cc2d3f1d,74186390544785648,0x254d3f20820f101,0x6d3f5d3f5052105,0x8d3f7d3f2019209,0x905010920f9d3f01,0xbd3f5ad3f0101900,0xed3fdd3f5050cd3f,0xe3f1e3f0e3ffd3f0,0xf193e3f5149a20f2,0x196e3f5e3f094e3,0x9d3f9e3f8e3f7e3f,0xe3f0151515101515,0x3f1de3fce3fbe3fa,0x1f3f0f3f10fe3fee,0x4d3f3c20f3fb2f3f,0x32963153fb1bd3f,0x1313e20fa0d31293,0xf1cd3f323e20f13,0x1060b61f129313e2,0x1f3f3f1b61f1030f,0x1130f1361566c0b6,0x49151dd3f5d3f567,0xf3f1656b0d1b130f,0xd1e1db0d55f3f104,0xf3f7f3f6496f3fe1,0x3f5651e1d509f3f8,0x1649e9e1d1ed3f6d,0x36019363fbaf3f16,0xcf3ffbae3f34bf3f,0x3f830df3f303fb2b,0xf019ff3f290313ef,0x4f291293290330,0x70192009290330f,0x902990d0330fbe3f,0x290294430f8104f2,0x929092919290204f,0xf6a394fd3f292291,0x9dc29430fde3fce3,0xf3fb8312930304f2,0x404f310c10e3f7d3,0x504f10131104f3fb,0xf1ab730f01604f29,0x730f30804f295704,0x3f12911e3f292291,0xf3f29f1d29730fee,0x4f3fb06904f361d,0x9363fb290b04f35a,0xfe3f342e3f8d3f31,74106032266679291,0x30fc04f10100f3f1,76210119008866075,0x4fe04f0101031294,0x1380c30f9d3f02f0,0x114f383014f29838,0x20790f90c30f0129,0x30f2f3f1f3f03910,0xf3f4f3f81818f90c,0x56068a090108180a,0x68a09214f4065150,0xe30f168a0910314f,0x514f3434414f3053,0x30f01614f063e30f,0x4f714f434314653f,0x14f4614194635a81,0x9474735a0a14f9,0x967714f0501009,0x90105009b14f01,0x814f00900901c14f,0x45414548a0900967,0x4f4009646614f401,0x5ae14f040c14f7d1,0x24f4040ec709f14f,0xf4320140f4040100,0x224fc14f02793124,0xf790f9140f04324f,0x4f0799a49a401214,0x61068a340f0401e1,0x198a440f16424f10,0x98a624f5150524f5,0xf824f019724f5051,2340]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 31 [0x19d0375e5d142037,0xc8514293d0375142,0x37c8985ba142037,0x85142d9037c85142,0x37c4c83a5142037c,0x85142037c7851420,0x37c680a5142037c,0xb038514201965142,0x9149420385291428,0xca85291420379852,0x2914203852914203,0x37529142038985ba,0x4203cdd75142d3d0,0x38529142d903851,0x142034c83a529142,0x385291420378529,0x14203a985aa29142,0x3852914c92038529,0x42038a87b5291420,0x8529142035b85291,44334924291]
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 1014) (nx := stop_x_8) (decH stop_P_9 1004 [0xa24f30521030640f,0x40fc24f01019b24f,0x3d24f0101950107,0x840f019f24fe24f3,0x4f7019531313538a,0x730134f30c24f303,0x940f334f7019234f,0xf134f04434f26026,0x36c0940f534f2940,0x5734f2027634f262,0x34f27234930a40f0,0x23a40f32323a40f8,0x313531a11ab40f23,0x3b40f34293293295,0xf76c40fba3736032,0xf934f761be24fa24,0x3270a34f76767c40,0x93d40f031b34f30,0x7373d40f70323193,0x6c34f3673d40f73,0x9649d34f02d602d,0x4f6d9602d30626d9,0xfe94f24fb24fd972,0xfba67649e902d234,0x4f240f40ff34fe34,0x2f40f044f7010782,0x4f720ec7f40f144f,0x4f244f20272623e3,0xf0232620050f0c2,0xf334f01924f21005,0xbaa34f73a2f90050,0x444f344f2b02f34f,0xb991f2b0644f544f,0xf944f8a844f744f2,0xd44f0c44fb44fa44,0x154f054ff44fe44f,0x554f454f354f254f,0x954f854f754f654f,0x50f944f2150fa54f,0x626b52a926bd30f1,0x8423c54fb54f2c92,0xfcaa924e54fd54f2,0xc54fa9caa0da9a44,0x1ca4f54fca3bb232,0x264fa9164f064fbb,0xa9464fcaa920364f,0x2bb2fc3a93c9564f,0x924aa9ca24664fca,0xa94aa90a98764f2a,0xa9964fc9a9864f4a,0xa9b44f4ab64fa64f,0x54a38c64fa94a00d,0x9e64fd64f864a44a,0xa8484074f83f64fa,0x174f2a925b250f4,0x374f2c9274f25b12,0x20f250fc44f2250f,0x74f2bb23c64f25bc,0xd44f2350f24574f4,0x6c0350f674f2350f,0x280124774f252020,0x9974f24874f06c20,0x2052049020450f2c,0xf2450fa74f2c9249,0x212523020450fe44,0x50f21c74f028b74f,0x150f10f1950958a5,0x930774ff54fd74f5,0x74fe74f032932932,0x30f68a650f12b1f,0xf68a650f2b062b10,0x1ff44f1ae91f1b74,0x98a9328c91a50de9,0xa51a30828280823a,0x64f349c0d811a41,0xa184fc941a38d64f,0x84f83ba41a29c0db,0x54f1b0a1f1a8bb2,0xb58f23f1bb0d0a1f,0x3f87c949184fc941,0x9c92384fc941b7f2,0x1bc92c90484fc97a,0xcb850fc91b584fc9,0x2c9684fa9c91ac98,0xc90c9884f2c9784f,0x850fc9984fcbc9cb,0x3cb12d850f154fcb,0xb7387a84fc94cb38,0x84fb84ff91fc974c,0x9d84fba28c949e9c,0xf2f84fbaa98e84fa,0x8294f2194f808094,0x4fe91e9480394f82,0xf91f1ac0d8594f49,0x3fe949f91f254fe9,0xbbe958e64f164ff2,0x4e9d9baa84fc9c0d,0x94f849794f694fba,0xa9e98bba94f994f8,0xa92bb94fa9354f2,0xc94f2423202a907c,0x7c202a91928d94f,0x50f2c9f94f24e94f,0x91a4f0a4f249020a,0x50f2a4f2c9209201,0x264f20a50f454f2a,0xa4f2092192862290,0x54f2b50f274a4f03,0x4f5a4f26adcb50f5,0xf384f84229364f6a,0x2a97a4f26a192694,0x923949a4f8a4f2c9,0x90c630fa9654f0ca,0x4fbb0c3bb23d54fa,0xa9c93a4fba4fa9aa,0xa4fa90cc92a90ba3,0xa4f2abc50f20a92c,0xb4f0b4ffa4fea4fd,0x50fa92b4f2abc901,0x2abf1dc50f754f2c,0x2794fc9bb229f64f,0xfa9daa93b4fc92c9,0xa9076b4f25b4f4b4,0x4fdaa927b4fda7da,0x474fa9da930fa985,0x8b4f83c9a984da38,0x50f954f2e50fda87,0x20ec0e50f9b4f2e,0xb4f894fc9bbe74f2,0xccb4fc92c92bb4fa,14]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 32 [0x1420375291420368,0xd37514bfe203756a,0x51421a03751420e3,0x42038851428b0388,0xa851420387985149,0xa14203885142038c,0x38851420388985b,0x3a514203885142d9,0x20387851420384c8,0xa985aa1420388514,0x14c9203885142038,0x388a87b514203885,0x851420385b851420,0x42038680a5142038,0x98f0d51428b03851,0x203898f0d5142037,0x5142cfe037f0d514,0x142038514203dfe7,0xd514203a98f0d5aa,0x28d75156d42037f0,5325315]
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 1014) (nx := stop_x_8) (decH stop_P_9 1191 [0xeb4fdb4f2f90f50f,0xa54f2f50f0392049,0x84f81f74f020f50f,0x10c4ffb4f02994f4,0xfe54f8a9b060f239,0x874f0574f074f664,0x4f12c4f51c4fc74f,0x4fc9284f14c4f53c,0x95c4f4a4fe94f0a9,0xc4f197c4f096c4f1,0xb4fc99a4f8a4f098,0xb4fc99b09b08b4f3,0x360f12b0c4ffb4fc,0xa460f1615106018a,0xf515051501950958,0x329329305058a9c4,0x560fbc4fac4f0329,0xec4f1dc4f5cc4f8a,0x91d4f190d4f5fc4f,0xf9590193d4f2d4f0,0xd4f6d4f5d4f4d4f0,0xf59ad4f9d4f8d4f7,0xed4f0dd4fcd4fbd4,0x901e4f590e4ffd4f,0x526b646b760ff905,0x4d4f6b76b3b937a3,0xb9996bd30f6b760f,0xf3e4fb959b902e4f,0x1c5e4fb97a71c4e4,0x9ca9930aca960f27,0xca36e4f29ca99ca1,0xdca960f5d4fca0a,0xa30a3b94e4f99caa,0xf9e4f998e4f7e4f0,0x59ce4fbe4f990ae4,0xf4a99de4f0afc993,0x900d4aa60f099ee4,0x599900f4ffe4f99b,0xf3f4f2f4f991f4f,0xf4a44a39937a4aa6,0x994a00d4aa60f6d4,0xf7a37a5f4f1c4f4f,0xf8f4f1c7f4f996f4,0xf0b9af4f5bb99f4,0xcf4fbf4fb9995bc6,0xbc60fdf4fb959b90,0x5b3b90945b3230a5,0x20f5bc60f7d4f5b7,0xfb90a234f4fb95bc,0xd60f2722dff4fef4,0xbc005f027a0500a0,0x105fd60f8d4f00a0,0xad0d07a06c0205f,0x92b92992b92405f0,0xa505fd0d07a0a29,0xf032d2591c59605f,0x992b920f60f6c805,0x5f42d2d0d0b92992,0xfc05fb05f59259a0,0xd4f0102303010f60,0xf3d0d030bc0f60f9,0xf03232032e05fd05,0xa3531a11a070ff05,0x1a0a1a3291a31a30,0x91a50d1a070fad4f,0xc03b93993993b935,0x49e0d0a042d015f1,0x15f591c5f4f7e4f3,0x15f315f31ce0d0a2,0x170f515f0a1c30a4,0x91b5977a751b0a1b,0x15f591b591bbd4f5,0xbb0d1bb0d1b170f6,0x9215fd05f0aea7a1,0x15f59ea77a759495,0x590815f599959b97,0x70f059a15fcb915f,0xf99591a59312dcb2,0x15f59c15fb959b15,0xacb270f590e15fd,0x912dcb270f597373,0x593737f15f591c35,0xe91e94125f025fe9,0x5949325f225f370f,0x525f99425f7ab90a,0x725fb9625f7a990a,0x5fa25f925f825f3b,0xa0c25f3b32d0ab2,0x5e90ae9370f1ae0d,0xfe91e949d9e97ae9,0x949e9370fdd4fcd4,0xf0a3b6f4f8e4f7ae,0x7a3bf15f59e0de05,0x5f0af25fe25fd25f,0x235f135f0a3b7a03,0x909937a0470f335f,0x9470fed4f04090d9,0xf9907c0470f435f9,0x35f99535f7a30ef4,0x90735f9907a37a36,0x9259935f99835f09,0x5fb90770f7c0b909,0x35fb959b90b35fa3,0xf070b929060770fc,0x4fb9090d0770ffd4,0xd25f7315f405f09e,0x870f270d35fb90b9,0xe35f46ab9296a46a,0xf0e4f6a76a7b96a,0x5ff35fb96adc6a87,0x9415f8c28cae4f04,0xfb9f25fe25f715f5,0x78c99759b9990145,0x970c9930a0ca70f2,0x245f590c590c5931,0x630f59630f0ca70f,0xf0a30a35e4f99059,0x959d35f445f99345,0x645fab545f590ea9,0x5fb9f1dabc70f059,0x5fa45f945f845f74,0xaabc70f590c45fb4,0x94ab412f229412f0,0x9f1dabc70f597b90,0x5f590a2ea7f4fb95,0x5fda9959735fb903,0x45f99dad70f099d4,0xb90155f055ff45fe,0xa7da39937adad70f,0xa930fdad70f1e4fd,0xa737a37a3ff4f99d,0x70f255f752d59997,0x9059704ac4f00a0e,0x70f355f59e70ff95,0xf08f4f0a20ec590e,0x55f455f135f59f05,0x905909959b972705,0x20f9f70fec655f05,0xfea32d2755fea42d,0x9b92992992b92855,0x79bc4f010f70f05,0xf20f90f70ff95902,0x515f505f09f4fde4,0xf0335f235f815fea,0xf0590255fea2835,0x55f4641547474708,0xf410a55f44a5a429,0x400dc55f5a109b55,0xfe55fd55f464542a,0x5f05021734730180,0x1030bc180f065ff5,0x9429515303030240,0x1015158a280f2b02,0x80f12b1429401515,0x2b062b10165f68a3,0x265f5a161649380f,0x65f40740407c5a2b,0x65f747480f409403,0x7480f565f7019744,0xf707076029407eb,0x10d55f1955f09b58,0x80f3901900901050,0x80f3900901901506,0x39210e55f1206]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 35 [0x39d37514efe2037,0x37551d1420375142,0x28b035a85142092d,0x98514942035a8514,0x35aca85142035a7,0x85ba142035a85142,0x9035a85142035a89,0x85142035a785142d,0x35aa985aa142035a,0x514c92035a851420,0x35a685142035a5b8,0x75b6d14203751420,0x203e1d7514203ffe,0x37514928b037514,0x39428b0387b5128b,0x8c80a51428b03851,0x428b036851428b03,0x8985149427a03851,0x494d903751494203,0x3a9751494037751,0x75149c9203751492,0x344d751000f4203,0x5194d420375142]
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 1014) (nx := stop_x_8) (decH stop_P_9 971 [0x65f10618a780f12b,0x51950958a880f166,0x865f512d150765f,0xa0980f965f707373,0xf05210b65fa65f28,0x70192090d65f7c65,75014131683321328,0x5f7d10f101900905,0x275f7175f0075ff6,0xb646bb80f375f070,0x276b819709743526,0x475f72a76b7b80f7,0x1ca2a1c80f787170,0xf65fa65fca575f17,0x12a1caa0dc80fa0d,0x72a775f101675f2a,0x2a74ad80f02a875f,0xa75f2a3912a0975f,0x4a2a344ad80fb75f,0xf00d075fb65f4a19,0x5f8712a44a00dd80,0xe75f71812ad75fc7,0x910f75f717e80f01,0x275b71e80f085f73,0x185f71715b7e80f7,0x85f101020401f80f,0xf80f385f1f80f6c2,0x1012a174010106c0,0x90f0502585f485f0,0x1732a82a3780bc00,0x10090f785f8162d8,0x310090fbc020303,0xa190f3a7b1aba801,0x293a41a537150d11,0x81a50d175fc65f1a,0x2a1711a50d1a190f,0x1ba139c75f62d101,0x85f72d172de94913,0x5f71985f2a149e98,0xf17172d10b85f1a8,0xd65fe9d93a4e9865,0x5f1e94972d49275f,0x90fd85f1c85fbad7,0x2a02a019202a3403,0xf85f2a390f7ce85f,0x8185f2a407c0390f,0xf87fa2a0812a095f,0x19295f702a87195,0x395f7174970490f,0x70197097070490f7,0x6a7078675f70490f,0x97dc6adc74297097,0xf61f6a7276a81970,0x176adc6a590f42b7,0x95fc85f7871495f7,0x690f07930f739705,0xf72a70712a497da,0xa7da81972a743769,0x73812a4da7690f7d,0xd8f90790f0f9695f,0x2a82a3a7795f8162,0x79965f010790f07,0x790ff9375fe65f02,0x9bad85f398181810,0x95f6890f390695f3,0x62e4f2990f6890f8,0x196475f4990f0649,0x90f61a95f624995f,0x60a90fb95f01060a,0x5f619649606b90f0,0x4fb54f76b90f50c9,0x95fe95fd95f4163e,0x4fc54f356090a5ff,0x54f309151a5f614e,0xf12a5f619615e4fd,0xf7848089b4089c90,0x697042f6b876b042,0x995f8908963a5f89,0x8438891d95f41890,0x24189094a5f89843,0xa5f4e90f42424724,0x6a5f7d30f7094095,0x24246415e95f4124,0x78945416417f90f4,0xa0f42474747f90f,0x84252626252726b2,0x20a0f8921920923,0x3912792728482f94,0xa89a8210a5ff95f2,0xf3193631a0f42129,0x3296368a5f1317a5,0xa5f36532a0f12930,0xf1203293132a0f19,0x11917e4f064f33a0,0xa0f1aa5f4a0f4295,0xf65a0f1196ba5f5,0xca5f618e4f164f6a,0x919519ea5fda5f1,0xf092962909fa5f19,0x75feb9e4f264f7a0,0x5faa5feb29629196,0xf0b5febaa09009ca,0x64f8a0f1191091b5,0x119da5f1191ae4f3,0x2900913b5f192b5f,0x900900910105010,0x5b5f492094b5f010,0x2090291529a0f020,0x9098b5f7b5f16b5f,0xfbe4f29a0f092912,0xf0912129775f19a0,0xf0149109109219b5,74622638523480736,439793]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 40 [0x2036851394942038,0x3753c14203751494,0xd14203651100f420,0x4203651994203706,0x79751203ca797199,0x514037797514d903,0x20379851203798a7,0xa51420379851394,0x37968514203798c8,0x7523d14203751420,0x4d2037514200f203,0x851427a03ca8514a,0x203ca7514203ca89,0xa851203ca5b75aa1,0x203ca6851394203c,0x385147a03897514,0xfc27a03751fc427a,0xa03cb851fc203651,0x65127a03cb751427,0x27a0301d751203cb,0x385142300f03754,0x427a03760d51427a,0x69860d14203660d1,0x27a0369751427a03,0x369651420369714,322]
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 1014) (nx := stop_x_8) (decH stop_P_9 1109 [0xfc3fc019b691ba0f,0x91691fccafc3fcca,0x1010b5f6919ab5f6,0xd9b5f10cb5fbb5f,0xcaeb5f32ca0ff0df,0x919fb5f21da0fca2,0xd1c5f0c5f6b5f127,0xa0f01f9791ca0ff0,0x79ea5f1791de4f2d,0x56509f0d12011b5f,0xffe4f764f23b1f09,0x2c5f492023b1f0f4,0xf09975fa55f3b1f0,0x56565212565253c5,0x6c5f25c5f4c5f096,0x5f29c5f18c5f7c5f,0x65050501009009ac,0x51509bc5f0100965,0x911f4f964f7b1f09,0x5093909391515093,0xcc5f4940482d0954,0x55f42f4fa64f82d0,0x4109b75fa75f82db,0x6454645454515415,0xc5f094dc5f109109,0xac5f0d5ffc5f40e,0xf3d5f42d5f1d5f09,0x565096d5f5d5f4d5,0x64f8d5f7d5f82d09,0x565659d5f093f4fb,0xd5fad5fdc5f09656,0x5f1a5f6dd5fcd5fb,0x4fc64f3099d5f13c,0xea0f54151519514f,0x95c75f45f4fd64f3,0xfed5f41429429651,0xe5ffa0f63916fd5,0x4f0b0f6fa0f56196,0x5f416d75f46f4fe6,0x914e5f3e5f2e5f1e,0xf091095e5f12b5f0,0xf1b0f109dc5f14c5,0x9069d90f17f4ff64,0x7e5f6e5f69899b6,0x5f693916905c5f69,0x869848d90f2d5f1d,0x92d4a8392d4a92d3,0xf843843869169848,0x9198e5f691e5fed5,0xd8ae5f47901d8416,0xd5f4108247405a01,0x9ce5fbe5f5a1093,0x4a400d4348f4f874,0xe5f46452e5fde5f4,0xa5a0941ee5f4179a,0x47405a6945464344,0x92d44d5f5a106c5f,0x21f5f0f5f79fe5f4,0x2f5f382b0fac5f79,0x79384383b0f4a84a,0xb0f6901d84193f5f,0x79082792f9790792,0xb0f6d5f5d5f79391,0x49f4f83b0f798482,0xf9a89afd5f821798,0xf401d81794e5f3e5,0xf4f174f234b0ffe5,0x30349202493cf4fb,0x91521031213f75f1,0x16f5f5f5f214f5f1,0x10652105b0f7f5f3,0xf0198f5f01019010,0xf4f374f7014936b0,0x5f10319119085f1d,0x31319a5f3131197f,0x31193637b0f30931,0xf7a5f2129369f5f1,0x232316538b0f2eb3,0x6fa6060912631231,0x96185f43ef4f2309,0x2a5fbf5f624af5f1,0xff4f474f3091cf5f,0xf8919b122d19b0f1,0xf104f5f10ef5fdf5,0xd5b3a75b22d719b0,0x8909ff5f89169122,0x5f006f212121af5f,0x1921325b2ab0f17f,0x21f9202ab0f12092,0x95421212121ab0f1,0xf032320bb0f50520,0x6f4019a2d303cb0,0x290290406f306f32,0xcb0f03132903293,0xf606f506f019a2d5,0x293290506806f706,0xdb0f00906050903,0x965650560090db0f,0x9311da06f906f00,0x2d30311d31329029,0xd06fc06f3b06f70a,0xd011d03293290290,80275975992183202,0x6f016ff06fe06f05,0xb0f0511d19050511,0x216f0fb0f0fb0f0f,0x516f0416f316f505,0xc0f450160109616f,0x129050b019009500,0xf70506f4502c0f03,0x80510b10b2d10e06,0x502c0f0312983129,0xf06fb06f606f206f,0xf0312901050bb2d0,0x3c0f03c0f0152c0,0xf816f01510151539,0x2932985100b39916,0x6f706f306f500b0,0x980505b2d10016fc,0x539b2d00b0329132,0x6f406f500b029329,0xb0b050116fd06f80,0x16f19a16f515db0d,0x1d119d16fc16f09b,0xb0db0db0150b0392,0x15151015150db10d,0x6f126f031d15f16f,0xf526f1426f326f22,0x26f10826f726f626,0x5db0db0b41d21d09,0xfc26fb26f31df16f,0xb41d926f0e26fd26,0xa5f50db0db0db050,0x6f036f0f26f9f5f8,19]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 35 [0x7a0375ba1427a038,0x85ba147a0375ba42,0x7a03783a51427a03,0x85aa1427a0385142,0x27a03851427a03a9,0x7b51427a038514c9,0x35b851427a038a8,0xa51427a03851427a,0x202a751427a03680,0xed8514202a65ba14,0x42038985ba142032,0xd75ba42038975ba1,0x4db20385ba140301,0x85ba14203a985ba1,0x9420385ba14c9203,0x75ba14203685ba13,0x203c1d75d0d14203,0x8514235d03898514,0x3898514ed420389,0x514203ec75145ed2,0x389829d514203898,0x5b91420375b91420,0xd89751420301d898,88212225]
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 1014) (nx := stop_x_8) (decH stop_P_9 974 [0xf6060c2d236f1c2d,0x6f26f10336f10216,0x36f15131c2d13615,0xf636f0536fc2d154,0xb55c0f1050612736,0x65650131ea835731,0x36f15f16f151316f,0xba36f10936f1658,0x36f5133b1b36f4b1,0x30f36fe36fd36f6c,0x93e956c0f57b533b,0x1416f656513b8354,0xf046f1615631d15,0x193637c0f146f37c,0x126f3816f4246f30,0xf830346f3030036f,0x9329608c0f313446,0x92908c0f546f2912,0x26f29916f7019200,0x8646f290290136f2,0x299c0f29092938c3,0x98488c293029736a,0x92919290746f2902,0x26f2939429419290,0x2930846f292426f3,0xf13119363ac0f831,0x46f31946f3103526,0x1bc0fa46f101316,0xc46f101b46f29131,0xb29bc0f30d46f295,0x2909291ea232973a,0x346f29626f129119,0x6e46f3634b30b31,0xc0f30932930f46f3,0x726f33943419363c,0xdc0f05a08136826f,0xf10f100b10b056f1,94979252804337696,0x94210156f10926f1,0x13810ec0f1010312,0xf01292383229838,0x16f20a06f79020ec,0x181841d21d039106,74329204112715648,0x2f20f6356f256f2c,0xf12c1105f22c613c,0xf2c1556f6536f456,0x6f3c1f20f756f656,0xfa56ff20f956f685,0xc3f3f12cc56f1b56,0x205f674f2c534f62,0xf1556f236f6385f1,0x6f61f56fe56f6d56,0x6fc0f03c0166f106,0x6f1fc0f106014910,0x3c10601012b12b45,0xc556f23c1202c202,0x5160151023d0d233,0xb6009101613c1091,0xfd56f21d0f101014,0x6f24266f262601d0,0xc2022d0f27466f36,0x42092652566f6262,0xfe56f22d0f666f8,0x26848027405f262d,0xf27766f260921926,0x24243d0ff56f43d0,0x866f411924246a47,0x4d0f066f14d0f42,0x894966f026040101,0xf12102a66f101691,0x2b66f1212c2025d0,0xf166f25d0f039215,0x12102f9505f215d0,0x1f16d0f239c66f12,0xf974f3c1f634f43c,0x9766f4466f101605,0x10dc66f151010911,0x9149101d66f10d1,0x22f1f610d14c1191,0x349357d0f16132d,0x3037d0ff66fe66f3,0x38d0f03030303030,0x38d0f076f3421925,0x50939d0f23232326,0x9239d0f176f37252,0x4950551d23232322,0xd2351d9c51195095,0x2120d312562d1342,0x5172457e66f5bd0f,0x1a05f83bd0f9c151,0x2108213121215013,0xf076f5d2df66f59c,0x3b05f839c5151176,0x476f58180830376f,0xf776f2676f576f32,0xc282812082123876,0xf834f514fd2d5159,0xfd2d0976fc05fa74,0x1515785f1d2d0a76,0xb76f151515151515,0xf76fe76fd76fc76f,0x286f186f09086f19,0x586f09486f386f19,0x61d886f786f1686f,0xfb86f61d14ca86f0,0x60d336f05d86fc86,0x6060d106060d160,0x1360d15436f15161]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 33 [0x38985140301d897,0x51420378983a5142,0x3898514db203898,0x14203a98985aa142,0x89851420390d8985,0x14203898514c9203,0x98514203898a87b5,0x42038985142035b8,0x80a5142038985139,0x36898514203898c,0x7514203400f75142,0x301da98514a8d203,0x14c920301d851420,0x203751420301d685,0x14203500f75ddd14,0x2d9037142d903775,0x8514db2d90383a14,0x903a985aa142d903,0x142d90390d85142d,0x35b8514c92d90385,0x3942d90385142d90,0x20385142d9036851,61150427]
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 1014) (nx := stop_x_8) (decH stop_P_9 974 [0x212060d736fe86f0,0xf0612060d0476f1,0x36f151565751b5dd,0x131d05f8351dd0fc,0xf151210f86f16150,0x1565495e95e2d836,0x63101096fe2d1e2d,0x3e2d3012296f196f,0xf396f16151e05f8,0xfd0fb76f272620fd,0x209496f212292290,0x2192652192630e0f,0x596f20e0f2c76f34,0x696f35638483c23c,0xf6092521796f232,0x272192092972021e,0x96f293021e0fd76f,0x8231e0f996f21258,0x66fa96f229229830,0x32e76f34234b2092,0xf263ba44b3232032,0xb96f2529726a22e0,0xf239421920921925,0x230432e0f686f586,0xe0f2123229229848,0xfc96f3153161933,0x21230131a96f633e,0x132024e0f521d96f,0x72ab24e0f325e96f,0xf786f12120921929,0xf96f3612121234e0,0x434193635e0f0935,0xf208235e0f886f3,0x9289806e0f81635e,0x1d8120d818926986,0x103810281806e0f6,0xa1a6f020a6f03080,0x12072027e0f2120b,0x7e0f4c2152b86f12,0x1f05f217e0f2a6f2,0x6f1513a6f202bc23,0xfa66f5a6f02124a,0x7808e0f20203108e,0x10ba10108e0f1724,0xf92029e0f139252,0xe0fd86fc86f23912,0x25326a6f1232029,0xf821281828189e0f,0x3f0b03f12396ff86,0x914908a07a6fb0,0x1ae0f060b03f1019,0x9119104be0f0149,0x5c8108a6f4039101,0x5c84060de0f246f0,0x906060de0f9a6f84,0x8260de0f8a6f0702,0x1746a4ee0f8eb65c,0xee0f42945c1aa6f4,0x45c404248c5c45c4,0x810fe0f156fba6f0,0x7910fe0f015c245c,0x121210fe0f101020,0x10f0fca6f10f0f10,0x1491015f21f0f242,0x2f0f15109119210,0x10102f0f10190091,0x15e0dc0d33f0f139,0x15f184f3514f0f65,0x475f0fda6f651612,0x4037f2d2931a2970,0x6029229045293129,0x4294297295293129,0x6f0fbafa6fea6f29,0x43194636f0f0b6f4,0xfa6f44a0f4146543,0x323291a737f0f429,0x9529129529171295,0x477f0f1b6f742942,0x909297315f832970,0xaa5f296029229192,0x638f0f8eb2b6f297,0x43438f0f42945461,0x329429479f0f2b6f,0x42914146154415f8,0xf42942941541642,0xf3b6f454154163af,0xf41343163af0f4b6,0xd33a43a1019b8bf0,0x91f2d1a83f2d1af2,0xd101520d1016918,0xf4298155b6fed5f2,0xf8b6f293a7b6f6b6,0xf0f71d71d1ba49b6,0xdf0f1a81abb6f38c,0x985cb6f103015328,0x98cf0f71d1293a42,0x5f8df0f3a43a101f,0xf18b121017912151,0x767ff0f171dbafd5,0xb6f760db6f717476,7864348768110]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 39 [0x920373a514203a98,0x373a14203673a14c,0x203e2d751600f420,0x20365116d2036514,0x75a0d1420375132d,0x374c751700f4203,0xc8514db2034c8142,0x3a94c85aa142034,0x51420390d4c85142,0x1420096514200977,0x3775142b0d03785,0x3775159203651592,0x78512f9036512f90,0xe91420375e914203,0x3b03751423b03785,0x98514db203785142,0x4c9203785142037a,0x378a714c92037751,0x7751394203781420,0x5142037680a14203,0xf4203714203767,0x9c7514203b2d7518,0x5aa1db2037514203,709019508792]
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 1014) (nx := stop_x_8) (decH stop_P_9 1179 [0xdaa70d74767001f,0x76767001f0c6f767,0xf72701c6f7aa70d6,0xd6715f384f76101,0xc6f03d201f62c6f7,0x56c6f155c6f4c6f3,0x70d8c6f9a70d7c6f,0x3f103d201f9c6f39,0x4f03da34f9a03d4f,0xf936f9a391815f48,0xc6f9afb6f398bf86,0x501060301f390391,0x1901900900901010,0x6f492401f0390390,0xa36f152ee1f020ac,0x1f401f3919261920,0xf2ee1f2625f3f1ee,0x939212a36f639915,0x5f684fcc1f095150,0x90939151509391b1,0x4f601f19515501f3,0x9151519391c15f78,0x515701f3919bc6f3,0xf2801f2801fa14f2,0x2801fe15fd15f884,0x52512390cc6f4920,0x92dc6f3915215152,0x901f390921920921,0x90150501015150,0x1bc6f6da6f139019,0x15fa84f3a01fdc6f,0x1ec6f70297b01f6f,0x1f7072719709707,0x4635afc6f747297b,0xf0d6f5a6fa042419,0xaa47fc6f4347b1d6,0x297c01f19712d6f7,0x97c01f7072719709,0x3d6f7297c01f742,0x4194635a0414d6f4,0xb3d6f435a735a042,0x6f6d6f630d5d6f18,0x6f30d19d6f8d6f7d,0xfdd6fcd6f6bd6fad,0xb84f30d61fd6fed6,0x30d0e6f16161225f,0xf8b1d01f2e6f1e6f,0x6e6f5e6f4e6f63e6,0x1f19e6f8e6f7e6f,0x34f630d6f3f130dd,0x85f1325fc84f30dd,0x6fb36f0e5fba5f68,0xce6fbe6f6ae6f109,0x1e01fee6f1de6f61,0xfe6f64915d6fe01f,0x96e01f101f6f0f6f,0x13f6f2f6fe96149e,0x1f1f01f4f6f1616,0x96113dfe6f16d6ff,0xd6f01f6f6f5f6f11,0xf16161425fd84f13,0xd097f3f113d097f6,0x6985f1525fe84f13,0x18f6f091196fd36f,0x17d6f23d123d9f6f,0xaf6f1096133d0f6f,0xff84f33d623dbf6f,0xd1923dcf6f161625,0x5f094f33d8f3f133,0x6f1e36f19a85f172,0xf4c14cef6fdf6f29,0x5f6f640d1f6f18d6,0xd64c1043d43daf6f,0xd925f825f194f840,0x61e9007f498e9840,0x5307f207f107f161,0x40d2629f3f140d4c,0x40db25fa25f294f2,0x5f140d0407f49202,0x210f36f12f36f6b8,0x1209219209219215,0xf707f21607f507f6,0xf4b1111f5219ca86,0xc43d15d1f13b19d6,0x1f143dbf6f6f6f64,0xe93b498e98493b11,0x7f161c25f394f3b6,0x7f907f161631d80,0x10190605010111fa,0x61b07f0101060b0,0x7ae6f4b6211fc07f,0x96d96d07fd9673b,0x9d96211f290626d9,0xe07fd9673bd9497e,0x7ff07fd91d94d976,0x9217f117fbad9601,0xe9d953d1d9317f6d,0x94d9417f6d9649d9,0xf53d653d517fd94d,0x626d909676067be6,0xf67d25f87653d290,0x7f617f8d96d97ca5,0x6a4ce6f63d463d71,0x4194094d91094174,0x7d94d9463db07f42,0xf4c85f1661fe25f8,0x7f414d94d9461817,0xd9663d6096a17f91,0x6d96f25f694f661f,0x9c17f1b17fd9da5f,0x1f6511f1091d17fd,0x11fd96035f794f86,0x919b13b1de6f4b16,0x61d1df6f8918f6f6,0xf10607f507f1019c,0xbe93b493a43a1611,0x17f1e5f13be98493,0x3a6027f4d98f17fe,0x17fba4227f127fd9,0x11f1081d18b81d19,0xf811fe34f4811f17,0x117f2e5f1135f894,0xb21d18b1d9617f4,0xe9427f4988b15128,0x98627f527f1ace98,0xf8b18b81d1d93a4d,0x19f6f791f9101ee6,0x7f01707f21ef6f2,0x35f8ac3a43a18b1c,0xba393e5fd85f1ac2,0xd727f81d19a1a17f,0x8b015827f0b31d41,0x15827fa27f927fac,0x27f5d27fc27fb27f,0x6f8b1d9f27f9ad9e,0xf6f9a39ac4f6f10e,0xf1207f107f0cf6f7,0xf3f1ac8b0a07f907,0xf994facf34f9aaca,0x46f4e5fea5f9a335,0x11f717f217f396f0,0x196106101496019,0x561949305a11f151,0x303a11f037f5150,0x9e07f50519030303,0x97c82f237f137f01,0x437f175337f49704,0x82f03991d1701957,0x6f0190707070707c,0xfdb6f7ea6f496f36,0x991d07019017ff07,0x90fc6ffa6f60600,0x11f090090fa0637f,0x410f7b11f737f2b,0x26229117f7137f24,322779494391]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 39 [0x4209b6514db20368,0xb4d75142f1d03751,0x5aa12038a7514203,0x420385aa13942038,0xaa142038c80a5aa1,0x420375aa14203685,0x37514c4d20375ab1,0x54b1420375142bb0,0x3a975120390da97,0x51394203a987b512,0xa98c80a514203a98,0x5142036a98514203,0xf0375146ed2037,0x51a00f4203751429,0xd680a51420390d8,0x126d420375142039,0x42037514203e0d75,0x385142037ed75eb1,0xc92036851394c920,0x3d7514236d037514,0xb00f42037514203a,0x203751420313d751,0x37514da036514da,0x51480d036514280d,22214352951]
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 1014) (nx := stop_x_8) (decH stop_P_9 1146 [0x937f2292620c11f,0x6f73a237f210c11f,0x9091d212217f3afb,0x571f09cf3f6571f0,0xf85f265f435fb94f,0xd6f0b6f596f146f6,0xfc37fb37fa37f091,0x4535fc94f3565d37,0x565150560609095f,0x9047f4f37fe37f09,0xf309101196491010,0x91696f61635fd94,0xf09194019147f619,0x35f2d11fdf3f4d11,0x9e37f42346ffa097,0x7f69e11ffa196fa0,0x840af5f690e11fa3,0x1906981f37f6903,0x6902247f6904fa69,0x7f5a6981a1d69242,0x472409447f5a7bb3,0x942547f4047c4340,0x194647ffa2420941,0x5a04040405a094fa,0x7404047bc37f747f,0x7938423202f11f40,0xf11f019279192192,0x35f2848f11fd37f2,0x1047f27984802f98,0x847f2427929a89a8,0x3f473d092391947f,0x4935ff94f73d09ef,0x73d473d0a47f4940,0xf4446fbf5f09195f,0x964641454145796,0x1940a1d094fa09fa,0x847f647f4a1d8904,0x1a51f1021f09947f,0x35f0a4fa51f60149,0x161091061896f61a,0xf3221f549305121f,0x5395f465fb35f1a4,0xfb47f53915609519,0x19417f566f519c47,0x57ff47fe47fd47f,0x4fec3f7321f157f,0x4970749c35f2a4f0,0x66f546ffa5f19707,0x175257f9a6f996f6,0x517f71b6f1357f57,0x970b1d19aa19aa19,0x57f557f7b1d69070,0x19637f0919757f6,0x6f009aa0857f0919,0x9d47f1903d6f62b,0xa4f7104f670919aa,0xaa96feb646fd35f3,0x1890421faa0957fa,0x18969747f0e47f89,0xb5f890421fb1d89,0x890900908029860,0xf247521f2727aa3a,0x92aa19557f7aaf47,0xd7521fa57f2521f0,0x9617f72ebb57f790,0x7f72720921972622,0x707029060621f24,0x1f74057f747621f7,0x21927270787eb762,0xf9202721f0921209,0xf657f2391157f212,0x229262702721f757,0x28708721f0219209,0x2717f1c6f81b5f27,0x6103014930972aa,0x65091857f0915106,0x5651505606043035,0x920904821f092406,0x145404821f049404,0x2140096464201454,0x37f5a0405a204039,0x240610f4009c57f9,0x24204b5a837f2024,0xb020202020202023,0x9a49a4205a205a44,0xfa71f01496921f42,0x57f106161f35f5a4,0x7f519549505a21fd,0x6a4f3a21f09560e5,0x17f5195495f4045f,0x71f067ff57f41198,0x4f483d267f167fb,0x483d145f283d193,0x595f483d0367f494,0x414542846f193b5f,0xfa19b17f2c6f4145,0x667f24567f467f19,0x5010b21f094fa094,0x94040b21f0901019,0x89848c21f767f01,0x8c6a876a8c7899b4,0xf57f8918939d21f8,0x7f39842984298141,0x7f8908909a1d8991,0x9867f89690567f46,0x2e21f24246981890,0x209219229842726a,0x21f3921920920209,0x7f21272f9402848e,0xf667f2a17f392106,0xf351509421239767,0x916151061345faa4,0x967f609491010910,0x161445fba4f30910,0x5010090091957f09,0xf492093900900910,0x67f152f21f020a67,0x4f1f21f0939095b,0xf639545f2f21f095,0x3d1031f390912a46,0x4f93d60149704f19,0x6f5e5f6191745fda,0xc67f106191e96fc4,0xd67f193d031f1196,0x391845fea4f93d19,0x9f67f1e67f5e5f19,0x51515131f39147f1,0x1515191945ffa4f3,0x119c17f151519139,0xb4f231f19515131f,0x39151519391a45f0,0x281f331f3919c17f,0x1b4f2281f19804f1,0x9202281fc45fb45f,0x12d46f19390077f4,0x9d17f3915215177f,913]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 39 [0xd203751c00f42037,0x75142b3d037514d4,0x49d2037500d14203,0x68513942035b8514,0x139420385142035b,0xd85b1d1420375b1d,0x370d75139420370,0x750c139420385142,0xc1203650c139203,0x3fa751394203fa85,0x6851203fa6513920,0x3942036751394203,0x200b60a139420371,0xd0375142331d6514,0x514203c3d7514246,0xf037514f8d2037,0x681420368c75142d,0x203634d851424a03,0x3685142036ec8514,0x5146c20375146c20,0xa03685142036c1d8,0xd851429a03751429,0xd420368514203630,0x8514203659d851a6,21816418358]
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 1014) (nx := stop_x_8) (decH stop_P_9 1268 [0x90105210190431f,0x9a04f10939190190,0x616e45f4b4f7014,0x75656509109277f1,0x50565109f45f5b4f,0x9477f377f716561,0x55f6b4f27b04f67,0x970749202497155f,0x5577f62f46fcf5f0,0x9aa09673b6f65212,0x7877f27777f677f0,0xf06501009192aa19,0xf0091901009674b6,0x99b752d69531f977,0x6919b1d377f6916,0x31f890777f677f69,0x2dda87da52d78485,0x7f69843843816975,0x79c1dc1d396919a7,0x7631f7919721991d,0x9384387da8dac77f,0x631fc1d3919d77f7,0x477f79179f979079,0x631f2977f07877f2,0x9695f39255f87848,0x1fc1d39799a39817,0x77f0604010101073,0x5101691898f77fe,0x601731f1010087f1,0x7f15106101014910,0x869187f8980a3d08,0x8120d80189287f69,0xf801018180a3d61d,0x29387f030e17f5b6,0xd01587f0818487f0,0x5119509549305a3,0x13030303a3d9c515,0x12932930f17f5050,0x5f690931f587f103,0x87f6903040ff5f4a,0x867f69b3d0690416,0x69040790890694fa,0x7f060931f6941a1d,0x6b6f987f69887f38,0x87f019b3d0027ffa,0x969fa69b87f0faa,0xfa0a31f09060a31f,0x96fa7b6f0a6f60,0x91890d1d09a87ffa,0x1d891890090c87f8,0x8e5fab5f890d1db,0x6903a73a029e77f,0xd272a77f7aa89b3d,0x3d0e87fd87f890d1,0xd1df87faa89009b,0x7faa8b6f487ff77f,0xfd1d190aa097f012,0xaa0c31f0c31f0c31,0xfaa9b6f1a6f966f0,0xd80c3d097faa0227,0x69869289197f8120,73086840206071954,0x79081d71d39587f,0xc1d392097f02a87f,0xd39397f297f20c3d,0xb087f001df0d20c3,0x90394b24b7b27b14,0x903901010ae5f123,0x7f7be31f390497f3,0x97f797f7b1697f59,0xe31f391997fa30f8,0x44ff14fe31fd04f1,0x5a5f391355f9b4f1,0x37f2a6f056fce5f1,0xa39c57fa57f447f7,0x10de5f16a5ff31f8,0xf39b57f547f03a6f,0x1455fab4f3515041,0x9151513915101515,0x649101141f142942,0x4fd51f6141f1014c,0xf1614a6f61555fbb,0x1491241fa97f1241,0x7f16151061061060,0x2942951515303b9,0x1515103515341f7b,0x97f3942940151510,0x4b7b20b97f497fc,0xb27b14b012d97f12,0x441f0fe5f12024b7,0xf97feae97f2f90f9,0x2a7f21a7fea0a7f2,0xf0595a7f4a7f3a7f,0x902016a7f0f90441,0xf02f5feb5f20f907,0x27f427f3c6feabb6,0xd4920590c77fea29,0xa7f2107a7fd3d2d3,0xd3d0c4ffb4fe65f8,0xd3d0aa7f9a7f2f90,0x1d102a27f4c6f820,0x86f21280d2f92025,0x123e97f251dd86fc,0x1851d20d2532ba7f,0x2827f5c6f8281828,0xf97feac51f8741f1,0xa7f12c51fea9a7f8,0xa7f24ca7f25180db,0x201f91741f297f1d,0x12b27f121ea8ea24,0x297f120139120179,0x4fc51f601491741f,0x391066a6f1755fdb,0xea7f10d210d52161,0xf0b7ffa7f21f9202,0xa7f210dc66f1707,0x10d121b7f1212f1f,0x1a7fea3880d42121,0xf12153213eaaa7f8,0xf8129238322981b7,0xb7ff9880d197f397,0x124f281808841f02,0x7f2818ea8ea2841f,0x27985b7f794b7f3b,0xf10812087b7f6b7f,0x1d21d8b7f81396c6,0xf6c6fcb6f8282814,0x7f812d27f527fc27,0x54930580dd97f139,0x95795f1855feb4f3,0x6f50b51513951950,0x3129329329627fb6,0x2941f09280d1197f,0xf667f9b7f212f920,0x2a7f2941f757f657,0x219ab7f229ca7f27,0xf27282d3f7941f89,0x2aa2e27f7c6f8fb5,0x2324233a7f2a41f7,0xa41f69219279ab7f,0x43a2792014f4412f,0x29a49a427927923a,0xd2e3d19242021279,0x7f212f9202bb7fe3,0x3d947f847f877fcb,0x7f279384234a7f2e,0x798482848e3d69db,0x2c41f42799a89a82,0x209229da7f275a7f,0x3f7c41f89db7f219,0x21272f9202114f3d,0xa8c6f73a3f5feb7f,0x7d77f91d212f27f3]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 358 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[338,53,789,335,336,98,4,896,43,2,31,97,1126,13,1133,14],[110,1158,1159,1160,1199,269,20,25,1305,1306,26]]
def stop_d_10 : List (List Nat) := decS stop_W 32 [0x203ea7514d1d2037,0x7c751c0d42037514,0x7529142037514203,0xd51420375142038,0x28b0375142035a7f,0x3797514942037514,0x37514203ca751420,0x5ba14203751427a0,0x20301d7514203897,0x20375142d9037514,0x775142034c73a514,0x7514db2037514203,0x14203a975aa14203,0x9203751420390d75,0x8a77b5142037514c,0x75142035b7514203,0xa514203751394203,0x4203675142038c70,81]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 358) (nx := stop_x_9) (decH stop_P_10 1297 [0x79c3f3078509100f,0xcc3fbc3fac3f5254,0x73ec3fdc3f70501,0x5452585300ffc3f3,0xf2d3f511d3f0d3f,0x3f4d3f3d3f609530,0xd3f07d3f6d3f605d,0xd3fbd3fad3f9d3f8,0x92fd3fed3fdd3fc,0x2e3f701e3f0e3f25,0xe3f5e3f24e3f3e3f,0xe3f8e3f02017e3f6,0xf4be3fae3f5500f9,0xfee3f51de3fce3,0x3f0f3ffe3f040955,0x44f3f3f3f2f3f1f,0xf3f5600f6f3f5f3f,0x9f3f8f3f509600f7,0xf3fcf3f0bf3faf3f,0x4f004fff3fef3f5d,0xf404f0304f204f10,0xf704f604f2545504,0x4fa04f08904f804,0x4f5700f51c04f5b,0xf04f5158452e04fd,0x114f014f5095700f,0x14f414f0314f214f,0x14f814f714f614f5,0x14fc14fb14fa14f9,0x24f024ff14fe14fd,0x24f3224f509800f1,0x624f1524f424f303,0x4f12141824f724f0,0xfb24f5900fa24f92,0x9e24fd24f5452c24,0x34ff24f1509900f0,0x4f334f0234f134f0,0x734f0634f1534f43,0xf10a34f1934f834f,0x467648754a00fb34,0x224f014f8f3fd30f,0x41d34fc34f42f24f,0x76767676f34fe34f,0x44f244f144f044f4,0x23d3f3d20f2444f3,0x3114f9f3fd20f528,0xf3544f4f34f2034f,0x944f2844f744f644,0xd44fc44fb44fa44f,0x8252f44f3e44f231,0x2254f1154f054f24,0x540f2676454f354f,0x134f324f214faf3f,0x67654f67676554f2,0x4f954f854f2754f7,0x54b00fc54fb54fa5,0x4f41e54fd54f4284,0x44d3f3c20fb00ff5,0x34f3314fbf3fc20f,0x4164f3064f554f42,0x64f3464f364f264f,0x90650805080c00f5,0x9601901901901901,0x4f2864f764f40493,0x64f4b64fa64f2096,0xff64fe64f069590c,0x4f274f10174f1074,0xf544f6574f474f37,0x9874f774f674f064,0x4f0a74f974f65903,0x4fe74fd74fc74fb7,0xf284f184f084ff7,0xd3f379484f384ff2,0x4fcf3f79fe3f7795,0x4f3795584f835341,0x9874f774f674f733,0xf7984f3a969a9998,0x73b84f2743234a84,0xfd84f3c84f994989,0xf8649f84f3131e84,0xf396f00f565094,0x94294f262194f46c,0x494f394f6f20f998,0x3f649694f594f161,0xf2e3ff00f6f00f9c,0xf424f514fdf3f0f3,0x8939164f644f6434,0x4f994f894f794f99,0x4fd94fc94fb94fa9,0x4f1a4f0a4ff94fe9,0x4f5a4f4a4f3a4f2a,0x80505080697a4f6a,0x47202740f20fa93,0xf31018a4f3c00f59,0x30f03030f699a4,0xfa93590703030f07,0xa4f70994f894f794,0x10fca4f3073ba4fa,0x320f636568353860,0x614f004f1f3f3e3f,0x4f643262346534f1,0xa4f3394f6da4f3e6,0x654f6744f36c9b9e,0xb4fb9310b4f36363,0xb4f4b4f3b4f2b4f1,0x10f8b4f7b4f6b4f5,0xf7230f6d3f3230f1,0x1714f104f230f2f3,0xb4f1a94f974f7518,0x4f1ab4f79b4f1c90,0x4fdb4fcb4f1214bb,76301164821417963,0xc4f10c4f41fb4f21,0x40f636210f2c4f1,0x814f204f3f3f4e3f,0xf3c4f13636363613,0x97c4f6c4f5c4f4c4,0x5ac4f839c4f8c4fc,0xcc4f2bc4f7431853,0xa4f3ec4f4dc4f723,0xd4ff84f0d4ffc4f8,0xf38c9010fb92d4f1,0x4f304f84f3f787d3,0x754f844f7634f391,0x3c4f1b93b94fa74f,0xd4f5d4f4d4f73d4f,0x9d4f38d4f77d4f36,0x90d9310fbd4fad4f,0xf40d90d90480540d,0xc94f984f0dd4fcd4,0x3d4f4c4f9b4f1b4f,0x4f0fd4fed4f41424,0xf2e92e4f21e4f0e,0x404f670f28d3f767,0x4f724f670f52a14f,0xd94f7b74f264f273,0x4f72b4f4e4f23e4f,0x6e4f45e4ffd4f25c,0xe4f29e4f8e4f7e4f,0xbe4f48454510f21a,0x510fde4f4142ce4f,0x70f49d3fdc3f570f,0x34f824fb14f504f5,0x4fa84fc74f944f48,0x4fab4f3b4faa4fe9,0x4ffe4fee4f4d4f6c,0x523f4f2f4f1f4f0f,0xf21245f4f4f4f282,0x610f02070610f6f4,0xb4ff94f7020610f0,0xf7f4f0ee4f27c4f4,0xfec3f620f710f8f4,0x604f620f48454ad3,0x4f9f4f4934f1c14f,0x4fb84fd74fa44faf,0xfbb4f15b4fba4f0a,0xcf4fbf4f46d4f5d4,0xf2ef4f1df4f2142,0x704f630f2bd3f363,0x74f044f25281d14f,0xf005f2ff4f1a4f3e,0xf205f105f121fe4,0xf405f305f4845481,0x2805f705f605f505,0xf4cd3f3830f810f,0x54f413e14f804f83,0x47d4f12a4f3f74f8,0x5f905f2825215e4f,0x930f24c05fb05fa0,0x4f904f930f2dd3f7,0x84f364f2a34f1f1,0x5f12716b4f3a4f7,0x29029029e9e05fd,72779219415892009,0x464f954fe44f144f,0x115f015ff05fe64f,0x4a4fc84f8a4f215f,0x2315f408d4f17b4f,0x15f4615f515f415f,0xf4f6e4f020815f7,0x11a0af9d05f1df4f,0x15f1a30f0af9b15f,0xfed3f3b10fa30fc,0x4fa04f5f3f8e3fb1,0x4fd15f1510918102,0x15a4f184fa54f324,0xe4ff15fe15f9d4f,0x12147f4f1f4f7e4f,0x18151c10f11ab15f,0x1e910412125f025f,0xf0d10f03d10fc10f,0x30b54f3344f10d10,0x5f12f4f8e4f06a4f,0x25f5325f660f1a22,0x25f394f525f660f4,0x25ff84f825f725f6,0xf2c25f4b25fa25f9,0xae90af914e25fd25,0xe3ffd3ffc3f660f1,0x4f1124fb04f6f3f9,0x4fc54ff44f444fb3,0x4f7a4fd84f284f56,0x4fad4fcb4f8b4fca,0x4f3f4f9e4f1e4fbd,0x5f0af9e05fef4f8f,34]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 32 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[0,2,969,970,971,972,973,974,975]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [85205046]
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 32) (nx := stop_x_10) (decH stop_P_11 34 [0xd3f0d3f876543210,0xd3f4d3f3d3f2d3f1,0xd3f8d3f7d3f6d3f5,0xd3fcd3fbd3fad3f9,0xe3f0e3ffd3fed3fd,0xe3f4e3f3e3f2e3f1,0x8e3f7e3f6e3f5]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)
def T_raw : Nat := 16131697039201861616
def wit : Circuit := ⟨[⟨.and, [0,2]⟩, ⟨.not, [6]⟩, ⟨.and, [7,5]⟩, ⟨.and, [8,4]⟩, ⟨.or, [9,1]⟩, ⟨.and, [0,4]⟩, ⟨.or, [8,11]⟩, ⟨.and, [10,12]⟩, ⟨.or, [2,3]⟩, ⟨.and, [3,5]⟩, ⟨.or, [11,15]⟩, ⟨.not, [16]⟩, ⟨.and, [17,14]⟩, ⟨.or, [18,13]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 4) (p1 := 44) (p2 := 46) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127286__k14

theorem PEqualNP.Outside.V_meta_127286__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131697039201861616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131697039201861616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127286__k14.upper, PEqualNP.Outside.V_meta_127286__k14.lower⟩
