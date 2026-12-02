import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129890__k13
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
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
theorem tooSmall_direct {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_split_mono {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (h0 : T.testBit 0 = false)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] Tp V)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with hz | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hz g hg)
    obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => hno) (Or.inl h0) correct
    exact excludes hB hm k (by omega) (hTpEq ▸ run)
  · obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
    exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 18374966859414961920
def w1 : Nat := 14757395258967641292
def w2 : Nat := 12297829382473034410
def w3 : Nat := 17361376567555522560
def w4 : Nat := 18446744069414584320
def w5 : Nat := 17361641481138401520
def w6 : Nat := 1085367505901322240
def w7 : Nat := 18446462603027742720
def w8 : Nat := 5787213827046133840
def w9 : Nat := 723578337436019370
def w10 : Nat := 11574251045037015040
def w11 : Nat := 18085043209519168250
def w12 : Nat := 14699973487531969536
def w13 : Nat := 868294004923223244
def w14 : Nat := 9838263505978427528
def w15 : Nat := 18446744073456906480
def w16 : Nat := 13889101254044418048
def w17 : Nat := 11574251045205486250
def w18 : Nat := 922337200464252108
def w19 : Nat := 6510792164482153210
def w20 : Nat := 1152921500311879680
def w21 : Nat := 12659618551106808490
def w22 : Nat := 14757395255531667456
def w23 : Nat := 18446744073456844800
def w24 : Nat := 6148914691152302160
def w25 : Nat := 5832250510525092080
def w26 : Nat := 11574427654092267680
def w27 : Nat := 18432388630850633676
def w28 : Nat := 57421771435671756
def w29 : Nat := 13889313184910721216
def w30 : Nat := 768614333720210090
def w31 : Nat := 47851476196393130
def w32 : Nat := 6872493027072409600
def w33 : Nat := 18084954904991541930
def w34 : Nat := 12297829383820475130
def w35 : Nat := 71776119077928960
def w36 : Nat := 4042322160
def w37 : Nat := 17723071912712929280
def w38 : Nat := 17293822573129236480
def w39 : Nat := 768438411859724970
def w40 : Nat := 18374966855136706560
def w41 : Nat := 47851479048563370
def w42 : Nat := 17294086455919964160
def w43 : Nat := 14699973484109365248
def w44 : Nat := 922337200262873292
def w45 : Nat := 17347865768670265344
def w46 : Nat := 12249977906276641280
def w47 : Nat := 6872493028419850320
def w48 : Nat := 868294004721057792
def w49 : Nat := 13889101254246583500
def w50 : Nat := 18429010054955990784
def w51 : Nat := 18374686483949813760
def w52 : Nat := 11577066524949217450
def w53 : Nat := 18229670572276580352
def w54 : Nat := 723401728380766730
def w55 : Nat := 864915429028580352
def w56 : Nat := 5787125522518507520
def w57 : Nat := 1081144286285725440
def w58 : Nat := 14754016683072998400
def w59 : Nat := 67555029245030640
def w60 : Nat := 70932570320928972
def w61 : Nat := 18229670572478745804
def w62 : Nat := 5787390436101386480
def w63 : Nat := 18446744072277895850
def w64 : Nat := 17361464872083148880
def w65 : Nat := 17361376567555584240
def w66 : Nat := 18422818335611355050
def w67 : Nat := 922126094231669964
def w68 : Nat := 18398611856975790080
def w69 : Nat := 12288259087233755784
def w70 : Nat := 17940239237504338056
def w71 : Nat := 5832161518802698240
def w72 : Nat := 5497994422938029260
def w73 : Nat := 11577066525117033130
def w74 : Nat := 10127624197330734220
def w75 : Nat := 5787390436101345360
def w76 : Nat := 4957412933946328268
def w77 : Nat := 1085367506069793450
def w78 : Nat := 723578337267548160
def w79 : Nat := 17361376563513262080
def w80 : Nat := 6148914689804861440
def w81 : Nat := 18446742978492890880
def w82 : Nat := 17361376567724014330
def w83 : Nat := 67553994426286080
def w84 : Nat := 57421774858276044
def w85 : Nat := 18442520853589524480
def w86 : Nat := 18216159773593488588
def w87 : Nat := 14178532589018825796
def w88 : Nat := 18084767257870336000
def w89 : Nat := 4919131752989213764
def w90 : Nat := 18446463333172183210
def w91 : Nat := 6196766167348039920
def w92 : Nat := 14754016682871619584
def w93 : Nat := 18446744073625336570
def w94 : Nat := 5787125522518528080
def w95 : Nat := 723666641963645690
def w96 : Nat := 791220636389931770
def w97 : Nat := 1084522862180368332
def w98 : Nat := 578862669948815496
def w99 : Nat := 723578340130859690
def w100 : Nat := 9799982325021313024
def w101 : Nat := 6510615555426900570
def w102 : Nat := 13892479829939060940
def w103 : Nat := 11718966712524218914
def w104 : Nat := 15046755948164042832
def w105 : Nat := 6872493028419891440
def w106 : Nat := 8102099357864587376
def w107 : Nat := 66428970692509900
def w108 : Nat := 17072245467975044300
def w109 : Nat := 16915778314696714944
def w110 : Nat := 6727777359618899968
def w111 : Nat := 18446744072109424640
def w112 : Nat := 2863311530
def w113 : Nat := 17940362863843014904
def w114 : Nat := 18377781652132396810
def w115 : Nat := 17654379923751630080
def w116 : Nat := 187647121205930
def w117 : Nat := 280375465148160
def w118 : Nat := 48038393173158570
def w119 : Nat := 940651838447812608
def w120 : Nat := 1130403502186168490
def w121 : Nat := 14736002284559322112
def w122 : Nat := 18375811503388425984
def w123 : Nat := 14754016683073785036
def w124 : Nat := 18429010054956777420
def w125 : Nat := 17072245466694942720
def w126 : Nat := 14974468760147905740
def w127 : Nat := 4223219867320320
def w128 : Nat := 15914838022018846800
def w129 : Nat := 67555025218437360
def w130 : Nat := 17723165732147036160
def w131 : Nat := 18446744073441116160
def w132 : Nat := 71777214277877760
def w133 : Nat := 18446744072648392704
def w134 : Nat := 578937728797297868
def w135 : Nat := 13835269164735971328
def w136 : Nat := 17723165736189296640
def w137 : Nat := 12297829379609722880
def w138 : Nat := 275951648832250
def w139 : Nat := 18432387754677305088
def w140 : Nat := 14757170082422194176
def w141 : Nat := 18158738001956438016
def w142 : Nat := 15987178193492639744
def w143 : Nat := 17351244344564908236
def w144 : Nat := 18226291996382724096
def w145 : Nat := 1152921500327670000
def w146 : Nat := 9982979173465631402
def w147 : Nat := 17361641481306831610
def w148 : Nat := 4665800408420073664
def w149 : Nat := 18442520853841248000
def w150 : Nat := 8138128704647753968
def w151 : Nat := 10344768339775062016
def w152 : Nat := 16915520204342034432
def w153 : Nat := 4611686014132420608
def w154 : Nat := 11574251046552926970
def w155 : Nat := 12442545049960238284
def w156 : Nat := 12153113715019524778
def w157 : Nat := 2497847059733457578
def w158 : Nat := 2815480080018090
def w159 : Nat := 14974468756711931904
def w160 : Nat := 16927529800487840426
def w161 : Nat := 18062436906849446570
def w162 : Nat := 723578341478300410
def w163 : Nat := 6510703859954526890
def w164 : Nat := 17293822573145026800
def w165 : Nat := 6872493028419829760
def w166 : Nat := 13835058058503389184
def w167 : Nat := 67553998452817920
def w168 : Nat := 17365599783380582400
def w169 : Nat := 868294008157031628
def w170 : Nat := 45036686163353760
def w171 : Nat := 11574251046384496880
def w172 : Nat := 9259542123273814144
def w173 : Nat := 12659530246579202730
def w174 : Nat := 16927600444109941482
def w175 : Nat := 12297641735351828480
def w176 : Nat := 18212781197497466880
def w177 : Nat := 18432107379212156928
def w178 : Nat := 17364192047467724970
def w179 : Nat := 6867144785070456780
def w180 : Nat := 17364192391232944890
def w181 : Nat := 18375529955397402402
def w182 : Nat := 14755142875037879364
def w183 : Nat := 6655437188145107024
def w184 : Nat := 17709373389397054788
def w185 : Nat := 6555828160766343930
def w186 : Nat := 5534023219965381836
def w187 : Nat := 6917529023346114560
def w188 : Nat := 6366076496994949336
def w189 : Nat := 6510792164313682000
def w190 : Nat := 12153113714985830536
def w191 : Nat := 17364192047635540650
def w192 : Nat := 922337203685477580
def w193 : Nat := 1152921500327608560
def w194 : Nat := 14902110926454845166
def w195 : Nat := 2815479912202410
def w196 : Nat := 15914838024376868060
def w197 : Nat := 12682136549243660970
def w198 : Nat := 11529215048931781290
def w199 : Nat := 9259400836029612032
def w200 : Nat := 17650807902529930308
def w201 : Nat := 11596769043179110400
def w202 : Nat := 12587260717447442158
def w203 : Nat := 14178457530170343424
def w204 : Nat := 3074316605982386858
def w205 : Nat := 3526372319623704816
def w206 : Nat := 13889101250810609664
def w207 : Nat := 5787213829741015280
def w208 : Nat := 11574427655439708400
def w209 : Nat := 17316604794975047760
def w210 : Nat := 10127694840952835276
def w211 : Nat := 9838263503687778304
def w212 : Nat := 6196766165990113280
def w213 : Nat := 18446462601596108800
def w214 : Nat := 17365598692207165440
def w215 : Nat := 18446462602775101440
def w216 : Nat := 14757395255545037004
def w217 : Nat := 17506321826814554866
def w218 : Nat := 17216961135462248174
def w219 : Nat := 17908837185407744136
def w220 : Nat := 18446473641093696010
def w221 : Nat := 18446650250148948650
def w222 : Nat := 14468034567615334600
def w223 : Nat := 18446727516610621680
def w224 : Nat := 18401706982208700160
def w225 : Nat := 6872211557990727680
def w226 : Nat := 1152640029898506240
def w227 : Nat := 48131851661541290
def w228 : Nat := 72056494543077120
def w229 : Nat := 3746770589515971322
def w230 : Nat := 732585536692857514
def w231 : Nat := 5796221163741925488
def w232 : Nat := 12649766707960545228
def w233 : Nat := 17293822573313456890
def w234 : Nat := 10124316265058192384
def w235 : Nat := 12442545049758072832
def w236 : Nat := 11578474264904335360
def w237 : Nat := 17940309881160137466
def w238 : Nat := 17709279638850895872
def w239 : Nat := 18302028401961074688
def w240 : Nat := 15408315527181914192
def w241 : Nat := 723578338783460090
def w242 : Nat := 18062436906854710010
def w243 : Nat := 11578474265072806570
def w244 : Nat := 17937986853574576128
def w245 : Nat := 16915707121318799872
def w246 : Nat := 11574251045037056160
def w247 : Nat := 11721219096453980842
def w248 : Nat := 15875430923983933520
def w249 : Nat := 3074457343470774954
def w250 : Nat := 5835065306094697210
def w251 : Nat := 14902110923153648298
def w252 : Nat := 768614336404564650
def w253 : Nat := 9982979171309759146
def w254 : Nat := 14612679591480437418
def w255 : Nat := 578862669982509738
def w256 : Nat := 6917529024693555280
def w257 : Nat := 9259400836737051306
def w258 : Nat := 1152921500327608320
def w259 : Nat := 578862672677350058
def w260 : Nat := 9838263506551089834
def w261 : Nat := 17361464872251620090
def w262 : Nat := 15010726601389264976
def w263 : Nat := 12153113714851053568
def w264 : Nat := 70932570320142336
def w265 : Nat := 5787355114290303056
def w266 : Nat := 11718966712658995882
def w267 : Nat := 15046755950319947984
def w268 : Nat := 17723165736189317200
def w269 : Nat := 5787355114290335952
def w270 : Nat := 17361376567723993770
def w271 : Nat := 10091594850547567628
def w272 : Nat := 6555652238905858810
def w273 : Nat := 5832250513209487600
def w274 : Nat := 9259542125160231152
def w275 : Nat := 9838263507864844536
def w276 : Nat := 17721757996317431040
def w277 : Nat := 14467813806296268800
def w278 : Nat := 12610271374108307200
def w279 : Nat := 10088217099286645760
def w280 : Nat := 4669178159680995532
def w281 : Nat := 11574251046384435200
def w282 : Nat := 12252792696309680650
def w283 : Nat := 10127694840885446792
def w284 : Nat := 18374966859163299840
def w285 : Nat := 9857404096456984780
def w286 : Nat := 9838263507123752140
def w287 : Nat := 16927342153366634496
def w288 : Nat := 12297829382304604320
def w289 : Nat := 12297829379778152970
def w290 : Nat := 17216698428347252736
def w291 : Nat := 9982943849498675722
def w292 : Nat := 47851476364167850
def w293 : Nat := 17361376567808163840
def w294 : Nat := 868082074056920076
def w295 : Nat := 14757395257822316680
def w296 : Nat := 3435973836
def w297 : Nat := 17216961134316923562
def w298 : Nat := 1085102592318504960
def w299 : Nat := 14757395258765525184
def w300 : Nat := 11574427654260697770
def w301 : Nat := 12731870419501494448
def w302 : Nat := 3472328296227680304
def w303 : Nat := 17799060269427783426
def w304 : Nat := 2459565876494606882
def w305 : Nat := 578721382704613384
def w306 : Nat := 144680345676153346
def w307 : Nat := 18442521884633399280
def w308 : Nat := 1080880403494997760
def w309 : Nat := 11719107999768421026
def w310 : Nat := 8574984534393648896
def w311 : Nat := 14757320200119158920
def w312 : Nat := 9838338564826909900
def w313 : Nat := 14757382013288497344
def w314 : Nat := 6148820867675914240
def w315 : Nat := 1085086035472220160
def w316 : Nat := 12252792698994076170
def w317 : Nat := 18412967080791375872
def w318 : Nat := 9871608910517829632
def w319 : Nat := 1085086078421893130
def w320 : Nat := 71776849222369450
def w321 : Nat := 18398892232440938240
def w322 : Nat := 18413248040372076424
def w323 : Nat := 6845575888801652480
def w324 : Nat := 6196671613727866880
def w325 : Nat := 18374967589559402410
def w326 : Nat := 18374779942438196480
def w327 : Nat := 18378908608601456640
def w328 : Nat := 18374967735588290508
def w329 : Nat := 18374702976624234240
def w330 : Nat := 18422724877122972330
def w331 : Nat := 12297642465496268970
def w332 : Nat := 14757170958595522764
def w333 : Nat := 47850746051952640
def w334 : Nat := 12249978636421081770
def w335 : Nat := 57420895262343168
def w336 : Nat := 14699974363705298124
def w337 : Nat := 225176545447116
def w338 : Nat := 1098878304954002090
def w339 : Nat := 18446744070762025040
def w340 : Nat := 6158484986391449712
def w341 : Nat := 3746770589347541232
def w342 : Nat := 18380033623745298226
def w343 : Nat := 14737128201646296068
def w344 : Nat := 17144585636821336064
def w345 : Nat := 4210752250
def w346 : Nat := 11574814141019455522
def w347 : Nat := 6510703859954547450
def w348 : Nat := 17348130476094714048
def w349 : Nat := 17365599787591334650
def w350 : Nat := 6655419527239585872
def w351 : Nat := 5835065303242526970
def w352 : Nat := 15625477333024561368
def w353 : Nat := 4249985151015779066
def w354 : Nat := 5208633731585722568
def w355 : Nat := 16059553691864071934
def w356 : Nat := 25333821651681530
def w357 : Nat := 9548761527381918724
def w358 : Nat := 6655419527441730764
def w359 : Nat := 17364755143450165452
def w360 : Nat := 14612767896008063738
def w361 : Nat := 14755142582980103168
def w362 : Nat := 71214045297705164
def w363 : Nat := 723108991999737804
def w364 : Nat := 14612750235102538474
def w365 : Nat := 18398892593229332480
def w366 : Nat := 15046614660919873616
def w367 : Nat := 791132675459689210
def w368 : Nat := 14974415773995368448
def w369 : Nat := 791132331862305450
def w370 : Nat := 5790029306958336250
def w371 : Nat := 792540071802350250
def w372 : Nat := 5764607524381675600
def w373 : Nat := 14974468759945740288
def w374 : Nat := 6510792167176993530
def w375 : Nat := 5832249823330324560
def w376 : Nat := 5836472699589775440
def w377 : Nat := 17365599787422842880
def w378 : Nat := 5791436703316070480
def w379 : Nat := 15987178194840080464
def w380 : Nat := 791132679486241530
def w381 : Nat := 1152921504354201840
def w382 : Nat := 71777218320199920
def w383 : Nat := 11574339349564641360
def w384 : Nat := 11574251045037076720
def w385 : Nat := 11600992263041187840
def w386 : Nat := 9982943851654580874
def w387 : Nat := 11936040213670789120
def w388 : Nat := 723015241453578888
def w389 : Nat := 6872493028588321530
def w390 : Nat := 11574515958619894000
def w391 : Nat := 768614337752005370
def w392 : Nat := 5832426432375050320
def w393 : Nat := 922337200262136000
def w394 : Nat := 1085367505901977770
def w395 : Nat := 6727777360966320128
def w396 : Nat := 6727777360966373584
def w397 : Nat := 17361376567555543120
def w398 : Nat := 1085367506069814010
def w399 : Nat := 17364456274023611130
def w400 : Nat := 18229670568234319872
def w401 : Nat := 18432388626559008768
def w402 : Nat := 14771750698387243008
def w403 : Nat := 9982979174543588090
def w404 : Nat := 18082228416801733360
def w405 : Nat := 18082139425079339520
def w406 : Nat := 6196766168853424810
def w407 : Nat := 17940239237369561088
def w408 : Nat := 17725981216100843520
def w409 : Nat := 10342797506245099400
def w410 : Nat := 5715067922838192128
def w411 : Nat := 15402404187681608960
def w412 : Nat := 5711970896265412420
def w413 : Nat := 345876448026610892
def w414 : Nat := 18302009641510227148
def w415 : Nat := 68961369310167040
def w416 : Nat := 634106824245431500
def w417 : Nat := 17654110543402762240
def w418 : Nat := 576685052809759744
def w419 : Nat := 14180710206157881548
def w420 : Nat := 720856316012199680
def w421 : Nat := 12659337080509235200
def w422 : Nat := 15046614663075745872
def w423 : Nat := 6655437188347256028
def w424 : Nat := 12610359335038549760
def w425 : Nat := 17316428875798958160
def w426 : Nat := 12538283049286168064
def w427 : Nat := 18446744072110080170
def w428 : Nat := 17361464869388308560
def w429 : Nat := 1085367509943644400
def w430 : Nat := 49259216152166570
def w431 : Nat := 12587260717380053674
def w432 : Nat := 17940089119807373312
def w433 : Nat := 18374966857988876800
def w434 : Nat := 10342674360942759816
def w435 : Nat := 15402545749803718080
def w436 : Nat := 6124988953138320640
def w437 : Nat := 5533882482476993740
def w438 : Nat := 6148914692668172970
def w439 : Nat := 11574251042342174720
def w440 : Nat := 14142644529479861316
def w441 : Nat := 768438414544120490
def w442 : Nat := 9259542123981220522
def w443 : Nat := 11577065794804776960
def w444 : Nat := 14738254667348215944
def w445 : Nat := 14467963923993233544
def w446 : Nat := 12659618548243496960
def w447 : Nat := 361789168633774080
def w448 : Nat := 47851478880788650
def w449 : Nat := 11574251045205442560
def w450 : Nat := 4629771061636907072
def w451 : Nat := 11596945995831746800
def w452 : Nat := 4899991162510656512
def w453 : Nat := 4919131751843889152
def w454 : Nat := 12321755117702348800
def w455 : Nat := 5497853135693827148
def w456 : Nat := 11574427651397386240
def w457 : Nat := 6872316418017198080
def w458 : Nat := 14178673876263027908
def w459 : Nat := 5787213825698693120
def w460 : Nat := 12659530243715891200
def w461 : Nat := 4919131755279862988
def w462 : Nat := 14757395256676992068
def w463 : Nat := 13889313181676863488
def w464 : Nat := 1152657617521213440
def w465 : Nat := 12587190073825341102
def w466 : Nat := 11577242446809702570
def w467 : Nat := 13892690936171643084
def w468 : Nat := 12297829383618359022
def w469 : Nat := 12297829379620864170
def w470 : Nat := 14757395255733783564
def w471 : Nat := 13889313185112837324
def w472 : Nat := 17361641477096079360

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3381691970726276846
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s1_QM : List Nat := [1,16,256,4096,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1080581327742238462
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,20,28),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,4,9,10,12,15,23,27],[0,28,31])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16,512,1024,4096,32768,8388608,134217728]
def s2_QM : List Nat := [1,268435456,2147483648]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 9 3 8 19173961 134217727 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3]]
def s3_d_1 : List (List Nat) := [[w1,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w1,w218,w5],[w54,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 1880844493789993498
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16]
def s5_QM : List Nat := [1,4,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w2,w301],[w174,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w2,w218,w5],[w89,w2,w5],[w2,w29,w5],[w302,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 572528838726256626
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false),(12297829382473034410,3,[3,1,2],true),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,0,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(2,0,1)]),(3,[(3,0,1)]),(3,[(0,1,2)]),(2,[(2,0,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,16,32,64,128,256,512,1024]
def s6_QM : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,1,0,8,9,10,11,3,4,5,6,7,12,13,14]]
def s6_d_1 : List (List Nat) := [[w113,w114],[w217,w115],[w5,w303]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 3 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w14,w5,w114],[w304,w5,w115],[w305,w5,w114],[w306,w5,w115]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 3) (nx := s6_x_1) (decHints s6_P 6 [5526339]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w1,w5,w114],[w2,w1,w5,w115],[w54,w1,w5,w114],[w54,w1,w5,w115]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [25923]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 4 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w1,w5,w11,w0],[w54,w2,w1,w5,w0],[w54,w1,w5,w0],[w46,w2,w1,w5,w0],[w31,w2,w1,w5,w0],[w2,w1,w5,w0,w307],[w308,w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 4) (nx := s6_x_3) (decHints s6_P 23 [1837917538354336034,195176017]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 7 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 7) (nx := s6_x_4) (decHints s6_P 23 [1274907183751918048,65020206384896]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 7957419012188434030
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64]
def s7_QM : List Nat := [1,16,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,1]]
def s7_d_1 : List (List Nat) := [[w309,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w26,w2,w1],[w54,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 1080317444951510782
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s8_QM : List Nat := [1,256,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12304021926451391168
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [64,128,512,2048,8192,32768]
def s9_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 543254994464933770
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false),(12297829382473034410,3,[3,2,1],true)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(2,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,128,256,512,1024]
def s10_QM : List Nat := [1,4,16,32,64,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,2,5,4,1,6]]
def s10_d_3 : List (List Nat) := [[w14,w2,w113,w0],[w31,w14,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w14,w2,w5,w0],[w46,w2,w1,w5,w0],[w31,w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 9 [13729158144]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 14 [1576301801849872448,30]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 12451517064844979404
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s11_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 10014469530089851642
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s12_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 4539134736135503614
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s13_QM : List Nat := [1,256,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 15 12 4 16 18764998447377 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 538051486965795578
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (57421771435671756,4,[2,0,4],false) := mkSlice (w := 2) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (4222189076152335,4,[0,4,1],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (11574427654092267680,3,[4,3,1],true) := mkSlice (w := 5) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,4,2,3],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (1229782938247303441,3,[4,2,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (14757395258967641292,6,[2,3,0,4],false) := mkSlice (w := 2) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (12297829382473034410,4,[4,2,3,1],true) := mkSlice (w := 1) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (71777214294589695,5,[2,0,4,1],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (1080880403494997760,4,[0,4,1],false) := mkSlice (w := 8) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(57421771435671756,4,[2,0,4],false),(4222189076152335,4,[0,4,1],false),(11574427654092267680,3,[4,3,1],true),(3689348814741910323,4,[0,4,2,3],false),(1229782938247303441,3,[4,2,3],false),(56294136361779,3,[0,2,3],false),(14699973487531969536,4,[0,2,4],false),(14757395258967641292,6,[2,3,0,4],false),(12297829382473034410,4,[4,2,3,1],true),(12249977906276641280,3,[4,2,1],true),(18374966859414961920,6,[0,1,2,4],false),(17361641481138401520,4,[4,3,0,1],true),(13889313184910721216,3,[4,3,0],true),(281470681808895,4,[0,1,2,3],false),(71777214294589695,5,[2,0,4,1],false),(1080880403494997760,4,[0,4,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1)]),(1,[(0,0,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[]),(6,[]),(7,[(2,0,2)]),(8,[]),(9,[]),(7,[]),(10,[(2,0,3),(0,0,1)]),(11,[]),(12,[]),(1,[]),(13,[]),(10,[(0,0,1)]),(14,[]),(10,[]),(15,[]),(10,[(0,0,3)]),(10,[(2,0,3)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,4,5,6,7,9,11,15,16,17,21,22,25,26],[0,2,8,10,12,13,14,23,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,16,32,64,128,512,2048,32768,65536,131072,2097152,4194304,33554432,67108864]
def s14_QM : List Nat := [1,4,256,1024,4096,8192,16384,8388608,134217728,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 23 23 4095 14 12 4096 (ofL [281543712968705,281543712968705,68736258049]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[15,9,2,11,4,19,3,18,6,13,16,1,5,7,23,24],[14,26,28,25,27,20,10,29,30,32,0,17,31,35,37,39],[8,12,33,34,21,36,22,38,40]]
def s14_d_3 : List (List Nat) := [[w14,w219,w11,w7],[w138,w14,w42,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [251]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w14,w42,w11,w7],[w138,w14,w5,w0,w7],[w14,w5,w0,w7,w220],[w116,w14,w42,w5,w7],[w14,w2,w5,w219,w7],[w138,w2,w1,w42,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 14 [2644934734684818235,78885042]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 6 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w14,w2,w113,w0,w7],[w106,w14,w2,w0,w7],[w310,w14,w2,w5,w7],[w14,w5,w11,w0,w7],[w54,w14,w5,w0,w7],[w14,w5,w0,w7,w221],[w116,w14,w5,w0,w7],[w14,w2,w42,w5,w7],[w2,w222,w5,w0,w7],[w2,w1,w42,w11,w7],[w138,w2,w1,w5,w0,w7],[w2,w1,w5,w0,w7,w220],[w175,w2,w1,w42,w5,w7],[w2,w311,w5,w0,w7],[w116,w2,w1,w42,w5,w7],[w312,w2,w5,w0,w7],[w2,w1,w42,w7,w223],[w2,w313,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 6) (nx := s14_x_4) (decHints s14_P 167 [820255750112028230,1953267444716986548,800345957810580356,1444453807603990964,1239416859147877298,1998220693097188164,1451057664785193796,2926082064336502337,3136390050600880139,2466665455090348210,11004462915688372480,3031822409446601504,5044190570992052542,153]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 18 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w14,w2,w5,w0,w7],[w2,w1,w5,w11,w0,w7],[w54,w2,w1,w5,w0,w7],[w175,w2,w1,w5,w0,w7],[w2,w1,w5,w0,w7,w221],[w116,w2,w1,w5,w0,w7],[w314,w2,w1,w5,w0,w7],[w2,w1,w42,w5,w7],[w2,w1,w5,w0,w7,w223],[w315,w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 18) (nx := s14_x_5) (decHints s14_P 326 [14031047151362138931,7715822168080876208,13005010900539152820,12833993136833148956,78449816069388320,3544669088335790096,6173123852804751376,13186930267498463655,11188253795596391770,11026557244968800324,14033684917831292272,4747252578677103145,10380834735763669348,689159829420529495,11608666629311919447,14727108545801796668,5378108988608414096,1058348004593743906,6151496970772032512,1449631315707043445,257659402756774681,13075480758287467712,13189182068402749530,6603018262126024026,36864]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 10 = s14_d_6.length := rfl
def s14_d_7 : List (List Nat) := [[w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 10) (nx := s14_x_6) (decHints s14_P 26 [12818661486521889715,2188104685200062902,8152351168]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 16782920098433788136
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [8,32,64,128]
def s15_QM : List Nat := [1,2,4,16]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12159904539318724800
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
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
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[1],[]],[6,7,11,13,15],[0,1,2,3,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,2048,8192,32768]
def s16_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,7,8,3,4,5,6,9,10]]
def s16_d_2 : List (List Nat) := [[w67,w46,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 1 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w46,w12,w1,w5],[w28,w46,w1,w5],[w67,w2,w5,w0],[w316,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 1) (nx := s16_x_2) (decHints s16_P 2 [101]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 4 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w46,w1,w5,w0],[w2,w29,w1,w5,w0],[w2,w12,w1,w5,w0],[w28,w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 4) (nx := s16_x_3) (decHints s16_P 13 [1267127850189568]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 4 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 4) (nx := s16_x_4) (decHints s16_P 17 [8187985169561433824,642]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 2301374525774766064
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096]
def s17_QM : List Nat := [1,2,4,8,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2784]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 16764905425042204840
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s18_B s15_B s15_L (by decide +kernel)
def s18_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s18_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [992]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 252200660068466474
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,6,[4,1,2,3],true) := mkSlice (w := 1) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (1229782938247303441,4,[3,4,2],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (57421771435671756,3,[4,0,2],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (361700864190383365,4,[3,4,1],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (67555025218437360,3,[4,0,1],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (71777214294589695,4,[4,0,1,2],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (12297641735351828480,4,[1,2,3],true) := mkSlice (w := 17) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (3689348814741910323,5,[0,3,4,2],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (9838263505978427528,3,[4,2,3],true) := mkSlice (w := 3) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (1085102592571150095,5,[0,3,4,1],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_13 : SliceProp true s19_R s19_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_14 : SliceProp true s19_R s19_T (18446462603027742720,5,[3,1,2,0],true) := mkSlice (w := 16) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_15 : SliceProp true s19_R s19_T (11574427654092267680,3,[4,1,3],true) := mkSlice (w := 5) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_16 : SliceProp true s19_R s19_T (13889313184910721216,4,[3,0,4],false) := mkSlice (w := 6) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_17 : SliceProp true s19_R s19_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,6,[4,1,2,3],true),(6148914691236517205,5,[1,2,3,4],false),(1229782938247303441,4,[3,4,2],false),(57421771435671756,3,[4,0,2],false),(361700864190383365,4,[3,4,1],false),(67555025218437360,3,[4,0,1],false),(71777214294589695,4,[4,0,1,2],false),(12297641735351828480,4,[1,2,3],true),(17361641481138401520,6,[0,1,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(3689348814741910323,5,[0,3,4,2],false),(9838263505978427528,3,[4,2,3],true),(1085102592571150095,5,[0,3,4,1],false),(3472328296227680304,4,[0,3,4],false),(18446462603027742720,5,[3,1,2,0],true),(11574427654092267680,3,[4,1,3],true),(13889313184910721216,4,[3,0,4],false),(868082074056920076,4,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_17
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(0,0,3)]),(8,[(2,0,2),(1,4,3)]),(2,[(2,1,2)]),(9,[(2,0,2),(3,4,3)]),(8,[(2,0,2),(3,4,3)]),(10,[]),(11,[]),(9,[]),(12,[]),(8,[]),(13,[]),(14,[]),(15,[]),(16,[(1,0,1)]),(9,[(1,0,2)]),(8,[(1,0,2)]),(0,[(0,1,3)]),(9,[(2,0,2)]),(17,[(1,0,1)]),(0,[(2,1,3)]),(8,[(2,0,2)]),(0,[(0,1,2)]),(16,[]),(9,[(1,2,3)]),(9,[(3,2,3)]),(17,[]),(8,[(3,2,3)]),(8,[(1,2,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[1]],[1,3,5,8,10,11,12,13,14,15,16,18,19,20,21,22,24,25],[0,2,4,6,7,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,256,1024,2048,4096,8192,16384,32768,65536,262144,524288,1048576,2097152,4194304,16777216,33554432]
def s19_QM : List Nat := [1,4,16,64,128,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 36 36 4095 18 12 4096 (ofL [281543712968705,281543712968705,281543712968705,16781313]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,68719476735]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,2,0,19,7,15,13,4,6,16,17,3,8,5,18,14],[33,32,22,40,30,34,20,25,23,48,43,44,47,28,49,31],[36,39,45,46,53,65,68,50,54,55,58,60,61,41,62,35],[87,88,37,72,21,76,79,51,52,56,59,63,42,64,66,67],[38,24,77,27,86,57,29,95,97,96,98,101,69,73,75,80],[89,90,93,94,9,10,11,12,74,26,78,70,100,108,109,110],[132,133,134,137,141,81,145,102,83,84,85,142,135,138,91,92],[155,160,161,103,136,139,143]]
def s19_d_4 : List (List Nat) := [[w2,w1,w5,w51,w224],[w35,w67,w5,w66,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 2 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w2,w1,w5,w0,w317,w7],[w318,w2,w1,w5,w0,w7],[w2,w1,w5,w0,w224,w7],[w225,w2,w1,w5,w51,w0],[w31,w35,w1,w5,w0,w7],[w67,w5,w0,w66,w7],[w226,w1,w5,w0,w66,w7],[w35,w12,w1,w5,w66,w7],[w28,w35,w1,w5,w66,w7],[w1,w5,w0,w66,w139,w7],[w227,w1,w5,w0,w7],[w35,w2,w1,w5,w0,w68],[w1,w5,w0,w68,w90],[w31,w1,w5,w51,w0,w90],[w31,w35,w1,w5,w0,w90],[w31,w319,w1,w0,w90],[w31,w320,w1,w5,w0,w90],[w31,w1,w5,w51,w0,w68],[w31,w1,w5,w0,w68,w81],[w117,w31,w1,w5,w0,w68],[w31,w35,w1,w5,w0,w68],[w31,w1,w5,w0,w68,w321],[w31,w1,w5,w51,w81],[w31,w227,w1,w5,w0,w7],[w39,w1,w5,w0,w7,w81],[w35,w39,w1,w5,w0,w7],[w67,w2,w5,w0,w7,w81],[w35,w67,w2,w5,w0,w7],[w2,w1,w5,w51,w139,w7],[w35,w2,w1,w5,w139,w7],[w35,w57,w2,w1,w5,w7],[w118,w1,w5,w51,w0,w68],[w118,w35,w1,w5,w0,w7],[w228,w2,w1,w5,w0],[w35,w228,w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 2) (nx := s19_x_4) (decHints s19_P 85 [1237206429698382850,1317375132930852824,2179744083201192977,16462705335861737759,2241419441514168753,1964767579933357180,4734452919089345608,8]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 35 = s19_d_5.length := rfl
def s19_d_6_0 : List (List Nat) := [[w2,w1,w5,w0,w322,w7],[w323,w2,w1,w5,w0,w7],[w225,w2,w1,w5,w0,w7],[w14,w2,w1,w5,w51,w0,w7],[w35,w14,w2,w1,w5,w0,w7],[w31,w1,w5,w0,w7],[w324,w2,w1,w5,w0,w7],[w35,w46,w2,w1,w5,w0,w7],[w29,w1,w5,w0,w66,w7],[w12,w1,w5,w0,w66,w7],[w28,w1,w5,w0,w66,w7],[w140,w1,w5,w0,w66,w7],[w1,w5,w51,w0,w66,w7],[w35,w1,w5,w0,w66,w7],[w2,w1,w5,w0,w90],[w2,w1,w5,w0,w68,w7],[w2,w1,w5,w0,w68],[w31,w2,w1,w5,w51,w0,w7],[w31,w35,w2,w1,w5,w0,w7],[w31,w1,w5,w0,w7,w90],[w31,w1,w5,w0,w90],[w31,w1,w5,w0,w68,w7],[w31,w1,w5,w0,w68],[w31,w1,w5,w51,w0,w7],[w31,w1,w5,w0,w7,w81],[w117,w31,w1,w5,w0,w7],[w31,w35,w1,w5,w0,w7],[w2,w1,w5,w0,w325,w7],[w2,w1,w5,w326,w0,w7],[w2,w29,w1,w5,w51,w0,w7],[w2,w29,w1,w5,w0,w7,w81],[w117,w2,w29,w1,w5,w0,w7],[w35,w2,w29,w1,w5,w0,w7],[w39,w1,w5,w0,w7],[w67,w2,w5,w0,w7],[w226,w2,w1,w5,w0,w7],[w2,w12,w1,w5,w0,w7,w81],[w35,w2,w12,w1,w5,w0,w7],[w2,w1,w5,w0,w327,w7],[w28,w2,w1,w5,w0,w7,w81],[w28,w35,w2,w1,w5,w0,w7],[w2,w1,w5,w0,w139,w7],[w57,w2,w1,w5,w0,w7],[w2,w140,w1,w5,w51,w0,w7],[w35,w2,w140,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0 : LevelN true s19_T 6 s19_d_6_0 := levelStep_fast (nl := 35) (nx := s19_x_5) (decHints s19_P 930 [2329006579590148102,13052881034048598091,13837938404928080740,6154907909326418741,36184049349470758,12260580952004250265,18018798899892098,203211190548327577,16169332256378213915,4937607232605921829,3646413101009608843,1231932719416737827,11318700153784868119,8624810081601551217,2142503830376265483,17384399653855931761,17489741320939417968,8195162774860540768,1202655993425691825,1144460422004021278,1995394853324816632,13236432532104379415,1490991935681282327,16441384929583172488,12773477261605651585,4764883703978988724,12991722875459009352,32334519020177480,16365645516284059140,122723227289124935,2196237719638005248,124376876735734563,12805395781557164846,1953227439781135425,73185830880018948,13005854827276534791,4795423498552245884,16933604998493851138,15295293982860442337,8494071382588785677,16207871066232858718,17998046152161755577,799885650653080736,18178933296148428673,798282833981621380,2182192274153322311,5120949890154859773,5675349738028018731,801320519197656196,9550028451040948491,2306478655851135236,47755601078784304,4620693372841108275,538913053344096736,13158218148915388976,6218516036784054457,13377474549018988457,9081149822707932000,9649347107637559810,1355884658971236365,153123453514672462,8762214022124234070,17620502431839908111,16209665100394483136,156254289278249979,4150799973017416199,6221172277161146938,13890878831848721238,12225397592554479639,2461222914482114406,4192458351995871239,1119593751207508387,6212249634583437635,531391845]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1 : List (List Nat) := [[w2,w1,w5,w0,w328,w7],[w2,w1,w5,w329,w0,w7],[w1,w5,w51,w0,w330,w7],[w118,w2,w1,w5,w51,w0,w7],[w118,w1,w5,w51,w0,w7],[w118,w1,w5,w0,w7],[w35,w2,w1,w5,w51,w0,w7],[w35,w2,w1,w5,w51,w0],[w35,w2,w1,w5,w0,w7],[w2,w1,w5,w51,w0,w81],[w331,w1,w5,w0,w7],[w2,w332,w5,w0,w7],[w2,w1,w5,w51,w0,w7],[w117,w35,w2,w1,w5,w0],[w333,w35,w2,w1,w5,w0,w7],[w35,w334,w2,w1,w5,w0,w7],[w335,w35,w2,w1,w5,w0,w7],[w35,w2,w336,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1 : LevelN true s19_T 6 s19_d_6_1 := levelStep_fast (nl := 35) (nx := s19_x_5) (decHints s19_P 267 [12193027970232754196,8080619044810745513,3596592322195125280,13512003995367060394,4920257910658713643,4907546197850530888,3132271894321018946,179590125637354631,4306646714281971202,2198656238855863236,3718470695047536691,14430738559466517560,1293521771844830271,16383555447265157176,1244085442759040625,2332356511170698801,12202035088386457636,1292585011127006121,296184811062854883,483669027746239490]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6 : List (List Nat) := (s19_d_6_0 ++ s19_d_6_1)
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := (LevelN_append s19_l_6_0 s19_l_6_1)
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 63 = s19_d_6.length := by decide +kernel
def s19_d_7_0 : List (List Nat) := [[w14,w2,w1,w5,w0,w7],[w46,w2,w1,w5,w0,w7],[w1,w5,w0,w66,w7],[w31,w2,w1,w5,w0,w7],[w31,w1,w5,w0,w7],[w175,w2,w1,w5,w0,w7],[w116,w2,w1,w5,w0,w7],[w2,w29,w1,w5,w0,w7],[w2,w12,w1,w5,w0,w7],[w28,w2,w1,w5,w0,w7],[w2,w140,w1,w5,w0,w7],[w337,w2,w1,w5,w0,w7],[w2,w1,w5,w51,w0,w7],[w2,w1,w5,w0,w7,w81],[w117,w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0 : LevelN true s19_T 7 s19_d_7_0 := levelStep_fast (nl := 63) (nx := s19_x_6) (decHints s19_P 826 [2544312856470098,17293875345978556508,5909534184553177601,6805472724851709470,360291071198708844,9615272302347781,1432718498008662064,15815248789767579550,4738880253189651579,4480434222424848308,14145439386727367727,27109902293937699,919611743432384672,153687682384252190,153691805540549154,1214921437873824034,17360791632495013904,2067657004065881248,14351972312293355979,5764642861250306002,4611845037980934224,16222531977643966464,163031680895357750,723390716000403458,2171314463021400073,1360652375460687392,7088777839623922526,5625208217272210016,7617388637367428517,7301921477889516390,2209348398302454501,2748892028169555884,4472608127553041926,7668119326214644092,17754938394101034902,12949454101412144498,17910116109549679541,7378414641600661025,17754938394101246570,2185619711634564482,12949451902355334486,3598573695254508469,16529659815182904587,7306267075429547537,7378883446999509606,6209995899362236719,15254595408797873589,7279547792446583611,7651446894868719205,3535681817423851366,13093008321653695774,3119920596812324403,17505741284138172548,3769470894947322127,7497133333820424987,13655108375990547723,13306046427359087411,6715767214529544882,7880511230513061741,2522898711567194596,3599722818336768783,15077861763525567308,11786944501032756212,3675750187011367411,6139359791760483106,11793295281816482643,16443547271604468019,12875989312291946969,9417792210713906048,58848995]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1 : List (List Nat) := [[w35,w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1 : LevelN true s19_T 7 s19_d_7_1 := levelStep_fast (nl := 63) (nx := s19_x_6) (decHints s19_P 75 [7858515332978445327,12364139573223535979,17786354521903966906,13018578584450927473,13529995548716448847,2264093913326729910,18066822861304542004,9363884595049345971,3]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7 : List (List Nat) := (s19_d_7_0 ++ s19_d_7_1)
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := (LevelN_append s19_l_7_0 s19_l_7_1)
def s19_x_7 := toC16 s19_d_7
theorem s19_n_7 : 16 = s19_d_7.length := rfl
def s19_d_8 : List (List Nat) := [[w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := levelStep_fast (nl := 16) (nx := s19_x_7) (decHints s19_P 42 [5832862087509070428,11960189584304933740,11589200383703797957,14716896755029629469,205]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T : Nat := 12153174703521447936
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s20_B s16_B s16_L (by decide +kernel)
def s20_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[14,15,19,21,31],[3,5,6,7,10,12,17,18,20,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16384,32768,524288,2097152,2147483648]
def s20_QM : List Nat := [8,32,64,128,1024,4096,131072,262144,1048576,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 1023 5 10 1024 1100586419201 1125899906842623 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 : List (List Nat) := [[w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [126944]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 16755888708137836544
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,5,[3,0,1,4],false) := mkSlice (w := 4) s21_B s18_B s18_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,5,[3,0,1,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[13,14,19,23,27,29],[3,5,6,7,9,10,11,12,17,18,21,25])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8192,16384,524288,8388608,134217728,536870912]
def s21_QM : List Nat := [8,32,64,128,512,1024,2048,4096,131072,262144,2097152,33554432]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 4095 6 12 4096 (ofL [281543712968705,1]) (ofL [1152921504606846975,4095]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [1760]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 12159930927597797568
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,26,27),(1,4,6),(2,2,6),(3,19,27),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s22_B s16_B s16_L (by decide +kernel)
def s22_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[6,14,22,27,29],[2,4,11,13,19,21,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [64,16384,4194304,134217728,536870912]
def s22_QM : List Nat := [4,16,2048,8192,524288,2097152,33554432,67108864,268435456,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1023 5 10 1024 1100586419201 1125899906842623 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6 : List (List Nat) := [[w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [131040]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 10014592675392191226
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,29,31),(2,0,4),(3,20,28),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,4,9,13,14,21,22,31],[0,10,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,16,512,8192,16384,2097152,4194304,2147483648]
def s23_QM : List Nat := [1,1024,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 15 8 4 16 286331153 4294967295 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 7993448358971600622
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384]
def s24_QM : List Nat := [1,16,256,4096,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w2,w1,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [2784]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 4539345842368085758
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,22,30),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,2,4,14,15,22,23,25,27,29],[0,24,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,16,16384,32768,4194304,8388608,33554432,134217728,536870912]
def s25_QM : List Nat := [1,16777216,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 10 4 16 73300775185 1099511627775 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [3808]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 2301620816379445232
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,28,29),(1,28,30),(2,0,4),(3,0,8),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,5,[2,3,1,4],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,5,[2,3,1,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[4,8,13,14,15,23,27,28],[0,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,256,8192,16384,32768,8388608,134217728,268435456]
def s26_QM : List Nat := [1,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 15 8 4 16 286331153 4294967295 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w2,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [16352]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 6016584799017958138
def s27_R : List Nat := [0,1,2,3,4,5]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,0,4),(3,21,29),(4,7,23),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (281470681808895,5,[0,2,5,1,3],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (57420895262343168,4,[5,0,2],false) := mkSlice (w := 18) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (18374686483949813760,6,[5,1,2,0],false) := mkSlice (w := 24) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (858980352,4,[0,2,3],false) := mkSlice (w := 16) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (16711680,4,[0,2,1],false) := mkSlice (w := 16) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (14757395258967641292,8,[2,4,5,3,0],false) := mkSlice (w := 2) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (14757170082422194176,6,[5,3,2,0],false) := mkSlice (w := 18) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (18374966859414961920,8,[2,4,5,1,0],false) := mkSlice (w := 8) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (11574427651397386240,4,[1,3,4],true) := mkSlice (w := 37) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (17361641477096079360,6,[0,1,3,4],true) := mkSlice (w := 36) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (18446462598732840960,6,[0,1,3,2],true) := mkSlice (w := 48) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (18446462603027742720,9,[5,1,3,2,0],false) := mkSlice (w := 16) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (3674937296789962752,4,[5,0,2],false) := mkSlice (w := 24) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (14699749187159851008,4,[2,5,0],false) := mkSlice (w := 26) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SliceProp true s27_R s27_T (12297641732488560640,4,[1,2,3],true) := mkSlice (w := 49) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_17 : SliceProp true s27_R s27_T (17361641481138401520,7,[0,1,3,5,4],true) := mkSlice (w := 4) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_18 : SliceProp true s27_R s27_T (14699973487531969536,6,[2,4,5,0],false) := mkSlice (w := 10) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_19 : SliceProp true s27_R s27_T (12297829382473034410,6,[1,3,2,4,5],true) := mkSlice (w := 1) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_20 : SliceProp true s27_R s27_T (18446744069414584320,7,[0,1,3,2,4],true) := mkSlice (w := 32) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_21 : SliceProp true s27_R s27_T (6148914691236517205,5,[2,4,5,1,3],false) := mkSlice (w := 0) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_22 : SliceProp true s27_R s27_T (3689348814741910323,6,[5,0,2,3,4],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_23 : SliceProp true s27_R s27_T (71777214294589695,6,[5,0,2,1,4],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_24 : SliceProp true s27_R s27_T (4294967295,6,[1,3,0,2,4],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_25 : SliceProp true s27_R s27_T (3422604288,4,[0,2,4],false) := mkSlice (w := 10) s27_B s7_B s7_L (by decide +kernel)
def s27_Z : List SliceD := [(281470681808895,5,[0,2,5,1,3],false),(57420895262343168,4,[5,0,2],false),(18374686483949813760,6,[5,1,2,0],false),(858980352,4,[0,2,3],false),(13369548,4,[0,2,4],false),(16711680,4,[0,2,1],false),(14757395258967641292,8,[2,4,5,3,0],false),(14757170082422194176,6,[5,3,2,0],false),(18374966859414961920,8,[2,4,5,1,0],false),(11574427651397386240,4,[1,3,4],true),(17361641477096079360,6,[0,1,3,4],true),(18446462598732840960,6,[0,1,3,2],true),(18446462603027742720,9,[5,1,3,2,0],false),(3674937296789962752,4,[5,0,2],false),(14699749187159851008,4,[2,5,0],false),(855651072,4,[0,2,4],false),(12297641732488560640,4,[1,2,3],true),(17361641481138401520,7,[0,1,3,5,4],true),(14699973487531969536,6,[2,4,5,0],false),(12297829382473034410,6,[1,3,2,4,5],true),(18446744069414584320,7,[0,1,3,2,4],true),(6148914691236517205,5,[2,4,5,1,3],false),(3689348814741910323,6,[5,0,2,3,4],false),(71777214294589695,6,[5,0,2,1,4],false),(4294967295,6,[1,3,0,2,4],false),(3422604288,4,[0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_25
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,3,4),(1,0,1)]),(1,[(2,0,2)]),(1,[]),(2,[(2,0,2)]),(0,[(1,0,1)]),(3,[]),(4,[(0,1,2)]),(3,[(2,1,2)]),(5,[]),(6,[(2,0,4),(0,0,1)]),(7,[]),(8,[(2,0,4),(0,0,1)]),(9,[]),(6,[(0,0,1),(1,0,4)]),(10,[]),(10,[(0,0,3)]),(11,[]),(11,[(0,0,3)]),(10,[(0,0,3),(2,2,3)]),(10,[(0,2,3),(0,0,3)]),(10,[(2,1,3),(0,0,3)]),(10,[(0,0,3),(0,1,3)]),(2,[]),(10,[(0,2,3),(3,4,1)]),(10,[(2,1,3),(3,4,0)]),(12,[]),(10,[(0,1,2),(1,1,2)]),(13,[]),(10,[(1,2,3),(0,4,0)]),(10,[(1,2,3),(0,4,1)]),(10,[(0,1,3),(1,4,2)]),(0,[(0,3,4)]),(10,[(1,1,3),(0,4,0)]),(14,[(1,0,1)]),(15,[(0,1,2)]),(16,[]),(10,[(2,2,3),(3,4,0)]),(17,[]),(6,[]),(6,[(2,0,4)]),(18,[]),(18,[(2,0,3),(0,0,1)]),(18,[(0,0,1),(1,0,3)]),(0,[]),(6,[(1,0,4)]),(8,[(0,0,1),(1,0,4)]),(19,[]),(8,[(1,0,4),(0,5,1)]),(17,[(2,1,4),(3,5,0)]),(8,[(3,0,4),(3,5,1)]),(8,[]),(4,[]),(14,[]),(8,[(0,0,1),(1,5,2)]),(20,[]),(17,[(0,2,4),(3,5,1)]),(10,[(0,2,3)]),(17,[(0,1,4),(3,5,2)]),(17,[(0,0,4)]),(17,[(2,2,4),(3,5,0)]),(17,[(2,1,4),(0,0,4)]),(17,[(0,0,4),(0,1,4)]),(12,[(2,0,3),(3,3,4)]),(2,[(3,2,3)]),(10,[(3,1,3)]),(10,[(1,1,3)]),(10,[(2,1,3)]),(10,[(2,2,3)]),(10,[(0,1,3)]),(21,[]),(6,[(3,0,4),(3,5,1)]),(22,[]),(10,[(0,1,2)]),(10,[(2,1,2)]),(12,[(2,0,3),(0,3,4)]),(7,[(1,0,2)]),(7,[(2,0,2)]),(11,[(2,2,3)]),(6,[(0,0,1),(1,5,2)]),(6,[(3,0,4)]),(10,[(1,2,3)]),(12,[(0,3,4),(3,3,4)]),(12,[(0,3,4),(3,5,0)]),(2,[(0,2,3)]),(7,[(0,2,3)]),(7,[(1,2,3)]),(7,[(3,2,3)]),(2,[(1,0,2)]),(7,[(2,2,3)]),(17,[(0,2,4)]),(6,[(0,0,4),(0,0,1)]),(12,[(0,1,4),(1,5,3)]),(6,[(1,0,4),(0,5,1)]),(12,[(0,2,4),(3,5,3)]),(23,[]),(8,[(2,0,4),(0,0,4)]),(8,[(3,0,4),(2,0,4)]),(24,[]),(18,[(2,0,3)]),(18,[(1,0,3)]),(6,[(0,0,4),(1,0,4)]),(8,[(0,0,4)]),(8,[(1,0,4)]),(12,[(0,1,4),(3,3,4)]),(8,[(3,0,4)]),(21,[(0,3,4)]),(8,[(2,0,4)]),(15,[]),(8,[(1,2,4),(0,5,1)]),(6,[(1,2,4),(0,5,1)]),(18,[(0,0,1)]),(6,[(0,0,1),(3,5,4)]),(12,[(0,1,4),(3,5,3)]),(6,[(0,0,1),(0,5,4)]),(6,[(0,0,1),(1,5,4)]),(8,[(0,0,1),(1,5,4)]),(8,[(0,0,1),(2,5,4)]),(17,[(2,1,4)]),(8,[(0,0,1),(3,5,3)]),(6,[(0,0,1),(3,5,2)]),(6,[(0,0,1),(1,0,2)]),(6,[(2,0,2),(0,0,1)]),(8,[(3,0,4),(0,0,4)]),(6,[(2,0,4),(0,0,4)]),(17,[(0,1,2)]),(17,[(2,1,2)]),(20,[(0,1,2)]),(8,[(0,0,4),(0,2,3)]),(12,[(0,1,2),(2,3,4)]),(12,[(3,3,4),(2,3,4)]),(12,[(0,1,3),(2,3,4)]),(17,[(0,1,4)]),(8,[(0,0,4),(0,0,1)]),(12,[(0,3,4)]),(12,[(2,0,3),(2,3,4)]),(12,[(0,1,2),(3,3,4)]),(18,[(1,0,3),(0,4,1)]),(12,[(3,3,4)]),(12,[(0,1,3),(3,3,4)]),(12,[(2,1,3),(3,3,4)]),(12,[(3,3,4),(3,5,1)]),(12,[(3,3,4),(0,5,1)]),(18,[(3,0,3),(3,4,1)]),(6,[(3,0,4),(2,0,4)]),(12,[(2,3,4),(2,1,3)]),(8,[(2,0,4),(0,2,3)]),(8,[(2,0,4),(3,2,4)]),(12,[(2,0,3)]),(8,[(0,2,3),(1,2,4)]),(25,[(0,0,2)]),(8,[(0,0,1),(3,0,4)]),(8,[(0,2,3),(0,0,1)]),(8,[(0,2,3),(1,0,2)]),(12,[(0,1,2),(0,3,4)]),(6,[(0,0,1),(2,5,4)]),(12,[(0,1,3),(3,5,2)]),(18,[(0,0,1),(1,4,2)]),(25,[(0,1,2)]),(6,[(1,0,2),(0,5,4)]),(6,[(1,0,2),(2,5,4)]),(6,[(1,0,2),(0,5,1)]),(6,[(2,0,2),(1,5,4)]),(6,[(2,0,2),(3,5,4)]),(8,[(2,0,4),(1,5,2)]),(8,[(3,2,4),(3,5,0)]),(8,[(0,0,1),(3,2,4)]),(12,[(0,0,2),(3,5,3)]),(8,[(3,2,4),(0,5,0)]),(8,[(2,0,2),(3,5,4)]),(8,[(2,0,2),(0,0,1)]),(12,[(0,0,1),(3,5,3)]),(10,[(3,2,3)]),(6,[(2,0,4),(1,5,2)]),(2,[(2,2,3)]),(12,[(2,0,4),(3,5,3)]),(12,[(1,3,4),(2,0,3)]),(8,[(0,0,1),(3,5,4)]),(12,[(0,0,3),(3,3,4)]),(12,[(1,0,3),(3,3,4)]),(12,[(2,0,4),(1,5,3)]),(12,[(2,1,3),(0,3,4)]),(8,[(0,0,1),(3,5,2)]),(8,[(0,0,1),(1,0,2)]),(8,[(0,0,1),(0,5,4)]),(12,[(2,0,3),(1,5,4)]),(12,[(2,0,3),(3,5,4)]),(6,[(3,2,4)]),(12,[(0,3,4),(0,1,4)]),(6,[(0,0,4)]),(6,[(0,0,1)]),(12,[(2,2,4),(3,5,3)]),(12,[(0,1,4)]),(12,[(0,3,4),(0,5,1)]),(8,[(0,0,4),(1,0,4)]),(12,[(0,1,3),(0,3,4)]),(18,[(0,0,3)]),(12,[(0,0,1),(0,3,4)]),(12,[(2,3,4)]),(12,[(0,1,2),(1,3,4)]),(25,[]),(6,[(1,2,4)]),(12,[(0,2,3),(3,5,4)]),(12,[(0,1,3)]),(12,[(2,2,3),(3,5,4)]),(8,[(0,2,3)]),(8,[(0,0,1)]),(6,[(1,0,2)]),(6,[(2,0,2)]),(12,[(0,0,2),(3,5,4)]),(8,[(3,2,4)]),(8,[(2,0,2)]),(12,[(2,1,3)]),(8,[(1,0,2),(0,5,4)]),(8,[(1,0,2),(2,5,4)]),(8,[(1,0,2),(0,5,1)]),(8,[(2,0,2),(1,5,4)]),(12,[(2,1,4)]),(12,[(1,3,4)]),(12,[(0,0,4)]),(12,[(2,0,4)]),(8,[(1,2,4)]),(12,[(0,1,2)]),(12,[(0,0,1)]),(12,[(0,0,3)]),(8,[(1,0,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[1,2,1]],[1,3,4,6,7,9,12,13,14,15,17,19,20,21,22,25,27,28,30,34,37,38,39,40,41,44,45,48,50,51,53,54,56,57,60,62],[0,2,8,10,16,18,23,24,26,29,31,42,43,46,47,55,58,59,61,63])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16,64,128,512,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,33554432,134217728,268435456,1073741824,17179869184,137438953472,274877906944,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,1125899906842624,2251799813685248,9007199254740992,18014398509481984,72057594037927936,144115188075855872,1152921504606846976,4611686018427387904]
def s27_QM : List Nat := [1,4,256,1024,65536,262144,8388608,16777216,67108864,536870912,2147483648,4398046511104,8796093022208,70368744177664,140737488355328,36028797018963968,288230376151711744,576460752303423488,2305843009213693952,9223372036854775808]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 225 225 1048575 36 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[12,14,37,5,2,71,54,46,40,27,10,16,38,35,51,97],[94,43,50,8,25,15,22,6,107,34,4,124,69,72,9,11],[13,68,66,78,39,56,52,133,137,23,58,62,111,74,106,147],[188,113,73,189,44,45,70,60,126,65,53,79,101,117,119,232],[131,55,92,233,36,197,225,226,3,255,20,286,49,134,199,21],[282,284,104,185,251,259,354,469,234,258,256,273,29,93,120,176],[181,0,227,240,228,242,363,19,264,263,280,281,297,296,331,340],[47,102,129,205,231,241,245,243,253,266,271,275,277,285,288,290],[302,310,311,318,321,320,329,349,81,662,118,121,128,130,229,230],[235,238,239,362,267,276,270,272,283,287,291,292,295,299,301,307],[312,313,332,59,352,379,382,468,75,613,634,114,157,166,236,237],[346,361,246,370,373,260,262,381,380,269,278,274,289,300,314,315],[347,319,441,328,455,339,377,462,470,496,514,524,562,82,638,186],[202,359,244,17,249,250,372,257,388,392,279,303,306,31,308,435],[322,325,330,335,336,456,342,41,344,351,355,356,376,389,457,463],[464,465,475,488,502,503,554,635,639,692,695,110,135,153,154,191],[200,221,248,247,368,374,261,383,390,393,395]]
def s27_d_2 : List (List Nat) := [[w338,w8,w43],[w229,w69,w3],[w229,w2,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 3 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w91,w2,w92,w3],[w107,w6,w19,w1],[w60,w6,w19,w1],[w44,w10,w0,w93],[w2,w43,w45,w339],[w8,w43,w45,w63],[w230,w6,w8,w12],[w2,w3,w176,w15],[w24,w2,w43,w45],[w340,w2,w43,w3],[w69,w43,w3,w93],[w2,w43,w45,w93],[w2,w45,w176,w15],[w341,w2,w45,w15],[w9,w6,w231,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 3) (nx := s27_x_2) (decHints s27_P 6 [62895346721946383,25329]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 15 = s27_d_3.length := rfl
def s27_d_4_0 : List (List Nat) := [[w25,w2,w58,w3,w23],[w6,w25,w2,w58,w3],[w25,w2,w92,w3,w4],[w91,w2,w1,w3,w85],[w14,w2,w3,w141,w15],[w91,w2,w58,w3,w4],[w101,w2,w12,w177,w4],[w19,w12,w3,w27,w4],[w55,w10,w11,w27,w4],[w6,w10,w12,w11,w27],[w232,w12,w3,w11,w4],[w55,w69,w3,w11,w4],[w55,w2,w45,w11,w4],[w6,w69,w12,w3,w11],[w6,w2,w12,w45,w11],[w19,w1,w178,w0,w4],[w19,w1,w142,w3,w0],[w31,w6,w19,w1,w0],[w18,w19,w2,w0,w4],[w20,w19,w2,w1,w0],[w119,w10,w1,w11,w0],[w120,w10,w1,w11,w0],[w19,w121,w3,w0,w4],[w107,w19,w1,w3,w4],[w6,w19,w1,w108,w0],[w6,w10,w121,w11,w0],[w107,w6,w10,w1,w11],[w19,w1,w3,w342,w4],[w19,w343,w3,w0,w4],[w19,w1,w344,w3,w0],[w6,w19,w1,w61,w0],[w19,w58,w3,w0,w4],[w60,w19,w1,w3,w4],[w18,w19,w11,w0,w4],[w18,w10,w0,w4,w93],[w345,w18,w10,w0,w4],[w20,w10,w1,w233,w0],[w10,w1,w143,w11,w4],[w6,w10,w58,w11,w0],[w60,w6,w10,w1,w11],[w234,w10,w11,w0,w4],[w6,w179,w1,w11,w0],[w6,w235,w1,w11,w0],[w6,w10,w1,w180,w0],[w6,w236,w1,w11,w0],[w6,w10,w1,w11,w122],[w6,w10,w123,w11,w0],[w6,w10,w1,w237,w0],[w6,w10,w1,w11,w124],[w44,w6,w10,w11,w0],[w13,w2,w143,w11,w4],[w13,w57,w69,w11,w4],[w21,w1,w3,w180,w0],[w44,w21,w3,w11,w0],[w6,w346,w1,w11,w0],[w8,w2,w12,w238,w4],[w8,w2,w43,w45,w4],[w8,w12,w45,w33,w4],[w55,w8,w2,w45,w4],[w8,w2,w12,w45,w23],[w6,w8,w2,w12,w45],[w6,w19,w1,w64,w0],[w18,w19,w5,w0,w4],[w9,w47,w1,w65,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_0 : LevelN true s27_T 4 s27_d_4_0 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 14 [1063117682024577807,17601742310460155695,606160]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_1 : List (List Nat) := [[w19,w1,w3,w181,w4],[w19,w182,w3,w0,w4],[w19,w1,w3,w239,w0],[w60,w9,w6,w8,w1],[w6,w347,w1,w3,w0],[w30,w8,w58,w3,w4],[w13,w8,w2,w143,w4],[w44,w47,w2,w3,w0],[w183,w21,w1,w3,w0],[w44,w8,w21,w3,w0],[w230,w6,w8,w1,w0],[w2,w3,w144,w27,w15],[w2,w3,w5,w176,w4],[w24,w2,w43,w3,w27],[w69,w2,w43,w3,w15],[w2,w43,w45,w3,w15],[w2,w43,w45,w15],[w24,w2,w43,w348,w7],[w24,w2,w43,w5,w177],[w55,w2,w5,w184,w4],[w9,w55,w69,w5,w4],[w6,w2,w12,w5,w184],[w9,w6,w69,w12,w5],[w24,w2,w12,w45,w4],[w69,w34,w12,w3,w4],[w2,w34,w12,w45,w4],[w2,w16,w125,w0,w15],[w2,w3,w86,w85,w15],[w145,w2,w1,w3,w85],[w2,w16,w3,w141,w15],[w24,w2,w92,w3,w0],[w2,w22,w240,w3,w0],[w30,w24,w1,w3,w40],[w24,w2,w22,w3,w50],[w24,w146,w22,w3,w0],[w24,w2,w22,w45,w0],[w241,w32,w1,w3,w0],[w18,w10,w147,w0,w4],[w18,w10,w34,w0,w4],[w20,w10,w1,w242,w0],[w44,w10,w11,w0,w4],[w44,w10,w5,w0,w63],[w44,w10,w2,w0,w15],[w44,w10,w21,w5,w0],[w9,w44,w2,w0,w15],[w9,w6,w231,w1,w0],[w13,w2,w143,w5,w23],[w44,w24,w2,w3,w0],[w77,w243,w1,w5,w0],[w21,w1,w3,w349,w0],[w350,w21,w1,w3,w0],[w44,w77,w21,w5,w0],[w44,w21,w3,w0,w93],[w44,w94,w21,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_1 : LevelN true s27_T 4 s27_d_4_1 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 41 [1138074745745422127,18209196055359095028,13597633366756126733,1112404436713432572,1120212687098183928,1085382852078472692,3401191884677092088,57]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4 : List (List Nat) := (s27_d_4_0 ++ s27_d_4_1)
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := (LevelN_append s27_l_4_0 s27_l_4_1)
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 118 = s27_d_4.length := by decide +kernel
def s27_d_5_0 : List (List Nat) := [[w148,w25,w2,w12,w3,w4],[w25,w14,w2,w12,w3,w4],[w25,w2,w12,w1,w37,w4],[w28,w25,w2,w1,w37,w4],[w25,w2,w29,w12,w3,w4],[w25,w2,w16,w12,w3,w4],[w25,w2,w12,w1,w3,w23],[w13,w106,w10,w2,w0,w4],[w6,w25,w10,w2,w1,w0],[w185,w2,w1,w3,w0,w4],[w9,w13,w106,w2,w0,w4],[w9,w6,w25,w2,w1,w0],[w28,w13,w25,w2,w3,w4],[w13,w106,w2,w3,w0,w23],[w28,w25,w2,w1,w3,w23],[w25,w2,w1,w3,w149,w23],[w6,w25,w2,w1,w3,w149],[w25,w2,w1,w3,w85,w4],[w150,w2,w1,w3,w0,w23],[w2,w1,w5,w244,w0,w23],[w14,w46,w12,w3,w11,w4],[w186,w2,w3,w11,w0,w4],[w187,w2,w1,w3,w11,w0],[w95,w2,w1,w70,w0,w4],[w151,w2,w1,w3,w11,w0],[w95,w71,w2,w1,w0,w4],[w19,w14,w1,w3,w0,w4],[w13,w14,w10,w11,w0,w4],[w6,w14,w10,w1,w11,w0],[w6,w351,w2,w1,w3,w0],[w30,w8,w1,w3,w0,w4],[w186,w8,w2,w3,w0,w4],[w8,w187,w2,w1,w3,w0],[w9,w8,w1,w70,w0,w4],[w188,w2,w1,w3,w0,w4],[w8,w151,w2,w1,w3,w0],[w6,w2,w1,w352,w3,w0],[w2,w12,w152,w109,w5,w4],[w2,w12,w152,w5,w4],[w2,w12,w109,w3,w5,w4],[w2,w12,w245,w3,w5,w4],[w71,w2,w1,w3,w40,w15],[w14,w2,w3,w53,w0,w15],[w14,w2,w3,w5,w141,w4],[w91,w2,w1,w3,w40],[w9,w151,w2,w1,w5,w0],[w91,w2,w1,w3,w149,w4],[w101,w2,w12,w27,w7,w4],[w101,w2,w1,w0,w177,w4],[w9,w18,w26,w5,w0,w4],[w9,w20,w26,w1,w5,w0],[w9,w6,w8,w1,w3,w0],[w9,w6,w26,w1,w64,w0],[w9,w6,w246,w1,w5,w0],[w9,w6,w26,w1,w65,w0],[w18,w8,w2,w3,w0,w4],[w20,w8,w2,w1,w3,w0],[w6,w8,w17,w1,w3,w0],[w19,w12,w1,w3,w0,w4],[w55,w10,w1,w11,w0,w4],[w10,w16,w12,w11,w0,w4],[w10,w12,w3,w11,w27,w4],[w6,w10,w12,w1,w11,w0],[w56,w12,w3,w11,w27,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 118) (nx := s27_x_4) (decHints s27_P 52 [13199981217367509564,17920644025984988616,1240171402442961751,5040525871379167408,3765022120031633291,17874614246428439567,445669423886180194]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w353,w2,w1,w3,w0,w4],[w153,w2,w1,w3,w11,w0],[w247,w1,w3,w11,w0,w4],[w55,w2,w3,w11,w27,w4],[w96,w2,w12,w1,w3,w4],[w2,w16,w12,w38,w11,w4],[w6,w2,w12,w3,w11,w27],[w9,w19,w1,w3,w0,w4],[w9,w6,w10,w1,w11,w0],[w19,w32,w2,w1,w3,w0],[w6,w19,w10,w2,w1,w0],[w31,w19,w1,w3,w0,w4],[w19,w2,w16,w1,w0,w4],[w13,w19,w2,w1,w0,w4],[w6,w19,w2,w1,w3,w0],[w6,w19,w2,w1,w0],[w32,w154,w2,w1,w3,w0],[w95,w32,w2,w1,w3,w0],[w10,w1,w178,w11,w0,w4],[w10,w1,w142,w3,w11,w0],[w31,w57,w10,w1,w11,w4],[w31,w6,w10,w1,w11,w0],[w18,w10,w2,w11,w0,w4],[w20,w10,w2,w1,w11,w0],[w78,w6,w10,w1,w11,w0],[w6,w10,w2,w1,w82,w0],[w19,w1,w108,w3,w0,w4],[w10,w121,w3,w11,w0,w4],[w107,w10,w1,w3,w11,w4],[w6,w10,w1,w108,w11,w0],[w72,w19,w1,w3,w0,w4],[w6,w72,w10,w1,w11,w0],[w19,w32,w1,w3,w0],[w13,w19,w10,w1,w0,w4],[w6,w19,w10,w1,w0],[w354,w19,w1,w3,w0,w4],[w19,w1,w355,w3,w0,w4],[w356,w19,w1,w3,w0,w4],[w19,w357,w1,w3,w0,w4],[w19,w1,w3,w61,w0,w4],[w13,w19,w1,w3,w0,w4],[w19,w1,w3,w0,w27,w4],[w28,w19,w1,w3,w0,w4],[w6,w19,w1,w3,w0],[w32,w10,w154,w1,w3,w0],[w13,w32,w10,w1,w11,w0],[w18,w10,w1,w11,w0,w4],[w18,w10,w11,w0,w4],[w20,w10,w1,w11,w0],[w28,w10,w1,w38,w11,w4],[w358,w1,w3,w11,w0,w4],[w6,w10,w1,w11,w61,w0],[w10,w58,w3,w11,w0,w4],[w60,w10,w1,w3,w11,w4],[w155,w1,w3,w11,w0,w4],[w13,w6,w10,w1,w11,w0],[w13,w155,w1,w11,w0,w4],[w10,w155,w1,w11,w0,w4],[w10,w102,w1,w11,w0,w4],[w13,w10,w11,w0,w27,w4],[w28,w13,w10,w11,w0,w4],[w179,w1,w3,w11,w0,w4],[w97,w10,w1,w11,w0,w4],[w6,w10,w1,w11,w0,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 118) (nx := s27_x_4) (decHints s27_P 116 [15129214573899943931,7633745335704483423,12330304616777906735,17296689031918062256,3420478692763840386,16179728642530583291,17928717931208121842,14959261550923915106,17501176902900748793,4577908743691303833,14979249020954807805,1129029162905881082,2304623655039532990,14046738781063593918,9214641363750992847,15203202239387652860,18157343783094308080,14430620335679]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w10,w1,w359,w11,w0,w4],[w28,w6,w10,w1,w11,w0],[w6,w10,w1,w3,w82,w0],[w48,w6,w10,w1,w11,w0],[w6,w10,w1,w126,w11,w0],[w127,w6,w10,w1,w11,w0],[w6,w10,w49,w1,w11,w0],[w6,w10,w1,w82,w0],[w9,w18,w2,w11,w0,w4],[w9,w20,w2,w1,w11,w0],[w9,w6,w17,w1,w11,w0],[w9,w6,w2,w1,w82,w0],[w56,w58,w3,w11,w0,w4],[w60,w56,w1,w3,w11,w4],[w232,w1,w3,w11,w0,w4],[w97,w56,w1,w11,w0,w4],[w6,w56,w1,w3,w82,w0],[w96,w57,w2,w1,w3,w4],[w13,w2,w3,w11,w50,w4],[w96,w2,w3,w86,w0,w4],[w96,w18,w2,w3,w0,w4],[w96,w20,w2,w1,w3,w0],[w96,w6,w2,w1,w3,w0],[w20,w2,w3,w11,w86,w0],[w18,w20,w2,w3,w11,w0],[w95,w18,w2,w3,w0,w4],[w18,w6,w2,w3,w11,w0],[w20,w2,w1,w233,w3,w0],[w95,w20,w2,w1,w3,w0],[w52,w16,w1,w11,w0,w4],[w28,w13,w2,w38,w11,w4],[w6,w2,w1,w3,w11,w50],[w110,w2,w1,w3,w11,w0],[w188,w103,w1,w3,w0,w4],[w110,w103,w1,w3,w11,w0],[w13,w52,w1,w11,w0,w4],[w95,w52,w1,w3,w0,w4],[w6,w52,w1,w3,w11,w0],[w13,w57,w2,w11,w27,w4],[w48,w21,w1,w3,w11,w0],[w21,w49,w1,w3,w11,w0],[w6,w21,w1,w3,w82,w0],[w21,w1,w3,w82,w0],[w95,w6,w21,w1,w3,w0],[w6,w189,w2,w1,w3,w0],[w6,w17,w1,w3,w82,w0],[w6,w189,w17,w1,w3,w0],[w95,w6,w17,w1,w3,w0],[w6,w73,w1,w3,w11,w0],[w6,w2,w1,w3,w180,w0],[w6,w156,w1,w3,w11,w0],[w6,w2,w1,w3,w11,w122],[w6,w2,w123,w3,w11,w0],[w6,w2,w1,w3,w237,w0],[w6,w2,w1,w3,w11,w124],[w44,w6,w2,w3,w11,w0],[w6,w94,w1,w3,w82,w0],[w120,w2,w1,w3,w11,w0],[w119,w2,w1,w3,w11,w0],[w6,w190,w1,w3,w11,w0],[w6,w2,w58,w3,w11,w0],[w60,w6,w2,w1,w3,w11],[w6,w2,w360,w1,w3,w0],[w6,w69,w1,w3,w11,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 118) (nx := s27_x_4) (decHints s27_P 84 [18378952713377804288,17591021596976193511,22435514599513858,12730363307060472595,17635251435674204986,17073156873523297028,12738464530555072591,1508718015699582474,18185522081302315487,18064126160506158850,6916353641910321015,6]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w6,w2,w1,w45,w11,w0],[w97,w6,w2,w1,w11,w0],[w8,w2,w361,w37,w0,w4],[w362,w8,w2,w1,w37,w4],[w8,w2,w12,w37,w27,w4],[w8,w2,w1,w238,w0,w4],[w363,w8,w2,w1,w0,w4],[w19,w74,w1,w3,w0,w4],[w8,w364,w1,w3,w0,w4],[w2,w1,w248,w3,w0,w4],[w157,w8,w1,w3,w0,w4],[w8,w2,w43,w3,w27,w4],[w8,w12,w3,w33,w27,w4],[w9,w8,w12,w3,w27,w4],[w249,w8,w1,w3,w0,w4],[w153,w8,w2,w1,w3,w0],[w55,w8,w2,w3,w27,w4],[w30,w8,w12,w1,w3,w4],[w8,w2,w16,w12,w38,w4],[w8,w2,w12,w3,w27,w23],[w6,w8,w2,w12,w3,w27],[w6,w2,w1,w128,w3,w0],[w41,w250,w1,w3,w0,w4],[w8,w1,w3,w191,w0,w4],[w158,w8,w1,w3,w0,w4],[w41,w8,w1,w3,w0,w365],[w41,w6,w8,w1,w3,w0],[w8,w1,w251,w3,w0,w4],[w2,w1,w366,w3,w0,w4],[w252,w8,w1,w3,w0,w4],[w192,w8,w2,w3,w0,w4],[w6,w8,w2,w1,w53,w0],[w8,w2,w92,w3,w0,w4],[w183,w2,w1,w3,w0,w4],[w8,w73,w1,w3,w0,w4],[w8,w253,w1,w3,w0,w4],[w30,w8,w1,w3,w40,w4],[w8,w2,w22,w3,w50,w4],[w47,w2,w22,w1,w3,w0],[w19,w1,w3,w64,w0,w4],[w9,w6,w19,w1,w5,w0],[w9,w18,w8,w5,w0,w4],[w9,w20,w8,w1,w5,w0],[w367,w8,w1,w3,w0,w4],[w9,w8,w1,w368,w3,w0],[w129,w9,w6,w8,w1,w0],[w9,w6,w8,w1,w64,w0],[w9,w6,w47,w1,w5,w0],[w9,w6,w8,w1,w65,w0],[w47,w2,w1,w3,w65,w0],[w193,w8,w2,w1,w3,w0],[w9,w8,w32,w1,w3,w0],[w9,w6,w8,w10,w1,w0],[w32,w47,w2,w1,w3,w0],[w8,w32,w17,w1,w3,w0],[w18,w8,w10,w2,w0,w4],[w20,w8,w10,w2,w1,w0],[w6,w47,w10,w2,w1,w0],[w6,w8,w10,w17,w1,w0],[w369,w8,w1,w3,w0,w4],[w8,w1,w3,w33,w50,w4],[w18,w8,w3,w33,w0,w4],[w20,w8,w1,w3,w33,w0],[w8,w58,w3,w33,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 118) (nx := s27_x_4) (decHints s27_P 61 [16137240996344193019,1103927539758135824,5707783922794230852,1364924065693692674,16216897181646852319,12376734409975398896,1391519053733961643,18108890584855393103,37030461696]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w60,w8,w1,w3,w33,w4],[w8,w254,w1,w3,w0,w4],[w8,w1,w159,w3,w33,w0],[w8,w1,w45,w33,w0,w4],[w97,w8,w1,w33,w0,w4],[w6,w47,w1,w3,w33,w0],[w9,w6,w19,w2,w1,w0],[w9,w8,w1,w178,w0,w4],[w9,w8,w1,w142,w3,w0],[w31,w9,w6,w8,w1,w0],[w9,w18,w8,w2,w0,w4],[w9,w20,w8,w2,w1,w0],[w9,w6,w47,w2,w1,w0],[w9,w6,w8,w17,w1,w0],[w98,w19,w1,w3,w0,w4],[w19,w1,w194,w3,w0,w4],[w195,w19,w1,w3,w0,w4],[w19,w87,w1,w3,w0,w4],[w78,w19,w1,w3,w0,w4],[w19,w1,w3,w130,w0,w4],[w9,w19,w1,w3,w0,w23],[w9,w6,w19,w1,w3,w0],[w19,w1,w196,w3,w0,w4],[w6,w8,w19,w1,w3,w0],[w9,w188,w1,w3,w0,w4],[w9,w370,w1,w3,w0,w4],[w9,w8,w1,w3,w181,w4],[w9,w8,w182,w3,w0,w4],[w9,w8,w1,w3,w239,w0],[w9,w189,w1,w3,w0,w4],[w9,w8,w1,w3,w50,w4],[w9,w18,w8,w3,w0,w4],[w9,w20,w8,w1,w3,w0],[w9,w6,w8,w1,w61,w0],[w9,w8,w58,w3,w0,w4],[w60,w9,w8,w1,w3,w4],[w9,w8,w1,w159,w3,w0],[w83,w9,w6,w8,w1,w0],[w371,w8,w1,w3,w0,w4],[w255,w8,w1,w3,w0,w4],[w9,w47,w1,w3,w0,w4],[w9,w6,w47,w1,w3,w0],[w9,w6,w94,w1,w3,w0],[w8,w1,w160,w3,w50,w4],[w18,w8,w3,w161,w0,w4],[w20,w8,w1,w3,w161,w0],[w30,w8,w3,w86,w0,w4],[w30,w18,w8,w3,w0,w4],[w30,w57,w8,w1,w3,w4],[w30,w8,w1,w3,w0,w131],[w30,w20,w8,w1,w3,w0],[w30,w185,w1,w3,w0,w4],[w8,w185,w1,w3,w0,w4],[w28,w30,w8,w1,w3,w4],[w30,w8,w1,w3,w149,w4],[w30,w8,w1,w3,w0,w23],[w30,w6,w8,w1,w3,w0],[w132,w30,w8,w1,w3,w4],[w13,w8,w2,w3,w50,w4],[w8,w2,w1,w3,w50,w133],[w20,w8,w2,w3,w86,w0],[w18,w8,w2,w3,w0,w131],[w18,w20,w8,w2,w3,w0],[w18,w8,w2,w64,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 118) (nx := s27_x_4) (decHints s27_P 46 [18027808119734338847,17839285525027463107,139639702751293252,18090782977885667499,8055249917255225102,12369981355788844976,19220984174551519]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_5 : List (List Nat) := [[w18,w8,w2,w3,w0,w23],[w18,w6,w8,w2,w3,w0],[w256,w2,w1,w3,w0,w4],[w8,w257,w1,w3,w0,w4],[w20,w256,w2,w1,w3,w0],[w20,w372,w2,w1,w3,w0],[w20,w8,w197,w1,w3,w0],[w20,w8,w198,w1,w3,w0],[w20,w8,w2,w1,w64,w0],[w28,w13,w8,w2,w38,w4],[w8,w2,w1,w3,w50,w23],[w258,w8,w2,w1,w3,w0],[w8,w2,w1,w373,w3,w0],[w6,w8,w2,w1,w3,w50],[w8,w110,w2,w1,w3,w0],[w259,w8,w1,w3,w0,w4],[w13,w57,w8,w2,w27,w4],[w99,w6,w8,w1,w3,w0],[w99,w374,w1,w3,w0,w4],[w8,w2,w58,w3,w0,w23],[w60,w8,w2,w1,w3,w23],[w375,w2,w1,w3,w0,w23],[w8,w146,w1,w3,w0,w23],[w8,w2,w1,w45,w0,w23],[w97,w8,w2,w1,w0,w23],[w6,w47,w2,w1,w3,w0],[w44,w8,w2,w3,w0,w4],[w6,w376,w2,w1,w3,w0],[w6,w8,w260,w1,w3,w0],[w6,w8,w2,w1,w377,w0],[w6,w47,w2,w1,w64,w0],[w6,w47,w21,w1,w3,w0],[w47,w21,w1,w3,w0],[w6,w47,w17,w1,w3,w0],[w48,w47,w2,w1,w3,w0],[w47,w2,w49,w1,w3,w0],[w48,w8,w21,w1,w3,w0],[w8,w21,w49,w1,w3,w0],[w6,w94,w17,w1,w3,w0],[w6,w8,w1,w3,w261,w0],[w6,w17,w1,w3,w261,w0],[w6,w8,w17,w1,w64,w0],[w6,w183,w2,w1,w3,w0],[w6,w8,w73,w1,w3,w0],[w6,w378,w2,w1,w3,w0],[w6,w8,w156,w1,w3,w0],[w6,w8,w2,w1,w3,w122],[w6,w8,w2,w123,w3,w0],[w6,w8,w2,w1,w3,w124],[w44,w6,w8,w2,w3,w0],[w120,w8,w2,w1,w3,w0],[w119,w8,w2,w1,w3,w0],[w6,w8,w2,w58,w3,w0],[w60,w6,w8,w2,w1,w3],[w6,w8,w146,w1,w3,w0],[w6,w8,w2,w1,w45,w0],[w97,w6,w8,w2,w1,w0],[w39,w62,w1,w3,w0,w4],[w39,w57,w10,w1,w5,w4],[w39,w6,w10,w1,w5,w0],[w2,w1,w262,w3,w0,w4],[w2,w3,w5,w144,w27,w4],[w2,w1,w3,w144,w0,w15],[w24,w2,w43,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_5 : LevelN true s27_T 5 s27_d_5_5 := levelStep_fast (nl := 118) (nx := s27_x_4) (decHints s27_P 56 [18271630597935264819,14615723259600662,18343688146098118675,17915189519483789075,10032368362185876243,5703524219094896435,10030236771178574594,1359]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_6 : List (List Nat) := [[w2,w43,w3,w27,w15],[w24,w2,w43,w5,w27,w7],[w55,w10,w2,w5,w27,w4],[w6,w10,w2,w12,w5,w27],[w9,w18,w2,w5,w0,w4],[w9,w153,w2,w1,w5,w0],[w9,w55,w2,w5,w27,w4],[w9,w6,w2,w12,w5,w27],[w55,w2,w3,w5,w27,w23],[w30,w2,w16,w12,w5,w4],[w24,w2,w12,w3,w27,w4],[w2,w34,w12,w3,w27,w4],[w2,w22,w1,w379,w3,w0],[w41,w24,w1,w3,w40,w0],[w2,w1,w104,w142,w3,w0],[w6,w2,w1,w104,w3,w0],[w10,w1,w5,w191,w0,w4],[w158,w6,w2,w1,w5,w0],[w41,w6,w10,w1,w5,w0],[w380,w2,w1,w3,w0,w4],[w59,w381,w2,w1,w3,w0],[w84,w24,w2,w1,w3,w0],[w2,w16,w125,w5,w0,w4],[w6,w2,w1,w125,w5,w0],[w2,w1,w125,w3,w0,w15],[w48,w10,w2,w1,w0,w15],[w10,w2,w16,w22,w0,w15],[w105,w2,w22,w1,w3,w0],[w9,w192,w2,w5,w0,w4],[w9,w20,w2,w1,w5,w0],[w9,w48,w2,w1,w0,w15],[w9,w2,w16,w22,w0,w15],[w9,w24,w22,w1,w3,w0],[w382,w2,w1,w3,w0,w85],[w6,w263,w2,w1,w5,w0],[w2,w3,w5,w86,w85,w4],[w2,w16,w3,w53,w0,w15],[w2,w16,w3,w5,w141,w4],[w28,w2,w3,w53,w0,w15],[w21,w1,w3,w5,w53,w0],[w24,w2,w1,w3,w53,w0],[w2,w92,w3,w0,w85,w15],[w2,w92,w3,w0,w15],[w264,w2,w1,w3,w53,w15],[w265,w266,w1,w3,w0,w4],[w48,w24,w2,w1,w3,w0],[w30,w2,w1,w3,w40,w15],[w24,w2,w16,w22,w3,w0],[w2,w22,w3,w50,w15],[w145,w2,w1,w3,w40],[w83,w24,w2,w1,w3,w40],[w24,w2,w22,w3,w0,w27],[w28,w24,w2,w22,w3,w0],[w9,w6,w10,w1,w0,w15],[w9,w6,w10,w1,w64,w0],[w9,w6,w10,w1,w65,w0],[w9,w6,w62,w1,w5,w0],[w9,w105,w1,w3,w0,w4],[w162,w10,w1,w3,w0,w4],[w32,w105,w2,w1,w3,w0],[w62,w32,w17,w1,w3,w0],[w6,w105,w10,w2,w1,w0],[w6,w62,w10,w17,w1,w0],[w2,w121,w3,w5,w0,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_6 : LevelN true s27_T 5 s27_d_5_6 := levelStep_fast (nl := 118) (nx := s27_x_4) (decHints s27_P 147 [2951352683954221231,12696174707350948659,1215747374791728636,17487273897511025850,16085437595524444032,5733838192479515953,1156030068631230197,5259939980690671860,1004737276111242271,16126043347526585090,14643160090296382129,2157658543824353359,6412757735667982171,16074177422168240107,16938868590717482161,5722700683366075275,16094441729447666937,4518010590720622096,16216885275454738655,2093919550553776107,8715002653221833611,17789230628179146063,42]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_7 : List (List Nat) := [[w107,w2,w1,w3,w5,w111],[w32,w10,w34,w1,w3,w0],[w75,w32,w17,w1,w3,w0],[w163,w383,w1,w3,w0,w4],[w6,w10,w1,w65,w33,w0],[w18,w62,w2,w5,w0,w4],[w18,w10,w5,w11,w0,w4],[w54,w18,w10,w5,w0,w4],[w18,w10,w5,w0,w4,w63],[w112,w18,w10,w5,w0,w4],[w18,w10,w2,w0,w4,w15],[w36,w18,w10,w2,w0,w4],[w20,w10,w2,w1,w0,w15],[w20,w10,w197,w1,w5,w0],[w20,w198,w10,w1,w5,w0],[w20,w10,w2,w1,w164,w0],[w20,w62,w2,w1,w5,w0],[w10,w34,w16,w1,w0,w4],[w234,w10,w2,w5,w0,w4],[w13,w10,w34,w1,w0,w4],[w165,w384,w2,w1,w3,w0],[w6,w105,w2,w1,w3,w0],[w6,w10,w34,w1,w3,w0],[w6,w62,w17,w1,w3,w0],[w6,w10,w2,w58,w5,w0],[w60,w6,w10,w2,w1,w5],[w44,w10,w2,w5,w0,w4],[w10,w2,w49,w1,w0,w15],[w6,w385,w2,w1,w5,w0],[w6,w260,w10,w1,w5,w0],[w48,w10,w21,w1,w5,w0],[w10,w21,w49,w1,w5,w0],[w6,w10,w21,w1,w65,w0],[w9,w6,w17,w1,w5,w0],[w6,w10,w17,w1,w65,w0],[w6,w75,w10,w17,w1,w0],[w6,w2,w235,w1,w5,w0],[w6,w10,w73,w1,w5,w0],[w6,w236,w2,w1,w5,w0],[w6,w10,w156,w1,w5,w0],[w6,w10,w2,w1,w5,w122],[w6,w10,w2,w123,w5,w0],[w6,w10,w2,w1,w5,w124],[w44,w6,w10,w2,w5,w0],[w6,w10,w2,w121,w5,w0],[w107,w6,w10,w2,w1,w5],[w120,w10,w2,w1,w5,w0],[w119,w10,w2,w1,w5,w0],[w6,w10,w2,w1,w267,w0],[w193,w10,w2,w1,w5,w0],[w6,w386,w10,w1,w5,w0],[w6,w179,w2,w1,w5,w0],[w241,w10,w1,w3,w0,w4],[w9,w6,w52,w1,w5,w0],[w163,w1,w3,w64,w0,w4],[w9,w18,w2,w5,w0,w23],[w9,w18,w6,w2,w5,w0],[w9,w13,w2,w5,w50,w4],[w9,w258,w2,w1,w5,w0],[w9,w6,w2,w1,w5,w50],[w9,w20,w2,w5,w86,w0],[w9,w18,w2,w5,w0,w131],[w9,w18,w20,w2,w5,w0],[w9,w18,w2,w64,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_7 : LevelN true s27_T 5 s27_d_5_7 := levelStep_fast (nl := 118) (nx := s27_x_4) (decHints s27_P 68 [11673247658901793521,14048769991356334559,10384735256183344910,17847682847815692288,2301603413138612019,3008469974916596,3455381724806973791,10518894740466792176,12674238496403355519,293190996790]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_8 : List (List Nat) := [[w9,w18,w2,w0,w4,w15],[w36,w9,w18,w2,w0,w4],[w9,w20,w2,w1,w0,w15],[w9,w20,w2,w1,w64,w0],[w9,w20,w2,w1,w164,w0],[w9,w6,w24,w1,w3,w0],[w162,w6,w2,w1,w3,w0],[w9,w6,w75,w1,w3,w0],[w9,w6,w190,w1,w5,w0],[w9,w6,w2,w58,w5,w0],[w60,w9,w6,w2,w1,w5],[w9,w17,w1,w65,w0,w4],[w9,w6,w17,w1,w0,w15],[w9,w44,w2,w5,w0,w4],[w9,w2,w49,w1,w0,w15],[w255,w6,w2,w1,w5,w0],[w9,w6,w2,w1,w268,w0],[w9,w77,w17,w1,w5,w0],[w9,w119,w2,w1,w5,w0],[w9,w6,w2,w1,w5,w181],[w9,w6,w2,w182,w5,w0],[w9,w6,w387,w1,w5,w0],[w9,w6,w21,w1,w64,w0],[w9,w6,w21,w1,w65,w0],[w9,w6,w17,w1,w64,w0],[w9,w6,w17,w1,w65,w0],[w9,w6,w17,w1,w147,w0],[w9,w6,w75,w17,w1,w0],[w9,w6,w75,w1,w5,w0],[w9,w6,w73,w1,w5,w0],[w9,w6,w156,w1,w5,w0],[w9,w6,w2,w1,w5,w122],[w9,w6,w2,w123,w5,w0],[w9,w6,w2,w1,w5,w124],[w9,w44,w6,w2,w5,w0],[w9,w120,w2,w1,w5,w0],[w9,w6,w2,w1,w267,w0],[w9,w193,w2,w1,w5,w0],[w388,w6,w2,w1,w5,w0],[w6,w2,w1,w5,w184,w0],[w9,w6,w69,w1,w5,w0],[w9,w389,w1,w3,w0,w4],[w165,w2,w1,w3,w65,w0],[w6,w17,w390,w1,w3,w0],[w28,w30,w13,w2,w5,w4],[w2,w1,w240,w3,w0,w4],[w30,w24,w1,w3,w0,w4],[w391,w2,w1,w3,w0,w4],[w18,w24,w2,w3,w0,w4],[w18,w2,w34,w3,w0,w4],[w20,w24,w2,w1,w3,w0],[w20,w2,w34,w1,w3,w0],[w20,w392,w2,w1,w3,w0],[w20,w2,w1,w3,w242,w0],[w28,w13,w2,w38,w5,w23],[w24,w2,w1,w3,w50,w4],[w393,w145,w2,w3,w0,w4],[w2,w34,w1,w3,w50,w4],[w269,w110,w2,w1,w3,w0],[w394,w52,w2,w1,w5,w0],[w395,w2,w1,w3,w5,w0],[w396,w2,w1,w3,w0,w4],[w52,w34,w1,w3,w0,w4],[w13,w57,w2,w5,w27,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_8 : LevelN true s27_T 5 s27_d_5_8 := levelStep_fast (nl := 118) (nx := s27_x_4) (decHints s27_P 63 [3458887457052535603,17296984893189004788,12734102768802919305,3330709938039357498,5695799586415571948,11887532791545732598,10013911238949419343,9299362650289730991,37301788145]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_9 : List (List Nat) := [[w6,w24,w17,w1,w3,w0],[w6,w154,w2,w1,w3,w0],[w6,w17,w34,w1,w3,w0],[w6,w17,w154,w1,w3,w0],[w6,w75,w17,w1,w3,w0],[w44,w2,w3,w0,w15],[w24,w2,w49,w1,w3,w0],[w17,w21,w1,w3,w65,w0],[w73,w21,w1,w3,w5,w0],[w44,w2,w21,w3,w5,w0],[w243,w21,w1,w3,w5,w0],[w48,w77,w21,w1,w5,w0],[w48,w21,w1,w3,w0,w93],[w48,w94,w21,w1,w3,w0],[w77,w21,w49,w1,w5,w0],[w21,w49,w1,w3,w0,w93],[w94,w21,w49,w1,w3,w0],[w44,w21,w3,w5,w0],[w6,w77,w94,w1,w3,w0],[w6,w77,w21,w1,w65,w0],[w6,w77,w21,w1,w397,w0],[w6,w398,w21,w1,w3,w0],[w6,w75,w1,w3,w270,w0],[w158,w6,w73,w1,w5,w0],[w6,w73,w1,w3,w399,w0],[w6,w265,w266,w1,w3,w0],[w24,w2,w58,w3,w0,w4],[w60,w24,w2,w1,w3,w4],[w24,w2,w1,w3,w400,w0],[w24,w146,w1,w3,w0,w4],[w24,w2,w1,w159,w3,w0],[w24,w2,w1,w45,w0,w4],[w97,w24,w2,w1,w0,w4],[w24,w2,w1,w3,w0,w401],[w24,w2,w1,w402,w3,w0],[w190,w34,w1,w3,w0,w4],[w2,w34,w58,w3,w0,w4],[w60,w2,w34,w1,w3,w4],[w403,w2,w1,w3,w0,w4],[w2,w34,w1,w159,w3,w0],[w69,w34,w1,w3,w0,w4],[w2,w34,w1,w45,w0,w4],[w97,w2,w34,w1,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_9 : LevelN true s27_T 5 s27_d_5_9 := levelStep_fast (nl := 118) (nx := s27_x_4) (decHints s27_P 69 [14790348065637335043,7790651123399105278,2161586495122549504,11022755053196602530,13969941370053307123,4378025760529531386,13471763879708553163,48143974920350603,3755424860939149483,7420438908524950895,911]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := (((s27_d_5_0 ++ s27_d_5_1) ++ (s27_d_5_2 ++ (s27_d_5_3 ++ s27_d_5_4))) ++ ((s27_d_5_5 ++ s27_d_5_6) ++ (s27_d_5_7 ++ (s27_d_5_8 ++ s27_d_5_9))))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append (LevelN_append s27_l_5_0 s27_l_5_1) (LevelN_append s27_l_5_2 (LevelN_append s27_l_5_3 s27_l_5_4))) (LevelN_append (LevelN_append s27_l_5_5 s27_l_5_6) (LevelN_append s27_l_5_7 (LevelN_append s27_l_5_8 s27_l_5_9))))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 619 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w71,w2,w1,w3,w404,w0,w4],[w25,w2,w1,w3,w405,w0,w4],[w25,w46,w2,w1,w3,w0,w23],[w148,w25,w2,w12,w5,w7,w4],[w148,w25,w2,w1,w3,w0,w4],[w25,w271,w2,w1,w3,w0,w4],[w25,w14,w2,w12,w5,w7,w4],[w25,w14,w2,w1,w3,w0,w4],[w25,w26,w2,w12,w1,w7,w4],[w25,w272,w2,w1,w0,w7,w4],[w25,w2,w1,w37,w0,w7,w4],[w25,w2,w1,w37,w0,w4],[w54,w25,w2,w12,w1,w7,w4],[w25,w2,w29,w12,w5,w7,w4],[w25,w2,w29,w1,w3,w0,w4],[w25,w2,w12,w1,w3,w5,w4],[w25,w2,w12,w1,w3,w4],[w13,w106,w2,w3,w5,w0,w4],[w6,w25,w2,w1,w3,w5,w0],[w25,w10,w2,w1,w3,w0,w4],[w9,w25,w2,w1,w3,w0,w4],[w25,w2,w16,w1,w3,w0,w4],[w13,w25,w2,w1,w3,w0,w4],[w13,w106,w2,w3,w0,w4],[w25,w2,w1,w3,w0,w23],[w6,w25,w2,w1,w3,w0],[w25,w2,w1,w3,w40,w4],[w150,w2,w1,w3,w5,w0,w4],[w150,w2,w1,w3,w0,w4],[w100,w2,w1,w3,w11,w0,w4],[w100,w2,w1,w5,w88,w0,w4],[w8,w100,w2,w1,w3,w0,w4],[w2,w1,w3,w5,w244,w0,w4],[w100,w2,w1,w3,w5,w0,w23],[w76,w26,w1,w11,w0,w7,w4],[w76,w2,w1,w3,w11,w0,w4],[w76,w2,w1,w5,w88,w0,w4],[w76,w2,w1,w5,w37,w0,w4],[w76,w8,w2,w1,w3,w0,w4],[w76,w2,w1,w3,w5,w0,w23],[w273,w2,w1,w3,w0,w4],[w406,w2,w1,w5,w0,w7],[w2,w1,w3,w5,w407,w0,w4],[w274,w2,w1,w3,w0,w4],[w2,w1,w3,w5,w408,w0,w4],[w14,w26,w12,w11,w0,w7,w4],[w14,w46,w12,w5,w11,w7,w4],[w14,w46,w1,w3,w11,w0,w4],[w14,w2,w12,w3,w11,w0,w4],[w14,w2,w12,w5,w88,w0,w4],[w199,w2,w1,w3,w11,w0,w4],[w2,w1,w3,w70,w11,w0,w4],[w98,w2,w1,w3,w11,w0,w4],[w71,w2,w1,w3,w11,w0,w4],[w14,w10,w1,w3,w11,w0,w4],[w13,w14,w2,w3,w11,w0,w4],[w6,w14,w2,w1,w3,w11,w0],[w14,w2,w12,w5,w37,w0,w4],[w8,w14,w2,w12,w3,w0,w4],[w8,w199,w2,w1,w3,w0,w4],[w8,w2,w1,w3,w70,w0,w4],[w98,w8,w2,w1,w3,w0,w4],[w8,w71,w2,w1,w3,w0,w4],[w9,w8,w14,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 248 [12775667272946225339,6683615198885646145,17296408014628851516,4854778554486823794,12991951732925745935,13847332503065740792,2270081753744453700,5524407660478066765,14503836330441542404,1397793048828811667,17295897982948913329,2200852880369639298,17874517588223691520,1225287761834773303,10017310641108551857,12627036800097657348,13231464824722034172,216781609602137878,155859832276722462,4565722007783191091,4464544404189559819,14007284531835415893,842349262089473797,18425856238920547825,1005359158548029329,16446566207439757263,5523170138243055903,17994585738894336991,17367217485843132641,248437167617597]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w13,w8,w14,w2,w3,w0,w4],[w6,w8,w14,w2,w1,w3,w0],[w14,w46,w2,w12,w3,w5,w4],[w2,w12,w109,w5,w7,w4],[w14,w2,w12,w42,w3,w5,w4],[w71,w2,w12,w1,w3,w5,w4],[w14,w2,w12,w38,w3,w5,w4],[w14,w2,w12,w3,w5,w0,w23],[w71,w2,w1,w3,w5,w40,w4],[w14,w2,w3,w5,w53,w0,w4],[w14,w2,w22,w3,w0,w15],[w91,w2,w1,w5,w40,w7],[w2,w1,w152,w109,w5,w0,w4],[w2,w1,w152,w5,w0,w4],[w2,w1,w109,w3,w5,w0,w4],[w186,w2,w3,w5,w0,w4],[w187,w2,w1,w3,w5,w0],[w10,w2,w1,w5,w70,w0,w4],[w9,w2,w1,w5,w70,w0,w4],[w2,w1,w3,w5,w70,w0,w23],[w6,w2,w1,w3,w5,w70,w0],[w2,w1,w3,w70,w0,w4,w15],[w36,w2,w1,w3,w70,w0,w4],[w98,w2,w1,w3,w5,w0,w23],[w151,w2,w1,w3,w5,w0],[w9,w71,w2,w1,w5,w0,w4],[w71,w2,w1,w3,w0,w4,w15],[w36,w71,w2,w1,w3,w0,w4],[w13,w14,w10,w2,w5,w0,w4],[w6,w14,w10,w2,w1,w5,w0],[w9,w13,w14,w2,w5,w0,w4],[w9,w6,w14,w2,w1,w5,w0],[w13,w14,w2,w3,w5,w0,w23],[w2,w1,w245,w3,w5,w0,w4],[w409,w2,w1,w3,w5,w0,w4],[w91,w2,w1,w3,w0,w4],[w275,w2,w1,w3,w0,w4],[w2,w16,w1,w5,w276,w0,w4],[w13,w2,w1,w5,w276,w0,w4],[w6,w2,w1,w3,w5,w200,w0],[w6,w2,w1,w5,w200,w0],[w410,w2,w1,w3,w5,w0],[w13,w201,w2,w1,w5,w0,w4],[w6,w201,w2,w1,w5,w0],[w2,w1,w411,w3,w5,w0,w4],[w412,w2,w1,w3,w5,w0,w4],[w39,w26,w12,w1,w5,w7,w4],[w101,w2,w12,w1,w0,w7,w4],[w101,w2,w1,w0,w27,w7,w4],[w28,w101,w2,w1,w0,w7,w4],[w9,w26,w16,w1,w5,w0,w4],[w9,w13,w26,w1,w5,w0,w4],[w9,w6,w26,w1,w3,w5,w0],[w9,w6,w26,w1,w5,w0],[w30,w26,w1,w3,w5,w0,w4],[w18,w26,w2,w3,w5,w0,w4],[w20,w26,w2,w1,w3,w5,w0],[w6,w17,w26,w1,w3,w5,w0],[w10,w12,w1,w3,w11,w0,w4],[w56,w12,w1,w3,w11,w0,w4],[w2,w166,w1,w3,w11,w0,w4],[w55,w2,w1,w3,w11,w0,w4],[w2,w16,w12,w3,w11,w0,w4],[w6,w2,w12,w1,w3,w11,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 312 [15293656686906025408,4271813469751197946,15200860607319317275,17630396632731696628,4463236646748899133,17570017683445185829,8349446179964182421,218551983592718005,7349877907234461168,13254109642696483760,4943444497866376347,12992638050013729529,4956766433696625462,13344740812183959993,18113314093383486233,1195492328219508633,17586278437509920947,769340677974707981,16097536829446698335,3684713074144749825,17577703051953705216,10452870673896878219,77408962416411177,3098529394009508670,12682183832007913952,8349439525992252923,79480856898911741,70352216876445803,17334340622368174747,1228005294013180768,17735170753967372977,5741631613703298852,17407272315860877235,15154338925292941380,16570469123520806394,367]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w2,w277,w12,w5,w88,w0,w4],[w9,w10,w1,w3,w11,w0,w4],[w72,w2,w1,w3,w11,w0,w4],[w19,w10,w2,w1,w3,w0,w4],[w19,w2,w1,w3,w0,w4],[w32,w10,w2,w1,w3,w11,w0],[w32,w2,w1,w3,w11,w0],[w31,w10,w1,w3,w11,w0,w4],[w10,w2,w16,w1,w11,w0,w4],[w13,w10,w2,w1,w11,w0,w4],[w6,w10,w2,w1,w3,w11,w0],[w6,w10,w2,w1,w11,w0],[w10,w1,w108,w3,w11,w0,w4],[w72,w10,w1,w3,w11,w0,w4],[w19,w10,w1,w3,w0,w4],[w19,w1,w3,w0,w4],[w32,w10,w1,w3,w11,w0],[w10,w16,w1,w11,w0,w4],[w10,w1,w3,w11,w61,w0,w4],[w13,w10,w1,w3,w11,w0,w4],[w13,w10,w1,w11,w0,w4],[w10,w1,w3,w11,w0,w27,w4],[w28,w10,w1,w3,w11,w0,w4],[w6,w10,w1,w3,w11,w0],[w6,w10,w1,w11,w0],[w2,w87,w1,w3,w11,w0,w4],[w9,w2,w16,w1,w11,w0,w4],[w9,w13,w2,w1,w11,w0,w4],[w9,w6,w2,w1,w3,w11,w0],[w9,w6,w2,w1,w11,w0],[w56,w1,w3,w11,w61,w0,w4],[w13,w56,w1,w3,w11,w0,w4],[w56,w1,w3,w11,w0,w27,w4],[w28,w56,w1,w3,w11,w0,w4],[w6,w56,w1,w3,w11,w0],[w30,w2,w1,w3,w11,w0,w4],[w13,w2,w16,w3,w11,w0,w4],[w96,w2,w1,w38,w3,w0,w4],[w96,w2,w1,w3,w0,w4],[w2,w16,w1,w3,w11,w50,w4],[w18,w2,w38,w3,w11,w0,w4],[w18,w2,w1,w3,w11,w0,w4],[w18,w2,w3,w11,w0,w4],[w20,w2,w1,w38,w3,w11,w0],[w20,w2,w1,w3,w11,w0],[w2,w16,w1,w38,w11,w0,w4],[w13,w2,w1,w38,w11,w0,w4],[w6,w2,w16,w1,w3,w11,w0],[w13,w202,w1,w3,w11,w0,w4],[w13,w103,w1,w3,w11,w0,w4],[w52,w2,w1,w3,w11,w0,w4],[w52,w1,w3,w11,w0,w4],[w2,w102,w1,w3,w11,w0,w4],[w28,w13,w2,w3,w11,w0,w4],[w13,w57,w2,w1,w11,w0,w4],[w13,w6,w2,w1,w3,w11,w0],[w78,w6,w2,w1,w3,w11,w0],[w6,w21,w1,w3,w11,w0],[w6,w17,w2,w1,w3,w11,w0],[w6,w17,w1,w3,w11,w0],[w48,w6,w2,w1,w3,w11,w0],[w6,w2,w1,w126,w3,w11,w0],[w127,w6,w2,w1,w3,w11,w0],[w6,w2,w49,w1,w3,w11,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 585 [17383652609683177259,11681756900906631949,148550626609932016,1135040413033427218,184373135758337008,4465481617950076718,17298381002589012121,1377521019719295517,13001759015044120747,17668148180330733327,11808203193500233828,46126501589241603,12683947446347169967,2157267034079203082,16068845273791414019,14776227428805052515,14774146345748374495,1139342401333081743,18424233291038654384,773135499047692861,13091959259069919403,16117252406216637951,1962996245225927489,18031849750806348255,12876881380674417631,18427409750141087754,772002157371568085,12961354484457388720,48263040095423156,59705619924508843,18150665382372813819,17361288644255546283,3521810291765269261,13525400032495333309,16079254419094499567,2293191977409314227,14114074510480083188,18157305296997825264,18111218556537077519,1111331335358500347,17364989215057375487,5748033471282823647,16509632973406010588,18426411762988110303,17528004347159998442,18064748110215765956,4899836609856995578,18103907254645276079,2157434228294541307,770304007797464918,15267198604899639211,9583575155123559920,18134645627902644219,48336996463649759,15870116775019306923,16090585191827550379,6851084142949238227,17296919733103489306,8439176157992972466,12455425937954624479,12236274917630402314,406677569056939,18136271677024152491,2554068605016716000,12464495369037520891,2440946578800950203,12432185881760304629,16139760930979803615,1006889730278552433,17048376070574956513,9194942752008895375,1127903174346342326,13833684516413570758,8059185765488244977,288151619690692533,16096460959682166700,18424297405533243875,16099873821076434493,16077397532628275248,10446222335998430435,8010775224620344287,6411172616996884728,6686996964597903583,16070956593730020319,12350823669698327027,757131532565473776,1394040071126991,1153141535611595691,2163170049592754655,2157225229728997291,17572776024500841464,13798160635283840732,17573027320327183856,351020465304182271,16098669711115820529,810416017]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w6,w2,w1,w3,w82,w0],[w31,w6,w2,w1,w3,w11,w0],[w6,w2,w1,w3,w11,w61,w0],[w83,w6,w2,w1,w3,w11,w0],[w6,w2,w1,w3,w11,w0,w27],[w28,w6,w2,w1,w3,w11,w0],[w413,w2,w1,w5,w88,w0,w4],[w8,w2,w203,w1,w37,w0,w4],[w8,w2,w1,w37,w414,w0,w4],[w134,w8,w2,w1,w37,w0,w4],[w415,w8,w2,w1,w37,w0,w4],[w8,w2,w12,w1,w37,w0,w4],[w8,w2,w1,w37,w0,w27,w4],[w28,w8,w2,w1,w37,w0,w4],[w72,w2,w1,w5,w37,w0,w4],[w32,w2,w1,w5,w37,w0],[w134,w10,w2,w1,w5,w0,w4],[w416,w2,w1,w5,w37,w0,w4],[w2,w203,w12,w5,w37,w0,w4],[w134,w2,w1,w5,w417,w0,w4],[w418,w2,w1,w5,w37,w0,w4],[w2,w419,w1,w5,w37,w0,w4],[w134,w420,w2,w1,w5,w0,w4],[w74,w2,w278,w12,w5,w7,w4],[w8,w279,w2,w1,w3,w0,w4],[w280,w8,w2,w1,w3,w0,w4],[w8,w74,w2,w12,w3,w0,w4],[w9,w8,w74,w1,w3,w0,w4],[w13,w8,w74,w2,w3,w0,w4],[w6,w8,w74,w2,w1,w3,w0],[w39,w8,w1,w42,w3,w0,w4],[w39,w272,w1,w5,w0,w7,w4],[w39,w421,w1,w5,w0,w7,w4],[w39,w8,w12,w1,w5,w7,w4],[w204,w8,w1,w5,w0,w7,w4],[w8,w2,w135,w1,w3,w0,w4],[w67,w8,w2,w1,w3,w0,w4],[w8,w2,w29,w12,w42,w7,w4],[w8,w2,w29,w12,w3,w0,w4],[w9,w8,w29,w1,w3,w0,w4],[w13,w8,w2,w29,w3,w0,w4],[w6,w8,w2,w29,w1,w3,w0],[w2,w1,w248,w5,w0,w7,w4],[w157,w8,w1,w5,w0,w7,w4],[w205,w8,w2,w1,w0,w7,w4],[w8,w2,w43,w1,w3,w0,w4],[w8,w12,w1,w3,w33,w0,w4],[w9,w8,w12,w1,w3,w0,w4],[w8,w2,w166,w1,w3,w0,w4],[w55,w8,w2,w1,w3,w0,w4],[w8,w2,w16,w12,w3,w0,w4],[w8,w2,w12,w1,w3,w0,w23],[w6,w8,w2,w12,w1,w3,w0],[w2,w22,w1,w128,w3,w0,w4],[w2,w1,w128,w3,w0,w4],[w41,w8,w1,w3,w40,w0,w4],[w41,w250,w1,w5,w0,w7,w4],[w41,w8,w1,w3,w0,w4],[w84,w8,w2,w1,w3,w0,w4],[w9,w8,w22,w1,w3,w0,w4],[w8,w2,w206,w1,w3,w0,w4],[w8,w2,w1,w3,w53,w0,w4],[w48,w8,w2,w1,w3,w0,w4],[w167,w8,w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 175 [2198283352124588511,2159583635940020014,16069098685760397254,17727539950681921937,905750483066357565,351189413188338911,17397124580796465082,351194951614143005,6493616313322839550,2162220926835794399,8776339948223668173,846739439183940615,2999925101508074632,13411150838517451690,14673254263865089525,16129076512183426546,17509891855457439393,12817034197215708127,17631394958991555233,9588132738714397,12816981116769538457,544807040640032247,9014994650627432209,17384543259314858877,16090396432134101789,16073023509936077348,14001111532027434020,11395478148987351372,342821463210097788]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_4 : List (List Nat) := [[w8,w2,w16,w22,w3,w0,w4],[w28,w8,w2,w22,w3,w0,w4],[w6,w8,w2,w22,w1,w3,w0],[w9,w19,w1,w3,w5,w0,w4],[w9,w8,w16,w1,w5,w0,w4],[w9,w13,w8,w1,w5,w0,w4],[w129,w9,w8,w1,w3,w0,w4],[w9,w6,w8,w1,w3,w5,w0],[w9,w6,w8,w1,w5,w0],[w30,w8,w1,w3,w5,w0,w4],[w18,w8,w2,w3,w5,w0,w4],[w20,w8,w2,w1,w3,w5,w0],[w6,w47,w2,w1,w3,w5,w0],[w6,w8,w17,w1,w3,w5,w0],[w129,w6,w8,w2,w1,w3,w0],[w9,w8,w10,w1,w3,w0,w4],[w72,w8,w2,w1,w3,w0,w4],[w8,w32,w10,w2,w1,w3,w0],[w8,w32,w2,w1,w3,w0],[w8,w10,w2,w16,w1,w0,w4],[w13,w8,w10,w2,w1,w0,w4],[w6,w8,w10,w2,w1,w3,w0],[w6,w8,w10,w2,w1,w0],[w8,w16,w1,w3,w33,w0,w4],[w8,w1,w3,w33,w61,w0,w4],[w13,w8,w1,w3,w33,w0,w4],[w83,w8,w1,w3,w33,w0,w4],[w8,w1,w3,w33,w0,w27,w4],[w28,w8,w1,w3,w33,w0,w4],[w6,w8,w1,w3,w33,w0],[w9,w19,w2,w1,w3,w0,w4],[w8,w2,w87,w1,w3,w0,w4],[w31,w9,w8,w1,w3,w0,w4],[w9,w8,w2,w16,w1,w0,w4],[w9,w13,w8,w2,w1,w0,w4],[w9,w6,w8,w2,w1,w3,w0],[w9,w6,w8,w2,w1,w0],[w9,w8,w19,w1,w3,w0,w4],[w9,w19,w1,w3,w0,w4],[w8,w19,w1,w3,w0,w4],[w98,w9,w8,w1,w3,w0,w4],[w9,w8,w1,w194,w3,w0,w4],[w195,w9,w8,w1,w3,w0,w4],[w9,w8,w87,w1,w3,w0,w4],[w78,w9,w8,w1,w3,w0,w4],[w9,w8,w1,w3,w130,w0,w4],[w9,w8,w1,w196,w3,w0,w4],[w9,w8,w16,w1,w3,w0,w4],[w9,w8,w1,w3,w61,w0,w4],[w9,w13,w8,w1,w3,w0,w4],[w83,w9,w8,w1,w3,w0,w4],[w9,w8,w1,w3,w0,w27,w4],[w28,w9,w8,w1,w3,w0,w4],[w132,w9,w8,w1,w3,w0,w4],[w9,w8,w1,w79,w3,w0,w4],[w9,w8,w1,w3,w0,w23],[w9,w6,w8,w1,w3,w0,w4],[w9,w6,w8,w1,w3,w0],[w8,w2,w1,w422,w3,w0,w4],[w8,w16,w1,w160,w3,w0,w4],[w30,w8,w2,w1,w3,w0,w4],[w30,w8,w1,w38,w3,w0,w4],[w30,w8,w1,w3,w0,w4],[w13,w8,w2,w16,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_4 : LevelN true s27_T 6 s27_d_6_4 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 356 [13969909583903157418,12817029076279459094,12736706834487839494,15208079519096958978,16081172720849859807,14483515056052157633,13766008982505697707,3809763838753004532,1129310551985131273,15122817943980698438,1924069877193834802,14481518713582198257,120255922234721020,2157227520272829551,5616006030206964093,15758289493440126772,2164773329866630642,873604869409015743,667904785541186783,17429457998395884767,18276134934499349581,30995189331873309,70967591217135888,13826326162885713392,18077975746232770312,5694613572287328310,16275746322098490101,16005213366493765383,384177059576012544,16789386283755168223,6115607021358961887,15370207124427984378,17428736072946545119,2157413269393939445,172507944496853130,2157243059740546271,18438264511085535119,17428761568055779304,17433961400454122492,4548056108504264477,3323093277604114911,14289341858499785183,4624632101587187855,18088512124985670479,3746609921231553247,17342143044139811551,4785809143226277,206903534304627295,8572867833396006921,13763194172758744832,7268553947366801908,7196653514550947325,17975237240155998714,3310166479133864145,1359859685893791505,17488004092169104884,16073679084258812205,3311766266958444562,797946131097756321]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_5 : List (List Nat) := [[w8,w2,w16,w1,w3,w50,w4],[w18,w8,w2,w38,w3,w0,w4],[w18,w8,w2,w1,w3,w0,w4],[w18,w8,w2,w3,w0,w4],[w8,w2,w16,w1,w3,w0,w133],[w20,w8,w2,w1,w38,w3,w0],[w20,w8,w2,w1,w3,w0,w4],[w20,w8,w2,w1,w3,w0],[w8,w2,w16,w1,w38,w0,w4],[w13,w8,w2,w1,w38,w0,w4],[w8,w2,w16,w1,w3,w0,w23],[w6,w8,w2,w16,w1,w3,w0],[w8,w423,w2,w1,w3,w0,w4],[w8,w52,w2,w1,w3,w0,w4],[w8,w2,w102,w1,w3,w0,w4],[w8,w2,w1,w3,w168,w0,w4],[w28,w13,w8,w2,w3,w0,w4],[w13,w57,w8,w2,w1,w0,w4],[w13,w8,w2,w1,w3,w0,w23],[w13,w6,w8,w2,w1,w3,w0],[w99,w8,w1,w79,w3,w0,w4],[w99,w8,w1,w3,w0,w4],[w169,w8,w2,w1,w3,w0,w4],[w6,w8,w2,w1,w79,w3,w0],[w8,w2,w1,w3,w61,w0,w23],[w83,w8,w2,w1,w3,w0,w23],[w8,w2,w1,w3,w0,w27,w23],[w28,w8,w2,w1,w3,w0,w23],[w6,w47,w2,w1,w3,w0,w4],[w47,w2,w1,w3,w0,w4],[w6,w8,w17,w1,w3,w0,w4],[w8,w17,w1,w3,w0,w4],[w8,w2,w49,w1,w3,w0,w4],[w132,w6,w8,w2,w1,w3,w0],[w6,w8,w47,w2,w1,w3,w0],[w6,w47,w2,w1,w3,w0],[w78,w6,w8,w2,w1,w3,w0],[w6,w8,w21,w1,w3,w0],[w6,w8,w17,w2,w1,w3,w0],[w6,w8,w17,w1,w3,w0],[w48,w6,w8,w2,w1,w3,w0],[w6,w8,w2,w1,w126,w3,w0],[w127,w6,w8,w2,w1,w3,w0],[w6,w8,w2,w49,w1,w3,w0],[w6,w8,w2,w1,w196,w3,w0],[w31,w6,w8,w2,w1,w3,w0],[w6,w8,w2,w1,w3,w61,w0],[w83,w6,w8,w2,w1,w3,w0],[w6,w8,w2,w1,w3,w0,w27],[w28,w6,w8,w2,w1,w3,w0],[w6,w207,w2,w1,w3,w0],[w6,w208,w2,w1,w3,w0],[w2,w22,w1,w3,w5,w136,w0],[w80,w2,w1,w3,w5,w53,w0],[w6,w2,w1,w3,w5,w136,w0],[w6,w2,w1,w5,w136,w0],[w78,w2,w1,w3,w5,w136,w0],[w6,w281,w2,w1,w5,w0],[w39,w2,w29,w12,w5,w7,w4],[w39,w2,w12,w1,w3,w5,w4],[w39,w10,w1,w3,w5,w0,w4],[w39,w57,w2,w1,w3,w5,w4],[w39,w6,w2,w1,w3,w5,w0],[w204,w2,w1,w3,w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_5 : LevelN true s27_T 6 s27_d_6_5 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 422 [1359989565680489660,9821783520349535739,17299135203900692796,6986788704205398317,14900390124008252127,13699385818883104254,16073960592452354783,16129446286068216354,1086638406459325458,17515308054733967613,14124322392101165,17663926011333412063,1261621385082397229,15122881154641800364,14852308423002627577,17566654232449319647,3311136244411232187,2512860492952035250,16089195362786741757,18136049437385817634,17597883664971985286,12623512024933717005,1869050002827103167,2961662185778131679,3314531536701754891,16080751112771264339,3312453460550350996,2308863028649197715,206885215328606898,3665649278565134345,12370033623966109178,1225278166757474321,5506895832093807071,3310215305627083999,856578900071743683,17414608316018961152,4818570413518881105,4818627498252361473,1927440447153500164,18073472043992755697,16131363861476388125,3310995785375414786,16070284930540498948,17344733257684350274,85008947928439629,16103729890650161153,2163771672126947041,4198163630182122207,12983298289456103219,4818583449159130880,17297555270206238195,16070301400141110093,17538193376004750898,16124027949205624109,17924028411765715794,3310362192350785053,3192471631182356325,3311748673242849163,12817578804877909893,795762826164568240,3105427161903413443,16180080043986452657,3472275382144270513,11221747618503731968,3313333071363567659,5971750133503605701,48172]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_6 : List (List Nat) := [[w2,w16,w12,w42,w3,w5,w4],[w13,w10,w2,w29,w5,w0,w4],[w6,w10,w2,w29,w1,w5,w0],[w9,w13,w2,w29,w5,w0,w4],[w9,w6,w2,w29,w1,w5,w0],[w2,w1,w262,w5,w0,w7,w4],[w157,w2,w1,w3,w5,w0,w4],[w205,w2,w1,w3,w0,w4],[w2,w1,w3,w5,w144,w0,w4],[w2,w43,w1,w3,w0,w15],[w24,w2,w43,w1,w5,w0,w7],[w55,w10,w2,w1,w5,w0,w4],[w10,w2,w16,w12,w5,w0,w4],[w6,w10,w2,w12,w1,w5,w0],[w9,w2,w166,w1,w5,w0,w4],[w9,w55,w2,w1,w5,w0,w4],[w9,w2,w16,w12,w5,w0,w4],[w9,w6,w2,w12,w1,w5,w0],[w249,w2,w1,w3,w5,w0,w4],[w153,w2,w1,w3,w5,w0],[w247,w2,w1,w3,w5,w0,w4],[w55,w2,w1,w3,w5,w0,w23],[w30,w2,w12,w1,w3,w5,w4],[w2,w16,w12,w38,w5,w4],[w2,w16,w12,w3,w5,w0,w23],[w24,w2,w12,w1,w3,w0,w4],[w2,w34,w12,w1,w3,w0,w4],[w59,w2,w1,w209,w0,w7,w4],[w2,w22,w1,w104,w3,w0,w4],[w41,w59,w2,w1,w3,w0,w4],[w41,w2,w1,w3,w40,w0,w15],[w41,w24,w1,w5,w40,w0,w7],[w41,w2,w1,w209,w3,w0,w4],[w2,w1,w104,w3,w0,w7,w4],[w2,w1,w104,w3,w0,w4],[w2,w1,w3,w5,w191,w0,w4],[w158,w2,w1,w3,w5,w0,w4],[w41,w10,w1,w3,w5,w0,w4],[w41,w6,w2,w1,w3,w5,w0],[w59,w2,w1,w3,w0,w85,w4],[w170,w59,w2,w1,w3,w0,w4],[w59,w282,w2,w1,w3,w0,w4],[w59,w10,w2,w1,w3,w0,w4],[w59,w9,w2,w1,w3,w0,w4],[w59,w6,w2,w1,w3,w0],[w84,w2,w1,w3,w0,w15],[w84,w24,w2,w1,w5,w0,w7],[w2,w1,w125,w3,w5,w0,w4],[w48,w10,w2,w1,w5,w0,w4],[w10,w2,w16,w22,w5,w0,w4],[w6,w10,w2,w22,w1,w5,w0],[w10,w2,w22,w1,w3,w0,w15],[w2,w1,w251,w3,w5,w0,w4],[w9,w2,w206,w1,w5,w0,w4],[w9,w48,w2,w1,w5,w0,w4],[w9,w2,w16,w22,w5,w0,w4],[w9,w6,w2,w22,w1,w5,w0],[w9,w2,w22,w1,w3,w0,w15],[w252,w2,w1,w3,w5,w0,w4],[w192,w2,w3,w5,w0,w4],[w2,w22,w1,w3,w53,w0,w15],[w263,w2,w1,w3,w5,w0,w4],[w2,w16,w3,w5,w53,w0,w4],[w28,w2,w3,w5,w53,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_6 : LevelN true s27_T 6 s27_d_6_6 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 356 [5616214600379026107,5971541464872299388,3214333186483813325,11179030685680845602,3236834462017737439,10030630372786594527,3681180291613536963,3310929348247728835,4855688959996649254,18333947799502451279,8515730778693242189,18022838096699978570,16088254673389826833,3314472515549806769,11124699405838170774,7070082292601181407,12374409242352522415,12990998938861082948,17487420169197182140,13574658200395908653,10182059319202222089,5616804770500239243,79298643311046829,5238213132256572127,17838682368082852274,3310902289672447789,17347107037840798519,1007032029870503725,12875794702195245829,16081022154617989890,1239346464332920178,13599941861204806451,4085296799750682590,3312093833959558091,1996267953270419815,17362133676824490719,2252353361417797391,17099587823577648116,8277558062570401963,2363015400875555516,3139182998002655129,13678803230239206847,18284359597778258688,13741009688830543917,12992799025296518646,10033088949265571382,9430258403641076459,9430326396976879347,20128618515017205]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_7 : List (List Nat) := [[w6,w2,w1,w3,w5,w53,w0],[w6,w2,w1,w5,w53,w0],[w2,w1,w3,w53,w0,w15],[w2,w92,w3,w5,w0,w85,w4],[w2,w92,w3,w5,w0,w4],[w264,w2,w1,w3,w5,w53,w4],[w73,w2,w1,w3,w5,w0,w4],[w73,w1,w3,w5,w0,w4],[w48,w2,w1,w3,w0,w15],[w167,w2,w1,w3,w40,w0,w15],[w253,w2,w1,w3,w5,w0,w4],[w30,w2,w1,w3,w5,w40,w4],[w2,w16,w22,w3,w0,w15],[w21,w22,w1,w3,w5,w0],[w24,w2,w22,w1,w3,w0],[w28,w2,w22,w3,w0,w15],[w28,w24,w2,w22,w5,w0,w7],[w9,w32,w2,w1,w3,w5,w0],[w9,w6,w10,w2,w1,w5,w0],[w9,w13,w10,w1,w5,w0,w4],[w9,w6,w10,w1,w5,w0,w4],[w9,w6,w10,w1,w5,w0],[w9,w10,w1,w3,w0,w4,w15],[w36,w9,w10,w1,w3,w0,w4],[w72,w62,w2,w1,w3,w0,w4],[w72,w2,w1,w3,w5,w0,w111],[w6,w72,w10,w2,w1,w5,w0],[w72,w2,w1,w3,w5,w0,w23],[w62,w32,w2,w1,w3,w5,w0],[w6,w62,w10,w2,w1,w5,w0],[w62,w32,w2,w1,w3,w0],[w13,w62,w10,w2,w1,w0,w4],[w6,w62,w10,w2,w1,w0],[w2,w1,w108,w3,w5,w0,w111],[w13,w10,w2,w1,w5,w0,w111],[w10,w171,w2,w1,w3,w0,w4],[w6,w32,w10,w2,w1,w5,w0],[w32,w10,w2,w1,w3,w0,w15],[w36,w32,w10,w2,w1,w3,w0],[w32,w10,w17,w1,w3,w5,w0],[w32,w10,w171,w2,w1,w3,w0],[w13,w32,w10,w2,w1,w5,w0],[w32,w2,w1,w3,w0,w15],[w36,w32,w2,w1,w3,w0],[w32,w17,w2,w1,w3,w5,w0],[w32,w17,w1,w3,w5,w0],[w32,w171,w2,w1,w3,w5,w0],[w32,w171,w2,w1,w3,w0],[w163,w1,w3,w5,w0,w4],[w13,w10,w1,w5,w33,w0,w4],[w6,w10,w1,w5,w33,w0],[w18,w10,w2,w1,w5,w0,w4],[w18,w10,w2,w5,w0,w4],[w20,w10,w2,w1,w5,w0,w4],[w20,w10,w2,w1,w5,w0],[w10,w2,w16,w1,w0,w4,w15],[w36,w10,w2,w16,w1,w0,w4],[w13,w10,w2,w1,w5,w0,w23],[w13,w6,w10,w2,w1,w5,w0],[w10,w2,w155,w1,w5,w0,w4],[w10,w2,w102,w1,w5,w0,w4],[w10,w2,w1,w5,w168,w0,w4],[w28,w13,w10,w2,w5,w0,w4],[w13,w10,w2,w1,w0,w4,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_7 : LevelN true s27_T 6 s27_d_6_7 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 501 [798013114616939231,16135776451585895307,14645095618464051393,16972713166221393075,16085031442410043743,18261834724109399426,16081860446205960150,13583665095245346292,12118610675138220856,17420450106094620975,4908524003279861565,10461634538567234783,11437246651561881903,10444739445365333947,10326183365882135007,12965122501431802127,17856139165116365880,12915394887657187373,4088070754272149176,17708680519887216530,3313734185485858861,12912120506968140808,16099299055953242940,14117433761844903412,16113332694900587702,10016229015656872066,216187500414173875,1231785006911540720,17321653305117082335,16136201685543362125,3535673923455546514,17860916292803574963,15243310587533285677,10583299388904224951,1437404938613228293,12386303391424109599,545743741862014976,11037749534353515760,18127797624669134594,12685147769487553236,906032401318751738,15649431129456050219,65634233530626736,770162819460887216,16118486353530546987,1341824212246000034,4232419236324772528,3313154069910662640,3022657378591681497,255351762407277023,77405824806159150,3688448632190317232,3473119751383998379,7710210159656567552,13452351240302284032,7749270037537516290,5722785855286197871,16107737567658126839,3313139557132531921,14047660581618638778,16134759124052401934,17775904403739246498,18171838617551334201,1004475469014177053,18212417658670145491,17804381911508790061,10367671104033370096,8053830774598530741,3295]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_8 : List (List Nat) := [[w36,w13,w10,w2,w1,w0,w4],[w169,w10,w2,w1,w5,w0,w4],[w165,w2,w1,w3,w5,w0],[w6,w10,w2,w1,w3,w0,w15],[w36,w6,w10,w2,w1,w3,w0],[w6,w10,w21,w1,w3,w5,w0],[w6,w10,w17,w1,w3,w5,w0],[w6,w10,w2,w1,w5,w61,w0],[w10,w2,w49,w1,w5,w0,w4],[w132,w6,w10,w2,w1,w5,w0],[w6,w10,w2,w1,w0,w15],[w78,w6,w10,w2,w1,w5,w0],[w6,w10,w21,w1,w5,w0],[w6,w10,w17,w2,w1,w5,w0],[w6,w10,w17,w1,w5,w0],[w48,w6,w10,w2,w1,w5,w0],[w6,w10,w2,w1,w126,w5,w0],[w127,w6,w10,w2,w1,w5,w0],[w6,w10,w2,w49,w1,w5,w0],[w6,w10,w2,w1,w108,w5,w0],[w31,w6,w10,w2,w1,w5,w0],[w129,w6,w10,w2,w1,w5,w0],[w6,w10,w2,w1,w5,w0,w27],[w28,w6,w10,w2,w1,w5,w0],[w105,w10,w2,w1,w3,w0,w4],[w105,w2,w1,w3,w0,w4],[w10,w34,w1,w3,w0,w4],[w18,w2,w3,w5,w33,w0,w4],[w20,w2,w1,w3,w5,w33,w0],[w52,w1,w3,w5,w33,w0,w4],[w6,w17,w1,w3,w5,w33,w0],[w9,w52,w1,w3,w5,w0,w4],[w98,w9,w6,w2,w1,w5,w0],[w9,w13,w2,w87,w5,w0,w4],[w9,w6,w2,w87,w1,w5,w0],[w2,w87,w1,w3,w5,w0,w23],[w9,w17,w1,w3,w5,w0,w4],[w78,w9,w6,w2,w1,w5,w0],[w9,w6,w2,w1,w5,w130,w0],[w9,w163,w1,w3,w5,w0,w4],[w9,w18,w2,w3,w5,w0,w4],[w9,w20,w2,w1,w3,w5,w0],[w9,w13,w2,w16,w5,w0,w4],[w9,w2,w16,w1,w5,w0,w23],[w9,w6,w2,w16,w1,w5,w0],[w9,w2,w254,w1,w5,w0,w4],[w9,w2,w16,w1,w5,w50,w4],[w9,w18,w2,w38,w5,w0,w4],[w9,w18,w2,w1,w5,w0,w4],[w9,w18,w2,w5,w0,w4],[w9,w2,w16,w1,w5,w0,w133],[w9,w20,w2,w1,w38,w5,w0],[w9,w20,w2,w1,w5,w0,w4],[w9,w20,w2,w1,w5,w0],[w9,w2,w16,w1,w0,w4,w15],[w36,w9,w2,w16,w1,w0,w4],[w9,w13,w2,w1,w5,w0,w23],[w9,w13,w6,w2,w1,w5,w0],[w9,w13,w202,w1,w5,w0,w4],[w9,w13,w103,w1,w5,w0,w4],[w9,w2,w102,w1,w5,w0,w4],[w9,w2,w1,w5,w168,w0,w4],[w28,w9,w13,w2,w5,w0,w4],[w9,w13,w2,w1,w0,w4,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_8 : LevelN true s27_T 6 s27_d_6_8 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 328 [12889021872707010239,16068890752326855429,3313507185464379058,10028936565323117024,3311313266872594603,17777438219906064299,2728914961113533229,12889292215112739593,5693349436610989564,1432332698236673806,16071851761903784107,16076775278825570226,3315406527176505893,12333955040473768107,17294881259938252735,14041953917075192109,17496505846519836148,17681658854656441133,17597216530732448813,14042054441978342445,16121811303345630704,17018531477169960757,14077672663396893407,16383515096265913935,7124579113777458091,10583189275266953716,3310761186893049340,3310157352040202697,17329374138126500039,189959398710336813,18356438082485540080,12753050717411856733,17776940275053960694,607752074827922717,9726002418045285040,3517333702781886251,17378315582477212473,15194863886828317741,17294631170886063351,17775789959918095661,3773439987932598317,4926371550031398367,958698079300964575,18243517847190390239,4903907580973594292,12402345896382558351,10690975067182064351,18243516747678868703,5095457815417523700,17573854180415502431,18222091333673115181,18322296693509569565,3518540521383331885,8016641392057376560,3690136750]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_9 : List (List Nat) := [[w36,w9,w13,w2,w1,w0,w4],[w9,w6,w2,w1,w79,w5,w0],[w9,w169,w2,w1,w5,w0,w4],[w9,w6,w2,w1,w3,w0,w15],[w36,w9,w6,w2,w1,w3,w0],[w9,w6,w21,w1,w3,w5,w0],[w9,w6,w17,w1,w3,w5,w0],[w9,w6,w2,w1,w5,w61,w0],[w83,w9,w6,w2,w1,w5,w0],[w9,w6,w17,w1,w5,w0,w4],[w9,w2,w49,w1,w5,w0,w4],[w132,w9,w6,w2,w1,w5,w0],[w9,w6,w2,w1,w0,w15],[w9,w6,w77,w2,w1,w5,w0],[w9,w6,w2,w1,w194,w5,w0],[w195,w9,w6,w2,w1,w5,w0],[w9,w6,w21,w1,w5,w0],[w9,w6,w17,w2,w1,w5,w0],[w9,w6,w17,w1,w5,w0],[w9,w48,w6,w2,w1,w5,w0],[w9,w6,w2,w1,w126,w5,w0],[w127,w9,w6,w2,w1,w5,w0],[w9,w6,w2,w49,w1,w5,w0],[w31,w9,w6,w2,w1,w5,w0],[w129,w9,w6,w2,w1,w5,w0],[w9,w6,w2,w1,w5,w0,w27],[w28,w9,w6,w2,w1,w5,w0],[w9,w2,w1,w3,w268,w0,w4],[w9,w24,w1,w3,w0,w4],[w9,w162,w2,w1,w3,w0,w4],[w162,w2,w1,w3,w0,w4],[w13,w2,w424,w1,w3,w5,w4],[w6,w210,w2,w3,w5,w0],[w6,w165,w2,w1,w3,w5,w0],[w6,w56,w17,w1,w3,w5,w0],[w2,w1,w160,w3,w5,w50,w4],[w18,w2,w3,w5,w161,w0,w4],[w20,w2,w1,w3,w5,w161,w0],[w30,w2,w3,w5,w86,w0,w4],[w30,w18,w2,w3,w5,w0,w4],[w30,w57,w2,w1,w3,w5,w4],[w30,w2,w1,w3,w5,w0,w131],[w30,w20,w2,w1,w3,w5,w0],[w30,w2,w1,w425,w3,w0,w4],[w30,w2,w16,w1,w5,w0,w4],[w30,w13,w2,w1,w5,w0,w4],[w30,w2,w1,w3,w5,w0,w23],[w30,w6,w2,w1,w3,w5,w0],[w30,w2,w1,w3,w0,w4,w15],[w36,w30,w2,w1,w3,w0,w4],[w2,w1,w3,w5,w50,w133],[w20,w2,w3,w5,w86,w0],[w18,w2,w3,w5,w0,w131],[w18,w20,w2,w3,w5,w0],[w18,w2,w1,w3,w5,w0,w23],[w18,w2,w3,w5,w0,w23],[w18,w6,w2,w3,w5,w0],[w18,w2,w3,w0,w4,w15],[w36,w18,w2,w3,w0,w4],[w257,w2,w1,w3,w5,w0,w4],[w20,w2,w1,w3,w0,w15],[w36,w20,w2,w1,w3,w0],[w20,w2,w197,w1,w3,w5,w0],[w20,w198,w2,w1,w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_9 : LevelN true s27_T 6 s27_d_6_9 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 420 [16099856288169693360,12695074173287733218,17309834617003094443,16347879034490904568,217864791119441403,10763033417134957279,18110627759326356703,3310146709414260793,3314015861788913695,16144742062252941310,481937034486852375,6772945306083450637,17352474015420505925,17500706706829541584,644822888501605127,18099732706486845806,2164747848646651421,232483898380233579,16138643710750371312,16072769688222694386,17352534694464835028,18043072721908073435,3946011996517807709,18331303187853599455,12715314375613694013,17920058229433179640,4465323288733545416,17500708891144351888,3310444860936306161,1210991072572801048,10583215033025270495,16154412071653339147,88668874155754161,4466079665131008721,13019268848674401216,7752401293272952310,14776218267378647775,13357956251505261509,1230291302017478134,18069461094794481887,16113333160093117392,8434663553830070882,1359924157630386911,9430520293706030889,1360053062483394047,12912782335662790332,18289926689695787190,12989625003129626395,12992342727972433398,7724577952801458998,14145545706684797663,2512987208201715406,7724586843641749041,2512910709010950963,2174670872047726130,13308668976897586703,4966381039087730360,17018590604967228943,1383769329238073123,16348025063393692465,13309048064132905667,17371591868682287822,14611564189951453741,5854110856348052986,559117476575]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_10 : List (List Nat) := [[w20,w2,w1,w164,w3,w5,w0],[w20,w2,w1,w164,w3,w0],[w13,w2,w1,w38,w5,w0,w23],[w52,w2,w16,w1,w5,w0,w4],[w24,w2,w16,w1,w3,w0,w4],[w145,w2,w1,w3,w0,w4],[w2,w34,w16,w1,w3,w0,w4],[w13,w2,w426,w1,w3,w5,w4],[w269,w103,w2,w1,w3,w0,w4],[w52,w2,w1,w3,w5,w0,w427],[w110,w103,w2,w1,w3,w5,w0],[w110,w2,w1,w3,w5,w0],[w13,w52,w2,w1,w5,w0,w4],[w52,w2,w1,w3,w5,w0,w23],[w6,w52,w2,w1,w3,w5,w0],[w52,w2,w1,w3,w0,w4,w15],[w36,w52,w2,w1,w3,w0,w4],[w2,w102,w1,w3,w5,w0,w23],[w259,w2,w1,w3,w5,w0,w4],[w13,w57,w2,w1,w5,w0,w23],[w28,w13,w2,w3,w5,w0,w23],[w13,w24,w2,w1,w3,w0,w4],[w13,w2,w34,w1,w3,w0,w4],[w99,w6,w2,w1,w3,w5,w0],[w99,w2,w1,w3,w428,w0,w4],[w6,w21,w1,w3,w0,w15],[w36,w6,w21,w1,w3,w0],[w6,w17,w2,w1,w3,w0,w15],[w36,w6,w17,w2,w1,w3,w0],[w6,w75,w17,w1,w3,w0,w4],[w6,w17,w1,w3,w0,w15],[w36,w6,w17,w1,w3,w0],[w75,w17,w1,w3,w0,w4],[w44,w2,w3,w5,w0,w4],[w2,w49,w1,w3,w0,w15],[w6,w24,w2,w1,w3,w0],[w6,w429,w2,w1,w3,w0],[w6,w2,w34,w1,w3,w0],[w6,w17,w21,w1,w3,w5,w0],[w17,w21,w1,w3,w5,w0],[w48,w2,w21,w1,w3,w5,w0],[w2,w21,w49,w1,w3,w5,w0],[w6,w283,w2,w3,w5,w0],[w48,w21,w1,w3,w5,w0],[w21,w49,w1,w3,w5,w0],[w6,w283,w21,w3,w5,w0],[w430,w6,w21,w1,w3,w5],[w6,w77,w21,w1,w3,w5,w0],[w6,w77,w21,w1,w5,w0],[w6,w21,w1,w3,w0,w93],[w6,w94,w21,w1,w3,w0],[w6,w17,w2,w1,w3,w147,w0],[w6,w75,w17,w2,w1,w3,w0],[w6,w17,w1,w3,w270,w5,w0],[w6,w246,w17,w1,w3,w5,w0],[w6,w17,w1,w3,w147,w0],[w6,w75,w17,w1,w3,w5,w0],[w6,w75,w17,w1,w3,w0],[w6,w431,w1,w3,w5,w0],[w6,w73,w2,w1,w3,w5,w0],[w6,w73,w1,w3,w5,w0],[w44,w6,w2,w3,w5,w0],[w24,w2,w1,w3,w61,w0,w4],[w83,w24,w2,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_10 : LevelN true s27_T 6 s27_d_6_10 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 623 [3311856425462580140,10107307015131029346,220117691169969119,2050790951520728543,1431863245953463775,17405169072142953657,10074830236798202320,17922271060998130604,18019992159158020909,220099101057996637,16109643233567694635,4043664103226154003,2512753634009386035,17907964764694901567,15922145388556988560,16077490509196423729,13849377043104603923,3312137901248232952,12758345524238627304,12898365420802274992,217017421259137080,3665667579834466355,17375977716585462458,770303768556282429,14355284674456320,2607015396018698419,2584849301950905523,12694240160666303156,17664207540229894146,12911255871264111405,7079082385287169004,16099522241409244979,10799503483440674595,12915395241842559793,17375976981156200124,11479096106925680685,3310955185736685023,1225132141514527086,17429249682318704112,2291240499216635,10048707181324055339,628448629353546731,10799353394459552558,4818827410736663348,17073360451330886837,6439574375908131551,194182756525146160,3713268415329820147,13996624360661268659,12964609756134974431,16126049625454660412,4463124267659030722,17920723418201443091,2162540958100216157,16934295324326095667,1062481089412500459,3461772789241932544,16116987442559705003,16087770398963137571,4463067968005076885,18240668152874676307,13357105392425894717,12369980869401280991,301160634559362528,2584792694925831664,6771608299739758078,230773669519089865,2282127840393736478,3310193027123450549,3737894232446394188,12705285602636180231,66074609562885642,12324866326166388208,16336599699461896880,3311485889916496561,847391531196236,16071416186741153283,17234702665844986482,10537843428491891167,4464970344483058483,17524449934688116611,14117715222611337789,4466659194340261374,16083239573644238640,10024225381742933669,3313142853511012096,57]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_11 : List (List Nat) := [[w24,w2,w1,w3,w0,w27,w4],[w28,w24,w2,w1,w3,w0,w4],[w2,w34,w1,w3,w61,w0,w4],[w83,w2,w34,w1,w3,w0,w4],[w2,w34,w1,w3,w0,w27,w4],[w28,w2,w34,w1,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_11 : LevelN true s27_T 6 s27_d_6_11 := levelStep_fast (nl := 619) (nx := s27_x_5) (decHints s27_P 23 [17312926897939374815,1235180367340573757,307334773708072415,3124918029791573471,7124423322636082673,12386142797308]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := (((s27_d_6_0 ++ (s27_d_6_1 ++ s27_d_6_2)) ++ (s27_d_6_3 ++ (s27_d_6_4 ++ s27_d_6_5))) ++ ((s27_d_6_6 ++ (s27_d_6_7 ++ s27_d_6_8)) ++ (s27_d_6_9 ++ (s27_d_6_10 ++ s27_d_6_11))))
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append (LevelN_append s27_l_6_0 (LevelN_append s27_l_6_1 s27_l_6_2)) (LevelN_append s27_l_6_3 (LevelN_append s27_l_6_4 s27_l_6_5))) (LevelN_append (LevelN_append s27_l_6_6 (LevelN_append s27_l_6_7 s27_l_6_8)) (LevelN_append s27_l_6_9 (LevelN_append s27_l_6_10 s27_l_6_11))))
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 710 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : List (List Nat) := [[w172,w2,w1,w3,w5,w0,w4],[w14,w2,w1,w3,w113,w0,w4],[w14,w2,w1,w5,w432,w0,w4],[w25,w46,w2,w1,w3,w5,w0,w4],[w25,w46,w2,w1,w3,w0,w4],[w148,w25,w2,w1,w5,w0,w7,w4],[w25,w271,w2,w1,w5,w0,w7,w4],[w25,w14,w2,w1,w5,w0,w7,w4],[w25,w26,w2,w1,w0,w7,w4],[w54,w25,w2,w1,w0,w7,w4],[w25,w2,w29,w1,w5,w0,w7,w4],[w25,w2,w12,w1,w5,w7,w4],[w25,w2,w1,w3,w5,w0,w4],[w25,w2,w1,w3,w0,w4],[w25,w2,w1,w5,w40,w7,w4],[w150,w2,w1,w5,w0,w7,w4],[w100,w2,w1,w5,w11,w0,w7,w4],[w8,w100,w2,w1,w5,w0,w7,w4],[w100,w2,w1,w3,w5,w0,w4],[w76,w26,w2,w1,w5,w0,w7,w4],[w76,w2,w1,w5,w11,w0,w7,w4],[w54,w76,w2,w1,w5,w0,w7,w4],[w76,w8,w2,w1,w5,w0,w7,w4],[w76,w2,w1,w3,w5,w0,w4],[w273,w2,w1,w5,w0,w7,w4],[w211,w2,w1,w5,w0,w7,w63],[w211,w2,w1,w3,w5,w0,w4],[w274,w2,w1,w5,w0,w7,w4],[w112,w212,w2,w1,w5,w0,w7],[w212,w2,w1,w3,w5,w0,w4],[w14,w26,w1,w11,w0,w7,w4],[w14,w26,w2,w12,w5,w0,w7,w4],[w14,w46,w1,w5,w11,w0,w7,w4],[w14,w2,w12,w5,w11,w0,w7,w4],[w14,w2,w1,w3,w11,w0,w4],[w14,w2,w1,w5,w88,w0,w4],[w14,w2,w1,w5,w37,w0,w4],[w54,w14,w2,w12,w5,w0,w7,w4],[w8,w14,w2,w12,w5,w0,w7,w4],[w8,w14,w2,w1,w3,w0,w4],[w14,w46,w2,w12,w5,w7,w4],[w14,w46,w2,w1,w3,w5,w0,w4],[w14,w2,w22,w5,w0,w7,w63],[w14,w2,w1,w5,w433,w7,w4],[w14,w2,w1,w5,w0,w213,w4],[w14,w2,w12,w42,w5,w7,w4],[w14,w2,w12,w3,w5,w0,w4],[w14,w2,w22,w3,w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 1114 [4882067720498642953,11893426074031537083,10376451884030364057,10646676249190813919,11050707624315129886,153650771437588489,76594826374876665,4803652612208396544,4955086296310620640,10016075949399609134,13009618342166922304,4979633157345395128,1122514002825950303,7918707214591412,16105136150743285851,411428511375429456,1005568401754906368,7346808404812562438,12978128347324725087,9292214608523014577,4919724351487849599,11219077675073095727,153127102025480618,14424818531896787216,343382477440860228,3887945692253315148,11189670664698355524,1120006595573760004,5477515412128072708,5350070254527050464,17586077449878979780,12247733361846250301,9834589779973411316,16719587270810459,16181983235662699355,6147890359468295601,5425071410424544091,16094558114440563558,1005344728805231856,1005676002377931814,13027211973200125750,5566395323290625094,17604324580006236484,1970922181155304417,8884423010251579266,9346525825825736740,5280827610882630389,9171933691924988457,4408817641692914426,1034510363099537459,2471149882486520699,134897274961526859,12949168664781041673,674982168259452676,658123708805019904,12889465667556721631,5886685226935005186,13381139503756561227,13843488011927561529,5425680816167144192,12761987510607131568,2450076113456179867,3315776394641666098,14371584820193012483,3315408786622979185,8574930716379251383,9536390901109060021,4583675272313297759,11569611116145260022,16074748256003817564,15771307786673310931,17319718271534775802,3455094072449958137,17733430572746176,17429687168077885680,1228290687342297056,1083382559778338672,126701320513691655,7718154971971236831,76785760086335260,12249999146064288768,12961207031360226587,4428315900338205171,4323642560801934687,16419844906641649664,1228853637167247861,10321124673391411200,8870759688623150577,17974120892579150619,17613826325322455613,10812578928456647827,773392421836045115,6863750377599050719,13672277585197528572,265727428570362546,8607625738078650411,795777430149857552,3593947769645457451,10033000581575018359,8320125846699051819,10932409488427585011,4921095158640819700,9549912815134700680,16983261408711885960,7727606974623119616,17336898199420908511,11144453020618415874,5917152821263137443,18320072642189239097,653313942606514432,12220809655738359952,10452217886]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w14,w2,w22,w5,w0,w7,w15],[w2,w1,w109,w5,w0,w7,w4],[w14,w2,w1,w42,w3,w5,w0,w4],[w434,w2,w1,w5,w0,w7,w4],[w14,w2,w1,w5,w214,w0,w4],[w199,w2,w1,w3,w5,w0,w4],[w14,w2,w1,w3,w5,w70,w0,w4],[w2,w1,w3,w5,w70,w0,w4],[w98,w2,w1,w3,w5,w0,w4],[w71,w46,w2,w1,w3,w5,w0,w4],[w71,w2,w1,w3,w5,w0,w4],[w14,w10,w2,w1,w3,w5,w0,w4],[w9,w14,w2,w1,w3,w5,w0,w4],[w13,w14,w2,w3,w5,w0,w4],[w14,w2,w1,w38,w3,w5,w0,w4],[w13,w46,w2,w1,w3,w5,w0,w4],[w14,w2,w1,w3,w5,w0,w23],[w6,w14,w2,w1,w3,w5,w0],[w14,w2,w1,w3,w0,w4,w15],[w36,w14,w2,w1,w3,w0,w4],[w91,w2,w1,w5,w0,w7,w4],[w14,w2,w1,w5,w284,w7,w4],[w14,w2,w1,w5,w0,w215,w4],[w275,w2,w1,w5,w0,w7,w4],[w285,w2,w1,w3,w5,w0,w4],[w2,w1,w435,w5,w0,w7,w4],[w2,w1,w3,w5,w200,w0,w4],[w201,w2,w1,w3,w5,w0,w4],[w89,w2,w1,w38,w3,w5,w0,w4],[w13,w436,w2,w1,w3,w5,w0,w4],[w6,w89,w2,w1,w3,w5,w0],[w39,w26,w1,w5,w0,w7,w4],[w437,w26,w2,w1,w5,w0,w7,w4],[w172,w26,w2,w12,w5,w0,w7,w4],[w8,w26,w2,w12,w1,w0,w7,w4],[w101,w2,w1,w0,w7,w4],[w26,w2,w12,w1,w11,w0,w7,w4],[w39,w26,w1,w42,w5,w0,w7,w4],[w26,w2,w135,w1,w5,w0,w7,w4],[w67,w26,w2,w1,w5,w0,w7,w4],[w26,w2,w29,w12,w5,w0,w7,w4],[w26,w2,w43,w1,w5,w0,w7,w4],[w26,w2,w12,w1,w3,w5,w0,w4],[w170,w2,w1,w5,w40,w0,w7,w4],[w170,w2,w1,w5,w0,w7,w4],[w41,w26,w1,w5,w40,w0,w7,w4],[w41,w26,w1,w5,w0,w7,w4],[w84,w26,w2,w1,w5,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 1077 [194426356330029115,15780853900034117040,13221264495624257550,10682660654426468983,3960770167414333876,7371066277069804788,5287012608224833355,12835739570068471282,13093507261322173297,13142828192991918007,2179779731960759364,288231545921846107,10860880328807940580,1061604895195427039,16084906345734856521,10601076281825359859,16119805806810196766,5112060153949501603,11574419310741092959,16080583170306273769,8428010793296669520,11067271939109927860,13014166600165208191,16789966208242371515,843359563279455985,52708593244588208,13527523565906864571,4464029376793739371,2161270389732240383,13000602690285264738,16074468786145130166,4463184994341917808,3593865837660576427,17613473253549507837,7562475864901812301,11072821004588849743,18027796706025384505,18388031240249776508,5617170956479474200,14645135689022785920,11026183266718120346,5732222573125221188,13073733074469030991,12961088852022333446,1229135115125121535,2592190523243020288,26514586272989324,7725135570477560627,882135652973482291,11887338091562352307,3692585776371265599,16947332229507264512,16069725416223475891,16947945829101996548,1360140083839266563,3461758346813943600,16947613704500752384,3676608759768090803,12805276503523721451,13236215027337419601,6586051747928288119,306771625415424768,153650427832763312,6929644594239587419,2441005837318356998,3101585050022359810,765628098665252448,5436321625209707307,11181131085786073890,30103186637663131,153202965223291834,19303361162529444,1956732104343748651,13092441449499476402,13142828192991918007,196639518249086468,10304464980782931712,13492787349045333768,12290529794928477371,21317005743403017,7718606901000712465,8570467739771253567,13548199045835386880,11099474559629302182,13514304447267295,50938788875075632,12748283243251687275,11179535349250719752,25614296367105458,2164666676315954267,366162777943120763,11052079020542763999,2169011115738062619,16074787403190901223,12817559186674938449,18113321337351967202,16551423197143059773,17618217034220800080,5858611667691493133,9635544981591618060,357770031683554269,1004526691226915004,12805143072769532069,13380694201547627601,34756784036492985,12835922265880860433,6557271916820963845,5787130675210493019,8610198870804]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w9,w26,w1,w3,w5,w0,w4],[w26,w2,w16,w1,w3,w5,w0,w4],[w13,w26,w2,w1,w3,w5,w0,w4],[w6,w26,w2,w1,w3,w5,w0],[w2,w12,w1,w3,w11,w0,w4],[w2,w12,w1,w5,w88,w0,w4],[w10,w2,w1,w3,w11,w0,w4],[w10,w1,w3,w11,w0,w4],[w9,w2,w1,w3,w11,w0,w4],[w56,w1,w3,w11,w0,w4],[w2,w16,w1,w3,w11,w0,w4],[w13,w2,w1,w3,w11,w0,w4],[w6,w2,w1,w3,w11,w0],[w2,w277,w1,w5,w88,w0,w4],[w8,w2,w1,w37,w0,w4],[w10,w2,w1,w5,w37,w0,w4],[w2,w203,w1,w5,w37,w0,w4],[w134,w2,w1,w5,w37,w0,w4],[w2,w12,w1,w5,w37,w0,w4],[w54,w8,w2,w12,w1,w0,w7,w4],[w74,w2,w278,w1,w5,w0,w7,w4],[w8,w279,w2,w1,w5,w0,w7,w4],[w280,w8,w2,w1,w5,w0,w7,w4],[w8,w74,w2,w12,w5,w0,w7,w4],[w8,w74,w2,w1,w3,w0,w4],[w74,w2,w1,w3,w5,w0,w4],[w39,w8,w1,w42,w5,w0,w7,w4],[w39,w8,w1,w5,w0,w7,w4],[w8,w2,w135,w1,w5,w0,w7,w4],[w67,w8,w2,w1,w5,w0,w7,w4],[w8,w2,w29,w12,w5,w0,w7,w4],[w8,w2,w29,w1,w42,w0,w7,w4],[w8,w2,w29,w1,w3,w0,w4],[w8,w2,w43,w1,w5,w0,w7,w4],[w8,w2,w12,w1,w3,w5,w0,w4],[w8,w2,w12,w1,w3,w0,w4],[w2,w22,w1,w128,w5,w0,w7,w4],[w2,w1,w128,w5,w0,w7,w4],[w41,w8,w1,w5,w40,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 1056 [15344364263912413984,4898385272877640465,45403203442773327,12730145676571529695,1128429972738957222,16234901066079342069,7902072011381362161,202662747991962570,57142792577684863,2445736120068091243,13471763879072542859,1004565560063492577,14203778795869237410,6678184575882019167,1008333387515952207,1237465548030348450,15052649263740661548,14615628706100344266,16104325999412156146,17929920217657342080,7713577698608889683,1237488204037958443,2193518421185661996,2656855553710552383,17709772555425895415,4464582216025833722,1229492752248319389,5616263572956275167,15942165302833316066,17897137737040272880,17293880705550250196,7052631522227908786,2161657456254386109,18100897088061570294,2160233219943052511,18131271226679622423,12463025856328825751,12322037504520188383,16105802453236928508,13489652676362746164,10352398931960990394,12730286089017495499,6635209354108383242,16112487210308198236,76565926632938451,14807737680664595231,9151354359995752205,698059026688864012,16211560208538794910,2890732075949039089,16139501657548932319,2158033892873844036,17340070158554357816,17464954574518352743,1136118703046442832,1057758757382278645,13931004761240192223,5617891254966752966,6695434012822625333,9358287587533347948,5832321906226056702,2157224329387003756,14033116718223908649,16019830936336134373,3421629044210137818,18266485720606963151,1034750333026043933,9286256534059598351,8969233116117803259,689577942186496479,14492015779878965727,17682504229286941151,7268557039580809757,7371829167056637427,2160372159352864831,824097093541019590,1140500399578644959,4187767737826845151,10876722679465415135,2046005777595212255,2159868406940954893,8266123049419726666,12877679261119094315,12759468935236768758,12877778247155626466,16257434050634656658,11664193421129653761,14564062254257020409,1474049174675497439,11664312374753812254,13626768521911815675,2017659923866967836,13911901098894016799,2026074199683096321,16098961409432793088,16091625471673894772,7763479839628507297,16098981019326418722,17358768344783042676,8421568136258305354,13988944288348635594,1292849044237573085,16078123078412694751,15473665590435904161,12817045656633261019,16072429329796825543,13623935463457684641,2161306568246436364,877094911289944923,12303009487787437836,17991618799473724428,1980348395157441053,8716870039566572349,8195058044700949319,842700060405915543,153650771450134588,17334600728306917120,598403451508973117,17564052504836964624,16068847643855411997,30305358130097841,76644463220099362,193665300473396270,16139526610095636528,17319536847828943041,16142605250641992733,4331890389054490737,2158834423132635615,15170461057404967772,2159977989443165683,11577066482156184172,12317351049096462618,2158282719193145873,4331930149072948300,12402334005181608895,13679042132776328695,18285141302658064244,13518188407914699021,11023878549736911044,54259582505008188,12302459739954941103,17361924956774260556,16094726795535184074,7778777322169352675,17565108024423349423,2178683518743155144,2289786607187737676,167299005387512700,13092001500190088032,7039893374751848375,12785727940078535094,606092964069]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_3 : List (List Nat) := [[w41,w8,w1,w5,w0,w7,w4],[w84,w8,w2,w1,w5,w0,w7,w4],[w8,w2,w22,w1,w3,w0,w4],[w9,w8,w1,w3,w5,w0,w4],[w8,w2,w16,w1,w3,w5,w0,w4],[w13,w8,w2,w1,w3,w5,w0,w4],[w6,w8,w2,w1,w3,w5,w0],[w8,w10,w2,w1,w3,w0,w4],[w8,w1,w3,w33,w0,w4],[w9,w8,w2,w1,w3,w0,w4],[w9,w8,w1,w3,w0,w4],[w8,w2,w16,w1,w3,w0,w4],[w13,w8,w2,w1,w3,w0,w4],[w8,w2,w1,w79,w3,w0,w4],[w8,w2,w1,w3,w0,w23],[w6,w8,w2,w1,w3,w0,w4],[w6,w8,w2,w1,w3,w0],[w207,w2,w1,w3,w0,w4],[w438,w2,w1,w5,w0,w7],[w439,w2,w1,w3,w5,w0,w4],[w78,w2,w1,w3,w5,w0,w4],[w6,w137,w2,w1,w3,w5,w0],[w2,w43,w1,w5,w0,w7,w63],[w2,w12,w1,w5,w0,w213,w4],[w41,w2,w1,w5,w40,w0,w7,w63],[w41,w2,w1,w5,w0,w7,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_3 : LevelN true s27_T 7 s27_d_7_3 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 960 [2958285581845123551,3099801123093699328,15400084577217860063,18270822288359675063,17573078845767056669,15122839061848385869,15123049194401570332,5532943330217631230,13970692795026169676,16074403774547751875,193672102595654625,30117827193020450,17296830206353727967,11880419185931311693,9574545184239906828,7757919016519327502,16091631819053288944,3120415216411920464,15751950072432717211,809587943846845942,12762886741912576479,14988837935160357138,1058363699686847700,16215740283565899915,1348182533634530802,13600905929629406431,17359390711498129417,8758657076830067,34707135803876319,17765840952619281,17428736072946346224,11236493941763952117,16095304317994576880,5619069427847657713,2160867862585139228,16070883262159183839,5619350904371019444,1158516846768611340,10328475716330320608,50524984450830,1183406515760194527,5616046948795293185,17324852929905619068,17510804561489563693,4624616317127724109,8083387398396849648,3312682160342172383,5615988778042974112,15339172567207698428,1009614526578961906,522150039889314527,181515101140881039,1359824501488148254,16087189877449117170,17297431027707147538,16104113565075492173,16070834546652607250,16114211489495058450,415755450658587300,2735408638858040031,441190500945230506,5642434072485303007,10312668041414304991,2512846328228085647,16483494454136726464,12559969697204686320,5616289254964318687,4340606159617843150,16085799167913370335,17362748282349273569,18240386684021617197,17650978030697318669,3251022528136544813,1296225209965038668,12817029430907434207,8961914745922326013,17428753665195347836,17854452634043297274,13542661488346137133,77743027789885855,1011902588704043184,7146637782548349200,14830880313914028512,14097637998698114547,2240596751722345668,12961378523202654482,3311799658210134784,3313280293075607681,18189757823484878739,16222069195555189549,11758335629314706931,3310231565855487199,17522933170913013971,17565111471971773936,17637439352597451821,16190459456027324509,1193785893102424064,17871935961439268926,16073798204640035629,2252976236414304834,7218690022083534594,10677463257665777136,2036435247209005791,4818571629531881233,955571266631327227,5570145637914030559,222328993882042544,17312221729119306975,4624632707161964443,10249612902016549599,4818783628880522736,16123438714763554303,5618264583290351954,17644827560004411183,698228632851652890,12915789231511703854,13308666361991646012,2167166964199898814,2164857039302296038,2166759950433260007,3594074680141225531,13525482871443794576,216220190006772555,2452685027643404336,3315577020235881266,3458820452280107051,216176093585027345,13567229904825872,3187382075859709968,5420942292625865516,10439078111522671419,12948901933299774388,15797461165134394061,6980358803073479645,3657225485488617661,3185001746559710091,15424251702773938355,12712642361387003019,13021241006441673911,265720850722221501,403805876267]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_4 : List (List Nat) := [[w84,w2,w1,w5,w0,w7,w63],[w286,w2,w1,w3,w5,w0,w4],[w208,w2,w1,w3,w0,w4],[w41,w80,w2,w1,w5,w0,w7],[w80,w2,w22,w1,w3,w5,w0],[w80,w2,w216,w5,w0,w7],[w2,w1,w3,w5,w136,w0,w4],[w281,w2,w1,w3,w5,w0,w4],[w6,w80,w2,w1,w3,w5,w0],[w2,w29,w1,w287,w5,w0,w4],[w2,w1,w287,w5,w0,w4],[w39,w2,w1,w42,w3,w5,w0,w4],[w39,w2,w440,w1,w5,w0,w7,w4],[w39,w2,w29,w1,w5,w0,w7,w4],[w39,w2,w12,w1,w5,w7,w4],[w39,w2,w1,w3,w5,w0,w4],[w39,w2,w1,w5,w40,w7,w4],[w204,w2,w1,w5,w0,w7,w4],[w2,w135,w1,w3,w5,w0,w4],[w67,w2,w1,w3,w5,w0,w4],[w441,w2,w1,w5,w0,w7,w4],[w442,w2,w1,w5,w0,w7,w4],[w2,w29,w12,w42,w5,w7,w4],[w2,w29,w12,w3,w5,w0,w4],[w10,w2,w29,w1,w3,w5,w0,w4],[w9,w2,w29,w1,w3,w5,w0,w4],[w13,w2,w29,w3,w5,w0,w4],[w2,w16,w1,w42,w3,w5,w0,w4],[w13,w2,w1,w42,w3,w5,w0,w4],[w6,w2,w29,w1,w3,w5,w0],[w443,w2,w1,w5,w214,w0,w4],[w157,w2,w1,w5,w0,w7,w4],[w205,w2,w1,w5,w0,w7,w4],[w2,w43,w1,w3,w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_4 : LevelN true s27_T 7 s27_d_7_4 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 1005 [13142545733125880795,13020818789751051197,4025571226502161332,11780813250398748029,4621263562689481233,11068918662164691899,12961427966063028992,11385417758903671561,1779989739316392929,3310956667145521950,5425680816191693125,1224983154358893371,1176897389294824096,5971510326912475166,12937453919079182646,801082049124787728,1288225069563240478,16192658504385706782,18057907490279992833,39277853924152621,2317586149327459039,341072080392629147,798789740066181392,4805388083999080720,3022033070992964539,7710315991220302816,227977345118842352,79010016802308894,599787394768569091,3310430369256175280,75154920625975365,16792070518786230023,215744659934760449,45845368128151083,16070175180367735712,17906815521682210737,13357922271522174253,6980373244584598337,12996056105979785033,14208280975358423989,13528182967220473924,12879093619275997707,3318399618190945211,16070084879153553156,16209912946450364048,5023122959104325041,5021513859458295300,2905298627004314080,5312475540466916226,12952879316077340235,3310220519448790453,13381395486535106566,3189728399207451593,13527313221484057395,1005447938428351019,4941650116223295447,5886685591926683604,5312475249419289120,5405545899156530763,2328837874537660491,4159552936348441346,5405168032285742693,13055359254540124235,12804312612661747468,1955041936762450359,4666934864025649586,17982605178858715963,12297408304156098109,12290932034981915577,10431230189607299641,17307656597068753203,17465767682484482653,12320206856560260653,11181002962205879069,2729061658720381586,13772276365986770420,3710009151038859667,3312592464642816579,12372720422791455766,1237980493813970169,17537825112137335601,12733034119338783206,1230380967930835254,9572228040747827,10020808262686586288,4899991161438864304,16078444756865471744,11212632352632452706,16076818813674724484,13020404276247510209,1968573803578928628,11188550848927323419,16081378225710466203,7124486552447966657,3310221269001352264,4840407290303778934,4765446583294811972,5280959039526854444,10678818867055222596,221831361324]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_5 : List (List Nat) := [[w2,w43,w1,w5,w0,w7,w15],[w10,w2,w12,w1,w3,w5,w0,w4],[w2,w12,w1,w3,w5,w33,w0,w4],[w9,w2,w12,w1,w3,w5,w0,w4],[w56,w2,w12,w1,w3,w5,w0,w4],[w2,w166,w1,w3,w5,w0,w4],[w55,w2,w1,w3,w5,w0,w4],[w2,w16,w12,w3,w5,w0,w4],[w2,w12,w1,w3,w5,w0,w23],[w6,w2,w12,w1,w3,w5,w0],[w2,w12,w1,w3,w0,w4,w15],[w36,w2,w12,w1,w3,w0,w4],[w288,w2,w12,w1,w5,w0,w7,w4],[w24,w2,w12,w1,w5,w0,w7,w4],[w2,w12,w1,w5,w0,w215,w4],[w2,w34,w12,w1,w5,w0,w7,w4],[w289,w2,w12,w1,w5,w0,w7,w4],[w2,w22,w1,w290,w5,w0,w4],[w2,w444,w5,w0,w7,w4],[w2,w1,w290,w5,w0,w4],[w2,w22,w1,w104,w5,w0,w7,w4],[w41,w59,w2,w1,w5,w0,w7,w4],[w41,w2,w1,w3,w5,w40,w0,w4],[w41,w2,w1,w5,w40,w0,w7,w15],[w41,w2,w1,w209,w5,w0,w7,w4],[w2,w1,w104,w5,w0,w7,w4],[w41,w2,w1,w3,w5,w0,w4],[w291,w2,w22,w1,w5,w0,w7,w4],[w59,w2,w1,w3,w40,w0,w4],[w170,w59,w2,w1,w5,w0,w7,w4],[w59,w282,w2,w1,w5,w0,w7,w4],[w291,w2,w1,w5,w0,w7,w4],[w59,w2,w1,w3,w0,w4],[w84,w2,w1,w3,w5,w0,w4],[w84,w2,w1,w5,w0,w7,w15],[w10,w2,w22,w1,w3,w5,w0,w4],[w9,w2,w22,w1,w3,w5,w0,w4],[w2,w206,w1,w3,w5,w0,w4],[w2,w22,w1,w3,w5,w53,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_5 : LevelN true s27_T 7 s27_d_7_5 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 951 [13502600776769027035,12731873735251112884,4289975448311283156,3232242285835705147,15797302904293305843,18056264322813647675,3312034202614739989,16083302009127755718,574943151451274850,908121613419629068,8277605317387176890,3312175283336326640,14175973702789480487,8277339300108033842,5098009904361204483,16088191285785326836,4932249956641950608,4924455226438792884,10597326481491868612,16509616185181351412,17650808244588958175,17956859100832699108,12616603447410545501,16985781071632997886,932782847328184976,8277407962372876953,4113525833886200984,10098179535807767027,9078691623532785452,3200765407385411435,16081247252467428369,14974724684196137330,3746418049879818952,16369579909879893548,16133633278459608834,3692591862613734002,4085635611135521151,10024505962426840011,13597213344999902187,17516736680192691896,1238954088787915543,3688319712657941043,13308668155926350894,3543227677421613256,10073197870916504746,4085635619801478123,10030367360810693393,8888728343719128299,6591952319707779295,285696624073335519,2464382384262545791,3919093795919541004,14642100281014956227,9823439215955414155,14695703940794358615,4469548863058827397,194411447992720939,16645351501912344976,6773944611101364303,137674257058508775,16070849107981118334,1213489153649521221,17632085447828959602,18136482852670140729,7908103174513528093,13765302785771888480,13860753701886242237,1274800329058692593,13165631085342628891,9430261326157363641,7753695543120375282,2450076223761842911,13524754287151295986,13527504921662896923,16161960969252537055,8220477211001488050,1998384381236569371,2212397298450948385,16952718845630434883,2049946470220828977,8755806340874616907,129059435938967580,8897805897172103605,5413972627596975195,17429097880991308800,11180171228122163245,11100793781193099700,901528115960808451,16225980463008770820,2126507363084790593,4767422259574868254,17860073993840929345,2182308794451465339,3740290014338365401,13142545732866886475,3312359814838726832,9068907402905926648,15797302904297631219,10858340190540127035,12370196709243956137,3310521617386495851,3312759462616555305,16082813429718835033,6187672740433296593,12190674175572651506,17784239299536215817,11592103360489708829,4118082214261668170,16135721485178868495,3312982060658245189,169446361]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_6 : List (List Nat) := [[w2,w1,w3,w5,w53,w0,w4],[w48,w2,w1,w3,w5,w0,w4],[w167,w2,w1,w3,w5,w40,w0,w4],[w167,w2,w1,w3,w5,w0,w4],[w2,w16,w22,w3,w5,w0,w4],[w6,w2,w22,w1,w3,w5,w0],[w2,w22,w1,w3,w0,w15],[w24,w2,w22,w1,w5,w0,w7],[w2,w173,w22,w1,w5,w0,w7],[w173,w22,w1,w5,w0,w7],[w9,w10,w2,w1,w3,w5,w0,w4],[w9,w10,w1,w3,w5,w0,w4],[w72,w10,w2,w1,w3,w5,w0,w4],[w72,w2,w1,w3,w5,w0,w4],[w62,w10,w2,w1,w3,w5,w0,w4],[w62,w10,w2,w1,w3,w0,w4],[w10,w2,w1,w3,w5,w0,w111],[w32,w10,w2,w1,w3,w5,w0,w4],[w32,w10,w2,w1,w3,w5,w0],[w32,w2,w1,w3,w5,w0,w4],[w32,w2,w1,w3,w5,w0],[w10,w1,w3,w5,w33,w0,w4],[w10,w2,w16,w1,w5,w0,w4],[w13,w10,w2,w1,w3,w5,w0,w4],[w13,w10,w2,w1,w5,w0,w4],[w10,w2,w1,w79,w5,w0,w4],[w10,w2,w1,w3,w5,w0,w23],[w6,w10,w2,w1,w3,w5,w0,w4],[w6,w10,w2,w1,w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_6 : LevelN true s27_T 7 s27_d_7_6 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 1054 [16135586020334379487,5971752263589236370,15099704838894837654,10090928461620845086,16082814825330239884,15175892363117179554,7340847520776322782,13504656991827910474,43251218613314747,14526895364417904528,13525606673374419384,10583205334648174923,13387956482320758727,4153127236984913564,16083555739661106499,17295716627654376352,13527426678794032989,16121685359625419697,7740335240125479840,8493678537494629875,2159133604505529842,17983694170829843486,17955281690991098125,16084257990393111529,3688705577840754082,17308246047095759786,3311151640931783773,11736155303100412313,17380201762512317937,12762272854594237789,8011996499530550072,16070130856893598466,3310956129278429842,4192285635403387386,7124466418344144371,1179683986449578170,12912660930774052339,12961794082680812284,16097639762008915640,6768928938911599776,6772115176311292004,800283934458843477,16479200976154177803,2166296545368685313,5425433131757056059,4272527801730138544,2182857321497705233,266241259007433531,3335845780346023995,13669801130691808059,3110645380311921330,194462936579440699,11168992144609227248,12817478670982258432,7776574055292826614,16072902486712040783,10028953142825973170,12889191280272829706,12230419750834003770,5103179469926536922,18424065079018568635,3311246807936868125,17295862166594991051,1059154242392808237,12875794293817784752,5827494588578181122,11592101616222598840,193702251810649789,12712301719608830827,9646546626905813682,7718094381876687542,770924137629480624,17778106723667215024,30118002635245661,12683195240436075184,3244474136514226946,13025218263581200864,17708962335674794034,16116993316995689517,16081627888061778114,3653227901025646274,16130537027895782347,7740289965543178162,18064344785827012080,3023809545960632093,11146463022541037419,16069725416223476138,771206478303022752,844631813128960,13735296555008735,17018537580310474803,14041945921580696035,4085623778170822411,194462953759245195,12721330970251665152,14644773617032540942,10055249252431640755,16070728790023605936,194449590952067538,17323940981597712491,132491017935928621,4782659439455570602,16098099737206896308,5700991089671404848,5827494560535802911,13516955775140947636,3313969689203175654,10173058517567499734,13875836369893970655,13167293771287813943,16086008852174941686,3313737515842669778,11952299621216542662,14042125482755746804,3311204415222386160,9209164108362014636,16136677906353880281,16348063546234819170,3098776712102424048,770115995848872192,16098964260299696926,14317060863910394021,12875838617061029560,3310263547236630486,7718618562397143102,11952389595352191711,3155909206556346032,7714291619833327891,17293926120577752832,5633422625572089389,7710222746144041773,12721380231833842207,3312032156808457718,11239491256833994859,7740488389713125227,1899945916507319085]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_7 : List (List Nat) := [[w6,w10,w2,w1,w5,w0,w4],[w6,w10,w2,w1,w5,w0],[w10,w2,w1,w3,w0,w4,w15],[w36,w10,w2,w1,w3,w0,w4],[w2,w16,w1,w3,w5,w33,w0,w4],[w13,w2,w1,w3,w5,w33,w0,w4],[w2,w445,w1,w3,w5,w0,w4],[w6,w2,w1,w3,w5,w33,w0],[w98,w9,w2,w1,w3,w5,w0,w4],[w9,w2,w87,w1,w3,w5,w0,w4],[w2,w87,w1,w3,w5,w0,w4],[w78,w9,w2,w1,w3,w5,w0,w4],[w9,w2,w1,w3,w5,w130,w0,w4],[w2,w1,w3,w5,w130,w0,w4],[w9,w56,w1,w3,w5,w0,w4],[w9,w2,w16,w1,w3,w5,w0,w4],[w9,w2,w16,w1,w5,w0,w4],[w9,w13,w2,w1,w3,w5,w0,w4],[w9,w13,w2,w1,w5,w0,w4],[w9,w2,w1,w79,w3,w5,w0,w4],[w9,w2,w1,w79,w5,w0,w4],[w9,w2,w1,w3,w5,w0,w23],[w9,w6,w2,w1,w3,w5,w0,w4],[w9,w6,w2,w1,w3,w5,w0],[w9,w6,w2,w1,w5,w0,w4],[w9,w6,w2,w1,w5,w0],[w9,w2,w1,w3,w0,w4,w15],[w36,w9,w2,w1,w3,w0,w4],[w210,w2,w1,w3,w5,w0,w4],[w210,w2,w3,w5,w0,w4],[w2,w446,w1,w3,w5,w0],[w13,w56,w2,w1,w3,w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_7 : LevelN true s27_T 7 s27_d_7_7 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 1017 [712376990316540896,18040847630515045072,1183042283582124139,12889490151569223937,6768914169279983626,6768911056752345099,16347785219134128277,3314335823429820172,13105227722847870974,15041510315038551544,3312316022137942738,12889085727206661935,12889138646375379158,7719717055572422139,598724067314021855,18067423415509956063,17311922706954498232,13105193673370394413,10317174943886224892,8011323823594845663,13308141072702045168,487196974085881534,12623009897051308767,15194864750875885312,16068848499311914488,352088913765858965,3317558491825824479,72596414676524801,16198546260317363968,12683205049158675953,14041960923728363192,39175530792279815,17968784044994670064,17775811280624920031,3967092745270431517,11944060533566784991,17497293383415913968,16186124373380935453,5379868753566662566,691592745437150139,71826627879764656,3312028159078698480,12682982002605154365,49822173879927484,17781864585973248267,207043878818005062,11128921472441007609,3476200585840152735,3313085678972706217,13525613884857817344,17431518710001113419,13836469686800433213,433436074374791949,8087884448795656979,4222845934599406256,12826826989507773104,237489787137733296,4468084160682254083,2165473859051849535,7756817584915939371,6770088250916737759,4466167712004829436,16158342302790836160,12297094151801577599,2161604293492146244,16097287775518449502,6773136625031312976,18325020843523301229,16122145572967625021,15605780974828125397,11577233003229822449,3314296847944689097,16109725451051851553,11661753197221513747,12358123496212020730,18164106916181963850,17326156853156884541,10326294313509535325,16082404836125176278,1431895218095781601,12731958875130052095,12836348610592452086,795759505836802054,194538653432930321,154212683535373791,16108404272226041869,3102400773656413187,6773378513255729931,9308365249549766828,3098636239038045952,936994832158383600,16069706796213801696,10461287658060252419,2584857544921064415,273535638239711541,13030269218254745776,2584892729439731384,12948657126682521607,17677155663067426294,18019710851250053063,16114229077671399485,16564025428173447141,76843655940423166,17343556572588389087,31593302957514813,12843693922519760368,17717114058764717312,43116209782275569,3698615382111711,279155273196590559,17560343092490550774,17455372729689402157,17296933294695708127,8961588028410745014,17998036690873480671,2539449730341036093,17668711242999739359,2584785635422228317,13789453567994432781,16071746040997753823,16069044615502630645,16070537678795175170,16140722875134838835,7924985004897989234,13765590769092386576,16999834051575329551,14068667038818177163,3737792045280595440,12190663803225062909,17295764168617357312,6768925436571304509,3737956070901080070,16077302897131393055,16972659881539733682,2448470678997995,18362828325115139039,11532035447458922077,13527476420623378688,16171181406802678020,10655569506490916497,9214398449484272591,3316345733026349744,10232461052394685407,627068188213591219,7862731580412309547,13854162708437364122,8511287]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_8 : List (List Nat) := [[w6,w56,w2,w1,w3,w5,w0],[w2,w16,w1,w160,w3,w5,w0,w4],[w30,w2,w1,w38,w3,w5,w0,w4],[w30,w2,w1,w3,w5,w0,w4],[w13,w2,w16,w3,w5,w0,w4],[w2,w16,w1,w3,w5,w50,w4],[w18,w2,w38,w3,w5,w0,w4],[w18,w2,w1,w3,w5,w0,w4],[w18,w2,w3,w5,w0,w4],[w2,w16,w1,w3,w5,w0,w133],[w20,w2,w1,w38,w3,w5,w0],[w20,w2,w1,w3,w5,w0,w4],[w20,w2,w1,w3,w5,w0],[w2,w16,w1,w38,w5,w0,w4],[w13,w2,w1,w38,w3,w5,w0,w4],[w13,w2,w1,w38,w5,w0,w4],[w2,w16,w1,w3,w5,w0,w23],[w6,w2,w16,w1,w3,w5,w0],[w2,w16,w1,w3,w0,w4,w15],[w36,w2,w16,w1,w3,w0,w4],[w13,w2,w202,w1,w3,w5,w0,w4],[w13,w103,w2,w1,w3,w5,w0,w4],[w52,w2,w1,w3,w5,w0,w4],[w2,w102,w1,w3,w5,w0,w4],[w2,w1,w3,w5,w168,w0,w4],[w13,w57,w2,w1,w3,w5,w0,w4],[w13,w57,w2,w1,w5,w0,w4],[w13,w2,w1,w3,w5,w0,w23],[w13,w6,w2,w1,w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_8 : LevelN true s27_T 7 s27_d_7_8 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 1110 [4890631993286607839,220618236509487107,3242641669312732976,8101404739594349312,3098538244863078400,5827409158377746576,495126608177544693,13462437666496454060,17817330709039592523,16110569933257016381,13518303344052795971,4890665299696401152,12903152388299013052,15072982389185443510,4890703522996871647,4918765815796612605,4467363982918677551,11736140101922840325,17958553947151680252,16081222888508354669,12258410399970271266,7923032271977933721,3314262229971810768,11226288308114921746,11039798178034028025,2203155867608641011,6070274936587629419,17073168037660083167,17920355739294114527,7729414177223365949,4614372404116239428,11870119432567831364,17641408518340811082,5274328667548225853,16088064347532249417,5280832617178150739,17713465936285609545,7719519376010891053,16275834230152428975,4525769396341321211,7747666898368172516,16096132565573123571,11045434006811101779,7796080559679172080,15489789432362771167,12785149353593272729,12819833792400396089,12974460868523406134,17777031807355838280,4927551504830644541,4487366297109478900,4930067533413807211,1997815454409621556,1493993525400550321,12416773777946264641,4914609910084739807,15365705424580619316,17524785173730554796,14065941230273164605,17570017668485550874,4846870741240452669,16131662932682435380,14506621527023024643,3313771776631643642,4846791580343776386,16110761162708872046,16134178638657438486,13349984013933386018,8277410112547146683,10721886668824286280,10627544384916927676,5305924230619479540,17602806895980821321,5353297813153244221,13596900078424089754,16098966888755149132,7745183872189910019,13826005461401299982,14320909015631918774,14515909801995415798,3716153548870174408,12912818617997247340,4464950013087200054,12912878059166752720,16948105387071037238,3941759553505539375,1648040160852699955,17658457174924517127,1008440439863465533,1230380066719609707,14010123461450981171,15721489324840268531,12818208586971804467,14367572775024677118,18060397929762024470,11325973076592571216,16135047037815624671,1239354585990248864,12912671098951037745,17973031818873320254,16115808635344367933,1007300924480198755,2962801292165217289,16126277266456619332,4806113926030960560,16073657561310870459,16136166508217708854,5268640295676669955,10446397599189432431,7196546416514458591,1674759016921054718,16127739900964307977,13527199837269652881,10439137959354706603,17950865559172419995,16135603562599360317,17307389302217244179,4844354355684479853,3750934134045915924,16972695574033932467,11870270059261793331,13523382190847512473,13527486390974655418,5378659416567167929,10671832997919540394,18211634696218952777,14467451738105249878,18301897907712889016,10129993870562834143,3665785584954823391,17926516498089166515,17538106786135693117,1240679864780146493,849829258336337971,4018024004759801105,18019992537652203315,17540169473009355037,14004599909168]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_9 : List (List Nat) := [[w13,w2,w1,w3,w0,w4,w15],[w36,w13,w2,w1,w3,w0,w4],[w99,w2,w1,w79,w3,w5,w0,w4],[w99,w2,w1,w3,w5,w0,w4],[w169,w2,w1,w3,w5,w0,w4],[w6,w2,w1,w79,w3,w5,w0],[w6,w21,w1,w3,w5,w0,w4],[w21,w1,w3,w5,w0,w4],[w6,w17,w2,w1,w3,w5,w0,w4],[w6,w17,w1,w3,w5,w0,w4],[w17,w2,w1,w3,w5,w0,w4],[w17,w1,w3,w5,w0,w4],[w2,w49,w1,w3,w5,w0,w4],[w6,w2,w1,w3,w0,w15],[w36,w6,w2,w1,w3,w0],[w78,w6,w2,w1,w3,w5,w0],[w6,w2,w21,w1,w3,w5,w0],[w6,w21,w1,w3,w5,w0],[w447,w6,w2,w1,w3,w5,w0],[w6,w17,w2,w1,w3,w5,w0],[w6,w17,w1,w3,w5,w0],[w48,w6,w2,w1,w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_9 : LevelN true s27_T 7 s27_d_7_9 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 1014 [16950620130808557571,3679776908804044979,16072834642623991586,3401122014887473187,4020796040278851251,14632774901229939486,3684220093701807921,4518178272012852992,17429738724525151115,13597470110749233725,16098964639014991820,11144442632299787570,13363269856997871617,481903872155795632,4463070185765658414,12802073051513028743,10640480603637592608,16103801609219399627,14525122121604765490,16069741847073861175,3665668566984362099,12937487891504897592,238129907635523768,4242453192769056991,753191157571433216,936189071891840496,627068188219882675,13742927962423861983,16108822472902445246,1227264983372268661,18066792298706965291,14356895322158134061,229685655465980895,4085762360120914091,12370049468897888947,17558181086101157347,10030369857258387261,2305861742427648907,1154253817465809698,12739279449617083889,17294010714524213002,48165269457798189,4376569752658641584,16116987445374921643,770177928175071619,12683204437182524915,13308667963947338556,10052583070499389118,3459620692650102448,14637789084352826121,12254762511690378742,9542552088735205922,10610090064999983769,230589844654143177,17815673275540992991,1240809812092661235,5106953578306985777,17645911535579647257,946845822277959213,12918643644479484043,13309229311945067324,1550328360605367998,238150743434477041,593909399987909599,14628689090268172771,626090774183685616,13309204785384861931,9365269716282556088,15335619929613271523,17523509449584773940,16111942084358819373,16070958789099205954,9502481130570512515,16137644279662051338,7939265655410262102,3737814233900770015,4818570171706711553,51859509616511158,76581906950590411,7924277204165398784,4463114532002922517,14428956547645710200,4463120010910233395,16084800543310868647,16083294212383617622,16347791043058142851,10655245405020630518,4124716727602708481,1117983333001125771,12955515479736925363,12721415417823441720,217026762792513550,1229495364901884639,3675782318010682624,3458811921815515136,17293884708136387551,17567358192334128957,17496503249089064493,17446761604028909885,4376570351437187873,18438545557438784223,16100999728264642349,13339087598027404083,16101545122685116331,10082411175249575649,9502466630878486323,17815671347899735608,14643651598918582771,4467538804897346507,8736406325009558377,16111977288942477227,12955511144956082835,3690897580108270396,10082411175379463051,2769136576953778659,3310606280614438623,10030876273050585898,16413436983820368051,14642110185208559556,18271630643113816799,230681710939051053]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_10 : List (List Nat) := [[w6,w2,w49,w1,w3,w5,w0],[w24,w2,w1,w3,w0,w4],[w2,w34,w1,w3,w0,w4],[w292,w2,w1,w5,w0,w7,w4],[w292,w2,w1,w5,w284,w7,w4],[w448,w2,w1,w5,w0,w7,w4],[w449,w2,w1,w293,w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_10 : LevelN true s27_T 7 s27_d_7_10 := levelStep_fast (nl := 710) (nx := s27_x_6) (decHints s27_P 269 [7813250040136744435,17350965507896768195,16071691167789432621,4373298063724461122,12999323163406040243,1005393579058180924,15221592659045179451,17959780698319360736,4467411841097036767,3310575007874408218,17683066944358572538,9502364437489584701,3310955302042853140,3318526067346890943,4196782436095496721,4466655651975099359,17429430208492199770,16089740760116613741,6565710062393630006,178774523258189147,3142275774583372667,409836051666198651,12707751072864361307,12877392232711079349,265777688898351280,19615473655809456,8864521245764726875,13382924264533614715,6582991049539848114,2306084056667456256,1229565418735876866,12683036914065126579,34880028728]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := (((s27_d_7_0 ++ s27_d_7_1) ++ (s27_d_7_2 ++ (s27_d_7_3 ++ s27_d_7_4))) ++ ((s27_d_7_5 ++ (s27_d_7_6 ++ s27_d_7_7)) ++ (s27_d_7_8 ++ (s27_d_7_9 ++ s27_d_7_10))))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append (LevelN_append (LevelN_append s27_l_7_0 s27_l_7_1) (LevelN_append s27_l_7_2 (LevelN_append s27_l_7_3 s27_l_7_4))) (LevelN_append (LevelN_append s27_l_7_5 (LevelN_append s27_l_7_6 s27_l_7_7)) (LevelN_append s27_l_7_8 (LevelN_append s27_l_7_9 s27_l_7_10))))
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 353 = s27_d_7.length := by decide +kernel
def s27_d_8_0 : List (List Nat) := [[w89,w14,w2,w5,w0,w7,w4],[w172,w2,w1,w5,w0,w7,w4],[w14,w2,w1,w5,w113,w0,w7,w4],[w25,w46,w2,w1,w5,w0,w7,w4],[w25,w2,w1,w5,w0,w7,w4],[w100,w2,w1,w5,w0,w7,w4],[w76,w2,w1,w5,w0,w7,w4],[w211,w2,w1,w5,w0,w7,w4],[w212,w2,w1,w5,w0,w7,w4],[w14,w26,w2,w1,w5,w0,w7,w4],[w14,w2,w1,w5,w11,w0,w7,w4],[w54,w14,w2,w1,w5,w0,w7,w4],[w8,w14,w2,w1,w5,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_0 : LevelN true s27_T 8 s27_d_8_0 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 915 [8684038554279153179,9431960503789791865,12067539130965992792,12961546644691627642,1104965894800444034,13077142379337363024,6220976702116025685,651061645617220438,10420686210000563721,13109342266658704,13857613704450343065,6124914568672663897,13194233365922951173,9511814588775029073,6574704191123460104,8481883970633955250,16690293182790523,1034497180338838331,4277018543301846448,3412421481247808540,555019956463558473,12978042918009033218,12959020456013566961,13014068318434604471,13116176134598238969,17296090862668805299,288845395017445585,15295208789373181742,411432854059107763,17451246186586135357,6565687707676131429,4412220347162248628,2676639583772606523,6464243631016936181,17420460243914478932,16407145737305922723,16407146447751020161,1982068151619444353,9819295404830066616,11194177727766430136,2199309907665442117,4749200801689499551,14935599224973048606,6133416605767114311,6508509956163916959,6464166690962111317,656964679965709723,13447549797891320585,12723224239513948388,16481251777470312594,6104546514965936054,2370218638088805195,13021977818722251339,13380445962006672567,16158980395851102644,5405076203058693554,4925601002121150238,5420959885060912219,3102682034774192219,13093190258443307779,1968164179415512245,8575348127603773874,17422811634010825216,17488235764090084368,1016411638478191373,3317641923803968848,2233909526585089031,13844636414808819167,3311904274610363513,8619176108306082661,13074714746184786160,3100446910849162097,12285586100877003295,1953157416492235431,1016411639886492082,17341849256466019664,535959271029831181,2241864823918567968,16080994295681511879,536053426984912736,8205559601236656156,9729835343686376861,8609123751889119048,9596594472220557856,137250348590964267,950025325562965767,0]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_1 : List (List Nat) := [[w14,w46,w2,w1,w5,w0,w7,w4],[w89,w46,w2,w1,w5,w0,w7,w4],[w14,w2,w1,w5,w0,w7,w4,w63],[w112,w14,w2,w1,w5,w0,w7,w4],[w14,w2,w12,w5,w0,w7,w4],[w14,w2,w22,w5,w0,w7,w4],[w14,w2,w1,w42,w5,w0,w7,w4],[w294,w46,w2,w1,w5,w0,w7,w4],[w14,w2,w1,w3,w5,w0,w4],[w14,w2,w1,w5,w0,w7,w4,w15],[w36,w14,w2,w1,w5,w0,w7,w4],[w450,w2,w1,w5,w0,w7,w4],[w451,w2,w1,w5,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_1 : LevelN true s27_T 8 s27_d_8_1 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 987 [1980312258222340232,9890712925310058936,10717365646376626104,313071512198855424,9489089133504053488,4268137597857560456,4964084548309737352,13293351149432763368,9255023384880187319,12262042973501070216,8613275542519668779,76692532557252736,3101585048690481979,8337489335391570907,8587084344449529659,8430903360711499376,12715632080270881205,3136624700883432461,12710678818025302007,360381751255327153,12251066617593597467,12947867652335564587,338527194965065149,4253620358617085542,13668555711674822663,9779488010350042637,13297111193625131131,16543316089748817847,3438496253677620865,4294931143263903630,3350926276985347035,12318463315371044485,10802051089107205017,8459279991700568730,11913461945944896229,2186249500276119898,17294009670906224135,12274939582895292565,11145388252206260661,9910885503673233408,10762292528230837120,2980075931507830260,13525584804049071602,8198592601720428875,9842770228039877048,614806221474121736,8277405170783240271,16717492683206041637,16086874065297979313,2342348687325136498,614742518619471874,17942352642852269696,18212279790168154103,2315625298415699757,18321451855457370847,17995147958248141869,3311007814402020653,2661735063374924533,10440466739490844672,11576960374701462240,11577733852169958393,3567659706912254605,40537843993417968,268245859080140272,12876844382043513374,2328454149700759728,4251512594761458258,5764659204068935424,17722421113695574864,9261126925463434720,11574428540500881536,5791737147195545088,23926342346110725,2162765771835459712,12732436724042674210,15781651053522760368,3347265268512456923,8482384177284974453,7451055137117150071,3151972066454828215,5773750476393078814,411436664047206832,1058591128048611451,12709264023678988443,8103584798184244996,12989984277737271408,25714407357754181,6576859324388236123,3016112]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_2 : List (List Nat) := [[w452,w2,w1,w5,w0,w7,w4],[w285,w2,w1,w5,w0,w7,w4],[w453,w2,w1,w5,w0,w7,w4],[w2,w454,w1,w5,w0,w7,w4],[w89,w2,w1,w42,w5,w0,w7,w4],[w89,w2,w1,w3,w5,w0,w4],[w172,w26,w2,w1,w5,w0,w7,w4],[w455,w2,w1,w5,w0,w7,w4],[w8,w26,w2,w1,w0,w7,w4],[w456,w2,w1,w5,w0,w7,w4],[w457,w2,w1,w5,w0,w7,w4],[w26,w2,w1,w11,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_2 : LevelN true s27_T 8 s27_d_8_2 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 716 [9763929828095455720,8536417751617091447,16751172288584895350,425728704055369329,8654660335338371102,13266347229248116056,6148638027797584001,5219795606948238934,14881871221044195816,9430610943730278021,2843832842520111966,8482384177284974375,16666545874624027511,16335088801852313679,556023819222312113,8101983450766444295,13021396873350957936,2644191647926170801,13237407191519309899,340501956472911285,2173931594280994679,16479762142931394123,13021513676768851377,530149359097263541,2331557317846773236,1174238494725748738,1982068104083570689,614774354521620968,7998398225325926430,144678196059504642,2958644252556078,71505685004550401,11574437588351625641,17501261028306153246,3310176628437147658,1088925727125667865,16080994294406443457,23927313809866944,15109451444186550300,16511633646569201157,6320051132505896305,6438376821059073403,15998195335626643029,6773952316960998117,2481794449670779426,1938519345188269570,17658046176190461726,16334574548269363423,13063553904820621569,5410144029695586740,5430016768644696923,93186134205242126,12890348737037197598,3110644843078202034,12835564697015476539,1230972653751978836,13022075540078662162,13381524562227082423,1576292931702403380,1419393313969529163,1419393317399945547,2315378120694620491,17806689631164302255,16647043612158322656,3593624167114502834,5047956568034119157,16221451003447287339,5]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_3 : List (List Nat) := [[w26,w2,w29,w1,w5,w0,w7,w4],[w26,w2,w12,w1,w5,w0,w7,w4],[w26,w2,w22,w1,w5,w0,w7,w4],[w26,w2,w1,w3,w5,w0,w4],[w2,w222,w1,w5,w0,w7,w4],[w2,w12,w1,w5,w11,w0,w7,w4],[w2,w1,w3,w11,w0,w4],[w2,w1,w5,w88,w0,w4],[w2,w458,w1,w5,w0,w7,w4],[w2,w1,w5,w37,w0,w4],[w54,w8,w2,w1,w0,w7,w4],[w54,w2,w12,w1,w5,w0,w7,w4],[w8,w74,w2,w1,w5,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_3 : LevelN true s27_T 8 s27_d_8_3 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 847 [8192522827627581474,9818415979013277045,31558254314917360,135795814402960880,1220773968950927889,16080994362669503199,6730336976016118464,383298614162760209,1969510052964867208,10583349477917793117,6591997792392426931,4313847264318235343,5989213418126690076,13911362160601009164,1004908888674333378,3238847563085733180,16561546983424201615,12190670052132720881,1229250644666806543,10583416440698721537,367917488711685390,6994277464934484033,17955271174070669414,135390636331279071,17370120926054719761,1005062156256746029,16138383139131186508,2459494661355852992,11172515884526776560,4818581186389477808,17717264357084150530,17703436911010259092,16331474962162361613,16089125037530892529,17555839680771922512,16233838334967760909,13050888655366004210,16318607936821352305,16293485977248700305,8887771766771818929,1232114609592554933,1289598381599036950,4566114745406186046,2160001722961944442,17537825144184900691,15438176854879559523,2675847416552497353,3128891207868484738,15042797991702355755,11320814828986371161,1125174289194434318,17780456573168042176,13132350670735543402,4746631339401656247,4313617465845877926,17319729396897464543,2859516722477495325,2166421655115475471,7706189324168315711,3310950714143714652,16081823904761228746,17845497997708635457,9110626702221780848,13709484061202937151,4571424384563081906,16328682923645563125,6778679672071400950,17430367963475719509,16215501867736507648,8887099268424998433,10780308768397416373,6426165948723585297,14942400309276959006,13878678632972467467,2441233705774276365,13629332814692474654,11178463952277068431,17374653363834231586,4248902560900112145,16667304003764102946,1005498015326608921,2174103983887540216,5934913482110710241,69054879995822274,2259572314348457499,11583475625742100407,926962695105612970,864967653243427899,17807081391331229452,13988391615181475612,14928072793136234736,2242230698536669889,14348200136022098167,16653076082569572544,8453783688216213954,537936546812311339,13308945302954897442,17293945913853673954,2157980686234655962,149]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_4 : List (List Nat) := [[w74,w2,w1,w5,w0,w7,w4],[w459,w2,w1,w5,w0,w7,w4],[w2,w460,w1,w5,w0,w7,w4],[w8,w2,w29,w1,w5,w0,w7,w4],[w8,w2,w12,w1,w5,w0,w7,w4],[w8,w2,w22,w1,w5,w0,w7,w4],[w8,w2,w1,w3,w5,w0,w4],[w8,w2,w1,w3,w0,w4],[w461,w2,w1,w5,w0,w7,w4],[w207,w2,w1,w5,w0,w7,w4],[w80,w137,w2,w1,w5,w0,w7],[w137,w2,w1,w5,w0,w7,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_4 : LevelN true s27_T 8 s27_d_8_4 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 873 [6149514775428755893,8887771768938411291,6150045402681136565,8102106947153253974,16532837870078753145,15807162680955787714,10583620410408503561,1346579282186021675,8174410574037743377,8770610034061572983,16653768156284893083,1144228950868459029,1590353505960452784,506381187761074209,1966695672635149847,13093284707843511627,12746512633146161076,16407424267990971577,16334608493146399409,12715194624963070737,16262592056975389105,2736675956828689664,3313720096803193313,5704303850335373275,12876459817018053596,14893294163148744178,1593696333575155993,9810544194251197474,17357358696060614791,16695923220522423770,18059820826715958768,16103235351788469013,4543084162830004832,4407946778044657860,11284936607623040924,1954322604650312031,14110316181439516145,18083026464216454649,8148085817224196447,8103772191350190197,9227969098756937040,5408935719584047176,8773820817230295152,12822067070783852544,1856013813214559549,1230242123935095825,9607401706795420,11171653866191102112,17346471240291855552,147263493691783981,4379220620955485410,3324045610982400479,12834717723872177980,17018527693005840162,2462393617530876641,2166830801187120322,11596932996296081954,16070181533662163099,17310725563251493554,9795735869732222493,17302284431001005552,4326819922894927645,5561369125535562828,12461908725971504204,1277946910589001201,2586584729003582796,6175978080643122469,5887740916905909077,340549881554056475,339986913615170304,339089406170412208,1946969088590222512,554042815279333808,3101203998188089467,2166251074822938897,16221450316682237408,6778448197858161335,4499398287784785510,1490742378035088139,16666426989145744561,12686929369294074130,72342026916639203,7361990158462225168,5412781414475756726,440801909415826143,12819247926583172598,16190972488504009184,16581703103244484193,9]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_5 : List (List Nat) := [[w137,w2,w1,w3,w5,w0,w4],[w2,w12,w1,w5,w0,w7,w4,w63],[w2,w22,w1,w5,w0,w7,w63],[w2,w295,w1,w5,w0,w7,w4],[w2,w295,w5,w0,w7,w4],[w2,w1,w5,w0,w213,w4],[w2,w462,w1,w5,w0,w7,w4],[w112,w80,w2,w1,w5,w0,w7],[w112,w2,w12,w1,w5,w0,w7,w4],[w286,w2,w1,w5,w0,w7,w4],[w208,w2,w1,w5,w0,w7,w4],[w80,w2,w22,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_5 : LevelN true s27_T 8 s27_d_8_5 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 819 [7998403976428978449,2387503806754521098,842389931421135105,3315460069558124731,14641732126571168737,13744626183317625011,3600412114813922840,12915676886721609143,4265455389824111539,13183359591121619726,7306673935326012342,13100705491292725126,5887853228321518515,14034110183917697819,13093006169041063376,15940418002826540467,11478511323502062799,15801774492426100490,266804218012830047,2166766107214524635,4480505161738579787,4268073337314745867,4470732240048076239,7485294162152109670,6301017045519610158,16246556390101186331,2382771860144625553,13093507108284207393,1972770948368675040,10760671078554645222,16190975564581330443,3310675097202024033,5900030392562849750,2190967264346421593,15424256874448821771,8962408992384949783,1007908144680410635,2165059401438781398,6800963966987014630,17430367983071507797,16581703011460322633,6129716993737518514,13380441563956205493,1275334649759971760,1433901749761561918,2159333505194124926,7185184084566959783,8205754127269095246,12817559047577395486,4259854933632791011,6032156670421259835,12880506924555770709,12951740831386548149,4263831582809464691,2238621324429439963,7371040124948243379,12948891948851911499,13104132630150099901,5932744253201872497,6175978080643136338,13050118187481668437,8750617733851597649,7950831687774448505,4043661857654533721,3110743451343295152,1302859726474708153,1513684579867825686,17319445246542983191,2382686343738223117,8102102042219122977,2178367957701324912,4473115535339105243,12876839039746875615,12803985212666944946,12805055022420309169,5407428139764551908,987331431579705150,12698747629035600699,16478975285153280178,2140252918902993843,1217010597463778225,809261496508821819,15115]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_6 : List (List Nat) := [[w296,w80,w2,w1,w5,w0,w7],[w80,w2,w1,w3,w5,w0,w4],[w2,w29,w1,w174,w5,w0,w7,w4],[w2,w1,w174,w5,w0,w7,w4],[w39,w2,w1,w42,w5,w0,w7,w4],[w39,w2,w1,w5,w0,w7,w4],[w2,w135,w1,w5,w0,w7,w4],[w67,w2,w1,w5,w0,w7,w4],[w2,w463,w1,w5,w0,w7,w4],[w464,w2,w1,w5,w0,w7,w4],[w2,w29,w12,w5,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_6 : LevelN true s27_T 8 s27_d_8_6 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 774 [4291478229391138918,13020381835189347039,135301825069048065,12817559047570055454,1233435984039817699,987219876249601,2387503870130523807,17346471240304029953,3315460069558144557,12906785140624253185,10020705854043556668,16260279383624510443,8462357509993016824,360552219404141029,1954650582848738709,12835734310712529330,47862827666409537,3129562342068584465,361725523421243111,13187952767453730197,13221290560376173169,8618619209140346487,537747449183706011,9819454355305016254,8897749134924536580,16551767753711401794,6582953095243651840,8211667800046197572,267313658956353115,6573948469526859355,16725790346977811470,6591987763816935877,1004797890043607810,1007048058309555356,2038788541433723804,5899434037715337280,16076825216676115900,16077298443739204032,17600227732258557825,17319507176596986737,4618755851365079921,6576861134551892191,267717042642260447,16750357189909370176,16437729961081337073,13066496328740234161,9562660869687843673,16407145920173703934,9536186759938072193,2917067811388373125,11194177726155817400,8006983102136407365,16509630470243683829,6622640138912416232,12818468424592033160,16093425603643867619,10416986334170666994,8887771766674296976,1520344985744266677,6778455113231361326,13326959762516414027,8869077621772340052,1707281051387240737,12769035029362828466,12947949113369967381,16454820822739075125,1466842726659083025,5905027382799425883,16109005383433384424,15842321649654206306,1956949860925212731,6149801114007537678,13295332572757595562,9840892051677151457,15797389075924515102,2984718410202075]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_7 : List (List Nat) := [[w2,w29,w22,w5,w0,w7,w4],[w2,w29,w1,w42,w5,w0,w7,w4],[w2,w29,w1,w3,w5,w0,w4],[w2,w465,w1,w5,w0,w7,w4],[w466,w2,w1,w5,w0,w7,w4],[w2,w467,w1,w5,w0,w7,w4],[w2,w1,w5,w214,w0,w4],[w2,w43,w1,w5,w0,w7,w4],[w2,w12,w1,w3,w5,w0,w4],[w2,w12,w1,w5,w0,w7,w4,w15],[w36,w2,w12,w1,w5,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_7 : LevelN true s27_T 8 s27_d_8_7 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 864 [9880355408314233317,2747509901789669640,11913461946094657889,1301844951890467162,16264092930032358674,9982613517507856400,68362176823394689,9809568904752783108,13266332897737421240,13494394447390605953,13062720963141833915,9333860989542081057,16321645251047727656,18366487424432439569,761635048880353069,16075068848957264351,6483250667481269362,16110117670697416095,1653629873127396497,4479613909951424862,1878438279424106394,17500875929532146202,16222350891169033759,1578298509752738337,12835952847714998078,8626499356765330209,6994503205928774519,13054626185024246113,2476436510612790802,8872694905053054210,13236214569295292338,698228417025213877,12961955667540054288,2585380670959257013,16293480174354455326,5005000423448987067,1171008368310085749,1956728805031797278,6464166883225614472,9503177273643189659,17429315996377579918,288408355806920724,16437612941739277147,3004496980102329777,16238779294781680050,9621748884578981205,9635647058966974238,1030118101904122910,9413050240842684504,5902043845196338565,13179875469309113832,13020438935966588549,6811052382999944692,935553264583450187,6493620624591943940,17915846508238250463,4665723651011578952,3185315953666716383,18143210554077721388,16087086278182302732,12295055389689103505,935553835684470260,10511288119972208121,13527561742897228201,13528881399316720042,3227425011459964859,13527598517653741043,16081485783747479615,3598441777884053409,867820328677785008,3598975214533336844,17632633911996255803,9600360173004016157,1025654696372741410,5828710922259972319,15797250058607506907,881363246238266124,6573948391042784827,879243696812022651,15928171556113658335,3600159832755000495,13050054398526785160,14099140646614184883,4268245878315398064,12746228316685351899,4313123970857693360,12951705687985020686,14101684822694088115,229696432]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_8 : List (List Nat) := [[w2,w22,w1,w297,w5,w0,w7,w4],[w2,w1,w297,w5,w0,w7,w4],[w41,w2,w1,w5,w40,w0,w7,w4],[w41,w2,w1,w5,w0,w7,w4],[w59,w2,w1,w5,w40,w0,w7,w4],[w59,w2,w1,w5,w0,w7,w4],[w84,w2,w1,w5,w0,w7,w4],[w2,w22,w1,w3,w5,w0,w4],[w2,w22,w1,w5,w0,w7,w15],[w298,w2,w22,w1,w5,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_8 : LevelN true s27_T 8 s27_d_8_8 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 860 [24013700488168789,11458658346790596651,5959717344645238868,10399286646225131083,12970385641420696405,746223091432587395,122077360404148394,3129562410788539136,7429662260235383527,5959834149161628087,2193941795802776875,8897836860963020635,13220799920534106599,123681207316085177,21143794544036734,5225401915315080011,8480437793562833375,13494609105355761243,13021707557636912315,6557493629974542263,12718692337033403198,17319537146918711524,16089868193750539128,6576859303682292657,6751711355687164747,15212580948414251444,6620641082736582688,1004802288102636294,17352615221803035405,439133882366496013,4673464807025669302,13094323526985748224,58792172465150725,2157307007224115243,12970608042733514776,12683460548084741189,2157453879247832500,12683456020697231595,13021507803669509556,2584785549155151876,8891814378877519936,7024291313372084145,6591282330361088870,6576861042321775451,4688629134242723249,12996000164569203167,2158826284135832389,3178968521651642140,15788285161599411167,17732837200003947285,9162566521002819367,12885043802612529938,15782216049183537079,12989988678259605339,17473753342137146949,6779143694145637405,5932745220276188501,7374674633779741778,1983756769978594645,9042564985724305848,17560856440347068031,16744075805972965405,5412840501122558018,9548674318913888059,16069003970353580894,12305515339302435603,6858437608898883725,10453379145819293880,16112685258257593279,2170492989896260801,5926157745340358946,4465806783016476153,1264853595415292514,12283864824104426010,3321608790673592602,17315036644148909503,16085450699626496317,16190681469312634560,12961753777162890849,2584849905437253108,12961764076721266871,13299375148081476531,13122194207142043827,13120725239619862033,8015595833009267168,1958522340314402332,12818572618116436401,12698776629363281331,5421795628754711299,1491220018349925553,4268017217415559998,4057413695457]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_9 : List (List Nat) := [[w2,w468,w1,w5,w0,w7,w4],[w469,w2,w1,w5,w0,w7,w4],[w2,w216,w1,w5,w0,w7,w4],[w2,w216,w5,w0,w7,w4],[w10,w2,w1,w3,w5,w0,w4],[w2,w1,w3,w5,w33,w0,w4],[w9,w2,w1,w3,w5,w0,w4],[w56,w2,w1,w3,w5,w0,w4],[w2,w16,w1,w3,w5,w0,w4],[w13,w2,w1,w3,w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_9 : LevelN true s27_T 8 s27_d_8_9 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 853 [801202995411121766,1689332663803176478,8896781192260620817,795900233309358967,6436173171151451750,801192000293560505,1513684579868272158,12716764250728698385,13380398662253131191,6946721591705100464,6582855672702833120,12989984280228011531,801192000293560501,9621751862971065886,3342199453193737518,9836162929959265851,12734403900581459995,13149217568879325369,13296890606497857921,1361844183960021120,9633728828905775592,1693880325171623352,9303981497943360798,16609477783443623448,7924073364439679477,39720921931425466,1126175686149348848,13526474479654270650,17778298039094344630,18217587227796172966,2305031564563569949,18167254943579270406,616989249621844184,16072628951387599100,16098973046865397680,12961886591713202657,15393830660584578550,14325960926287302134,13236324651593281772,2159111274971282934,16099838636104478798,13775941583709665249,17342832131687779824,12744906029866728989,706957393147149831,18294148386756091790,11529391990633586695,572925680819806687,18249675365184352992,16205145474965911309,11169492266479656434,13479066837182450096,18167307595871554480,11662666088022265048,13672928671062684127,13384079900758724361,3439416405275262457,2158160864308231092,16091112914560057151,15635406098971031025,50930018290495968,17310139870121914847,17426944701074956354,13339083594004406045,2108513483998829824,9601094884573317807,11906941473661735903,932772609777161183,18383129568779039199,933053333402288863,216980989983851567,10206529233627980767,22568524180291744,594399413573517516,16169679636272185531,9080948855440212241,14946248728571152831,9952376697736146419,3111428581344801743,604572426844370608,16138642384278970158,704318541651708162,14852293098556070569,5833761768825813695,3971607943699297087,14322546524126479071,17964476081117985078,10970693720096741917,4463194636470319547,1806243814604273943,6286449433382436339,17990096734285041066,12224105951813876253,16111998399749466765,9308367324492724083,17986692876187071339,3312056758382424912,1359809983133856689,18011933391844215052,16080430790225534729,13383460737693365200,10465452800048619419,11014291896133738289,18294148619239088607,16100419223672561437,7052391788578927425,14394442264901302781,10511288082648135991,11165823762988640684,10886008857783560858,16103801492922838521,16797850615772857122,8958273126453612441,10907391763167]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_10 : List (List Nat) := [[w2,w1,w79,w3,w5,w0,w4],[w2,w1,w3,w5,w0,w23],[w6,w2,w1,w3,w5,w0,w4],[w6,w2,w1,w3,w5,w0],[w2,w1,w3,w0,w4,w15],[w36,w2,w1,w3,w0,w4],[w288,w2,w1,w5,w0,w7,w4],[w24,w2,w1,w5,w0,w7,w4],[w2,w299,w1,w5,w0,w7,w4],[w2,w299,w5,w0,w7,w4],[w2,w1,w5,w0,w215,w4],[w2,w34,w1,w5,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_10 : LevelN true s27_T 8 s27_d_8_10 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 710 [8227496021881572099,17315810562638619359,10949061089804926749,4193905898962202763,2168117956062028511,17513109949319429299,4465525411157877309,13308430557902533032,10357746701193230014,16077270531802434561,1139454883671256592,14061046781159797217,1787885950490058264,16140335465586821966,16072642553199793283,15145025056832162594,3473084493902783199,1239298288658465247,13381550333060291358,10068707056550141753,17350965407079633887,3314352316018028061,16935988098430275584,14644159933899898640,6625229619658103987,16999834122248581857,17370693815949324683,17501290783696827181,3665740078538481490,10605405594908306934,12911242953312842463,16090601781743374609,5749194522585398163,17861802835248623860,16140652574362541597,16074545398176149762,9430286924114763073,1359815705480876787,10511173880421232889,3400496590340813087,5979218857142595829,3391214777203029295,784153014906609429,482130370597162895,11614216309481284065,16869907163767501615,1639049883766616879,17775953707342750238,2422705798785231629,1504798289023668813,11176165031323496722,16068947925927076577,397124921188092897,6895343021366812895,6915873096010444272,8349425289840430576,8664355727472201212,5774214923352404705,12707757243120681392,12734403900534192903,16158389760591704249,801062262753321137,13731720785892905183,6800964009863307744,6783953444957286946,12745386745113589623,2443025092246614201,17429562097979746110,16095036034590382877,2189543126205513616,16192378838174446562,17687136975447121761,17009520770905667901,2189277942823117397,6320051227310797282,13380398662253131131,6151391193283125424,13701610732940252565,2669013831613029899,16581703011433373470,2442672882998124065,1004327962287147966,15050757837877551114,12816996195463203590,724506492032126450,11178667847526522379,8531519112816407266,8351430776481636638,1302122034653240181,1012033913447996273,2748996820181650331,1004761072775848294,16221510525515784061,801186505768693939,386590]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_11 : List (List Nat) := [[w289,w2,w1,w5,w0,w7,w4],[w2,w470,w1,w5,w0,w7,w4],[w2,w173,w1,w5,w0,w7,w4],[w173,w1,w5,w0,w7,w4],[w300,w2,w1,w5,w0,w7,w4],[w300,w1,w5,w0,w7,w4],[w2,w471,w1,w5,w0,w7,w4],[w2,w1,w293,w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_11 : LevelN true s27_T 8 s27_d_8_11 := levelStep_fast (nl := 353) (nx := s27_x_7) (decHints s27_P 494 [1230891929034884710,12716766426833162770,6967272792222916789,2162819765140349542,17632119336408071691,804470844941085197,7052832619977893406,16534150460374078814,795176834030112241,5841644921485059614,11172880212494220117,7089336197931834123,7196951583720202523,6800963963898552638,6784518595484021282,8607143563269469111,8194048238326740779,8608550953625804327,7016908899827169067,16073877798719185425,16073877841642394577,12817934722946438195,16293485977248717683,8003937443523978161,2139969257975455260,1946964760538199007,12716764227862593968,43639275089058567,4251413098094747921,3852689733968384,12817910912312674335,16293482160096915939,12743883052220068795,3495339609266708995,12951703694887493136,12951705722921292733,2186308182934380061,16293478714959761890,8887771766771818929,1232114609592554933,16542536436290793755,987943214858255889,4259877688408141883,2575412189240298928,12835992457772415774,16306740488101016505,1970709]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8 : List (List Nat) := (((s27_d_8_0 ++ (s27_d_8_1 ++ s27_d_8_2)) ++ (s27_d_8_3 ++ (s27_d_8_4 ++ s27_d_8_5))) ++ ((s27_d_8_6 ++ (s27_d_8_7 ++ s27_d_8_8)) ++ (s27_d_8_9 ++ (s27_d_8_10 ++ s27_d_8_11))))
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := (LevelN_append (LevelN_append (LevelN_append s27_l_8_0 (LevelN_append s27_l_8_1 s27_l_8_2)) (LevelN_append s27_l_8_3 (LevelN_append s27_l_8_4 s27_l_8_5))) (LevelN_append (LevelN_append s27_l_8_6 (LevelN_append s27_l_8_7 s27_l_8_8)) (LevelN_append s27_l_8_9 (LevelN_append s27_l_8_10 s27_l_8_11))))
def s27_x_8 := toC16 s27_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_8 : 137 = s27_d_8.length := by decide +kernel
def s27_d_9_0 : List (List Nat) := [[w14,w2,w1,w5,w0,w7,w4],[w89,w2,w1,w5,w0,w7,w4],[w26,w2,w1,w5,w0,w7,w4],[w2,w1,w5,w11,w0,w7,w4],[w54,w2,w1,w5,w0,w7,w4],[w8,w2,w1,w5,w0,w7,w4],[w137,w2,w1,w5,w0,w7,w4],[w2,w1,w5,w0,w7,w4,w63],[w112,w2,w1,w5,w0,w7,w4],[w80,w2,w1,w5,w0,w7,w4],[w2,w29,w1,w5,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9_0 : LevelN true s27_T 9 s27_d_9_0 := levelStep_fast (nl := 137) (nx := s27_x_8) (decHints s27_P 975 [8285514258159967771,6872037695411843666,11875809490537839492,7904960102876691099,2283593161865419621,17908105730917881341,17883753768980631323,17789704714889976739,14967423672986246083,14977649600090503156,10212153543127432440,17806020104660073179,10517937155981385881,10164051702286354360,4573635078522644922,12750173788482991629,3132402384814222875,9863162329821546410,10164055564100636144,732820710554637024,13101447133915980330,9358375546822467329,18226203004773643002,17351254170793987276,6705050316571763111,8205455098829831968,2166245442961084163,1222126069396726512,1801966919878560861,18213138474760795601,1138321232187146979,1220777391716105409,9162465094352507340,8520664943543926315,11316973204751310635,12835851752463802849,1007071560411913713,16099842970784312221,12846832362552031696,3125389349636700967,7071234304773923483,16241091530663714594,4549112928228131365,2923362994731302447,14266772678925589278,4225968950632994,13867129263041475298,17429526621015772621,1291899840693800712,8224239300628963870,11957143989959379359,8880298149421031920,1116208672995669943,5726906556121461434,8775061561628038673,15541062508614951408,18011898290684504947,11599517655520746530,16112772275602664235,11598211191481901217,1304371715394710879,3034856666973315314,17633393726173429009,17633315483202728000,8205359668111942055,5429685219446455041,16071571056828797151,989614199367056080,12876032143537537083,140938041416351920,4254507308982931931,15050781126736701003,7354849941857055994,13021706138464334769,4474146972939368032,17743632212594490255,10312705197963732709,2164926286787468529,13116442500965745910,1361914551860946529,13411145874275722790,13175876605615928038,17729315381052139111,7617446683906298397,7040845194133036846,7377285839373869535,11197760264531850875,5327938637848603062,130849625146867216,4548096961511046667,2164905348821895666,10259728480807555558,1437688106055357431,17843857590780499191,3106907288338381788,3142117925565828599,13461504485704323295,13248309958942342013,8027209073360416946,795970750767029089,4272553710169574203,17343704095149465009,12731873721079414029,13092491222182655165,12633999997389922484,16265206741105342704,11495657949563642609,13668739009951193598,8901285614442126113,11216701242481516025,16130593560586443257,13136734147758374577,2892840510755763937,2387230645037757855,45508477453044361]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
def s27_d_9_1 : List (List Nat) := [[w294,w2,w1,w5,w0,w7,w4],[w2,w12,w1,w5,w0,w7,w4],[w2,w22,w1,w5,w0,w7,w4],[w296,w2,w1,w5,w0,w7,w4],[w2,w1,w3,w5,w0,w4],[w2,w1,w472,w5,w0,w7,w4],[w2,w1,w5,w0,w7,w4,w15],[w36,w2,w1,w5,w0,w7,w4],[w298,w2,w1,w5,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9_1 : LevelN true s27_T 9 s27_d_9_1 := levelStep_fast (nl := 137) (nx := s27_x_8) (decHints s27_P 756 [1966980063047512610,16080017236473012658,17449674612615816641,2460691796261289229,16071248373476352433,17157344253266535376,9951292818400517090,1991419762645566559,17505649806888742686,14963892498122567547,13236558357962748854,9286906777289469825,9822219437407438543,8894076434469389958,2159394527386734107,14963888121138019323,8879854893083094262,4680827311248357071,14482945141089629615,2157753895116067829,1005350017570902416,7228106697663818477,2394495649852845899,9779712780179652385,12230348382285855099,13208809337391020443,15050778285897020897,17404225747583099326,1291704038392327437,7257736149879651062,7378989000132266886,1596005337937329551,15122918753940517350,13158226968418524663,11578904429458678192,1975639543577993402,1361795359455084846,17931318858420365323,17460982512082333681,15417263183935455144,1391591360842431695,10184079086918252273,15582328717715842671,15122822134982882552,1995073872923165693,16110816217389289951,10310286702320493249,12743924642001051429,1306348400314675459,49750499717394491,1950359566523897441,4254507308714496545,8871442412701357665,12797857748059494321,2382985986819891481,2139404108835481122,17009515855784317286,63295588055064096,3327124243508239883,16135286933682007119,8860302353451839712,1958695501429678566,6336762459409461794,15122913691468719330,12865643383996161635,12829398986405913127,11180663411625783072,2262602935788003938,1616703625451234923,7407891381540599398,562706002342537654,108613134990688479,2454996288601772255,16081525236513608945,1234304187251081152,7053312194198736651,2157434357716229643,2460829507342426710,8880579916041663003,11212588828409669554,986607623255239090,814322158181163067,15789122344202932235,16289913700452338443,7405872560342776685,20692689169]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
def s27_d_9 : List (List Nat) := (s27_d_9_0 ++ s27_d_9_1)
theorem s27_l_9 : LevelN true s27_T 9 s27_d_9 := (LevelN_append s27_l_9_0 s27_l_9_1)
def s27_x_9 := toC16 s27_d_9
theorem s27_n_9 : 20 = s27_d_9.length := rfl
def s27_d_10 : List (List Nat) := [[w2,w1,w5,w0,w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_10 : LevelN true s27_T 10 s27_d_10 := levelStep_fast (nl := 20) (nx := s27_x_9) (decHints s27_P 52 [10589985554520193807,8644580024609272671,15129859719885168283,12804999395400594783,13213309956392595895,9437784636068192497,8789970541936058011,11203726583432945307,30]) s27_cfg s27_l_9 s27_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 11 := lowSearch s27_B s27_l_10 (by decide +kernel)

def T_raw : Nat := 12430159274691593477
def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [11]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s27_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 46) (p3 := 62) (by decide +kernel) (by decide +kernel) s27_B (by change LowN true s27_R s27_T 11; exact s27_L) h hlt

end PEqualNP.Outside.V_meta_129890__k13

theorem PEqualNP.Outside.V_meta_129890__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12430159274691593477 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12430159274691593477 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129890__k13.upper, PEqualNP.Outside.V_meta_129890__k13.lower⟩
