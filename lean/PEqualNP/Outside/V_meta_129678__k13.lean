import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129678__k13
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
def w0 : Nat := 14757395258967641292
def w1 : Nat := 17361641481138401520
def w2 : Nat := 18446462603027742720
def w3 : Nat := 18374966859414961920
def w4 : Nat := 12297829382473034410
def w5 : Nat := 18446744069414584320
def w6 : Nat := 6124988953138320640
def w7 : Nat := 6148820867675914240
def w8 : Nat := 12297641735351828480
def w9 : Nat := 4919131752989213764
def w10 : Nat := 9857404096456984780
def w11 : Nat := 3674993371882992384
def w12 : Nat := 18446744070270235392
def w13 : Nat := 18432388630850633676
def w14 : Nat := 4899991162510656512
def w15 : Nat := 14699973487531969536
def w16 : Nat := 13474975696904305408
def w17 : Nat := 14757170082422194176
def w18 : Nat := 57421771435671756
def w19 : Nat := 18374686483949813760
def w20 : Nat := 18446744069427953868
def w21 : Nat := 13522827173100698538
def w22 : Nat := 225176545447116
def w23 : Nat := 3675217672255110912
def w24 : Nat := 18229723555195321596
def w25 : Nat := 18446744073692839680
def w26 : Nat := 18229445395933298688
def w27 : Nat := 8574984534393648896
def w28 : Nat := 18446744071709690060
def w29 : Nat := 4278255360
def w30 : Nat := 57646071807790284
def w31 : Nat := 18446650250148948650
def w32 : Nat := 8589339975252705280
def w33 : Nat := 9838263505978427528
def w34 : Nat := 11574427654092267680
def w35 : Nat := 187647121205930
def w36 : Nat := 723401728380766730
def w37 : Nat := 12316969972951591662
def w38 : Nat := 13527405908887011328
def w39 : Nat := 17216961135462248174
def w40 : Nat := 1085086035472220160
def w41 : Nat := 18446744072551971584
def w42 : Nat := 280375465148160
def w43 : Nat := 3472328296227680304
def w44 : Nat := 12153149036796881064
def w45 : Nat := 14757170958595522764
def w46 : Nat := 12321567108377804800
def w47 : Nat := 13532397468339977164
def w48 : Nat := 4919281870686178508
def w49 : Nat := 1080880403494997760
def w50 : Nat := 3689348814738567936
def w51 : Nat := 17361376567555522560
def w52 : Nat := 4971768375647666176
def w53 : Nat := 18446744069428006092
def w54 : Nat := 14757245141270676548
def w55 : Nat := 868082074056920076
def w56 : Nat := 18422818335611355050
def w57 : Nat := 18374742559042843392
def w58 : Nat := 15982393049595305420
def w59 : Nat := 71776119077928960
def w60 : Nat := 6144129543616877892
def w61 : Nat := 9838338564826909900
def w62 : Nat := 18446556061516125440
def w63 : Nat := 18446744070270287616
def w64 : Nat := 17294086455919964160
def w65 : Nat := 12153241756550888700
def w66 : Nat := 18446744072850558156
def w67 : Nat := 3435973836
def w68 : Nat := 17216698429492559872
def w69 : Nat := 4919056694140731392
def w70 : Nat := 12297904441321516782
def w71 : Nat := 18446537661876225092
def w72 : Nat := 14771525306237779968
def w73 : Nat := 12249977906276641280
def w74 : Nat := 18394107449893519172
def w75 : Nat := 17216773488341042244
def w76 : Nat := 14771750698387243008
def w77 : Nat := 18085043209519168250
def w78 : Nat := 18446518892869189632
def w79 : Nat := 18446462598732840960
def w80 : Nat := 17216886076613765802
def w81 : Nat := 13889313184910721216
def w82 : Nat := 47851476196393130
def w83 : Nat := 18446518678120772352
def w84 : Nat := 6148914691230946560
def w85 : Nat := 11596945995831746800
def w86 : Nat := 6124895494649937920
def w87 : Nat := 6125175870115086080
def w88 : Nat := 17721934948970067440
def w89 : Nat := 54044020174749888
def w90 : Nat := 13527612320708082432
def w91 : Nat := 13522676909374845696
def w92 : Nat := 9857254562875572428
def w93 : Nat := 8608349214746279936
def w94 : Nat := 768438411859724970
def w95 : Nat := 18446742978492890880
def w96 : Nat := 75058848482372
def w97 : Nat := 13522620834281816064
def w98 : Nat := 4957412933946328268
def w99 : Nat := 1224997790627664128
def w100 : Nat := 93458488382720
def w101 : Nat := 14757320200119158920
def w102 : Nat := 5787213827046133840
def w103 : Nat := 3038287259199220266
def w104 : Nat := 18422537230001766400
def w105 : Nat := 17510262536618963712
def w106 : Nat := 13522901939891404714
def w107 : Nat := 13475050463695011584
def w108 : Nat := 17723336826295808240
def w109 : Nat := 11574515958619894000
def w110 : Nat := 14757395259823292364
def w111 : Nat := 9847833801217706154
def w112 : Nat := 16927600444109941482
def w113 : Nat := 18062524867779689130
def w114 : Nat := 18014673391583296000
def w115 : Nat := 18442521884633399280
def w116 : Nat := 3689292520605548544
def w117 : Nat := 12176793295623334140
def w118 : Nat := 6872211557990727680
def w119 : Nat := 13329732392684665084
def w120 : Nat := 11082401887084648908
def w121 : Nat := 17941488780929988860
def w122 : Nat := 3675218548428439500
def w123 : Nat := 19215357269263428
def w124 : Nat := 57571305017084108
def w125 : Nat := 3732415143318664140
def w126 : Nat := 281470681743360
def w127 : Nat := 19140590478557252
def w128 : Nat := 12297922840961417130
def w129 : Nat := 18374779942438196480
def w130 : Nat := 262705969688302
def w131 : Nat := 12731870419501494448
def w132 : Nat := 67555025218437360
def w133 : Nat := 17316604797659443280
def w134 : Nat := 12587190073825341102
def w135 : Nat := 18446687779573189836
def w136 : Nat := 12317044739742297838
def w137 : Nat := 8444378152304670000
def w138 : Nat := 14757170082422246604
def w139 : Nat := 18446613012782483660
def w140 : Nat := 17072280789786094828
def w141 : Nat := 18422630688490149120
def w142 : Nat := 18432163454305186560
def w143 : Nat := 6148839559373590784
def w144 : Nat := 13513256877861419912
def w145 : Nat := 8084084684473004080
def w146 : Nat := 4900196771185098496
def w147 : Nat := 12316782909945938124
def w148 : Nat := 9857478863247690956
def w149 : Nat := 4900140696092068864
def w150 : Nat := 9838263505982884044
def w151 : Nat := 14699823953950557184
def w152 : Nat := 3675142905464404736
def w153 : Nat := 18389097997620215808
def w154 : Nat := 12297829383899119530
def w155 : Nat := 12297829383618359022
def w156 : Nat := 18446744070559908932
def w157 : Nat := 6148895926524396612
def w158 : Nat := 14699749187159851008
def w159 : Nat := 6148914690950186052
def w160 : Nat := 2459565876494606882
def w161 : Nat := 14703351238792891404
def w162 : Nat := 17307597460963651632
def w163 : Nat := 1084258154755919628
def w164 : Nat := 17651002172490708212
def w165 : Nat := 18446613010782652620
def w166 : Nat := 280379743338240
def w167 : Nat := 13494116287382862660
def w168 : Nat := 8372319458738336816
def w169 : Nat := 18446668211702184704
def w170 : Nat := 4923841768745926656
def w171 : Nat := 8594125124872206148
def w172 : Nat := 4919131756126601028
def w173 : Nat := 18446744069419040836
def w174 : Nat := 17216886368671541998
def w175 : Nat := 6196671613727866880
def w176 : Nat := 14771526398015176704
def w177 : Nat := 14757244849212900352
def w178 : Nat := 4900141572265397452
def w179 : Nat := 8589208916325498880
def w180 : Nat := 8598835140628919040
def w181 : Nat := 15982242639840564480
def w182 : Nat := 13474826163322893056
def w183 : Nat := 14757395258954271744
def w184 : Nat := 3675143635608845226
def w185 : Nat := 3689517697150995660
def w186 : Nat := 17149969068787297792
def w187 : Nat := 14738254668489084040
def w188 : Nat := 3684563667122271010
def w189 : Nat := 18446462601596108800
def w190 : Nat := 6148914326164296960
def w191 : Nat := 18422724877122972330
def w192 : Nat := 18446744072277895850
def w193 : Nat := 3617008641903833650
def w194 : Nat := 281105609588650
def w195 : Nat := 18432107379212156928
def w196 : Nat := 17365019232399323388
def w197 : Nat := 864704322795998208
def w198 : Nat := 17365598692207165440
def w199 : Nat := 13892690936171643084
def w200 : Nat := 18389041707765399552
def w201 : Nat := 18446518893724840704
def w202 : Nat := 6293499005738876928
def w203 : Nat := 6076481798644432896
def w204 : Nat := 12172289627275438316
def w205 : Nat := 13546752911182183168
def w206 : Nat := 18446463693949501440
def w207 : Nat := 17076784458133990652
def w208 : Nat := 18229630835441313960
def w209 : Nat := 3675068138673698560
def w210 : Nat := 8463724059399893040
def w211 : Nat := 12302426809957023744
def w212 : Nat := 1225259474395135744
def w213 : Nat := 17197632897862484992
def w214 : Nat := 4971692514797879296
def w215 : Nat := 18374892092624255744
def w216 : Nat := 18393901841219077188
def w217 : Nat := 9857253686702243840
def w218 : Nat := 150409754740940
def w219 : Nat := 14757320492176935116
def w220 : Nat := 12307399677712313036
def w221 : Nat := 8598779065535889408
def w222 : Nat := 18422743568820648874
def w223 : Nat := 57608834441325294
def w224 : Nat := 4957338167155622092
def w225 : Nat := 9838263507119295624
def w226 : Nat := 1145324612
def w227 : Nat := 14757395257822316680
def w228 : Nat := 3689348814455579170
def w229 : Nat := 14757395255545037004
def w230 : Nat := 12250071364765024000
def w231 : Nat := 6845575888801652480
def w232 : Nat := 70369817935872250
def w233 : Nat := 17506321826814554866
def w234 : Nat := 18377781652132396810
def w235 : Nat := 11577242446809702570
def w236 : Nat := 18175679535020571708
def w237 : Nat := 70932776479359228
def w238 : Nat := 18378344610675883788
def w239 : Nat := 868294004923223244
def w240 : Nat := 3526372316402430192
def w241 : Nat := 11529390970613309440
def w242 : Nat := 17654379923751630080
def w243 : Nat := 12610271374108307200
def w244 : Nat := 5832250510525092080
def w245 : Nat := 12252792698994076170
def w246 : Nat := 18134583561346022314
def w247 : Nat := 1083695196212432650
def w248 : Nat := 225179981368524
def w249 : Nat := 7359557039005263394
def w250 : Nat := 18446650610926223360
def w251 : Nat := 3544386989794013488
def w252 : Nat := 17721757996317431040
def w253 : Nat := 6849787018337015040
def w254 : Nat := 14902075604643794638
def w255 : Nat := 10002084442133138126
def w256 : Nat := 12307493136200695756
def w257 : Nat := 12297735193840211200
def w258 : Nat := 18432295172362250956
def w259 : Nat := 17723248521768181920
def w260 : Nat := 3732564676900076492
def w261 : Nat := 9982943851654580874
def w262 : Nat := 723578337436019370
def w263 : Nat := 18446744071411103488
def w264 : Nat := 1996519168
def w265 : Nat := 8608480567723325184
def w266 : Nat := 18374761250740519936
def w267 : Nat := 12297641736497188044
def w268 : Nat := 4919131752984757248
def w269 : Nat := 6149102338352152320
def w270 : Nat := 8589339977249224448
def w271 : Nat := 12321755120554519040
def w272 : Nat := 1225072557418370304
def w273 : Nat := 3689573991284014848
def w274 : Nat := 14757170083277897472
def w275 : Nat := 18394108034009071564
def w276 : Nat := 19141174594109644
def w277 : Nat := 13527612320719223722
def w278 : Nat := 4919131753274430788
def w279 : Nat := 14771675569963632810
def w280 : Nat := 57496538226377932
def w281 : Nat := 18432388046735081284
def w282 : Nat := 57421187320119364
def w283 : Nat := 8574909767602942720
def w284 : Nat := 3732639443690782668
def w285 : Nat := 17221671151218961066
def w286 : Nat := 7378697629483820646
def w287 : Nat := 17221483504097755136
def w288 : Nat := 15986934255957377024
def w289 : Nat := 13546546207307792384
def w290 : Nat := 281470681787050
def w291 : Nat := 18446744069414636748
def w292 : Nat := 4919131460931437568
def w293 : Nat := 13527611517561453312
def w294 : Nat := 4919337361663655748
def w295 : Nat := 4919056986198507588
def w296 : Nat := 14757451334060670924
def w297 : Nat := 18446744069414649600
def w298 : Nat := 4971767573646361668
def w299 : Nat := 6148914691236495360
def w300 : Nat := 19365474966228172
def w301 : Nat := 6124970261440644096
def w302 : Nat := 12321717518132545740
def w303 : Nat := 6125139362893061580
def w304 : Nat := 8589302374813881600
def w305 : Nat := 224300372118528
def w306 : Nat := 9799982325021313024
def w307 : Nat := 225177690754252
def w308 : Nat := 17197820544983690922
def w309 : Nat := 12297791853048793224
def w310 : Nat := 18446744073709486080
def w311 : Nat := 4294901760
def w312 : Nat := 18432332555757604044
def w313 : Nat := 18420003542893920160
def w314 : Nat := 16204198715729174752
def w315 : Nat := 15914838024376868060
def w316 : Nat := 5497853135693827148
def w317 : Nat := 12320347724212513530
def w318 : Nat := 17198946462070664878
def w319 : Nat := 759431075163933322
def w320 : Nat := 12587260717447442158
def w321 : Nat := 66992066674950382
def w322 : Nat := 281251638476748
def w323 : Nat := 71776995251257548
def w324 : Nat := 14757183328101338124
def w325 : Nat := 16873556423935191594
def w326 : Nat := 13835269164735971328
def w327 : Nat := 18014398513676288000
def w328 : Nat := 70644695842880250
def w329 : Nat := 17339123139398922400
def w330 : Nat := 12295014589755599520
def w331 : Nat := 624321024727058602
def w332 : Nat := 17362220992485851136
def w333 : Nat := 17364754267276836864
def w334 : Nat := 18374702976624234240
def w335 : Nat := 1012762419733073422
def w336 : Nat := 18084767257870336000
def w337 : Nat := 17577817561837401072
def w338 : Nat := 18442240478376099840
def w339 : Nat := 1080863910820577280
def w340 : Nat := 17365863605790044400
def w341 : Nat := 14757320491036084428
def w342 : Nat := 18446669013703506688
def w343 : Nat := 18446668429587954432
def w344 : Nat := 18446669304919001292
def w345 : Nat := 18446613229825984716
def w346 : Nat := 93459914446080
def w347 : Nat := 4952627785173565440
def w348 : Nat := 4914346604225363968
def w349 : Nat := 18446669010566119424
def w350 : Nat := 18446668210544622336
def w351 : Nat := 18446744071994907084
def w352 : Nat := 7364342184910258176
def w353 : Nat := 13546752908900446976
def w354 : Nat := 6124988951712235520
def w355 : Nat := 8589359326080239820
def w356 : Nat := 17941365429469219020
def w357 : Nat := 10362651679770249420
def w358 : Nat := 8589339976108356352
def w359 : Nat := 18374686483949879040
def w360 : Nat := 17941215019714478080
def w361 : Nat := 13546752911195552716
def w362 : Nat := 6148914689804861440
def w363 : Nat := 18446518674681508608
def w364 : Nat := 3675218767471719168
def w365 : Nat := 17721664537829048320
def w366 : Nat := 6849693559848632320
def w367 : Nat := 17723071912712929280
def w368 : Nat := 14974187289516638208
def w369 : Nat := 13493967337917002700
def w370 : Nat := 13532247934758564812
def w371 : Nat := 3732564092784524100
def w372 : Nat := 14771526398028546252
def w373 : Nat := 11595903641628503276
def w374 : Nat := 778787169921584846
def w375 : Nat := 9871759539312560332
def w376 : Nat := 8574984536688754636
def w377 : Nat := 8608480565731262532
def w378 : Nat := 4933487194699464704
def w379 : Nat := 18446744069699862272
def w380 : Nat := 13546546499365568580
def w381 : Nat := 18427397071397667840
def w382 : Nat := 13475050755752787780
def w383 : Nat := 18394032391045036800
def w384 : Nat := 12316782325830385732
def w385 : Nat := 4947842638707049642
def w386 : Nat := 13475051339868340172
def w387 : Nat := 13527480967735493700
def w388 : Nat := 13513331936709902284
def w389 : Nat := 8594050066023723776
def w390 : Nat := 12297716794200310852
def w391 : Nat := 13546547083481120972
def w392 : Nat := 12297641736497153092
def w393 : Nat := 4899991163366307584
def w394 : Nat := 13546564899005468928
def w395 : Nat := 17221558270888461312
def w396 : Nat := 9857497554945367500
def w397 : Nat := 15982299591106922700
def w398 : Nat := 13522639525979492608
def w399 : Nat := 12321755117702348800
def w400 : Nat := 6148821159733690436
def w401 : Nat := 9857534938340720588
def w402 : Nat := 9857404098453503948
def w403 : Nat := 12321660566866187520
def w404 : Nat := 12321848579042901760
def w405 : Nat := 18446744071709707468
def w406 : Nat := 13546602282400822016
def w407 : Nat := 6139344394567811072
def w408 : Nat := 18446744069419040972
def w409 : Nat := 18446744072551936768
def w410 : Nat := 4919281870681721856
def w411 : Nat := 13527462203011117824
def w412 : Nat := 4919281873823530956
def w413 : Nat := 4919281869545275596
def w414 : Nat := 18446744071709655244
def w415 : Nat := 8589489508834082816
def w416 : Nat := 1225185437748870058
def w417 : Nat := 9838113388285919436
def w418 : Nat := 13527462203022258944
def w419 : Nat := 9838113389422365696
def w420 : Nat := 4919281870971404236
def w421 : Nat := 18446744069427971276
def w422 : Nat := 18446744069427953732
def w423 : Nat := 18446744070270270208
def w424 : Nat := 18446744069427988684
def w425 : Nat := 8608405508874842880
def w426 : Nat := 9838338566823411660
def w427 : Nat := 18226345803934399728
def w428 : Nat := 18229710309516177648
def w429 : Nat := 3472540227093983472
def w430 : Nat := 13527668614856699630
def w431 : Nat := 1229839232383665220
def w432 : Nat := 15987028079516865792
def w433 : Nat := 2459715994476806058
def w434 : Nat := 17365032426538859772
def w435 : Nat := 17307386354731069488
def w436 : Nat := 8574984533252780800
def w437 : Nat := 9838263507974946696
def w438 : Nat := 67253750442421998
def w439 : Nat := 17216699451694776558
def w440 : Nat := 18446537369818448896
def w441 : Nat := 18446462895085518916
def w442 : Nat := 18427322304606961664
def w443 : Nat := 18446744069414601796
def w444 : Nat := 18446462603027760196
def w445 : Nat := 18446462601882435584
def w446 : Nat := 13527612319861344392
def w447 : Nat := 4899991454568432708
def w448 : Nat := 4919131751848345668
def w449 : Nat := 13527612320720289792
def w450 : Nat := 3684788551609941930
def w451 : Nat := 18422593451123684130
def w452 : Nat := 18446481294725419264
def w453 : Nat := 6124914186347614464
def w454 : Nat := 4900009854208333056
def w455 : Nat := 18446744070559943884
def w456 : Nat := 1145359564
def w457 : Nat := 15982430432990658508
def w458 : Nat := 6144317044709195724
def w459 : Nat := 6149102338071383244
def w460 : Nat := 12297641736777957120
def w461 : Nat := 18432351247455280588
def w462 : Nat := 18432201129758315844
def w463 : Nat := 3689573991001008810
def w464 : Nat := 8646629811587842048
def w465 : Nat := 17197558131071778816
def w466 : Nat := 17197745778192984746
def w467 : Nat := 12297904149263740586
def w468 : Nat := 18446556353573901636
def w469 : Nat := 12316782033772609536
def w470 : Nat := 187939178982126
def w471 : Nat := 206338818882474
def w472 : Nat := 12297641735638155264
def w473 : Nat := 12297641736497135616
def w474 : Nat := 6144110851919201348
def w475 : Nat := 13527612247705893802
def w476 : Nat := 4919150444686890308
def w477 : Nat := 4923916827594409028
def w478 : Nat := 12297641735357399040
def w479 : Nat := 225176558816460
def w480 : Nat := 12297641736777891840
def w481 : Nat := 225179967999180
def w482 : Nat := 13527612320720333482
def w483 : Nat := 18413248040372076424
def w484 : Nat := 18446744071705233544
def w485 : Nat := 1229764173535182848
def w486 : Nat := 15924971278159633664
def w487 : Nat := 17207390840222969548
def w488 : Nat := 18446744072266754560
def w489 : Nat := 14766965554206919918
def w490 : Nat := 14719114078010526788
def w491 : Nat := 18398611856975790080
def w492 : Nat := 17216923606038006988
def w493 : Nat := 3689330050029789730
def w494 : Nat := 18374873400926579200
def w495 : Nat := 14757432788391882478
def w496 : Nat := 15987159432502824140
def w497 : Nat := 14757395259540303598
def w498 : Nat := 14757395256676992068
def w499 : Nat := 18446462600164474880
def w500 : Nat := 3746713415867891712
def w501 : Nat := 3674937296789962752
def w502 : Nat := 18432387754677305088
def w503 : Nat := 18374910784321932288
def w504 : Nat := 13527593556008217258
def w505 : Nat := 14700029562624999168
def w506 : Nat := 18446462602168762368
def w507 : Nat := 18446462599591821312
def w508 : Nat := 12297828652328593920
def w509 : Nat := 14757394382794312704
def w510 : Nat := 3689348595698578176
def w511 : Nat := 12321754755499010730
def w512 : Nat := 14771750482783227084
def w513 : Nat := 14699974363705298124
def w514 : Nat := 18446462603011031040
def w515 : Nat := 18446462598749552640
def w516 : Nat := 14757395258967588864
def w517 : Nat := 3689348814741897216
def w518 : Nat := 2863311530

def s0_T : Nat := 10995706271387654296
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,128]
def s0_QM : List Nat := [1,2,4,32,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,2,1]]
def s0_d_1 : List (List Nat) := [[w193,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w0,w77],[w43,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 434041037028460038
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8,16,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w77,w24],[w36,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w1,w24],[w36,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12306]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w4,w131],[w112,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w39,w1],[w9,w4,w1],[w4,w81,w1],[w43,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 169450521589580378
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,3,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(0,[(2,0,2)]),(1,[(3,0,1)]),(1,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(3,1,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16,64,512]
def s3_QM : List Nat := [1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,0,10,11,14,12,13,15,16,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s3_d_2 : List (List Nat) := [[w85,w4,w15],[w15,w1,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w4,w0,w1,w313],[w231,w4,w0,w1],[w4,w0,w1,w114],[w232,w4,w0,w1],[w36,w102,w0,w3],[w4,w0,w88,w3],[w85,w4,w0,w3],[w0,w1,w113,w3],[w94,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 2 [50]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 9 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w34,w4,w0,w1,w3],[w4,w0,w1,w77,w3],[w36,w4,w0,w1,w3],[w102,w4,w0,w1,w3],[w73,w4,w0,w1,w3],[w4,w0,w1,w3,w56],[w82,w4,w0,w1,w3],[w6,w4,w0,w1,w3],[w4,w0,w64,w1,w3],[w4,w0,w1,w3,w115],[w132,w4,w0,w1,w3],[w49,w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 9) (nx := s3_x_3) (decHints s3_P 42 [1170957963763921409,4289398454306741003,8893203058935923113,16]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 12 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 12) (nx := s3_x_4) (decHints s3_P 22 [1155603515509314016,11792784430560]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 3182967604875373612
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32]
def s4_QM : List Nat := [1,2,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w0,w314],[w315,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w39,w1],[w160,w0,w1],[w34,w0,w1],[w102,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 13599952493558414524
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,128]
def s6_QM : List Nat := [1,2,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,3,1]]
def s6_d_1 : List (List Nat) := [[w316,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w33,w0,w1],[w9,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 497092393899001574
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,3,[3,0,2],true) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[3,1,2],true),(14757395258967641292,3,[3,0,2],true),(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[]),(2,[]),(2,[(3,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[0]],[1,2,5,6,7,9,10],[0,3,4,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,32,64,128,512,1024]
def s7_QM : List Nat := [1,8,16,256,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[4,0,1,6,7,3,2,5,8,10,11]]
def s7_d_2 : List (List Nat) := [[w103,w0,w64]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 1 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w103,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 1) (nx := s7_x_2) (decHints s7_P 1 [3]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w33,w4,w0,w1,w3],[w34,w4,w0,w1,w3],[w36,w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 1) (nx := s7_x_3) (decHints s7_P 7 [117793825]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 18 [189874525965652499,1374]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 4485090715960753726
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32]
def s8_QM : List Nat := [1,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3]]
def s8_d_1 : List (List Nat) := [[w0,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w39,w1],[w36,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12321]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 13744632839234567870
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,128]
def s9_QM : List Nat := [1,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 3 6 2 4 1365 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,1,3]]
def s9_d_1 : List (List Nat) := [[w9,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w4,w0,w77],[w9,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 2 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12321]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 10374762997921517562
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(2,0,2)]),(1,[(3,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,32768]
def s10_QM : List Nat := [1,4,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 6 6 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,8,6,11,7,9,15,2,3,4,5,13,14,16,10],[12,19]]
def s10_d_2 : List (List Nat) := [[w33,w1,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w4,w0,w1,w234],[w4,w0,w133,w3],[w4,w0,w64,w115],[w317,w0,w1,w3],[w235,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 1 [3]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 5 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w34,w4,w0,w1,w3],[w4,w0,w1,w77,w3],[w82,w4,w0,w1,w3],[w102,w4,w0,w1,w3],[w4,w0,w64,w1,w3],[w4,w0,w1,w3,w115],[w132,w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 5) (nx := s10_x_3) (decHints s10_P 24 [49568543998515216,392302625]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 7 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 7) (nx := s10_x_4) (decHints s10_P 22 [4261163594654159328,483490769544418016]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 53481061631262910
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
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
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,2,3,4,5,7],[0,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,128]
def s11_QM : List Nat := [1,64,256,512,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2016]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 11004713608083445944
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,128,2048,4096,32768]
def s12_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1504]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 10991202603039758472
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,7,11,12,15],[0,1,2,4,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,128,2048,4096,32768]
def s13_QM : List Nat := [1,2,4,16,32,64,256,512,1024,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2784]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12681204150587666428
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 15 12 4 16 18764998447377 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1504]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 53759787828969022
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (11574427654092267680,4,[3,4,1],true) := mkSlice (w := 5) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (14757395258967641292,5,[4,3,2,0],true) := mkSlice (w := 2) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (9838263505978427528,4,[3,4,2],true) := mkSlice (w := 3) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (17361641481138401520,5,[4,3,1,0],true) := mkSlice (w := 4) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (12297829382473034410,5,[3,4,1,2],true) := mkSlice (w := 1) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (93823560602965,4,[3,1,2],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (281470681808895,5,[3,0,1,2],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(11574427654092267680,4,[3,4,1],true),(6148914691236517205,6,[1,2,3,4],false),(13889313184910721216,4,[0,3,4],false),(71777214294589695,6,[0,4,1,2],false),(18446462603027742720,5,[0,1,2,3],false),(14757395258967641292,5,[4,3,2,0],true),(9838263505978427528,4,[3,4,2],true),(17361641481138401520,5,[4,3,1,0],true),(12297829382473034410,5,[3,4,1,2],true),(6148820867675914240,4,[1,2,3],false),(71776119077928960,4,[0,1,2],false),(93823560602965,4,[3,1,2],false),(281470681808895,5,[3,0,1,2],false),(1095216660735,4,[0,1,2],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(1,[]),(2,[]),(3,[(0,2,3),(1,2,3)]),(4,[]),(5,[]),(6,[]),(3,[(2,2,3),(1,4,0)]),(7,[]),(3,[]),(6,[(3,0,2)]),(8,[]),(1,[(0,1,2),(3,4,0)]),(1,[(2,0,2)]),(3,[(2,0,2)]),(9,[]),(10,[]),(3,[(1,0,2)]),(11,[(3,0,1)]),(0,[]),(12,[]),(9,[(2,0,2)]),(9,[(1,0,2)]),(3,[(0,2,3)]),(13,[]),(3,[(3,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(11,[]),(1,[(0,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[1]],[1,2,3,4,5,9,10,12,14,15,17,18,19,20,23],[0,6,7,8,16,22,25,26,27,28,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,512,1024,4096,16384,32768,131072,262144,524288,1048576,8388608]
def s15_QM : List Nat := [1,64,128,256,65536,4194304,33554432,67108864,134217728,268435456,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 30 30 4095 15 12 4096 (ofL [281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[5,11,6,1,9,20,8,4,2,19,16,28,24,15,31,33],[13,27,0,32,30,18,36,43,48,34,26,37,38,39,40,42],[35,54,41,46,47,29,3,7,10,23,44,17,45,56,57,12],[14,21,22,25,63,64,69,49,50,51,52,82,84,87,76,77],[83,53,59,55,58]]
def s15_d_4 : List (List Nat) := [[w89,w4,w236,w3,w2],[w89,w59,w4,w24,w2],[w18,w4,w236,w3,w2],[w18,w59,w134,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [123]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w89,w4,w161,w1,w3,w2],[w89,w4,w24,w3,w2],[w89,w59,w4,w0,w1,w2],[w4,w81,w24,w3,w2,w95],[w59,w4,w81,w24,w3,w2],[w89,w18,w4,w24,w3,w2],[w18,w59,w4,w1,w24,w2],[w237,w59,w4,w0,w1,w2],[w18,w134,w1,w3,w2],[w134,w0,w1,w3,w2,w95],[w59,w134,w0,w1,w3,w2],[w59,w4,w0,w1,w238,w2],[w18,w55,w4,w162,w3,w2],[w18,w59,w55,w4,w1,w2],[w161,w0,w318,w1,w3,w2],[w319,w0,w162,w1,w3,w2],[w59,w4,w161,w0,w1,w2],[w239,w320,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 36 [8339478701932251059,13990573235611349943,14085935008709915836,3427613]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 18 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w18,w4,w39,w1,w3,w2],[w321,w4,w0,w1,w3,w2],[w4,w0,w1,w3,w74,w2],[w18,w9,w4,w1,w3,w2],[w4,w0,w1,w3,w104],[w194,w4,w0,w1,w3],[w89,w4,w0,w1,w3,w2],[w4,w81,w24,w3,w2],[w4,w81,w0,w1,w3,w2,w95],[w59,w4,w81,w0,w1,w3,w2],[w18,w4,w1,w24,w3,w2],[w237,w4,w0,w1,w3,w2],[w4,w0,w1,w24,w3,w2,w95],[w59,w4,w0,w1,w24,w3,w2],[w134,w0,w1,w3,w2],[w4,w0,w1,w3,w238,w2],[w18,w55,w4,w1,w3,w2],[w55,w4,w0,w1,w3,w2,w95],[w59,w55,w4,w0,w1,w3,w2],[w4,w0,w1,w3,w195],[w322,w4,w0,w1,w3],[w89,w18,w4,w0,w1,w3,w2],[w18,w4,w0,w162,w1,w3,w2],[w4,w161,w0,w1,w3,w2],[w18,w59,w4,w0,w1,w2],[w239,w4,w0,w1,w3,w2],[w323,w4,w0,w1,w2],[w70,w0,w1,w3,w2],[w4,w324,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 18) (nx := s15_x_5) (decHints s15_P 530 [3110580551842734939,11548496243935291394,10838267869684542221,15678947851446482193,3612222463071623856,6301962398013924404,34756892688659252,9379381897009834795,6260446452655434667,2168453665095245345,3536203761516943847,9779662753148811419,135824786788681948,3351718157818978862,9759791581157377504,4289061512840316235,310669244379467144,7369015178336911290,14967255973947199492,13541092648072361136,2026096356838392940,10825752097071194850,4631499785407697683,5208489347930044000,4613974937496472712,6967856658540700808,13005282177970477927,9249232680629968396,16167484919704315166,13296515192069320226,1390557145222309325,9550373151836025340,16741979084963474176,10035153596481713842,12988856321636268717,1268943834457029306,1953232930689200305,6132645403896971364,137111856817775029,16221532513279074862,3884106815627746861,12269213135427252529,2154469554939396]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 29 = s15_d_6.length := rfl
def s15_d_7_0 : List (List Nat) := [[w4,w0,w39,w1,w3,w2],[w9,w4,w0,w1,w3,w2],[w4,w0,w1,w3,w56,w2],[w4,w0,w1,w3,w2,w31],[w7,w4,w0,w1,w3,w2],[w4,w81,w0,w1,w3,w2],[w4,w0,w1,w24,w3,w2],[w55,w4,w0,w1,w3,w2],[w4,w0,w1,w3,w13,w2],[w18,w4,w0,w1,w3,w2],[w4,w17,w0,w1,w3,w2],[w4,w0,w1,w3,w2,w135],[w22,w4,w0,w1,w3,w2],[w40,w4,w0,w1,w3,w2],[w4,w0,w1,w3,w2,w95]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 29) (nx := s15_x_6) (decHints s15_P 897 [16362475945630831587,12889472961714795285,12759050762216116482,819251710484878355,1590071810413243179,8147364744493537553,2946219347719442705,2450526310332760585,3678080984552476715,3545251224136789553,16285826734882939443,3688986180693597761,1251000011631694308,8457233653559400419,1546795058242593111,1445959037791645209,1301839432807211787,4688576052389287441,2536397279181607651,9305428474184459614,13989911731591192867,28818939215785002,8680785351163806848,9259541598755487832,13965317775607365760,216457563781071566,16157945697071554081,1129089945460835,5547027847078494332,3918536027223280635,5072774347224024675,2514732636344579686,604010554426206505,11271206260990577800,216705143895284587,2179885019225457409,16176963124457385536,14794326854747678818,12763521692708205024,18435070059447862325,2673865469549872128,12818414581813742000,307380330661685793,9345501436223534148,2401352444698354826,5911854884916867584,6075654235789547326,121738477187716379,9347250714852720667,6302064349646271973,5764789904797077552,7124835723615569120,15033085925984851829,3995101687939794690,5125368399437190483,12827008340194719655,8597946873657630898,16164838162805325957,8609287608749005649,6944663202426872677,10765369363635904104,16725913702788883998,804749252086865489,8597904037149084459,17997723047489008501,8576854206677378096,8603875804441601031,75064289780839]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := [[w59,w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 29) (nx := s15_x_6) (decHints s15_P 57 [11890916254662595893,16190973187576915285,4683106663478402629,4976229381636014564,293219877349]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := (s15_d_7_0 ++ s15_d_7_1)
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append s15_l_7_0 s15_l_7_1)
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 16 = s15_d_7.length := rfl
def s15_d_8 : List (List Nat) := [[w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := levelStep_fast (nl := 16) (nx := s15_x_7) (decHints s15_P 40 [4085781054562711987,6985307003769015092,5120395397814206916,5528466773001113452,120060]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)

def s16_T : Nat := 3327647950551526958
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32]
def s16_QM : List Nat := [1,16,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 4 4 16 4369 65535 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_2 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 3 := lowSearch s16_B s16_l_2 (by decide +kernel)

def s17_T : Nat := 3381691970726276846
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s17_QM : List Nat := [1,16,256,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 211368938551832302
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,25,29),(3,18,26),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,2,10,13,17,18,25],[0,12,26,29])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,1024,8192,131072,262144,33554432]
def s18_QM : List Nat := [1,4096,67108864,536870912]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 7 4 16 17895697 268435455 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 859637695904615406
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s19_B s16_B s16_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(6148914691236517205,4,[1,2,3],false),(3689348814741910323,3,[0,3,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(3,1,2)]),(2,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6,7,8,9,11],[0,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64,128,256,512,2048]
def s19_QM : List Nat := [1,16,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,0,4,5,2,3,6]]
def s19_d_3 : List (List Nat) := [[w163,w4,w0,w3],[w21,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w4,w0,w1,w3,w13],[w11,w4,w0,w1,w3],[w49,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 8 [1141965601]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 3 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 3) (nx := s19_x_4) (decHints s19_P 11 [27832166089890784]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 9404222468949967490
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [2,128]
def s20_QM : List Nat := [1,4,8,16,32,64]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 63 2 6 64 65 4095 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,3,2,1]]
def s20_d_1 : List (List Nat) := [[w36,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_1 : LevelN true s20_T 1 s20_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 0) rfl rfl (by decide +kernel)
def s20_x_1 := toC16 s20_d_1
theorem s20_n_1 : 1 = s20_d_1.length := rfl
def s20_d_2 : List (List Nat) := [[w33,w4,w1],[w36,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 1) (nx := s20_x_1) (decHints s20_P 2 [0]) s20_cfg s20_l_1 s20_n_1 rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 2 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 2) (nx := s20_x_2) (decHints s20_P 4 [12816]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 10993454437213706384
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(1,0,2)]),(0,[(2,0,2)]),(1,[(3,1,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[0]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,128,2048,4096,32768]
def s21_QM : List Nat := [1,2,4,8,32,64,256,512,1024,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 6 6 2047 5 11 2048 17600780175361 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,6,7,10,13,2,14,3,4,5,8,15,9,11,19],[16,17,18,12]]
def s21_d_2 : List (List Nat) := [[w193,w4,w115]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 1 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w33,w39,w1,w3],[w4,w0,w233,w3],[w4,w131,w0,w3],[w44,w0,w1,w3],[w193,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 1) (nx := s21_x_2) (decHints s21_P 1 [2]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 5 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w33,w4,w0,w1,w3],[w4,w0,w39,w1,w3],[w160,w4,w0,w1,w3],[w34,w4,w0,w1,w3],[w4,w0,w1,w77,w3],[w36,w4,w0,w1,w3],[w43,w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 5) (nx := s21_x_3) (decHints s21_P 24 [9544817565458506256,2835419152]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 7 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 7) (nx := s21_x_4) (decHints s21_P 26 [2163051307443358514,5031964279790337,16]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 1934888513964743386
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,4,[1,0,2],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[3,0,1],true)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(3,0,1)]),(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(1,[(0,1,2)]),(3,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,64,128,512,2048,4096]
def s22_QM : List Nat := [1,4,32,256,1024,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[2,4,7,8,9,10,11,3,5,6,0,1,12,13,14]]
def s22_d_1 : List (List Nat) := [[w112,w162],[w103,w240],[w325,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_1 : LevelN true s22_T 1 s22_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 0) rfl rfl (by decide +kernel)
def s22_x_1 := toC16 s22_d_1
theorem s22_n_1 : 3 = s22_d_1.length := rfl
def s22_d_2 : List (List Nat) := [[w18,w112,w1],[w103,w15,w1],[w89,w112,w1],[w103,w326,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 3) (nx := s22_x_1) (decHints s22_P 6 [4535619]) s22_cfg s22_l_1 s22_n_1 rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 4 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[w0,w112,w1,w3],[w103,w0,w1,w3],[w81,w112,w1,w3],[w103,w81,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 4) (nx := s22_x_2) (decHints s22_P 4 [25923]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 4 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w33,w4,w0,w1,w3],[w9,w4,w0,w1,w3],[w34,w4,w0,w1,w3],[w102,w4,w0,w1,w3],[w4,w81,w0,w1,w3],[w4,w81,w1,w3],[w43,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 4) (nx := s22_x_3) (decHints s22_P 23 [10957651072264712378,571547938]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 7 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 7) (nx := s22_x_4) (decHints s22_P 23 [1347053340837888275,126308308761362]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 211109453807616750
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,32,64,128,512]
def s23_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12163282290579646668
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s24_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 169723200473332314
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,5,13),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (225176545447116,4,[3,0,2],false) := mkSlice (w := 2) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (56294136361779,4,[3,0,2],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (12297829382473034410,4,[4,2,1,3],true) := mkSlice (w := 1) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (3472328296227680304,3,[4,0,3],true) := mkSlice (w := 4) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (9838263505978427528,3,[4,2,3],true) := mkSlice (w := 3) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (13889313184910721216,3,[4,0,3],true) := mkSlice (w := 6) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false),(225176545447116,4,[3,0,2],false),(56294136361779,4,[3,0,2],false),(3689348814741910323,6,[0,3,2,4],false),(14757395258967641292,6,[0,2,3,4],false),(18374966859414961920,4,[0,2,1,4],false),(12297829382473034410,4,[4,2,1,3],true),(3472328296227680304,3,[4,0,3],true),(9838263505978427528,3,[4,2,3],true),(3674993371882992384,3,[0,2,4],false),(13889313184910721216,3,[4,0,3],true)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3),(3,4,0)]),(1,[(0,0,1),(3,3,2)]),(2,[(0,0,2),(3,3,1)]),(1,[(0,0,2),(3,3,1)]),(3,[(0,1,2),(3,4,0)]),(4,[]),(3,[]),(0,[(0,0,2),(3,4,3)]),(1,[]),(2,[]),(5,[]),(6,[]),(7,[]),(8,[]),(0,[]),(0,[(1,0,2),(0,4,3)]),(4,[(0,0,2),(3,4,1)]),(2,[(0,0,1)]),(1,[(0,0,1)]),(2,[(0,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(9,[]),(1,[(3,0,1)]),(3,[(0,1,2),(1,4,0)]),(0,[(0,2,3),(1,4,0)]),(4,[(0,1,2),(3,4,0)]),(1,[(0,0,2)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(1,[(3,0,2)]),(4,[(0,0,1)]),(3,[(0,0,2)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(10,[]),(0,[(2,0,2)]),(3,[(3,0,2)]),(0,[(3,0,2)]),(3,[(0,0,1)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(0,[(2,0,3)]),(3,[(3,0,1)]),(0,[(3,0,3)]),(3,[(0,1,2)]),(4,[(0,1,2)]),(4,[(2,1,2)]),(3,[(3,1,2)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,4,9,11,12,13,14,15,19,20,22,25],[0,5,8,10,18,23,24,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,16,512,2048,4096,8192,16384,32768,524288,1048576,4194304,33554432]
def s25_QM : List Nat := [1,32,256,1024,262144,8388608,16777216,134217728,268435456,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 51 51 2047 12 11 2048 (ofL [36046397799139329,1126449931223104,2]) (ofL [1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[10,11,6,9,12,5,14,13,22,4,51,8,2,17,19,0],[35,45,31,39,53,26,3,52,54,58,59,60,61,62,20,24],[28,32,40,46,57,18,63,64,66,67,68,27,69,55,56,23],[65,30,37,41,43,47,15,72,73,75,81,82,85,87,1,7],[16,21,25,29,33,34,36,38,70,71,42,74,44,76,77,78],[79,80,83,84,48,49,86,50]]
def s25_d_3 : List (List Nat) := [[w36,w0,w133,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w241,w4,w0,w1,w19],[w82,w0,w1,w114,w2],[w82,w0,w1,w77,w19],[w4,w0,w1,w114,w19],[w4,w0,w1,w327,w114],[w328,w4,w0,w1,w3],[w4,w0,w1,w242,w19],[w36,w0,w133,w3,w2],[w82,w36,w0,w1,w19],[w4,w243,w0,w1,w19],[w244,w4,w0,w1,w19],[w4,w0,w133,w1,w19],[w0,w64,w1,w113,w19],[w0,w1,w113,w19,w3],[w94,w4,w0,w1,w19],[w94,w0,w64,w1,w19],[w94,w0,w1,w19,w3],[w94,w0,w1,w19],[w245,w4,w0,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 1) (nx := s25_x_3) (decHints s25_P 20 [5450678328794696523,13482575634567510811,3021755]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 19 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w241,w4,w0,w1,w3,w2],[w231,w4,w0,w1,w3,w2],[w34,w4,w0,w1,w19,w3],[w82,w0,w1,w77,w3,w2],[w4,w0,w1,w114,w3,w2],[w4,w0,w1,w114,w2],[w232,w4,w0,w1,w2],[w4,w0,w1,w77,w19,w3],[w4,w0,w1,w242,w3,w2],[w36,w0,w1,w3,w56,w2],[w82,w36,w0,w1,w3,w2],[w36,w4,w0,w1,w19,w3],[w4,w243,w0,w1,w3,w2],[w102,w4,w0,w1,w19,w3],[w244,w4,w0,w1,w3,w2],[w73,w4,w0,w64,w1,w2],[w132,w73,w4,w0,w1,w2],[w73,w4,w0,w1,w19,w3],[w73,w4,w0,w1,w19],[w4,w0,w329,w1,w3,w2],[w4,w0,w133,w1,w3,w2],[w82,w4,w0,w64,w1,w2],[w82,w4,w0,w1,w19],[w85,w4,w0,w1,w3,w2],[w6,w4,w0,w1,w19,w3],[w0,w64,w1,w113,w3,w2],[w0,w1,w113,w3,w2],[w94,w4,w0,w1,w3,w2],[w94,w0,w64,w1,w3,w2],[w94,w0,w1,w3,w2],[w4,w0,w64,w1,w19,w3],[w4,w0,w64,w1,w19],[w330,w4,w0,w1,w3,w2],[w245,w4,w0,w1,w3,w2],[w132,w4,w0,w1,w19],[w235,w4,w0,w1,w3,w2],[w49,w4,w0,w1,w19,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 19) (nx := s25_x_4) (decHints s25_P 220 [14630559889375797849,2007961357377122715,16194149813284490001,12957712895390806289,810576162349799693,5818704254343297472,12685290135044772082,3127218510991723202,2670931634742307756,16889852637372089,5619255717338743488,5497896526655344008,16245828885353888713,12328000044483542209,12365399801107963033,859286252690361324,14257211203544732595,6917779376246415309,8164789287367606,7892678664168342976,96514853]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 37 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w34,w4,w0,w1,w3,w2],[w4,w0,w1,w77,w3,w2],[w36,w4,w0,w1,w3,w2],[w102,w4,w0,w1,w3,w2],[w73,w4,w0,w1,w3,w2],[w4,w0,w1,w3,w56,w2],[w82,w4,w0,w1,w3,w2],[w6,w4,w0,w1,w3,w2],[w4,w0,w64,w1,w3,w2],[w4,w0,w1,w3,w115,w2],[w132,w4,w0,w1,w3,w2],[w49,w4,w0,w1,w3,w2],[w4,w0,w1,w19,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 37) (nx := s25_x_5) (decHints s25_P 488 [725398863666983492,12773360516859313328,10446582806325151431,2675459775925403921,1242198624457671957,1147070321999813056,293056494841396042,883009384146681776,1949825934197802012,13907532442095669537,15527705028186039867,8958267345375054967,10031314146244731477,10051061899582243196,4340376288656940156,1297185255871004945,1171249330373349970,5776060269711274240,6931354351340494933,76592922962899046,16073066477950863501,1446255080656408589,15493193291822469151,10118200774054738393,2256853303108443930,5938881818233003030,10118335223158827916,6700582207433688064,1159429905944264719,5022727798918348868,1168227132537585664,481922566425051633,15054598433357062192,288421141572158602,5413064243716006384,3919094023403685154,17311913608539817396,14896134102837894944,17139855885625867458,1152110274336197427,112571345596416]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 13 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 13) (nx := s25_x_6) (decHints s25_P 32 [4408421072448410082,16309190467976096668,7765021784663718738,30]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 10993489759024756912
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s26_B s21_B s21_L (by decide +kernel)
def s26_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[4,5,7,11,12,13,20,23,27],[0,3,6,8,19,21,25,26,29])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,32,128,2048,4096,8192,1048576,8388608,134217728]
def s26_QM : List Nat := [1,8,64,256,524288,2097152,33554432,67108864,536870912]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 511 9 9 512 (ofL [18049651735527937,4104]) (ofL [1152921504606846975,2097151]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [143328]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 10991193772586995840
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s27_B s21_B s21_L (by decide +kernel)
def s27_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[7,12,19,27,28],[3,4,5,6,11,17,18,20,24,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [128,4096,524288,134217728,268435456]
def s27_QM : List Nat := [8,16,32,64,2048,131072,262144,1048576,16777216,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := [[w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [143328]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 4221016550080254
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s28_B s23_B s23_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[1,2,4,9,10,11,19],[0,8,20,23,27])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,16,512,1024,2048,524288]
def s28_QM : List Nat := [1,256,1048576,8388608,134217728]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 31 7 5 32 1108378657 34359738367 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 9403659510406480512
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s29_B s0_B s0_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[7,9,15],[0,1,2,3,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [128,512,32768]
def s29_QM : List Nat := [1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 8191 3 13 8192 67117057 549755813887 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2016]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 1080317444951510782
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s30_B s16_B s16_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s30_QM : List Nat := [1,256,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 9406474303123915402
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s31_B s4_B s4_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,128,512,32768]
def s31_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w4,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [2016]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 859892782602318830
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,0,8),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12249977906276641280,4,[2,4,1],true) := mkSlice (w := 9) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s32_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (12297829382473034410,5,[3,2,4,1],true) := mkSlice (w := 1) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (6124988953138320640,3,[4,1,2],true) := mkSlice (w := 8) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (9838263505978427528,4,[3,2,4],true) := mkSlice (w := 3) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (3689292520605548544,3,[0,3,2],false) := mkSlice (w := 16) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_14 : SliceProp true s32_R s32_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_15 : SliceProp true s32_R s32_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_16 : SliceProp true s32_R s32_T (14757395258967641292,5,[3,4,2,0],true) := mkSlice (w := 2) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_17 : SliceProp true s32_R s32_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_18 : SliceProp true s32_R s32_T (18374966859414961920,5,[4,2,1,0],true) := mkSlice (w := 8) s32_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_19 : SliceProp true s32_R s32_T (281470681808895,5,[2,0,1,3],false) := mkSlice (w := 0) s32_B s14_B s14_L (by decide +kernel)
def s32_Z : List SliceD := [(12249977906276641280,4,[2,4,1],true),(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,5,[3,2,4,1],true),(6124988953138320640,3,[4,1,2],true),(5787213827046133840,3,[1,3,4],false),(14699973487531969536,4,[0,2,4],false),(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,6,[0,4,1,3],false),(3472328296227680304,3,[0,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(1085086035472220160,4,[0,1,3],false),(9838263505978427528,4,[3,2,4],true),(3689292520605548544,3,[0,3,2],false),(93823560602965,4,[2,1,3],false),(16557098929935,4,[0,1,3],false),(3689348814741910323,4,[0,3,2,4],false),(14757395258967641292,5,[3,4,2,0],true),(6148820867675914240,4,[1,2,3],false),(18374966859414961920,5,[4,2,1,0],true),(281470681808895,5,[2,0,1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_19
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(0,[]),(1,[]),(2,[]),(1,[(0,1,2),(3,4,0)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(7,[(1,0,2)]),(18,[]),(19,[]),(7,[(1,0,3)]),(17,[(3,1,2)]),(13,[(3,0,2)]),(7,[(3,2,3)]),(7,[(1,2,3)]),(9,[(1,1,3),(2,4,2)]),(7,[(2,2,3),(1,4,0)]),(7,[(2,2,3)]),(7,[(3,2,3),(1,4,0)]),(9,[(3,1,3),(1,4,0)]),(1,[(3,1,2)]),(9,[(3,2,3)]),(1,[(0,0,2)]),(7,[(0,2,3)]),(9,[(1,1,3)]),(9,[(3,1,3)]),(1,[(0,1,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,5,6,8,9,12,13,14,15,17,18,21,22,23,24,25,27],[0,4,10,11,16,20,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,32,64,256,512,4096,8192,16384,32768,131072,262144,2097152,4194304,8388608,16777216,33554432,134217728]
def s32_QM : List Nat := [1,16,1024,2048,65536,1048576,67108864,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 40 40 2047 18 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,128]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,262143]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[21,7,18,1,9,3,11,2,22,13,16,12,15,8,6,10],[19,17,34,14,33,0,40,26,50,42,43,27,44,45,48,51],[53,41,46,47,49,52,54,55,56,57,58,61,20,23,30,31],[35,59,60,62,69,71,72,73,74,77,78,79,84,85,86,89],[4,5,24,25,28,29,32,36,37,63,64,65,66,67,68,38],[70,39,75,76,80,81,82,83,87,88,90]]
def s32_d_4 : List (List Nat) := [[w49,w0,w105,w246,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 1 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w0,w1,w105,w246,w3,w2],[w331,w0,w1,w105,w3,w2],[w49,w4,w0,w105,w2],[w40,w4,w0,w105,w3,w2],[w55,w40,w4,w3,w13,w2],[w55,w37,w1,w3,w2],[w163,w4,w0,w332,w3,w2],[w4,w0,w333,w196,w3,w2],[w40,w21,w0,w1,w3,w2],[w23,w106,w0,w1,w3,w2],[w197,w4,w0,w198,w3,w2],[w4,w199,w0,w198,w3,w2],[w49,w4,w0,w19,w334,w3],[w30,w136,w0,w1,w19,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 1) (nx := s32_x_4) (decHints s32_P 38 [1420339572872295339,4704875932613166123,3968035807567646902,7416291611]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 14 = s32_d_5.length := rfl
def s32_d_6_0 : List (List Nat) := [[w55,w4,w39,w1,w3,w2],[w335,w4,w0,w1,w3,w2],[w4,w0,w1,w164,w3,w2],[w55,w9,w4,w1,w3,w2],[w4,w0,w1,w336,w3],[w247,w4,w0,w1,w3,w2],[w247,w4,w0,w3,w2],[w4,w0,w1,w3,w104],[w4,w0,w1,w88,w3,w2],[w4,w0,w1,w26,w3],[w197,w4,w0,w1,w3,w2],[w55,w4,w0,w1,w105,w3,w2],[w4,w0,w1,w105,w3,w2],[w55,w4,w1,w3,w13,w2],[w18,w55,w4,w1,w3,w2],[w55,w49,w4,w0,w3,w2],[w55,w40,w4,w0,w3,w2],[w55,w4,w0,w1,w19,w3],[w42,w55,w4,w0,w1,w3],[w163,w4,w0,w1,w3,w2],[w163,w4,w0,w3,w2],[w40,w4,w0,w1,w3,w13,w2],[w4,w0,w1,w3,w195],[w37,w0,w1,w3,w2],[w4,w0,w1,w196,w3,w2],[w4,w0,w196,w3,w2],[w4,w0,w1,w3,w200],[w21,w0,w1,w3,w2],[w4,w0,w1,w337,w3,w2],[w40,w11,w4,w0,w1,w3,w2],[w23,w4,w0,w1,w3,w2],[w49,w4,w17,w0,w3,w2],[w49,w4,w0,w3,w2],[w4,w0,w64,w19,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 14) (nx := s32_x_5) (decHints s32_P 835 [6582874118657906539,1230121049481525545,6145008263891073821,2104063201634693123,11039826094178251563,3459761956411754311,8554997023566431848,5301900437097245474,10064203261477067153,10513686956383506917,8455282798468655134,16539021337668457001,194449399397490321,17488603270198402640,2202788663447726960,137392782202262496,8455878148712687678,4932344645663544693,2198294408782702215,1362407133919715817,9685015948417529175,7710462915752367793,8840894978923314065,12975505036850715573,12759018956692263500,1758235005320686354,4910068813253382689,1460312112421257410,2454780934799043729,148923046157183761,4860095656301058,3108075327582023979,4784619535446682180,12259548492342473396,12734573480968406027,6942870764368689,11608768123047160593,1877450261777484641,10020790775163073307,297873249714785818,13970199175103932480,135704542643798704,16319967051231002628,2487078114139119105,137674414361943051,6926118277691336734,4470152615151601152,340220483079111145,293910545385513790,7512606897844469054,2166762613829206150,3137953410190283232,2198284788335389579,137427966544970209,5565949836031713286,6293659800127724303,3155634801934083106,14015397828716139585,8582547358968099251,7356111607189234214,13439172891502973202,1888050212784218804,2166762558335094785,3593905737283904580,4205856139680800798,11664373724598100014,167813150]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : List (List Nat) := [[w42,w4,w0,w64,w3],[w4,w0,w1,w3,w338],[w4,w199,w0,w1,w3,w2],[w49,w40,w4,w0,w3,w2],[w49,w4,w0,w1,w19,w3],[w42,w49,w4,w0,w1,w3],[w197,w49,w4,w0,w3,w2],[w49,w4,w199,w0,w3,w2],[w339,w49,w4,w0,w3,w2],[w49,w4,w0,w198,w3,w2],[w49,w4,w0,w19,w3,w2],[w49,w4,w0,w19,w3],[w42,w49,w4,w0,w3],[w30,w4,w0,w1,w3,w2],[w30,w4,w0,w1,w19,w3],[w4,w0,w1,w19,w3],[w4,w0,w340,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 14) (nx := s32_x_5) (decHints s32_P 466 [11574445355756991203,801098872059026992,2198284788271099393,137427966544970209,13075840151155924998,7387066964516017174,725444076129136920,7353045906247519078,11532206478342173610,135422658430110475,135442370021320320,9658920066147692193,11529744040826429619,1224979857274904112,13468879662725411627,15792737076988977328,5410143739676857265,12942020671838567244,11664781190765741074,12734573435476457995,8871707238477249184,4267902486201453787,4612895074456058787,13238905327634070186,3319185991838852007,14564097911747657226,16227279102516701114,12733840743437774337,2175373868028079671,7743341554593104353,2478292923447358805,1270326372682064134,3700862786504591384,6919359846177366451,1272286170958600987,16725825720383038232,6788725904813596161,137392782055473632,4261119524868]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6 : List (List Nat) := (s32_d_6_0 ++ s32_d_6_1)
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append s32_l_6_0 s32_l_6_1)
def s32_x_6 := toC16 s32_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 51 = s32_d_6.length := by decide +kernel
def s32_d_7_0 : List (List Nat) := [[w4,w0,w39,w1,w3,w2],[w9,w4,w0,w1,w3,w2],[w4,w0,w1,w77,w3,w2],[w4,w0,w1,w3,w56,w2],[w6,w4,w0,w1,w3,w2],[w7,w4,w0,w1,w3,w2],[w4,w0,w1,w24,w3,w2],[w55,w4,w0,w1,w3,w2],[w4,w15,w0,w1,w3,w2],[w4,w0,w1,w3,w13,w2],[w18,w4,w0,w1,w3,w2],[w11,w4,w0,w1,w3,w2],[w4,w17,w0,w1,w3,w2],[w116,w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_0 : LevelN true s32_T 7 s32_d_7_0 := levelStep_fast (nl := 51) (nx := s32_x_6) (decHints s32_P 860 [16669483958600684519,6783303650810230610,6139889998579913307,12962298046485714181,5901781761325905329,3842983720824204116,6262069977732703573,10561566953276871911,6582885234278897961,8392254390046810907,16799241988666091351,6148347956839085941,3843370753420959312,6302064704367028030,2514579923069915879,14214861554867634665,537928759678565458,8455056771965801790,6036307383240971637,8612401348315935829,3355184923457977973,3682637567161991219,6437141768888058672,3842983720824167252,10914302067202282215,2442783773292619358,16812626057354955054,4819434214376218181,2315449587865936932,4472679582921246750,12979906786677331819,6969508185368436150,2184167941629060619,4910124882121529659,16438335051912299028,18161643778927905986,15245303306668840721,687808127348329365,9305039490044215552,2305880534905086305,5458627799412773394,2202790186953296779,16293624497232617952,2604171910579365313,15055753260887712292,2943140006203624716,1013116432212714022,18378908879469113349,459895074210308097,664625240640290822,2306612740930900766,10037183531057287198,2675735566315937867,2603682151230482290,4508915226575512082,4818199508084992,1225289009326967569,10500462031810168704,12126028210036128027,2761260759941400712,1919164982144180902,2819788291598364065,4765549761780983077,16797905605093360162,7197084679665753701,1992750]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_1 : List (List Nat) := [[w4,w0,w64,w3,w2],[w4,w0,w1,w3,w115,w2],[w49,w4,w0,w1,w3,w2],[w49,w4,w0,w3,w2],[w40,w4,w0,w1,w3,w2],[w4,w0,w1,w19,w3,w2],[w4,w0,w1,w19,w3],[w42,w4,w0,w1,w3],[w59,w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_1 : LevelN true s32_T 7 s32_d_7_1 := levelStep_fast (nl := 51) (nx := s32_x_6) (decHints s32_P 455 [12944189976864699935,4904615299255624752,16360962479089640637,16379715335573478977,16221965995544157761,6774791239943339585,3975271534177579512,5413645452286604597,6968770161243342879,4943618976431422346,14718120111965351939,4624705383293780292,17343641092331174718,2238730991419633664,11223524114874451018,5518696676078355,8863663582063827665,2920716679186481935,13260858484179646504,7053114084754670656,11334167504286245918,7225009949408903654,3581236028961922664,16611017066529970296,2941404884615436930,5235514293868695553,9432373877046028936,1959544241544102374,13952996311498764723,9991253372186859550,17302801322785901786,231288160203791168,15927842104139647792,8093056973172379392,17436249182466744320,6788067443855344096,136829832102044128,12448884286]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7 : List (List Nat) := (s32_d_7_0 ++ s32_d_7_1)
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := (LevelN_append s32_l_7_0 s32_l_7_1)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 23 = s32_d_7.length := rfl
def s32_d_8 : List (List Nat) := [[w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 23) (nx := s32_x_7) (decHints s32_P 44 [14410239520294075319,11257953191346337393,5533732468293389531,15449553303278775516,2256]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 4147280551525358
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[1,2,5,6,9,11,12,17,18],[0,4,10,14,16,21,22,25])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,32,64,512,2048,4096,131072,262144]
def s33_QM : List Nat := [1,16,1024,16384,65536,2097152,4194304,33554432]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6 : List (List Nat) := [[w4,w0,w1,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [118752]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 6293705708487883724
def s34_R : List Nat := [0,1,2,3,4,5]
def s34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,25,29),(3,0,8),(4,3,19),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (868082073854803968,4,[0,4,3],true) := mkSlice (w := 34) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (4294901760,6,[3,2,1,0],false) := mkSlice (w := 16) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (864704322795998208,4,[5,0,4],false) := mkSlice (w := 10) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (17294086451893370880,4,[0,4,1],true) := mkSlice (w := 44) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (17361641481138401520,9,[5,1,3,0,4],false) := mkSlice (w := 4) s34_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (71777214294589695,5,[5,1,2,0,4],false) := mkSlice (w := 0) s34_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (361695345157406720,4,[5,1,3],false) := mkSlice (w := 16) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (1085086035472220160,6,[5,3,0,1],false) := mkSlice (w := 16) s34_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (361700864190383365,6,[5,4,1,3],false) := mkSlice (w := 0) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (5787213827046133840,6,[5,4,1,3],false) := mkSlice (w := 4) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (4042322160,6,[1,3,0,4],false) := mkSlice (w := 4) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (18374966855136706560,6,[0,4,1,2],true) := mkSlice (w := 40) s34_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (5519032976645,4,[5,1,3],false) := mkSlice (w := 0) s34_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_13 : SliceProp true s34_R s34_T (13835269164735971328,4,[5,0,4],false) := mkSlice (w := 14) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_14 : SliceProp true s34_R s34_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_15 : SliceProp true s34_R s34_T (13889313181676863488,4,[0,4,3],true) := mkSlice (w := 38) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_16 : SliceProp true s34_R s34_T (4294967295,8,[3,2,1,0,4],false) := mkSlice (w := 0) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_17 : SliceProp true s34_R s34_T (18374966859414961920,7,[4,0,1,2,5],true) := mkSlice (w := 8) s34_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_18 : SliceProp true s34_R s34_T (18446744069414584320,7,[0,4,1,3,2],true) := mkSlice (w := 32) s34_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_19 : SliceProp true s34_R s34_T (88304527626320,4,[5,1,3],false) := mkSlice (w := 4) s34_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_20 : SliceProp true s34_R s34_T (12297829382473034410,5,[3,5,1,2,4],false) := mkSlice (w := 1) s34_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_21 : SliceProp true s34_R s34_T (1085102592571150095,9,[5,3,0,1,4],false) := mkSlice (w := 0) s34_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_22 : SliceProp true s34_R s34_T (18446462603027742720,7,[5,3,2,1,0],false) := mkSlice (w := 16) s34_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_23 : SliceProp true s34_R s34_T (5787125522518507520,4,[5,1,3],false) := mkSlice (w := 20) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_24 : SliceProp true s34_R s34_T (252645135,6,[3,0,1,4],false) := mkSlice (w := 0) s34_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_25 : SliceProp true s34_R s34_T (1080880403243335680,4,[1,0,4],true) := mkSlice (w := 40) s34_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_26 : SliceProp true s34_R s34_T (4042260480,4,[1,3,0],false) := mkSlice (w := 20) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_27 : SliceProp true s34_R s34_T (252641280,4,[3,0,1],false) := mkSlice (w := 16) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_28 : SliceProp true s34_R s34_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s34_B s6_B s6_L (by decide +kernel)
def s34_Z : List SliceD := [(868082073854803968,4,[0,4,3],true),(4294901760,6,[3,2,1,0],false),(864704322795998208,4,[5,0,4],false),(17294086451893370880,4,[0,4,1],true),(17361641481138401520,9,[5,1,3,0,4],false),(71777214294589695,5,[5,1,2,0,4],false),(361695345157406720,4,[5,1,3],false),(1085086035472220160,6,[5,3,0,1],false),(361700864190383365,6,[5,4,1,3],false),(5787213827046133840,6,[5,4,1,3],false),(4042322160,6,[1,3,0,4],false),(18374966855136706560,6,[0,4,1,2],true),(5519032976645,4,[5,1,3],false),(13835269164735971328,4,[5,0,4],false),(3855,4,[0,1,3],false),(13889313181676863488,4,[0,4,3],true),(4294967295,8,[3,2,1,0,4],false),(18374966859414961920,7,[4,0,1,2,5],true),(18446744069414584320,7,[0,4,1,3,2],true),(88304527626320,4,[5,1,3],false),(12297829382473034410,5,[3,5,1,2,4],false),(1085102592571150095,9,[5,3,0,1,4],false),(18446462603027742720,7,[5,3,2,1,0],false),(5787125522518507520,4,[5,1,3],false),(252645135,6,[3,0,1,4],false),(1080880403243335680,4,[1,0,4],true),(4042260480,4,[1,3,0],false),(252641280,4,[3,0,1],false),(61680,4,[0,1,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_28
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(1,[(0,2,3),(3,4,0)]),(2,[]),(3,[(3,0,2)]),(4,[]),(5,[(0,3,4)]),(6,[]),(7,[]),(8,[(1,2,3),(0,2,3)]),(9,[(0,2,3),(1,2,3)]),(0,[]),(9,[]),(8,[(3,2,3),(1,4,0)]),(10,[]),(9,[(3,2,3),(1,4,0)]),(8,[(3,2,3),(3,4,0)]),(9,[(3,2,3),(3,4,0)]),(8,[(2,2,3),(1,4,0)]),(9,[(2,2,3),(1,4,0)]),(11,[(1,0,1),(0,0,1)]),(3,[]),(9,[(2,2,3),(3,4,0)]),(12,[]),(13,[]),(12,[(2,0,1)]),(8,[]),(14,[]),(11,[]),(15,[(3,0,2)]),(16,[(0,2,3),(3,5,0)]),(11,[(0,0,2)]),(8,[(2,2,3),(3,4,0)]),(15,[]),(17,[]),(18,[]),(11,[(3,0,2)]),(19,[]),(16,[]),(20,[]),(8,[(2,2,3)]),(5,[]),(11,[(1,0,2)]),(20,[(1,0,1)]),(21,[]),(22,[]),(23,[]),(1,[]),(16,[(2,2,3),(3,5,0)]),(24,[]),(14,[(3,0,1)]),(2,[(2,0,1)]),(1,[(2,2,3)]),(7,[(3,2,3)]),(9,[(2,2,3)]),(9,[(3,0,2)]),(1,[(3,0,2)]),(11,[(3,0,1)]),(11,[(2,0,1),(3,4,2)]),(25,[]),(24,[(2,0,1)]),(10,[(2,1,2)]),(16,[(2,0,2),(2,0,3)]),(26,[]),(27,[]),(11,[(0,1,2)]),(1,[(2,0,3)]),(14,[(3,0,2)]),(11,[(0,0,1)]),(11,[(2,0,1)]),(9,[(1,0,3)]),(16,[(2,0,2),(0,3,4)]),(1,[(2,0,2)]),(11,[(3,0,1),(3,4,2)]),(16,[(2,0,2)]),(18,[(3,0,1),(3,5,2)]),(7,[(3,1,3),(1,4,0)]),(7,[(2,1,3),(1,4,0)]),(12,[(1,0,1)]),(2,[(3,0,2)]),(28,[]),(8,[(0,2,3)]),(8,[(1,2,3)]),(8,[(3,2,3)]),(8,[(2,0,3)]),(8,[(1,0,3)]),(8,[(3,0,3)]),(9,[(3,0,3)]),(9,[(0,2,3)]),(8,[(1,0,2)]),(8,[(3,0,2)]),(1,[(0,2,3)]),(16,[(0,2,3),(1,5,0)]),(6,[(3,0,2)]),(1,[(1,2,3)]),(16,[(2,2,3)]),(16,[(2,0,3),(0,5,2)]),(16,[(2,2,3),(1,5,0)]),(9,[(3,2,3)]),(16,[(2,0,2),(1,5,3)]),(18,[(1,0,1)]),(18,[(3,0,1)]),(16,[(0,0,3),(3,5,2)]),(16,[(1,0,2)]),(22,[(1,1,3)]),(6,[(1,0,1)]),(16,[(2,2,3),(0,3,4)]),(16,[(2,2,3),(3,5,4)]),(8,[(0,0,2)]),(9,[(1,2,3)]),(16,[(2,0,3)]),(9,[(1,0,2)]),(28,[(3,0,1)]),(22,[(2,1,3)]),(16,[(0,2,3)]),(9,[(2,0,2)]),(22,[(3,1,3)]),(17,[(2,0,1)]),(1,[(0,0,3)]),(11,[(1,0,1)]),(17,[(1,0,1)]),(11,[(3,1,2)]),(16,[(2,0,3),(1,5,2)]),(16,[(2,0,3),(3,5,2)]),(16,[(2,0,3),(1,0,2)]),(16,[(3,0,2),(1,5,3)]),(16,[(3,2,3)]),(16,[(0,0,2),(0,5,3)]),(16,[(2,0,3),(0,3,4)]),(16,[(2,0,3),(3,5,4)]),(17,[(3,0,1)]),(17,[(0,0,1)]),(28,[(3,0,2)]),(9,[(2,0,3)]),(16,[(2,0,3),(0,0,3)]),(16,[(0,3,4),(0,0,2)]),(16,[(0,0,2)]),(16,[(0,3,4),(1,0,2)]),(16,[(3,0,2),(0,3,4)]),(22,[(0,1,3)]),(1,[(0,0,2)]),(17,[(3,0,1),(3,5,2)]),(1,[(1,0,2)]),(16,[(3,0,2)]),(6,[(1,0,2)]),(7,[(1,1,3),(2,4,2)]),(16,[(1,0,2),(2,5,3)]),(7,[(2,1,3),(1,4,2)]),(12,[(1,0,2)]),(12,[(2,0,2)]),(0,[(3,1,2)]),(16,[(1,2,3)]),(16,[(1,0,3)]),(16,[(1,0,3),(2,0,2)]),(16,[(1,0,3),(0,5,2)]),(21,[(0,1,3),(2,5,2)]),(21,[(2,1,2),(3,5,3)]),(21,[(3,2,4),(3,2,3)]),(21,[(3,2,3)]),(16,[(1,2,3),(0,5,0)]),(21,[(2,1,3),(1,5,2)]),(21,[(1,2,3),(0,5,4)]),(4,[(1,1,3),(0,5,4)]),(4,[(1,1,3),(2,5,4)]),(21,[(3,2,3),(3,5,1)]),(4,[(2,1,3),(0,5,2)]),(21,[(3,2,3),(0,5,1)]),(4,[(2,1,3),(3,5,2)]),(21,[(3,2,3),(0,5,4)]),(21,[(3,2,3),(3,5,4)]),(21,[(3,2,3),(2,1,2)]),(4,[(2,1,3),(3,3,4)]),(4,[(2,1,3),(1,1,2)]),(4,[(2,1,2),(2,1,3)]),(21,[(3,2,3),(0,3,4)]),(21,[(2,3,4),(3,2,3)]),(4,[(2,1,3),(1,0,1)]),(4,[(3,0,1),(2,1,3)]),(21,[(3,2,3),(0,1,4)]),(21,[(3,2,4),(2,1,2)]),(16,[(0,0,3)]),(21,[(2,1,3),(2,1,2)]),(21,[(1,1,2),(0,5,4)]),(4,[(1,2,3),(0,5,4)]),(4,[(1,2,3),(2,5,4)]),(4,[(2,2,3),(0,5,1)]),(21,[(2,1,2),(0,5,3)]),(16,[(2,0,3),(2,5,2)]),(4,[(2,2,3),(3,5,1)]),(4,[(2,2,3),(3,3,4)]),(4,[(1,1,2),(2,2,3)]),(21,[(1,1,3),(2,1,2)]),(4,[(3,1,2),(2,2,3)]),(21,[(2,1,2),(0,3,4)]),(21,[(2,3,4),(2,1,2)]),(4,[(1,0,2),(2,2,3)]),(21,[(1,0,1),(2,1,2)]),(4,[(3,0,2),(2,2,3)]),(21,[(3,0,1),(2,1,2)]),(21,[(0,1,3),(3,2,4)]),(21,[(2,1,3),(3,2,4)]),(21,[(0,3,4)]),(16,[(0,3,4)]),(7,[(0,1,3)]),(4,[(0,1,2),(1,3,4)]),(7,[(1,1,3)]),(4,[(1,1,2),(1,3,4)]),(7,[(3,1,3)]),(4,[(2,1,2),(1,3,4)]),(7,[(2,1,3)]),(4,[(3,1,2),(1,3,4)]),(4,[(0,1,2),(3,3,4)]),(4,[(1,1,2),(3,3,4)]),(21,[(1,1,3),(3,2,4)]),(4,[(2,1,2),(3,3,4)]),(21,[(3,1,3),(3,2,4)]),(4,[(3,1,2),(3,3,4)]),(8,[(2,0,2)]),(1,[(3,2,3)]),(21,[(1,0,2),(0,5,4)]),(4,[(1,0,3),(0,5,4)]),(4,[(1,0,3),(2,5,4)]),(16,[(0,0,2),(1,5,3)]),(21,[(0,1,4),(3,5,3)]),(21,[(0,3,4),(3,5,1)]),(4,[(0,1,2),(1,1,2)]),(4,[(1,1,2),(2,5,3)]),(21,[(1,1,3),(2,5,2)]),(21,[(1,1,3),(0,5,4)]),(21,[(3,1,3),(1,5,2)]),(4,[(2,1,2),(1,5,3)]),(21,[(3,1,3),(1,5,0)]),(4,[(2,1,2),(1,5,0)]),(4,[(3,1,2),(1,5,3)]),(21,[(2,1,3),(3,5,4)]),(21,[(2,1,3),(1,5,0)]),(4,[(3,1,2),(1,5,0)]),(4,[(0,1,4),(3,5,2)]),(4,[(1,1,4),(2,5,3)]),(4,[(2,1,4),(3,5,2)]),(4,[(2,1,4),(1,5,0)]),(21,[(3,3,4),(1,5,2)]),(4,[(1,0,1),(2,5,3)]),(21,[(1,0,3),(2,5,2)]),(21,[(1,0,3),(0,5,4)]),(21,[(3,0,3),(1,5,2)]),(4,[(3,0,1),(1,5,3)]),(4,[(0,2,4),(3,5,1)]),(4,[(1,2,4),(2,5,3)]),(4,[(2,2,4),(3,5,1)]),(4,[(2,2,4),(1,5,0)]),(4,[(1,0,2),(2,5,3)]),(21,[(1,0,1),(2,5,2)]),(21,[(3,0,1),(1,5,2)]),(4,[(3,0,2),(1,5,3)]),(1,[(1,0,3)]),(21,[(0,2,3)]),(21,[(1,2,3)]),(4,[(1,1,3)]),(4,[(2,1,3)]),(21,[(2,1,2)]),(21,[(1,1,2)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(21,[(3,2,4)]),(4,[(1,3,4)]),(4,[(3,3,4)]),(21,[(1,0,2)]),(4,[(1,0,3)]),(21,[(0,1,3)]),(4,[(0,1,2)]),(21,[(2,1,3)]),(21,[(1,1,3)]),(4,[(1,1,2)]),(21,[(3,1,3)]),(4,[(2,1,2)]),(4,[(3,1,2)]),(4,[(0,1,4)]),(21,[(3,3,4)]),(4,[(1,1,4)]),(4,[(2,1,4)]),(21,[(2,3,4)]),(4,[(3,1,4)]),(21,[(1,0,3)]),(4,[(1,0,1)]),(21,[(3,0,3)]),(4,[(3,0,1)]),(21,[(0,1,4)]),(4,[(0,2,4)]),(4,[(1,2,4)]),(4,[(2,2,4)]),(21,[(3,1,4)]),(4,[(3,2,4)]),(21,[(1,0,1)]),(4,[(1,0,2)]),(21,[(3,0,1)]),(4,[(3,0,2)]),(4,[(1,0,4)]),(21,[(3,0,4)]),(4,[(3,0,4)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,3,7,8,9,11,12,13,15,18,22,24,25,28,32,33,34,35,36,37,38,40,43,44,45,47,49,50,52,56,57,58,60,62],[0,1,4,5,10,14,16,17,19,20,23,26,27,29,30,42,46,51,53,55,59,61,63])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,8,128,256,512,2048,4096,8192,32768,262144,4194304,16777216,33554432,268435456,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,1099511627776,8796093022208,17592186044416,35184372088832,140737488355328,562949953421312,1125899906842624,4503599627370496,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,4611686018427387904]
def s34_QM : List Nat := [1,2,16,32,1024,16384,65536,131072,524288,1048576,8388608,67108864,134217728,536870912,1073741824,4398046511104,70368744177664,2251799813685248,9007199254740992,36028797018963968,576460752303423488,2305843009213693952,9223372036854775808]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 299 299 8388607 34 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,288230410511454208,17592188141568,9007200328482944,549755879424]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,3]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[2,22,25,33,44,6,27,34,46,7,10,23,37,38,11,40],[43,26,4,36,45,82,39,81,48,13,80,32,67,30,116,0],[130,65,35,12,71,56,5,79,84,51,94,112,55,129,115,85],[103,68,17,109,119,138,100,29,53,66,135,88,64,97,154,1],[20,73,89,299,108,122,58,87,113,14,99,300,28,120,301,325],[155,163,302,303,304,8,323,377,90,316,324,379,314,315,320,322],[47,52,388,140,142,3,310,327,330,381,95,157,200,305,307,311],[331,335,49,380,384,118,139,150,308,18,317,328,329,348,366,369],[376,378,61,396,397,416,433,434,441,452,453,480,482,528,102,9],[312,21,319,321,326,339,344,371,387,391,415,432,437,448,461,462],[476,478,499,507,529,74,531,83,159,160,187,223,306,313,338,340],[345,361,362,365,374,382,412,417,435,438,451,468,473,475,481,495],[503,505,512,156,164,178,198,222,309,318,332,334,342,343,352,364],[370,372,373,383,392,402,413,414,421,422,439,440,447,450,454,469],[470,471,472,474,483,484,485,487,488,491,492,493,504,506,511,513],[514,515,519,520,521,524,547,556,93,105,729,166,180,199,42,333],[336,341,347,349,350,354,358,359,363,390,400]]
def s34_d_3 : List (List Nat) := [[w10,w8,w1,w201],[w50,w8,w1,w165],[w50,w8,w341,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 3 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w9,w44,w47,w2,w5],[w9,w4,w47,w26,w5],[w14,w65,w13,w2,w5],[w14,w7,w26,w13,w5],[w14,w44,w47,w2,w5],[w14,w4,w47,w26,w5],[w14,w202,w13,w2,w5],[w14,w203,w26,w13,w5],[w8,w0,w1,w3,w342],[w8,w0,w1,w3,w343],[w166,w8,w90,w0,w1],[w9,w65,w3,w2,w20],[w9,w7,w26,w3,w20],[w9,w202,w3,w2,w20],[w9,w203,w26,w3,w20],[w6,w44,w47,w2,w5],[w6,w4,w47,w26,w5],[w22,w10,w8,w1,w12],[w11,w10,w8,w1,w78],[w8,w0,w1,w3,w344],[w8,w0,w1,w3,w345],[w50,w10,w8,w1,w79],[w8,w0,w1,w165,w25],[w248,w10,w8,w1,w25],[w10,w4,w1,w2,w201],[w50,w4,w1,w2,w165],[w6,w8,w0,w1,w201],[w346,w50,w8,w0,w1],[w7,w117,w0,w2,w12],[w6,w65,w0,w2,w12],[w6,w7,w0,w26,w12],[w7,w137,w0,w2,w12],[w6,w202,w0,w2,w12],[w203,w6,w0,w26,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 3) (nx := s34_x_3) (decHints s34_P 12 [17302550427577830476,2252072557026480000,3]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 34 = s34_d_4.length := rfl
def s34_d_5_0 : List (List Nat) := [[w7,w27,w0,w1,w2,w20],[w7,w27,w0,w1,w2,w12],[w7,w27,w0,w1,w2,w28],[w249,w4,w1,w3,w2,w28],[w9,w10,w4,w1,w2,w12],[w9,w10,w34,w3,w2,w28],[w9,w32,w10,w34,w3,w2],[w9,w10,w204,w3,w2,w5],[w9,w118,w10,w3,w2,w5],[w10,w4,w90,w1,w2,w5],[w347,w4,w167,w0,w1,w2],[w14,w8,w0,w1,w2,w41],[w4,w119,w16,w0,w2,w5],[w14,w44,w16,w0,w2,w5],[w14,w4,w16,w0,w26,w5],[w168,w4,w16,w0,w2,w5],[w14,w118,w38,w0,w3,w5],[w9,w4,w47,w24,w2,w5],[w9,w4,w119,w13,w2,w5],[w14,w9,w44,w13,w2,w5],[w14,w9,w4,w26,w13,w5],[w14,w10,w44,w3,w2,w5],[w14,w10,w4,w26,w3,w5],[w10,w4,w205,w1,w2,w5],[w8,w47,w0,w1,w2,w5],[w14,w8,w17,w1,w13,w5],[w14,w8,w0,w1,w2,w12],[w14,w8,w0,w1,w3,w78],[w14,w8,w0,w1,w79,w25],[w14,w8,w138,w1,w3,w5],[w7,w119,w0,w3,w2,w5],[w14,w65,w0,w3,w2,w5],[w14,w7,w24,w13,w2,w5],[w14,w7,w0,w26,w3,w5],[w7,w168,w0,w3,w2,w5],[w7,w47,w0,w1,w2,w5],[w14,w7,w0,w1,w2,w12],[w14,w4,w47,w24,w2,w5],[w348,w4,w47,w0,w1,w2],[w14,w4,w119,w13,w2,w5],[w14,w44,w13,w2,w5],[w14,w4,w26,w13,w2,w5],[w14,w4,w26,w13,w5],[w52,w4,w167,w0,w1,w2],[w8,w16,w0,w1,w3,w349],[w96,w8,w0,w1,w3,w41],[w118,w16,w38,w0,w3,w5],[w18,w9,w44,w16,w2,w5],[w18,w9,w4,w16,w26,w5],[w8,w0,w1,w3,w169,w41],[w8,w16,w0,w1,w3,w78],[w8,w0,w1,w3,w350,w5],[w8,w16,w138,w1,w3,w5],[w65,w16,w0,w3,w2,w5],[w7,w16,w0,w26,w3,w5],[w44,w16,w0,w3,w2,w41],[w4,w16,w0,w26,w3,w41],[w52,w44,w16,w0,w3,w2],[w52,w4,w16,w0,w26,w3],[w52,w4,w47,w0,w1,w2],[w4,w107,w0,w1,w2,w20],[w9,w0,w75,w1,w3,w78],[w9,w45,w75,w1,w3,w5],[w9,w0,w75,w1,w3,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_0 : LevelN true s34_T 5 s34_d_5_0 := levelStep_fast (nl := 34) (nx := s34_x_4) (decHints s34_P 76 [13024545691436884720,9290928196185508871,11741020168304394736,11056885875478975932,2233795445207987999,6891058010928062216,1726109049969209844,142568120441369792,1147094695268832250,1215882842700952782,0]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_1 : List (List Nat) := [[w166,w9,w0,w75,w1,w5],[w9,w138,w75,w1,w3,w5],[w9,w8,w17,w1,w3,w20],[w8,w90,w0,w1,w3,w79],[w9,w65,w3,w13,w2,w5],[w9,w7,w26,w3,w13,w5],[w9,w7,w24,w3,w2,w20],[w18,w9,w65,w3,w2,w5],[w18,w9,w7,w26,w3,w5],[w9,w44,w3,w2,w20],[w9,w4,w26,w3,w2,w20],[w9,w4,w26,w3,w20],[w120,w4,w1,w3,w2,w351],[w352,w120,w4,w1,w3,w2],[w6,w4,w47,w24,w2,w5],[w14,w117,w4,w13,w2,w5],[w14,w6,w44,w13,w2,w5],[w14,w6,w4,w26,w13,w5],[w120,w4,w1,w3,w2,w28],[w32,w120,w4,w1,w3,w2],[w10,w8,w0,w1,w3,w250],[w251,w10,w4,w3,w2,w28],[w10,w4,w207,w3,w2,w28],[w251,w32,w10,w4,w3,w2],[w32,w10,w4,w207,w3,w2],[w11,w6,w10,w44,w2,w5],[w11,w6,w10,w4,w26,w5],[w6,w4,w47,w121,w2,w5],[w10,w4,w353,w1,w2,w5],[w11,w10,w4,w252,w2,w5],[w11,w253,w10,w4,w2,w5],[w50,w354,w10,w4,w1,w2],[w355,w4,w0,w1,w3,w5],[w8,w0,w1,w3,w139,w28],[w10,w44,w0,w3,w2,w28],[w10,w4,w140,w3,w2,w28],[w10,w4,w254,w3,w2,w28],[w168,w4,w0,w3,w2,w28],[w10,w4,w0,w26,w3,w28],[w4,w119,w0,w3,w2,w28],[w4,w0,w356,w3,w2,w28],[w357,w4,w0,w3,w2,w28],[w32,w10,w44,w0,w3,w2],[w32,w204,w4,w0,w3,w2],[w32,w10,w4,w140,w3,w2],[w32,w255,w4,w0,w3,w2],[w32,w10,w4,w254,w3,w2],[w168,w32,w4,w0,w3,w2],[w32,w10,w4,w0,w26,w3],[w32,w4,w119,w0,w3,w2],[w358,w10,w4,w0,w1,w2],[w32,w4,w47,w0,w1,w2],[w10,w8,w0,w1,w2,w12],[w22,w11,w10,w8,w1,w5],[w23,w10,w8,w0,w1,w5],[w10,w8,w0,w1,w57,w5],[w10,w8,w0,w1,w3,w78],[w10,w8,w0,w1,w3,w206],[w50,w10,w8,w1,w2,w5],[w10,w8,w0,w1,w79,w25],[w8,w0,w1,w3,w165,w5],[w248,w10,w8,w1,w3,w5],[w166,w10,w8,w0,w1,w5],[w10,w8,w0,w1,w359,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_1 : LevelN true s34_T 5 s34_d_5_1 := levelStep_fast (nl := 34) (nx := s34_x_4) (decHints s34_P 75 [12895810357566583792,2162923246682616895,2162923969392762749,3386745339056225855,11744194930532298497,17658371099858238028,3432575034643328786,18063575677431362762,10330729728035515237,9652110912864515070,4825711536729420815,1]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_2 : List (List Nat) := [[w7,w204,w0,w3,w2,w5],[w7,w255,w0,w3,w2,w5],[w7,w10,w0,w360,w3,w5],[w10,w65,w0,w3,w2,w5],[w7,w10,w0,w26,w3,w5],[w7,w10,w0,w1,w2,w12],[w50,w7,w10,w1,w2,w5],[w22,w10,w4,w1,w2,w12],[w11,w10,w4,w1,w2,w78],[w10,w4,w361,w1,w2,w5],[w50,w32,w10,w4,w1,w2],[w50,w362,w10,w4,w1,w2],[w50,w10,w4,w1,w79,w2],[w6,w8,w256,w0,w1,w5],[w6,w257,w0,w1,w13,w5],[w6,w7,w0,w1,w62,w12],[w6,w8,w0,w1,w258,w5],[w6,w8,w0,w1,w13,w250],[w6,w7,w46,w0,w1,w12],[w6,w0,w1,w3,w141,w78],[w122,w6,w8,w0,w1,w5],[w6,w8,w0,w1,w142,w5],[w6,w8,w0,w1,w13,w78],[w6,w91,w0,w1,w2,w12],[w6,w8,w0,w1,w83,w12],[w6,w8,w0,w72,w1,w12],[w6,w8,w17,w0,w1,w12],[w22,w6,w8,w0,w1,w12],[w11,w6,w8,w0,w1,w78],[w6,w8,w0,w1,w363,w5],[w364,w6,w8,w0,w1,w5],[w11,w6,w8,w138,w1,w5],[w50,w6,w8,w0,w1,w79],[w6,w7,w140,w13,w2,w5],[w6,w7,w34,w0,w2,w12],[w36,w6,w7,w0,w2,w12],[w6,w7,w207,w13,w2,w5],[w7,w117,w0,w13,w2,w5],[w6,w65,w0,w13,w2,w5],[w6,w7,w0,w26,w13,w5],[w7,w137,w0,w13,w2,w5],[w170,w6,w0,w1,w2,w12],[w6,w7,w0,w88,w2,w12],[w6,w7,w85,w0,w2,w12],[w6,w7,w0,w108,w2,w12],[w6,w7,w109,w0,w2,w12],[w6,w7,w0,w24,w2,w12],[w43,w6,w7,w0,w2,w12],[w6,w7,w0,w51,w2,w12],[w40,w6,w7,w0,w2,w12],[w11,w7,w117,w0,w2,w5],[w11,w6,w65,w0,w2,w5],[w11,w6,w7,w0,w26,w5],[w11,w7,w137,w0,w2,w5],[w6,w97,w0,w1,w2,w12],[w6,w143,w0,w1,w2,w12],[w6,w4,w0,w365,w2,w12],[w6,w366,w4,w0,w2,w12],[w6,w118,w4,w0,w2,w12],[w6,w4,w0,w367,w2,w12],[w6,w117,w4,w0,w2,w12],[w117,w4,w0,w2,w12],[w6,w44,w0,w2,w12],[w6,w4,w0,w26,w2,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_2 : LevelN true s34_T 5 s34_d_5_2 := levelStep_fast (nl := 34) (nx := s34_x_4) (decHints s34_P 48 [18095197357090071477,18141396440325229555,17586543299728908097,3418780909136195393,17562965229876217084,16775363060667726596,17924855120001965568,90161777747]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_3 : List (List Nat) := [[w6,w4,w0,w26,w12],[w6,w137,w4,w0,w2,w12],[w137,w4,w0,w2,w12],[w6,w4,w0,w368,w2,w12],[w6,w70,w0,w1,w2,w12],[w6,w4,w0,w252,w2,w12],[w6,w253,w4,w0,w2,w12],[w4,w369,w0,w1,w2,w5],[w4,w370,w0,w1,w2,w5],[w92,w4,w0,w1,w2,w12],[w60,w8,w0,w1,w3,w78],[w23,w8,w37,w0,w1,w5],[w8,w37,w0,w1,w57,w5],[w8,w37,w0,w1,w3,w78],[w23,w8,w4,w0,w1,w20],[w8,w21,w0,w1,w3,w78],[w8,w21,w45,w1,w3,w5],[w8,w21,w0,w1,w3,w206],[w166,w8,w21,w0,w1,w5],[w8,w21,w138,w1,w3,w5],[w123,w8,w0,w1,w3,w53],[w44,w15,w13,w2,w31,w5],[w4,w15,w26,w13,w31,w5],[w4,w15,w208,w13,w2,w5],[w4,w0,w259,w3,w2,w20],[w44,w0,w3,w2,w31,w20],[w4,w0,w26,w3,w31,w20],[w4,w0,w208,w3,w2,w20],[w209,w4,w0,w1,w2,w20],[w4,w0,w259,w3,w2,w12],[w44,w0,w3,w2,w31,w12],[w4,w0,w26,w3,w31,w12],[w4,w0,w208,w3,w2,w12],[w371,w4,w0,w1,w2,w5],[w260,w4,w54,w1,w2,w5],[w260,w4,w0,w1,w2,w5],[w124,w4,w0,w1,w2,w12],[w35,w23,w4,w0,w1,w20],[w125,w61,w4,w1,w2,w5],[w65,w4,w15,w13,w2,w5],[w7,w44,w15,w13,w2,w5],[w7,w4,w15,w26,w13,w5],[w60,w65,w0,w3,w2,w5],[w60,w7,w0,w26,w3,w5],[w65,w37,w0,w3,w2,w5],[w7,w37,w0,w26,w3,w5],[w210,w37,w0,w3,w2,w5],[w7,w4,w140,w3,w2,w20],[w65,w4,w0,w3,w2,w20],[w7,w44,w0,w3,w2,w20],[w7,w4,w0,w26,w3,w20],[w210,w4,w0,w3,w2,w20],[w7,w261,w0,w3,w2,w20],[w262,w7,w0,w3,w2,w20],[w65,w21,w0,w3,w2,w5],[w7,w21,w0,w26,w3,w5],[w65,w4,w0,w3,w2,w12],[w7,w44,w0,w3,w2,w12],[w7,w4,w0,w26,w3,w12],[w210,w4,w0,w3,w2,w12],[w7,w261,w0,w3,w2,w12],[w262,w7,w0,w3,w2,w12],[w60,w118,w211,w0,w3,w5],[w23,w4,w0,w372,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_3 : LevelN true s34_T 5 s34_d_5_3 := levelStep_fast (nl := 34) (nx := s34_x_4) (decHints s34_P 27 [10147446480774951392,2818975324745240799,5695123056975874393,85760]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_4 : List (List Nat) := [[w118,w97,w21,w0,w3,w5],[w23,w4,w0,w26,w3,w63],[w23,w44,w0,w3,w2,w63],[w373,w4,w0,w3,w2,w53],[w30,w4,w140,w3,w2,w53],[w374,w4,w0,w3,w2,w53],[w30,w44,w0,w3,w2,w53],[w30,w4,w0,w26,w3,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_4 : LevelN true s34_T 5 s34_d_5_4 := levelStep_fast (nl := 34) (nx := s34_x_4) (decHints s34_P 6 [16212272278507]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5 : List (List Nat) := ((s34_d_5_0 ++ s34_d_5_1) ++ (s34_d_5_2 ++ (s34_d_5_3 ++ s34_d_5_4)))
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := (LevelN_append (LevelN_append s34_l_5_0 s34_l_5_1) (LevelN_append s34_l_5_2 (LevelN_append s34_l_5_3 s34_l_5_4)))
def s34_x_5 := toC16 s34_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_n_5 : 264 = s34_d_5.length := by decide +kernel
def s34_d_6_0 : List (List Nat) := [[w7,w10,w0,w1,w3,w2,w5],[w7,w27,w15,w0,w1,w2,w5],[w7,w27,w0,w1,w13,w2,w5],[w18,w7,w27,w0,w1,w2,w5],[w11,w7,w27,w0,w1,w2,w5],[w7,w27,w0,w1,w2,w5,w25],[w29,w7,w27,w0,w1,w2,w5],[w27,w4,w0,w1,w2,w20],[w27,w4,w0,w1,w2,w12],[w14,w7,w27,w0,w1,w2,w5],[w27,w10,w4,w0,w1,w2,w28],[w27,w4,w0,w1,w2,w28],[w27,w32,w10,w4,w0,w1,w2],[w7,w27,w10,w0,w1,w2,w5],[w7,w27,w0,w1,w2,w5,w263],[w264,w7,w27,w0,w1,w2,w5],[w7,w27,w0,w1,w2,w5,w66],[w67,w7,w27,w0,w1,w2,w5],[w27,w375,w4,w0,w1,w2,w5],[w27,w376,w4,w0,w1,w2,w5],[w93,w4,w15,w1,w13,w2,w5],[w93,w37,w0,w1,w3,w2,w5],[w93,w4,w0,w1,w3,w2,w20],[w93,w4,w0,w1,w3,w2,w12],[w7,w33,w15,w1,w13,w2,w5],[w7,w171,w0,w1,w3,w2,w5],[w7,w33,w0,w1,w3,w2,w20],[w7,w144,w0,w1,w3,w2,w5],[w7,w33,w0,w1,w3,w2,w12],[w7,w265,w0,w1,w3,w2,w5],[w377,w4,w0,w1,w3,w2],[w14,w4,w144,w0,w1,w2,w5],[w378,w4,w144,w0,w1,w3,w2],[w9,w0,w68,w1,w3,w71,w5],[w9,w0,w68,w75,w1,w3,w5],[w249,w10,w4,w1,w3,w2,w5],[w10,w4,w39,w1,w3,w2,w28],[w32,w10,w4,w39,w1,w3,w2],[w212,w4,w0,w68,w1,w3,w379],[w10,w4,w16,w0,w1,w2,w5],[w9,w10,w4,w1,w13,w2,w5],[w11,w9,w10,w4,w1,w2,w5],[w9,w10,w4,w1,w3,w2,w28],[w9,w32,w10,w4,w1,w3,w2],[w9,w10,w34,w3,w2,w5],[w9,w10,w4,w1,w2,w5,w25],[w29,w9,w10,w4,w1,w2,w5],[w4,w167,w0,w1,w2,w5],[w14,w8,w0,w1,w74,w2,w5],[w14,w8,w16,w0,w1,w2,w5],[w14,w4,w0,w1,w2,w41],[w14,w4,w16,w0,w24,w2,w5],[w43,w14,w4,w16,w0,w2,w5],[w14,w4,w16,w0,w51,w2,w5],[w40,w14,w4,w16,w0,w2,w5],[w4,w380,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w381,w2,w5],[w14,w34,w38,w0,w3,w2,w5],[w9,w0,w213,w1,w3,w2,w5],[w9,w4,w47,w0,w1,w2,w5],[w14,w9,w4,w24,w13,w2,w5],[w14,w171,w4,w0,w1,w2,w5],[w14,w9,w4,w0,w1,w2,w12],[w14,w4,w90,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_0 : LevelN true s34_T 6 s34_d_6_0 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 199 [2252072557592328978,580820363214209264,142075250415635200,17389026072795852800,14060094538786884625,17369810226459570404,13995845293043741243,9290961218590933170,3462329821103660800,2236232425947165888,17306214864213799415,2460075598866575489,10519194875128905739,5480105917284287039,12893999250848334000,14174150485231066955,2237809889645629940,5477889267255788737,6578733539185062527,17544717014528274719,4543603159109610274,15586577952530943,5463976511159148294]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_1 : List (List Nat) := [[w14,w172,w4,w0,w1,w2,w5],[w14,w10,w4,w24,w3,w2,w5],[w43,w14,w10,w4,w3,w2,w5],[w14,w10,w4,w1,w13,w2,w5],[w14,w10,w4,w121,w3,w2,w5],[w14,w145,w10,w4,w3,w2,w5],[w14,w10,w4,w1,w3,w2,w28],[w14,w32,w10,w4,w1,w3,w2],[w14,w10,w8,w1,w3,w2,w5],[w14,w10,w4,w51,w3,w2,w5],[w40,w14,w10,w4,w3,w2,w5],[w14,w10,w4,w1,w2,w5,w25],[w14,w0,w213,w1,w3,w2,w5],[w14,w8,w0,w1,w13,w2,w5],[w11,w14,w8,w0,w1,w2,w5],[w14,w8,w17,w0,w1,w3,w5],[w22,w14,w8,w0,w1,w3,w5],[w14,w8,w0,w1,w2,w5,w25],[w29,w14,w8,w0,w1,w2,w5],[w14,w8,w0,w1,w3,w79,w5],[w126,w14,w8,w0,w1,w3,w5],[w7,w16,w0,w1,w3,w2,w5],[w14,w7,w0,w24,w3,w2,w5],[w43,w14,w7,w0,w3,w2,w5],[w14,w7,w0,w1,w13,w2,w5],[w11,w14,w7,w0,w1,w2,w5],[w14,w7,w0,w51,w3,w2,w5],[w40,w14,w7,w0,w3,w2,w5],[w14,w7,w0,w1,w2,w5,w25],[w29,w14,w7,w0,w1,w2,w5],[w14,w4,w47,w0,w1,w2,w5],[w4,w47,w0,w1,w2,w5],[w14,w4,w24,w13,w2,w5],[w14,w4,w17,w1,w13,w2,w5],[w14,w4,w0,w1,w2,w12],[w14,w4,w205,w0,w1,w2,w5],[w4,w382,w0,w1,w3,w2,w5],[w7,w0,w1,w3,w74,w71,w5],[w4,w0,w1,w266,w74,w2,w5],[w4,w0,w1,w3,w383,w2,w5],[w146,w4,w0,w1,w74,w2,w5],[w37,w38,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w71,w173],[w4,w38,w0,w1,w3,w2,w173],[w9,w8,w0,w1,w3,w2,w173],[w4,w16,w167,w0,w1,w2,w5],[w127,w52,w4,w16,w0,w1,w2],[w9,w384,w0,w1,w3,w2,w5],[w69,w34,w16,w0,w3,w2,w5],[w69,w8,w16,w0,w1,w3,w5],[w69,w4,w0,w1,w3,w2,w41],[w4,w0,w1,w3,w2,w71,w41],[w70,w16,w0,w1,w3,w2,w5],[w96,w8,w16,w0,w1,w3,w5],[w96,w4,w0,w1,w3,w2,w41],[w34,w16,w38,w0,w3,w2,w5],[w7,w16,w38,w0,w1,w3,w5],[w4,w38,w0,w1,w3,w2,w41],[w9,w8,w0,w1,w3,w2,w41],[w7,w16,w0,w164,w3,w2,w5],[w7,w131,w16,w0,w3,w2,w5],[w9,w7,w0,w1,w3,w2,w41],[w4,w16,w0,w164,w3,w2,w41],[w4,w131,w16,w0,w3,w2,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_1 : LevelN true s34_T 6 s34_d_6_1 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 156 [13094320589130106294,3419836509236279216,12821795705713963450,14924854681563952223,5747432888277636603,10327876751233883072,7201911047053724927,5476570791997426100,16090246542850196943,14916906028942491985,4559314125117333253,17434771165518528261,2236881687242866699,12983608348313150452,11492061105241463668,7255521831390943729,13111438091404833439,13113126740812256639,987641478436343722]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_2 : List (List Nat) := [[w9,w34,w16,w0,w3,w2,w41],[w52,w4,w16,w0,w164,w3,w2],[w52,w4,w131,w16,w0,w3,w2],[w9,w52,w34,w16,w0,w3,w2],[w18,w9,w4,w16,w24,w2,w5],[w385,w4,w16,w0,w1,w2,w5],[w52,w4,w16,w0,w1,w56,w2],[w8,w16,w0,w1,w3,w169,w5],[w214,w8,w16,w0,w1,w3,w5],[w8,w16,w0,w1,w3,w2,w41],[w52,w8,w16,w0,w1,w3,w2],[w8,w16,w15,w0,w1,w2,w5],[w18,w8,w16,w0,w1,w2,w5],[w8,w16,w17,w0,w1,w3,w5],[w22,w8,w16,w0,w1,w3,w5],[w8,w16,w0,w1,w3,w79,w5],[w126,w8,w16,w0,w1,w3,w5],[w7,w34,w16,w0,w3,w2,w5],[w36,w7,w16,w0,w3,w2,w5],[w7,w16,w0,w108,w3,w2,w5],[w7,w109,w16,w0,w3,w2,w5],[w7,w16,w0,w1,w3,w2,w41],[w52,w7,w16,w0,w1,w3,w2],[w7,w16,w0,w24,w3,w2,w5],[w43,w7,w16,w0,w3,w2,w5],[w7,w16,w15,w0,w1,w2,w5],[w18,w7,w16,w0,w1,w2,w5],[w7,w16,w0,w51,w3,w2,w5],[w40,w7,w16,w0,w3,w2,w5],[w143,w16,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w169,w41],[w214,w4,w0,w1,w3,w2,w41],[w34,w4,w16,w0,w3,w2,w41],[w36,w4,w16,w0,w3,w2,w41],[w4,w16,w0,w24,w3,w2,w41],[w43,w4,w16,w0,w3,w2,w41],[w4,w16,w0,w51,w3,w2,w41],[w40,w4,w16,w0,w3,w2,w41],[w52,w34,w4,w16,w0,w3,w2],[w36,w52,w4,w16,w0,w3,w2],[w52,w4,w16,w0,w24,w3,w2],[w43,w52,w4,w16,w0,w3,w2],[w18,w52,w4,w16,w0,w1,w2],[w52,w4,w16,w0,w51,w3,w2],[w40,w52,w4,w16,w0,w3,w2],[w4,w16,w47,w0,w1,w2,w5],[w4,w386,w0,w1,w3,w2,w5],[w4,w107,w0,w1,w3,w71,w5],[w9,w34,w107,w0,w3,w2,w5],[w9,w8,w107,w0,w1,w3,w5],[w4,w387,w0,w1,w3,w5],[w18,w4,w107,w0,w1,w2,w5],[w4,w388,w0,w1,w3,w2,w5],[w69,w4,w0,w1,w3,w2,w20],[w389,w4,w0,w1,w3,w2,w5],[w69,w4,w0,w1,w3,w2,w12],[w9,w390,w0,w1,w3,w5],[w4,w38,w0,w1,w215,w3,w5],[w9,w8,w0,w1,w215,w3,w5],[w146,w9,w34,w0,w3,w2,w5],[w9,w4,w38,w45,w1,w3,w5],[w146,w4,w0,w1,w13,w2,w5],[w4,w391,w0,w1,w3,w2,w5],[w4,w38,w0,w1,w3,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_2 : LevelN true s34_T 6 s34_d_6_2 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 101 [11897945202543247180,2664775440320462074,5899641419253881631,716461426731859199,12763160991152890447,3899551805365791997,16117733391810222924,17298571660973744688,13615730390931756573,12759238890690871735,17510190752579131576,13086146985966177228,555550443568439474,11]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_3 : List (List Nat) := [[w4,w38,w0,w1,w3,w2,w12],[w4,w38,w0,w1,w57,w3,w5],[w4,w38,w45,w0,w1,w3,w5],[w9,w392,w0,w1,w3,w2,w5],[w9,w6,w4,w0,w1,w2,w12],[w6,w4,w90,w0,w1,w2,w5],[w172,w6,w4,w0,w1,w2,w5],[w9,w17,w0,w75,w1,w3,w5],[w22,w9,w0,w75,w1,w3,w5],[w9,w0,w75,w1,w19,w3,w5],[w42,w9,w0,w75,w1,w3,w5],[w9,w0,w75,w1,w3,w79,w5],[w126,w9,w0,w75,w1,w3,w5],[w9,w8,w17,w1,w3,w13,w5],[w9,w147,w0,w1,w3,w2,w5],[w9,w8,w0,w1,w3,w2,w20],[w18,w9,w8,w17,w1,w3,w5],[w9,w8,w0,w1,w3,w2,w12],[w23,w9,w8,w0,w1,w3,w5],[w9,w8,w0,w1,w57,w3,w5],[w9,w267,w0,w1,w3,w2,w5],[w30,w9,w8,w0,w1,w3,w5],[w9,w8,w45,w0,w1,w3,w5],[w9,w8,w45,w1,w3,w5],[w268,w8,w0,w1,w3,w2,w5],[w8,w90,w0,w1,w3,w2,w5],[w9,w269,w0,w1,w3,w2,w5],[w9,w7,w24,w3,w13,w2,w5],[w9,w7,w0,w1,w3,w2,w20],[w18,w9,w7,w24,w3,w2,w5],[w9,w7,w0,w1,w3,w2,w12],[w7,w90,w0,w1,w3,w2,w5],[w9,w4,w24,w3,w2,w20],[w9,w4,w17,w1,w3,w2,w20],[w393,w9,w4,w0,w1,w2,w5],[w9,w34,w0,w3,w216,w2,w5],[w9,w45,w174,w1,w3,w2,w5],[w98,w7,w15,w1,w3,w2,w5],[w11,w98,w7,w1,w3,w2,w5],[w175,w21,w0,w1,w3,w2,w5],[w11,w6,w7,w0,w1,w2,w5],[w23,w4,w0,w176,w1,w56,w2],[w120,w4,w1,w3,w2,w5],[w14,w8,w58,w1,w3,w2,w5],[w4,w394,w0,w1,w3,w2,w5],[w4,w0,w395,w1,w3,w2,w5],[w6,w0,w213,w1,w3,w2,w5],[w6,w4,w47,w0,w1,w2,w5],[w14,w6,w4,w24,w13,w2,w5],[w6,w4,w205,w0,w1,w2,w5],[w396,w4,w0,w1,w3,w2,w5],[w7,w0,w58,w1,w3,w62,w5],[w4,w177,w58,w1,w3,w2,w5],[w4,w0,w397,w1,w3,w2,w5],[w178,w4,w58,w1,w3,w2,w5],[w11,w6,w8,w58,w1,w2,w5],[w11,w6,w7,w58,w1,w2,w5],[w46,w21,w0,w1,w3,w2,w5],[w10,w120,w4,w1,w3,w2,w5],[w99,w10,w4,w1,w3,w2,w28],[w99,w32,w10,w4,w1,w3,w2],[w6,w398,w0,w1,w3,w2,w5],[w86,w10,w8,w0,w1,w3,w5],[w11,w10,w4,w1,w2,w62,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_3 : LevelN true s34_T 6 s34_d_6_3 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 162 [585187258303996080,6465024875788320539,11862442899063340843,5874943785696366367,3155843309476186239,6232799059313570015,17030842871743617860,16138119253892222956,17698940867918692465,9007207844682133701,8786598731769211376,792836390047975807,3214331013170432,792827413392383819,84187087191178075,17748417983977316363,1978689604734697218,18315940673096103865,1820811210663]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_4 : List (List Nat) := [[w10,w4,w177,w1,w3,w2,w5],[w10,w128,w0,w1,w3,w2,w5],[w100,w10,w8,w0,w1,w3,w5],[w7,w10,w46,w0,w1,w3,w5],[w178,w10,w4,w1,w3,w2,w5],[w6,w27,w4,w0,w1,w2,w28],[w6,w27,w32,w4,w0,w1,w2],[w10,w4,w0,w88,w3,w2,w28],[w10,w85,w4,w0,w3,w2,w28],[w11,w6,w10,w4,w1,w2,w28],[w32,w10,w4,w0,w88,w3,w2],[w32,w10,w85,w4,w0,w3,w2],[w11,w6,w32,w10,w4,w1,w2],[w11,w6,w10,w8,w1,w2,w5],[w7,w10,w0,w88,w3,w2,w5],[w7,w10,w85,w0,w3,w2,w5],[w11,w6,w7,w10,w1,w2,w5],[w6,w10,w4,w0,w1,w2,w12],[w11,w6,w10,w4,w24,w2,w5],[w43,w11,w6,w10,w4,w2,w5],[w6,w10,w4,w47,w1,w2,w5],[w11,w10,w4,w399,w1,w2,w5],[w11,w6,w10,w4,w121,w2,w5],[w11,w6,w145,w10,w4,w2,w5],[w11,w6,w10,w34,w4,w2,w5],[w36,w11,w6,w10,w4,w2,w5],[w11,w6,w10,w4,w51,w2,w5],[w40,w11,w6,w10,w4,w2,w5],[w6,w270,w4,w0,w1,w2,w5],[w50,w6,w10,w4,w1,w2,w5],[w32,w10,w4,w0,w1,w13,w2],[w10,w8,w0,w1,w13,w2,w5],[w7,w10,w0,w1,w13,w2,w5],[w217,w4,w0,w1,w3,w139,w5],[w217,w4,w0,w1,w3,w2,w28],[w4,w0,w1,w3,w2,w139,w28],[w10,w8,w0,w1,w3,w139,w5],[w400,w10,w0,w1,w3,w2,w5],[w218,w179,w4,w0,w1,w3,w5],[w218,w4,w0,w1,w3,w2,w28],[w179,w4,w0,w1,w3,w2,w28],[w179,w10,w8,w0,w1,w3,w5],[w10,w4,w0,w121,w3,w2,w28],[w145,w10,w4,w0,w3,w2,w28],[w10,w34,w4,w0,w3,w2,w28],[w36,w10,w4,w0,w3,w2,w28],[w10,w8,w0,w1,w3,w2,w28],[w7,w10,w0,w1,w3,w2,w28],[w10,w4,w0,w24,w3,w2,w28],[w43,w10,w4,w0,w3,w2,w28],[w10,w4,w0,w51,w3,w2,w28],[w40,w10,w4,w0,w3,w2,w28],[w32,w10,w4,w0,w121,w3,w2],[w145,w32,w10,w4,w0,w3,w2],[w32,w10,w34,w4,w0,w3,w2],[w36,w32,w10,w4,w0,w3,w2],[w32,w10,w8,w0,w1,w3,w2],[w7,w32,w10,w0,w1,w3,w2],[w32,w10,w4,w0,w24,w3,w2],[w43,w32,w10,w4,w0,w3,w2],[w32,w10,w4,w15,w1,w3,w2],[w11,w32,w10,w4,w0,w1,w2],[w11,w32,w10,w4,w1,w3,w2],[w32,w10,w4,w0,w51,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_4 : LevelN true s34_T 6 s34_d_6_4 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 171 [1215717496014823259,16097541553397636035,17960332301435907856,14199594667212065360,2890737426728091312,15420062202790612474,49552012688958140,2159246571221251318,17658593241218216024,52215668051807090,3230954629219691725,9581546101664128498,17777992469379878058,17369441171428643597,13024631467438897826,18339185290606432509,15976483952016428945,13028860545776714999,15802192047535789309,14164348436033540575,2159018465788891632,7574486061535652697,2591700499249389531,7348354096114995679,17753094202335491087,1007319757782735133,16361008766723759089,266203]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_5 : List (List Nat) := [[w40,w32,w10,w4,w0,w3,w2],[w10,w8,w15,w1,w3,w2,w5],[w11,w10,w8,w0,w1,w2,w5],[w11,w10,w8,w1,w3,w2,w5],[w10,w8,w17,w0,w1,w3,w5],[w22,w10,w8,w0,w1,w3,w5],[w10,w8,w0,w1,w19,w3,w5],[w42,w10,w8,w0,w1,w3,w5],[w10,w8,w0,w1,w2,w5,w25],[w29,w10,w8,w0,w1,w2,w5],[w10,w8,w0,w1,w3,w79,w5],[w126,w10,w8,w0,w1,w3,w5],[w7,w10,w34,w0,w3,w2,w5],[w36,w7,w10,w0,w3,w2,w5],[w7,w10,w0,w108,w3,w2,w5],[w7,w10,w109,w0,w3,w2,w5],[w7,w10,w0,w121,w3,w2,w5],[w7,w145,w10,w0,w3,w2,w5],[w7,w10,w0,w24,w3,w2,w5],[w43,w7,w10,w0,w3,w2,w5],[w7,w10,w15,w1,w3,w2,w5],[w11,w7,w10,w0,w1,w2,w5],[w11,w7,w10,w1,w3,w2,w5],[w7,w10,w0,w51,w3,w2,w5],[w40,w7,w10,w0,w3,w2,w5],[w7,w10,w0,w1,w2,w5,w25],[w29,w7,w10,w0,w1,w2,w5],[w10,w4,w47,w0,w1,w2,w5],[w10,w4,w0,w1,w2,w12],[w22,w11,w10,w4,w1,w2,w5],[w10,w4,w47,w1,w3,w2,w5],[w23,w10,w4,w0,w1,w2,w5],[w10,w70,w0,w1,w3,w2,w5],[w10,w4,w0,w1,w57,w2,w5],[w401,w4,w0,w1,w3,w2,w5],[w270,w10,w4,w0,w1,w2,w5],[w50,w10,w4,w1,w2,w5],[w10,w402,w4,w0,w1,w2,w5],[w148,w4,w0,w1,w3,w62,w5],[w6,w148,w8,w0,w1,w3,w5],[w4,w403,w0,w1,w3,w5],[w86,w6,w8,w0,w1,w13,w5],[w6,w4,w256,w0,w1,w2,w5],[w6,w4,w404,w0,w1,w2,w5],[w148,w4,w0,w1,w3,w2,w405],[w6,w257,w0,w1,w3,w5],[w6,w7,w0,w1,w13,w62,w5],[w11,w6,w7,w0,w1,w62,w5],[w6,w4,w177,w1,w13,w2,w5],[w6,w4,w0,w1,w2,w62,w12],[w4,w46,w219,w0,w1,w3,w5],[w6,w8,w219,w0,w1,w3,w5],[w100,w6,w8,w0,w1,w13,w5],[w6,w4,w0,w1,w258,w2,w5],[w6,w7,w46,w0,w1,w13,w5],[w11,w6,w7,w46,w0,w1,w5],[w6,w4,w46,w0,w1,w2,w12],[w4,w406,w0,w1,w3,w2,w5],[w4,w46,w45,w0,w1,w3,w5],[w11,w6,w0,w1,w141,w2,w5],[w6,w17,w0,w1,w3,w141,w5],[w22,w6,w0,w1,w3,w141,w5],[w6,w8,w17,w0,w1,w13,w5],[w22,w6,w8,w0,w1,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_5 : LevelN true s34_T 6 s34_d_6_5 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 190 [6895560852674392287,17483501278276134143,13927977721288276509,8799455234236563707,2161340355461030367,3216096987411599786,11664091733171044946,11466534061924830462,13039063491029960432,12703359516481470475,6848576587778960384,792682758768953087,12731857550154657968,12871814523485483716,17351573320794600887,103349697948699421,796714014082965259,2001503875080834975,15423404509124856593,11192871525830757486,2160970723307082997,12731783669771910315,12817168801998027794,17734290354334277116,13562264503226260253,1945308658727435307,471724655]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_6 : List (List Nat) := [[w6,w91,w0,w1,w3,w2,w5],[w11,w6,w91,w0,w1,w2,w5],[w11,w6,w8,w0,w1,w83,w5],[w11,w6,w8,w0,w72,w1,w5],[w11,w6,w8,w0,w1,w2,w12],[w6,w8,w0,w1,w2,w12],[w11,w6,w8,w0,w76,w1,w2],[w11,w6,w8,w17,w0,w1,w5],[w22,w11,w6,w8,w0,w1,w5],[w11,w6,w8,w0,w1,w79,w5],[w126,w11,w6,w8,w0,w1,w5],[w23,w6,w8,w0,w1,w5],[w6,w8,w0,w1,w57,w5],[w30,w6,w8,w0,w1,w3,w5],[w6,w8,w45,w0,w1,w3,w5],[w50,w6,w8,w0,w1,w2,w5],[w6,w8,w0,w110,w1,w2,w5],[w6,w4,w0,w1,w2,w31,w12],[w6,w7,w34,w0,w13,w2,w5],[w36,w6,w7,w0,w13,w2,w5],[w6,w7,w4,w0,w1,w2,w12],[w11,w6,w7,w34,w0,w2,w5],[w36,w11,w6,w7,w0,w2,w5],[w6,w7,w0,w88,w13,w2,w5],[w6,w7,w85,w0,w13,w2,w5],[w6,w7,w220,w0,w1,w2,w5],[w6,w7,w0,w108,w13,w2,w5],[w6,w7,w109,w0,w13,w2,w5],[w6,w7,w0,w24,w13,w2,w5],[w43,w6,w7,w0,w13,w2,w5],[w6,w7,w0,w51,w13,w2,w5],[w40,w6,w7,w0,w13,w2,w5],[w11,w6,w180,w0,w1,w2,w5],[w11,w170,w6,w0,w1,w2,w5],[w11,w6,w7,w0,w1,w2,w12],[w6,w7,w0,w1,w2,w12],[w11,w6,w7,w0,w76,w1,w2],[w11,w6,w7,w0,w88,w2,w5],[w11,w6,w7,w85,w0,w2,w5],[w11,w6,w7,w0,w108,w2,w5],[w11,w6,w7,w109,w0,w2,w5],[w11,w6,w7,w0,w24,w2,w5],[w43,w11,w6,w7,w0,w2,w5],[w11,w6,w7,w0,w51,w2,w5],[w40,w11,w6,w7,w0,w2,w5],[w6,w7,w271,w0,w1,w2,w5],[w50,w6,w7,w0,w1,w2,w5],[w6,w7,w0,w110,w1,w2,w5],[w6,w407,w4,w220,w0,w1,w2],[w122,w6,w4,w0,w1,w2,w5],[w6,w70,w0,w1,w13,w2,w5],[w6,w4,w0,w1,w142,w2,w5],[w6,w4,w21,w0,w1,w2,w12],[w6,w21,w0,w1,w2,w12],[w11,w6,w97,w0,w1,w2,w5],[w11,w6,w221,w0,w1,w2,w5],[w6,w4,w0,w1,w2,w83,w12],[w11,w6,w143,w0,w1,w2,w5],[w6,w4,w0,w72,w1,w2,w12],[w6,w4,w0,w88,w2,w12],[w6,w85,w4,w0,w2,w12],[w6,w34,w4,w0,w2,w12],[w36,w6,w4,w0,w2,w12],[w6,w4,w0,w24,w2,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_6 : LevelN true s34_T 6 s34_d_6_6 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 267 [4753776245915734703,4753768064816247471,1048420331273912159,17925364408545841068,17469201013358337248,5709140993026142196,11249424253956775706,13960294337122845151,14248290469876058107,6464165498092920315,16130189364773504709,14708181385836284865,2553304337886933003,16092476016837915759,2158017927660302545,7352397142158249789,12817063071474710079,2057154329732390394,12442415470308159887,12620686102868182031,8060631831389122342,10315687500076359158,7400815807651213090,792827074274329007,10320263184836243558,14951731894290153472,17334097632968054264,1083960138277060836,815416212849707774,1083871074882674699,805582139450652875,8037800194902519808,5832362598670749187,12627535282330864384,17296604191934754572,16932094096946860000,331520]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_7 : List (List Nat) := [[w43,w6,w4,w0,w2,w12],[w6,w4,w17,w0,w1,w2,w12],[w22,w6,w4,w0,w1,w2,w12],[w6,w4,w0,w51,w2,w12],[w40,w6,w4,w0,w2,w12],[w11,w6,w70,w0,w1,w2,w5],[w4,w0,w181,w1,w2,w5,w25],[w29,w4,w0,w181,w1,w2,w5],[w272,w4,w0,w1,w2,w5,w25],[w273,w6,w4,w0,w1,w2,w5],[w6,w4,w274,w0,w1,w2,w5],[w149,w4,w0,w1,w275,w2,w5],[w149,w4,w0,w1,w13,w2,w5],[w149,w4,w0,w1,w2,w5,w25],[w48,w37,w0,w1,w3,w2,w5],[w48,w4,w0,w1,w3,w2,w408],[w276,w4,w182,w0,w1,w2,w5],[w48,w4,w0,w1,w3,w2,w409],[w18,w4,w182,w0,w1,w2,w5],[w48,w4,w0,w1,w3,w2,w20],[w48,w4,w0,w1,w3,w2,w12],[w410,w4,w0,w1,w3,w2,w5],[w4,w411,w0,w1,w3,w2,w5],[w48,w84,w0,w1,w3,w2,w5],[w48,w4,w183,w1,w3,w2,w5],[w50,w48,w4,w1,w3,w2,w5],[w412,w4,w0,w1,w3,w2,w5],[w413,w4,w0,w1,w3,w2,w5],[w92,w4,w0,w1,w13,w2,w5],[w92,w4,w0,w1,w3,w2,w414],[w415,w92,w4,w0,w1,w3,w2],[w11,w92,w4,w0,w1,w2,w5],[w92,w4,w0,w1,w2,w5,w25],[w29,w92,w4,w0,w1,w2,w5],[w87,w4,w0,w1,w2,w12],[w50,w87,w4,w0,w1,w2,w5],[w87,w4,w0,w110,w1,w2,w5],[w8,w4,w15,w0,w1,w2,w12],[w30,w8,w4,w15,w1,w3,w5],[w23,w8,w4,w15,w0,w1,w5],[w8,w4,w15,w45,w1,w3,w5],[w8,w4,w15,w0,w1,w57,w5],[w125,w8,w4,w0,w1,w2,w5],[w8,w4,w15,w17,w1,w13,w5],[w60,w8,w17,w0,w1,w3,w5],[w22,w60,w8,w0,w1,w3,w5],[w122,w8,w4,w0,w1,w3,w5],[w8,w4,w0,w1,w3,w142,w5],[w11,w4,w147,w0,w1,w2,w5],[w4,w147,w17,w0,w1,w3,w5],[w22,w4,w147,w0,w1,w3,w5],[w11,w8,w37,w0,w1,w2,w5],[w8,w37,w17,w0,w1,w3,w5],[w22,w8,w37,w0,w1,w3,w5],[w8,w4,w17,w0,w1,w3,w20],[w22,w8,w4,w0,w1,w3,w20],[w18,w23,w8,w4,w0,w1,w5],[w18,w8,w4,w0,w1,w57,w5],[w4,w91,w0,w1,w3,w2,w12],[w4,w91,w0,w76,w1,w3,w2],[w4,w91,w0,w1,w19,w3,w5],[w42,w4,w91,w0,w1,w3,w5],[w8,w21,w0,w1,w3,w83,w5],[w8,w21,w0,w72,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_7 : LevelN true s34_T 6 s34_d_6_7 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 178 [17293976500743174896,10013966942243712541,6920779497277013839,17428699676315809615,50349012431716352,16180319703629953807,18306863152162205873,2161409882346549590,53432277081022255,17747455529638035007,12685483395542118368,8194217839100301156,6591892420797219039,7772064455606275107,5433060148171896687,16210927605891002847,12949733224494369932,66358008970496772,578134067282833419,2157727324356673967,7563935212614553455,12635119850492915819,16207943437058]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_8 : List (List Nat) := [[w8,w21,w0,w1,w3,w2,w12],[w8,w21,w0,w76,w1,w3,w2],[w416,w21,w0,w1,w3,w2,w5],[w8,w21,w17,w0,w1,w3,w5],[w22,w8,w21,w0,w1,w3,w5],[w8,w21,w0,w1,w19,w3,w5],[w42,w8,w21,w0,w1,w3,w5],[w8,w21,w0,w1,w3,w79,w5],[w126,w8,w21,w0,w1,w3,w5],[w8,w4,w0,w1,w3,w83,w12],[w8,w4,w0,w72,w1,w3,w12],[w8,w4,w17,w0,w1,w3,w12],[w22,w8,w4,w0,w1,w3,w12],[w30,w11,w8,w4,w1,w3,w5],[w11,w8,w4,w45,w1,w3,w5],[w23,w8,w4,w0,w1,w3,w63],[w8,w0,w1,w57,w3,w222,w5],[w123,w30,w8,w0,w1,w3,w5],[w30,w8,w4,w0,w1,w3,w53],[w8,w45,w0,w174,w1,w3,w5],[w417,w4,w0,w1,w3,w2,w5],[w150,w8,w0,w1,w3,w2,w5],[w4,w418,w0,w1,w3,w2,w5],[w8,w277,w0,w1,w3,w2,w5],[w419,w4,w0,w1,w3,w2,w5],[w420,w4,w0,w1,w3,w2,w5],[w278,w8,w0,w1,w3,w2,w5],[w4,w15,w0,w1,w2,w31,w12],[w125,w4,w0,w1,w2,w31,w5],[w4,w15,w24,w13,w2,w31,w5],[w4,w15,w101,w1,w13,w2,w5],[w36,w4,w0,w3,w2,w31,w20],[w4,w0,w24,w3,w2,w31,w20],[w4,w101,w0,w1,w3,w2,w20],[w18,w209,w4,w0,w1,w2,w5],[w4,w0,w279,w1,w3,w2,w12],[w36,w4,w0,w3,w2,w31,w12],[w4,w0,w24,w3,w2,w31,w12],[w4,w101,w0,w1,w3,w2,w12],[w280,w4,w0,w1,w3,w2,w421],[w4,w151,w0,w1,w281,w2,w5],[w4,w151,w54,w1,w13,w2,w5],[w4,w151,w0,w1,w13,w2,w5],[w4,w54,w0,w1,w3,w2,w422],[w282,w152,w4,w0,w1,w2,w5],[w4,w54,w0,w1,w3,w2,w423],[w18,w152,w4,w54,w1,w2,w5],[w18,w152,w4,w0,w1,w2,w5],[w4,w15,w54,w1,w13,w2,w5],[w4,w54,w0,w1,w3,w2,w20],[w4,w54,w1,w3,w2,w20],[w4,w54,w0,w1,w3,w2,w12],[w124,w4,w0,w1,w13,w2,w5],[w124,w4,w0,w1,w3,w2,w424],[w124,w11,w4,w0,w1,w2,w5],[w4,w0,w1,w129,w2,w12],[w35,w4,w15,w0,w1,w2,w12],[w35,w30,w4,w15,w1,w3,w5],[w35,w23,w4,w15,w0,w1,w5],[w35,w125,w4,w0,w1,w2,w5],[w35,w4,w15,w17,w1,w13,w5],[w223,w11,w4,w0,w1,w2,w5],[w223,w4,w17,w0,w1,w3,w5],[w35,w4,w17,w0,w1,w3,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_8 : LevelN true s34_T 6 s34_d_6_8 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 148 [9723319917637399728,17428894402666623455,5692801648699591438,10072422865545989631,6591941901916509372,12924058828713106290,17838488746618894257,4624623692763479883,17510189278350869215,207055600547774331,17418247705912684026,18303437327277678507,17747455531732175685,16110235672360489741,1044241308736777730,50051795954638109,16153833184617580107,17999135539110806239,15693301987792358624,7854278506237855446,2486281]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_9 : List (List Nat) := [[w35,w18,w23,w4,w0,w1,w5],[w184,w4,w0,w1,w3,w2,w12],[w184,w4,w0,w1,w19,w3,w5],[w35,w4,w0,w72,w1,w3,w12],[w35,w4,w17,w0,w1,w3,w12],[w35,w30,w11,w4,w1,w3,w5],[w35,w23,w4,w0,w1,w3,w63],[w35,w30,w4,w0,w1,w3,w53],[w18,w283,w4,w0,w1,w2,w5],[w61,w4,w15,w1,w13,w2,w5],[w61,w37,w0,w1,w3,w2,w5],[w61,w4,w0,w1,w3,w2,w20],[w18,w11,w61,w4,w1,w2,w5],[w61,w4,w0,w1,w3,w2,w12],[w425,w4,w0,w1,w3,w2,w5],[w84,w61,w0,w1,w3,w2,w5],[w426,w4,w0,w1,w3,w2,w5],[w224,w4,w0,w1,w2,w5,w25],[w29,w224,w4,w0,w1,w2,w5],[w14,w7,w0,w427,w3,w2,w5],[w240,w14,w7,w0,w3,w2,w5],[w7,w4,w15,w0,w1,w2,w12],[w125,w7,w4,w0,w1,w2,w5],[w7,w4,w15,w24,w13,w2,w5],[w60,w7,w0,w24,w3,w2,w5],[w43,w60,w7,w0,w3,w2,w5],[w60,w7,w0,w51,w3,w2,w5],[w40,w60,w7,w0,w3,w2,w5],[w7,w37,w0,w24,w3,w2,w5],[w43,w7,w37,w0,w3,w2,w5],[w11,w7,w37,w0,w1,w2,w5],[w7,w37,w0,w51,w3,w2,w5],[w40,w7,w37,w0,w3,w2,w5],[w7,w4,w0,w108,w3,w2,w20],[w7,w109,w4,w0,w3,w2,w20],[w7,w34,w4,w0,w3,w2,w20],[w36,w7,w4,w0,w3,w2,w20],[w7,w4,w0,w24,w3,w2,w20],[w43,w7,w4,w0,w3,w2,w20],[w7,w4,w0,w51,w3,w2,w20],[w40,w7,w4,w0,w3,w2,w20],[w180,w4,w0,w1,w3,w2,w12],[w180,w4,w0,w76,w1,w3,w2],[w170,w4,w0,w1,w3,w2,w12],[w7,w21,w0,w1,w3,w2,w12],[w7,w21,w0,w76,w1,w3,w2],[w7,w21,w0,w24,w3,w2,w5],[w43,w7,w21,w0,w3,w2,w5],[w7,w21,w0,w51,w3,w2,w5],[w40,w7,w21,w0,w3,w2,w5],[w7,w111,w0,w1,w3,w2,w12],[w7,w111,w0,w76,w1,w3,w2],[w7,w4,w0,w108,w3,w2,w12],[w7,w109,w4,w0,w3,w2,w12],[w7,w34,w4,w0,w3,w2,w12],[w36,w7,w4,w0,w3,w2,w12],[w7,w4,w0,w24,w3,w2,w12],[w43,w7,w4,w0,w3,w2,w12],[w7,w4,w0,w51,w3,w2,w12],[w40,w7,w4,w0,w3,w2,w12],[w7,w150,w0,w1,w3,w2,w5],[w30,w4,w15,w1,w3,w153,w2],[w122,w4,w15,w17,w1,w2,w5],[w60,w34,w211,w0,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_9 : LevelN true s34_T 6 s34_d_6_9 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 152 [8001638716672795231,9515535844642917177,8888843485043453963,1953338420394138395,450079284807709339,17671879944008939887,16091693463461093302,17960514310572848658,16105204301229420845,10708234769543330066,4674632157019179780,18163825734501719819,13768312262364221741,13493029721941925632,3312688226229063424,11170215360482636306,13163744698300302480,18176773523261848304,16075867300518686790,12642217614444983586,17343407211205820600,17343373276712256525,37421]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_10 : List (List Nat) := [[w23,w4,w37,w0,w1,w2,w5],[w4,w37,w0,w1,w57,w2,w5],[w4,w0,w80,w1,w3,w2,w20],[w23,w4,w17,w0,w1,w2,w20],[w23,w4,w0,w1,w2,w20],[w4,w70,w0,w1,w3,w2,w20],[w23,w284,w4,w0,w1,w2,w5],[w18,w23,w4,w0,w176,w1,w2],[w4,w97,w0,w1,w3,w83,w5],[w14,w4,w21,w0,w1,w2,w12],[w4,w97,w0,w1,w3,w2,w12],[w34,w97,w21,w0,w3,w2,w5],[w4,w21,w45,w1,w3,w2,w5],[w221,w4,w0,w1,w3,w2,w12],[w143,w4,w0,w1,w3,w2,w12],[w4,w0,w285,w1,w3,w2,w12],[w4,w0,w80,w1,w3,w2,w12],[w4,w70,w0,w1,w3,w2,w12],[w30,w284,w4,w1,w3,w2,w5],[w30,w11,w4,w1,w3,w153,w2],[w23,w4,w0,w428,w3,w2,w63],[w429,w23,w4,w0,w3,w2,w63],[w23,w4,w17,w0,w51,w3,w63],[w4,w106,w0,w1,w3,w2,w63],[w4,w106,w0,w176,w1,w3,w2],[w4,w106,w0,w1,w2,w5,w25],[w29,w4,w106,w0,w1,w2,w5],[w23,w34,w4,w0,w3,w2,w63],[w36,w23,w4,w0,w3,w2,w63],[w23,w4,w0,w24,w3,w2,w63],[w43,w23,w4,w0,w3,w2,w63],[w23,w4,w0,w51,w3,w2,w63],[w40,w23,w4,w0,w3,w2,w63],[w23,w84,w4,w0,w1,w2,w5],[w23,w4,w154,w0,w1,w2,w5],[w185,w4,w430,w0,w1,w3,w5],[w431,w185,w4,w0,w1,w3,w5],[w4,w0,w432,w1,w3,w2,w5],[w433,w4,w0,w1,w3,w2,w5],[w4,w136,w0,w1,w3,w2,w53],[w4,w136,w0,w1,w3,w153,w2],[w123,w4,w0,w1,w3,w2,w53],[w123,w4,w0,w1,w3,w153,w2],[w30,w4,w0,w434,w3,w2,w53],[w30,w4,w0,w435,w3,w2,w53],[w30,w34,w4,w0,w3,w2,w53],[w30,w36,w4,w0,w3,w2,w53],[w30,w4,w0,w24,w3,w2,w53],[w30,w43,w4,w0,w3,w2,w53],[w30,w4,w0,w51,w3,w2,w53],[w30,w40,w4,w0,w3,w2,w53],[w27,w150,w4,w0,w1,w2,w5],[w436,w225,w4,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_10 : LevelN true s34_T 6 s34_d_6_10 := levelStep_fast (nl := 264) (nx := s34_x_5) (decHints s34_P 140 [806156451808484854,7561737984957026048,17370103043890086495,256435800031797805,8001527504311727627,49540352183369912,17932150636041405583,9709406437662936011,14698943100229464499,11004749231700163291,13671253533284218803,4321222394204948158,18355101485724851179,15829628085101978637,7771818789754053343,15838072669782335451,2575408945365232140,12844]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6 : List (List Nat) := (((s34_d_6_0 ++ s34_d_6_1) ++ (s34_d_6_2 ++ (s34_d_6_3 ++ s34_d_6_4))) ++ ((s34_d_6_5 ++ (s34_d_6_6 ++ s34_d_6_7)) ++ (s34_d_6_8 ++ (s34_d_6_9 ++ s34_d_6_10))))
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := (LevelN_append (LevelN_append (LevelN_append s34_l_6_0 s34_l_6_1) (LevelN_append s34_l_6_2 (LevelN_append s34_l_6_3 s34_l_6_4))) (LevelN_append (LevelN_append s34_l_6_5 (LevelN_append s34_l_6_6 s34_l_6_7)) (LevelN_append s34_l_6_8 (LevelN_append s34_l_6_9 s34_l_6_10))))
def s34_x_6 := toC16 s34_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_n_6 : 693 = s34_d_6.length := by decide +kernel
def s34_d_7_0 : List (List Nat) := [[w27,w10,w4,w0,w1,w3,w2,w5],[w7,w27,w0,w1,w3,w2,w5],[w27,w4,w15,w0,w1,w2,w5],[w27,w4,w0,w1,w13,w2,w5],[w18,w27,w4,w0,w1,w2,w5],[w11,w27,w4,w0,w1,w2,w5],[w27,w4,w0,w1,w2,w5,w25],[w29,w27,w4,w0,w1,w2,w5],[w14,w27,w4,w0,w1,w2,w5],[w27,w10,w4,w0,w1,w2,w5],[w27,w4,w0,w1,w2,w5,w263],[w264,w27,w4,w0,w1,w2,w5],[w7,w27,w0,w1,w2,w5],[w27,w4,w0,w1,w2,w5,w66],[w67,w27,w4,w0,w1,w2,w5],[w93,w4,w15,w0,w1,w3,w2,w5],[w93,w4,w0,w1,w3,w13,w2,w5],[w18,w93,w4,w0,w1,w3,w2,w5],[w11,w93,w4,w0,w1,w3,w2,w5],[w286,w0,w1,w3,w2,w5],[w33,w0,w68,w1,w3,w5],[w7,w33,w15,w0,w1,w3,w2,w5],[w7,w33,w0,w1,w3,w13,w2,w5],[w18,w7,w33,w0,w1,w3,w2,w5],[w11,w7,w33,w0,w1,w3,w2,w5],[w7,w33,w0,w1,w3,w2,w5,w66],[w67,w7,w33,w0,w1,w3,w2,w5],[w7,w33,w0,w1,w3,w2,w5,w25],[w29,w7,w33,w0,w1,w3,w2,w5],[w33,w4,w15,w1,w13,w2,w5],[w171,w4,w0,w1,w3,w2,w5],[w33,w37,w0,w1,w3,w2,w5],[w33,w4,w0,w1,w3,w2,w20],[w4,w144,w0,w1,w3,w2,w5],[w33,w4,w0,w1,w3,w2,w12],[w33,w155,w0,w1,w3,w2,w5],[w265,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_0 : LevelN true s34_T 7 s34_d_7_0 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1002 [5462070302156194483,1093004847117701451,2247841705568256552,17586308139859476983,3484434035494764433,5404882513104155394,1025415539213709488,12817327023023526432,12739276774106772272,12834699423150448672,3171309658718616355,16406648635669007104,107853294949442048,2286433357883298496,9195373315424263,4552013414920336306,12683455978534653955,9224269994265803440,792852275838170296,16202860936259248092,14788417865432178870,1955042382526370092,13836379991675548082,12911821596560931620,16488158398948868804,5827461106532885488,12746230050128080390,13606696932051587620,15271969895819292676,12703248002853092367,2644934644476947460,14777806961895160797,15912412844620172687,15977570662331116476,3191716177892887654,14014936904207510603,3228478730563235026,3181020042020175948,5849275670076269490,21150982291213137,3191668199157641804,15186670880469830502,5606185821646549220,1432772650250686687,16309214438458474270,4679573336459517457,2518654713434618658,16221442159042166303,17343630377200307409,4257501537251072,15254319899483319296,14884197768751289036,14036924141463872690,13835433066639713202,8139357059346922706,5864546494529142828,3533926437804355665,12840590698412990291,1518928082129936163,16150952671132955695,153750355012834577,16301744367970111774,1157795988048532753,5755985157438507774,2571589657310862848,17391529510047779615,8210292967121072768,17296108510144297311,1216517266738637858,161852174730695157,17294016133110903552,2849553491554465,801537311044012575,6567147808390908718,4693598684625730427,12682333226278525716,193655552255065276,3184884670088282123,12889320965659435707,49551692626144256,15120784617442063166,94478661065541105,297093542336036096,12321860941452086062,13238249406646017963,1951256063440531461,805583246107572090,7367326796523539456,4826110339810527430,10088069829635831722,12304670673028034560,11586121000693052128,3036113306967805740,3615441359882756290,12733846263360073763,1304638381821900727,12689871003778339140,13033643410028551168,190009521213184]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_1 : List (List Nat) := [[w84,w33,w0,w1,w3,w2,w5],[w437,w4,w0,w1,w3,w2,w5],[w9,w4,w0,w68,w1,w3,w5],[w130,w9,w4,w0,w1,w3,w5],[w9,w0,w39,w1,w3,w2,w71,w5],[w9,w38,w0,w39,w1,w3,w2,w5],[w9,w0,w68,w1,w3,w2,w5],[w9,w0,w68,w1,w3,w5],[w10,w4,w39,w1,w3,w2,w5],[w6,w4,w0,w186,w1,w2,w5],[w6,w4,w0,w68,w1,w3,w5],[w130,w6,w4,w0,w1,w3,w5],[w4,w0,w186,w1,w3,w2,w31,w5],[w7,w4,w0,w186,w1,w3,w2,w5],[w22,w4,w0,w68,w1,w3,w5],[w4,w0,w287,w1,w3,w5],[w130,w4,w0,w68,w1,w3,w5],[w212,w4,w0,w1,w3,w2,w5],[w42,w4,w0,w68,w1,w3,w5],[w212,w4,w0,w68,w1,w3,w5],[w438,w4,w0,w1,w3,w2,w5],[w4,w45,w39,w1,w3,w2,w5],[w4,w0,w439,w1,w3,w2,w5],[w9,w0,w288,w1,w3,w2,w5],[w9,w286,w0,w1,w3,w2,w5],[w9,w10,w4,w0,w1,w3,w2,w5],[w9,w10,w4,w1,w3,w2,w5],[w14,w4,w0,w1,w74,w2,w5],[w14,w4,w16,w0,w1,w2,w5],[w14,w4,w0,w1,w3,w2,w71,w5],[w14,w4,w38,w0,w1,w3,w2,w5],[w14,w9,w8,w0,w1,w3,w2,w5],[w14,w9,w4,w0,w1,w13,w2,w5],[w11,w14,w9,w4,w0,w1,w2,w5],[w14,w9,w4,w0,w1,w2,w5,w25],[w29,w14,w9,w4,w0,w1,w2,w5],[w14,w10,w4,w0,w1,w3,w2,w5],[w14,w10,w4,w1,w3,w2,w5],[w14,w4,w0,w1,w3,w2,w440,w5],[w14,w4,w289,w0,w1,w3,w2,w5],[w14,w8,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_1 : LevelN true s34_T 7 s34_d_7_1 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 975 [793391175775756768,14373149003439354624,6604381688397758477,1005203406364310395,13029822034891316149,13890484767889858993,13105767577584733682,1230021587850332952,1157443843462815248,136537715001309722,690611618049659157,13065036325408385054,2387254291200955481,3168547426225217851,1302139594885083681,11646607708024344606,10019254701872968161,12721280264436329985,72357421679829016,10022956181685903777,18135996455502094816,814589338560352099,806244402467833024,2462337645954480800,12889616598166431232,1159319179239721752,4953978282219474990,13310873712254444869,96135421512734905,12687837844883217233,4472833857518114064,5787215550314230037,1244120571393170085,10491435604691849553,18308786224177917921,10022955676043698180,4616500068228288993,1842280872221413697,1245274434296191761,6561999437587284036,8408696666705695067,2168678800959433591,1247585409386086672,7734275218169442699,229984344960401771,10022955661049061739,16625787982065349601,12686923693492670480,13238249402064310566,8582510965492560709,369875785012601115,4923560334320055269,2607113954146381909,8906848320359865124,12769166263590148987,5921599093214394225,4260777136179454897,2171775412569618146,2572929908318999008,17294018296049449745,15924745643214184503,156318677430067131,13537011424616964784,11457915700270316127,18113440022269723314,2157271503466070103,3315414375568780197,12934104325176999947,14937396528177017314,4179149000075949240,1133446136878686687,18425652740062310576,13499009852674623005,2663826384793965115,11672151170867014443,9664147337434558475,6846315906984851071,18160623681027375291,14177647564491636175,50523661765767924,5730818018665546928,17631841786793034931,5713718759556904477,7634371435278588404,12772975569815467935,18098578817301876658,14267323844234248880,12982658526223273915,18427620453389171522,13907027891947577172,9942399740178054332]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_2 : List (List Nat) := [[w14,w7,w0,w1,w3,w2,w5],[w14,w4,w0,w1,w13,w2,w5],[w11,w14,w4,w0,w1,w2,w5],[w14,w4,w17,w0,w1,w3,w2,w5],[w22,w14,w4,w0,w1,w3,w2,w5],[w14,w4,w0,w1,w2,w5,w25],[w29,w14,w4,w0,w1,w2,w5],[w69,w4,w0,w1,w3,w74,w2,w5],[w4,w0,w1,w3,w74,w2,w71,w5],[w96,w4,w0,w1,w3,w74,w2,w5],[w4,w38,w0,w1,w3,w74,w2,w5],[w9,w8,w0,w1,w3,w74,w2,w5],[w9,w7,w0,w1,w3,w74,w2,w5],[w9,w37,w0,w1,w3,w2,w5],[w9,w4,w187,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w441,w5],[w9,w4,w0,w1,w3,w442,w5],[w9,w4,w0,w1,w3,w2,w173],[w127,w4,w16,w0,w1,w2,w5],[w127,w4,w0,w1,w3,w2,w71,w5],[w127,w4,w38,w0,w1,w3,w2,w5],[w127,w9,w8,w0,w1,w3,w2,w5],[w69,w4,w16,w0,w1,w3,w2,w5],[w4,w16,w0,w1,w3,w2,w71,w5],[w96,w4,w16,w0,w1,w3,w2,w5],[w4,w16,w38,w0,w1,w3,w2,w5],[w9,w8,w16,w0,w1,w3,w2,w5],[w9,w7,w16,w0,w1,w3,w2,w5],[w9,w4,w16,w0,w1,w3,w2,w41],[w9,w4,w0,w1,w3,w2,w41],[w9,w52,w4,w16,w0,w1,w3,w2],[w9,w4,w16,w15,w0,w1,w2,w5],[w18,w9,w4,w16,w0,w1,w2,w5],[w4,w16,w21,w0,w1,w3,w2,w5],[w4,w16,w0,w1,w56,w2,w5],[w6,w4,w16,w0,w1,w2,w5],[w8,w16,w0,w1,w3,w2,w5],[w4,w16,w0,w1,w3,w2,w31,w5],[w7,w4,w16,w0,w1,w3,w2,w5],[w7,w16,w0,w1,w3,w2,w5],[w98,w4,w16,w0,w1,w3,w2,w5],[w4,w16,w0,w1,w3,w2,w169,w5],[w214,w4,w16,w0,w1,w3,w2,w5],[w4,w16,w0,w1,w3,w2,w41],[w52,w4,w16,w0,w1,w3,w2],[w4,w16,w15,w0,w1,w2,w5],[w18,w4,w16,w0,w1,w2,w5],[w4,w16,w17,w0,w1,w3,w2,w5],[w22,w4,w16,w0,w1,w3,w2,w5],[w9,w0,w80,w1,w3,w2,w5],[w9,w4,w107,w0,w1,w3,w2,w5],[w69,w4,w0,w1,w3,w71,w5],[w69,w4,w0,w1,w3,w2,w5,w156],[w69,w9,w8,w0,w1,w3,w5],[w4,w107,w0,w1,w3,w2,w5],[w69,w4,w15,w0,w1,w3,w2,w5],[w69,w4,w0,w1,w3,w13,w2,w5],[w18,w69,w4,w0,w1,w3,w2,w5],[w11,w69,w4,w0,w1,w3,w2,w5],[w9,w7,w0,w1,w3,w71,w5],[w9,w157,w0,w1,w3,w2,w5],[w9,w4,w17,w0,w1,w3,w71,w5],[w9,w4,w0,w1,w19,w3,w71,w5],[w9,w4,w0,w1,w266,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_2 : LevelN true s34_T 7 s34_d_7_2 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1080 [4543616906890855488,9358474657692664505,9358324983247937009,238409966671621365,2281106130444611595,2157238924608581642,342285668538507448,5412774038328050251,2022834850234544,821046330256539915,18098581603789785856,1484146287888236555,13294638235411021871,792888749724053940,814605278428657727,1966695369304649472,9562464466715548491,3391761107184300472,12763003433155074558,16071940781820206848,12245299705612939665,1410153558548286966,3099902247236343091,195259118292629823,13011426174951424011,12889320965659435042,3135099331693568,50067499565364019,6147549833803607035,4972871848671533497,12818653997531818068,10022956550768842073,7738990786547745249,4812226867355905,12696542354975948843,8621738924338388466,3132567932630860474,16107438459618111488,17755015139631696465,16074640854626638109,17343365155796153185,10511143251263572253,13815515198087956150,13447483262660187427,13167293548096249600,12731830761442841610,17852282083179716356,3034857395453579090,5340690073074770399,2664637908295659627,17360490294069754751,17310181046052052969,11664211013400300061,12665194975369610426,4391548451621087434,18131293528362897227,10135203945169846217,16130191612878832618,11664178629705640097,16116573129758350844,12727735499858067105,11664217484788822706,793302998002106383,500796944994742960,16144083099723392960,12934072233528504369,3146656228385174194,12370017036907465523,12848526280775873039,8019536536062444799,17343355561486000369,12330288207363025876,1086565513925734879,17488041080775553167,10077563643997702941,2498278550737641301,12617993183071316779,2158262113214134258,1006484286133547900,10096490668344086358,9169522947035960395,18044347809315900189,2158552211471186973,868253298710441803,13385225083102213306,17541269294290836980,945192704960908102,8945853054516399740,13497056214887030603,5419506770909271796,13023775423861186783,12722454671247574708,193655243365370612,194599474465505035,814593764047407923,13033602168273174571,12638903492540365296,1246192116855144452,4724076719927987082,625243141036837707,1237101812869374225,1157743009417859617,10012261397209363486,1247798348563294449,3321560657720085233,13406237585340176565,8003201450468776050,9163445015591775253,5995784322745413915,1950957014200580955,5411270329118455627,816050294912587375,4598701888593677104,822757891903762741,51423468297023280,16506022474741911876,13382760844687547123,9314589585652103608,6463195795508517034,12760438456359534933,3533525902230204824,6800193166833]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_3 : List (List Nat) := [[w9,w70,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w215,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w443],[w96,w4,w38,w0,w1,w3,w5],[w96,w9,w8,w0,w1,w3,w5],[w4,w38,w0,w1,w3,w2,w5,w156],[w226,w4,w38,w0,w1,w3,w2,w5],[w9,w7,w38,w0,w1,w3,w5],[w146,w9,w4,w0,w1,w3,w2,w5],[w22,w9,w4,w38,w0,w1,w3,w5],[w42,w9,w4,w38,w0,w1,w3,w5],[w146,w4,w0,w1,w3,w2,w5],[w4,w38,w15,w0,w1,w3,w2,w5],[w4,w38,w0,w1,w3,w13,w2,w5],[w18,w4,w38,w0,w1,w3,w2,w5],[w11,w4,w38,w0,w1,w3,w2,w5],[w22,w4,w38,w0,w1,w3,w5],[w42,w4,w38,w0,w1,w3,w5],[w9,w8,w0,w1,w3,w2,w5,w156],[w9,w7,w0,w1,w3,w2,w5,w156],[w9,w155,w0,w1,w3,w2,w5],[w9,w4,w227,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w444,w5],[w9,w4,w0,w1,w3,w445,w5],[w226,w9,w8,w0,w1,w3,w2,w5],[w188,w9,w4,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w104,w5],[w194,w9,w4,w0,w1,w3,w5],[w9,w4,w58,w1,w3,w2,w5],[w9,w6,w4,w0,w1,w13,w2,w5],[w11,w9,w6,w4,w0,w1,w2,w5],[w9,w6,w4,w0,w1,w2,w5,w25],[w29,w9,w6,w4,w0,w1,w2,w5],[w9,w0,w75,w1,w3,w2,w5],[w9,w8,w15,w0,w1,w3,w2,w5],[w9,w8,w0,w1,w3,w13,w2,w5],[w18,w9,w8,w0,w1,w3,w2,w5],[w11,w9,w8,w0,w1,w3,w2,w5],[w9,w8,w17,w0,w1,w3,w5],[w22,w9,w8,w0,w1,w3,w5],[w9,w8,w0,w1,w3,w2,w5,w66],[w67,w9,w8,w0,w1,w3,w2,w5],[w9,w8,w0,w1,w19,w3,w5],[w42,w9,w8,w0,w1,w3,w5],[w9,w8,w0,w1,w3,w2,w5,w25],[w29,w9,w8,w0,w1,w3,w2,w5],[w9,w7,w15,w0,w1,w3,w2,w5],[w9,w7,w0,w1,w3,w13,w2,w5],[w18,w9,w7,w0,w1,w3,w2,w5],[w11,w9,w7,w0,w1,w3,w2,w5],[w9,w7,w0,w1,w3,w2,w5,w66],[w67,w9,w7,w0,w1,w3,w2,w5],[w9,w7,w0,w1,w3,w2,w5,w25],[w29,w9,w7,w0,w1,w3,w2,w5],[w228,w9,w4,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w189,w5],[w290,w9,w4,w0,w1,w3,w5],[w9,w4,w144,w0,w1,w3,w2,w5],[w9,w4,w17,w1,w3,w13,w2,w5],[w9,w4,w0,w1,w3,w2,w20],[w18,w9,w4,w17,w1,w3,w2,w5],[w9,w171,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_3 : LevelN true s34_T 7 s34_d_7_3 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1071 [17722427161272074788,2676583289431700549,3098812554849655589,6150433807652287531,8963900045893786041,16546759005041087557,1287217990783097265,4930152231424971147,1232208752956453345,3164903286658233685,5962425398063640853,17686792407628798389,1209802645818156557,2567578638768738641,13497854628096327186,2158547560511877691,5875871918756401518,16125968265117390383,12975229170476599904,6561999437587788868,1232709881185767771,2789612600400998795,3508393276207024912,3551402719618211247,16275750774137020895,13740224165133878970,1779222367725357830,4689450862539832053,13785889070155667732,1461056019060824240,13812195595156927262,910489872844367134,874440095055968170,13198546144192274706,16873337125328700021,877817903051677889,10761832464408487882,6374710326143115961,16259496154408558170,1713165224393775281,16258394476391148062,17855103094920176033,3104426805832969757,7364230579650439946,1779356289022492848,1636608428766081054,1231929180649692688,13310873657681007700,109889603826702521,12684318367038854481,3155628067657878274,747504082658308096,17296971883715727600,17428709062177128519,2746947223960991216,14231248838472037195,12835587772282248740,2572156231459397411,5700980649464173775,3437811597974041055,12345761937177579135,2778715631741014256,15929126243731067451,2300441237189867631,10020866791669096204,16213258829783065841,13969917490341417217,8356217482423244990,17230197495101199444,11173808288695240021,6126396395806982901,1004533569443040155,4261460030994726886,17428776584166179154,13599765526464893204,5674906585346388961,1537345180735449925,1539982577562834257,14899485734766139825,16077921235870123006,17389839345811924226,12688299253941846242,2738996754750238755,17649866956754064683,8282379869478685680,2571941731868942208,3310917993707396872,3098645835054125216,792827559576461346,7362011107273940506,1766175728438679676,1272857032602033690,11209764736877283274,9783615789726407563,404010760165529719,1151973863243841715,14987991774516280498,6846371796371943431,9054340464096956880,16068979752974726112,13785812031870339842,17296922095475690426,35685917]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_4 : List (List Nat) := [[w9,w4,w0,w1,w3,w2,w12],[w23,w9,w4,w0,w1,w3,w2,w5],[w9,w4,w17,w1,w3,w2,w5,w66],[w67,w9,w4,w17,w1,w3,w2,w5],[w9,w4,w0,w1,w57,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w291],[w9,w4,w446,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w216,w2,w5],[w4,w0,w1,w3,w216,w2,w5],[w123,w4,w0,w1,w3,w2,w5],[w30,w9,w4,w0,w1,w3,w2,w5],[w292,w4,w0,w1,w3,w2,w5],[w9,w4,w293,w0,w1,w3,w2,w5],[w4,w293,w0,w1,w3,w2,w5],[w9,w190,w0,w1,w3,w2,w5],[w9,w294,w4,w0,w1,w3,w2,w5],[w294,w4,w0,w1,w3,w2,w5],[w295,w4,w0,w1,w3,w2,w5],[w9,w128,w0,w1,w3,w2,w5],[w9,w4,w296,w1,w3,w2,w5],[w9,w4,w45,w0,w1,w3,w2,w5],[w9,w4,w45,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w297],[w9,w298,w4,w0,w1,w3,w2,w5],[w298,w4,w0,w1,w3,w2,w5],[w447,w4,w0,w1,w3,w2,w5],[w268,w4,w0,w1,w3,w2,w5],[w9,w4,w90,w0,w1,w3,w2,w5],[w4,w90,w0,w1,w3,w2,w5],[w9,w84,w0,w1,w3,w2,w5],[w9,w172,w4,w0,w1,w3,w2,w5],[w172,w4,w0,w1,w3,w2,w5],[w448,w4,w0,w1,w3,w2,w5],[w9,w4,w449,w0,w1,w3,w2,w5],[w9,w299,w0,w1,w3,w2,w5],[w14,w98,w4,w0,w1,w3,w2,w5],[w98,w7,w0,w1,w3,w2,w5],[w98,w4,w15,w1,w3,w2,w5],[w11,w98,w4,w1,w3,w2,w5],[w175,w4,w15,w0,w1,w3,w2,w5],[w11,w175,w4,w0,w1,w3,w2,w5],[w7,w73,w15,w0,w1,w3,w2,w5],[w11,w7,w73,w0,w1,w3,w2,w5],[w73,w21,w0,w1,w3,w2,w5],[w11,w4,w0,w1,w56,w2,w31,w5],[w4,w187,w0,w1,w3,w2,w31,w5],[w188,w4,w0,w1,w3,w2,w31,w5],[w11,w7,w4,w0,w1,w56,w2,w5],[w7,w4,w187,w0,w1,w3,w2,w5],[w188,w7,w4,w0,w1,w3,w2,w5],[w23,w4,w0,w1,w56,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_4 : LevelN true s34_T 7 s34_d_7_4 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1085 [9159759448216996864,14538005553120628486,50630915541101305,16188923321228675312,18205050238166302898,10228201424341479819,897336202062689264,12628176141122902458,13086217337494953743,9602896815117145433,13086086514660235383,2354554675840171609,1264147061269343728,1779222161775264479,3751915597418140178,1237112721014801204,3772709241018168753,8586987020709180227,2441385571712610999,4402479510657837842,13381801244624391937,1459451260470776039,11177459652526569243,12826293087214765397,2184339621447808307,13238814570697794354,13218541287196788151,1514110341239626161,3677634997567331217,6135315944597177360,403995482971025890,4910143253667623506,3556536733782357426,11192882647268536595,1043598555242214741,3112890115430921653,14219441953014510001,12877369207998664398,2675794932084786260,6129063489837933861,5788623065738926517,13783718714570808094,6463293612570452656,4993167460485317200,3410723484319533812,17029616201333939798,11048908070487153388,11927634441449203275,1779860121466544613,13238249406645604656,1276614025547887365,10041638554601360158,4904476093822602875,76995629904523697,13091980038400311984,13218541287195220741,12901405569188825857,4260408155974369024,17361903232535954336,3685404277311750189,6591997768831294210,1951256039010474752,3181993985537914,3461863694360683823,50149824980243123,15923053110650474786,13092658076114943100,14058860374585096119,14563290011429575479,13447962798128494528,13093576063006301090,12912842339324638001,13005446582949945778,12758772808476656217,5931334679985400665,2574845355088354853,2572154741579251723,4261007440902438699,4260714687637889970,165281886609038130,64088496963366914,12838830473907015936,12696492530419631027,2572985923538451120,7758613722499993916,17389456145503138325,13184691803791213203,13020490222927000544,17370577277103049476,707421461172760739,14003110716443439627,12826450841010372794,2499872811517194930,6993827657641145266,1779220993325326182,4767551910883584]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_5 : List (List Nat) := [[w450,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w57,w56,w2,w5],[w4,w0,w1,w3,w451,w2,w5],[w22,w4,w0,w1,w3,w104,w5],[w300,w4,w0,w1,w3,w2,w5],[w300,w4,w0,w1,w3,w104,w5],[w14,w4,w58,w1,w3,w2,w5],[w14,w4,w0,w1,w3,w2,w62,w5],[w14,w4,w46,w0,w1,w3,w2,w5],[w14,w6,w8,w0,w1,w3,w2,w5],[w14,w6,w4,w0,w1,w13,w2,w5],[w14,w6,w4,w0,w1,w2,w5,w25],[w86,w4,w0,w58,w1,w3,w2,w5],[w4,w0,w58,w1,w3,w2,w62,w5],[w100,w4,w0,w58,w1,w3,w2,w5],[w4,w46,w0,w58,w1,w3,w2,w5],[w6,w8,w0,w58,w1,w3,w2,w5],[w6,w7,w0,w58,w1,w3,w2,w5],[w11,w6,w4,w58,w1,w2,w5],[w4,w0,w58,w1,w3,w2,w31,w5],[w7,w4,w0,w58,w1,w3,w2,w5],[w6,w21,w0,w1,w3,w2,w5],[w6,w4,w0,w1,w3,w452,w5],[w6,w4,w0,w287,w1,w3,w5],[w99,w10,w4,w1,w3,w2,w5],[w99,w4,w0,w1,w3,w2,w62,w5],[w99,w4,w46,w0,w1,w3,w2,w5],[w99,w6,w8,w0,w1,w3,w2,w5],[w86,w10,w4,w0,w1,w3,w2,w5],[w10,w4,w0,w1,w3,w2,w62,w5],[w100,w10,w4,w0,w1,w3,w2,w5],[w10,w4,w46,w0,w1,w3,w2,w5],[w6,w10,w4,w0,w1,w13,w2,w5],[w6,w27,w10,w4,w0,w1,w2,w5],[w6,w10,w4,w0,w1,w3,w2,w28],[w6,w32,w10,w4,w0,w1,w3,w2],[w6,w10,w8,w0,w1,w3,w2,w5],[w6,w7,w10,w0,w1,w3,w2,w5],[w11,w6,w10,w4,w0,w1,w2,w5],[w11,w6,w10,w4,w1,w2,w5],[w6,w10,w4,w0,w1,w2,w5,w25],[w29,w6,w10,w4,w0,w1,w2,w5],[w10,w4,w37,w0,w1,w3,w2,w5],[w10,w4,w0,w1,w13,w2,w5],[w217,w10,w4,w0,w1,w3,w2,w5],[w10,w4,w0,w1,w3,w2,w139,w5],[w218,w10,w4,w0,w1,w3,w2,w5],[w179,w10,w4,w0,w1,w3,w2,w5],[w10,w4,w0,w1,w3,w2,w28],[w32,w10,w4,w0,w1,w3,w2],[w10,w8,w0,w1,w3,w2,w5],[w10,w4,w0,w1,w3,w2,w31,w5],[w7,w10,w4,w0,w1,w3,w2,w5],[w7,w10,w0,w1,w3,w2,w5],[w10,w4,w15,w1,w3,w2,w5],[w11,w10,w4,w0,w1,w2,w5],[w11,w10,w4,w1,w3,w2,w5],[w10,w4,w17,w0,w1,w3,w2,w5],[w22,w10,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_5 : LevelN true s34_T 7 s34_d_7_5 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1111 [13237686452666769682,3472575698784729016,1159872484434451219,5787729501198815249,7358417475097287093,13066426036497171776,13237686082259202393,3761725070196193205,5625479108529308464,6130809994407883147,10035147044016576102,6562097686639644929,3761426760446409611,7743783562212742208,135390669372988187,14445252955387617,1229736369344083633,4787140501745936,12682893063281831979,805584364369806000,1132394581394502832,13813966722894262448,5884836615882214146,12880220235234677471,807534808257268482,3311917042314063344,3311470294225907905,16072804869533076433,792989862512496402,10058523660159820511,10019107379760783113,12836067883841615121,3312414203374127907,3683384002556444641,2512739211908788704,1454983396391435250,12876401566645817520,793389999944052771,793797776218697728,337782264267211563,6168055290374200837,12818657779336631365,16221404027484962905,1637804706015942834,337788664164716590,6774170652228526815,8227502723911319563,9308361303012343984,16087471330689202285,12731793914933589778,13961545538932452863,13457064305937755638,1459469854193102326,12839193140381071469,13838378567829752576,2512879120712179954,12808607981713560765,12750304007649360822,1006026798392161520,5421135297732692919,5737923333659161147,3687869970196344308,16108534938121336079,8227502160058643506,14055160917926425311,17380199889282740447,10533351896354091821,13961531352256684767,16110270812401118710,12403971361162000946,16114211500909059948,8427924508769565746,16072867559233106655,16090036685964099378,4818574721735244322,8299558187642924529,17884602554163348191,9179512471900107565,4095461679034204345,8133425628435661535,1103648835573336939,16099158108536868203,3815446842506919024,667341075424936112,12983308465895836255,860801005514699488,3310454388491598592,16094065630808764868,17594992978113416258,3313435536580226544,11077182918261476274,12702443628250980165,3831984196194212016,8954557277869891435,11984886809815756282,18099734737783538378,16079308614663132205,7851532386312450898,17965667626629157599,3226035265531258157,16514133941010844716,16127665210645749292,17507074872473472112,445276846382309339,3212243005060668379,17778107674761903916,17465767591249289052,16093100846109111853,3312752528435574370,7124595851911159686,17490817651251592123,17604362994542421037,13490020282695370029,16124626075091734318,3314195089301830210,1670270156824305654,17614386520686490335,3752100706071303981,1526914341704102129,3137832616157380789,16092975032744506079,3110786382267545970,12983300238062875359,7124594752313501023,17811171870655327732,17402717136337191647,16089160192677062701,3674949576146748802,12694240006397439051,805598369400892912,47320740682204336,12703303251037909696,793899108319316992,3310145761248633567,3141311249090890888,3310924949954278112,3314195086966829206,12773352358696497176,3366902049096088,13511607109393482463,13406983853981040827,9430264038763348376,8]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_6 : List (List Nat) := [[w10,w4,w0,w1,w19,w3,w2,w5],[w42,w10,w4,w0,w1,w3,w2,w5],[w10,w4,w0,w1,w2,w5,w25],[w29,w10,w4,w0,w1,w2,w5],[w6,w0,w1,w3,w191,w2,w5],[w6,w148,w4,w0,w1,w3,w2,w5],[w86,w4,w0,w1,w3,w62,w5],[w86,w6,w8,w0,w1,w3,w5],[w86,w6,w4,w0,w1,w13,w2,w5],[w86,w6,w4,w0,w1,w2,w5,w25],[w148,w4,w0,w1,w3,w2,w5],[w6,w7,w0,w1,w3,w62,w5],[w6,w4,w0,w1,w13,w2,w62,w5],[w11,w6,w4,w0,w1,w2,w62,w5],[w6,w4,w17,w0,w1,w3,w62,w5],[w6,w4,w177,w0,w1,w3,w2,w5],[w6,w128,w0,w1,w3,w2,w5],[w6,w4,w219,w0,w1,w3,w2,w5],[w100,w4,w46,w0,w1,w3,w5],[w100,w6,w8,w0,w1,w3,w5],[w100,w6,w4,w0,w1,w13,w2,w5],[w6,w7,w46,w0,w1,w3,w5],[w178,w6,w4,w0,w1,w3,w2,w5],[w6,w4,w46,w0,w1,w13,w2,w5],[w11,w6,w4,w46,w0,w1,w2,w5],[w22,w6,w4,w46,w0,w1,w3,w5],[w6,w4,w46,w0,w1,w2,w5,w25],[w29,w6,w4,w46,w0,w1,w2,w5],[w178,w4,w0,w1,w3,w2,w5],[w4,w46,w15,w0,w1,w3,w2,w5],[w11,w4,w46,w0,w1,w3,w2,w5],[w22,w4,w46,w0,w1,w3,w5],[w42,w4,w46,w0,w1,w3,w5],[w6,w0,w1,w3,w141,w2,w5],[w6,w8,w15,w0,w1,w3,w2,w5],[w6,w8,w0,w1,w13,w2,w5],[w11,w6,w8,w0,w1,w3,w2,w5],[w11,w6,w8,w0,w1,w2,w5],[w6,w8,w17,w0,w1,w3,w5],[w22,w6,w8,w0,w1,w3,w5],[w6,w8,w0,w1,w19,w3,w5],[w42,w6,w8,w0,w1,w3,w5],[w6,w8,w0,w1,w2,w5,w25],[w29,w6,w8,w0,w1,w2,w5],[w6,w4,w0,w1,w13,w2,w31,w5],[w11,w6,w4,w0,w1,w2,w31,w5],[w6,w7,w4,w0,w1,w13,w2,w5],[w11,w6,w7,w4,w0,w1,w2,w5],[w6,w7,w4,w0,w1,w2,w5,w25],[w29,w6,w7,w4,w0,w1,w2,w5],[w6,w7,w15,w0,w1,w3,w2,w5],[w6,w7,w0,w1,w13,w2,w5],[w11,w6,w7,w0,w1,w3,w2,w5],[w11,w6,w7,w0,w1,w2,w5],[w6,w7,w0,w1,w2,w5,w25],[w29,w6,w7,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_6 : LevelN true s34_T 7 s34_d_7_6 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1118 [8277482050846271883,13527898191894339393,3312504834515479552,13294638235414383399,1045643255059903169,16084375105957130445,17883220040479851650,17492029522897273008,13020805786541754669,13406983112467681780,3310461613847658929,17636101383956651847,1346957901559859985,11318446231729805489,12876548143374872907,10188604961274912536,1266319709699216095,5972204360035538193,10583198614447395211,16080967470593413394,5273136318796839202,6426056176012488124,16097184532062835423,13309738964919178898,1459539242875818215,1953273024246636315,7740299399646458849,10780371478099477521,17697889991140908569,17782117171520837933,792837141432080685,12190674794052136433,5409272520690566059,13484586461251567873,3696209406924569497,4922739626578458036,14239015488531551531,12875809015753692339,13732284337677965746,6022120933392323363,13165522617605395167,5842495558985323590,1249160855267388917,3121767983226836305,6137117738998244063,4353974498650617243,16120368741579878411,10079669436388810642,1886429399282229521,12826327668921377503,13772815879625814819,16073540696571890456,13045523644161897378,6131848839351808690,16108637755184891592,18090939039333486720,1043580961914164304,12773357203045594545,12754807778251487089,2396528482299087620,794517828123534047,6146095774206071115,10491435503269099189,1780508307720573323,3683403839181247761,12766348299635962251,11736215899530738450,3257011980024294903,13174949942414634254,5884836585708642095,13335057538963458861,13804341313240681404,16094928059113914604,16557782872412256674,1525491981669687744,13599846397768592412,14608730373198324395,3314265458113117365,1958487222913015034,17447753930614678239,13594996172805604141,16117011955747564476,3310725904177427122,12759113557131583307,6332496440508960530,1780823368748745441,6119808238377083615,12889227565672518324,9956895211435873623,6129779182204289781,14322487913670899099,4690694118844404438,1779259476754489669,14321818159463214577,6463473972758790597,5971615735814115605,3554766557822508988,14323901731468319537,1005273446151471830,8006393563710348372,15914661217744391676,13963066286495056095,7808358214070382069,15475994251714682732,2070298983221306820,18315943343782894700,7822423619734030125,7281751878907904456,1039290740744449357,12889039500859161803,16092206652403940028,17461912277160426930,14041955554604874541,17101127452811868849,2761312174008926431,4039164657629460611,2571941809179767629,3313315479995759471,16085815729307442988,3311767364473584018,3312330317406885228,14042113884342153100,17540583855619752906,8282720606223538221,4340568638640341727,16117516848677634783,12911252506426949570,17425235155948176095,16081560364547811629,15194948527646749650,4051049243650895349,14903397288376139359,4363194169092397190,16092958427040247277,7853138427494978432,2467036552442428524,14108311789736056236,16093663818549835827,15477410498782090112,12460677376597352158,3692]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_7 : List (List Nat) := [[w6,w4,w220,w0,w1,w2,w5],[w6,w4,w17,w0,w1,w13,w2,w5],[w22,w6,w4,w0,w1,w13,w2,w5],[w11,w6,w4,w21,w0,w1,w2,w5],[w11,w6,w21,w0,w1,w2,w5],[w11,w6,w111,w0,w1,w2,w5],[w11,w6,w4,w0,w1,w2,w83,w5],[w11,w6,w4,w0,w72,w1,w2,w5],[w11,w6,w4,w0,w1,w2,w12],[w6,w4,w0,w1,w2,w12],[w11,w6,w4,w0,w76,w1,w2],[w11,w6,w4,w17,w0,w1,w2,w5],[w22,w11,w6,w4,w0,w1,w2,w5],[w6,w4,w0,w181,w1,w3,w2,w5],[w4,w0,w181,w1,w3,w2,w5],[w272,w4,w0,w1,w3,w2,w5],[w23,w6,w4,w0,w1,w2,w5],[w6,w4,w17,w0,w1,w2,w5,w25],[w29,w6,w4,w17,w0,w1,w2,w5],[w301,w4,w0,w1,w3,w2,w5],[w6,w4,w302,w0,w1,w3,w2,w5],[w4,w302,w0,w1,w3,w2,w5],[w6,w157,w0,w1,w3,w2,w5],[w6,w303,w4,w0,w1,w3,w2,w5],[w303,w4,w0,w1,w3,w2,w5],[w453,w4,w0,w1,w3,w2,w5],[w6,w70,w0,w1,w3,w2,w5],[w6,w4,w0,w1,w57,w2,w5],[w6,w304,w4,w0,w1,w3,w2,w5],[w304,w4,w0,w1,w3,w2,w5],[w454,w4,w0,w1,w3,w2,w5],[w30,w6,w4,w0,w1,w3,w2,w5],[w6,w4,w45,w0,w1,w3,w2,w5],[w6,w4,w271,w0,w1,w2,w5],[w50,w6,w4,w0,w1,w2,w5],[w6,w4,w0,w110,w1,w2,w5],[w149,w48,w4,w0,w1,w3,w2,w5],[w149,w4,w0,w1,w3,w2,w5],[w48,w4,w0,w1,w3,w275,w2,w5],[w276,w48,w4,w0,w1,w3,w2,w5],[w48,w4,w182,w0,w1,w3,w2,w5],[w4,w182,w0,w1,w3,w2,w5],[w48,w4,w0,w1,w3,w2,w5,w455],[w456,w48,w4,w0,w1,w3,w2,w5],[w48,w4,w15,w0,w1,w3,w2,w5],[w48,w4,w0,w1,w3,w13,w2,w5],[w18,w48,w4,w0,w1,w3,w2,w5],[w11,w48,w4,w0,w1,w3,w2,w5],[w48,w4,w0,w1,w3,w2,w5,w66],[w67,w48,w4,w0,w1,w3,w2,w5],[w48,w4,w0,w1,w3,w2,w5,w25],[w29,w48,w4,w0,w1,w3,w2,w5],[w87,w4,w0,w457,w1,w3,w2,w5],[w87,w92,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_7 : LevelN true s34_T 7 s34_d_7_7 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1099 [16983978456118198755,13631817617840549360,11109808877699054557,14689948071810166795,16120368745388306443,4598983543944317602,3008283957791488,813747662378688332,57471412165610240,50864372842635440,3311565195677196203,22005603130072894,18213365770152177931,5404376678862481965,63859623227033935,16069937343565818048,3101378811921890,12682378640795819787,14064161134123626080,51477893351965407,16090175292927632095,16070126602878346146,17924500437083404514,18099396035529870125,784434476719456991,16347799340934114800,792843416030537229,3318260879965807327,49622060589056223,4436388140150960,3313772877222637835,1093808267135552299,18294429927541312427,4258348077122816045,10017135998395425330,3628594052942312881,16073658743431381283,12970438580557967858,12759079666001098933,12877892686510625858,4552559855994278321,5418711383218987339,10063343896324519526,16077310470453807889,17434242372026308274,16084198153541664557,3399644182388147442,5516182832126285899,13046501077715849296,5888300043975611829,337863432046204165,235107762608167348,13093570507823206485,4905039181248969143,6147413876594405809,11209987595717268672,9314588730889837451,25247145772013738,2532063358820335701,1043598554079249204,8192404042121852341,5958620088193463,6150610119147763121,16508919817218311249,3310905777292925361,6148174646825294776,18289926613041828691,16090042520315432749,5423550304385350786,6159567447077990997,4260839650774693275,13237686451610592050,12773354454014998456,1157426801250776945,8902309162240723969,8192404037333004558,5404618626636321207,10055804809406823604,13524814462910927825,11181863529710459652,14336225209599734331,15194879915418084939,7242034246335623016,1007802771886617122,6344996284382246488,230281770472496902,17331027774897397344,16071946794515036205,7376896691992787634,12734805384157786288,15195069473757340160,13525166214348801642,1102096777176944419,16696169536364478540,12773357209504822448,16139705894277592945,13326960267359467506,13334959721042346164,16074793751211355636,15978540524646087410,3313508991722266867,12748195347282488271,13021515897266909988,1966797005358449684,12384668029419654939,12807324433863721487,5461858620026463158,13551089062785364531,3618941003621392128,3310517615154356043,13681358283419118575,1095694172460887548,8194242808865734322,14707487266080701211,4465067486968011755,13980263001180025600,5853311739746074108,15846865533091724791,52829660238279499,13678756636988160843,1326774500402107]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_8 : List (List Nat) := [[w92,w4,w0,w1,w3,w2,w5],[w87,w4,w0,w1,w13,w2,w5],[w11,w87,w4,w0,w1,w2,w5],[w87,w4,w0,w1,w2,w5,w25],[w29,w87,w4,w0,w1,w2,w5],[w14,w8,w15,w0,w1,w3,w2,w5],[w11,w8,w4,w15,w0,w1,w2,w5],[w8,w4,w158,w15,w0,w1,w3,w5],[w305,w8,w4,w15,w0,w1,w3,w5],[w8,w4,w15,w0,w1,w13,w2,w5],[w8,w4,w15,w17,w0,w1,w3,w5],[w22,w8,w4,w15,w0,w1,w3,w5],[w8,w4,w15,w0,w1,w19,w3,w5],[w42,w8,w4,w15,w0,w1,w3,w5],[w8,w4,w15,w0,w1,w2,w5,w25],[w29,w8,w4,w15,w0,w1,w2,w5],[w458,w4,w0,w1,w3,w2,w5],[w60,w8,w0,w1,w3,w2,w5],[w8,w4,w17,w0,w1,w3,w13,w5],[w22,w8,w4,w0,w1,w3,w13,w5],[w4,w147,w0,w1,w3,w2,w5],[w8,w37,w0,w1,w3,w2,w5],[w8,w4,w0,w1,w3,w2,w20],[w18,w11,w8,w4,w0,w1,w2,w5],[w18,w8,w4,w17,w0,w1,w3,w5],[w22,w18,w8,w4,w0,w1,w3,w5],[w11,w4,w91,w0,w1,w3,w2,w5],[w4,w91,w0,w1,w3,w2,w5],[w11,w8,w21,w0,w1,w3,w2,w5],[w8,w21,w0,w1,w3,w2,w5],[w11,w8,w4,w0,w1,w3,w83,w5],[w11,w8,w4,w0,w72,w1,w3,w5],[w11,w8,w4,w0,w1,w3,w2,w12],[w8,w4,w0,w1,w3,w2,w12],[w11,w8,w4,w0,w76,w1,w3,w2],[w11,w8,w4,w17,w0,w1,w3,w5],[w22,w11,w8,w4,w0,w1,w3,w5],[w11,w8,w4,w0,w1,w19,w3,w5],[w42,w11,w8,w4,w0,w1,w3,w5],[w23,w8,w4,w0,w1,w3,w5],[w8,w4,w0,w1,w57,w3,w5],[w459,w4,w0,w1,w3,w2,w5],[w159,w8,w0,w1,w3,w2,w5],[w267,w4,w0,w1,w3,w2,w5],[w30,w8,w4,w0,w1,w3,w5],[w8,w4,w45,w0,w1,w3,w5],[w269,w4,w0,w1,w3,w2,w5],[w84,w8,w0,w1,w3,w2,w5],[w8,w4,w183,w0,w1,w3,w2,w5],[w50,w8,w4,w0,w1,w3,w2,w5],[w460,w4,w0,w1,w3,w2,w5],[w8,w4,w0,w110,w1,w3,w2,w5],[w8,w4,w229,w0,w1,w3,w2,w5],[w11,w4,w15,w0,w1,w2,w31,w5],[w4,w15,w0,w1,w13,w2,w31,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_8 : LevelN true s34_T 7 s34_d_7_8 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1144 [1043671122841379634,13489248720266156987,8608634944485536034,13677972691724338143,13022725530690909371,17526888109088570843,13532068895961087789,13023487697108061020,2043527645331960756,13020552258791809611,17421244195516167100,16072866803810553917,12331131459543022083,279099129436704683,12805055038770035915,13167612882173346022,4255457308768059846,5434456528410889275,13764090223751442971,3941970648235226036,1960028789979083955,2047955633912376139,17297903707927744107,1431946545202199488,13551613586701306624,17372831360998260212,5793896262568718653,729441499944172485,6868339051193495728,4712156092713483764,17385605260566722955,211951784906670397,16087307276111645067,9286195098771898643,644822928759460102,605749510898963979,10189487299670091,6583078543395190194,14635422372240368434,2025653347582283723,4805952925692250925,3112845717709784107,8159955971617901355,2043610108704330719,4463518227820904476,1431970125326835569,4463535819986570746,2372190357178037377,13239975654977156274,13218541214215906743,1432058086201998801,13482753491849002492,12915122763733121837,4805954174195577522,16132243466112324276,1034945809654611731,17500707214612827676,6629492955016071134,9015211517246528563,15120789319357813439,4463388148497643473,17420422287005285666,14849457841200124221,2239378751418731265,9723280469935098644,9286213790516585439,11002577829716114937,4464514046837793759,4631023176881725282,12331755979886619312,13094136416994810715,17417515090044039988,16100999727657233184,11690774140186265635,13975989891947504607,770127287531331499,12830662026643327819,16117011918253899706,4463647411855556131,3737744964687486723,9526202920559571027,1883594268219405488,11736181619123502580,14637789006358896398,5998218782349278712,7898462921787050760,13884607340409192588,13314441620070903992,2051139755727404532,13961661084582666124,10132145386973688264,3737737007401061903,279731218049875446,1007719859104392159,3311471784497782000,4465903829495570203,17947934316548851811,9742375743771337741,3737731658577292784,1743983480210723856,9384927956999290356,2169542607566487025,9708128981786837436,16121811472226405912,3620315842636986034,11453180786258504555,12889227565842292565,4773239546266622391,6566725110944008260,3696148367383886796,14729897204614709579,13168175557231362063,71601155548968662,4222411141225500,8587004513786790128,71713717498044639,2457636585452870892,8897930318986308379,8582475785551694683,7767808218246876955,1635300236770262891,9530051192096546590,1697626267416605663,17371473484969074449,3737800300845892413,3311651352483933790,16112112006514558107,16087760055088050963,8920606062188429315,3540306161684933390,13043233607264967443,15124977363155995846,6056761248185056706,279183880968938204,1006399153577512386,7808235547929730132,3476198371229827598,4463701802323222704,1478220962944983060,278995235470438428,5062291907467939710,13115571731802485879,13094136463035315638,12804632802965435185,16623286213608266950,307334528772456897,16092555482123597323,12709226260753124274,12710352168075469744,10681966861588119024,2816]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_9 : List (List Nat) := [[w4,w15,w101,w0,w1,w3,w2,w5],[w4,w101,w0,w1,w3,w13,w2,w5],[w4,w0,w1,w3,w2,w31,w20],[w18,w11,w4,w0,w1,w2,w31,w5],[w18,w4,w101,w0,w1,w3,w2,w5],[w11,w4,w0,w279,w1,w3,w2,w5],[w11,w4,w0,w1,w3,w2,w31,w12],[w4,w0,w1,w3,w2,w31,w12],[w11,w4,w101,w0,w1,w3,w2,w5],[w209,w4,w0,w1,w3,w2,w5],[w280,w4,w0,w1,w3,w2,w5],[w4,w151,w54,w0,w1,w3,w2,w5],[w4,w151,w0,w1,w3,w2,w5],[w4,w54,w0,w1,w3,w281,w2,w5],[w282,w4,w54,w0,w1,w3,w2,w5],[w152,w4,w54,w0,w1,w3,w2,w5],[w152,w4,w0,w1,w3,w2,w5],[w4,w15,w54,w0,w1,w3,w2,w5],[w4,w54,w0,w1,w3,w13,w2,w5],[w4,w54,w1,w3,w13,w2,w5],[w18,w4,w54,w0,w1,w3,w2,w5],[w18,w4,w54,w1,w3,w2,w5],[w11,w4,w54,w0,w1,w3,w2,w5],[w4,w0,w1,w129,w3,w461,w2,w5],[w124,w4,w0,w1,w129,w3,w2,w5],[w124,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w129,w13,w2,w5],[w11,w4,w0,w1,w129,w2,w5],[w35,w11,w4,w15,w0,w1,w2,w5],[w35,w4,w158,w15,w0,w1,w3,w5],[w35,w4,w15,w0,w1,w13,w2,w5],[w35,w4,w15,w17,w0,w1,w3,w5],[w35,w4,w15,w0,w1,w19,w3,w5],[w4,w0,w1,w3,w462,w2,w5],[w35,w4,w17,w0,w1,w3,w13,w5],[w223,w4,w0,w1,w3,w2,w5],[w35,w4,w0,w1,w3,w2,w20],[w35,w18,w11,w4,w0,w1,w2,w5],[w35,w18,w4,w17,w0,w1,w3,w5],[w11,w184,w4,w0,w1,w3,w2,w5],[w184,w4,w0,w1,w3,w2,w5],[w35,w11,w4,w0,w72,w1,w3,w5],[w35,w11,w4,w0,w1,w3,w2,w12],[w35,w4,w0,w1,w3,w2,w12],[w35,w11,w4,w17,w0,w1,w3,w5],[w35,w11,w4,w0,w1,w19,w3,w5],[w35,w23,w4,w0,w1,w3,w5],[w35,w30,w4,w0,w1,w3,w5],[w283,w4,w0,w1,w3,w2,w5],[w61,w4,w15,w0,w1,w3,w2,w5],[w61,w4,w0,w1,w3,w13,w2,w5],[w18,w61,w4,w0,w1,w3,w2,w5],[w11,w61,w4,w0,w1,w3,w2,w5],[w61,w4,w0,w1,w3,w2,w5,w66],[w61,w4,w1,w3,w2,w5,w66],[w67,w61,w4,w0,w1,w3,w2,w5],[w67,w61,w4,w1,w3,w2,w5],[w61,w4,w0,w1,w3,w2,w5,w25],[w29,w61,w4,w0,w1,w3,w2,w5],[w224,w4,w0,w1,w3,w2,w5],[w230,w4,w0,w1,w2,w5,w25],[w29,w230,w4,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_9 : LevelN true s34_T 7 s34_d_7_9 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1123 [4464389946325283889,4674617931987946388,2106574245527305723,883795916316427231,792827173048274973,1089076411280198429,12728288842771134335,832114658775217200,18000399386999512880,12722180622588601405,16115004558643826160,4465824603650444466,18032241650402647813,702733735862211901,13767487502594125835,1114624388370942820,2382967943462778335,4688629272978080564,1274998869595986708,13970680881643359070,16697295390609847481,1960265693733280528,16220588296276956127,4304088712583256243,4464390303452479730,13496070988198183493,5430034153648900955,13551080002150482251,4588599634172395007,3407873978352579771,4463421531087391928,4048583498959730789,5452488025621525707,12979376966094771167,13094136432644371252,5437943381605225652,1084711424123149083,12343140889256049330,3461900027637746445,3842660101312995147,13272025904721760171,16126142276374241772,13272014967692112979,18266845573963036124,16074512229000796173,13680339036140178515,13678756175521415931,9437344989295903483,15054321694335557405,13354263073628339667,4466652402360245172,13495885876449818853,16481043012502402251,16698737965462074144,12916134474734222256,8576610648677692491,13678506203971432919,13020297811248149691,12836170144070882267,17633092136697132508,3295330679051253053,4921250541392964932,4464989953168028852,984937755916847910,5410580123545678351,3908548335496072619,1780439038302221328,17297118071476272624,1171065911581304381,4644968189831125172,14684880789682002315,4633281592306643506,4847523255520048560,420754201022514227,4952590914863100112,6583060951214152523,13482500868188357428,17898394731618843918,2120400742719002173,14212781874708553052,8178215219450847,7887893793929507629,16014551223149362557,7866993662736350711,7367308496429375341,17981487928670674797,16105704280991245885,4842530693554228323,4704910634468997979,1084539213329144596,4463307715330112178,13719054376004292054,5431353287320526598,14540124550823371743,16193186026006514113,5448342241052461504,7887894154112558047,11280563362841070732,7196590809296719375,7196573000900078031,16106791204328562575,1674767389498937459,17682221859143256220,4906876172666451517,17405024461205749240,3680097443386443325,12773357901028242865,4464392809001105265,15441488571494753591,7173953506462603455,8349483576432915295,3461978829729401621,16102407133137695711,1107898064791535569,14317426845563698678,6980328097256502972,17779297526008100536,16623545672425070545,8822387917602924272,13958867372836239131,3106095820372899516,13602764710715575339,7767701222821654966,15846878078681136415,8349448660227948767,16102815798387793689,17417448073431710579,1043598555240289190,8192385346128164277,17677953129420575159,17874215782521489213,12805627931573122015,12418409850877306545,7758694368783575915,1966783384838196238,7731292062416048561,13020385074223205256,14724252860091380150,241937515]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_10 : List (List Nat) := [[w7,w4,w227,w0,w1,w3,w2,w5],[w228,w7,w4,w0,w1,w3,w2,w5],[w7,w306,w15,w0,w1,w3,w2,w5],[w14,w7,w15,w0,w1,w3,w2,w5],[w11,w7,w4,w15,w0,w1,w2,w5],[w7,w4,w15,w0,w1,w13,w2,w5],[w7,w4,w15,w0,w1,w2,w5,w25],[w29,w7,w4,w15,w0,w1,w2,w5],[w60,w7,w0,w1,w3,w2,w5],[w7,w37,w0,w1,w3,w2,w5],[w7,w4,w0,w1,w3,w2,w20],[w18,w11,w7,w4,w0,w1,w2,w5],[w11,w180,w4,w0,w1,w3,w2,w5],[w11,w170,w4,w0,w1,w3,w2,w5],[w11,w7,w21,w0,w1,w3,w2,w5],[w7,w21,w0,w1,w3,w2,w5],[w11,w7,w111,w0,w1,w3,w2,w5],[w11,w7,w4,w0,w1,w3,w2,w12],[w7,w4,w0,w1,w3,w2,w12],[w11,w7,w4,w0,w76,w1,w3,w2],[w7,w159,w0,w1,w3,w2,w5],[w7,w84,w0,w1,w3,w2,w5],[w7,w4,w183,w0,w1,w3,w2,w5],[w50,w7,w4,w0,w1,w3,w2,w5],[w7,w4,w0,w110,w1,w3,w2,w5],[w7,w4,w229,w0,w1,w3,w2,w5],[w463,w4,w0,w1,w3,w2,w5],[w307,w4,w0,w1,w3,w2,w5],[w307,w4,w0,w1,w3,w189,w5],[w464,w4,w15,w0,w1,w3,w2,w5],[w4,w0,w465,w1,w3,w5],[w29,w4,w0,w308,w1,w2,w5],[w4,w289,w15,w0,w1,w3,w2,w5],[w4,w15,w0,w1,w2,w12],[w4,w15,w0,w466,w1,w3,w2,w5],[w30,w4,w15,w1,w3,w2,w5],[w23,w4,w15,w0,w1,w2,w5],[w4,w467,w15,w0,w1,w3,w2,w5],[w4,w15,w45,w1,w3,w2,w5],[w4,w15,w0,w1,w57,w2,w5],[w125,w4,w0,w1,w2,w5],[w4,w15,w17,w1,w13,w2,w5],[w4,w15,w0,w80,w1,w3,w2,w5],[w23,w4,w15,w17,w0,w1,w2,w5],[w4,w70,w15,w0,w1,w3,w2,w5],[w4,w15,w0,w1,w3,w191,w2,w5],[w4,w128,w15,w0,w1,w3,w2,w5],[w60,w4,w0,w1,w3,w2,w468,w5],[w60,w4,w211,w0,w1,w3,w2,w5],[w60,w4,w17,w0,w1,w3,w2,w5],[w22,w60,w4,w0,w1,w3,w2,w5],[w4,w0,w80,w1,w3,w13,w2,w5],[w122,w4,w17,w0,w1,w3,w2,w5],[w122,w4,w0,w1,w3,w2,w5],[w4,w70,w0,w1,w3,w13,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_10 : LevelN true s34_T 7 s34_d_7_10 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 973 [12836299843207267611,3104388289929971025,17811158192714019423,8349646487374454351,8282131844761416447,18095417054756027888,13799274460158564413,17297001295436512512,12836018366124868505,3674984759618090050,4464056652343790379,3765968328733220680,3112879232590410419,3117249746406215611,4464132124369763828,12410997249461706648,17322882592711613725,13838862224016001085,18147109381623497523,14953041376365231937,665954229161546691,17551617541018850271,8349404094785329213,17695732866533621943,17297036893601774637,10655368550341987373,3098480959938555912,3108234895272116267,4464240696097324843,10655438919230021529,1050429262247671068,17767790165660469279,13260917262109342013,99062672515063552,1012176585698524656,14466888446586692575,4465811349684321233,18099398226227748634,17998857775085707180,12396226095267920445,17347229603704710111,10655386142606645565,5136161598422957022,14028715805742137387,12397894251222987450,17038242606798816299,3145550977356215532,16081078681957249806,17488676585840228259,815522533656573965,12836016866895538976,5907587331942759811,5875740519801293649,2427917645495929681,13238533095720830836,1462052586196874679,1232324600304203547,16697295390626627866,4947005399369472784,16220588631287510897,1272849228167321779,1779222573946216730,9341063100636455307,10022958751950796666,7755508696478753041,207536271565803841,1576278667441540321,12817405128136983806,1983844767010697220,1779115689318068251,17297022187922654385,16084111247110242621,7485016012183462019,4616947724354510878,798081824997775538,12721048207577789184,80506670329970160,3464212805647904784,793953272210961587,5031735615165407,409030766710770433,17343444669631082514,4818909167868522813,5404513389869271812,2164775752716453040,5405163996031769411,7340900592180923139,4464496454118334510,136823493087190900,5694210239570765438,17731761396395254264,3096997304432189,1464127324286460895,797447210282975627,11002305989953368320,1525333836781916555,1453424326940340245,10034213744523907295,12694427157733780241,14639817659754728208,3120066554145881584,11002734653706324779,1202508450395713556,4463068023752764211,13093146375957979290,11651149859948705719,3310157828021929847,16072078237308805069,12159570766667218]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_11 : List (List Nat) := [[w4,w0,w1,w3,w142,w2,w5],[w4,w469,w37,w0,w1,w3,w2,w5],[w470,w4,w37,w0,w1,w3,w2,w5],[w11,w4,w37,w0,w1,w2,w5],[w4,w37,w17,w0,w1,w3,w2,w5],[w22,w4,w37,w0,w1,w3,w2,w5],[w22,w4,w0,w1,w3,w200,w5],[w4,w17,w0,w1,w3,w2,w20],[w22,w4,w0,w1,w3,w2,w20],[w18,w4,w0,w80,w1,w3,w2,w5],[w18,w23,w4,w17,w0,w1,w2,w5],[w18,w23,w4,w0,w1,w2,w5],[w18,w4,w70,w0,w1,w3,w2,w5],[w18,w4,w0,w1,w57,w2,w5],[w4,w21,w0,w1,w3,w2,w83,w5],[w4,w21,w0,w72,w1,w3,w2,w5],[w4,w21,w0,w1,w3,w2,w12],[w4,w21,w0,w76,w1,w3,w2],[w11,w14,w4,w21,w0,w1,w2,w5],[w11,w4,w97,w0,w1,w3,w2,w5],[w4,w97,w21,w0,w1,w3,w2,w5],[w471,w4,w21,w0,w1,w3,w2,w5],[w4,w21,w17,w0,w1,w3,w2,w5],[w22,w4,w21,w0,w1,w3,w2,w5],[w4,w21,w0,w1,w19,w3,w2,w5],[w42,w4,w21,w0,w1,w3,w2,w5],[w111,w4,w0,w1,w3,w2,w12],[w111,w4,w0,w76,w1,w3,w2],[w11,w221,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w83,w12],[w11,w143,w4,w0,w1,w3,w2,w5],[w4,w0,w72,w1,w3,w2,w12],[w11,w4,w0,w285,w1,w3,w2,w5],[w42,w4,w0,w72,w1,w3,w5],[w4,w17,w0,w1,w3,w2,w12],[w22,w4,w0,w1,w3,w2,w12],[w4,w17,w0,w1,w3,w142,w2,w5],[w11,w4,w0,w80,w1,w3,w2,w5],[w11,w4,w70,w0,w1,w3,w2,w5],[w11,w4,w0,w1,w3,w191,w2,w5],[w30,w11,w4,w1,w3,w2,w5],[w11,w4,w128,w0,w1,w3,w2,w5],[w11,w4,w45,w1,w3,w2,w5],[w4,w0,w80,w1,w3,w2,w5,w66],[w67,w4,w0,w80,w1,w3,w2,w5],[w4,w0,w80,w1,w3,w2,w5,w25],[w29,w4,w0,w80,w1,w3,w2,w5],[w23,w4,w17,w0,w1,w3,w2,w63],[w4,w17,w0,w1,w3,w2,w63],[w23,w4,w106,w0,w1,w3,w2,w5],[w4,w106,w0,w1,w3,w2,w5],[w23,w4,w45,w0,w1,w3,w2,w5],[w23,w4,w0,w1,w3,w2,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_11 : LevelN true s34_T 7 s34_d_7_11 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1064 [17488087783139377328,12683054925821616445,3761643812367480757,4806390953971233859,50026890736111792,2189648682700880171,4467029729081295664,3151124458915233944,811082864218018783,1446987173846048560,18190284552648208395,1779450735498953277,4906867375745077299,6880895765377554713,4463388146570804992,3692389500589186470,8791301616569040371,16077018537009602727,792827056379515059,12013202103062442720,2089702260005187691,11808183897369392352,4513696515931965117,13420148219476705466,70436849725805280,793394256447344435,12731676929299784671,579625119040869138,307885111963938827,229687790665665280,13342946965607966219,792655845501124089,1273184584253614891,3310145774939066763,4466202896390549757,49551888204475001,16110765972963878400,12068073866397337011,2992733396447968,618083599235678219,16995418419214004326,9829957624742537995,3479943283989282923,17382555297611057920,12901407631455509309,1202534452977142452,10439063224346291083,16071854700829053618,811082865661652515,11532499573799594752,4723043610642243807,5875948691296832256,4463089309727801621,3737708830832724859,7371836649443003281,4465822369620887750,10088063933583161995,50349570248276160,15788325184934510603,1081109539762990059,12682323469456141261,18374931735203741696,17388755574228838717,17296921967280753469,14540093241486687789,12817350525877698041,432346320327097856,5958584508875448326,14187146967457051615,794484972624494072,16590686205442403824,12067958179022004320,2390190944411496928,1225173075125727492,16243159142396661760,17927620514389629105,7151149834668388373,16143998045318505439,703652976710911586,14645136211953322798,3314842887046073500,6988069808791093350,11273422452880769200,13447942049928692192,16073394491540898560,194238281238887347,49556286023089649,3678038703533397073,16078399532358808543,3737718310386536115,5842596641659895288,555032589417887916,3737718310440011216,15792734867260747993,10021731310159114475,4552562992659479985,8154764462716449200,16106566288139818795,14114117864713486259,12012103919536567985,10439180354059308812,7399953002704578227,3361573091001672886,16081296479747172876,1346858938419950531,13093566462580304657,3535663350832150711,1231929899530400555,1220549562472907743,12881384873683654840,910025531728662004,13165915510710647308,5409095573111062001,17925416232781755359,16117325272005188669,1222365220455906243,107]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_12 : List (List Nat) := [[w23,w4,w0,w176,w1,w3,w2],[w23,w4,w0,w1,w2,w5,w25],[w29,w23,w4,w0,w1,w2,w5],[w309,w17,w0,w1,w3,w5],[w185,w4,w17,w0,w1,w3,w5],[w185,w4,w0,w1,w3,w5],[w159,w4,w17,w0,w1,w3,w2,w5],[w4,w155,w17,w0,w1,w3,w2,w5],[w84,w4,w17,w0,w1,w3,w2,w5],[w273,w4,w0,w1,w3,w2,w5],[w4,w154,w17,w0,w1,w3,w2,w5],[w4,w274,w0,w1,w3,w2,w5],[w301,w157,w0,w1,w3,w2,w5],[w4,w0,w1,w57,w3,w222,w2,w5],[w4,w0,w1,w3,w222,w2,w5],[w30,w4,w0,w1,w57,w3,w2,w5],[w159,w472,w4,w0,w1,w3,w2,w5],[w473,w4,w155,w0,w1,w3,w2,w5],[w474,w4,w0,w1,w3,w2,w5],[w30,w4,w0,w1,w19,w3,w2,w53],[w30,w4,w136,w0,w1,w3,w2,w5],[w4,w136,w0,w1,w3,w2,w5],[w123,w30,w4,w0,w1,w3,w2,w5],[w30,w4,w0,w1,w3,w2,w53],[w30,w4,w0,w1,w3,w153,w2],[w292,w190,w0,w1,w3,w2,w5],[w4,w475,w0,w1,w3,w2,w5],[w476,w4,w0,w1,w3,w2,w5],[w4,w45,w0,w174,w1,w3,w2,w5],[w4,w0,w174,w1,w3,w2,w5],[w295,w4,w45,w0,w1,w3,w2,w5],[w4,w158,w45,w0,w1,w3,w2,w5],[w477,w4,w0,w1,w3,w2,w5],[w84,w150,w4,w0,w1,w3,w2,w5],[w150,w4,w0,w1,w3,w2,w5],[w84,w478,w4,w0,w1,w3,w2,w5],[w4,w277,w0,w1,w3,w2,w5],[w479,w4,w0,w1,w3,w2,w5],[w225,w4,w154,w0,w1,w3,w2,w5],[w225,w4,w0,w1,w3,w2,w5],[w480,w4,w154,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_12 : LevelN true s34_T 7 s34_d_7_12 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 1049 [17890846339345145675,16999922521324669749,16126382475295222747,17633488965823935506,3311486989616491325,12805617268913571903,7714940793448826545,13164022487669554672,16076462747189424406,4882991079013827,13020385053030859743,485484715257016758,2168784389559203504,9358930351273296360,10513686356676024606,11004995657115232350,1290575488103846369,18357761806893482000,16181629075935329341,112785604986609281,16725816618995804161,1484132374704316049,6160925077278822187,1928657335301486875,13673290805336396767,3107708309327625938,827355403023237675,1382906015461899131,16069037102271527451,50912248822412530,2107107043997099696,9062332521764719505,17350727942424465631,8419494856634851088,1959940342563953479,54863548024296513,10775877557326712837,5773149261671961945,12877282295236893525,6142985937244863988,3544713002306196149,6321285543090304347,8192968302032798533,12688929265926386103,17343485375453170500,1158191124748446579,13092261515524514066,123692520941368149,1231939136367165713,2499897377799861519,10021586551319687563,12759299044779667713,3699064668660676021,12805829071618130197,12834999253731512600,15267006190250037942,3260040160359955957,18044634890501411807,18061637785559526717,13165911403571144225,15221597003966135793,18146093258767496159,16126613970519990049,4464144612550639059,13604730945244553053,10588912211256062190,14318834954013450744,16107755147182069436,10059798385032347315,9314587740699200411,6168617585534654566,3611412278542695429,13238253828357600547,12805829071616357125,8906812899344799065,12773353354234803470,6463198751317145457,12890214723938626334,5959717321835103577,8888798712778990654,1237103625352477595,18284426588598244436,11192202359589262043,3607402590383062325,411429616734657315,1225462272554700851,3098777307591020801,13319356521875767472,1043440224181564194,2516735881464100272,12806565496205546561,11808161412066323201,4450314101453434375,2611507290288861360,12733846263362171435,8192404033529821111,6562062493433201079,3761426760446409611,1275001068624917316,10439179061088586526,3109579466317909368,5430034522365281722,1459531305282908972,13410342659604052507,910902093612190882,1226929]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_13 : List (List Nat) := [[w278,w4,w0,w1,w3,w2,w5],[w481,w4,w0,w1,w3,w2,w5],[w4,w482,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_13 : LevelN true s34_T 7 s34_d_7_13 := levelStep_fast (nl := 693) (nx := s34_x_6) (decHints s34_P 114 [12686212489053434368,13218541287196788149,12261987035443310081,13309738964918251520,5137256198694441191,2166708294062316404,5766133237598458251,13093570658982318165,4904476093856594359,93843722039729]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7 : List (List Nat) := (((s34_d_7_0 ++ (s34_d_7_1 ++ s34_d_7_2)) ++ ((s34_d_7_3 ++ s34_d_7_4) ++ (s34_d_7_5 ++ s34_d_7_6))) ++ ((s34_d_7_7 ++ (s34_d_7_8 ++ s34_d_7_9)) ++ ((s34_d_7_10 ++ s34_d_7_11) ++ (s34_d_7_12 ++ s34_d_7_13))))
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := (LevelN_append (LevelN_append (LevelN_append s34_l_7_0 (LevelN_append s34_l_7_1 s34_l_7_2)) (LevelN_append (LevelN_append s34_l_7_3 s34_l_7_4) (LevelN_append s34_l_7_5 s34_l_7_6))) (LevelN_append (LevelN_append s34_l_7_7 (LevelN_append s34_l_7_8 s34_l_7_9)) (LevelN_append (LevelN_append s34_l_7_10 s34_l_7_11) (LevelN_append s34_l_7_12 s34_l_7_13))))
def s34_x_7 := toC16 s34_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_n_7 : 693 = s34_d_7.length := by decide +kernel
def s34_d_8_0 : List (List Nat) := [[w4,w0,w1,w483,w2,w5],[w27,w4,w0,w1,w3,w2,w5],[w27,w4,w0,w1,w2,w5],[w93,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w484],[w33,w0,w39,w1,w3,w2,w5],[w7,w33,w0,w1,w3,w2,w5],[w33,w4,w15,w0,w1,w3,w2,w5],[w33,w4,w0,w1,w3,w13,w2,w5],[w18,w33,w4,w0,w1,w3,w2,w5],[w11,w33,w4,w0,w1,w3,w2,w5],[w33,w4,w0,w1,w3,w2,w5,w66],[w67,w33,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_0 : LevelN true s34_T 8 s34_d_8_0 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 863 [16366683268497422306,4264383156517426449,2531904944506548706,5906487610937767090,1306707067947132338,5436620681998783569,4476612140205194455,2235789838278337083,2318242001404370696,5409137960989899694,5894369133530968269,4580714009400042065,12897623018847673901,2460007605859050189,16342762557625144657,4774416287614772146,6582893012714590498,1231086316573894578,1663818039816426259,17379147023727452699,16623157730504220450,2191878705804701217,2572155613219791329,13178128931746866722,153160176363773555,2162328408057327247,16150536351746364753,2440969712673165329,5845110831257369454,4261004555704210001,10313839159862498018,2604244159713750568,4825711673142819694,17591044738983533343,15128120142878663377,144148298511612255,1131264491505464066,17364529086152245424,8052384662777887537,12826814701555809126,3457357894867681295,5836702504287477763,87059155717909,49553546122670124,14659763017595740171,7683756464745944304,3571214672644966,9654799173912559627,266340344646660576,226035444722237451,18136033221064073147,2309848538665844946,17295299900435927042,792827098661982160,4448291927891325920,3223282532674838459,13474963602276354351,17940846267014710319,1153549579686382258,941146789667406165,3689538857607367344,12627999955371552939,770115952802752106,5623623381870971648,16936871616955026186,4334687384088590,17831899055748724063,17294099646286339024,18082497926095962112,11588310360103453392,1098319423156040416,15056016407580987821,17802626089432360731,3030425169092061705,8138532383795970210,3232418641814277562,9705959975787324972,1953384624677828280,17802448719777427466,12249981337958394433,12]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_1 : List (List Nat) := [[w33,w4,w0,w1,w3,w2,w5,w25],[w29,w33,w4,w0,w1,w3,w2,w5],[w9,w4,w0,w39,w1,w3,w2,w5],[w9,w0,w39,w1,w3,w2,w5],[w6,w4,w0,w39,w1,w3,w2,w5],[w4,w0,w39,w1,w3,w2,w31,w5],[w7,w4,w0,w39,w1,w3,w2,w5],[w4,w17,w0,w39,w1,w3,w2,w5],[w22,w4,w0,w39,w1,w3,w2,w5],[w4,w0,w186,w1,w3,w2,w5],[w99,w4,w0,w1,w3,w2,w5],[w4,w0,w68,w39,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_1 : LevelN true s34_T 8 s34_d_8_1 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 872 [15780875537170357248,9705889475278864603,1953384624677828280,450093619772326402,18288484771006831616,14919794454441294485,12698782821746707973,5885376909735173891,8165553124009249361,12871298911823866490,15123110989852713907,13672288617002490788,9705678633354605252,1953384624677828280,15335530841617256458,2246184195517498100,2171775412301594797,2451614193356706272,11685471806076100786,2572183406535385762,727999088376615648,12732716676460818954,12019873518489624611,193094286511825438,11474611238042534898,12692184141985229297,11952618435538271011,196855473916354590,2572171319901696783,14121778464093889083,2500098135699882530,160761458609628082,11897930773740869616,266282375229273349,1302351917157065292,2171035552425589538,1349341226647925307,1460648772613985297,12961987724552878097,1302970834806444979,1230701030527800657,5859497728848634964,10316377519897530658,3324696534455099944,1347634812518904379,4262865041856156689,6130857114259558930,1229500368322181906,11534017713272855066,1230011119667190161,5913508990997840900,369947058324562213,1521160753567098117,10059787690785525840,11208223121516594453,11565600448265137673,17307333586496849240,18425773354732609584,16793354218161306404,409897797935964208,4629720072234446971,13177562226682343440,1007309403911265792,8863184251297661161,80508121239761019,1949867182162969664,13105504718433580800,137970752760262144,76876383599135230,1320203478362034706,4260990535839324337,11646608807368569777,1153253563747054049,2166250155581445023,694191915275]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_2 : List (List Nat) := [[w4,w0,w68,w39,w1,w3,w5],[w4,w0,w68,w1,w3,w2,w5],[w4,w0,w68,w1,w3,w5],[w130,w4,w0,w39,w1,w3,w2,w5],[w130,w4,w0,w39,w1,w3,w5],[w130,w4,w0,w1,w3,w5],[w485,w4,w0,w1,w3,w2,w5],[w4,w0,w39,w1,w19,w3,w2,w5],[w42,w4,w0,w39,w1,w3,w2,w5],[w4,w0,w486,w1,w3,w2,w5],[w4,w0,w288,w1,w3,w2,w5],[w160,w9,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_2 : LevelN true s34_T 8 s34_d_8_2 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 862 [17309567704729980945,1878018709999649065,9079691193232719898,72357421679641503,12686231024351420833,11529398527358275064,16180053237080568064,18308277163060571665,1231929189290087431,11574560894437364192,8897724709143425296,1252527444402967985,8020367440203553566,14920511403098852894,12759156313872052506,3319890937941286678,16073365873686027887,12761458624129800785,11664576959984831992,1232312777288126624,1779321087526559504,6134079076234211723,2472726562523390546,360659217051616517,13372600511206855653,6025555582306007480,12818657792587993156,17295234228847400192,5787219028345286713,11957057375830694480,11935951907802402896,11026340233041523173,16182887075537751707,13086151778337030278,17655523404249340761,14938538001145391525,16184127955576364679,12777522614015434369,6582874500708675861,12819198444693434641,3450041955387905809,1288062555550455984,2382422130372378878,1842271319466631457,16073348174187114891,4630000597302580321,5841515216181291028,2689230691198148881,6076576483815784533,1025504311596307456,18176340810232042021,6462966615582527939,229852599664818581,6162727576374267664,3612508000061755473,12835262236591140834,12834697452969796131,13092570714248788773,121616179148169765,5845148634757924615,14928910587183357973,4684585993563808300,2162328408461230417,4262008378564351249,1231089849930513275,1663818039816426259,482414154670006811,3355047710588789002,16342714095968068098,2207138827651392438,16146901228333447970,2162102831412899361,20817]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_3 : List (List Nat) := [[w14,w9,w4,w0,w1,w3,w2,w5],[w14,w4,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w74,w2,w5],[w127,w9,w4,w0,w1,w3,w2,w5],[w9,w4,w16,w0,w1,w3,w2,w5],[w4,w16,w0,w1,w3,w2,w5],[w69,w9,w4,w0,w1,w3,w2,w5],[w69,w4,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w71,w5],[w96,w9,w4,w0,w1,w3,w2,w5],[w9,w4,w38,w0,w1,w3,w2,w5],[w4,w38,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w5,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_3 : LevelN true s34_T 8 s34_d_8_3 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 966 [12860018287022441216,5864235036713214898,12752834053068696341,3112251410181845170,9163499182134189296,13776277597450465976,195239038543735554,17699392383566701023,17982690853093574429,2268115050118799193,12733848479010085637,2254602149750312711,8583284931591869110,2013943749452870321,10307344476983197947,12877286649712626441,12379590324515519,17295598281202600335,8939415523318841090,12725185386028004320,12101254682254183168,17507681769087344459,3106921549031066368,17734900587875589360,14798591009633722259,3098488904760149607,2163277992727589378,1153115272655274498,12695914187454398805,64088532922199282,2157511855285796898,18229446113746354328,3692389500589189888,17489816202084479019,50630498206493588,558458646036382175,932439526150419230,5329080754360426251,14985760726128198320,8970135794179710463,2236794413465150767,2157983640665333510,4268042455872560953,6421569849521255090,18229578561351130618,11033247967529267407,8045995140047500831,7057248299688919821,13339081876268059403,12378701714003850416,13055842396714368863,12733277226618859556,3527619554136535223,11664117100504281419,13219368787471190803,14915951772285874036,11664042564673204224,3389418173867613959,17343374680335088645,5405639289105068044,5860018502541182128,16406935950164095252,11606262352470680080,2168678431642009537,17378256394649157419,3159871033937349149,2168378625744875883,6563255492106166751,1564351160901139217,1954034068418138897,1264114007719113073,2170031079469025009,2166766539596963435,6393344253842510975,18228406456782716825,14419985346863165739,6210276218754928334,8022359152690061118,5932668229112519089,789812134786311090,1231072576496029781,2670136852737773397,2160072346157666386,11209764226174047675,2890733414733552523,16074108228779237163,6147742349153569969,6464175858694116911,12793337944426860373,12247908441939451416,2159120543508509153,1157743005477744619,8015871465983186639,2572594679691482402,13817502226607632641,1004856806627537176,4692926601528164774,12760863075105579329,16497020996849178551,10020820431861297633,16103779300036374801,2191873964108552385,1289913696082989025,909949913535245102,17066986687896732138,12068235927406895084,16114094876537240316,3107521928569420737,4261445439718433258,11895443660571396860,10]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_4 : List (List Nat) := [[w226,w9,w4,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w56,w2,w5],[w9,w6,w4,w0,w1,w3,w2,w5],[w9,w8,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w31,w5],[w9,w7,w4,w0,w1,w3,w2,w5],[w9,w7,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w5,w192],[w9,w4,w15,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w13,w2,w5],[w18,w9,w4,w0,w1,w3,w2,w5],[w11,w9,w4,w0,w1,w3,w2,w5],[w9,w4,w17,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_4 : LevelN true s34_T 8 s34_d_8_4 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 1029 [5114580024701334202,11636176233708796834,16865169103281462773,7111722626552865457,8622734066439075782,2160052434435557931,2171012787787672349,194555284505735739,3473123100638024159,14295183146351526579,3107519125365071911,15122839120807592507,8935743859061374498,18163174872351629072,3473167226863005856,12817872513944133123,6132635278419112626,12610838384313000625,4261445900729002756,2319295133227750370,3108082023938449182,17560215500508869298,2466633565373304698,9358324948633263602,6818976620544073214,13555270559640706900,284819700456739295,10313845352138602722,2157618936821012210,1581766138186913277,6168507751387816684,17036587407214647983,12817855781879016433,14551897660566158115,1244212053432091729,3395189319177015169,1230111107572645414,1419676091787841877,6072278454824477013,2572183337799061828,4919372661579852574,1536028842932404497,5859497728848635217,10312718345200292130,3108242588996411944,2466612648932938274,2170757372500201787,17489886536511053627,5713130530560663489,12857517813436118298,73555043710410226,10314292771711296085,5859502132848246568,12648625891540071346,5885674722093423356,2572378899940895765,12253718107973546555,17347843865955738546,4259888826294267421,1765829307157849010,1957688266529929755,11680959932020518939,13414571972489290210,2634500917280500259,11564395723205370427,17428830592813627920,3473158285009355297,4467764391659118627,15019480501605757747,841568742603482,2949870117106921986,9571127120628911,720775916757456209,2157752034347977904,3395133795998167047,7654700815525869808,169711821788335014,13406635607318786738,793673926364820960,2450805963873407232,17073902801939792675,153138033930019328,13836449897953449232,16143998045350006735,17843788430813639475,7391242350514486724,15933154987782945071,17573267907210240479,8006820282704617245,2572595525768126799,14555731826427908352,17428942655505215503,997529944370376772,4470590530199346957,784153443457499147,1316269634047970126,9509791623413469458,1244205704842174208,2389900531711126145,16077320296534511633,2454712146887516113,1783356874982945025,17766437817012844399,1226764652843]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_5 : List (List Nat) := [[w9,w4,w0,w1,w3,w2,w135,w5],[w22,w9,w4,w0,w1,w3,w2,w5],[w116,w9,w4,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w5,w66],[w67,w9,w4,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w19,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w95,w5],[w42,w9,w4,w0,w1,w3,w2,w5],[w59,w9,w4,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w5,w25],[w29,w9,w4,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w5,w310],[w311,w9,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_5 : LevelN true s34_T 8 s34_d_8_5 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 1054 [11049785888794546512,1159864378854740448,8022359152643081557,1230908046414756273,6125939183760593493,4774419534417601872,2383008235525579025,16539176083964093365,1517660046022008737,16355267948615277457,1346369877180538624,17678053610439164383,11208222887115875682,6190775985051604363,2455888967592187217,11606058819116052795,11029749900707434657,2166258541357437408,1873780088219835920,67185373205295105,18188781513315769307,1004829500944882459,17550247045443419407,11591984151098542826,12829398583986417679,743465228840221475,12876274188215760807,11721219094646798881,1536145290072559163,11596400488168354272,7748561340930513883,508655089929910811,12320425120962841098,12249978092312899807,1264131303541833740,3115349576558645657,11462983990455138545,2166258249296331855,11164723785214570719,12842895372411046673,1229759887158087955,11049785888794546512,3844936272263054128,7387032447050789715,2676582821062316056,6126391214326603605,1247782648674497106,17673608891890760705,10084321824797057069,3310239332070847826,4274668090901353888,15000920941957096718,13310873657694551125,4922798551376419001,109890329363216372,13067949813598737745,1374702809908335961,3103846490473104095,4268040325258355295,13335458646575879442,1459451261506128664,1779450725974247016,17199455544230809646,3475229724603308800,12041248799654963971,3675835145697041271,810100150365197023,215223627542933248,832607460207538690,11595647196013507074,12080635869823746528,3145666900566282975,12871298911253762783,5556880455338959795,6907355937748602298,9706580148975432892,15110069088231208632,17406267427641756164,14555667732124102173,11209764767401953216,4906608468109364971,6072377675492061617,6147872448748642116,10461287243368767066,12842899604568909211,1537163505272896339,2894555720765174129,1158053179482444305,17201702259848712572,1951256541109459216,11664781647672014714,1233927000139805153,10]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_6 : List (List Nat) := [[w4,w0,w487,w1,w3,w2,w5],[w98,w4,w0,w1,w3,w2,w5],[w175,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w488],[w7,w73,w0,w1,w3,w2,w5],[w73,w4,w15,w0,w1,w3,w2,w5],[w11,w73,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w56,w2,w31,w5],[w7,w4,w0,w1,w3,w56,w2,w5],[w11,w4,w0,w1,w56,w2,w5],[w4,w187,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_6 : LevelN true s34_T 8 s34_d_8_6 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 745 [2571731181081081058,16145779671643054651,1603616900274977,1945858866370577155,1288657787579035760,3666548371467665749,2860484482537206242,217034391979144626,17371602369915111411,6980429646111921677,4479695003404083637,54375179826213435,6980317004516371952,6129929312706526213,2603965781951383489,12851906716929954596,2671499968060226343,10367879078145536290,17565109552123356080,4282397570386489645,2441265918276145634,16582856025911526142,4500141534962865425,4261001260412334566,2441269998966084130,4767780652698492718,13844873542211396162,6272935804971905987,16301744383284194476,1426167484785827345,338335121063162654,16195276245077721871,7931647409875793073,5413361937273998126,3468580933420134576,1536061870511992867,2333721127042417126,12322449042786175746,4268043770056024799,12745011222799520514,16199779844705092403,3311466053586859185,3678040183861864177,3688448172897252531,2387508901083750576,3117104451368592305,4268886146104352555,1234614373484573243,6057651834312537393,13272447048670634308,1518299552512798962,1383468331678448421,2469453849274945877,17488087780183660129,7074578605210210984,16321658519947780831,1273458912357757875,9160936402470209,16581694189948056352,13811187448195804677,233626319671130811,12889370517569405411,2305878324177739360,50068349104697584,2513003378754171363,8897705879696252519,1166553480449492912,1974660630989258816,136021008143234016,136856616873364270]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_7 : List (List Nat) := [[w188,w4,w0,w1,w3,w2,w5],[w4,w17,w0,w1,w3,w56,w2,w5],[w22,w4,w0,w1,w3,w56,w2,w5],[w4,w0,w1,w3,w104,w2,w5],[w4,w0,w1,w3,w104,w5],[w194,w4,w0,w1,w3,w5],[w4,w0,w489,w1,w3,w2,w5],[w4,w490,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w491,w2,w5],[w14,w6,w4,w0,w1,w3,w2,w5],[w6,w4,w0,w58,w1,w3,w2,w5],[w4,w0,w58,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_7 : LevelN true s34_T 8 s34_d_8_7 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 773 [12683037188151504928,3868727848130512309,7449435439561183326,12817294146148506471,16117066048908419840,7052705408986540066,6787459049114952510,5841451307849818598,86466771783924498,17299224689278264031,10050079395295633965,13308578428246642177,293034206909497624,13051733352059535684,3310237206054064355,14695337067774497970,10439195562126762469,16166151693968676183,13382650301892330771,16073384385051952473,4026651309150391586,1233537565103046974,3310428374126629259,16578262798086365666,6563909986679856689,16238588210446014385,13116168980059065844,16073371148131723105,7714086812219544529,1006749260766592561,17298857623922248555,12744925137646776877,7341745243946946837,10326843985762182174,2189281134525750928,2189281142693224345,215648735489593827,2460005685730878179,8873694484355159011,1464884933252818866,16293515161614293857,3450353687470154674,4262008555393130032,6788531790105705339,7451031543109469457,1536077332953637403,16365557347115741670,2468573196373335653,1230013909016633922,2716266724922889493,2171776131121132155,7040945317077860323,16407372457498107934,1536211209507971760,229103223549290027,10307379483906798256,17488799735107203257,13241341785984930605,3665651576878134002,3312873475064853171,16107983858286152515,14318951471559986,49551712524246814,17812545093269244702,12292309071882584877,12731731337628184799,16191335637945614348,2458981043156495861,461849125112001328,3467854120080900272,16126033471249330208,18303168622060420402,12684300919903378182,288514063087044021,7926810816112427268,514449419]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_8 : List (List Nat) := [[w99,w6,w4,w0,w1,w3,w2,w5],[w6,w10,w4,w0,w1,w3,w2,w5],[w10,w4,w0,w1,w3,w2,w5],[w86,w6,w4,w0,w1,w3,w2,w5],[w86,w4,w0,w1,w3,w2,w5],[w6,w4,w0,w1,w3,w2,w62,w5],[w100,w6,w4,w0,w1,w3,w2,w5],[w6,w4,w46,w0,w1,w3,w2,w5],[w4,w46,w0,w1,w3,w2,w5],[w6,w8,w0,w1,w3,w2,w5],[w6,w4,w0,w1,w3,w2,w31,w5],[w6,w7,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_8 : LevelN true s34_T 8 s34_d_8_8 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 931 [68448939702022832,96809808930159362,5680012728741365,16069604197440226918,12694272962976219714,11724069256222223858,16068846428359429626,3315968787714585922,4818573083293425451,369026849696608002,4818680274969408799,3215844199555673591,8008159565850480428,11830378025389712319,10166120943352410931,15626719809309000415,13478076794673476280,2303308922135784944,17631683661641151669,17461264957036238125,217093270692115757,17344963264246671858,6580304941829290998,1094433339496119131,5971516176103298040,1087991903931260743,17810742177667662266,6848763035257069472,795819852407668491,3313441095622004591,16133351799361036229,7998569902720663378,3310152520492511247,16079590034342084693,3173365398949004130,12751644033840968672,460175326171826944,604290682075344940,17371599414384314895,4256647314065692205,13318939675064410382,7218692642096229138,7124433699315849393,12759097054637792795,16075793605374975506,16234322366779669858,12760300790115012867,1518094996093999031,647974850198051614,2167554974071984523,2166766539596963435,3312171984635163949,10059787693036068660,4925639327690594709,5849354960561340897,12921710398221246254,8277377718408109913,12849426168221458259,7796349244305390371,5841545199933478252,5937765164091125237,7377429526091206203,13272916428978706645,6393344253850037746,8587785232597455257,6147742337011000312,13362988620749239007,3311294809262966100,4818645090554797859,3310475021674187545,3616973701974354807,1905831050077081905,12948195421342326544,1781409365012722211,16658236503205114591,1189759504300159249,18307998982364758239,13092264845528600585,1303142811097463573,12786125178364105491,14250096065529819409,12774510859925335541,7716217430875181542,16079683414511509790,6065779369540121394,16301661506473181919,5220480471496056595,2532041304808998593,3310746313912127266,10965690909254966392,3311653718647800543,4282402909297492424,16730297972727681506,10583209501592504001,8133308922411816640,3310916702260896447,4919360030347866837,17363682463896056801,10309324359111682091,5848256106691765178,3535672308094186005,1249292747117703477,17488087793363399729,12842909695843492653,13535587458805218851,16301662524973064578,2694861378513219857,1004903775869252139,3108083174873359051,5273138550855152306,1850337831809970]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_9 : List (List Nat) := [[w6,w7,w0,w1,w3,w2,w5],[w6,w4,w15,w0,w1,w3,w2,w5],[w6,w4,w0,w1,w13,w2,w5],[w11,w6,w4,w0,w1,w3,w2,w5],[w11,w6,w4,w0,w1,w2,w5],[w6,w4,w17,w0,w1,w3,w2,w5],[w6,w4,w0,w1,w3,w2,w135,w5],[w22,w6,w4,w0,w1,w3,w2,w5],[w116,w6,w4,w0,w1,w3,w2,w5],[w6,w4,w0,w1,w19,w3,w2,w5],[w42,w6,w4,w0,w1,w3,w2,w5],[w6,w4,w0,w1,w2,w5,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_9 : LevelN true s34_T 8 s34_d_8_9 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 1049 [16123434991917155153,3410034107708783410,2461937529963732795,12046549858022252369,17560187307219987499,3545830067684494093,12744970500935131733,16085865207444743100,1914838640579823762,12842901414804373845,3220319178665398051,3311213082752299579,3824985227879492793,2314850346495574707,12685233200067556064,3311477048728034816,12694275296487138856,8731907394003743920,2086013389103628851,792689815700510033,17295598568915284835,12744917587974923309,4436854043261731005,17974674353437893343,17319419254321628973,2525869438034242317,12795535267293082083,8559229320900092,2086269497497202911,2189023394612719091,16071940514212938211,16149454603050446256,3099093312479560225,4268043770056880863,3714731019968254722,12685235399090811616,3311466053611757056,3310958587517462072,3675749835187871640,12697395799391931136,17437989756886749684,11736287177466645037,16069866974821430050,7651042209150928034,3407873857084673126,3310236844053159680,13812785295506202389,16089997172043534080,12610267475475742066,12752802097237446406,3313156819771731450,32922035555589961,622305013910188255,12812459904254714591,5695758371318074112,1919341711431366247,1233039476968366815,10022964613063116863,1460352849632401681,2166264483734530065,1217011097079087839,2135514686864691490,16134477655483180561,16073641799110953122,11209987585901199010,12773353244710378379,3311347785738149714,96135421941904667,4264334156106978641,2676634688356877723,6106939575984435771,17632401044394109141,2788536496487160621,13051733146690838357,16090045573647978723,5804450896970406066,13310873884739767855,3311346741002459321,96135422428443111,16094094152322471249,16092786786143436690,12889053741730582976,13487703304853728761,4268026727647748370,16145560133635683090,4904729580158421905,111215670155848321,21167024781721872,1842280873401344735,5409687447067181585,16073664905820050500,3310448311145671010,3588012037240459736,16587655802612068939,4774419534426870577,5919231237109915921,2472726562721685328,338676890147894065,6393344253848071664,9430278909209948569,9430349823096462949,3554900539342435678,47275919952524830,1004496738527105759,14871694368555666220,7041614374510292102,17297697158655580958,13897839117968732282,3314023495370791938,16367080701307314009,17564283738577039361,16365633364356557357,12685298805994368498,7554293808996552176,56812318]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_10 : List (List Nat) := [[w29,w6,w4,w0,w1,w2,w5],[w4,w0,w492,w1,w3,w2,w5],[w48,w4,w0,w1,w3,w2,w5],[w87,w4,w0,w1,w3,w2,w5],[w8,w4,w15,w0,w1,w3,w2,w5],[w8,w4,w0,w1,w3,w13,w2,w5],[w18,w8,w4,w0,w1,w3,w2,w5],[w11,w8,w4,w0,w1,w3,w2,w5],[w8,w4,w17,w0,w1,w3,w5],[w22,w8,w4,w0,w1,w3,w5],[w8,w4,w0,w1,w3,w2,w5,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_10 : LevelN true s34_T 8 s34_d_8_10 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 955 [16583972787198237542,12962360698739844642,3311081270041938420,5833499482720505734,9563512879644015375,15112059335873692383,6633233868448388292,5598243446039049487,16098448872610763487,13897916014309305490,11736200369067217140,18090833458569331919,1005727344487259149,2460131017619793484,16301662516627505700,2440969712566345217,2861953667368859058,16641083198430773339,12713785009351427397,2162102831412899361,2716200827172835665,17705253393644878651,17526934370493865005,1640118801317186605,8948073801612285009,647992465035111927,3312893264446861883,6129905065697402796,7776641224481401617,16098984731108161250,4778690199841275842,3310922940366860850,4408446597764263965,12837425506261083570,7715006138699359669,10367879440493911067,14182643764033627056,2047753894769849525,6129713706602490652,3311472642830920465,2644452988039555965,3183469615783215355,12731693437089153275,10374968850251821247,18099882219334430683,17272025830544429791,6700225595310616048,13772846649003012795,13631820003877452479,16139705861468356932,18289927309958171858,16140107200188902701,1005115114768953570,3310146742791495528,12685245742110002092,2653428720113761468,16094962588810261195,14642880710198473698,12864582869144352111,14649697171607309100,14784751023491369821,3311802549961166428,14679781825935815278,2043650461524890085,16347991177031696840,16121580592934665015,6642727820956776674,5026522255702298171,11398032063712025668,14041942226440313948,13474964405262224315,13343997175285898291,4448250275309624827,16347886725736807355,15833779840524088778,16347822559561049549,2498102173333584573,13452519129432862194,18154638173223109162,3399641867152650747,14191650688209909777,16068859600348065265,49744863931579586,6714291702186879819,18065643887630929835,12118616512809315174,18157020628071943595,16100137726566915932,3312664566075930610,1460402190303682463,17949410845240749854,16249295448086483219,16081818936462351866,1806252706609859458,12797120283583635262,16095352686456543512,1839358401082948578,4991262406371514649,5472682299281524036,5838094776864208974,5845255692043501205,5860618329685095701,17985577668825613023,16126877854051855661,30186567370704882,13168170982990267103,1983468151588634302,7721054440669017963,1139179747192304247,9836354235240495344,17438203843060961131,9707153639572708352,9706297588972002440,1006701584010297800,2054913032839530652]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_11 : List (List Nat) := [[w67,w8,w4,w0,w1,w3,w2,w5],[w8,w4,w0,w1,w19,w3,w5],[w42,w8,w4,w0,w1,w3,w5],[w8,w4,w0,w1,w3,w2,w5,w25],[w29,w8,w4,w0,w1,w3,w2,w5],[w4,w15,w0,w1,w3,w2,w31,w5],[w4,w0,w1,w3,w13,w2,w31,w5],[w18,w4,w0,w1,w3,w2,w31,w5],[w11,w4,w0,w1,w3,w2,w31,w5],[w4,w101,w0,w1,w3,w2,w5],[w493,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w494,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_11 : LevelN true s34_T 8 s34_d_8_11 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 965 [8554568997904959271,14017496787463578219,14251009635500745660,13296908791015819393,16995418875383115782,7718156474843392875,14317329629083824568,13167617906384335100,9836363423552751750,3679749987599520836,16249295392648388913,9430447567639517938,16081818913236062605,3311770597387608050,1808504322790963343,7748585101189220633,4465007131159185515,5314493322152502272,3545768121221599556,5902436756247092869,11033412829847835929,16094840384285940123,30221751742794226,13168170982990398175,6659472784084549310,9761388483317256927,12912439616928357147,14320232799854785990,13297150776091667916,17712027160434347462,13096998640584237117,16094840530582751366,14716395456572195843,13897878127140956987,8487112972952111241,13216786190942542962,6934964818043281958,2198384693353897756,30267930566898756,13168170982989419231,5434493685439774398,5556165525399655135,17420174995546890719,3312042137663047981,16747629730301942830,13897874403105867202,10353207843065957882,16409921731866254043,1213724356470640112,1172144558471164228,16121776128925831041,279115001975667392,15036864992821394936,5419150568045153034,15451814861104722931,3312922821365861887,6758598792982999577,16126279749220654396,12699581199508166915,15014259241306424784,15696118605625166597,3760815550412053817,14667959680552354909,15144245613474045899,11322785097618107097,3761706162598461789,15853761339351110045,13817289861712349657,18162440963104682971,11371657202421907679,4396590552574723039,3734501187614605488,4424385293822082973,2572595927296684722,941535189116912607,4465338754067087428,9930172270104219393,16121745170500488696,949398443528991378,15565529984284086495,937333523592789497,939845703369281744,7354285468331232011,2203915124805296374,4918467622145745297,6600442620440319417,16442991820628103515,11004987385937664901,279135482154311577,4749360833855831550,2386417317748795710,8905223646856094433,1374461096281996057,16220707498971651648,10513686598402514579,10513721782758381753,16437718506714424350,1373900359720312337,11064105265906586718,15326053082497814809,13356429546023598553,2203355462759963543,9765916945103991268,2079276131355]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_12 : List (List Nat) := [[w4,w0,w495,w1,w3,w2,w5],[w4,w54,w0,w1,w3,w2,w5],[w4,w0,w1,w129,w3,w2,w5],[w35,w4,w15,w0,w1,w3,w2,w5],[w35,w4,w0,w1,w3,w13,w2,w5],[w35,w18,w4,w0,w1,w3,w2,w5],[w35,w11,w4,w0,w1,w3,w2,w5],[w35,w4,w17,w0,w1,w3,w5],[w35,w4,w0,w1,w19,w3,w5],[w4,w0,w496,w1,w3,w2,w5],[w61,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_12 : LevelN true s34_T 8 s34_d_8_12 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 871 [2469170935131828194,4504694759171957307,12837425506261083570,7944420124360967605,4486115311703523768,8062039551362613730,4262008628608908864,4464674382382529403,4464036166589734737,6794264838777205633,2466602722548744632,15077484289793801714,4621783869832434655,16437615152614074430,2531625171335519873,17632193128949867582,17448034577353236797,4773238175387300413,2443236080151907117,16437619336935879259,9347276982278430243,12818439175591921543,18104540938222915519,12771628068562526027,12913139613016571824,12896954555951669172,16410007822589940719,2584973149568380848,17901084495838003479,4463862006434233280,4466127974091186018,138691095004425634,12741032973682330368,3692033258850148540,4374344631603637707,15905345950442009411,3220670541655862453,9384935070266891979,2728094915730542125,15191446067212431931,7867086254708429525,2584834993176303320,540630010084173,13524574929551613883,15830947893470802144,3254901531349511091,12885409522594796283,7867086041956760860,15198444239514903519,3310776789199732179,15263495027680097247,3737894508245210834,12322036917823815153,1012090558364975118,17634604325421121707,6986884086751777341,2572596397864565426,4464267953788298207,3737826351310704947,2373631108207724245,3310776789254791083,8304058110001427423,4630848587390884877,1290701400704285054,11065794277868576281,11004989791300088545,3737919787169472409,4749149787824274928,16225980463646893076,10059104811662515857,2584812421711272345,11426169311273865946,2379397405016491076,1247801748816532565,11208085173540099349,2162032734050996619,8902344858127413514,2401884478111439697,1970139370440705349,1779292462612420785,5914656852139135371,13237639903188227156,6004799917084096695,5914444922247962451,5844294995300275483,5859553741112431893,1781658199314732305,15221599615308742133,4464950785697788895,4890649976604188659,1518017745202648754,3764436105048928651,5588133364703]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_13 : List (List Nat) := [[w230,w4,w0,w1,w3,w2,w5],[w7,w4,w0,w1,w3,w2,w5,w192],[w7,w4,w15,w0,w1,w3,w2,w5],[w7,w4,w0,w1,w3,w13,w2,w5],[w18,w7,w4,w0,w1,w3,w2,w5],[w11,w7,w4,w0,w1,w3,w2,w5],[w7,w4,w0,w1,w3,w2,w5,w66],[w67,w7,w4,w0,w1,w3,w2,w5],[w7,w4,w0,w1,w3,w2,w5,w25],[w29,w7,w4,w0,w1,w3,w2,w5],[w4,w17,w0,w1,w3,w2,w5,w192],[w4,w227,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_13 : LevelN true s34_T 8 s34_d_8_13 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 1040 [17678041775769732401,1709318062537266237,5887648600265187675,1519139904256694133,5842599530646819093,5427272526127764753,12442437609820208188,12777012659750482283,16085849691246398232,5859582737185551939,1288657467882950952,1953303808862987622,1953233445312377272,9404328020600300210,17488242904685859387,13635557434867225661,9548776367537175240,94664975189725732,807233949439183697,5404522897546072287,17509264167326665523,18105560303318246461,3246527501407825857,18135427772371182303,1025462878078778541,4905211385919712143,18126756563220544897,13329603623177212989,16087948465282404575,16072278203061040597,4323540364546847696,14209722367969672243,6860660514038205267,4340640960982539000,14017785840148864828,14629167081735727907,5552361994043902813,12843189650479465439,4340640960982498083,14056732603664580924,17488535157290120531,3138793583036536125,4700698228802075452,4340385089026508820,15221586251241831816,491137610796568048,7391246722061775808,7858211673340049711,15831238680267575519,17565101572077981171,6705286797183431997,5788609028394363964,3126973626160856565,4333172292595438559,13329603622765572668,6043757673641940033,9154988498321538010,827833234761838605,13453575025735159566,16275923248718700794,16073960562423180538,3312840488610821666,17857017772321385385,4338441933354688300,30236056465830607,13668499498207147696,14296322689645735606,1979168697309759162,2259634345527809713,9830140469830216447,18145761747117706200,2515468785508205885,4376721125485556283,6178219040545720456,2918942972728227671,4340552096400948172,483776907423533228,15790814299902929674,7380234149817150315,12628640600312802220,14738177917394405055,484287305785006187,7714362060203900400,17565924430032133083,8554335822280352829,4346872161821725111,17565108125416003061,9837756675522320685,16085779397079738557,15581579765578779987,10327843820303367675,16734193394799242024,15498923182470890433,2500256531031094619,12832512339981098941,13296944438661620659,1075071525544914950,13164922672198179691,17417515120769383924,18071481608755601346,9837757775041292589,4506936435846114252,16724266878973937724,1222271147817808162,2166708301577919361,9334596700286185847,1839905237149196680,720874503077042457,11653673269554856216,11583797307017665442,16127950053230637542,12085333346030090307,7365134053858323067,13424792570472057370,16619662643655229089,7126698341174095521,487]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_14 : List (List Nat) := [[w228,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w189,w2,w5],[w4,w0,w1,w3,w189,w5],[w290,w4,w0,w1,w3,w5],[w4,w0,w497,w1,w3,w2,w5],[w4,w498,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w499,w2,w5],[w306,w4,w15,w0,w1,w3,w2,w5],[w4,w0,w308,w1,w3,w2,w5],[w14,w4,w15,w0,w1,w3,w2,w5],[w11,w4,w15,w0,w1,w2,w5],[w4,w158,w15,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_14 : LevelN true s34_T 8 s34_d_8_14 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 742 [12684237855288045600,7327492361951053237,8143638428641354598,2163011148804450075,11316975014632120331,4468106929209135327,12889335547962458598,2190967539493117552,1362365393745852488,1230017134351946215,8155598366590623504,1707245882474129454,12469895727286825307,7377432463778779880,12819323610193946211,17428677764321062513,7042800721465499408,15050901388710646046,16114194385827993787,1289889927011964003,2196578899756503263,5787094865677283814,11299776787463135066,11068951642935030246,13034084114899038694,8606992956057657889,16651304388209556258,7378499806533147427,1977384063762588515,2189285136315560679,359762069196318183,8874263573176198375,1253749153542658850,2457609087598282053,2587059949093921339,14854533063629028206,2442989647776858651,1519139217880523698,2860448967029104257,7377431905973023323,3346656002364892771,338630909790250779,5412764558245499615,13070536059682238960,2306122273547248820,46230064570845984,12778137119047432962,17645185806461061892,18098835839956213808,3467824678530972459,34627700040654880,2162575544698305403,12686714918173818353,11385300931634988801,10524346977771545567,2326954581889196255,16143998045257592907,4464398553524929713,17344734681889131398,688819893929217325,337852448041537280,2163047283913175115,16095978181340017459,819092385400514915,16096496153601768432,461865472433237059,7395022741346215582,12754559163887908026,5436475847678561028,792827831186901824,7255312622776791520,16145687138486194134,819097337985041586,1200]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_15 : List (List Nat) := [[w4,w158,w0,w1,w3,w2,w5],[w305,w4,w15,w0,w1,w3,w2,w5],[w500,w4,w0,w1,w3,w2,w5],[w4,w15,w0,w1,w13,w2,w5],[w4,w15,w17,w0,w1,w3,w2,w5],[w22,w4,w15,w0,w1,w3,w2,w5],[w4,w15,w0,w1,w19,w3,w2,w5],[w42,w4,w15,w0,w1,w3,w2,w5],[w4,w15,w0,w1,w2,w5,w25],[w29,w4,w15,w0,w1,w2,w5],[w60,w4,w0,w1,w3,w2,w5],[w4,w17,w0,w1,w3,w13,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_15 : LevelN true s34_T 8 s34_d_8_15 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 832 [12810753778242359585,6582874500708675861,12786125178364002065,7718626465416786193,1183046680365303472,342190822220843806,49551752334083249,5425431233699007262,12703335546635990630,1052444836440649200,12718165639830702480,2513326673067565188,12779908496992846129,3544633464654901527,16220583870753530113,1161385407965343855,2166759255082668512,51193282602267360,4465604765269488099,4468471461056864130,16149452928619246339,4463120221494709745,805583458324832279,4544151704469123558,792756658903056312,3760805384122389215,10380387061909763136,15609618215330648073,16083255731620458506,15451797598165205875,48728162558746127,8349668898968043791,86486692366629588,3689538857607367377,7398847943412674733,796625930391902934,13382640425435583199,576746917401237768,117106020128645258,13814074834902779057,12723577298007961076,306319546025312488,136815548699848721,4468101943387966286,3696104124793965323,289632577331786934,16070166045776937984,3696080907489971811,12703264902853897827,11208062215192980976,6922107669256441995,2176558789941198878,3310158224648252934,3345686201259212574,1947252720914457597,2188863631480959462,15437831436773491427,12689804971628240495,3691234284764096097,759407050923831371,3327579634212249760,3683503882542250815,597712437852028931,12249966915557941686,867788152065908896,201287603011663334,12733848446023175003,3124994245948137223,1761997356820545009,12817467858055815606,12732486344960433922,3313721213378760176,4494684646093302606,16370037020013158144,2188933303373348337,16071940463478637027,16126016313681142240,49670372101766003,3312806402793050847,792827073631870814,8349405925970490080,104672536476164109,801087376721993022,592841031936]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_16 : List (List Nat) := [[w22,w4,w0,w1,w3,w13,w2,w5],[w4,w0,w1,w3,w195,w2,w5],[w4,w37,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w200,w2,w5],[w4,w0,w1,w3,w2,w20],[w18,w11,w4,w0,w1,w2,w5],[w18,w4,w17,w0,w1,w3,w2,w5],[w22,w18,w4,w0,w1,w3,w2,w5],[w11,w4,w21,w0,w1,w3,w2,w5],[w4,w21,w0,w1,w3,w2,w5],[w11,w111,w4,w0,w1,w3,w2,w5],[w501,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_16 : LevelN true s34_T 8 s34_d_8_16 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 822 [12683786599238197195,4463169499043990272,243095245165297911,12051053168691113995,10376396199867900639,1459447801993279883,2382722091525966344,2175539383981991393,2189049593650544961,1707245891068039651,18316674245068906257,3739706671507813891,17360517501555817267,16358728470060813837,16081152690199854003,2328911119095062867,13093337265106529056,8897808902766702773,17594174527827228080,7451031543133509693,5624415417693831195,16069832889864155875,5624415522132460675,6787459405059239947,1230065316995917366,16361886070002310674,16077309832651346193,6563346775206663555,7197169021204764593,13147826022105735966,17316092008980225633,16359291420014243341,16302463319717850609,567698744652485599,17323164075792666096,16203672059282225213,16365649903609381046,16083206656874454645,3688976814688842371,16347785957826520544,3836502987133435386,16576393439164105190,3765063375063867157,11025067732830851124,4465890849670299904,18138392496181870696,13703873881458995396,16143998045217895391,757694394288517939,16158174431618175728,344789517138002098,15831238474578211604,4409925497476132867,15449102903956487664,73328488168264435,72225856792604816,4465891155580617796,4453547593293103224,12961535697986245600,16072647640801782538,16113896525798575747,733506197311586451,7295268321280798192,3674938052036133680,15173716773252447731,13033600297237082320,967995407909715968,12322004771009510767,12390297520184632031,8448175359692698335,2500345528117340843,16072074983909349104,18055457963169528032,4124720080215879777,1004631765418984113,16068873344010296102,6430561790935959776,15488970523947908592,792827658582929419,11564127374375621599,12322518044187692528,4268043420202831215,690141046227931138,3810101360025919392,16116990722014489395,12682148843046218643,16178405383346511626,1563031723268247732,1954016955054141819,8061754611040614161,1288062555550455984,129148911870]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_17 : List (List Nat) := [[w11,w4,w0,w1,w3,w2,w83,w5],[w11,w4,w0,w72,w1,w3,w2,w5],[w4,w0,w72,w1,w3,w2,w5],[w11,w4,w0,w1,w3,w2,w12],[w4,w0,w1,w3,w2,w12],[w11,w4,w0,w76,w1,w3,w2],[w11,w4,w17,w0,w1,w3,w2,w5],[w22,w11,w4,w0,w1,w3,w2,w5],[w11,w4,w0,w1,w19,w3,w2,w5],[w42,w11,w4,w0,w1,w3,w2,w5],[w4,w0,w80,w1,w3,w2,w5],[w4,w17,w0,w1,w3,w502,w2,w5],[w23,w4,w17,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_17 : LevelN true s34_T 8 s34_d_8_17 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 830 [11077088169501933045,16114021359580103648,4192270758329715859,4466076433807176415,4467766406791225561,11991397164791106315,12772437241924959729,18027347256327280824,17959786551735019837,5345192262883336107,16154464860018766559,50068076225364794,1442838609191382544,1288048291175666707,1707245860722643201,1188689799261041019,16090817972451482398,11559351164594952672,17294095514005937680,4464763081488505149,4463068095051726998,3341683421892445929,17299416056107213535,7196785642265592637,6967878269469208160,1004400504799691006,17502690062264634286,16073696667318053421,1004304811324994867,7594159046809026750,16646047350915325726,17343375007189835361,1661492594720269,4497569763869889503,4471424528659045127,12817278220100110344,17500841014710001664,16169612290549205445,137929777509066341,10655259458419286118,69592435883180293,18016672578711107769,13016493275844975165,3312576604603996154,792827052057419631,15411500899058791136,8349393130505674752,3847248534174397,7683141184109195275,1182544484084878694,582161722655684864,16069037568622738938,59637568658864546,13345028233745206094,1226175659371436216,9656533511796162864,12919608428836729008,5426282520403455476,12732485606983574495,12971550770974831412,4464387749562056452,11808161914308742026,7148139625799748361,1191551683339373358,307371982800337203,3508451456729103857,230528009582600011,12258220810596207371,10020827209490534369,4466290857741250833,11808274524928204680,12779908497973853690,3544633464654901527,1243528895190937073,18307609061024796948,7771592262271593216,1157724931891404769,13141803913433854750,1806242534985308342,9314594875520323865,1266637683231168672,16118000296747340057,1229721161440145315,1157724717144924383,17542610270775503678,7718624949779339325,107]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_18 : List (List Nat) := [[w23,w4,w0,w1,w3,w2,w5],[w116,w4,w17,w0,w1,w3,w5],[w4,w17,w0,w1,w3,w135,w5],[w4,w17,w0,w1,w3,w2,w5,w66],[w67,w4,w17,w0,w1,w3,w2,w5],[w4,w17,w0,w1,w3,w2,w5,w25],[w29,w4,w17,w0,w1,w3,w2,w5],[w309,w0,w1,w3,w2,w5],[w157,w4,w0,w1,w3,w2,w5],[w157,w0,w1,w3,w2,w5],[w4,w0,w1,w503,w3,w2,w5],[w4,w70,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_18 : LevelN true s34_T 8 s34_d_8_18 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 930 [16089984046556503841,12961131236464663714,6563918081133228354,1088581456582869729,4464957615335226865,572269349572385611,1811255196028821265,17373465552623951691,17920222113295336253,14284837509996989965,482180933227896576,1227215003198750991,12687074563457945073,4464392914776535316,12989575492430139499,1842272500052476997,16254020564006541342,3321705000379879809,584906726220333336,16248996840477366656,1441435076707025154,10683697763557522932,10033443830010319033,691594540055477748,4560248567184495646,2180278911276494401,7561661426304278379,12339283542986371248,990141071210830728,1979234296120475750,9836011156401948808,9430687950206173312,8190838117939577992,9347251007386819448,1220487153963285144,11808274945902134408,9705479487217168635,13672288617002490760,13292227083738609254,9259550960445465009,14745875257752070152,12136051103901615805,12735538235726303256,482785663840354542,8621889816684245983,16070729344208666907,593921033595915699,2200202531579693448,16073492774771506816,18103897357726887603,11004749786494642087,15970854356396558472,7780581819598808756,15842433061234784392,7727601601165355883,2207240698224843648,2918383730932320392,2162328408932082878,4747390500434820596,2688158492782617150,10932406275125875029,3822199240576964987,13292506359789802805,10758696467189224721,16092786801166377183,11068081612739462066,10656676230278824416,366746381743940638,882135541285255573,16000719456177112325,4749360825265686937,368804684686813502,17304237304582367493,11033398953441037101,4890926993672018320,13356435942258370590,16443174534487744151,9503751382566549554,2206006603219788862,16452910776006824341,6600325562946100867,6150676531385973083,9719986715081651509,11068081594756003867,18123575509738877919,4486123021075241533,33268416004585]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_19 : List (List Nat) := [[w4,w0,w1,w57,w3,w2,w5],[w4,w0,w1,w3,w2,w291],[w22,w116,w4,w0,w1,w3,w5],[w4,w504,w0,w1,w3,w2,w5],[w4,w505,w0,w1,w3,w2,w5],[w159,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w506,w2,w5],[w4,w155,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w507,w2,w5],[w4,w0,w1,w3,w191,w2,w5],[w4,w0,w1,w19,w3,w312,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_19 : LevelN true s34_T 8 s34_d_8_19 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 814 [6480132246488937733,17632246492324183538,16090054299039918893,10513686641642522802,16082377056724061689,69310946090742723,10788687925568373727,16806943330449865083,8680718531987447361,17700587178867704248,2191562029539118877,11069813660051206628,8350833221048353254,12961082530893784094,4922734911011503689,80642649975963284,10513654436330596609,16743980890732468489,18307397326870687249,1564351136785502722,1373903213349769595,1230630661890694931,1231929187635392795,12686606108561641952,3310182010586204678,1157718746870120891,3476849489029508624,106832378634745265,1945857417654917979,16147850575280631920,111209764792369172,1153230130404962577,3132102571142553089,818249960375982850,16071008098402300127,13142457429041459952,13192384572139301906,17305958978703535729,16071951991926959885,16081773792671564272,281410371589246763,2189577209425890800,136830309026673631,8210307359045775583,2386459070202766878,1233548589596221713,9548115304888996235,1563063951511709723,4543560383114621307,16588558661293339368,1111951171202539123,17356771186778442231,1089425116358557892,2000710833674449591,6579492948460382762,13237751520503204955,14114112140229368743,8194038615017532181,1007299920633928494,8852945174631933519,886943019518672686,16653856118422761674,1230065329880819554,1779223012134977810,9548115304840816145,12779828049330249345,4505765094410517269,16653857763468141031,1434144892630722402,17370819092489101262,1231351728949778237,11815826302195699472,6563909986679972203,3549172170435008433,3679840722553844193,12786125178179686721,1153221679360237073,1281538046002010462,4913727374149202337,550531]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_20 : List (List Nat) := [[w4,w0,w1,w3,w312,w2,w5],[w30,w4,w0,w1,w19,w3,w2,w5],[w30,w4,w0,w1,w3,w2,w5],[w508,w0,w1,w3,w2,w5],[w190,w4,w0,w1,w3,w2,w5],[w190,w0,w1,w3,w2,w5],[w4,w509,w0,w1,w3,w2,w5],[w510,w4,w0,w1,w3,w2,w5],[w4,w128,w0,w1,w3,w2,w5],[w4,w0,w296,w1,w3,w2,w5],[w4,w45,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_20 : LevelN true s34_T 8 s34_d_8_20 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 841 [1157443843461808385,1886470324430704642,12970801648143130,10041646944974135313,797436303090495867,85638968905504945,1946421471418114064,13348135044840976496,3761420553816214296,9830063207520109380,5425448937019979233,16214842581800179425,14114171547182948129,1006754292308211962,6613801565716970351,1458108493298154843,17446693628658570243,14114117895100808253,2057886365572510140,2067960439021440497,2238732384027538143,17405127290701048594,8808460332054737096,12754791208267796497,8002317171595250456,2235669140613044401,16437637135547674882,7053796117040545313,16464652135489987358,13354586134210229041,6583024036437538197,1974660630994372067,6118509727079007569,16599782120369360377,16581763323815115157,4856537493658672689,17356760059358732062,17983407804695943575,2189281712345284365,16444434657849524707,10398905818464387665,3683489177623137054,13373361558496304019,8536040268164380085,7197946521546494390,3917623603700556606,3625413934456132068,13236246127199361331,7449435774663220119,16397801857625693031,4483783170405572161,3596474230138364900,2205003848615257182,16452871193588224405,11064206655076245123,6599945769497221979,3765928841268245845,13371671596190368835,4464126912769268121,16806943328888284298,17316346194786000449,18175947712844111917,2198288803352850921,9503789324601758788,11059600125135796510,3766152987538381659,16797168251275068468,2180278911276498497,16079290196466851621,16092876453976994515,6453392123703851778,2179746477263478608,13326397131540677096,15267021710784436151,4902153573773619219,1983703152092001332,16590681144789360537,16798008678002061312,2180841861229919809]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_21 : List (List Nat) := [[w4,w0,w1,w3,w2,w297],[w4,w511,w0,w1,w3,w2,w5],[w4,w0,w512,w1,w3,w2,w5],[w4,w513,w0,w1,w3,w2,w5],[w84,w4,w0,w1,w3,w2,w5],[w4,w183,w0,w1,w3,w2,w5],[w50,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w514,w2,w5],[w4,w154,w0,w1,w3,w2,w5],[w4,w0,w110,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_21 : LevelN true s34_T 8 s34_d_8_21 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 784 [11461082613250127269,17356759844948024937,2202795809901549977,3595031877055837156,1233533167008735539,12779908496803041537,1231140053535142167,1276337794043679764,3595594414674745521,80613869481091358,93799268799750401,3683489164737710865,4853450897656595,8902344926886487569,13119337833420436913,1229502365387155297,1153504135680747019,1202760236659793666,13092301881149886947,6582856910464842504,8510502659441104355,4481108775760148086,1225293773283590161,12912697979552293041,15267023782441686770,13238255173375843078,3690055288504649648,4806585529882751771,15860321578653307871,1004374382504576463,14115137686759738303,6043597449570827773,1004314746553384573,16647205051771773887,17343375080204279345,144651054802775821,2175251118533050880,16518635259285406687,556106617481015783,1959544346040270971,3346657278538289203,16374650503095902235,137181882080767489,14410199541735170,6559413348959542107,72905434300789219,16148506279511393284,279217876687323317,6985901012497844676,4499221235673084896,17833746442828513763,1230065316995917664,1779223012134977810,1861076331133002513,1563063745354039681,16752009289439621467,4049610390210027123,12891302655808430875,14919856205996060273,13030011781657857036,4466114936270140626,16115870541277694653,1004522278948814064,3906339850524785631,17356664820329214390,11652843270667578190,2192391962057707002,17503150826366874591,11586900784602052877,3346709016749334284,4463102415681363574,877624572075172061,18266846207654888415,280918890197222973,12716766426833348382,123345840267964517,13202081423659631617,8207280840315510369,94]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8_22 : List (List Nat) := [[w4,w229,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w515,w2,w5],[w299,w4,w0,w1,w3,w2,w5],[w4,w516,w0,w1,w3,w2,w5],[w517,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8_22 : LevelN true s34_T 8 s34_d_8_22 := levelStep_fast (nl := 693) (nx := s34_x_7) (decHints s34_P 427 [11532154238120143402,278975099788004256,6558621040072839639,13094787322111048203,11862940697436232549,1947586058042175908,5652194158159333888,2193464880871251552,2190967264687059430,2193789683570381089,17366180460292573969,2191052285475417405,8352060842060748209,3898852522770675230,3970800989391717350,6155105967814063927,8905788778677359877,4928686449476983705,1958627919888335284,7589103656846562641,7609284127899247678,16662828140811379742,2714022537329057345,2191296019270620858,8910754030085370340,7162524088556566907,1978278378129868387,16437691798644699879,2180277949203824243,71281270731981287,683304376211883045,5072006896793779067,12891302644503812932,16437691186427220049,4486120251068063345,8206717904073167847,255006]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_d_8 : List (List Nat) := ((((s34_d_8_0 ++ s34_d_8_1) ++ (s34_d_8_2 ++ (s34_d_8_3 ++ s34_d_8_4))) ++ ((s34_d_8_5 ++ (s34_d_8_6 ++ s34_d_8_7)) ++ (s34_d_8_8 ++ (s34_d_8_9 ++ s34_d_8_10)))) ++ (((s34_d_8_11 ++ (s34_d_8_12 ++ s34_d_8_13)) ++ (s34_d_8_14 ++ (s34_d_8_15 ++ s34_d_8_16))) ++ ((s34_d_8_17 ++ (s34_d_8_18 ++ s34_d_8_19)) ++ (s34_d_8_20 ++ (s34_d_8_21 ++ s34_d_8_22)))))
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s34_l_8_0 s34_l_8_1) (LevelN_append s34_l_8_2 (LevelN_append s34_l_8_3 s34_l_8_4))) (LevelN_append (LevelN_append s34_l_8_5 (LevelN_append s34_l_8_6 s34_l_8_7)) (LevelN_append s34_l_8_8 (LevelN_append s34_l_8_9 s34_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append s34_l_8_11 (LevelN_append s34_l_8_12 s34_l_8_13)) (LevelN_append s34_l_8_14 (LevelN_append s34_l_8_15 s34_l_8_16))) (LevelN_append (LevelN_append s34_l_8_17 (LevelN_append s34_l_8_18 s34_l_8_19)) (LevelN_append s34_l_8_20 (LevelN_append s34_l_8_21 s34_l_8_22)))))
def s34_x_8 := toC16 s34_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_n_8 : 267 = s34_d_8.length := by decide +kernel
def s34_d_9_0 : List (List Nat) := [[w33,w4,w0,w1,w3,w2,w5],[w4,w0,w39,w1,w3,w2,w5],[w160,w4,w0,w1,w3,w2,w5],[w9,w4,w0,w1,w3,w2,w5],[w73,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w56,w2,w5],[w82,w4,w0,w1,w3,w2,w5],[w6,w4,w0,w1,w3,w2,w5],[w8,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w31,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_9_0 : LevelN true s34_T 9 s34_d_9_0 := levelStep_fast (nl := 267) (nx := s34_x_8) (decHints s34_P 931 [2861951963187376866,2886580734432846459,2604244018766410275,2482189243063674655,17356677427432135451,17447573044435336751,17389838039734501143,4282409839264214992,2879312887780020706,3396437538181029135,16078465313643897585,2242830067047735297,3188313440660700974,134865756991994654,723394190668406272,4286084733927955954,9651314227598655967,2301896996248629296,1509837256246990324,12833859976992314096,17560162768759438115,10305712845541740573,14121788968325103375,12851966163220820706,3616991225635648039,12829051379932876018,16313150427709777697,11625217667469914159,17389825199518392480,3392042940185499405,2158268422046096882,6558352093474421536,6859966386089086811,6857277574678347578,18193691824215129931,2457835617467387675,16158676040626139439,11309105952736539168,2405449115974835698,13998909417854991055,17311594740078033711,17897832465638053405,9799767505067540327,12699908722612224847,17560162914317318947,14240176346262140445,9185654182854510079,2483486645311193033,6568414823526323442,2243958243372162850,1955250966200720172,213043791906988571,16353476515719263202,4255328130964591953,7157083896176059186,16080611681476416355,4481699898868245505,7100473090663186911,2157852386749821538,16363862178047124288,16575268688037944818,3869571975413968433,4261447592554509179,3931136365330498015,6864017913960062771,2189228201238803262,9358254873276265011,4482686345914047289,3707336856356991796,4286902528055845299,2175773074226295330,3683493571373282018,5729969959870143987,14985760694688292345,13238249748835293999,2460572551863019443,16087862683712459231,10189708572453979281,17501535827089847835,134864103900640541,17839284940998648358,3067478669941442845,17454650462563372326,11473904369483591709,2160742267866827259,16078892124344847658,4262096155634283265,7154563888520754098,5248497675119548915,2157825079347651140,13236685901785670282,11105298553568910119,12858465347040304930,5157148849891913249,11664079096683578434,15716996046766349818,17879187025990131185,16301663150179831558,12817105829036314385,16089190761513883380,2963757640984766912,10511166780834061810,9404157045268955720,18338536991926121394,12330278419449294841,12842896045832532708,5022775023733788227,16081865752162317435,13106634364689796273,457655361]) s34_cfg s34_l_8 s34_n_8 rfl (by decide +kernel)
def s34_d_9_1 : List (List Nat) := [[w35,w4,w0,w1,w3,w2,w5],[w7,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w5,w192],[w518,w4,w0,w1,w3,w2,w5],[w4,w15,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w13,w2,w5],[w18,w4,w0,w1,w3,w2,w5],[w11,w4,w0,w1,w3,w2,w5],[w4,w17,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w135,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_9_1 : LevelN true s34_T 9 s34_d_9_1 := levelStep_fast (nl := 267) (nx := s34_x_8) (decHints s34_P 944 [16088069195224597060,5166890441858830001,4733075689576969652,16482648744348883742,16079805748409672738,2183770072175800769,17650765979071685096,5953500204108775908,6568431746628391855,2860832188021202747,1394601950216389087,1680326592838098771,18072715021979360135,134864378778498589,17983400152626557481,13969924307307112733,16078898512334104617,2160533612663797505,2158472722400899020,5116615996076665084,4700389885920277428,5224687798654466068,11537644203357151816,17474637677918805794,4261216374046301213,2191566226557960671,16264498384877048287,4260562677166890864,16085489775886148530,8896218242320808705,1953188294204028343,16263474017157046711,8392304479431864177,17831736760631146159,13221290560334559098,5149698185772882807,71531714409330503,2460005675769990683,4282397548905763302,155644536845377051,17388925777037362543,13547354368316997655,16083343764577185968,16079819343841328017,409883915364326081,2157359494588072415,18303155993822583744,6846659954139462941,16068873189071110097,3718552448809307393,8057145276189011715,12685444010232459270,7934762784595647984,11393534052563929843,850899077931888595,3459078908391915999,18077975768746131246,13969915484294855197,2157224298266238571,17573078679332516848,3869404749480259818,860220447524238203,13807528371495497904,12930735147027018544,2536632827541397089,8897761955742342963,3689642395125888947,16361328918811849871,16072448772641239473,2175275032495829265,14708178791679435231,1287748160687440358,212196063067450929,1233405885446227823,6787459143334670347,17428736072979965494,12696547227312860933,16097818191844113157,7562674192392326145,14924356899202335423,977029450684037750,795976178355019248,11473271062012301791,18410667987521489403,1287748434901995318,17524463759766974467,11546086979484720925,53482302867701862,4003431126521732875,6986884087431967935,8498620087448367393,10669554256659965937,4965814464179983857,10683806246805970511,10930653539908579675,1399476400405459263,206907209961975283,13290534481020657142,17383780985834802065,5688573197805334442,10085917115933804479,1014428719046560191,9911178209445101380,10016814400284398657,2157762397908322376,13781628706400262497,10232986825192844874,4746962877072513310,10513729273158584255,6577424084902405150,206934968507254708,4734941402952385359,1787716]) s34_cfg s34_l_8 s34_n_8 rfl (by decide +kernel)
def s34_d_9_2 : List (List Nat) := [[w22,w4,w0,w1,w3,w2,w5],[w116,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w5,w66],[w67,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w19,w3,w2,w5],[w4,w0,w1,w3,w2,w95,w5],[w42,w4,w0,w1,w3,w2,w5],[w59,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w5,w25],[w29,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_9_2 : LevelN true s34_T 9 s34_d_9_2 := levelStep_fast (nl := 267) (nx := s34_x_8) (decHints s34_P 956 [4701551458550936644,13093168857164235867,1954080030544053317,5886681781317269316,10885727096920822575,16499533121989210869,12653310731095711361,13182850005472377595,5193177351066295940,2386417317748795694,10683701405904088561,2157641029660250591,1370658985073146769,1438340288145972995,5328041051898225080,115142915240566265,13367149973958434289,16163733495235026424,597693714579775249,4922748825318766986,9314596973536419321,13294345393627498656,13479801364060118525,1953232896515841645,13119794055065166263,1287989823786581693,13195013681710046826,2161093118365905633,16265614132611115937,2190921347217447793,12931931807568829979,8594962856093118945,8611214479496780615,8626565327461686055,7437474295399020411,13194299159920199543,13915557370222232561,5701114837113760747,16995210724355471499,16627604274892575199,1016530255701646321,13551858889382423515,16581721462990093758,17389507903977796017,1287767677019485725,12245605837941318047,5711906767753835313,10083873994760939551,18091767869726596601,17429262597867159853,1459580740237909848,8869198979472655976,16110587605683843897,1982484629341773585,3905540357248022134,16791422673866868790,3616922794211810801,16082392611288978143,11065381528679637282,17501870157639598563,12923980610521917115,2204427884384451381,12906827538047579187,4768736153806779185,17601283600995853380,8883270774903038509,3692408395112602436,1954077503428772276,2157762178880959771,5584257524987812114,11065663003663165470,10981607558916291759,7214261110784805171,9380420999759234691,17524511301080130355,6572919522933842477,3690473068299154147,1234582204645966107,2189105737501975007,2458395347850754233,16109907061701349859,3933493098248946209,17295334699414991934,2161374552056126405,9561669611060190034,3522297710626283000,2161373482626002482,4444828677332265810,13195013681731264286,2178936136665972529,2161373497947971547,4013651979113732946,16263485493389800283,4477386384183532337,17450876222437438510,17831724745556961143,6590938320563802925,2534954050793180699,18281975290520515355,7905824916491690525,15122955706075931491,16965655726199529905,7149994233034825691,1977557126107639286,13124016924771212046,3899584504292883902,1374059058903142]) s34_cfg s34_l_8 s34_n_8 rfl (by decide +kernel)
def s34_d_9_3 : List (List Nat) := [[w4,w0,w1,w3,w2,w5,w310],[w311,w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_9_3 : LevelN true s34_T 9 s34_d_9_3 := levelStep_fast (nl := 267) (nx := s34_x_8) (decHints s34_P 167 [7602672045796226469,16081864170113459230,2191451477820150578,3333845558625415652,4747273274572223199,13005064990427034715,3766192792995044935,8612983950097522203,8896218431394117415,1974607672990463927,2440838294235362334,5196707165040983737,16979166525004848004,12806060865137810937,4938737533330529137,13194169650799057801,236667873]) s34_cfg s34_l_8 s34_n_8 rfl (by decide +kernel)
def s34_d_9 : List (List Nat) := ((s34_d_9_0 ++ s34_d_9_1) ++ (s34_d_9_2 ++ s34_d_9_3))
theorem s34_l_9 : LevelN true s34_T 9 s34_d_9 := (LevelN_append (LevelN_append s34_l_9_0 s34_l_9_1) (LevelN_append s34_l_9_2 s34_l_9_3))
def s34_x_9 := toC16 s34_d_9
theorem s34_n_9 : 32 = s34_d_9.length := rfl
def s34_d_10 : List (List Nat) := [[w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_10 : LevelN true s34_T 10 s34_d_10 := levelStep_fast (nl := 32) (nx := s34_x_9) (decHints s34_P 54 [2187467333029722127,1725511503401933691,4547425050870149951,1034556171712419316,18392667833492501119,4825711571151314920,18095215206059629339,359213865809223665,30592805575451]) s34_cfg s34_l_9 s34_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 11 := lowSearch s34_B s34_l_10 (by decide +kernel)

def T_raw : Nat := 6293705708487883724
def wit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [11, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s34_T) (V := 13) (p0 := 2) (p1 := 10) (p2 := 11) (p3 := 27) (by decide +kernel) (by decide +kernel) s34_B (by change LowN true s34_R s34_T 11; exact s34_L) h hlt

end PEqualNP.Outside.V_meta_129678__k13

theorem PEqualNP.Outside.V_meta_129678__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293705708487883724 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293705708487883724 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129678__k13.upper, PEqualNP.Outside.V_meta_129678__k13.lower⟩
