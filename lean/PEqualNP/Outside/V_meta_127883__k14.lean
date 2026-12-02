import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127883__k14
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
def s0_T : Nat := 16782920098433788136
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64,128]
def s0_QM : List Nat := [1,2,4,16]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s0_P_3 : List (List Nat) := []
def s0_d_3 : List (List Nat) := decS s0_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_3 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_2 : List (List Nat) := []
def s1_d_2 : List (List Nat) := decS s1_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 7378697629483820646
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 5 15 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s2_P_2 : List (List Nat) := []
def s2_d_2 : List (List Nat) := decS s2_W 1 [258]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_2 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 1710268055113439164
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (65280,4,[0,1,2],true) := mkSlice (w := 8) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (52428,3,[3,2,0],true) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (85,3,[1,2],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_4 : SliceProp true s3_R s3_T (2570,3,[1,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_5 : SliceProp true s3_R s3_T (8738,3,[2,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(65280,4,[0,1,2],true),(52428,3,[3,2,0],true),(61680,3,[3,1,0],true),(85,3,[1,2],false),(2570,3,[1,3],false),(8738,3,[2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_5
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(2,[]),(5,[]),(0,[]),(4,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,5,7,8,9,10,12],[0,1,6,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,128,256,512,1024,4096]
def s3_QM : List Nat := [1,2,64,2048,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 6 6 127 9 7 128 72624976668147841 9223372036854775807 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xfcfcfcfcfcfcfcfc,0xaa00aa00aa00aa00,0xa8a8a8a8a8a8a8a8,0xc0c0c0c0c0c0c0c0,0xfc00fc00fc00fc,0x5454545454545454,0xfc00fc00fc00fc00,0xf0c0f0c0f0c0f0c,0x3330333033303330,0xf8f8f8f8f8f8f8f8,0x4444444444444444,0xecececececececec],[0x5050505050505050,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xaa00aa00aa00aa,0xe8e8e8e8e8e8e8e8,0x54fc54fc54fc54fc,0xfc54fc54fc54fc54,0x3c3c3c3c3c3c3c3c,0x7070707070707070,0xff44ff44ff44ff44,0xbb00bb00bb00bb00,0x4c4c4c4c4c4c4c4c,0xff50ff50ff50ff50,0xaf00af00af00af00,0xeecceecceecceecc,0xfaf0faf0faf0faf0],[0xcceecceecceeccee,0xf0faf0faf0faf0fa,0xfcf0fcf0fcf0fcf0,0xaa88aa88aa88aa88,0x5544554455445544,0xf0fcf0fcf0fcf0fc,0xf3f0f3f0f3f0f3f0,0xfcccfcccfcccfccc,0xaaa0aaa0aaa0aaa0,0x5550555055505550,0xccfcccfcccfcccfc,0xcfcccfcccfcccfcc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xa0a0a0a0a0a0a0a0],[0xfafafafafafafafa,0xa0a0a0a0a0a0a0a,0xffaaffaaffaaffaa,0x5500550055005500,0xc0c0c0c0c0c0c0c,0x3030303030303030,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0x3300330033003300,0xf000f000f000f000,0xf000f000f000f0,0xf000f000f000f00]]
def s3_P_3 : List (List Nat) := [[5]]
def s3_d_3 : List (List Nat) := decS s3_W 2 [509021043044]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_3 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := by decide +kernel
def s3_P_4 : List (List Nat) := [[7,5,1,6]]
def s3_d_4 : List (List Nat) := decS s3_W 11 [0x9521352950213c95,0x47640d9213521353,0x850419735043e940,0x9210950216850473,554272001]
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decH s3_P_4 8 [2163249]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 11 = s3_d_4.length := by decide +kernel
def s3_P_5 : List (List Nat) := [[5,0,3,1,4,2,7,8,10,12,13,14,15,16,6,9],[11]]
def s3_d_5 : List (List Nat) := decS s3_W 41 [0xf940491340492135,0x5211a340a2134013,0x9340269135021559,0x43a21340232a4026,0xa1350215795214a3,0x42135606a2135025,0x5992135589213550,0xa9608a2135027a13,0x4213660473404213,0x1095021640421650,0x4192136021094042,0x3504213504213860,0x21ba4021aa409a21,0x50ca213502132950,0xfa40ea21350da213,0x2133950210b4021,610311902179637]
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 11) (nx := s3_x_4) (decH s3_P_5 231 [0x1010240101212120,0x2101010102020240,0x1020240210202401,0x3520510105012312,0x2140120593105231,0x2317401010642121,0x1052313520510501,0x1930979801401693,0x9312085250301202,0x4939302130105012,0x1949291340939102,0x3232121412021303,0x1424364010101021,0x1021050101013503,0x1514040457421310,4160]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 41 = s3_d_5.length := by decide +kernel
def s3_P_6 : List (List Nat) := [[5,3,0,4,1,2,11,17,20,21,22,25,26,34,6,7],[8,9,10,12,13,14,15,16,18,19,23,24,27,28,29,30],[31,32,33,35,36,37,38,39,40,41,42,43,44,45,46]]
def s3_d_6 : List (List Nat) := decS s3_W 24 [0xb5024b13502133b5,0x36b5021359502135,0x2138b507b2135021,0x3502135502137950,0x3ab50213a959b021,0x5042135021735021,0xb350213cb50213bb,0x13eb58902135021d,0x20c1350213fb502,0xc502131c59902135,8498]
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 41) (nx := s3_x_5) (decH s3_P_6 283 [0x1212121279069591,0x1212121210302010,0x9a90160199208930,0x230201020202c91b,0x1e920d9301202020,0x176200a21f920170,0x2a211a2011909208,0x1202012323029120,72340413358288912,0x6a12405a4a23a101,90424941031364730,0x3491249a3428a505,0x203490505010121,0x212120aa10414101,0x41ca30ba32093121,0x130ea1da30323141,0xb212414120fa2323,0x3219302020202010,0x303b3130502b301b,0x2315b20303014b02,2105424]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
theorem s3_n_6 : 24 = s3_d_6.length := by decide +kernel
def s3_P_7 : List (List Nat) := [[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[22,23,24,25,26,27,28,29]]
def s3_d_7 : List (List Nat) := decS s3_W 1 [8500]
set_option maxHeartbeats 0 in
theorem s3_l_7 : LevelN true s3_T 7 s3_d_7 := levelStep_fast (nl := 24) (nx := s3_x_6) (decH s3_P_7 24 [0x9291909876543210,0x9a99989796959493,245210267]) s3_cfg s3_l_6 s3_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 8 := lowSearch s3_B s3_l_7 (by decide +kernel)

def s4_T : Nat := 11240030279261002748
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1285,3,[1,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (61440,3,[0,1],true) := mkSlice (w := 12) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (8738,3,[2,3],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(1285,3,[1,3],false),(61440,3,[0,1],true),(8738,3,[2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12,15],[0,1,10,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64,128,256,512,2048,4096,32768]
def s4_QM : List Nat := [1,2,1024,8192,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xaa00aa00aa00aa00,0x5500550055005500,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0x3300330033003300]]
def s4_P_5 : List (List Nat) := [[0,2,1]]
def s4_d_5 : List (List Nat) := decS s4_W 5 [0x4160341205412044,77368463415]
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_5 23 [0x1212020101010202,1052688]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 5 = s4_d_5.length := by decide +kernel
def s4_P_6 : List (List Nat) := [[2,0,1,3,4,5,6,7]]
def s4_d_6 : List (List Nat) := decS s4_W 1 [73780]
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 5) (nx := s4_x_5) (decH s4_P_6 13 [0x7106251401320]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (240,3,[0,1],false) := mkSlice (w := 4) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(240,3,[0,1],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_3 : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := decS s5_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_3 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 13744632839234567870
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (85,3,[1,2],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(85,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,128]
def s6_QM : List Nat := [1,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_3 : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := decS s6_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_3 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 2012576792965946350
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (20560,3,[1,3],false) := mkSlice (w := 4) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(13107,4,[0,3,2],false),(3855,4,[0,1,3],false),(20560,3,[1,3],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64,128,256,512,2048,4096]
def s7_QM : List Nat := [1,16,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s7_P_5 : List (List Nat) := [[1,0,2]]
def s7_d_5 : List (List Nat) := decS s7_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_5 4 [528]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 2893606913523066920
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (170,3,[1,2],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(170,3,[1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32]
def s8_QM : List Nat := [1,2,4,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s8_P_3 : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := decS s8_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_3 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 13599952493558414524
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (85,3,[1,2],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(85,3,[1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,128]
def s9_QM : List Nat := [1,2,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s9_P_3 : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := decS s9_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_3 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12448139313584057536
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(43690,4,[1,2,3],false),(61680,3,[0,1,3],false),(65280,3,[0,1,2],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(4,[]),(0,[]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[6,7,10,11,13,15],[0,1,2,3,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,128,1024,2048,8192,32768]
def s10_QM : List Nat := [1,2,4,8,16,32,256,512,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xccc0ccc0ccc0ccc,0xf000f000f000f000]]
def s10_P_3 : List (List Nat) := []
def s10_d_3 : List (List Nat) := decS s10_W 1 [135236]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_3 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := by decide +kernel
def s10_P_4 : List (List Nat) := [[3,4,0,5,1]]
def s10_d_4 : List (List Nat) := decS s10_W 1 [2183941]
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decH s10_P_4 5 [274960]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[3,4,0,5,2,1]]
def s10_d_5 : List (List Nat) := decS s10_W 1 [135940]
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 1) (nx := s10_x_4) (decH s10_P_5 8 [1412567056]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 1702286700205554876
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (4278255360,8,[0,1,2,4],false) := mkSlice (w := 8) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (16711935,7,[0,1,4,2],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (4294901760,6,[3,2,0,1],true) := mkSlice (w := 16) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (4278190080,4,[0,1,2],true) := mkSlice (w := 24) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (3422604288,3,[4,2,0],true) := mkSlice (w := 10) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (3435921408,3,[3,2,0],true) := mkSlice (w := 18) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (167774720,3,[1,4],false) := mkSlice (w := 9) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (15728640,3,[0,1],true) := mkSlice (w := 20) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (21760,3,[1,2],false) := mkSlice (w := 8) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_11 : SliceProp true s11_R s11_T (85,3,[1,2],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_12 : SliceProp true s11_R s11_T (570434048,3,[2,4],false) := mkSlice (w := 9) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_13 : SliceProp true s11_R s11_T (2228258,3,[2,4],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(4278255360,8,[0,1,2,4],false),(16711935,7,[0,1,4,2],false),(2863311530,6,[1,2,3,4],false),(4294901760,6,[3,2,0,1],true),(4278190080,4,[0,1,2],true),(3422604288,3,[4,2,0],true),(3435921408,3,[3,2,0],true),(2863267840,3,[3,2,1],true),(167774720,3,[1,4],false),(15728640,3,[0,1],true),(21760,3,[1,2],false),(85,3,[1,2],false),(570434048,3,[2,4],false),(2228258,3,[2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_13
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(2,0,2)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(1,[]),(1,[(0,0,3)]),(1,[(3,0,3)]),(0,[(1,1,3),(0,0,4)]),(1,[(3,1,3)]),(0,[(3,1,2)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(3,[]),(0,[(0,0,2),(1,1,4)]),(0,[(2,0,1)]),(0,[(0,0,3),(1,1,4)]),(0,[(1,0,1)]),(0,[(3,0,1),(1,3,4)]),(0,[(0,0,2),(2,1,4)]),(0,[(3,0,2),(1,3,4)]),(0,[(3,0,2),(2,3,4)]),(0,[(3,0,2),(0,0,3)]),(1,[(3,1,2)]),(0,[(0,0,3),(1,1,3)]),(0,[(0,0,3),(1,2,3)]),(0,[(2,0,3),(1,1,4)]),(0,[(2,0,3),(1,2,4)]),(0,[(0,1,2),(1,1,2)]),(0,[(1,1,2),(3,0,4)]),(0,[(3,2,3),(1,1,4)]),(0,[(3,1,3)]),(0,[(1,1,3),(3,0,4)]),(0,[(1,1,3),(3,2,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(3,0,4)]),(0,[(2,2,3),(1,1,4)]),(0,[(2,1,3)]),(0,[(0,0,1),(2,2,4)]),(0,[(0,0,1),(1,2,4)]),(0,[(1,1,2)]),(11,[]),(4,[]),(0,[(1,1,2),(0,0,4)]),(0,[(3,0,1),(2,3,4)]),(0,[(3,0,1),(0,0,3)]),(0,[(0,0,3),(1,1,4),(3,2,5)]),(0,[(0,0,3),(1,2,4)]),(0,[(0,0,3),(1,1,2),(3,4,5)]),(0,[(0,0,3),(1,1,2)]),(0,[(0,0,3),(1,2,3),(3,1,5)]),(0,[(0,0,3),(1,1,3),(3,2,5)]),(0,[(0,1,2),(1,1,2),(0,0,5)]),(0,[(1,1,2),(0,1,2),(2,4,5)]),(1,[(1,1,2)]),(0,[(0,1,3),(1,2,4)]),(0,[(3,1,3),(1,2,4)]),(0,[(2,1,3),(1,2,4)]),(10,[]),(3,[(0,2,3),(2,1,4)]),(6,[]),(7,[]),(3,[(0,2,3)]),(0,[(1,2,3),(3,1,4)]),(9,[]),(8,[]),(12,[]),(13,[]),(5,[]),(0,[(1,1,2),(0,0,4),(0,1,2),(1,5,6)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,7,10,11,12,13,15,16,17,18,19,20,23,24,25,26,28],[0,1,6,8,9,14,21,22,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,128,1024,2048,4096,8192,32768,65536,131072,262144,524288,1048576,8388608,16777216,33554432,67108864,268435456]
def s11_QM : List Nat := [1,2,64,256,512,16384,2097152,4194304,134217728,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 84 84 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xaaaa0000aaaa0000,0xfcfcfcfcfcfcfcfc,0xcc00cc00cc00cc00,0x3030303030303030,0x3333000033330000,0xff000000ff000000,0x8888888888888888,0x4444444444444444,0x5050505050505050,0xffffccccffffcccc,0xaa00aa00aa00aa00],[0xfffff0f0fffff0f0,0x7070707070707070,0xa0a0a0a0a0a0a0a0,0x3333303033333030,0xa8a8a8a8a8a8a8a8,0x44cc44cc44cc44cc,0xc0c0c0c0c0c0c0c0,0xf0f00000f0f0000,0xcfcfcccccfcfcccc,0xcccccc00cccccc,0xf0f0c0c0f0f0c0c,0xb0b0b0b0b0b0b0b0,0xaaaa8888aaaa8888,0x33ff000033ff0000,0xeeeeeeeeeeeeeeee,0xeeeecccceeeecccc],[0xbbbb0000bbbb0000,0xaaaaa0a0aaaaa0a0,0xbb330000bb330000,0xf8f8f8f8f8f8f8f8,0x2222222222222222,0xcccc0000cccc0000,0xf3f3f0f0f3f3f0f0,0xe0e0e0e0e0e0e0e0,0xc0c0c0c0c0c0c0c,0x8c8c8c8c8c8c8c8c,0x5050f0f05050f0f0,0xaa000000aa000000,0xecececececececec,0xafaf0000afaf0000,0xc0c0f0f0c0c0f0f0,0xaaaa0000aaaa],[0x22aa22aa22aa22aa,0x5454545454545454,0x4c4c4c4c4c4c4c4c,0xaaaaaa00aaaaaa,0x3c3c3c3c3c3c3c3c,0x5555000055550000,0xcccc0000cccc,0xa0a0a0a0a0a0a0a,0xf0f00000f0f0,0xf0f00000f0f00000,0xfafafafafafafafa,0x8888aaaa8888aaaa,0xccccfcfcccccfcfc,0xbbbbb0b0bbbbb0b0,0x44cccccc44cccccc,0x7777000077770000],[0x55ff000055ff0000,0xcccceeeecccceeee,0x3030f0f03030f0f0,0x5454fcfc5454fcfc,0x8f8f8c8c8f8f8c8c,0x33ff30f033ff30f0,0xdcdcfcfcdcdcfcfc,0xbaba3030baba3030,0xe0e0c0c0e0e0c0c0,0xb8b8b8b8b8b8b8b8,0xeeee0000eeee0000,0xffff44ccffff44cc,0xa0a0aaaaa0a0aaaa,0x3333cccc3333cccc,0x8800880088008800,0xa0a0f0f0a0a0f0f0],[0xfafaf0f0fafaf0f0,0xc0c0ccccc0c0cccc,0x7777707077777070,0x5f5f4c4c5f5f4c4c,0xabab0000abab0000,0xff303030ff303030,0xc8c8c8c8c8c8c8c8,0x4444cccc4444cccc,0xcececececececece,0x3f3f00003f3f0000,0xfc00fc00fc00fc00,0xcfcf0000cfcf0000,0xb3b3b0b0b3b3b0b0,0xffff7070ffff7070,0x6666444466664444,0xe0e0c0c0e0e0c0c],[0x7777444477774444,0xfbfbf0f0fbfbf0f0,0x22aa000022aa0000,0x4f4f44444f4f4444,0x5f5f50505f5f5050,0xafaf8c8cafaf8c8c,0x7373505073735050,0xee00cc00ee00cc00,0xcc444444cc444444,0xbbbbbababbbbbaba,0x88888a8a88888a8a,0xcc00cf00cc00cf00,0x4545444445454444,0xe8e8e8e8e8e8e8e8,0xfcfcfc00fcfcfc,0x5050707050507070],[0x2222000022220000,0xffff4444ffff4444,0x5f5f00005f5f0000,0x8888cccc8888cccc,0xacacacacacacacac,0xdcdcdcdcdcdcdcdc,0xffff5050ffff5050,0xefefccccefefcccc,0xa2a2a2a2a2a2a2a2,0x3232303032323030,0xf0f0fafaf0f0fafa,0x3f3f0c0c3f3f0c0c,0xf3f30000f3f30000,0x5555444455554444,0x5555505055555050,0xcc000000cc000000],[0xcc00ff00cc00ff00,0xeeeeececeeeeecec,0xffffaaaaffffaaaa,0xfcfcf0f0fcfcf0f0,0x44ccfcfc44ccfcfc,0x54dcfcfc54dcfcfc,0x50dcfcfc50dcfcfc,0xf870f870f870f870,0xfc70fc70fc70fc70,0xff707070ff707070,0x1f1f0c0c1f1f0c0c,0xe0e0e2e2e0e0e2e2,0xe2e2e0e0e2e2e0e0,0xee444444ee444444,0xfa505050fa505050,0xaaaa0088aaaa0088],[0xfbf3f0f0fbf3f0f0,0x44cceeee44cceeee,0xbb33b030bb33b030,0xbb33ba30bb33ba30,0x45cf44cc45cf44cc,0xdc50fcf0dc50fcf0,0xba303030ba303030,0x3c3c00003c3c0000,0xc3c30000c3c30000,0xa8a80000a8a80000,0xb8b8babab8b8baba,0xc0c03030c0c03030,0x33ffcccc33ffcccc,0x44cc4ccc44cc4ccc,0xf800f800f800f800,0x8f008f008f008f00],[0xf8f8f0f0f8f8f0f0,0x7070f0f07070f0f0,0x6666666666666666,0x8888f8f88888f8f8,0x88888800888888,0xeeeee0e0eeeee0e0,0xe0e0eeeee0e0eeee,0xeeeeee00eeeeee,0xff222222ff222222,0xbb000000bb000000,0xeeee4444eeee4444,0xff444444ff444444,0xec00ec00ec00ec00,0xececccccececcccc,0xdfdfccccdfdfcccc,0x5a5a5a5a5a5a5a5a],[0xa0a0ececa0a0ecec,0x32fa32fa32fa32fa,0xc8c8fafac8c8fafa,0xfafafa00fafafa,0xcececccccececccc,0xaf000000af000000,0xdc50dc50dc50dc50,0xff505050ff505050,0x44cc000044cc0000,0x8800cccc8800cccc,0x54fc54fc54fc54fc,0xba30ba30ba30ba30,0x55ff44cc55ff44cc,0xaa00eeccaa00eecc,0xbb33aa00bb33aa00,0x55ff50f055ff50f0],[0xaa00faf0aa00faf0,0xeaeac0c0eaeac0c0,0xaeae0c0caeae0c0c,0x33ff22aa33ff22aa,0xc0c0e0e0c0c0e0e0,0xcc00ee00cc00ee00,0x3030323230303232,0xc0c0eaeac0c0eaea,0x3030baba3030baba,0xcc00eeaacc00eeaa,0xececfcfcececfcfc,0xa8a8fcfca8a8fcfc,0xdd55cc00dd55cc00,0xaaaa8080aaaa8080,0x3f3f30303f3f3030,0xcfcfc0c0cfcfc0c0],[0xa800a800a800a800,0x3030fcfc3030fcfc,0x2aa02aa02aa02aa,0xa8a8aaaaa8a8aaaa,0xfc30fc30fc30fc30,0xdd550000dd550000,0x8800aaaa8800aaaa,0xcc00fcf0cc00fcf0,0xa8a8a0a0a8a8a0a0,0xaa008800aa008800,0xa8a88888a8a88888,0xf0ff0f00f0ff0f0,0x44444c4c44444c4c,0xaa00a000aa00a000,0x8888a8a88888a8a8,0xcc00fc00cc00fc00],[0xececeeeeececeeee,0xcf00cc00cf00cc00,0xaa222222aa222222,0xf0fcfcfcf0fcfcfc,0xf0303030f0303030,0x8080808080808080,0x808080808080808,0x8888000088880000,0xe0e0e0e0e0e0e0e,0x2020202020202020,0xf2f2f2f2f2f2f2f2,0x202020202020202,0xd0d0d0d0d0d0d0d0,0xdd00dd00dd00dd00,0xdddd0000dddd0000,0xf4f4f4f4f4f4f4f4],[0xa0a00000a0a00000,0x3232323232323232,0xfafa0000fafa0000,0xc4c4c4c4c4c4c4c4,0xa0a00000a0a0000,0xf5f50000f5f50000,0xcccc8888cccc8888,0x3333222233332222,0xf0f0a0a0f0f0a0a0,0xf0f0a0a0f0f0a0a,0xcccc4444cccc4444,0xf0f05050f0f05050,0xddddccccddddcccc,0xf5f5f0f0f5f5f0f0,0x2a2a2a2a2a2a2a2a,0xc0c00000c0c00000],[0xffffc0c0ffffc0c0,0xfcfc0000fcfc0000,0x303000003030000,0xc0c00000c0c0000,0x8a8a8a8a8a8a8a8a,0xcf00cf00cf00cf00,0x3030000030300000,0xffff3030ffff3030,0x2222aaaa2222aaaa,0xf0f0c0c0f0f0c0c0,0xaaaa2222aaaa2222,0xf0f0fcfcf0f0fcfc,0xf0f03030f0f03030,0xa0aaaaa0a0aaaaa,0xfcfcccccfcfccccc,0xc0ccccc0c0ccccc],[0xccccc0c0ccccc0c0,0xaaaa0a0aaaaa0a0a,0xcccc0c0ccccc0c0c]]
def s11_P_4 : List (List Nat) := [[81]]
def s11_d_4 : List (List Nat) := decS s11_W 23 [0x54105bc524089ac5,0x540589a95405891a,0x5452981a5405bc89,0x5402a51a5102a54a,0x54da02a5541031d5,0xb510539cc51074c5,0x954159ba952104c7,0x9541f950b54150ba,0x5109a3b3d5109a3a,0x52103c3d521dc35c,0x51355ca952103d3d,17744714]
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_4 1 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 23 = s11_d_4.length := by decide +kernel
def s11_P_5 : List (List Nat) := [[72,81,78,79,55,74,73,85,87,75,92,89,56,82,100,86],[80,90,91,93,94,95,97,98,99,84,88,96,102,103,105,106],[76,101,104,83]]
def s11_d_5_0 : List (List Nat) := decS s11_W 60 [0x2e3d038952aa3c94,0x9410589624605896,0x60b9896794058955,0x3891a624103bc624,0x5895240389a96240,0x8955940589541d40,0x52403bc8962f3d03,0x241ea296204d0389,0x51d5241090d49659,0x2962416a51d52410,0x16a2961d62416afc,0x29ac62460291b624,0x986241000d562410,0xa6410571d5594152,0x6410590d54105291,0x1000db96410529a9,0x34a62432981a624,0x4d6241ea03a621ea,0x4110d031a6241031,0x1ea02c624124d036,0x4d03624daea03624,0xa562102a52b62413,0x96594102a5621072,0x219102a564102a50,0x102a3a62102a34a6,0x31d362402a31a624,0x1a624da02a362410,0x64107a3a964107a3,0x107ab964681d07a3,0xd0552410a0d39646,0x1d54615390962144,0x96105394a5210399,0x4105391a67910753,20838372246]
set_option maxHeartbeats 0 in
theorem s11_l_5_0 : LevelN true s11_T 5 s11_d_5_0 := levelStep_fast (nl := 23) (nx := s11_x_4) (decH s11_P_5 121 [0x600a41010101321,0x7010186043036967,0x1a61086043038169,0x1011a01041479410,0x2900a35454010410,0x2901809042969704,0x99891a9199908935,72217298371389721,0x990c9b9891012121,6569]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 : List (List Nat) := decS s11_W 60 [0x410539a964104c55,0x1f9053964105a1d5,0x74c3679210397b64,0x30a5210339cc6210,0xa967941059b6213b,0xd5109a99424139b,0xa964105b1d54105a,0x67941050b6410599,0x4108a0b641050be9,0xf930b624130ba962,0xa4954104b3a96241,0x49c94109a4942109,0x5494a5254d105526,0x5d1d5410c1d5510,0x5496410549a9641,0xc9520d109a3541f9,0x59109a3520d1064d,0x4d109a3579109a35,0x210384d56109a357,0x521b9c94210b9c95,0x521094d352103ac9,0x2103c9a962108ac9,0xf903c9621030dc95,0xd3a96103569a9621,0x621f903b4d6210a4,0xe1dfc036241fc03a,0x1b5c621dc032b621,0xb0a621c4d0352103,0xab6210f1d5521031,0x567910355c621058,0x10352ba96210d4d3,0x107ec364103ac096,2]
set_option maxHeartbeats 0 in
theorem s11_l_5_1 : LevelN true s11_T 5 s11_d_5_1 := levelStep_fast (nl := 23) (nx := s11_x_4) (decH s11_P_5 192 [0xa22a14047a3b9093,0x101c942492139b92,0x190204301d9d9190,0x92e9023f97e902d9,0x121212131313101f,0x1401091012120212,0x1303121037f92e90,0x9213032021210102,0x2135921323230305,0x103131318a203210,0x5920303132010320,0x4a134a3a5903020,0x39109a14934203a1,0xa39305a790302010,1783173269]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2 : List (List Nat) := decS s11_W 28 [0x354a86410ec3096,0xda03586403581a61,0x10735a961035cc54,0x12da9641002d5a96,0xd61022d35a964105,0x142d0b9641f90532,0x9bb524642d0b9624,0xb62403bbe4d6240b,0x210b90a5240f4d3b,0x52d5410b0d05d8b6,0x62403a62d8610309,0xd103095241015d3,0x40d641025d340d6c,0xda103090a64105b3,0x5b30a6105b3090a6,0x45d510335d095210,135306]
set_option maxHeartbeats 0 in
theorem s11_l_5_2 : LevelN true s11_T 5 s11_d_5_2 := levelStep_fast (nl := 23) (nx := s11_x_4) (decH s11_P_5 52 [0x92c9410291016a02,72753699271816323,0x214920151523152,2207648125442]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5 : List (List Nat) := ((s11_d_5_0 ++ s11_d_5_1) ++ s11_d_5_2)
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := (LevelN_append (LevelN_append s11_l_5_0 s11_l_5_1) s11_l_5_2)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 148 = s11_d_5.length := by decide +kernel
def s11_P_6 : List (List Nat) := [[81,72,78,79,74,55,80,75,56,82,76,73,54,86,90,92],[107,112,130,133,138,139,141,173,198,84,87,88,94,98,100,104],[106,108,109,111,113,123,124,125,126,140,142,143,145,147,148,152],[156,157,158,159,166,168,171,172,36,175,22,180,181,182,188,205],[206,207,209,65,64,53,89,91,93,99,102,103,105,110,114,115],[117,119,120,122,127,128,129,131,132,134,135,136,144,146,149,150],[151,153,154,155,160,161,162,163,164,165,169,170,59,176,178,184],[185,186,187,191,192,193,194,196,197,199,201,62,202,203,204,26],[208,210,211,212,213,216,219,221,222,224,68,226,227,228,229,52],[85,95,96,97,101,116,118,121,1,137,167,174,177,179,183,189],[190,60,61,195,200,63,214,215,66,67,217,218,220,223,69,225],[15,70,230,231,50,71]]
def s11_d_6_0 : List (List Nat) := decS s11_W 33 [0xa0350d524aa03896,0xaa038624aa04952a,0xa0369524aa0b9524,0xa55d0352aa07352a,0x50d896219aa0352a,0x89620350d8952103,0x8962460389624105,0x6592410389721073,0x1910389679240389,0x40389620365d8952,0x58952036989541d2,0x7389524089cb5240,0x389559240389620,0x29c95210297b5219,0x385d52475d035213,0x36c724106c496240,0xc5241036c8724610,1642550]
set_option maxHeartbeats 0 in
theorem s11_l_6_0 : LevelN true s11_T 6 s11_d_6_0 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 226 [0x64d20a0101010563,0x2120320263202021,0x2052052120a02121,0x101010103cc03201,0x301010101cc74d10,0x32a131a15349012,0x301291304931dc3,0xa592312150105039,95466278445290257,0x3503101830356929,0x3569290129153fc1,0x33a1fc510493160,0xd2931290150584d6,0x1a4d0150103a194,0x1603101010a30101,0x9201910103210120,21513542668305]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_1 : List (List Nat) := decS s11_W 54 [0x2415a296241095d5,0xb0296241ea029659,0x9524610992972413,0x92410294974104b2,0x16a2952416a02967,0x52972410291b624,0x2962410529872461,0x6794105296594105,0x10b9297241060d29,0x2987241000d36246,0x72410371d6592413,0x10390d624103291a,0xa5d62410329a9724,0x52413c0329724103,0x2415a0b962103b5d,0x15a034a6246ea036,0x15a03a621ea07362,0xd03659241ea03724,0x2415a031a7594110,0xa15a0372415a02c6,0x36241ea0309724d,0x62191ea0367924ea,0x15a08a6794110d03,0x5d036241c5d03624,0x72d62103e5d5241d,0xa7213c9ba5241039,0x2f5d103524103ba1,0x21072a3624102a56,0x2a30975924102a37,0x735219102a362410,0x246107a3782d10]
set_option maxHeartbeats 0 in
theorem s11_l_6_1 : LevelN true s11_T 6 s11_d_6_1 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 409 [0x14a04014a4601410,0x2101602340431304,0x315404015a4600d0,0x341520d410db4d14,0x6a4349213536a131,0x190137a1191030d1,0xa193a1a017934321,0x912a3139a1979018,0x15aa1915313140d1,0x89100923dc21010,0x7902103012137a03,0x108a5010132301ba,0x191ba9a8ec210259,0x47140d00d5451020,0x23153153aa869201,0x3501010139165323,0xd020104043404015,0x7412150d02414250,0xd4360d4a150260d0,0x4d0270d4010160c4,0x40415a010170d82d,0xd32120e4d290d80d,0x3407404090d31280,0x4143143401210431,0x434324241534745,0x45a0180801353143,0xd710428102316013,0xaeada3ca032303a0,0xc0ddab0d01210caf,0xe0d329930d0d3121,72623155635531424,0x6017103072132]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_2 : List (List Nat) := decS s11_W 47 [0x4107a36594107a36,0x7a99519107a3579,0x6d35481d107a3641,0xa3546107a36107a0,0x3962413b03961077,0x210799396241092d,0x9939659241099397,0x9624116d05621910,0x21052b3962416a03,0x1075396246105397,0x5390965941053962,0x9e96794105396410,0x3721910539641053,0x610b93972461000d,0x390972410b939624,0x4a6210397b524613,0x7921073397210339,0x3391a724103a396,0xc3624da103397241,0x9724108a39624104,0x4103a1d62410339a,0x3397241030d3962,0x996226d1035241f9,0x2413b0b96213b069,0x13b0736213b03696,0x3b036213b36d0362,9295931010064785]
set_option maxHeartbeats 0 in
theorem s11_l_6_2 : LevelN true s11_T 6 s11_d_6_2 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 442 [0x310f0d7316070101,0x301015a970153131,0xa970301d73131531,0x3111d03010101515,0x505603030717101d,0x1353431340130310,0x1303021d51505313,94379068520140816,0x612a0d0105d0434,0x10b9371327a01703,0xb530c952ca0417,0xa011b7071da045d9,0x140b91ea0412b018,0x1713b73d97331d73,0x4153131314b41d3,0x28902170130208fa,0x130311d209896030,0x203103103120513,0xc912015b3c90b91,0x2800b1010120b0d2,0x161d05d95b51d205,74045588456082720,0xd1bf0d28d0d2101,0x343272b31219920e,0x1751d307301931d7,0x8014191504123513,0x3131341d5313ba92,0x80654b4121534135,0x3101313131310180,0x3031013031542314,0x1305050131050501,0x18040171d0301050,81924391216]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_3 : List (List Nat) := decS s11_W 41 [0x241039b7241059b6,0x6d03624146d03679,0xd996241066d52415,0xc521099c952410d0,0x241099e0d6210997,0x4105996594105996,0x2d36241099a2d679,0x9624103a0d62410b,0x410376d659191039,0x399a9724103b1d62,0xd352103990a62410,0xd36210386d5246d0,0x362103a6d5241096,0x191f0d03621f0d07,0x3eb0a6241b6d0362,0xb6241c2d03e97210,0x79241030b7241050,0xd10735241030be97,0x4b36241e2d036d2,0xb35794104b365941,0x541e2d04b3619104,0x46104b36104bc6d3,0x21049c951074b35]
set_option maxHeartbeats 0 in
theorem s11_l_6_3 : LevelN true s11_T 6 s11_d_6_3 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 316 [0x20126b1010312031,0x14313181d0316b99,0x2315420150414153,0x391d132320202323,0x1010105021323120,0xb26b32121210a1d2,0x21031538b212317,0x21d1212032302023,0x10201210201a1d52,0x99137b5231304020,72348631789994244,0x202020201010171d,0x2121020201620120,0x4201010121218030,0x360702010712040,0xd0b1d9b12156ab9b,0x20ab35d1d05923c1,99185029258740000,0x1d20123273131026,0x230507010101015e,0x7213201201010103,0x302df1d05603230,199603]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_4 : List (List Nat) := decS s11_W 36 [0x260694952107c495,0x694909620694985,0x549621052b49621,0x7549624054986246,0x9096594105496210,0x9679410549641054,0x219105496410549e,0x60b2d362410b9496,0xb94952460b949624,0x494a621d6d035240,0x4962410c1d362103,0x624103d1d624103a,0x4108a49624102c49,0x34972410349a972,0x6d52e6d1035241f9,0x520d2103c962103f,0x109a3c9620d103c9,0x2109a35109a3c952,0xb621035c96109a34,34618518]
set_option maxHeartbeats 0 in
theorem s11_l_6_4 : LevelN true s11_T 6 s11_d_6_4 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 322 [0x303232bb0202623,0x6120215d02602026,0x313202620202020,0xb202050202306023,0xd0126012d202020c,0x7139b76051021222,0xab32eb7b3db23232,0x2012028020212321,0x6020202020101210,94617387139203586,0x72020cb101202125,0x162012102062012d,72340172857741328,0x127121b1d4321602,0x28c1d40310101232,0x1215940d1d4dbe1d,0x13fb10808060eb20,0xbe9030332d23e910,0x303e92323025d3f,0x32010f1d13030e93,0xd91d301342d100c1,0x3052d335d100c102,0xd02302131301032d,3311973630277]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_5 : List (List Nat) := decS s11_W 36 [0x52613c9526103c96,0x592103c96213c9fa,0x2103c962103c9096,0x307d52103c9e9679,0x37c6b510357c5210,0x35696216a0369610,0x6967910356965910,0x95210317d5218c03,0x521069f2d521069b,0x10369098721027d3,0x103a695210337d52,0x1057d35210347d52,0x108a695210367d52,0x377d5210369a962,0x930d5213c0369621,0x2b621f9036962106,0x62416a03a6216a03,0x416afc037216a073,0xd0362416a0361d72,2190049]
set_option maxHeartbeats 0 in
theorem s11_l_6_5 : LevelN true s11_T 6 s11_d_6_5 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 249 [0x302c20352d201c20,0xc103203c2bb3232,0x32101210204c202,0x55d2342d23101201,0x82d1372d20362d23,0x312010231312092d,0x1072310101016061,0x3132323120201320,0xc21232621605c231,0x31262631632013c2,0x6323024c12306032,0x365d262d123236fb,0x23265c72d2821012,0x2d182d2123232323,0x10101602121375d9,0x2a2d471707231010,0x10d4234010505154,0x24220d3b2d423a2d,0x42b2d1450585d]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_6 : List (List Nat) := decS s11_W 47 [0xd0358721916a036,0x38624103503d7247,0x72410303d62470d0,0x1032b1b6241dc035,0x1dc0362460351b72,0x731b6246031b624,0x5ab52191031b621,0x352b87210355c621,0x52b65910352b6210,0xc624187d03679103,0x646103509724103a,0x2410ec36241097d3,0x9410358721073587,0x1035874103509875,0x354a5210391d5219,0x1073565910735610,0xa10356410351a679,0xf9035641035a964d,0x3a7d5210350a641,0xb7d37218c073621,0x6218c0c7d362418c,0x4103d7d62413d038,0x3f7d62410e7d362,0x4a6b521008d35241,0xd03641f9036b6103,147736]
set_option maxHeartbeats 0 in
theorem s11_l_6_6 : LevelN true s11_T 6 s11_d_6_6 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 456 [0x2314060423140101,0x3232092740210303,0x9214210123203232,0x21013c2d2407420,0xd2d130c2d3295d23,0x4341321212123213,0x3126a32304304343,0x32353040a5d23232,0x1e2d232312830402,72481522645413138,0x210101d2d210101,0xf93121017b5d03d1,0x2812020201681032,0xd20202713172303d,0x2130273030327013,0x23d272730d07223d,0x601b9033d12033d2,0xd743d30730203262,0x9012c5d10143d353,0x9012101726c03200,0x8c01053d163d7c27,0x101f903212810171,0xc20cb0b1010920c9,0x2d9535212102056,0x72120209c73d2102,0x1ac7c2ac21b9aac2,0x71263d8c2102022b,0x3d72a3dbc293d83d,0x9c25cdb8b3baabc1,0x2152eb10b3d4b1bc,0x1010e2d210101015,0x3210323215021810,0x420921421043424,0x2101205423232302,0x4304324042421]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_7 : List (List Nat) := decS s11_W 39 [0x10360d62107360d6,0xd0352410328d6219,0x48d6210cbab52138,0x61910301d52410d9,0x24103bb62410d9b9,0x4603bb62460d9b96,0x46d930962403bb52,0x10d934a62413bb52,0x323d62410d93a62,0x58d62410d98a6241,0x62410d93a9724103,0x1f90d93724168d03,0xb9862410b98b624,0x78d5211d10b95241,0xb952107b95210b9,0x8b64610b0d362191,0x211d108b54610b0d,0x24108b09621078b5,0x261037b6219108b5,0x61032c72410388d6,0x10309624605b3624,406]
set_option maxHeartbeats 0 in
theorem s11_l_6_7 : LevelN true s11_T 6 s11_d_6_7 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 271 [0x302302010202050,0x260171010560202,0x32026031d5d0102,0xd46030e5d2323202,0x40c3d20302f5d0c3,0x26d216d0260206d0,0x2023232020206260,0x260260170202020,0x2323232323231712,0x230232323232323,0x4089302023010213,0x2c51254232023213,0x3021d3d2121523c,0x230323072132012,0x32307236d320123,0x3020602062020206,0x323202623012020,0x394303121601043,61155065874]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_8 : List (List Nat) := decS s11_W 40 [0x410a8d52610398d6,0x61030a626103ab62,0x33d1035210352d52,0x23d0972403bb8619,0x6594121d03624103,0x210387b62b8d1038,0x941ca38621034a86,0x103a86241033a875,0x910386240381a624,0x386241032c87591,0xa8619103098624da,0x352c0d1038624108,0xa621038ab62c0d10,0xb621c8d035210380,0x7921037b65921037,0x103d8d521037bfb6,0x34adb510ca34a52,0x21073a5210739c61,0x21075b36210743d5,0x5210753d521078a5,9296622439695308]
set_option maxHeartbeats 0 in
theorem s11_l_6_8 : LevelN true s11_T 6 s11_d_6_8 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 326 [0x1201212301202030,0x1c2020302012020,0x2828240d3d20392,0x206043406320e3d2,0x3043034043240410,0x4202012321300901,0x6c02092091424101,0x3212101742040424,0xd214214041709260,0xc092ba40424209f3,0x46d2424028404047,0x4241030321190101,0x404d0404048c0920,0x4232321341710403,0xc208183042034043,0x9312103013004d81,0x910404040403020f,0x1021812102010100,0x320090102092025b,0x302014d201210131,0x2152520215450390,0x261d452021202153,0x2429c092810173d]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_9 : List (List Nat) := decS s11_W 42 [0x213c0736210e8d35,0x521f973521f90736,0x62410f8d521780d3,0x91039c621063d39c,0x340d521ca30a521,0x9d524103a62d641,0xa559103ab52103a,0x7410340d09659103,0x1030964105b309db,0x9621073d5b3619da,0x19105b3619105b30,0x3090a52103090a62,0x3090a510309ab521,0x329d5241019d510,0x3d036210c030a641,0xd624183d08a62418,0x108a49d524108a39,0xda97241002d3a972,0x1022d3a962410312,0x9d362413c0359d72,0x724179d036213c06,0x332d7241f9080d3,0x621f989d036241f9,0x103e90a62191f903,2]
set_option maxHeartbeats 0 in
theorem s11_l_6_9 : LevelN true s11_T 6 s11_d_6_9 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 284 [0x2341309232345212,0x56d041250215215,0x66d2401641830401,0xf3d2127121040206,0x8076d080808024c1,0x524d040624d24180,0x4d14204186d21212,0x4104013121241523,0x2154d24121244d1,0x821418042054d241,0xd18014d96d010101,0x1813232121044d34,0x7154204717121212,0x1275132314154234,0x83d03142a6d15714,0x93d096925140a982,0x3232324a3d092850,0x1412b6d045309215,0xb3d4121215420154,0x2824214212124515,582818540820513]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_10 : List (List Nat) := decS s11_W 4 [0x210399d5210f1d35,0xd030a62a9d1030a6,8633]
set_option maxHeartbeats 0 in
theorem s11_l_6_10 : LevelN true s11_T 6 s11_d_6_10 := levelStep_fast (nl := 148) (nx := s11_x_5) (decH s11_P_6 28 [72340174985622224,0x8030202020c6d202]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6 : List (List Nat) := ((((((((((s11_d_6_0 ++ s11_d_6_1) ++ s11_d_6_2) ++ s11_d_6_3) ++ s11_d_6_4) ++ s11_d_6_5) ++ s11_d_6_6) ++ s11_d_6_7) ++ s11_d_6_8) ++ s11_d_6_9) ++ s11_d_6_10)
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_6_0 s11_l_6_1) s11_l_6_2) s11_l_6_3) s11_l_6_4) s11_l_6_5) s11_l_6_6) s11_l_6_7) s11_l_6_8) s11_l_6_9) s11_l_6_10)
def s11_x_6 := toC16 s11_d_6
theorem s11_n_6 : 419 = s11_d_6.length := by decide +kernel
def s11_P_7 : List (List Nat) := [[81,78,72,79,74,55,26,18,54,80,1,75,22,56,57,53],[36,52,19,76,29,27,43,68,82,42,20,84,160,58,34,61],[63,400,44,69,21,48,494,86,87,96,109,110,118,121,123,127],[128,129,130,132,134,141,171,179,181,182,183,185,59,187,188,189],[190,191,192,193,195,196,197,200,201,227,228,232,252,260,261,262],[35,264,265,266,267,268,269,270,271,272,274,275,282,286,303,306],[307,313,343,350,353,354,355,356,357,359,360,37,38,39,390,397],[399,401,416,429,433,436,447,14,465,470,70,47,77,50,85,88],[89,90,92,93,94,95,97,98,99,100,103,104,105,106,107,108],[113,114,115,116,117,119,120,122,2,124,125,126,131,133,135,136],[138,140,142,143,28,144,145,146,147,148,149,150,151,152,153,154],[155,156,161,162,164,165,166,167,168,169,170,172,173,174,177,178],[180,186,198,199,202,203,205,206,208,209,211,212,213,214,216,217],[218,219,222,223,224,225,226,229,230,234,235,236,237,241,242,244],[245,246,247,248,249,251,253,256,257,258,259,263,277,279,281,283],[284,293,294,295,296,297,298,299,300,301,304,8,305,308,310,311],[315,319,320,322,323,324,325,326,327,331,332,334,337,338,340,341],[342,345,346,347,358,361,362,363,364,365,367,40,370,375,376,378],[379,382,384,385,386,387,389,391,392,393,394,395,396,398,402,404],[405,408,409,410,411,412,23,413,414,415,419,420,422,425,427,428],[430,431,432,434,435,437,440,441,443,444,445,448,449,450,451,51],[452,453,454,456,458,459,460,461,463,464,466,46,469,71,472,473],[474,475,476,477,478,479,480,482,483,497,498,91,101,102,111,112],[137,139,157,158,159,30,163,31,175,176,184,194,3,204,207,210],[215,32,220,221,231,233,238,239,240,243,33,250,254,255,273,276],[278,280,285,287,288,289,290,291,292,302,10,309,312,314,316,317],[318,321,328,329,330,333,335,336,339,344,348,349,351,352,366,368],[369,371,372,373,374,377,380,381,11,383,388,41,403,406,407,417],[418,421,423,424,426,438,439,442,446,15,455,457,462,467,468,45],[471,481,484,485,486,487,49,488,489,490,491,492,493,495,496,499],[500,501,502]]
def s11_d_7_0 : List (List Nat) := decS s11_W 18 [0x103c9d6241029ba6,0x329624aa10329724,0x3524aa103624aa0,0x89724103d9d624aa,0x2403298962410329,0x6240389524103896,0x103e9d621032950d,0x5a0296241036c624,0x9496241099296241,9292424432206082]
set_option maxHeartbeats 0 in
theorem s11_l_7_0 : LevelN true s11_T 7 s11_d_7_0 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 282 [0x3020289302020219,0x250202020269102a,0x202026953d0892a0,0x1015912ea1012020,0x971691310fa10169,0x6973dea0163d2016,0x22e5106983dfa102,0x310269106993d169,0x23a3d02a30509210,0xd05092692a202020,0x73890313250289b3,0xd3d300bc3d32313,0xb304d2f3d35e3d,0x8914d0242e332e89,0x54d08944d34d24d5,0x3d1022b1b08964d2,0x10202020b3da3d25,0x1202807062e3052e,0xd074d27282321202,0xb4d0a4d202594d84,0x59209024202c4d3b,0x4b020d4d29921232,0xa0ea10e4d2050253,0xf4d09025b374d01,0x2092b0214d3073d1,8224]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_1 : List (List Nat) := decS s11_W 18 [0x41029cb624105296,0x329872461032972,0x329721073296241,0x7792410329759241,0x91032962410329fb,0xa073624615a03721,0x97592415a037215,0x6241ea0362415a03,0x4110d03624103f9d,0x3e97792415a0372,147802]
set_option maxHeartbeats 0 in
theorem s11_l_7_1 : LevelN true s11_T 7 s11_d_7_1 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 385 [0xd05d24dc3d219262,0x9b8b257b6b025d15,72622969893041616,0xb4b084d1080100b3,0x902a9209036b02a,0x2a92009302345d03,0x3094d103390fa30,0x83d10f4d09bb037b,0x2050501b44dd3d5,0x90490154de3d0105,0x8b2023b055da90a,0x232025065da932bb,0x92a9249212f3d321,0x250a99b5b24272ea,0x382e23253275da90,0x1232352085d32032,0x93d102353423123,0xa4d26cb2764d04d,0xd3434095d4020202,0x4304801010c941a5,0x10501d5dc5d0b5d0,0xf5d40e5d293b0545,0x20b94106d4490101,0x426d2090f9016d43,0xd404009336d26402,0x93c4d09064250146,0x46df5d0d5da5d30c,0x1313166d56d32313,0x4020b92192131313,0xd2827232106d2530,0x3156d34086d29476,0x31392e4176d44931,0xa2e3232040304042,38625485214500]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_2 : List (List Nat) := decS s11_W 18 [0x1030ad621915a036,0x32ad6241ad103624,0xba62413ad0362410,0x2410372d6214ad03,0x1039ba62415ad036,0x3ba7210369ba624,0xba6241038ba72461,0x75924103ba721073,0x3bafb77924103ba,0x1036219103ba6241,149165]
set_option maxHeartbeats 0 in
theorem s11_l_7_2 : LevelN true s11_T 7 s11_d_7_2 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 236 [0x20102b2e070166d0,0x21025327283c9324,0x3501302127181359,0x212b920202028090,0x102540403a272823,0x23a03b4d02807030,0x20202070b5d09024,0x14301402020996d0,0x240904024041080,0x94230439030401,0x20505050c2e04034,0x202012104901450,0x31324250a6d43402,0x4042420421212492,0x2123452423032542,0x32027d2e02020243,81924395801]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_3 : List (List Nat) := decS s11_W 19 [0x82d4103524102a36,0x64107a3524107a36,0x2410539624109939,0x1073396246103397,0x3909759241033972,0x7792410339724103,0x91033962410339e9,0x3997241099eb621,0x9b72413b0362413b,0x6241039b62410399,605042605]
set_option maxHeartbeats 0 in
theorem s11_l_7_3 : LevelN true s11_T 7 s11_d_7_3 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 413 [0x6d3032313031b6d3,0x619f6d3e6dd6d0c,0x2192616e2e07d031,0x317d04a723212021,0x4a37d2327d20db25,0x4a3f2e20db247d19,0x32367d4a357d003e,0xfb77deb347d2399,0x6d19213e191c350c,0x29303a22c290196b,0x5c3c34c087d3c32,0xc9c28c2937c56c29,0x10845d23e30303ca,0xcccbc0357d17d010,0xe09022923dc03034,0x5007d1c6d0107033,0xc3a7d5cfb97d067d,0x291010490d6d105e,0x9320fc6c290c02db,0x255d02090090b7d2,0x6d10093c7d20203a,0x20dc7c202026052e,0x27d2913134932320,0x7d8c293443e29313,0x902923e7d290ec3d,0x8df7d23253e32302,0xc532321352323200,0x60763ef6d0102329,0x632292ac1c037d20,0x53218d3232021231,0x28d2eb020d4d2532,0x2c938d030eb32059,90956156893737027,0xd243514142c9773e,0xd3230232c920c958,0xd020103010203268,0x90288d35083e0378,618282604903968]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_4 : List (List Nat) := decS s11_W 19 [0x1c109962410392d6,0x6999521036999624,0x99cb624105996210,0xfa72461039972410,0x7210739962410399,0x399db7592410399,0x9967924103997241,0x862461c036219103,0x62410d0d36241c03,0x21c10736241038ad,155089645719]
set_option maxHeartbeats 0 in
theorem s11_l_7_4 : LevelN true s11_T 7 s11_d_7_4 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 286 [0x531377d23120a3e2,0x199131a8d98d3232,0x23219323232038d2,0x8d9921968d18d399,0x8d2621212313c8db,0x531329921d8d2197,0x202993e8d10d00d2,0x13132134b1043253,0x131f8d3135131313,0x5048d51031013010,0x20453105351fb599,0xd21210c2b3e121,0x3e202520d1212131,0x512020152123020c,0x13209d121388d420,0xd23519d1021310d2,0xd2310299211c2058,0x6910139d01020d29,0x30691a8d0903031,0x101039d102010807,0x1010120708013090,0x1210d3e170109010,0x61251010e3e09202,32]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_5 : List (List Nat) := decS s11_W 18 [0x91c1036249ad1036,0xaad36241f0d03621,0x3624103bad62410,0x6241049eb624cad1,0x21073eb6210369eb,0x1c2d036219103eb6,0xd41035241030b624,0x104b3524104b36d2,0x4105496210694954,156246428018]
set_option maxHeartbeats 0 in
theorem s11_l_7_5 : LevelN true s11_T 7 s11_d_7_5 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 259 [0x281712125121192,0x3449d313f3e17101,0x103213059d315837,0x513212121004e230,0x992131313198d312,0x315049d512323131,0x90269d1212059d21,0x3201080702010301,0x80708930109079d4,0x9d99d30389d02010,0x4eb9d0310619090a,0x2312024e21926161,0x30d20c9d253105a7,0x34e2e4d195ad9d23,0x3e9d044e5a330d20,0xa1999191a19f9d5a,0x50d340d101ad0ad1,0x19619589d1960d10,0xd1a2ad031202290,0xa0d70d90d380d107,0xe0dd0d1c0d5b0d10,0x180f8d13070df0d,0x30101001d130e9d1,77840]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_6 : List (List Nat) := decS s11_W 18 [0x2403498624603496,0x2410349721073496,0x3497241034909759,0x2410349e97792410,0x2103c95219103496,0x62103569621037c5,0x10d936962103696b,0x369fa6261036962,0xca36962103698621,97998326030864]
set_option maxHeartbeats 0 in
theorem s11_l_7_6 : LevelN true s11_T 7 s11_d_7_6 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 342 [0x80d40d21d11d54e0,0x309389309010903,0x1050764e0990d50d,0xa0d0101af9d50b9d,0xc9d2914901013ad,0x4adb0d291074e101,0x20284e0209010120,0x2605200931205ad,0x99d432010c0d60d2,0x29135b230d291493,0x6ad103131031dd0d,0x3107ad13109d3130,0x1e0d213212a9d79d,0xd2060794e0201213,0x780831f0d01a10d9,0xd4ec4eb4ea4e41d3,0xb8d396d2b0f4ee4e,0xbadaad9ad8ad0ad,0xdfad3eaddad03cad,0x97105e41d098280b,0x31bd51d21adc8d30,0x8ad2b922bd121231,0x19219231203bd51d,0x7115e71d61d23102,0x1211bd9ad2104bd2,0xd181030201303012,0xd101025e17badaa,0x91310119105bd124,0x310109cad016bd01,0x393393231313735e,0x1d07081d101050d3,0xade9491202301024,0xd1261d1045e1e91d,1241263968379]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_7 : List (List Nat) := decS s11_W 17 [0x369096210369db6,0x3696210c0369621,0xe96210369fb67921,0x62416a0357210369,0x41035e0d72416a03,0xd1035724103e0d62,0x1b72470d10362470,0xb6241031b6241035,0x72410d9357210352,38146101]
set_option maxHeartbeats 0 in
theorem s11_l_7_7 : LevelN true s11_T 7 s11_d_7_7 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 408 [0x5e210109010755e0,0xd279ead232121276,0x13132320281d1060,0x1323275e17fad149,0xd10119108bd1271d,0x131310abd3785e9b,0xbd210cbdbbd21913,0xbdb9292292021210,0x292529219292292d,0x5d2290629253132,0x206ebd22c02015d,0x90402b93bd02022c,0xe14395e242b9fbdf,0x20142b97b5e034a5,0x1902b920b90cd245,0x292292026052310,0x3010229202920209,0x205d8d0190107080,0xa132292292090229,0x1cd1219122922926,0x23261251212c5e10,0x2cd16a101612123,0xe319316a716ad5e1,0xd2329229263520e5,0x292534cd2923233c,0x931373830f5e3232,0x235126cd5cd25d31,0x51d06e91d28237cd,0x2ad87d3cd2120dbd,0x2901acd9cd28cd10,0x1902303020216e0,0x4013030302063013,0xe12912125cd4cd10,0x280d1014c6b07a26,0xa131017a11910121,318177524981015]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_8 : List (List Nat) := decS s11_W 17 [0x4103587241035fa7,0x5941035621073562,0x7941035641035096,0x2191035641035e96,0x10dad3693d210736,0xad03624103ead624,0x36241030bd6241f,0x3624101bd362418c,0x2412bd0362413d10]
set_option maxHeartbeats 0 in
theorem s11_l_7_8 : LevelN true s11_T 7 s11_d_7_8 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 325 [0x610201902036e290,0x9310101010910121,0x53231231932346e2,0xd2cd1cd304012363,0x1d303190d7b3398c,0xf1d575e1dd1dc1db,0x2a0d5c6cd5150fbd,0x12d02d5b1d10bcd5,0xe99cd02912022901,0xd0100d26c8b022d,0x1d101960622d61db,0x192ccd61522d02dc,0xc0d7c27920dcd262,0x292292125d1da1d0,0x3239b23acd32d313,0x632d71dd0d10d8c,0xecd612d32d313196,0x9c2326fcd2192651,0xd21200cd25313e0d,0x1091df0dac22bd7c,0xe071056260dd2e1d,0x1320280703102156,0x3132121312027080,0x4bd0120202020212,0xe642d1ddf910242d,0x1642d776e0341366,0x206080703010606,0xd131212323260601,0x312dd86e103dd12d,1516948762929]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_9 : List (List Nat) := decS s11_W 18 [0x386b72410d936b7,0x96b6210736b6241,0x364103e96b64103,0x624103a2d62413bd,0x410360d6244bd103,0x73cb6246103cb72,0x35bd6219103cb621,0x386241d93fa62410,0x3724106bd36240d9,0xd9301d77bd2410d9,9232]
set_option maxHeartbeats 0 in
theorem s11_l_7_9 : LevelN true s11_T 7 s11_d_7_9 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 249 [0x20101030196e0101,0x3dd343131a6e4101,0x1413132412343391,0xdd125101dd17b6e5,0x4102121279202154,0x3019021215dd2125,0x4350108070301020,0x2a9080703010902,0x1930902a93503e8d,0x2130c6e313131313,0xdd235106dd30335d,72480729400946743,0x7e6e013030102103,0x10502050506dd510,0x8dd020270f6e7dd0,0x6313160203230201,0x7e1020230903093,0x3013010101210130,12935430448]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_10 : List (List Nat) := decS s11_W 20 [0x610d9372410301d6,0x61d9362460d93624,0x10d9372107d93624,0x372410d930975924,0x10d93e97792410d9,0x3b9721910d93624,0xb9624103b962461,0x38b72410b952461,0x8b5246108b62461,0x1038724603fa6241,156249907782]
set_option maxHeartbeats 0 in
theorem s11_l_7_10 : LevelN true s11_T 7 s11_d_7_10 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 320 [0x3202531023120212,0x3bdd130add109dd2,0xddd17ecdd0130131,0x309010952d027e03,0xdd05010390edd131,0xd10100ed1010101f,0x131090101010101e,73514516218118291,0x3ed1313132ed1309,0xed31301362d10313,85903955242462484,85851009772970041,0x101bc4ab15910134,0x5913101598a1011d,0x72069123c9215951,0x21d01d21cc95d259,0xbc4ab253102595bd,0xdcdd1591198a11d1,0xc28d21595ed15982,0x5937e21d01d63d1c,0x512596ed82d1add2,0x1010a21010597ed1,0x303010a8a101047e,0x31057e10a598a101,0xa3101910a8ed10a1,0x100abedaed109ed0,0x2d13183031010106,0x1361343391013138,19]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_11 : List (List Nat) := decS s11_W 19 [0x24610ca372610736,0x11d1036246103097,0x39bd6248bd103626,0xf2d6219610362410,0x3624103abd624103,0x241038fa72433d10,0x24138fa624038fa6,0x10309fa721073fa6,0x3bbd6219103fa624,0xbd621cbd03862410,2363453]
set_option maxHeartbeats 0 in
theorem s11_l_7_11 : LevelN true s11_T 7 s11_d_7_11 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 255 [0xd106ed151010ced1,0x210139101ded189e,0x4090404801eed410,0x4641240fd141fed0,0x9aed1012120dc418,0x212151452d14a1df,0xd1567e101092d161,0x1813918108ed105e,0x2192817121251212,0x10102127181d977e,0x9101fdbed107ed12,0x12087e1792d2fd13,0x1212010206bd2020,74645560191078693,0x40091ddd97e0131,0x101010131edd3109,0x10100910101eda7e,0x23210103fd161010,0x3253232328272893,0x94103ded35313831,2556162486579]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_12 : List (List Nat) := decS s11_W 20 [0x1d0387ebd2410387,0x38624121d0362412,0x3872410ca3872107,0x7241038db7592410,0x9241038724103098,0x910386241038e977,0x21034a521037b521,0x59210736210ca736,0x2107309621073db6,0x79210736210c0736,554123190]
set_option maxHeartbeats 0 in
theorem s11_l_7_12 : LevelN true s11_T 7 s11_d_7_12 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 411 [0x3391413243149343,0x3904341434353231,0x314fd253131d9243,0x7e39530532328272,0x305fd3954153018b,74024865986891824,0x9041040091014141,0x4940420a2d404303,0x9104bbd94124fd41,0x143108fd7fd1c1df,0x139b2d9fd131a2d4,0x9404390310eed43,0x4240420216424101,0x4bfd14afd0424645,0xd1df981d03904343,0xd4149343c2d40414,0x313391413cfd134e,0x13131231310403ed,0x3d7ec7e390123023,0x1ddfd39030302412,0xdb2d4efd3910101e,0x1d202028080731c2,0x2020297d01be7ef,0x10e00e2ffd5fdced,0xc5d2719a18f7ef1d,0xdd4ddbcd23ad1a7d,81643261720460575,0xe510d2d5e2d0e2d,0xe1502d10ffd1503,0x1019a1e94950e104,0x20e10107060e015,0x279270e515108e51,0x4500e15152505410,0x90e1080e1512d1ec,0x510a0e1018e17149,0x4510e10b0e1728e1,4883]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_13 : List (List Nat) := decS s11_W 19 [0x4103fbd621073e96,0x103624a3d10ca372,0x62410ca39c724a3d,0x10ca63d36241039c,0x10ca36410ca30962,0x33a621910ca36594,0x43d524103a52410,0x31a62410cd036241,0x1cd6591910352410,0x36242cd103624103,37829840]
set_option maxHeartbeats 0 in
theorem s11_l_7_13 : LevelN true s11_T 7 s11_d_7_13 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 253 [82505213873668325,0x1340202027080202,0x91038e12010254aa,0xa71aa1310101aa11,0x343f0e040509101a,0x30e3032137383031,0x2d2f2d080301e234,0x790262079f0e210d,0x15a2d011e60e9060,0x2d0792e2d01e0106,0xd2ba72321202b92f,0x2ba7bd4ad21fce5,0xe48e1fcebd257fd1,0xa40e8fd10ed2ba58,0x68e50e031019616b,0x9121013131313616,0xb7da6d16d65d101d,0xd0121e9fdccd121e,0x9b2d10631ee90120,81186364079866846,0x1210102020202807,0x141e131010141e10,1250067]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_14 : List (List Nat) := decS s11_W 19 [0x41032c6410309db6,0xa103624da1030972,0xb3624105b309724d,0x621073d309624105,0x1910309521910309,0x5cd1036241034cd6,0x3e96241036cd624,0x3679410c036410c,0xa5241038a621910c,0xd36241053d524108,2363516]
set_option maxHeartbeats 0 in
theorem s11_l_7_14 : LevelN true s11_T 7 s11_d_7_14 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 268 [0x51e12107911e78e0,0x2827232120262009,0x125afdfed05ad26d,0x2141042113d31212,0x10121c7d36d261e1,0x3d1610bfddcd113d,0x204071e232121211,0x321316381e51e254,0x2391e2351270e0fd,0x2410279271e51218,0x102729a91e212120,0x1e262626b1ea1e24,0x79020207909a81e6,0x2d1e79c2d92d0c1e,0x88e1234212132313,0x7123d15123d11910,0x313136101010123d,0x212f1e1212e1e131,0xd86d2ca72312098e,0x3132ca8bd31d21d7,0xac8e31d1b8ea8e25,0x16ca80ecfd12ed2c,0x616d8e90e0310196,0x6160106080703010]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_15 : List (List Nat) := decS s11_W 13 [0x41038cd624103a96,0x109cd362413c0362,0x330d64103e9fb624,0x36241f903e972410,0x41080d3e97241f90,0x103e96241080d362,0x1030a52103ab5219,2]
set_option maxHeartbeats 0 in
theorem s11_l_7_15 : LevelN true s11_T 7 s11_d_7_15 := levelStep_fast (nl := 419) (nx := s11_x_6) (decH s11_P_7 258 [0x13412f8e040e8e24,0x475d6709e33d062d,0x33d9bd6ad119de7d,0x33da0ef9162decd6,0x2532328273232616,0x3243219e34385d23,0xb0e43d313643dabd,0x61643d729e13136,0xe161603060807031,0x2312039e231313e1,0xada25313bbd21f7d,0x408d24212121210d,0xd9cbd7ad12049e20,0xed94172d5ddfcd2,0xe1341072d242d0ec,0xa2d902e1512d9759,0x1030101212da1d9d,0x2e209015e0e0102,0x69ecb071212e1210,0x1d20202082820202,0x31e49dfd1fd08dd9,0xe0779ecb0249c1e2,0xd060e03d49899e89,0xfd2fd0490dd69d29,0xed1ea1e03d49f2de,317660849]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7 : List (List Nat) := (((((((((((((((s11_d_7_0 ++ s11_d_7_1) ++ s11_d_7_2) ++ s11_d_7_3) ++ s11_d_7_4) ++ s11_d_7_5) ++ s11_d_7_6) ++ s11_d_7_7) ++ s11_d_7_8) ++ s11_d_7_9) ++ s11_d_7_10) ++ s11_d_7_11) ++ s11_d_7_12) ++ s11_d_7_13) ++ s11_d_7_14) ++ s11_d_7_15)
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s11_l_7_0 s11_l_7_1) s11_l_7_2) s11_l_7_3) s11_l_7_4) s11_l_7_5) s11_l_7_6) s11_l_7_7) s11_l_7_8) s11_l_7_9) s11_l_7_10) s11_l_7_11) s11_l_7_12) s11_l_7_13) s11_l_7_14) s11_l_7_15)
def s11_x_7 := toC16 s11_d_7
theorem s11_n_7 : 290 = s11_d_7.length := by decide +kernel
def s11_P_8 : List (List Nat) := [[26,1,72,78,81,79,18,55,54,44,28,2,4,5,8,12],[13,23,14,16,17,84,151,7,259,260,281,282,283,330,354,85],[90,96,30,121,123,126,3,156,6,180,10,11,261,289,292,302],[15,51,24,25,98,99,100,101,102,103,104,105,106,107,108,109],[110,111,112,113,114,118,119,120,128,129,130,131,132,133,134,135],[136,142,143,144,145,146,147,148,149,150,158,159,160,161,162,163],[164,165,166,167,168,169,170,171,174,175,177,182,183,184,185,191],[192,193,194,195,196,197,198,199,200,201,204,205,206,207,208,209],[210,211,212,213,214,215,216,217,227,228,229,230,231,232,233,234],[235,236,237,9,246,247,248,249,250,255,256,257,265,266,267,268],[269,270,271,272,273,284,285,286,290,294,295,296,297,298,299,306],[307,308,309,310,311,312,313,316,317,318,319,320,321,322,323,331],[332,338,342,349,350,355,356,365,371,86,87,88,89,91,92,93],[94,95,97,115,116,117,122,124,125,127,137,138,139,140,141,152],[153,154,155,157,172,173,176,178,179,181,186,187,188,189,190,202],[203,218,219,220,221,222,223,224,225,226,238,239,240,241,242,243],[244,245,251,252,253,254,258,262,263,264,274,275,276,277,278,279],[280,287,288,291,293,300,301,303,304,305,314,315,324,325,326,327],[328,329,333,334,335,336,337,68,339,340,341,343,344,345,346,347],[348,351,352,353,357,358,359,360,361,362,363,364,366,367,368,369],[370,372,373,0]]
def s11_d_8_0 : List (List Nat) := decS s11_W 18 [0x2415a03624103296,0x2410339624103ba6,0x241c103624103996,0x2410349624103eb6,0x3624103562103695,0x6241036b693d2410,0x62410d93624103cb,0x8624103fa6246103,2269677502723]
set_option maxHeartbeats 0 in
theorem s11_l_8_0 : LevelN true s11_T 8 s11_d_8_0 := levelStep_fast (nl := 290) (nx := s11_x_7) (decH s11_P_8 684 [0xd18d08d6a4119c94,0x68d58d48d7a38d28,0x20408a229688d78d,0x424cb21c94bb198d,0x2c1c40cfb229ebdb,0x7c6c5c7274c4293c,0x9c9a58c4119bb129,0x19a6b8da8d1bcac4,0x94ec9adccc510c8d,0xd4ba2d8d4aa2129c,0xd4020ca26f8d19e8,0x1900d4242fc1c909,0xd41930d20d10d42,0x11970d60d50d7274,0xd0161da29d19d129,0xd80dfc59d49d139,0xdc0d4b0dda5a0d49,0x9201ddaf0de0d5d0,0x9daa79d69d6a539d,0x9d2020ea249199d8,0x1d9511d80d125cba,0x551d41d231d21d49,0xd91d781d4971d61d,0x11d149c1d2b1d5a1,0xc9db9d1e1d5d1d34,0x61313902d34f1dfa,0x92fa12d310d9d1fa,0x9d5ba3e9d57a349d,0x250ad20300b3391f,0x535232d3922d1d95,0xd13952d373242d39,0x3ad0161e9492ad1a,0x2de922ddb5ad4ad1,0xa2d592d82d472d16,0xe2d5d2dc2d4b2de9,0xb7ad6ad603de9f2d,0x2d32d31d21d00d1e,0x53d43d33d23d13d6,0xda3d93d83d73d63d,0xd8a20e3dd3dc3db3,0xdeabadaadca9ad8a,0xbdfadead0bdadca,0x1d290d121fb21596,0xd10113d5972d1214,0x34d5924d14d04df3,0x264d07254d744d02,0xd45341015984d74d,0x3bd32bd1bd0a4d94,0xbd0590a4d6064bd0,0x20601b8bd7bd6bd5,0x4d01023d1b132121,0x3e4d01bd4dc4d3b,0xcbdbbdabd9bd1f4d,0xd4051d0c1591612b,0x5d20570415d2b505,0x3d541dbd416a42b2,0xa579f9b4d4f3d693,0xbd040ebd3b469890,0xf9455d45d35d0cdf,0x585d75d465d690a5,0xd8c1cb5d69a5d95d,0xd82dd1d361da0d10,0x314cd3cd2cd1cd92,0x43d87cd6cd15cdba,0x55d45d35d05d304d,0xc5d83a892a3a2a1a,0x68cd31a79e5d3d5d,0x48f5d4b30309cd38,0x1a369f9acd41417a,0x1d4bcd30405b3798,0x3f94314d7953d437,0x7936d26d16d06d1a,0x151aa57956d46d34,0x89690a583a2accd5,0xfcd050ecd6b56dcd,0xda2de1d20d52c0dd,0xa2a0ac4d524d8963,0xd66d8926d16d06d3,0xdb6d5a6d96d86d76,0xd9c3c1dd6d6d89c6,0x2d42df1d81db0d30,0xd6815dd4d94d34db,0x6d66d36dc5d65d2d,0x37d27d17d07df6de,5756029]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_d_8_1 : List (List Nat) := decS s11_W 9 [0x592410362410ca36,0x2410309624103db6,0x792410362410c036,0x24103e9624103fb6,35196981]
set_option maxHeartbeats 0 in
theorem s11_l_8_1 : LevelN true s11_T 8 s11_d_8_1 := levelStep_fast (nl := 290) (nx := s11_x_7) (decH s11_P_8 324 [0x3d4242413dd418a4,0x5b5dd4dd3b402997,0x94a29968dd7dd6dd,0x7d099e6d76dd5d40,0xc4c9977d20724a76,0x3dc2d391dc0d40da,0xd01add9dd44d07b8,0xd07bf6d86d375dbd,0xeddddd0cdd300967,0x9fdd0107b60687d0,0x1d40608b1ed0ed09,0x7d96d3408b93d43a,0x2121ca20397d08b0,0xd4b4ed3ed6b202ed,0x994a267ed096ed5e,0x9a3dd2d02dd0dbc2,0x6de5d85de4d54d70,0x97d04a20917da6d4,0x252b7da7d0920209,0x2a9b3d518ed21ea5,0xa9536b5aed9ed33b,0xd3b95a3a9023227d,0xdcc5ca9d7d5a30c7,0xbc3de2d3b1de0d50,0xded01cedbed64d09,0xeed09b37db6d395d,0x9b6060b90c7d3fed,0xaba92fd1fd0fd010,0x50abd3d60d56c060,0xb2e7d03047dab53,0xb5fd4fd5b3fd2131,0x2a95a3b907fd6fd4,0xd2b9e3df2d3f0ddc,0x957dc6d3a5df4d74,0x9f7d3e7d05a3732b,0x2dc1d01d70dec7cb,0xd084d8fd603d52d1,0xd6d6d56df5db5d25,0x6b7da7d87d077d9f,755368791421]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_d_8 : List (List Nat) := (s11_d_8_0 ++ s11_d_8_1)
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := (LevelN_append s11_l_8_0 s11_l_8_1)
def s11_x_8 := toC16 s11_d_8
theorem s11_n_8 : 27 = s11_d_8.length := by decide +kernel
def s11_P_9 : List (List Nat) := [[84,85,86,87,88,89,90,91,0,92,93,94,95,96,97,98],[99,100,101,102,103,104,105,106,107,108,109,110]]
def s11_d_9 : List (List Nat) := decS s11_W 1 [2363445]
set_option maxHeartbeats 0 in
theorem s11_l_9 : LevelN true s11_T 9 s11_d_9 := levelStep_fast (nl := 27) (nx := s11_x_8) (decH s11_P_9 28 [0x9291909876543210,0x9a99989796959493,0x2a1a0af9e9d9c9b]) s11_cfg s11_l_8 s11_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 10 := lowSearch s11_B s11_l_9 (by decide +kernel)

def s12_T : Nat := 7668058320836127338
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (204,3,[0,2],false) := mkSlice (w := 2) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(204,3,[0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64]
def s12_QM : List Nat := [1,4,16,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s12_P_3 : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := decS s12_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_3 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 2170205185142300190
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (85,3,[1,2],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(85,3,[1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16]
def s13_QM : List Nat := [1,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s13_P_3 : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := decS s13_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_3 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 1723216101613639658
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (65280,4,[0,1,2],true) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(21845,4,[3,1,2],false),(52428,4,[0,2,3],false),(13107,4,[0,3,2],false),(61680,4,[0,1,3],false),(3855,4,[0,3,1],false),(65280,4,[0,1,2],true)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[]),(2,[]),(4,[]),(3,[]),(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,8,9,10,12],[0,2,4,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,256,512,1024,4096]
def s14_QM : List Nat := [1,4,16,2048,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 6 6 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x5500550055005500]]
def s14_P_5 : List (List Nat) := [[1,2,3,0,4,5]]
def s14_d_5 : List (List Nat) := decS s14_W 1 [3280965]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_5 9 [1380061968]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 1 = s14_d_5.length := by decide +kernel
def s14_P_6 : List (List Nat) := [[5,0,2,4,1,3,6]]
def s14_d_6 : List (List Nat) := decS s14_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 1) (nx := s14_x_5) (decH s14_P_6 18 [0x5142132640530210,52]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 12680078233500692472
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (17476,3,[2,3],false) := mkSlice (w := 2) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(13107,4,[0,2,3],false),(17476,3,[2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,8192,32768]
def s15_QM : List Nat := [1,2,4,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf000f000f000f000,0xfff0fff0fff0fff0,0xaafaaafaaafaaafa,0xafaaafaaafaaafaa,0xf000f000f000f0,0xf000f000f000f00]]
def s15_P_3 : List (List Nat) := []
def s15_d_3 : List (List Nat) := decS s15_W 3 [0x210742106454034]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 3 = s15_d_3.length := by decide +kernel
def s15_P_4 : List (List Nat) := [[1,0,2,3,4]]
def s15_d_4 : List (List Nat) := decS s15_W 4 [0x385521035214035,8861553953]
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 3) (nx := s15_x_3) (decH s15_P_4 12 [17871411413520]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := by decide +kernel
def s15_P_5 : List (List Nat) := [[1,0,2,3,4,5]]
def s15_d_5 : List (List Nat) := decS s15_W 1 [135220]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decH s15_P_5 8 [1412567056]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 278664479026054110
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (255,4,[1,0,2],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
def s16_Z : List SliceD := [(21845,4,[1,2,3],false),(13107,4,[0,3,2],false),(255,4,[1,0,2],false)]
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
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,64,128,256,512]
def s16_QM : List Nat := [1,32,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P_5 : List (List Nat) := [[1,2,0]]
def s16_d_5 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_5 5 [65824]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 4485090715960753726
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (85,3,[1,2],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(85,3,[1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32]
def s17_QM : List Nat := [1,64,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 7 5 3 8 4681 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s17_P_3 : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := decS s17_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_3 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 2232130624925867770
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s18_B s13_B s13_L (by decide +kernel)
def s18_Z : List SliceD := [(52428,4,[0,2,3],false),(21845,4,[2,1,3],false),(65280,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096]
def s18_QM : List Nat := [1,4,256,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_5 : List (List Nat) := [[1,0,2]]
def s18_d_5 : List (List Nat) := decS s18_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_5 3 [528]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 574780672900204538
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (17476,3,[2,3],false) := mkSlice (w := 2) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(13107,4,[0,2,3],false),(3855,4,[0,3,1],false),(17476,3,[2,3],false)]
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
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s19_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 3 3 127 9 7 128 72624976668147841 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P_5 : List (List Nat) := [[2,1,0]]
def s19_d_5 : List (List Nat) := decS s19_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_5 6 [1056784]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 12316407014408104684
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s20_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P_3 : List (List Nat) := []
def s20_d_3 : List (List Nat) := decS s20_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_3 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 81051513272660972
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1431655765,8,[2,1,3,4],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (858993459,7,[3,0,2,4],false) := mkSlice (w := 0) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (65535,6,[2,0,1,3],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (16711935,6,[1,0,4,2],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (252645135,6,[4,0,1,3],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (4278255360,4,[4,1,0,2],true) := mkSlice (w := 8) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (858980352,4,[0,2,3],true) := mkSlice (w := 16) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (5570645,4,[1,4,2],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (11141290,4,[1,2,4],false) := mkSlice (w := 1) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (50529027,4,[3,4,0],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_12 : SliceProp true s21_R s21_T (1145324612,3,[4,3,2],true) := mkSlice (w := 2) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_13 : SliceProp true s21_R s21_T (2570,3,[1,3],false) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_14 : SliceProp true s21_R s21_T (269488144,3,[3,4],false) := mkSlice (w := 4) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_15 : SliceProp true s21_R s21_T (3145776,3,[0,4],false) := mkSlice (w := 4) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(1431655765,8,[2,1,3,4],false),(858993459,7,[3,0,2,4],false),(65535,6,[2,0,1,3],false),(2863311530,6,[1,2,3,4],false),(16711935,6,[1,0,4,2],false),(252645135,6,[4,0,1,3],false),(4278255360,4,[4,1,0,2],true),(858980352,4,[0,2,3],true),(5570645,4,[1,4,2],false),(11141290,4,[1,2,4],false),(572662306,4,[2,3,4],false),(50529027,4,[3,4,0],false),(1145324612,3,[4,3,2],true),(2570,3,[1,3],false),(269488144,3,[3,4],false),(3145776,3,[0,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_15
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(11,[]),(0,[(1,1,2)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(1,0,1)]),(14,[]),(1,[]),(0,[(1,2,3)]),(0,[(1,0,1),(1,1,2)]),(0,[(0,0,2),(1,1,4)]),(0,[(1,0,1),(3,2,4)]),(0,[(3,2,3)]),(0,[(1,1,2),(1,3,4)]),(5,[]),(2,[]),(6,[]),(2,[(2,2,3)]),(0,[(3,1,3)]),(4,[]),(0,[(1,0,2),(0,3,4)]),(0,[(1,0,2),(3,3,4)]),(0,[(0,0,3),(1,2,4)]),(0,[(2,0,3),(1,2,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(1,2,3),(3,0,4)]),(0,[]),(0,[(1,1,3)]),(9,[(1,0,2)]),(15,[]),(0,[(1,1,3),(3,2,4)]),(9,[]),(7,[]),(1,[(3,0,3)]),(12,[]),(8,[]),(10,[]),(13,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,8,9,12,13,14,15,16,17,18,19,20,24],[0,1,4,10,11,21,22,23,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,64,128,256,512,4096,8192,16384,32768,65536,131072,262144,524288,1048576,16777216]
def s21_QM : List Nat := [1,2,16,1024,2048,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 46 46 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xeeeeeeeeeeeeeeee,0xffffccccffffcccc,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffffff00ffffff00,0xff00cc00ff00cc,0xf0f00000f0f00000,0xfcfcfcfcfcfcfcfc,0xf0f00000f0f0,0xf000f000f000f00,0xfcccfcccfcccfccc],[0x3300330033003300,0xff000000ff0000,0xfff0ff00fff0ff00,0xff00fff0ff00fff0,0x5550555055505550,0xf0f0c0c0f0f0c0c,0xfff00000fff0,0xf000f000f000f0,0x3333000033330000,0xeeee0000eeee0000,0xfff0ccc0fff0ccc0,0xf0ffc0ccf0ffc0cc,0xfcfcccccfcfccccc,0xccccfcfcccccfcfc,0xccffccccccffcccc,0xf0f0c0c0f0f0c0c0],[0xf000f000f000f000,0xfffff0f0fffff0f0,0xeee0eee0eee0eee0,0xe0e0e0e0e0e0e0e0,0xe0e0e0e0e0e0e0e,0xfffffcfcfffffcfc,0xfcfc0000fcfc,0xee00ee00ee00ee00,0xee00ee00ee00ee,0xeeee0000eeee,0xff00cc00ff00cc00,0xffe0ffe0ffe0ffe0,0xccfcccfcccfcccfc,0xcfcfcccccfcfcccc,0xffccccccffcccccc,0x3333330033333300],[0xf3f0f3f0f3f0f3f0,0xfaaafaaafaaafaaa,0xfff0ccc0fff0ccc,0x3330333033303330,0x3330330033303300,0x3300333033003330,0xf0f00000f0f0000,0xff000000ff000000,0xff000000ff00,0x3030303030303030,0xffffffccffffffcc,0x5555505055555050,0xf0f0f000f0f0f00,0x11ff00cc11ff00cc,0xfcccfcfcfcccfcfc,0x1f001f001f001f00],[0xffeeff00ffeeff00,0xeee0eee0eee0eee,0xeeeee0e0eeeee0e0,0xeeee00eeeeee00ee,0xff00fffcff00fffc,0xfffcffccfffcffcc,0xffccfffcffccfffc,0xf3f03300f3f03300,0x3300f3f03300f3f0,0xfff0ffc0fff0ffc0,0xf000f030f000f030,0x3222322232223222,0xfeeefeeefeeefeee,0xfffffcccfffffccc,0xdddcdddcdddcdddc,0xdddddcdcdddddcdc],[0x2222332222223322,0xfffcfffcfffcfffc,0xfc00fc00fc00fc,0xff30ff30ff30ff30,0xffff3030ffff3030,0xf0c0f0c0f0c0f0c,0xffcc0000ffcc,0x33000000330000,0xffff3300ffff3300,0xf3f3f0f0f3f3f0f0,0xff33ff00ff33ff00,0xfffff000fffff000,0xfff00000fff00000,0xfffffff0fffffff0,0xffff00f0ffff00f0,0xcfcccfcccfcccfcc],[0xffff0f00ffff0f00,0x3333303033333030,0xff00f000ff00f0,0xff0fff00ff0fff00,0xfff0f0f0fff0f0f0,0xf0f0f000f0f0f000,0xaaaaffaaaaaaffaa,0xccccffccccccffcc,0xf0f0fff0f0f0fff0,0xf0fff0f0f0fff0f0]]
def s21_P_5 : List (List Nat) := [[45,37,14]]
def s21_d_5 : List (List Nat) := decS s21_W 7 [0x1050a196621054c6,0x621a105662109a56,0x102951966212a056,143277693286]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_5 6 [65824]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 7 = s21_d_5.length := by decide +kernel
def s21_P_6 : List (List Nat) := [[37,45,14,40,42,24,1,36,44,51,16,47,48,49,50,15],[41,46,38,39,52,43]]
def s21_d_6_0 : List (List Nat) := decS s21_W 34 [0x21395ba521395aa5,0x562105da5ca21055,0x662105ea60921390,0xb561050a562105fa,0x5596628105661050,0x549561029556210,0x105c9562105c9661,0x21051966211b0562,0x22b053522b105366,0x527c1053620536c5,0xa3521038c5216905,0x3a05521053b52109,0x109c352991053621,0x2a91053621054a52,0x3525b105521054b5,36306873880748]
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 7) (nx := s21_x_5) (decH s21_P_6 168 [72393151662333970,0x2732121893010101,0x2313122937182121,0x3023490301010139,0x9109301010259301,0x2692010301302316,0x9031012120303071,0x1021230303099932,72375357749141929,0x1010161010392121,72340378999652754,395513891]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := decS s21_W 42 [0x2713a0462bc10346,0x2cc1034629970346,0x27a9034627104a46,0x271046b62dc10346,0x17b2934627105a46,0x903479621ec03462,0x3479621034fc629,0x690466218b0362a9,0x49b66210349b7621,0x4ab662103b962103,0x34762816a3476210,0x4721a10346621a10,0x7212a03466212a03,0xd10347610293419,0x1972106a34197620,0x210320d521010d34,0x21690462130d6905,0xd352103b9d9640d,0xd96092103b962105,0x2991034bb7103489,0x21060d3521034bb6,0x34cb62a91034cb7,141791647009]
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 7) (nx := s21_x_5) (decH s21_P_6 155 [72340443723014432,0x5013014010504105,0x1079013030430430,99096861599794690,0x410101030130212,0x401010101010101,0x1025902149304104,0x8b9010510504009,0x1020202010410c91,0x8045320404563010,0]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6 : List (List Nat) := (s21_d_6_0 ++ s21_d_6_1)
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append s21_l_6_0 s21_l_6_1)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 76 = s21_d_6.length := by decide +kernel
def s21_P_7 : List (List Nat) := [[37,45,40,14,1,16,0,39,15,23,24,22,41,27,38,42],[48,43,50,55,56,57,58,83,86,87,88,18,29,46,47,49],[51,52,53,54,59,60,61,62,67,70,30,71,72,74,75,76],[77,79,20,19,81,82,84,85,89,91,93,94,95,98,99,100],[105,107,112,114,115,32,13,35,63,64,65,66,68,69,73,78],[17,80,21,90,92,96,97,101,102,103,104,106,36,108,25,26],[109,110,111,113,28,116,117,118,31,119,120,33,121]]
def s21_d_7_0 : List (List Nat) := decS s21_W 18 [0xa366210552139055,0xa3621053ba62105a,0xa3621053fa62105e,0x536210530b621050,0x3e9628105362107a,0x9536210535962105,0x34968a2105362102,0x53621053db62105,0x921053621eb]
set_option maxHeartbeats 0 in
theorem s21_l_7_0 : LevelN true s21_T 7 s21_d_7_0 := levelStep_fast (nl := 76) (nx := s21_x_6) (decH s21_P_7 218 [0x101081313dc5a4a3,0x9a8a7a19906a4790,0x792d9c9b9a91ecaa,0x3538ea2da121caba,0x6110d000dfc14a38,0x315a31035081313,0x1371307310207a31,0x9a138353717308a3,0x131213528131720d,0x30d16108fa089aa,0xb020101640da9301,0x3102030101010180,0x3bc91482b41b0b9,0x4b201650d1879231,0x186b01d921205b18,0x10101087b0101310,0x1202101232719925,0]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_1 : List (List Nat) := decS s21_W 20 [0x2105389621053fb6,0x80d1034627139046,0x2103462103490d62,0x39034721034da6ca,0x4621390348970921,0xb0d2103462a0d103,0x87034609210340c7,0x34c0d6270345962,0x3449727102934721,0x8970927103472710,0x1c2710347271034]
set_option maxHeartbeats 0 in
theorem s21_l_7_1 : LevelN true s21_T 7 s21_d_7_1 := levelStep_fast (nl := 76) (nx := s21_x_6) (decH s21_P_7 232 [0x91072072060d7610,0x70d101019b1218b3,0xab32010363530490,0x206357930ab02010,0x413106a41080d431,0x292012310599012,0x2401010101024202,0x3201036353010101,0x3010101021010615,0x4373031020303080,0xe904cb040bb40310,0xb040db2372120404,0x51020203102f902e,0x20201900a207230,0x9103921a01937301,0xa20691020204901,8884599072]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_2 : List (List Nat) := decS s21_W 21 [0x1034d0d61c210346,0xb0346271034e0d72,0x4796f0d210346217,0x9721029347972803,0x2107a34721034794,0x1034e97628103476,0x2934662103459762,0x6a34761034496610,0xc96621034c976210,0x976211b034721034,0x6210341966210341,553766964]
set_option maxHeartbeats 0 in
theorem s21_l_7_2 : LevelN true s21_T 7 s21_d_7_2 := levelStep_fast (nl := 76) (nx := s21_x_6) (decH s21_P_7 295 [0x61259202120290d2,0x690201a690202050,0x20201fb036353020,0x4902120212327089,0x4fb010a0d4031303,0xd040c04043730120,0x20311c0437202b0,0x1023c01592c10102,0x359a93d0dc0d0210,0x90296c015c024c,72340387315715330,0x2009020301010101,0xc94101b911d01d3,0x7c20404094123031,0x212420310d941284,0x216c02091021d121,0x20201ba342038c20,0xa031d020ca348030,0x259202027289031d,0x59ea259021012590,0x119395920208c7c2,0x3959390392141d0,0x901361531920251d,32]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_3 : List (List Nat) := decS s21_W 21 [0x1034f97211d10346,0x949621034f959728,0x346218b0351034f,0x1034621690452169,0x3b9528103b9621d2,0x1034721034ab6210,0x3472810348970928,0x41d2103462831d10,0x1034d96281034d97,0xd2103462103b3462,0xd3460921034e9751,135265]
set_option maxHeartbeats 0 in
theorem s21_l_7_3 : LevelN true s21_T 7 s21_d_7_3 := levelStep_fast (nl := 76) (nx := s21_x_6) (decH s21_P_7 239 [0x210212320191012,0x10161d3201010109,0x4013012010202010,0x62912c071d601412,0x3c02a602afa01049,0x1d02981d2a010201,0x3103534912124919,0x10ac1014c06a1d9c,0x50515c0320106353,0x91904901313ac010,72339688027390210,0x19b0102910119291,0x20101b1dbc101010,0xc03a310320635310,0x23a212921023a319,72339842389516320,72638206529569281,283686901711105]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_4 : List (List Nat) := decS s21_W 19 [0x13a034671d210346,0x21032c6299103462,0x3481d621032c58a,0x4a3462103491d621,0x4b3462a910346210,0x3462a1d10346210,0x6b62b1d1034625b1,0x9210c1d34721034,0x343c609210343c7,0xe1d3462103d1d521,528]
set_option maxHeartbeats 0 in
theorem s21_l_7_4 : LevelN true s21_T 7 s21_d_7_4 := levelStep_fast (nl := 76) (nx := s21_x_6) (decH s21_P_7 213 [0x9021020212328932,0xbb413101312b4134,0xccb03b1b090e941,0x92909d1dc1d0e919,0x21020e1d61010530,0x1210101013206151,0x942db413101314b2,0x1ceb05bf1d22920f,0x1202912d02d2f919,0x901310090106b312,0x30901013017b0100,0x202012cc10103615,0x1009021200a2cc21,0x2d01205101212190,0x203120301020202,0x30601049102032d6,538976336]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_5 : List (List Nat) := decS s21_W 3 [0x105a34621f1d0346,141781120098]
set_option maxHeartbeats 0 in
theorem s21_l_7_5 : LevelN true s21_T 7 s21_d_7_5 := levelStep_fast (nl := 76) (nx := s21_x_6) (decH s21_P_7 35 [0x13698b3910210203,0x11a3910169101369,17673941651984]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7 : List (List Nat) := (((((s21_d_7_0 ++ s21_d_7_1) ++ s21_d_7_2) ++ s21_d_7_3) ++ s21_d_7_4) ++ s21_d_7_5)
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_7_0 s21_l_7_1) s21_l_7_2) s21_l_7_3) s21_l_7_4) s21_l_7_5)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 102 = s21_d_7.length := by decide +kernel
def s21_P_8 : List (List Nat) := [[27,23,22,15,37,40,45,16,1,0,14,67,69,84,43,39],[4,119,8,46,47,54,55,56,57,58,59,60,61,62,63,64],[65,13,66,71,72,75,76,77,79,80,81,82,89,90,91,35],[92,93,94,95,96,97,26,106,107,108,3,116,117,5,124,6],[9,10,12,20,41,48,49,50,51,52,53,68,70,73,74,2],[78,83,85,86,87,88,98,99,100,101,102,103,104,105,109,110],[111,112,113,114,115,118,120,121,122,123,125,126,7,127,128,129],[130,131,132,133,134,135,136,11,137,138,139,140,141,142,143,144],[145,146,147]]
def s21_d_8 : List (List Nat) := decS s21_W 19 [0xc621390346210535,0x7962710346210340,0x4f96621034621034,0x3462107a3462103,0x3459621034e96281,0x1034621029346210,0x34db6210344968a2,0x1034621eb0346210,0x3489621034fb6092,528]
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 102) (nx := s21_x_7) (decH s21_P_8 463 [0xfcecdc09ccb9a937,0xaf9e9d9c910d00d,0x197a6a5a4a3a2a1a,0x24249a3238aa938a,0xd839418020d29404,0x3272092baaa41430,0x196193150d2040d2,0x9a360d36ca42326,0xa70d422942eada43,0x44980d12b1b430bf,0xd030700901a0d90d,0x596945931c0d02b0,0xb44b3b0303695969,0x8b7b136bb936b305,0x952d0d1cb5bbab9b,0x5001d151f0de0d23,0xd131db321d11d049,0xb6313db3041d1231,0x1c51d0c91c0c1fbe,0x267b4230371d61d0,0x91dd9790602181d0,0x1d4329433bda4a1d,0xc4242420202eb8bb,0xe1dd1d8941c1d3c2,0x102d27923f1d24c1,0xc645c60269b4e94c,0x6c122d0790312d06,0x42020fbab40ea4f9,0xa82342d10a32d042,0x99121052d2bb14bf,0x4339435472d62d1a,0xd60894065121282d,0x20b2d23a2d27c292,0xccb55b0b82a7c99,0xd19913c2d18c1512,0x2d1214143a8c10d2,0x203d103f2d044ae,0x1bcaaa55a710101,0x15c2c013d5349535,0x43d33d2895223d15,0x363d053d9c01010,0x1514546a9c70273d,0x71293d1383d1ac10,0xbc2b06bcba67aac0,4311991824]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
def s21_x_8 := toC16 s21_d_8
theorem s21_n_8 : 19 = s21_d_8.length := by decide +kernel
def s21_P_9 : List (List Nat) := [[34,46,15,47,48,49,50,51,52,53,54,55,56,57,58,59],[60,61,62,63,64]]
def s21_d_9 : List (List Nat) := decS s21_W 1 [2163525]
set_option maxHeartbeats 0 in
theorem s21_l_9 : LevelN true s21_T 9 s21_d_9 := levelStep_fast (nl := 19) (nx := s21_x_8) (decH s21_P_9 21 [0x9291909876543210,0x9a99989796959493,11]) s21_cfg s21_l_8 s21_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 10 := lowSearch s21_B s21_l_9 (by decide +kernel)

def s22_T : Nat := 11527139136439361528
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (21845,4,[2,3,1],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (61440,3,[0,1],true) := mkSlice (w := 12) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(21845,4,[2,3,1],false),(52428,4,[0,2,3],false),(13107,4,[2,3,0],false),(43690,4,[1,2,3],false),(61440,3,[0,1],true)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,6,7,8,9,10,11,12,15],[0,1,2,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,4096,32768]
def s22_QM : List Nat := [1,2,4,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 5 5 31 11 5 32 1162219258676257 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P_6 : List (List Nat) := [[4,0,1,3,2]]
def s22_d_6 : List (List Nat) := decS s22_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_6 16 [0x204204301301321]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 1702352928601274616
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (4278255360,7,[2,0,1,4],false) := mkSlice (w := 8) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (16711935,7,[0,1,2,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (4294901760,6,[3,2,0,1],true) := mkSlice (w := 16) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (4042260480,4,[3,0,1],true) := mkSlice (w := 20) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (3342387,4,[2,4,0],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (5570645,4,[2,4,1],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (202116108,4,[0,4,3],false) := mkSlice (w := 2) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (168430090,4,[1,4,3],false) := mkSlice (w := 1) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(4278255360,7,[2,0,1,4],false),(16711935,7,[0,1,2,4],false),(3435973836,6,[0,2,3,4],false),(4294901760,6,[3,2,0,1],true),(2863311530,6,[1,2,3,4],false),(4042260480,4,[3,0,1],true),(3342387,4,[2,4,0],false),(5570645,4,[2,4,1],false),(202116108,4,[0,4,3],false),(168430090,4,[1,4,3],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(6,[]),(0,[]),(3,[]),(8,[]),(3,[(0,2,3)]),(0,[(0,1,2)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(9,[]),(0,[(0,1,3)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,2,3)]),(5,[]),(0,[(0,1,2),(2,3,4)]),(7,[]),(1,[(3,2,3)]),(0,[(3,0,3)]),(0,[(0,1,2),(2,0,4)]),(1,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,6,7,11,12,13,14,15,16,17,18,19,20,23,24,25,26,28],[0,1,2,8,9,10,21,22,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,64,128,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,8388608,16777216,33554432,67108864,268435456]
def s23_QM : List Nat := [1,2,4,256,512,1024,2097152,4194304,134217728,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 22 22 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xf0f00000f0f0000,0x8888888888888888,0x8f8f88888f8f8888,0xf8f8f8f8f8f8f8f8,0x7070707070707070,0x7777000077770000,0x5f5f00005f5f0000,0x3f3f00003f3f0000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xaaaa0000aaaa0000],[0xc0c0c0c0c0c0c0c0,0xc0c0c0c0c0c0c0c,0xcccc0000cccc0000,0xf0f00000f0f00000]]
def s23_P_5 : List (List Nat) := [[2,3]]
def s23_d_5 : List (List Nat) := decS s23_W 1 [52695158]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_5 2 [16]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 1 = s23_d_5.length := by decide +kernel
def s23_P_6 : List (List Nat) := [[15,10,2,17,5,16,20,22,18,19]]
def s23_d_6 : List (List Nat) := decS s23_W 6 [0x1963210095328105,0x2963241065732410,884077031007248]
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 1) (nx := s23_x_5) (decH s23_P_6 41 [0x3510123621020303,0x4109810243127052,17481925651]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 6 = s23_d_6.length := by decide +kernel
def s23_P_7 : List (List Nat) := [[2,15,17,10,5,18,4,0,1,7,6,25,11,14,19,22],[23,24,26,8,9,27,12,13]]
def s23_d_7 : List (List Nat) := decS s23_W 9 [0x6324104963241066,0x6324106963241059,0x6324108963241790,0x6324a91063241990,3293445]
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 6) (nx := s23_x_6) (decH s23_P_7 137 [0x1900950793069102,0x1930707082827892,0x9243994124309029,0x2421b921312342a,0x2313628233952312,0xd90c94104362639,0x2030141e9041043,0x7495041064904147,90389962687733856,6074894440895569]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 9 = s23_d_7.length := by decide +kernel
def s23_P_8 : List (List Nat) := [[3,0,21,4,1,22,23,24,25,26,27,28,29,30]]
def s23_d_8 : List (List Nat) := decS s23_W 1 [3293445]
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 9) (nx := s23_x_7) (decH s23_P_8 24 [0x2191094380276415,40214735172240]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 3182967604875373612
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (170,3,[1,2],false) := mkSlice (w := 1) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(170,3,[1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32]
def s24_QM : List Nat := [1,2,16,64,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 31 3 5 32 1057 32767 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s24_P_3 : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := decS s24_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_3 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 210546495264129772
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s25_B s13_B s13_L (by decide +kernel)
def s25_Z : List SliceD := [(13107,4,[0,2,3],false),(3855,4,[0,1,3],false),(43690,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,512]
def s25_QM : List Nat := [1,2,16,256,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P_5 : List (List Nat) := [[0,2,1]]
def s25_d_5 : List (List Nat) := decS s25_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s25_P_5 4 [8208]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 12393532334865820670
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s26_B s6_B s6_L (by decide +kernel)
def s26_Z : List SliceD := [(13107,4,[0,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11,13,15],[0,10,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,16,32,64,128,256,512,2048,8192,32768]
def s26_QM : List Nat := [1,1024,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 15 12 4 16 18764998447377 281474976710655 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s26_P_4 : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := decS s26_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s26_P_4 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 17293523497376477182
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s27_B s6_B s6_L (by decide +kernel)
def s27_Z : List SliceD := [(13107,4,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,13,14,15],[0,12])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,8192,16384,32768]
def s27_QM : List Nat := [1,4096]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 3 14 2 4 89478485 268435455 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P_4 : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := decS s27_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s27_P_4 1 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 12227272956798042104
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) s28_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (1431655765,6,[3,1,2,4],false) := mkSlice (w := 0) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (4294901760,6,[3,2,1,0],true) := mkSlice (w := 16) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (4278190080,4,[1,2,0],true) := mkSlice (w := 24) s28_B s13_B s13_L (by decide +kernel)
def s28_Z : List SliceD := [(858993459,7,[0,2,3,4],false),(252645135,7,[0,1,3,4],false),(1431655765,6,[3,1,2,4],false),(4294901760,6,[3,2,1,0],true),(16711935,6,[0,1,2,4],false),(3435973836,5,[0,2,3,4],false),(2863311530,5,[1,2,3,4],false),(4278190080,4,[1,2,0],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(4,[]),(3,[]),(1,[(1,0,2)]),(6,[]),(7,[]),(0,[(3,0,3)]),(1,[(3,0,3)]),(0,[(3,2,3)]),(1,[(3,2,3)]),(1,[(1,0,2),(3,1,4)]),(5,[]),(1,[(3,2,3),(1,1,4)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,23,24,27,29,31],[0,1,2,20,22,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,16777216,134217728,536870912,2147483648]
def s28_QM : List Nat := [1,2,4,1048576,4194304,33554432,67108864,268435456,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 15 15 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0x3322332233223322,0xccffccccccffcccc,0xffaaffaaffaaffaa,0x5555000055550000,0xff000000ff0000]]
def s28_P_6 : List (List Nat) := [[7,14,13,12,6]]
def s28_d_6 : List (List Nat) := decS s28_W 2 [55070157836373]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s28_P_6 13 [17661207724082]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 2 = s28_d_6.length := by decide +kernel
def s28_P_7 : List (List Nat) := [[7,6,2,10,11,9,5,3,8,13,15,16]]
def s28_d_7 : List (List Nat) := decS s28_W 3 [0x9632140863721406,3281920]
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 2) (nx := s28_x_6) (decH s28_P_7 47 [0x1900903030706012,0x8501021271015806,0x404304293020105,4]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 3 = s28_d_7.length := by decide +kernel
def s28_P_8 : List (List Nat) := [[1,3,0,2,4,15,16,17]]
def s28_d_8 : List (List Nat) := decS s28_W 1 [3281925]
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 3) (nx := s28_x_7) (decH s28_P_8 15 [0x741020643135102]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T : Nat := 4539134736135503614
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
def s29_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s29_QM : List Nat := [1,256,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 15 12 4 16 18764998447377 281474976710655 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s29_P_4 : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := decS s29_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s29_P_4 1 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 9867537350239750384
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s30_B s1_B s1_L (by decide +kernel)
def s30_Z : List SliceD := [(43690,3,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,64,128,2048,32768]
def s30_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s30_P_3 : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := decS s30_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s30_P_3 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 274683147420950238
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (252645135,5,[0,1,4,3],false) := mkSlice (w := 0) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (2863311530,4,[3,4,2,1],true) := mkSlice (w := 1) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (255,4,[1,0,2],false) := mkSlice (w := 0) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (13056,3,[0,2],false) := mkSlice (w := 8) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (1114129,3,[2,4],false) := mkSlice (w := 0) s31_B s2_B s2_L (by decide +kernel)
def s31_Z : List SliceD := [(1431655765,6,[1,2,3,4],false),(4278255360,6,[0,1,2,4],false),(252645135,5,[0,1,4,3],false),(2863311530,4,[3,4,2,1],true),(255,4,[1,0,2],false),(13056,3,[0,2],false),(1114129,3,[2,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(6,[]),(5,[]),(4,[]),(2,[]),(2,[(1,0,2)]),(3,[(0,0,1)]),(0,[(3,2,3)]),(2,[(1,0,2),(0,2,3)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,4,6,7,9,10,11,12,14,15,16,17,18,19,22,23,24,25],[0,5,8,13,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,16,64,128,512,1024,2048,4096,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432]
def s31_QM : List Nat := [1,32,256,8192,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 11 11 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffffaaaaffffaaaa,0xff000000ff000000,0xf0f0a0a0f0f0a0a,0xfcfcfcfcfcfcfcfc,0xeeeeeeeeeeeeeeee,0x3030303030303030,0xcc00cc00cc00cc00,0xfffff0f0fffff0f0]]
def s31_P_4 : List (List Nat) := [[10]]
def s31_d_4 : List (List Nat) := decS s31_W 1 [5640309]
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s31_P_4 1 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 1 = s31_d_4.length := by decide +kernel
def s31_P_5 : List (List Nat) := [[11,4,2,10,8,9]]
def s31_d_5 : List (List Nat) := decS s31_W 2 [94627879391350]
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 1) (nx := s31_x_4) (decH s31_P_5 8 [1359229186]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 2 = s31_d_5.length := by decide +kernel
def s31_P_6 : List (List Nat) := [[4,3,6,2,5,12,7,11]]
def s31_d_6 : List (List Nat) := decS s31_W 8 [0x465231052310905,0x3041952380452381,0x3923104621029452,2494533]
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 2) (nx := s31_x_5) (decH s31_P_6 37 [72341272421414401,0x4203131010202012,327968]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 8 = s31_d_6.length := by decide +kernel
def s31_P_7 : List (List Nat) := [[4,1,6,0,11,12,13,14,15,16,17,18]]
def s31_d_7 : List (List Nat) := decS s31_W 1 [2297925]
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 8) (nx := s31_x_6) (decH s31_P_7 17 [0x1921009182760543,4752]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 12298429810311220416
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,20,21),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s32_B s10_B s10_L (by decide +kernel)
def s32_Z : List SliceD := [(252645135,6,[0,1,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[6,7,10,11,14,15,18,19,21,23,25,27,29,31],[0,1,2,3,4,5,8,9,12,13,16,17,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [64,128,1024,2048,16384,32768,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s32_QM : List Nat := [1,2,4,8,16,32,256,512,4096,8192,65536,131072,1048576,4194304,16777216,67108864,268435456,1073741824]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s32_P_6 : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := decS s32_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s32_P_6 1 [0]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 12298392341016521388
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s33_B s1_B s1_L (by decide +kernel)
def s33_Z : List SliceD := [(3855,3,[0,1,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s33_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s33_P_3 : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := decS s33_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s33_P_3 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def stop_T : Nat := 2097865402085142186
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,42,46),(3,2,10),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,10,[1,4,0,2,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,10,[3,4,1,0,5],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,9,[1,3,0,2,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,9,[1,3,4,5,0],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18374966859414961920,8,[4,1,0,2,5],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,7,[2,0,3,4,1],true) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (16557098929935,7,[1,3,0,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (264913582878960,7,[0,1,3,5],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (57421771435671756,6,[4,0,2,5],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (71777214277877760,6,[2,0,1,4],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (225176545447116,6,[3,0,2,5],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (5787213827046133840,6,[4,3,5,1],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (723401728380766730,6,[5,4,3,1],true) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17294086455919964160,6,[4,1,0,5],false) := mkSlice (w := 12) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (280375465148160,6,[1,0,2,5],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4042322160,6,[1,3,0,4],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (217020518514230019,6,[5,3,4,0],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (252645135,6,[1,3,0,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (281470681743360,6,[2,0,1,3],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (6124988953138320640,5,[4,1,5,2],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14757395255531667456,4,[2,0,3,4],true) := mkSlice (w := 34) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (52982716575792,4,[0,5,3],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3311419785987,4,[0,5,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (264913582817280,4,[0,1,3],true) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (5764695485306654720,4,[4,1,5],false) := mkSlice (w := 12) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18374686479671623680,3,[2,0,1],true) := mkSlice (w := 56) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (11038065950720,3,[1,3],true) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (196611,3,[0,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (50332416,3,[0,4],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (805318656,3,[0,4],false) := mkSlice (w := 12) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (51539607564,3,[0,5],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (70643622101056,3,[3,5],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (824633721024,3,[0,5],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,10,[1,4,0,2,5],false),(17361641481138401520,10,[3,4,1,0,5],false),(281470681808895,9,[1,3,0,2,5],false),(1085102592571150095,9,[1,3,4,5,0],false),(18374966859414961920,8,[4,1,0,2,5],false),(18446744069414584320,7,[2,0,3,4,1],true),(16557098929935,7,[1,3,0,5],false),(264913582878960,7,[0,1,3,5],false),(57421771435671756,6,[4,0,2,5],false),(71777214277877760,6,[2,0,1,4],true),(225176545447116,6,[3,0,2,5],false),(5787213827046133840,6,[4,3,5,1],false),(723401728380766730,6,[5,4,3,1],true),(17294086455919964160,6,[4,1,0,5],false),(280375465148160,6,[1,0,2,5],false),(4042322160,6,[1,3,0,4],false),(217020518514230019,6,[5,3,4,0],false),(252645135,6,[1,3,0,4],false),(281470681743360,6,[2,0,1,3],true),(6124988953138320640,5,[4,1,5,2],false),(14757395255531667456,4,[2,0,3,4],true),(52982716575792,4,[0,5,3],false),(3311419785987,4,[0,5,3],false),(264913582817280,4,[0,1,3],true),(5764695485306654720,4,[4,1,5],false),(18374686479671623680,3,[2,0,1],true),(11038065950720,3,[1,3],true),(196611,3,[0,4],false),(50332416,3,[0,4],false),(805318656,3,[0,4],false),(51539607564,3,[0,5],false),(70643622101056,3,[3,5],false),(824633721024,3,[0,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,2)]),(0,[(2,0,2)]),(1,[(0,2,3)]),(0,[(0,0,2)]),(2,[]),(3,[]),(1,[(2,2,3)]),(1,[(1,1,3)]),(1,[(0,3,4)]),(0,[(3,2,4)]),(0,[(1,2,4)]),(1,[(3,3,4)]),(0,[(0,0,3)]),(0,[(2,0,1)]),(1,[(3,1,2)]),(0,[(0,0,4)]),(0,[(2,0,4)]),(1,[(0,2,4)]),(0,[(3,0,4)]),(0,[(1,0,4)]),(1,[(1,0,1)]),(4,[]),(1,[(1,1,4)]),(1,[(3,1,4)]),(0,[(0,0,2),(1,0,2)]),(0,[(3,0,2),(2,0,2)]),(0,[(0,0,2),(1,1,5)]),(1,[(0,2,3),(1,1,5)]),(27,[]),(15,[]),(0,[(0,0,2),(0,4,5)]),(1,[(0,2,3),(1,4,5)]),(0,[(0,0,2),(2,4,5)]),(1,[(0,2,3),(1,2,3)]),(0,[(0,0,2),(1,1,2)]),(0,[(0,0,2),(1,2,4)]),(0,[(0,0,3),(0,0,2)]),(0,[(0,3,4),(0,0,2)]),(1,[(0,2,3),(1,0,1)]),(0,[(1,1,4)]),(1,[(0,2,3),(1,1,4)]),(1,[(2,2,3),(1,2,3)]),(1,[(1,2,3),(1,1,3)]),(0,[(1,1,2),(1,0,2)]),(3,[(3,2,4)]),(1,[(3,1,3)]),(0,[(3,1,2)]),(0,[(1,0,2),(3,1,2)]),(1,[(3,1,3),(1,2,3)]),(0,[(0,2,4)]),(1,[(2,3,4)]),(1,[(3,2,3)]),(1,[(0,2,4),(1,2,3)]),(0,[(1,0,2),(0,3,5)]),(1,[(1,1,2),(1,3,5)]),(0,[(1,0,2),(3,1,5)]),(1,[(1,2,3),(3,1,5)]),(0,[(1,0,2),(0,4,5)]),(0,[(1,0,2),(0,3,4)]),(1,[(1,2,3),(1,0,1)]),(0,[(1,0,2),(1,1,4)]),(0,[(3,1,4)]),(0,[(3,0,2),(1,1,5)]),(1,[(3,2,3),(1,1,5)]),(0,[(3,0,2),(2,4,5)]),(1,[(3,2,3),(2,2,3)]),(0,[(3,0,2),(1,1,2)]),(1,[(3,2,3),(1,1,3)]),(0,[(3,0,2),(1,2,4)]),(20,[]),(0,[(3,0,2),(3,2,4)]),(1,[(1,2,3)]),(1,[(3,2,3),(0,2,4)]),(1,[(2,2,4),(3,2,3)]),(1,[(3,2,3),(1,0,1)]),(0,[(3,0,2),(1,1,4)]),(1,[(3,2,3),(1,1,4)]),(1,[(3,1,4),(3,2,3)]),(1,[(2,2,3),(1,1,5)]),(0,[(2,0,2),(1,1,5)]),(1,[(3,1,2),(3,3,5)]),(0,[(2,0,2),(0,4,5)]),(1,[(2,2,3),(1,4,5)]),(0,[(2,0,2),(2,4,5)]),(0,[(0,0,3),(2,0,2)]),(0,[(0,3,4),(2,0,2)]),(1,[(2,2,3),(1,0,1)]),(1,[(2,2,3),(1,1,4)]),(0,[(0,0,3),(1,1,2)]),(2,[(0,0,3)]),(1,[(1,1,3),(0,2,5)]),(0,[(1,1,2),(3,0,5)]),(1,[(1,1,3),(3,2,5)]),(1,[(0,2,4),(1,1,3)]),(0,[(0,0,4),(1,1,2)]),(1,[(2,2,4),(1,1,3)]),(0,[(0,3,4),(1,1,2)]),(2,[(0,3,4)]),(1,[(1,1,3),(1,4,5)]),(1,[(1,1,3),(3,4,5)]),(1,[(3,1,3),(1,2,5)]),(1,[(3,1,3),(2,2,5)]),(1,[(3,1,3),(1,4,5)]),(0,[(3,1,2),(2,4,5)]),(0,[(3,1,2),(1,2,4)]),(0,[(3,1,2),(3,2,4)]),(0,[(0,0,3),(3,1,2)]),(1,[(3,1,3),(0,2,4)]),(0,[(3,1,2),(0,0,4)]),(1,[(2,2,4),(3,1,3)]),(0,[(0,3,4),(3,1,2)]),(1,[(0,3,4),(1,2,5)]),(1,[(0,3,4),(2,2,5)]),(0,[(0,2,4),(2,0,5)]),(1,[(0,3,4),(1,1,5)]),(0,[(0,2,4),(1,1,5)]),(0,[(3,2,4),(0,2,4)]),(0,[(0,2,4),(1,2,4)]),(0,[(0,0,3),(0,2,4)]),(0,[(0,3,4),(0,2,4)]),(1,[(0,3,4),(1,0,1)]),(0,[(0,0,3),(1,2,4)]),(1,[(1,1,2),(1,3,4)]),(3,[(1,0,2)]),(1,[(3,1,2),(1,3,4)]),(1,[(1,3,4),(0,2,5)]),(0,[(1,2,4),(3,1,5)]),(1,[(2,3,4),(2,2,5)]),(0,[(2,2,4),(2,0,5)]),(0,[(2,2,4),(2,3,5)]),(1,[(2,3,4),(1,1,5)]),(0,[(2,2,4),(1,1,5)]),(0,[(2,2,4),(3,2,4)]),(0,[(2,2,4),(1,0,1)]),(1,[(1,3,4)]),(1,[(2,3,4),(1,0,1)]),(1,[(3,3,4),(1,2,5)]),(1,[(3,3,4),(2,2,5)]),(0,[(0,0,3),(3,2,4)]),(1,[(3,3,4),(1,1,2)]),(0,[(0,3,4),(3,2,4)]),(0,[(0,0,3),(0,0,4)]),(1,[(1,2,4)]),(0,[(0,0,3),(2,0,4)]),(3,[(3,2,3)]),(1,[(1,1,2),(3,3,5)]),(0,[(1,0,1),(3,2,5)]),(1,[(3,1,2),(1,1,2)]),(0,[(0,3,4),(1,0,1)]),(0,[(1,0,1)]),(1,[(1,1,2),(3,4,5)]),(0,[(2,0,1),(1,2,5)]),(1,[(3,1,2),(1,3,5)]),(0,[(2,0,1),(2,2,5)]),(0,[(0,0,4),(1,2,5)]),(0,[(0,0,4),(2,2,5)]),(0,[(0,0,4),(0,3,5)]),(1,[(0,2,4),(1,1,5)]),(0,[(0,0,4),(1,1,5)]),(1,[(0,2,4),(1,2,4)]),(0,[(0,3,4),(0,0,4)]),(1,[(0,2,4),(1,0,1)]),(1,[(0,2,4),(1,1,4)]),(0,[(1,0,4),(0,2,5)]),(1,[(1,2,4),(3,3,5)]),(0,[(1,0,4),(3,2,5)]),(0,[(1,0,4),(0,3,5)]),(1,[(1,0,1),(1,2,4)]),(1,[(1,2,4),(3,0,5)]),(1,[(2,2,4),(1,3,5)]),(0,[(2,0,4),(1,2,5)]),(0,[(2,0,4),(2,2,5)]),(0,[(2,0,4),(1,1,5)]),(1,[(2,2,4),(1,1,5)]),(1,[(2,2,4),(3,2,4)]),(1,[(2,2,4),(1,0,1)]),(1,[(2,2,4),(1,1,4)]),(1,[(2,2,4),(3,1,4)]),(1,[(3,2,4),(1,3,5)]),(0,[(3,0,4),(1,2,5)]),(0,[(3,0,4),(2,2,5)]),(0,[(3,0,4),(1,1,5)]),(1,[(3,2,4),(1,1,5)]),(0,[(0,3,4),(3,0,4)]),(1,[(3,2,4),(1,0,1)]),(0,[(3,1,4),(0,3,4)]),(1,[(1,0,1),(0,3,5)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(1,[(1,0,1),(3,3,5)]),(2,[(0,0,1)]),(1,[(1,0,1),(0,2,5)]),(0,[(0,0,1)]),(1,[(1,0,1),(3,2,5)]),(2,[(0,1,3)]),(1,[(1,0,1),(1,1,4)]),(1,[(1,0,1),(0,4,5)]),(2,[(0,1,4)]),(1,[(1,0,1),(3,4,5)]),(1,[(1,1,4),(0,3,5)]),(1,[(1,1,4),(3,3,5)]),(1,[(1,1,4),(0,2,5)]),(1,[(1,1,4),(3,2,5)]),(1,[(3,1,4),(1,3,5)]),(0,[(3,1,4),(1,2,5)]),(0,[(3,1,4),(2,2,5)]),(0,[(2,0,2),(0,0,2)]),(16,[]),(31,[]),(0,[(0,3,4)]),(1,[(1,0,1),(0,2,3),(1,1,6)]),(1,[(3,2,4)]),(18,[]),(17,[]),(0,[(1,1,2)]),(0,[(0,0,2),(1,0,2),(3,5,6)]),(1,[(0,2,3),(1,2,3),(3,5,6)]),(0,[(0,0,2),(1,2,4),(3,5,6)]),(2,[(2,0,2)]),(0,[(3,0,2),(0,3,4)]),(0,[(0,0,1),(2,2,5)]),(1,[(0,2,3),(1,0,1),(3,5,6)]),(0,[(1,1,2),(0,0,5)]),(1,[(1,1,4),(0,2,3),(2,5,6)]),(3,[(3,3,4),(1,1,5)]),(1,[(2,3,4),(1,0,5)]),(0,[(2,2,4)]),(0,[(1,0,2)]),(1,[(1,2,3),(3,0,5)]),(1,[(2,3,4),(1,2,5)]),(0,[(0,0,3),(2,4,5)]),(1,[(0,2,4),(1,2,3),(3,5,6)]),(0,[(1,0,2),(0,3,5),(2,4,6)]),(8,[]),(1,[(1,2,3),(3,0,5),(1,1,6)]),(4,[(0,3,4)]),(4,[(1,0,4)]),(3,[(1,1,2)]),(3,[(1,2,3)]),(3,[(3,0,4)]),(0,[(0,3,4),(2,0,5)]),(0,[(1,0,2),(0,3,4),(2,5,6)]),(4,[(1,1,2)]),(1,[(1,2,3),(1,0,1),(0,5,6)]),(13,[]),(1,[(1,2,3),(1,0,1),(1,1,4)]),(11,[]),(1,[(3,2,3),(1,4,5)]),(1,[(1,3,4),(3,2,5)]),(1,[(1,0,1),(1,3,4)]),(1,[(1,3,4),(3,1,5)]),(1,[(3,3,4),(1,1,5)]),(0,[(3,2,4),(1,1,5)]),(1,[(3,3,4),(1,0,1)]),(0,[(3,0,2),(0,3,4),(1,5,6)]),(4,[(3,1,2)]),(24,[]),(1,[(3,2,3),(1,0,1),(1,1,4)]),(1,[(1,1,4),(3,2,3),(2,5,6)]),(0,[(1,1,4),(3,0,2),(2,5,6)]),(1,[(1,0,1),(2,2,3),(1,1,6)]),(4,[(0,1,3)]),(2,[(0,0,2)]),(0,[(3,1,2),(1,1,2)]),(0,[(0,0,3),(0,0,4),(1,1,2)]),(0,[(0,0,4),(1,2,5),(1,1,2)]),(0,[(1,1,2),(0,0,4),(2,2,6)]),(0,[(0,0,4),(0,3,5),(1,1,2)]),(1,[(0,2,4),(1,1,3),(1,5,6)]),(1,[(1,1,3),(2,2,4),(1,1,6)]),(2,[(0,3,4),(2,0,5)]),(0,[(1,1,2),(0,3,4),(2,0,6)]),(1,[(0,2,4),(3,1,3),(1,2,6)]),(0,[(0,0,3),(3,1,2),(1,4,6)]),(1,[(3,1,3),(0,2,4),(1,5,6)]),(0,[(3,1,2),(0,0,4),(1,2,6)]),(0,[(3,1,2),(0,0,4),(2,2,6)]),(0,[(3,1,2),(0,0,4),(0,3,6)]),(1,[(2,2,4),(3,1,3),(1,5,6)]),(1,[(3,1,3),(2,2,4),(1,3,6)]),(0,[(3,1,2),(0,3,4),(2,0,6)]),(1,[(2,2,4)]),(1,[(1,0,1),(0,3,4),(1,1,6)]),(0,[(0,2,4),(1,2,4),(3,5,6)]),(2,[(3,2,4)]),(3,[(3,3,4)]),(0,[(0,0,3),(1,2,4),(3,1,6)]),(0,[(1,2,4),(0,0,5)]),(1,[(1,1,2),(1,0,1),(1,3,4)]),(3,[(1,0,2),(1,1,2)]),(0,[(1,0,1),(1,2,4)]),(4,[(1,2,4)]),(9,[]),(1,[(1,2,3),(3,4,5)]),(0,[(0,0,3),(2,2,4)]),(4,[(1,0,1)]),(1,[(2,3,4),(1,0,5),(3,1,6)]),(0,[(3,2,4),(2,0,5)]),(1,[(2,3,4),(1,0,1),(3,5,6)]),(0,[(0,0,3),(3,2,4),(2,0,6)]),(1,[(2,1,2),(3,3,4)]),(2,[(0,2,4)]),(0,[(0,0,4),(0,0,3),(2,4,6)]),(3,[(1,0,3)]),(0,[(2,0,4),(0,0,3),(2,4,6)]),(2,[(0,0,3),(2,4,5)]),(3,[(1,0,3),(3,1,5)]),(2,[(0,0,3),(2,1,5)]),(0,[(0,0,3),(1,1,4)]),(0,[(1,1,4),(0,0,3),(2,5,6)]),(4,[(1,0,1),(0,2,5)]),(4,[(1,0,1),(3,2,5)]),(2,[(0,0,4)]),(1,[(1,1,2)]),(0,[(2,1,3),(1,0,1)]),(0,[(1,0,1),(0,3,5)]),(0,[(0,3,4),(1,0,1),(3,5,6)]),(1,[(1,1,2),(1,0,1),(0,2,6)]),(1,[(1,1,2),(1,0,1),(3,2,6)]),(1,[(1,0,1),(1,1,2),(1,4,6)]),(1,[(1,0,1),(1,1,2),(3,4,6)]),(0,[(0,1,4)]),(1,[(1,1,2),(3,4,5),(1,3,6)]),(0,[(1,0,1),(3,4,5),(1,2,6)]),(1,[(0,2,4),(1,3,5),(3,1,6)]),(0,[(0,0,4),(1,2,5),(3,1,6)]),(0,[(0,0,4),(2,2,5),(1,1,6)]),(1,[(0,2,4),(1,3,5)]),(0,[(0,0,4),(2,2,5),(0,3,5)]),(0,[(0,3,4),(0,0,4),(2,2,6)]),(0,[(0,0,4),(0,3,4),(2,0,6)]),(0,[(0,0,4),(0,3,5),(1,1,4)]),(1,[(1,0,1),(0,2,4),(1,1,6)]),(1,[(0,2,4),(1,2,4),(3,5,6)]),(1,[(0,2,4),(1,0,1),(1,1,4)]),(0,[(0,0,4),(1,1,4)]),(1,[(0,2,4),(1,1,4),(3,3,6)]),(1,[(1,0,1),(1,2,4),(0,5,6)]),(0,[(1,0,4),(0,1,5)]),(1,[(2,2,4),(1,3,5),(3,1,6)]),(1,[(1,0,1),(2,2,4),(1,3,6)]),(1,[(1,0,1),(2,2,4),(1,1,6)]),(1,[(2,2,4),(1,0,1),(1,1,4)]),(0,[(0,3,4),(3,0,4),(2,2,6)]),(1,[(1,0,1),(3,2,4),(1,1,6)]),(0,[(3,0,4),(0,3,4),(2,0,6)]),(0,[(1,1,4),(0,3,4),(2,0,6)]),(2,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(1,1,4)]),(0,[(0,1,2),(1,1,4)]),(1,[(1,0,1),(0,3,5),(1,1,4)]),(1,[(1,0,1),(3,3,5),(1,1,4)]),(0,[(2,1,2)]),(2,[(0,0,1),(1,2,5)]),(2,[(0,0,1),(2,2,5)]),(0,[(0,0,1),(1,1,4)]),(2,[(0,1,3),(2,0,5)]),(2,[(0,1,3),(2,4,5)]),(1,[(1,0,1),(1,1,4),(0,3,6)]),(0,[(1,1,4),(0,2,5)]),(1,[(1,0,1),(1,1,4),(3,3,6)]),(0,[(1,1,4),(3,2,5)]),(1,[(1,0,1),(1,1,4),(3,2,6)]),(0,[(2,1,3),(1,1,4)]),(0,[(1,1,4),(0,3,5)]),(1,[(1,0,1),(0,4,5),(1,1,4)]),(1,[(1,0,1),(3,4,5),(1,1,4)]),(0,[(0,1,4),(1,2,5)]),(0,[(0,1,4),(2,2,5)]),(1,[(1,1,4),(3,3,5),(0,2,5)]),(2,[(0,0,2),(2,4,5)]),(12,[]),(3,[(1,1,2),(1,2,3)]),(26,[]),(1,[(1,1,4),(1,2,3),(1,0,1),(0,6,7)]),(0,[(1,1,4),(1,0,2),(0,1,6)]),(10,[]),(1,[(1,0,1),(3,3,4),(1,1,6)]),(1,[(1,0,1),(1,1,4),(3,2,3),(2,6,7)]),(1,[(1,1,3),(0,2,4),(1,3,6)]),(15,[(1,2,3)]),(1,[(3,1,3),(0,2,4),(1,3,6)]),(15,[(2,2,3)]),(0,[(0,0,3),(1,2,4),(3,5,6)]),(18,[(0,2,3)]),(21,[]),(25,[]),(9,[(3,0,2)]),(0,[(2,2,4),(0,0,3),(1,5,6)]),(0,[(1,1,4),(0,0,3),(2,1,6)]),(32,[]),(0,[(0,0,1),(0,3,5)]),(1,[(1,1,2),(1,0,1)]),(0,[(0,1,3),(0,4,5)]),(22,[]),(1,[(1,0,1),(0,2,4),(1,3,6)]),(2,[(0,0,1),(2,4,5)]),(0,[(0,0,1),(0,0,4),(1,1,4)]),(1,[(0,2,4),(1,0,1),(1,1,4),(3,3,7)]),(0,[(0,0,4),(1,1,4),(3,2,6)]),(0,[(1,0,4),(0,1,5),(0,3,6)]),(23,[]),(0,[(1,1,4),(0,3,4),(2,1,6)]),(1,[(1,0,1),(1,1,4),(0,3,5),(2,6,7)]),(4,[(1,0,4),(3,2,5)]),(1,[(1,0,1),(0,2,5),(2,3,6)]),(0,[(0,0,1),(1,2,5)]),(1,[(1,0,1),(0,2,5),(1,3,6)]),(0,[(0,0,1),(1,1,4),(0,2,6)]),(0,[(0,0,1),(1,1,4),(3,2,6)]),(29,[]),(1,[(1,0,1),(0,4,5),(1,1,4),(0,3,7)]),(14,[(0,1,3)]),(1,[(1,0,1),(0,4,5),(1,1,4),(3,3,7)]),(14,[(3,1,3)]),(6,[(3,1,3)]),(1,[(1,0,1),(0,4,5),(1,3,6)]),(4,[(0,3,4),(1,0,4)]),(30,[]),(14,[]),(20,[(1,2,3)]),(0,[(0,0,1),(0,0,4),(1,1,4),(3,2,7)]),(5,[(1,2,3),(0,4,5),(2,1,6)]),(4,[(0,3,4),(1,0,4),(3,2,6)]),(0,[(1,1,4),(3,2,5),(0,0,1),(1,6,7)]),(19,[(1,0,2)]),(19,[(0,2,3),(1,0,2)]),(28,[]),(0,[(0,0,4),(1,1,4),(3,2,6),(0,0,1),(1,7,8)]),(7,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,9,10,11,13,14,15,16,18,19,20,22,23,24,26,27,28,30,31,32,33,34,36,37,38,40,42,43,44,48,50,51,52,56,58,59,60],[0,2,4,6,8,12,17,21,25,29,35,39,41,45,46,47,49,53,54,55,57,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,512,1024,2048,8192,16384,32768,65536,262144,524288,1048576,4194304,8388608,16777216,67108864,134217728,268435456,1073741824,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,1099511627776,4398046511104,8796093022208,17592186044416,281474976710656,1125899906842624,2251799813685248,4503599627370496,72057594037927936,288230376151711744,576460752303423488,1152921504606846976]
def stop_QM : List Nat := [1,4,16,64,256,4096,131072,2097152,33554432,536870912,34359738368,549755813888,2199023255552,35184372088832,70368744177664,140737488355328,562949953421312,9007199254740992,18014398509481984,36028797018963968,144115188075855872,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 432 432 16777215 40 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffffff00000000,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffffff00ffffff00,0xffffffffffff0000,0xf0f0f0f000000000,0xffffccccffffcccc,0xcccccccc00000000,0xc0c0c0c0c0c0c0c0,0xc0c0c0ccccccccc,0xcccccc00cccccc00,0x2222222222222222,0x8888888888888888],[0x5555555500000000,0xffffffffaaaaaaaa,0xaaaa0000aaaa,0xffffaaaaffffaaaa,3435973836,0x5555555555550000,0x4444444444444444,0xaaaaaaaa00000000,0xeeeeeeeeeeeeeeee,0x3333333300000000,0xf0f0f000f0f0f000,0x222222aa222222aa,0x3f3f3f3f00000000,2863311530,0x3333333333330000,0xffff00000000],[0xaaaaaaaaaaaa0000,0x22222222aaaaaaaa,0xaaaaaa00aaaaaa00,0xffffccccffff0000,0xffffff0000000000,0xffff8888ffff8888,0xffff5555ffff0000,0xffffffffcccccccc,0xeeeeeeaaeeeeeeaa,0xee00ee00ee00ee,0xff00ff00ffaaffaa,0x333333ff33330000,0xc0c0c0c000000000,0x3333330033333300,0xff00ff00cc00cc,0x88888888aaaaaaaa],[0xf0f0f0f0f0f00000,0xeeeeeeeeaaaaaaaa,4294954188,0xcccccccccccc0000,0xcccc0000cccc,0x5555550055555500,0x7777777777770000,0xeeeeee00eeeeee00,0x3f3f3f3f3f3f0000,0x88888888cccccccc,0xdddddddd00000000,0xffffaaaaffff0000,0xdddddddddddd0000,4008636142,0xffff4444ffff4444,0xf0f0c0c0f0f0c0c0],[0x3f3f3f003f3f3f00,0xf0f0f00ffffff00,733007751850,0x7777777700000000,0xffffffff22222222,0xffff3333ffff0000,0xcccccccceeeeeeee,0xaaaaaaaaeeeeeeee,0xf2f2f2f222222222,0xc0c0c000c0c0c000,0x888888888888aaaa,0xf0f0c0cffffcccc,0xcccccccc88888888,0x3333333322222222,0xffff0000ffffcccc,0xaaaaaaaa22222222],[0xaaaaaaaa88888888,0x555555ff55550000,0xffff0000aaaa,0x6666666666666666,0xeeeeeeee00000000,0xffff2222ffff2222,0x55555555aaaaaaaa,0xffffff0055555500,0xaaaa8888aaaa8888,0xdddddd55dddd0000,0xbbbbbbffbbbbaaaa,0xe0e0e0eeeeeeeee,0x222222222222aaaa,37529424276138,4294967040,0xffff2222ffffaaaa],[0x33333333cccccccc,0xddddddddcccccccc,0x222222aa22220000,0xf3f3f3ff33330000,0x1111115511110000,0xdddddd55ddddcc00,0xf3f3f30033333300,0xc0c0c0cc000000cc,0x3f3f3f3fffff0000,0xcccccc0000000000,0x33333300ffffff00,879609302220,0xf0f0f00000000000,0xffff7777ffff0000,0x7777777722222222,0xeeee0000eeee],[0x33332222ffffaaaa,0xc0c0ccc0c0c0ccc,0xc0c0c0c0eaeaeaea,0xffff8888ffffcccc,0xaaaa8888ffffcccc,0xffffffaaaaaaaaaa,0xeeee0000aaaa,0xffffff00cccccc00,0xc0c0c0c0c0ccccc,0xffffffff88888888,0xcccceeeecccceeee,0xcccccccc44444444,0x5555555544444444,0xf2f2f2fa222222aa,0x888888008888aaaa,0xccccccff00000000],[0xffffffffffff8888,0x1f1f1f1f00000000,0xffffddddffffcccc,0xf0f3f3f00000000,0xf0f0fff00000000,0xffffffffffffcccc,0xffffeeeeffffaaaa,0xf0f0c0c0f0f00000,0xe0e0e0e0e0e0e0e0,0xffffffff44444444,0xbbbbbbbb00000000,4294945450,0x3333222233332222,0xcccc4444cccc4444,0xffffffff0000aaaa,0xeeeeeeeecccccccc],[0x44444444cccccccc,0xf0f0f0f050505050,0xffff0000ffffaaaa,0x5555444455554444,0xffffcccc00000000,0xf0f0f0f0c0c0c0c0,0xbbbbbbbbaaaaaaaa,0xe2e2e2aae2e2e2aa,0x333333ff222222aa,0xc0c0c0ff00000000,0xeeeeeeccaaaaaa00,0xc0c0c00cccccc00,0xf3f3f3f033333300,0xffffffff222222aa,0xf3f3f33300000000,0xf3f3f333f3f30000],[0xf0f0fffffff0000,0x777700002222,0xffff8888ffff0000,0xffff7777ffff2222,0xffff00eeffff00ee,0xffffeeeeffff0000,0xffffddddffff0000,0xdddddd00dddddd00,0xffff4444ffff0000,0xffffbbbbffff0000,0xbbbbbbbbbbbb0000,0xcccc8888ffffaaaa,0xffff4444ffffcccc,0x55554444ffffcccc,0x3f3f3f3f2a2a2a2a,0xffffccccffff8888],[0xc0c0c0c4c4c4c4c,0xffffccccffff4444,0xff000000ffaa,0xaaaaaa00ffffff00,0xffff3f3fffff0000,0xffffeeeeaaaaaaaa,0xaaaaaaaaffffeeee,0xffffaaaaffff8888,0xffff5555ffff4444,0xffffff0033333300,0xffff8888ffffaaaa,0xffff0c0cffffcccc,0x333333ff00000000,0xcccccccc000000cc,0x888888888888cccc,0x8888888800000000],[0xd0d0d0d0d0d0d0d0,37529424241186,0x4444444400000000,43690,0xcccceeee0000aaaa,0xf0f0f0f0a0a0a0a0,0xaaaa0000aaaaaaaa,0xaaaa2222aaaa2222,0xf0f0f0f030303030,0xc0c0c0c0f0f0f0f0,0x555555ff00000000,0xcccc8888cccc8888,0xffffaaaa00000000,0xffff555500000000,0x999999559999aaaa,0xf3f3e2e2ffffaaaa],[0xc0c0e2e20000aaaa,0x3f3f0ccc3f3f0ccc,0xf0f0c000ffffcccc,0xf0f0e2e2f0f0aaaa,0xffffddddffff8888,0x88888888eeeeeeee,0x6666666600000000,1717986918,0xe0e0e000e0e0e000,0x111111ff00000000,0xf0f0f2f200002222,0xd0d0d0d0d0d00000,0xc0c0c0c0ffffeaea,0xf3f3f2f233332222,37532860215022,0xc0c0e0ecccceeee],[0x3f3f3f3f00002a2a,0xc0c0c0c0c0c0eaea,0x8888888844444444,0xddddddddeeeeeeee,0xf0f0f00050505000,0xcccccc00eeeeeeaa,0xff80ff80ffaaffaa,0x3f3f3f0000000000,0xc0c0c000ffffff00,0xc0c0c0c0ffffffc0,0xf0f0ccc0f0f0ccc,880468282572,0xe2e2e2e2aaaaaaaa,0xbbbbbbbbeeeeeeee,0x8888888822222222,0xeeeeeeaaaaaaaaaa],[0x222222aaaaaaaaaa,0xf0f0f000c0c0c000,0xaaaaaa00eeeeeecc,0xe0e0e0a0e0e0e0a0,0xd0d0d050d0d0d050,0xc0c0c000cccccccc,0xf0f0fff0f0f0000,0x777700000000,0xffff0000ffff8888,0xdddddddd88888888,0x7777777744444444,0xbbbbbbbb88888888,0x8888880088888800,0x7777770077777700,0x8888888888880000,0x44444444eeeeeeee],[0xeeeeeeee44444444,0x22222222eeeeeeee,0xeeeeeeee22222222,0xffff1111ffff0000,0xeeeeeeeeeeee0000,0xf0f0f0f020202020,0xd0d0d0d000000000,0xff00ff00440044,0x4444440044444400,0xbbbbbb00bbbbbb00,0x3333777700000000,0xccccdddd00000000,0xffffaaaacccc8888,0xffffaaaa33332222,0xff00ff00ffffffaa,0xcc00ee00cc00ee],[0xcccccccc00008888,0xcccccccccccceeee,0xcccccccccccc4444,0x8888cccccccc,0xffff5555cccc4444,0xaaaacccceeee,0x3333bbbb0000aaaa,0xee00ee00cc00cc,0x55555555cccccccc,0xaaaaaaaacccccccc,0xaaaaaa0000000000,0x55555500ffffff00,0xffffccccaaaa8888,0x33333333aaaaaaaa,0xccccccccaaaaaaaa,0xffffff00aaaaaa00],[0xffffcccc55554444,0x88880000cccc,0x5555550000000000,0xbfbfbfbfaaaaaaaa,0x80808080aaaaaaaa,0x5555777700000000,0xffff00ffffff00cc,0xaaaa0000eeee,0xffffaaaaffff2222,0xbbbb0000aaaa,0xcccccc00ffffff00,0xaeaeaeaeeeeeeeee,0xa2a2a2a222222222,0x444444cc444444cc,0xffffffffaaaaaa00,0x888888cc888888cc],[0xaaaaaaff00000000,0xbbbbbbaabbbbbbaa,0x888888aa888888aa,0xaaaaaaaaffffffaa,0xaaaaaaaa000000aa,0xc0c0c0c0c0c00000,0x888800008888,2290649224,0xffffeeeeffffeeee,0xffffffffeeeeeeee,0x1111111100000000,0x2222222200000000,572662306,75058848482372,1145324612,0xffffffffffffaaaa],[93823560581120,0xaaaa00000000,56294136348672,0xaaaaeeeeaaaaeeee,0xcccc00000000,0xffffffff0000cccc,52428,0xffff333300000000,0xffff0000cccc,0xaaaaffffaaaaaaaa,0xccccffffcccccccc,0xcccc0000cccccccc]]
def stop_P_4 : List (List Nat) := [[429,420]]
def stop_d_4 : List (List Nat) := decS stop_W 5 [0x1d91d57643d01d15,0xd56a1d111d056811,0x264158d56a1d10b1]
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_4 2 [16]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 5 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[429,210,420,392,403,433,432,434,435,436,430,375]]
def stop_d_5 : List (List Nat) := decS stop_W 23 [0x9080d62609e4d2a5,0x6764c1d190674194,0x1d10c9676d1d107a,0x92a676801d10676d,0xa67643d12a57681c,0x8107a2b676801d12,0xc92b6768c1d1066,0x1d676a1d102b6681,0x8111d02b668102b9,0x3d2b668102bb1d66,0xa66a1d102b568105,0x1e1d0c96761e1d07,0x91d6264c1d05a676,0x4153db1d6264111d,38]
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 5) (nx := stop_x_4) (decH stop_P_5 48 [0x6361041204190102,0x275150302131291,0x9024087120218203,2384]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 23 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[429,375,420,210,403,392,412,422,424,388,386,433,431,438,441,443],[432,30,434,435,436,437,439,440,442,425,445,446,447,448,450,451],[452,427,453,454,387,423,444,449,428,426,396]]
def stop_d_6_0 : List (List Nat) := decS stop_W 50 [0x761021d576810db6,0x676fc10578eb105,0x72643c49077683c1,0x5178d0623568d106,0xa9b5260940f4d623,0x2a52094907c56103,0x5761190fb6260929,0x5610fbb9561190fb,0x623fa17c576105d0,0xd02a626094fa2a,0xd5260900d2a52609,0x62698d1052649088,0x768108a67613b08a,0x1190f1d676190395,0x8d10661190f1d576,0x62aa44909a6235a,0x194909a623415d49,0x7a7764119080d774,0x102d0c97764102d0,0xd7764107a12d7764,0x94907a776410c912,0x776419490c977641,0x8106b6764190c94b,0xd1d105761025d576,0x7a3962605a39576,0x3957610c9396761,0x80d67605a39576ab,0x2a6768fa1576810,30337]
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 23) (nx := stop_x_5) (decH stop_P_6 200 [0x3212121012010101,0x601201523214212,0x510510103502109,0x236030303010201,0x703010202027902,0x4010ba0107030101,0x9203260890305101,0x7120211929103032,81287034648997921,0xb94a90204039501,0x41414103a9414202,0x20240101201031b9,0x1304315101521214,12961984713]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 40 [0x6812a526343d12a6,0x90c9776814907a77,0x2b5768102b676814,0x94b77635d1056810,0xc5761e1d0576810c,0x676107a8c67ba108,0x768109c67610c98c,0x81010d67681031d6,0x5a5724149080d776,0x7726401d107264fa,0xe4d12a672641c92a,0x2a7745d6412a6263,0x4107a2b7726401d1,0x92b77264c1d10726,0x64490c95a726410c,0x2b7264102b91d72,0x4102bb1d7264111d,0xc972641053d2b726,0x7655d10576463d10,0x665d10572665d106,0xdc96764107a22d72,0x6410c922d7264110,0x75d67632d109c67,0x6ba1075d576ba1]
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 23) (nx := stop_x_5) (decH stop_P_6 223 [0x31030e983d9d9020,0x2f91359411931020,0xda03130a69449120,0x2a1a050691959039,0x3010204039ea4a3a,0x4010206a45a03141,0x216a414fa12015a,0x107043130101310a,0x1301229321312130,0x308979302491c93,0x591e93083603083,0x90230bf91317a998,0x1a39a0261207a8a6,0x3a1aa0206022a19a,0x1b0101304a2023aa,0x18a3127091020210,0x901010101010920,257]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 90 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[429,375,420,210,412,396,403,388,392,374,214,431,422,378,30,258],[386,389,419,71,427,417,404,294,391,449,456,442,454,455,462,464],[465,471,472,491,406,432,433,434,248,435,436,441,443,444,445,446],[448,395,450,451,460,468,469,470,400,474,475,476,477,478,480,481],[483,484,485,489,494,495,496,507,517,519,376,377,437,380,440,447],[387,215,457,458,336,461,463,398,466,467,473,479,486,487,488,490],[492,493,497,405,498,408,409,424,500,502,504,506,411,512,513,413],[516,415,518,235,373,381,438,439,383,311,393,307,322,452,453,209],[397,459,399,401,402,482,428,425,407,499,501,503,410,505,508,509],[510,511,514,515,414,416,364,520,521,418]]
def stop_d_7_0 : List (List Nat) := decS stop_W 30 [0xa41072ca42d54107,0x2ca541090d78926c,0xa5410723541085d7,0x62b8d3541072cad,0x626ca810626ca129,0x6ca44906ca58106a,0xa1a10626ca404b62,0x673d26ca410726c,0x2642d41062695d41,0xac4c7235410c8d7,0x23540a0dd8d73541,0x4eb069626340a0d6,0xd823541a0de8d723,0x541072a5d3541052,0x541052d85d82a5d3,0x69626341052d723,0x2351290db7260929,0x35810db776810696,495398738802]
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 119 [0x3137137374010303,0x6906950303594130,85902850949056144,0xa2d1693030131313,0x1717371010313131,0x1030301030301069,0x1501030101ca0102,0xa101515202101590,12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 21 [0x6410db6726410db7,0x3a0b62357b10db72,0xb635103a4c62310,0x51083d4c6231083d,0x390b62b5d381063,0xb6a6738100b6231,0x1067581062d63810,0x6764b0d10626c5d4,0x351021d62631021d,0xeb106351021d6a67,0xeb106768f9106238,0x7264eb107231a]
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 103 [0x1010103134ca0101,72640417208932368,90091893581552018,0x2121da6212101009,0x21212ea1212126da,0x21218199eada2091,0x1210d01241202021,1182994]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 24 [0xbf8d106234faeb16,0x6234eb1009d723e,0xd541090d7724eb1,0x1062dac0d541072c,0x7bc35103a623519d,0xd5d4106235fc1c10,0x4105977641c10626,0xc106263fc10626da,0x59735fc106a6735f,0x776810596726810,0x5810596a723583c1,0xe5d10773583c1077,0x5972634fa5967264,0x261a105977264490,7]
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 185 [0xd101801212121212,0xd14914910121220,0x62fa1373137ea121,0x132023232fa0fa81,90986923811749907,0xb232120b62621201,0x2301039010621260,0x321211b212090b20,0xa90621202123212,0x212402011b212321,0x82121202402b9120,0x20210130d2049201,0x2120210104120240]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 29 [0x7b1059772643c107,0x1072357b3c107726,0x65c129062353c29d,0x5c1a106265c81062,0xd410626f5d410626,0x6d0676810d962606,0x62640d95a626411,0x23549d106235139d,0x818a72a93513b8a7,0x2a9351903972a935,0x72d723513b072d7,0x72358126d0723581,0x9059d72a93500a39,0xd62351069d623541,0x235189d062351079,0x8a99723513b041d7,0x351903999723513b,3076674066802]
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 147 [0x49390240d130d491,0x3901062121b140d1,72938517905414176,72340172838207745,0x5c2d1362b2d81303,0x1012151516931313,0x3163131203d2d13,0x2121a91212312312,0x3203e2d138138131,0x25153f2d13131531,150710981904]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 28 [0xd410623500a39997,0x397262c129062636,0x6262c810622c3510,0x99dd0d7262c1a10,0xd763410d0d63541,0x41046d62354a9d1d,0x39723510e920d726,0x676810e9673510e9,0x609129072631056d,0xd0689263107c7892,0x26096c1072609430,0x4b78926094490789,0x6091a10789260940,0x76d62666d4106892,0x35040d396235040d,0xf4d789263412a72,0x892631082d726341,151747559623]
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 152 [99102900830081810,0xe916931301030119,0x1036010360141301,0x3030631818101010,0x5053010310303030,0xd707030730303140,0x3030403030374050,0x6240574041210701,0x790430303036892,0x1010121059050d79,213353]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 24 [0x86d4106235dc0396,0x3a6231b192d0626,0x623129096d6231b1,0x63192d06231b1039,0x941062e0d3129062,0x260944904a72e0d0,0x1a10626091a104a7,0x2e0d3b9d1062e0d3,0xa5410726341c9d07,0xc626a2d41062a2dd,0x35400c5a72632900,0xda410726da129062,0x62da35103972693d,0x6da4109a726da810,166867898466]
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 103 [0x3130131314036892,0x1321818360101310,0x304303070419323,0x303012121403121,0x9531590105010103,97110241626296350,6069373726986262]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 23 [0x7920d826410b2d6,0x35107920d7209351,0x1079673510793972,0x3a6231a10a6d6768,0x23103a5b623d9d10,0x9103a626b6d103a6,0x3a635103a9b6260,0xd663103ab9663119,0x2631f9d0626310e9,0x609107c6726103a6,0x909b626094929062,0x90626aa129062612,0x7351190fb7761192,14245498806]
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 101 [0x1010160101605305,0x309181803021010,0x32b812b03030293,0x301c902010308059,0x203b230f92a23029,0x295052b01029182a,0x8101025b4b009010,1535455563]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := decS stop_W 21 [0x290b962650d12906,0x9a73510fbb96761,0x62310cb7c6726129,0x314907c6263105d0,0x3fa1296726107c62,0x10fb62631292a626,0xa129062610fb5726,0xd0676129051d676b,0x2351ab0fb726310a,0x41ec07260948b107,0xb6260910a3d62609,0x96c49063510a3d9,38]
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 138 [0xb8106b1014900901,0x9010301321812136,0xf9237b0160d0c915,0x7b82010f960d02a5,0x1f910103b2030121,0x3003d181014b0109,0x10309123d13d10f9,0x90c98009016b5b0,0x3101813102018012,0x9340103034030305,139603411714]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := decS stop_W 22 [0x910396266c109b6,0x20d526091020d626,0x4b62609849062610,0x72609108c6260980,0x94fa107264109a9b,0x12a626094fa16260,0x26094fa490726094,0x4902a726094fa496,0x626094492a626094,0x1082d626094900d0,0xd62609101ad62609,0xd261a106260910b3,0x94107261a109b6c3,2541264]
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 160 [0x20520c9201033d5,0x5052020602525252,0x20202068b2d9252,0x20d920202020206,0x2413202320323102,0x82300a23403b3408,0xa23024340820a40,0xb402ab020a4029b0,0xc9202a43d202ab9,0x5053d54242424202,0x9302518b21201012,121963267]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := decS stop_W 29 [0x94107260941d6d07,0x7264102ad62c2d60,0x48b1072aa5410d2d,0x77541190d2d726aa,0x3513b077648b1190,0x72aa61d54107261d,0x3b08a72353ad108a,0xa773513b08a72631,0x411908a726aa4108,0x8a7261d35810776,0xa77358108a726381,0x3541c98a77264108,0x1903962631903962,0x3b0626aa13b06735,0x7351190f1d776119,0xaa4107351190f1d6,0x35e3d1041d726d3d,0xd10626aa41041d72,2534115]
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 219 [0xe91313531023515,0xd051571710274202,0x1390390a91014070,0x9313203510140390,0x30a93590363d037a,0x3a101010373d13a9,0x543a10310120313,0x3a03903904394053,0x4a10101016371303,0x9044a10310120313,85907360345986195,0x8980d1a6590101a9,0x50295051a60280d1,0xd90d1a013a010091,0xd853090d815302a0,0x83d13174157571a0,0x5057570370d4937]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := decS stop_W 24 [0xaa4109a726aa8106,0x490626aa410cb726,0x626aa404b626aa4,0x14ad071d726aa1a1,0x6235405ad71d7354,0x63415d1077681190,0x9a7234194909a72,0x7641190cb7764119,0x3417ad626346ad16,84837647455684134,0x4b67641949067641,0x7761a11906764190,0x1190c9776411907a,0x4106767b11906764,159341]
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 190 [0xb202573019029505,0x54bb0540125714b,72922923653137779,0x3191a020b0d14a01,0x303c0d030208c0d0,0x202d0d125a03bb20,0x42010181012405a8,0xd00907a796a0203,8226480771339278,0x3d4020db79cb5a08,0x9014020eb39309,0xa311931030493402,0x1491049131cbf0d6,0x301d7afb13912010,0xa3d1fb13ebdbfb1,212871459025]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := decS stop_W 24 [0x10395b626f6d4106,0xd1062e2d31a10623,0x3541ec6b72e2d38a,0xa1062650d4109a72,0x77607d41062650d1,0x109ab972634109ad,0x8107761a10b96764,0x235106b397217d35,0x58106b72638106b7,0x6bc977264106b773,0x90626cc810623541,0x626cc1a10626cc44,0x768100a626300a39,0x1025d62627d10396,611]
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 118 [0xb3d2018b20160203,0x9009201010213010,0x94203132012131,0x302071310101291,0x8a2313128a020202,0x9021313148a01010,0x98a0102020202021,0x202190101900902,2583822889]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := decS stop_W 21 [0x2610396263d1d106,0x5107a39776103957,0x396a623505a39623,0x97735107a3977510,0x35ab039673510c93,0x8109a773505a3967,0x10cb6768109a6726,0x102a72638fa16768,0x37d6263812a62638,0x1067681490663810,0x6768104b626335d,40050205]
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 201 [0x10602902911d0202,0xa0092020200c61a0,0xc2020202962911d9,0x60204c2023c02c61,0x600c218921612103,0xc689161036890290,0x18952c6891890311,0x2064c218923c6025,0x921d212023012101,0x2010121012123219,0xc3d6c020202635c0,0xc012e920297c0202,0x909c798c027c6c5,0x209941d31d0199a0,0x1d020251d0202028,0x320ac39320202095,102564354]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := decS stop_W 22 [0x676108c5726108c6,0x268105a62ba3108c,0x768107a676ba8106,0x7681ab0676810c96,0x638109c7768105a6,75847840416603506,0x872414909a773581,0x80d77264109a80d,0x77267b109a772641,0xfa100d62634fa12a,0xa16263faaad16263,0xa72ba34fa167264f,10251930882]
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 250 [0xd999aa01060d9290,0x290d90961d9a0206,0x202081d671d99020,0x920aa6d9202990d9,0x9901bc010c021922,81382556867599008,0x1d13d3d38c1c1191,0xe3d9c2c121010127,0x90101cc01081d1ac,0x12190193c0202900,0xc212120209229dc2,0x3bc7069163019214,0xcc10310312031631,0x934931dc23131212,0x213025a02091d304,0xdba91da1d1310301,0x210221d1a1d131d0,0x3d1020300a302838,0xd101010120127b0f,0xd20101c1d145c0b1,0x9b20202d1d0301c1,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := decS stop_W 23 [0x100d2a67264102a7,0x2a7263bad12a6263,0x726412a645d26341,0x90c98726414907a8,0x67264102b7726414,0x2644905a7264102b,0x63d1062644905a67,0x6726410c94b8764,0x7261082d626355d1,0x610b3d62631cad06,0x5a67261a105a772,0xa772610dad6261a1,0x410c95a776ba4107,0x76ba410c9726]
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 252 [0xde1d3004d1301304,0x202d1d14d246c0f1,0x2d03030302030ab,0x24de1d302d04303,0xa61793102031347c,0x44d134d8ccb312d6,0x22d7a6179f1d1202,0x431332d9cecdbba,0x431d022d7912d079,0xd0484d74d64d54d2,0x1010492b9241d0e0,0x2024027920ec7932,0x9042d3930b1d21,0xb30342d161301402,0x94d52d52d0202ace,0x101c905901501a4d,0x2912402021010104,0x271012014109402,0x2d172d6a62d11971,0x2dfc3013b4d1b916,0x31ec312013131313,0x82d17121ba271021,0xc4d1ba182d192d7a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := decS stop_W 18 [0x1010d772641031d7,0x2d6267b105a67264,0x776ba7b10672610f,0xd6ba41077264109c,0x2d676ba4109c77c2,0x76ba32d106764102,0x2d109c7764147d06,0x7235107af2d72633,0xc931d72354057d5a,0x2354110dc9723541,0xaf2d62357b1010d7,144645]
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 90) (nx := stop_x_6) (decH stop_P_7 140 [0x9134cc0103901043,0xc1313b93fc13031b,0x2902902192d4d2d,0x4190190090120601,72462745820958977,0x90700d0710704741,0xd0142092d772d200,0x10c9f4de4daa0100,0x9105d16901920090,0x31e953103600d706,0xfc1b913131a90131,102961682]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9) ++ stop_d_7_10) ++ stop_d_7_11) ++ stop_d_7_12) ++ stop_d_7_13) ++ stop_d_7_14) ++ stop_d_7_15)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 383 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[375,429,210,420,396,214,378,215,294,258,373,248,30,403,431,209],[235,239,412,392,374,31,246,71,388,244,272,291,372,421,238,263],[48,226,297,237,23,382,387,386,293,314,242,417,409,447,419,257],[501,261,389,336,351,338,232,307,90,319,736,408,407,457,459,225],[480,245,498,499,260,516,523,532,534,548,550,300,592,599,305,608],[612,311,651,322,370,327,397,673,674,691,698,728,348,768,358,364],[367,432,433,435,437,438,439,440,450,454,456,295,471,472,473,475],[250,491,493,494,504,505,506,508,511,512,518,521,522,527,276,533],[535,536,538,540,543,547,552,553,290,554,555,556,573,574,578,580],[582,585,591,597,600,601,603,605,606,607,308,611,614,617,623,624],[626,627,628,632,633,318,636,637,325,657,658,660,662,330,664,665],[666,667,331,669,670,671,675,676,333,334,683,693,694,695,700,701],[702,703,704,705,339,716,717,720,721,722,724,727,730,732,733,741],[742,743,748,750,349,754,755,756,757,758,759,760,764,352,355,222],[356,359,795,799,418,434,436,212,441,442,443,28,444,445,446,448],[217,451,219,458,460,461,462,463,464,231,465,466,233,43,467,468],[469,470,474,241,476,477,478,479,481,482,483,486,247,487,488,490],[492,495,496,497,500,502,503,259,507,509,262,513,514,515,517,265],[266,268,269,524,270,525,526,275,383,277,279,384,282,283,537,539],[284,541,303,285,545,546,286,549,551,288,557,558,249,559,136,560],[562,563,564,565,566,296,567,568,569,390,570,571,572,575,579,581],[583,584,586,379,587,254,588,589,590,593,595,596,598,604,163,609],[610,613,615,391,309,618,619,620,621,622,312,171,629,630,631,634],[635,638,639,640,641,642,643,644,645,646,647,648,650,652,653,654],[655,326,659,661,328,668,672,332,679,680,681,682,684,685,686,687],[688,160,335,164,699,706,707,708,709,711,342,712,343,713,714,344],[718,345,719,723,725,726,347,729,734,735,737,738,739,740,744,745],[746,747,404,752,753,350,761,762,763,767,353,354,769,771,772,773],[774,775,778,779,780,783,784,357,785,786,788,790,791,792,360,427],[794,362,796,797,798,800,801,802,803,804,805,806,807,808,809,810],[811,371,812,813,814,449,452,218,453,455,38,220,223,234,236,243],[187,484,485,62,489,256,77,510,264,519,520,381,267,271,273,528],[274,529,530,531,278,280,281,542,544,287,385,123,292,561,298,576],[577,301,302,594,304,306,602,177,616,310,625,313,316,317,152,320],[649,321,656,324,156,663,329,677,678,689,690,692,696,697,337,710],[340,341,715,346,186,731,749,751,198,765,766,770,776,777,393,398],[781,782,422,787,789,793,361,406,363,365,366,368,369,395,204]]
def stop_d_8_0 : List (List Nat) := decS stop_W 15 [0x3541082634069d97,0xca35410ac803d2ca,0x1069826ca4106972,0x2ca35410873d2354,0x9072ca3541079889,0x2ca3581072ca3512,0xa54106a726ca4106,0xd873d2ca3541082c,0x3541072ca35410ea,0x26341067d7295d]
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 177 [0x1039124021391216,0x9123a081d2121020,0x3a01012121526123,0x1df9240202399912,0x21a1df902c9df929,0x42391020b1d20d9d,0x1241010131c1d212,0x1d1d412403042940,0x91d092610e1d1413,0xdf9d15262e9dc1d1,0xd12add1d1ade9d0a,0x21291215253ad12a,0x13adf9240212e1d1,0x2723912081df9212,0x154ad2713214ad21,80146]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 15 [0x5410603d23512907,0x242d354106982fad,0x910ac8242d354107,0x2a935410ac82354f,0x10ac720935410ac8,0xb7235410a0d72634,0x410694c823410690,0x69723540a0d6235,0x723541a0d62634f9,9483388205]
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 196 [0x569290391c906910,0x2391213a081d3a12,0x4721041c97020201,0x71391395ad3a107,0x291201214b010102,0x20230936ad010139,0x9912424121202020,0x21215ad3a1201439,0x1927920127921391,0x1219206927929192,0x2104b10121209792,0xad21026ad1012199,0x1d7ad291920c9e27,0x790208ad09f1d20f,0x6e9e69d9e2127920,0xae02df9e09ad1961,0x919121291929a1d0,19765970]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 14 [0x990d889263410698,0x3540bd1072354106,0x93a72da354106982,0x935290697235106,0x697ea2352906972,0x2351290698263129,0x1bd726094106977,0x723410695b723541,0x3810697235412bd0,38]
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 143 [81347448581165522,0xd28f92013a1d2021,0xb1d12919119020c9,0x1b1d01d9d0123910,0x1212121212939120,81108313190842937,0x4c41216c1d201ae1,0x42aad01010121391,0x212ae20391042121,0x92391212129914c,0x15d1d43010121212,395472769344]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 15 [0x8106977235810698,0xbd735810696a7735,0x634104bd72634103,0x694b726344906972,0x72631a1069726340,0x54105bd872641069,0x8723541069db9723,0x410db823541069db,0x698235410db77235,1916107536]
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 222 [0x101bad0101710413,0xd404345b43103912,0x1035c412401240ca,0xa26b24105e1d4134,0x9183530913121527,0x9d4ba1091313ae10,0x212139109401ba1f,0x91ad4091210910ad,0xddad151613914015,0xa01012995c1010ea,0x9940101039991423,0x3130121212102120,0xcfadcad02046c010,0x202101039dad016,0x1202023a39139212,0xbad0140416c1aad0,0x1010101ead3a106c,0x3912401fad010]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 13 [0xf91997234100b997,0xb72354106bd72358,0x547bd10723410e90,0xb4a7231b4f910723,0x235f9103a7234100,0x12904c72312900b6,0xb72354108bd7235,0x3549bd1072341190,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 124 [0x2030303024a0209,0x1291921020102021,0xa80298a20120ba18,0x2019d92ba1079300,0xdb2a9200bd072020,0x196a792bd071bda9,0x79190bd061bd196,0x9693bd69062bd079,0x96163bd690601267,0x6161d91191012017,8328629882896]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 13 [0x1083d7234100bb97,0x723f3d100b6235f9,0xd100b7235f3d104c,0x6234100b4c7234b0,0x238100b62b5d3410,0x100b6a77234100b7,0x2d723581062d7234,0xc5d3541077254106,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 128 [0x20101790190d9101,0xda94ae2a9204bd07,0x9619796796bd075b,0x790791922d605bd1,0x90d9019101796bd0,0x6079079019d90607,0xdaa4a7bd5ae60320,0x2d0d919138bd197b,0x1932d0605a4a42d3,0x3042d104a1010d90,0x605a152d030aa38,0xbd010c97652d0606,4153]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 13 [0xb0d1072634b0d107,0x3972abd541067354,0x2351021d6235f910,0x58f91072638f9107,0xb107358f9106a773,0x107234eb1062634e,0x7264f91072631af9,151749503751]
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 192 [0x39159bd05908910,0x91962d010b90662d,0x31969369abd37677,0x49318bd31b369319,0xd306931971969193,0x303dbdcbd06aebb,0x3a90aaebdbbd3893,0x8cbd3b90303037c0,0x30307c352d0532d3,0xa30942d37aedbd37,0xbd31038c89300a30,0xad60a100cda938cf,0xae360600a21cd028,0xd68cebd9ae0368c8,0xbd3d90893030302c,0x6060106030300af,0x5a12cd0cd03cdb9,0xaae037c03cd0562d,551517851664]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 15 [0x77d1072354bbd107,0x92c0d354108bc235,0x1072c0d354107988,0x3581087d72c0d358,0x598bc23541c1082,0x5cbd10598bc23581,0x98bc23512907bc23,0x105982351cdbd105,0xa93541c10823581c,0x1c1072d5d3541072,9780]
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 213 [0x2907901032907060,0x92f9230207902970,0xd030902012024cdf,0x8120202002d2025c,0x9130323040329302,0x93232913037bae32,0x6102916129010102,0x3032303013049329,0xd079032303013049,0x2d329079672d076c,0x93212329129e9308,0x329129e93182d302,0x3093202020313232,0x2012120231020202,0x3137cd613c976020,0x6159189121020171,0x92d163917cd]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 15 [0x40d959773541c107,0x9972a93581597263,0x2634105982358159,0x982354105990d889,0x10795982da354105,0x97235103a5972634,0xfc1059723529059b,0x59397235fc106235,0x9826381059723510,1916109061]
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 268 [0x737b976020201272,0xf1d2130392d613c9,0x1932319307900920,0x9232301932952903,0x202092020100904,86133611162503459,0x20204cd28f920492,0xcd239120c9202019,0x2019120202d0205,0x212d12031a2d0102,0x1210093a2d021099,0x26cd0a927272d210,0xa90a92a926922927,0x9010606063029060,0x2329382d29493192,0x2919329193193293,0xbd19291929329193,0xdcae74973693693a,0x136919acd9cd498c,0x3691219131913493,0x323030103898cd31,0x903730304930ac9c,0x7b09c323030bcde]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 13 [0x10596a8735810597,0x735810596a72358,0x344905972634e5d1,0x5972631a1059726,0x7723543c10872641,0x57b1059823543c10,0x97725410596a8723,0xc3512907265c410d,37]
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 209 [0x30ccd303b99cd343,0x930310107bac3230,0x1037b03103010314,0x36b3037acd317b30,0xa930930359389309,0x6bb2d30316309dcd,0x893d9309c2da9309,0xd61d2d3093030103,0xd165dcd616b906ec,0x2d601210fcd60692,0x3e2dac9cd2decdc,0x68bbc06061dae13,0x8bfcd08bbc0ddccd,0xeae06068b0202060,0x108b6bcdbc68bbc7,0xdde90373030493,0x1990610e2d32303,0x20212152607b1e91,3091713]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 13 [0x65c410625c358107,0x97d72f5d3541072,0x23410d9ebd726341,0x5410704d23512907,0x72634114d07206d3,0x10d93a7231b410d9,0xd972631290d97235,0x3410d95b72609410,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 112 [0x126203103d010404,0x1dd152621dd1f2d0,0x50508217a003d2dd,0xdd403013dd010401,0x1910202013910153,0xd210206a17912c90,73061812641206349,0x1216f2d202012102,0x202099121fae2139,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 14 [0x5810d97263810d97,0xfbd735810d96a773,0x263410cd07263410,0x410d972631a10d97,0x5a72354116d07726,0x54119099823540d9,0x3a72a931b41072a9,0x3511929082a93510,9940860759012009]
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 130 [0x4cc0391401503d40,0x101cc0104040305b,0x5213101507a30a04,0x1401592dd4013182,0x13d01015dd051039,0x25dd010201299cc1,0x6dd2020113d01020,0x204a0202026dd09,0x2027dd0202020102,0x9306a1270be07dd4,131591]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 16 [0xd1082a9354101cd8,0x581034d72a93542c,0xa82a93548b119823,0x5418a72a93541198,0x2a9351193b082a93,0x72d82d3d35411908,0x541072d723541190,0x5b72a93581190823,0x3cd3541072a93410,0x41072a9354160d72,0x4cd3541072a950d5,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 205 [0x2020202020230930,0x3102020230932020,0x9130371be3190202,0x2043be2be0203231,0xdd223d4201040204,0x8dd33d2121242428,0xd02dc42023d40ca2,0x9dd404add24049d,0xca4e920e9f94bdd,0x231212c92020103,0xe92e94e942add421,0xdd21202321272292,0x932033d402ca0cac,0x30cadc4cdd24043f,0x601020102024a010,0x205101024244be0,258]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 15 [0x8100a82354126d07,0x72a935103972a935,0x6cd9972a935cd410,0x235413d190723410,0x4d00a7235813d107,0x35417cd099823544,0xcd0654d235129072,0xd723549cd0623548,0x99acd82351290a7,0x354130d099823541,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 177 [0xca03ddd212023212,0x43d320ddd2030592,0x3023191230319030,0x3191231931931959,0x1a05be1a43d30dc4,0x4a02194919101a19,0x97be6be024a02090,0x20aa388be3703067,0x932020124012020,0x10edd9be07029023,0x6929579290edd020,0x6a10692627abe05,0xf902020202020793,82191930690081794,155206627842]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 16 [0x3a9972354100c998,0x3511929099823510,0x1072354b7d119082,0x4119041d82354b7d,0x723548b119998235,0x198a99823548b199,0x351193b099823541,0x4107235811909982,0x234105b9972bcd35,0x1ec997235410ccd7,9944055586169684]
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 228 [0x3093020124020202,0x1202020202020202,0x2309302020201206,0xe90e94e9453d0204,0x3d0201013c901e90,0x20103053d7024245,0x2ec4210231212da0,0x2010104e92e9094,72341285755609053,0x121212400edfdd02,0x40da42bbe263d420,0xc42063d401ed40ec,0x10294040201ed02f,0x309320429401340,0x209010202edfc42,0x24cbe0103021024a,0x2424dbe020101024,2105376]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 13 [0xa9982cc5410997,0x7235103999723581,0x64d10723410e9ecd,0xd7236d3541072358,0x2c410e9726341074,0x810722c351290726,0x797262c410622c35,0x35410d0d763410e9,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 182 [0x9201f973d2126212,0x2073d3029303032,0xed10343123083d32,0x2303032104910193,0x4303193202322930,79445013624074492,0xaa1814ed0710102,0x2155ed2025ed0102,0x3d21202101520391,0xd010301016ed0109,0x93d00920570103a3,0xd8ed7ed162627ed1,73493476768457379,0x9080290290801201,0x802919707012]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 14 [0x3410e9735410d0d6,0xe9723541d0d6896,0x23541046d7263129,0x10e9720935810e98,0x7235410fcd726094,0x410dd0723410e95b,0xe9723510e9397235,0x7735810e97263810,10255139293]
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 130 [0xed291908090ebe20,0x9b3d0b3daed192a,0x708101fbe0800920,0x39101693d25751c9,81556069104492864,0xd2625391ced20201,0x9810129912121be,0x36ed149391010102,0xa3d510c3d3911901,0xd08070700d039101,0x21527a200d0101c3,305]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 15 [0xa10e972634102dd7,0x3a7726410e972631,0x2351056d68923510,0xbb8892093512908,0x2631290789235129,0xbb8235129090d789,0x5430d07892095410,0x89209356c1082093,0x3541078926094107,9944053187027933]
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 220 [0x98ed010310180530,0xd10ded010391015,74029021843098000,0x9197192920103902,0x49201ceeeda907a,0x3123910d0124023,0x2121201012040201,0xdeed089fed04901,0x21010302ce02011,0x2120100fd04900fd,0x5402020124299121,0x2924020518d3d41,0xd15201204e3df923,0x3d514d04d10f3d10,0x51524de3df3d652d,0x525458213cef3d2a,0x2947402020202153,0x272587c925434145,87]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 13 [0xd040d8235415dd07,0x66d3541072354130,0x40d72634130d072,0x3581040d7235c7d1,0x76d789235103972,0x92634109a8892351,0x4b8892634149088,0x92631a1078926341,2640821096568]
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 226 [0x751c9758c9750127,0x2512121925199195,0xfd41529469020201,0x1891401201513911,0x1391d3d4151fd459,0x82fd319531972d19,0xfd31953193fd3195,0x93fd492949195384,0x4931969191491491,0xfd4929490499b4fd,0x3196919149149195,0x2020102499b2fd49,0xd120100900923020,0xea8149101ea2096f,0xa04dea14ceea1ea1,0x3ea1ea399913ea1f,0x2121218202014921,0xfd02121212114d21,0xd9089049030124d7,0x930fa3fa30fa0fa0,1519606072]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := decS stop_W 13 [0xdc10723584ddc107,0x2354dc10798231b4,0x4123d072358dc107,0x7286d354107231b,0x1b84d1062634123d,0x797231b12904a723,0x231b12906231b410,0x410bb720931b4107,8987]
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 138 [0x8252583297252292,0x28fd125258298a25,0x2902990201214b20,0x2d37359fd3030373,0x515151298a253832,0x512afd4152926952,0x391515afd2591892,0xbfd058a51298a291,0x1010102020cfd28a,0x6a121dfd8a290128,0x24a9a52928a20efd,5394725]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := decS stop_W 14 [0x4100a7231b411907,0x96d6231b8106231b,0x294d351290723410,0xc4a820994d54107,0x63410794a7235410,0x92d06235192d04a7,0xa7235103a4a72351,0xdd35410726312904,41821187385127]
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 168 [0x251512918a101201,0x29015121218a129,0x24a58a51ffd8a08,0x6a0120255ce2efd,0x52529a215207903,0x20391998fd2104b1,0x27090092b3d01021,0x9020202020bfd00e,0xa907a97019a92925,0xb0dfd1219000e10e,0x6a128910e02020d,0x720cfd20202020e3,0x122a259251245292,0x4d34d212530e329a,5407316]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := decS stop_W 15 [0xd3410723510394a7,0x4a82e0d3410626e0,0x31a104a726341490,0x982da35481d10826,0x1d2906293d354107,0xc8235881d1072358,0x54107982da354100,0x62a2d3541072a2d3,0x634100c72352900c,7848315587714]
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 214 [0xfd34921694922d49,0x491bffd9b691499,0x9309491194901249,0x9253520d40e320d8,0x35330e520d220e00,0x32127ce12520d6ce,0x2012010123212199,72903261099790977,0x9040e09ba10890d9,0xc901009009144d00,0x420123910120121,0x1197677919399902,0x1254d0103134ed17,0x402454d010391010,0x41da402020123910,0xe71969104139150e,95998643706154380,0xa012041013964d14,0x39991460e01403]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := decS stop_W 16 [0x51290726da410797,0x82da5410bb72da3,0x108dd8293dda3541,0x62da3581072da354,0x35129079826da410,0x7992631290797209,0x2d79820935410b2d,0x35410b2d7235410b,0x798209356c107982,0x941079720935810,38762207098662]
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 195 [0x1201010c90101510,0x17101030174d010,0x170ef9c920202101,0xe0391010254df90,0x30184d0101301018,0x4d0190ea2d010570,0xe1601670e0a0e17,0xedc0e0c0e84db0ea,0x9ce204202014121d,0x674d064d16039101,72788777894121729,0x1210439142020101,0x2020101d0e41da40,0x1040301039199204,0xe41615391f0ee0e0,72349587408495056]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := decS stop_W 13 [0x8107972351079397,0x9dd7735810797263,0x263410a6d7263410,0x107972634109a798,0xa87264107972631a,0xadd03a7235410795,0x723510bdd3a72351,0x35103a7ea235103a,11117]
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 139 [0x4d391191380e1191,0x30d03910184d5109,0x30d010194d080403,0x83510313101507a3,0x210fa21301e10131,0xb0e010101020190e,73061448659214681,0x23a0209930d109ed,0x2121060e12101990,0xdb0ace1202020120,0x1ea9dba972690720,9546590121519361]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := decS stop_W 14 [0x3abb720935103a7,0xb973511903a62351,0x35103ab96235103a,0x235103a7263103a6,0x29062351290f0d77,0x723512909b726091,0x351290723512908a,0x90726311929072aa,120918418]
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 200 [0xe027a4da92359272,0x692a9127121a9231,0x90101050d040dbce,0x12a926950d690106,0x591592cceb4da90,0x1289dcec4d1eb21e,0xdbb4d40d1eba4d20,0x107a902b071d4deb,0x279201039d4d0120,0x231264c279242120,0xd6a4d41e2a59110d,0x79705901f4d6fbe4,0x4bd2f4d01631e040,0x7269721272321269,0x6759469020201272,0x1e14201713105d41,0x639105d640d1ab15,0xe61e4b97012460d1,1114021172849]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := decS stop_W 14 [0x905b6235129070d7,0x7235129060d72312,0x290b97250d351290,0x977351290b972631,0x12906b73512906ab,0xcb726312909a7235,0x7263107c62631290,0x2612906263149290,2661320659063]
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 182 [0x5dd9026a79012012,0x40269012012611e1,0x890ece03125d0160,0xd039b4d101625d4,0xd010481e04064b97,0x7272727924010770,0x5da9323210327272,0xd920a991e3010303,0xec4d189a1e289591,0x1e21fed291e6a2fc,0xb1ea1e145d6ab1e4,0x13e1e12d1e101c1e,0x4d616fb345d1d96a,0xb959035d1610131e,0x60d102ef1ed4dc1e,0xde65d55d160670d,0x3c4d189101210361,23036388347]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := decS stop_W 14 [0x907a7263129051d7,0xb6723510fb723512,0x2351ab290823510f,0xcdd82351290d7d77,0x6c10f0d720935410,0xd72609410f0d7235,0x9410a4d7235810f0,0x72093548b108260,0x3541ec0826094119,521]
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 230 [0x1310179063891de0,0xb90490202020265d,0x80d0275d61e0a90,0xba9592292080df1e,0x1e071e7a90202b9e,0x80d02eeb80da928,0x3910616175d01449,0x120202079306a120,0x2027924399912424,0x4212523212792421,0x12e312e342da4242,0x4294129043291429,0x2121232409034240,0x2de0302da4242425,0x2025013242404212,0x85d1012485d010c9,0x9141515912a12612,0x202420132042169,0x512495d01022e2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := decS stop_W 15 [0x10a3d72609410b97,0xb726096c10620935,0x935103972356c109,0xd6209351020d720,0xa726098106235102,0x9410cb726094109,0x4906260941490726,0x62609404b626094,0x9b4d410726091a1,38]
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 294 [0x10b612a1591295d1,0x9235927215991412,0x3d231242e02732ea,0xe2a3de2a5952e61e,0x5de401a5d64de332,0x3a5d0142e0407970,0x341491193434342b,0x4924343473431b5d,0xa3434343462e3e0e,0xac5d434749743731,0x5d34343f0e49ced1,0x2a1311ac5d72e1ac,0x15b5d2a151313434,0x2e72e62e2ae5dd5d,0x21253151831b3598,0x1353192e3bb32323,0xea2e19a30a930123,0x30c2a1343c2e12b2,0xe13991630ce4d14a,0x3419903ef2ee2ed2,0xa0c13e34d04d19a4,0xcd5d19a0c352e164,0x4d231219a6143130,0x13166dee5d19a611,0x2a44d24d19a4342a,0xa597de2a19a5923e,0x143e490d319a33e2,0x5145912a1414253e,353]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := decS stop_W 15 [0x94109b7c3d264106,0x94107264109b6260,0x260941051d726ba0,0x6d082c6d09354108,0x5810e7d72093541d,0x10823548b108a823,0x1190d2d82aa3548b,0x826348b119082354,0x10d2d773548b1190,672113812251476]
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 262 [0xa57a58de90d16012,0x142a15a0d4263e57,0xa0da5d4640120643,0x5b0d565656145da4,0x1a0d1f4d0192e061,0x1273e35a0d43e165,0xd9de36315912a313,0x15352a15915151b0,0x924c920240421313,0x4f5d2042020553ef,0x63e0f5d0ade20202,0x9323031036902f5d,0x927e901039120c96,0x6d05013c94041013,0x391416d01c902050,0xd83e0c0d40120101,0x93e02ed42006d4c0,0x1016d4d0d1021401,0x40201e926d0101da,0xd0193e05013c97e9,0xc0d83e0c0d02126,0x185d0d0d02010101,0xde0d0d0130d0d890,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := decS stop_W 15 [0x8a7261d35411908,0xaa354108a823513b,0x8a8263411908a82,0x61d3541077354119,0x4108a72358108a72,0x39672354108a8263,0x2aa3513b07235190,0x193b072631193b07,0x826aa4119077351,194308093249]
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 279 [0x40236d4b3e2a3e42,0x9ddecde7ca231242,0xd6970eca3e2046d6,0x769269763d23d046,0x127c9266d756d46d,0xe9421e9620436d23,0x9021391476d21c97,0x1276d4256d140149,0x23127c9e986d1212,0xd212766d2e9214e9,0x69ca02b3ec3e2186,0xc3e2996d75fd729,0xd269733d2996d697,0x2892592b6d7a6d96,0x6d09209210921009,0x31205921c6d2092a,0xd7d3ee9201620270,0xe6901039c6d012b6,0xd7e0de3e7fcdc4e3,0x75947ec4040134f0,0x3b90474131d6d414,0x40de0d159156d401,0x7e6d1403912bd6d4,0xedef0d40f6d66d40,0x6de6d41434f6dfde,0x7dd6d1476d16d1f,0x4bdd4040410b9915,35656616090768]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := decS stop_W 14 [0xd1072aa3541041d8,0x2aa3581072aa35e3,0x541071d726aa4106,0x71d623411905b723,0x72354071d635410,0x7358119072638119,0x90cb8263411909a8,0x2634102d07263411,164082225879]
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 253 [0x42f9036df972da62,0x404013414ef9204e,0x3124e4137c94704e,0x9474029404013471,0x1357513117d41575,0xe134e14ef3e49916,0x4e150b07d05d1544,0x17d74e07d24e64e5,0x17c92010b84e184e,0xe169161c97521616,0x115d101201851594,0x994e120ee15161d9,0xc91ee01636312616,0xe1a6d40157080517,0x1d539e0d1517d451,0x3587a4e08b6d4070,0x22ee1201d515f0d4,0x27d34e3123132131,72919650080903473,0xe1047d13144e31a9,0x7a35918914ee323e,0x9159131311d13153,0xb4e1313183538]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := decS stop_W 14 [0x1904b72634194907,0x72631a119072634,0x8764119067264119,0x190c98235411907a,0x735411907a823541,0x1190773541190c98,0x35c4d1070d77357b,0x41072341070d5b72,0x23581070d72e6d35]
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 213 [0xa154e41527d14091,0xe6121257d141391b,0x14091067d1616164,0x403915974e4d9189,0xbb91015c6d1077d1,0x6d415ab01d15161a,0xd47d37d1991686d2,0xd1abb9e6d197d587,0x57d1ab60d16b4e11,0xeea7d77dab61667d,0x8205205012120215,0x9053101060260202,0x20cb0208cb0d3ee,0xd080205201216108,0xb0e9031040601687,0x840897d0802cb02c,0x201a7d515434a4e0,0xc4e210210120981,16843009]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := decS stop_W 14 [0x33d5b726341070d7,0x72f6d35410723410,0x351039726341033d,0x105b6238105b6ea2,0x7ea2631a10723c4d,0x2d3410626e2d3410,0xedd72ddd341062e,0x23541ec00a823541,10255199239]
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 156 [0x101201391015c4e2,98320666978025730,0x31b3769131371391,0x5e4e15d031581e4e,0xd9089105602585d9,0x31baf4e15990d03,0x7df4e1b7d8910132,0xee1560202157a15b,0x4a868257ee5b7d6,0x2024248ee0103021,0x121022e14b01005e,0x3021010102121020,0x8015e0195d015e01,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := decS stop_W 13 [0x4107235f7d1060d7,0x23581060d72fdd35,0xd410626341060d7,0x72354106bb98265,0x4109ab982607d341,0xb962631a10b97263,0x72354100ed776410,0x8d06b726341d4d0,9041]
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 167 [0x1020206908690869,0x92069086908690,0x25e0610800920092,0x35e156535e125d01,0x5e0204b2058545e,0x3130102101617c92,0x55e585159189101,0x2325e0321209ee2,0x5e0890d91c7d0312,0x50b5d7d039101594,0x1c7d0615955e5b9,0xed7d1565165e170d,0x201202020202565,0x72c9727279207902,114]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := decS stop_W 13 [0x8106b7217d354107,0x6b82634106b7235,0x62cc358107723541,0x35100a39726cc410,0x8100a723500a3962,0xed077358100a7263,0x26344900a7263411,164041392295]
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 199 [0x329ca02f923175e2,0x29327075e2985e70,0xf7d7e7d85e7395e7,0xd092092109210092,0x20312108d2792e7,0xf7d72a5e02023a02,0x2073d3010308d012,0x131275718d353029,0x618dc5eaeeb5e615,0x3195e319150d1568,0x73131750d3173121,0x8dd5e783d43d3d5e,0xd3891beee7d10172,0x321d1328d131518,0x3530353b9359f7d3,0x963591891313121d,0x131316b5e3091317,0x59c5e3891d910910,78129]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := decS stop_W 13 [0x10c90a87264100a7,0x723512ed03972354,0x510397235103ed39,0x39726310396227d3,0xa773510396723510,0x510396a623510396,0x810cb72638109a73,42022305034851]
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 262 [0x510b1b915908d101,0x23a029921d1010b,0x3101020280cba5e2,0x1319369369369020,0x1493693693693493,0x4934349369121913,0xe5e32b31349e5e34,0x3159159cee38d11a,0x1ab5d314913131a1,0x8d48d1a1b28de0d1,0x5949591594904915,0x5e94dc3d4931d031,0x49173f0d4941319f,0x48d49106e4934969,0x95943b93431c499b,0x4916e1a31d434594,0x1d46e34336e4326e,0x1911c1a31d58d1a3,0x1714910171491491,0xc1a14914911c4939,0x31a3131313731311,0x68d3230aa310311a,0x188d03030103078d,0x3891376e66e56e10,0x5d386e151531b38d,41021545133]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := decS stop_W 14 [0x63108c62638104b7,0x776810572681062,0x2358107a726ba381,0x58106a62358105a7,0x810c977358107a77,0x5a773581ab07735,0x72634104ed773581,9463438027]
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 250 [0x131835389dee1313,0x8d1313a8d131e5d3,0x91d98996e389eee3,0x2e31491aab8d1315,0xea6eb8d96e31b8d8,0x168d9c01aac8d1b6,0x1d148db930d500d0,0x559a6eb9d8d21d50,0xcac7c5c5c6e5be8d,0xd5f8d88d5b78db9c,0xda8d5b98d58db909,0xc6e59b6eb929d519,0x1feeaa10d6e1035b,0x9029e8d1351b3c8d,0x920308f5e0505802,0x6e30303453735932,0x87b01575d8d35380,0xe0508030405781c7,0xe080403f8d080816,0xe6e40409d080826,0x6e43583594b94084,0xf6e30319d5154583,0x846e3030353b9359,0x312152792529d353,50477985]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := decS stop_W 13 [0x18d85ed2634109a8,0x341018d72634109a,0x9a723414909a726,0x72634106ed772641,0x6410cb7263417ed0,0x49082ba3410cb772,0x2634fa1072634fa1,0x34fa162634fa1497,38]
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 241 [0x2120303230320132,0x81201310921023bb,0x6263139121012151,0x39d227d3bb323212,0xebb101049d162621,0x49d135d05a21fe0f,0xa302c7d37d139d5a,0x25a07e78d68d49d5,0x1091310915379309,0x5a0106013915080,0x17e03047d117e01,0x3053027e030388d,0x341d12109027e303,0x2e31032c33b10121,0xb2d3010131a910ad,0x1a2e03b020a00a0,0x100a00a00a603b89,0x9d32c3b37e16b41d,0xa131a910ae2e315,0x59db2e33bd1eb2d3,0xa01cd0a03b02fe1,0x59d47e02c33b56e0,677857]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := decS stop_W 11 [0x102a7263414902a8,0xa626341492a72634,0x6314900d07263412,0x1490726341037d72,0x72ba34149077264,0x34109ed7263418ed,42006454798118]
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 207 [0xe1341d1213a91012,0x131f2e21269d3267,0xd0921200928923c2,0x77e209266e09216f,0x3c87e13a910a41d1,0x316b03e3179d369d,0x1e14fe0923fe3c21,0xe16b3179dc2e23ce,0x197e79d69d33c76,0xd1d91387e67e37e1,0x16a13e312b35fe45,0x1518189159121013,0xe47e1013986e16fe,0xeaa7e39dc2d97e77,0x51511d1591b91b7e,0xc7e57d15a8fe7fe1,0xe1031e7e9998dd7e,0x3163151b0d312357,0x21017a060612132c,0x89121201210916fb,0xf7e163916861591]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := decS stop_W 14 [0x31082d67264104b7,0x1a10626310b3d626,0xc977264107a7726,0xa772641ab0772641,0x6264105a67264105,0x726ba41077267b10,0x641051d676ba4106,777177456185479]
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 327 [0x6f7e151b91591616,0x67d108e9fe216161,0xfed92bd9299a8d16,0x3e317fd0951d131a,0x51dd951d31d951d2,0x90090189bfed918e,0xd989dd9133e89d00,0x5ad2d01d989d28e0,0xd0d7d77d118eb90,0xfe28eb95948e38e9,0x5010bb06010595ac,0x87d0268e2a7e58e0,0xdfe78ef8d058e02,0x7e88e050bb010106,0x8e99d97d008eefeb,0xe1010ffe98e09d08,0x160b1591b91010a8,0x61db8e6069919d15,0x10b165e7e316b906,0x65c7e699d5201206,0xa9d5129d561d38e0,0x9562c61535361d52,0x5d7e615131213d65,0xee2d01d8d61d48e1,0x9d5a7d1c8eb90107,0xfd8e559b9000fb9a,0x101510e8e1015100,0x54a571de8d1591b9,0x3109ef8e39913151,0xd171d55d198e578e,0xa71d29eb93519e11,0x39e55a4a5d8e71d5,0x165d05a03155a5b9,0x101010155a51200f,0x8ef90300f3991b9d,1249439]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := decS stop_W 13 [0x4109c82c2d634107,0xd72634109c726ba3,0xa332d10726341022,0xed726341aed0726b,0x634147d07263410b,0x7a723541ab07a82,0x23541057d82357b1,0x95a823541ab0c987,37044492]
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 210 [0x20173e0b9d0fa030,0xfa0fa0590890b9d0,0x949e131013039909,0x59209ef923b0df90,0x9210921025092892,0x93131e8e2092d6e0,0x9e13131537938915,0x9c8d1591049e1031,0x1029e132b3400f3d,0x915fb21017a0510,0x1579359189143101,0x208020120239e53,0x859e08030108282,0x1469e01403a01201,0x9031010602603999,0x20889e0889e079ee,0x2080cb99e2023a0,0x9d0802820869e202,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := decS stop_W 5 [0xced08723541031d8,0x3541010d872351ab,0xf2d72357b105a772,7484688]
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 383) (nx := stop_x_7) (decH stop_P_8 123 [0x6202620312059202,0x269e6e079ee92012,0x5d044901039a8e01,0x1260391010130417,0xe0299e023a020203,0x903b8e068e2a9ef6,0x5373500fa9e30300,0x9a9d358b9e303034,0x315949591594904,0x91494131959e499b,0x8e491b9e49349694,301500]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((((((((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26) ++ stop_d_8_27) ++ stop_d_8_28) ++ stop_d_8_29) ++ stop_d_8_30) ++ stop_d_8_31) ++ stop_d_8_32) ++ stop_d_8_33) ++ stop_d_8_34) ++ stop_d_8_35) ++ stop_d_8_36) ++ stop_d_8_37) ++ stop_d_8_38) ++ stop_d_8_39) ++ stop_d_8_40) ++ stop_d_8_41)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26) stop_l_8_27) stop_l_8_28) stop_l_8_29) stop_l_8_30) stop_l_8_31) stop_l_8_32) stop_l_8_33) stop_l_8_34) stop_l_8_35) stop_l_8_36) stop_l_8_37) stop_l_8_38) stop_l_8_39) stop_l_8_40) stop_l_8_41)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 579 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[375,214,378,210,215,429,373,248,209,294,235,396,420,23,431,239],[31,314,264,286,48,99,220,258,30,303,240,43,46,287,241,160],[90,91,125,254,28,156,157,238,283,187,297,242,146,49,136,224],[203,432,295,62,570,81,595,421,105,117,658,683,127,250,329,144],[152,164,948,446,38,42,51,244,230,59,60,535,249,536,68,71],[77,576,3,101,628,109,110,112,124,126,293,690,232,307,263,310],[830,237,838,159,337,170,172,173,174,180,272,189,954,190,192,199],[202,204,436,33,372,459,462,467,468,469,470,471,39,475,476,477],[478,40,479,484,485,492,54,522,523,524,528,66,546,547,257,548],[70,549,72,552,554,74,75,221,558,559,560,561,562,566,78,79],[84,583,584,586,587,588,88,589,592,598,94,93,95,96,607,610],[617,104,106,107,108,633,636,641,648,661,663,665,666,121,671,672],[122,673,676,679,680,681,292,686,289,251,252,128,231,129,130,227],[722,296,726,135,728,137,735,138,299,751,752,141,757,758,761,762],[255,763,767,213,771,775,781,143,785,786,305,145,791,792,793,799],[147,813,815,150,822,394,153,155,158,854,162,868,869,412,163,872],[877,878,165,166,167,892,171,177,911,183,185,923,924,928,943,944],[350,188,191,193,196,197,198,433,434,435,437,438,439,29,440,441],[442,32,447,34,451,452,453,454,455,26,456,457,458,460,36,37],[461,463,464,465,466,472,473,474,481,482,483,490,491,493,494,495],[496,497,498,499,500,501,502,503,504,506,507,508,509,511,512,513],[58,57,514,515,517,518,520,61,527,529,531,64,532,533,534,537],[539,541,542,544,545,67,69,550,551,553,557,76,564,565,569,571],[572,80,573,574,83,578,85,580,581,86,582,585,87,591,594,265],[596,597,599,602,603,604,605,606,611,613,97,614,618,98,621,102],[622,623,625,630,631,417,632,637,638,639,640,643,645,111,647,649],[113,651,115,653,654,655,116,656,657,659,660,119,662,120,667,668],[669,670,675,677,123,682,684,685,688,689,692,693,694,695,697,698],[699,700,702,703,704,705,706,708,709,710,711,712,713,714,715,716],[717,719,132,133,720,721,134,725,729,732,733,734,736,737,738,741],[742,743,744,745,253,746,749,750,140,756,759,142,760,765,766,768],[773,774,776,777,778,779,780,782,783,19,784,787,788,789,790,794],[795,796,798,800,801,802,805,806,808,809,810,811,148,812,387,814],[817,818,819,823,824,825,826,827,828,829,831,832,833,834,837,839],[841,842,844,846,847,848,849,851,852,853,855,856,857,858,862,863],[161,864,865,866,867,870,871,874,875,876,879,880,881,882,883,884],[885,887,888,889,891,893,894,895,169,900,901,902,904,905,175,906],[907,176,909,910,179,181,913,914,182,916,917,918,919,920,921,922],[186,926,927,929,933,934,935,936,937,938,939,940,941,945,946,947],[949,950,951,952,958,959,962,963,974,975,195,979,982,983,984,985],[986,987,988,989,990,991,200,1001,1002,361,1004,1005,363,1009,206,208],[443,444,445,448,449,450,35,480,486,487,488,489,44,45,50,53],[505,55,510,56,516,519,521,525,526,530,65,538,540,543,27,73],[555,556,563,567,568,82,575,577,579,590,593,89,600,92,601,608],[609,612,615,616,382,100,619,620,103,275,624,626,627,629,634,635],[642,644,646,384,650,652,114,118,664,674,678,687,691,52,696,701],[707,131,718,723,724,727,15,730,731,739,740,139,747,748,753,754],[755,764,769,770,772,797,803,804,807,149,816,820,821,151,835,836],[154,840,843,845,850,859,860,861,873,886,890,168,896,897,308,898],[899,903,908,178,912,915,184,925,930,931,932,942,953,955,956,957],[351,960,961,354,964,965,966,967,968,969,970,971,972,194,973,408],[976,977,978,980,981,395,41,992,993,994,995,996,997,323,998,999],[1000,201,1003,1006,1007,1008,1010,205,207]]
def stop_d_9_0 : List (List Nat) := decS stop_W 11 [0x69d972354169597,0x72ca354106982354,0x5410ded72ca35410,0x69823541067d723,0xd235410703d23541,0x9ac8235410eed703,0x235410ac72354106]
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 227 [0x9762527821982597,0xba3208b640f76765,0xdd35329fcdecd327,0x9ba323592d353ba0,0xd3dd2dd1dd329979,0x932926399899ba4d,0xa6dd99ba5dd4dd32,0x131740f437dd997b,0x799709749874840f,0xdd87995997878471,0xac8dd48741940f48,0x7857504570ecd574,0x170090705392df95,0x181815a2d9dd5417,0x1091a2d69141a2d2,0xf1b914916975987,0xb40f5715187159a4,0x9575757b2dfcd573,0xf4add484147414f,0xcdd7f9575bdd71c4,0x4b2dddd579474b2d,21170412872]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 10 [0x906972354f910698,0x82354f916972354f,0x4106982a93541069,0x2354106979889235,0x4106982351290697,0xea23541069820935,2427747471528]
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 204 [0x3196bdd70319fdd3,0xed78308319763636,0x72532ed6531ed190,0x280c2d0ed7673ed6,0x52d40f82821954ed,0xd36cdd303235ed32,0x1dd76ed6763635e,0x65357677ed674507,0xd630d2d6ed786763,0xd573aed569ed578e,0xd8bc82f95676502d,0x363bc86849dd823d,0xbcf2de2d8bcbed85,0x13d93193513d303d,0x329738329e2dddd3,0x353293291923d295,0xba537585f2d3ced5,0x5358573eed53ded5,0xf951935353]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 11 [0x3410697235810697,0x96a8723541069826,0x354f905972354106,0x4f9172354f91d972,0x2354f9109982a935,0x910e982354f91997,0x2354f9104a82354f]
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 280 [0x81815dd833d85a87,0x785765676733d864,0x52963d53d543d33d,0xdd9983dd98b5273d,0xf54954993d56dd0,0x3c2d2edd5151ace4,0xd383d03d5d2de98b,0xfd83d0fdfed59923,0xcc025a3d99ba43d1,0x4599095ea5ea5095,0xf15192d07b3d5450,0x250f150f050ff40,0xc13d560360305302,0x53dcc3535290295c,0xa3d9950cc82fd63d,0x51545359951905f9,0xdd99529953565154,0x92753f973d505057,0x192a821927627675,0xf6596262522a6262,0xb3d93062450f2350,0x4b73a30604b3204,0x2064b32d9203fd4b,0x4fd304b2c3d550f,0x5fd50dc074305303,0x907fdec062a6fd30,0x9074a303030193,589289]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 11 [0x911908235f912907,0x2354f910b982354f,0x100b7235f9f3d107,0x107234100b6234f9,0x3541062d72fed354,0x1072354f9b0d1082,0xfd23541072354b0d,0]
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 256 [0xfd6650f626219626,0x9bfd242afd197a29,0xd282021982830301,0xa2d3d8219d3d68cf,0x2d3d851252dfd196,0x2019602aefd02025,0xd19090fa08202050,0xf6596262196260ff,0xe24200e19850f750,0x2619219b91901910,0x30e20e200efc2626,0x2621ed950f490fc6,0x2fcafd8fd5fd3fd6,0xe50e240efcffddfd,0xa50f659669619660,0x21242194919b9192,0x124249280e70e267,0x290e70e202603032,0x610205020a0e280e,0xd07904019392a0,0x1064025060220e19,0x52579410246000d4,0xb50f400d45946942,0x1196c0e4b0e00d42,0x14909b9091596696]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 11 [0x104c72354f9104c8,0x72354101fd72354,0x2634f91072358f91,0x9106a872354f9108,0x23577d105972354f,0x1087d72c0d354107,9944052683711316]
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 275 [0x20190201969b4020,0x6030e1909010e9b,0x969419b41214061,0x99bbfd6109022ed1,0x926945942619b210,0x4196459c50f2b924,0xe65ac3d610d68642,0xd50f6696390839d0,0x90e61040e10d610d,0xf3d0e3d10d2a6164,0xec3202d9c2d204d,0x9f50fe50f2e0e692,0xe3df0ee0e21b0e24,0xb020ec03914d2192,0xb05901a0201e020a,0xc0ea0e01050eab0a,0xa06f3d0212060f01,0x24020ab14d0ab02,0x904205020ec03901,0x4d0104060e500b05,0x727411e219597270,0x1e3219275a197219,0xf241e31e32762722,0x27421221e251e160,0x7197421219697597,0x969459427219220d,17785517089]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 11 [0x54107bc235410598,0x982354103fd7bc23,0x541c10723541c105,0x597235410d959823,0x3541d959723540d9,0x15972a9354105982,0x23541599972a9354]
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 243 [0xd40d21911e730d27,0x61e7197219727440,0x9027219275a260f,0x210971e30d417170,0x130d6914130d2141,0x9149169759727109,0x7797140d2711971b,0x92727575740d2194,0x281e721975a360f3,0x1e724d4714525219,0x4252579415247429,0x42460f424d459469,0x1efdd3b1e4a1e24d,0x736363193503196c,0x3630831976363196,0x4d560f7673ed6735,0xc1e8219824ed8203,0x399350d6d1e3252,0x3636363750d391e2,0x4dd1e2992636350d,0x2759763632750d24,0x939264d7272754d7,3052446]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 9 [0x7959889235410598,0x2351290597235410,0x59b9823541190598,0x7235810597235410,0x3541059826341059,621503336327282]
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 360 [0x7031e774d65b767,0x4d76767679ed6747,0x4d75a67636860d37,0x77ed67e1e63084d7,0x507041e794d67976,0x7673f1e694d68536,0x4d94d76535767676,0x1e219660f5a2820a,0xe5a7636321962347,0xfd825219b4d21902,0x36835212198c4d2e,0x4d5a8560d5219828,0x28252c4d8219219c,0x95a8d4d838603cfd,0x980502198d4d2521,0x252d4d819b4d8021,0x9e4d860f760f5a68,0x1e439120d51e3913,0x4d68687481e13916,0x7673964d744d639e,0xd73983983912e5a6,0x25d15d05d39f4de4,0x4d269222e299235d,0x2334da1e21960f25,0x32e2a4d84de954d3,0x45d2192f4d42e22e,0x255d2992e939e939,0x212b1e421270d1a0,0x270d320b60fa60f,0x15d05d55d2603603,0x5d270d3955d5a52e,0x2425120bbbb270d4,0x5e903965d2360603,0x524265d25bb239e9,0x205350242120939,0xbb25235d25d65d2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 11 [0x5410725c35410d98,0xd72354104fd725c3,0x35410d9823541097,0xd704d235410704d2,0x114d0d982354105f,0x982354114d072354,0x10e9d98235410d99,9044]
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 204 [0xb62e0503026cb292,0xe0d92d960303230c,0x273d98d9cb82e372,0x9cbd9092e82e3029,0x6401010406cba2ed,0x8684616d96096498,0xf4b2e8605d9c60f,0x5080db2e48641d6,0xf590d502a0603406,0xc2e6140610530e60,0x4175d218181575d5,0x14909b909175d691,0x5101861096965986,0x5341064050536060,0x1f60f4d2e4841460,0x20e2ed2e48435794,0x6fd0303030320303,5440773]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 10 [0x90d97235410d94a8,0x20935410d9823512,0xd90a8ea235410d98,0x7235810d97235410,0x35410d98263410d9,0x997235410d96a872,44651536]
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 221 [0x90d0f2e5062a4fd3,0x3e8603030303030,0x3e86264c2e6272e6,0x29993193085d03e1,0x95d2953292a38313,0xa0853eed05302919,0xaced3023e590d502,0x86f9535353535652,0x86864616192e633e,0x2c5db5d0a5d33e2a,0xa2e62ed9d5d998b5,0xd070f549049e5d5,0x5334d28be2e31018,0xd5d995d3d5d585d0,0xf5dd990da5d43ed5,0x101060090ea09905,0x2905270f02170f0,0x2a06b5d53e030805,0x4010405019f5d050,0x670c5d5050505010,0x630db363e7676759,25575]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 9 [0x104a82a935410e98,0x2a935129072a9354,0x8d072a9354128d08,0x93541034d8235412,0x190823541034d72a,0x2a93541082a93541,234]
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 235 [0x9305030307010303,0x300a07a073eeb065,0xe659626260303030,0xa8a3006d26837a83,0x6b36293e64068a07,0x363636b370f30323,0x636b86329953636b,0x996b84818996b863,0x616d6299599470f8,0x26d3570f2038326d,0x7362636326d36362,0x62421219694216d2,0x2a3e16d219636319,0xd3ec3e36b3e03219,0x6e3e0db890303230,0x56d043538946d36d,0x6d770f670f36506,0x6d3025025346d36d,0x150db8946d8966d3,0x7a05035906030350,0x1870ff3e0eb07a0,6]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := decS stop_W 10 [0x100a82a935410b98,0x82a93581072a9354,0x541072a938d35410,0x86fd2354107238d3,0x24d72a93541024d,0x82354107fd723541,2427751043225]
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 226 [0xeb06014e8904e060,0x70f01615924e07a0,0x20532932914e029,0x3eb3635930500903,0xd30389a70f32627a,88788794718000502,0x6c944e34e6144d65,0x959676d066da3e68,0x36140c96c9044ec,0x1640534061050303,0x940a480243579460,0x8109c70f60a40904,0xd310915966961621,0x407a0d70feb06a0,0xd812140616030303,0x931b914916941a0,0x1a0d109a0d393e61,0x964a940944948424,0x703038074a94a957,0xe70fe90b9073a032,0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := decS stop_W 11 [0x4d0998235413d107,0x2354144d07235414,0x4109982354108fd7,0x54d235410754d235,0x410998235410a7d7,0x248d354107248d35,0x7999889235410998,2315280]
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 248 [0x69454e2019362727,0x191242492b9264e,0x30737219264e74e,0x8d92030303037372,0x818d909849805387,0x5d9f70f84e8d984,0x4740a40944948427,0x70707070740a4357,0xf03e93080f707040,0x70e90b9073a03180,0x4e86d41717009070,0xd6914186d2181099,0xf81280f27109186,0x71b9149169759738,0x10fb070717109b0d,0x480f030fb7070707,0x474a910fb07050fb,0xa9fba948524a9579,0x6d7070a9096d0707,0x7196d073a03a4e09,0xa6db4e030a6d070,10934023]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := decS stop_W 10 [0x1909982351290997,0xea23541099823541,0xa99823541099b98,0x7235810997235410,0x4d10e9823541e94a,0x8235464d10723546,2427747997517]
set_option maxHeartbeats 0 in
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 292 [0x406b6d802833ac4e,0x303233a4b0d94e0,0x6d3b6dd4e3a70262,0x80f04310b6d8a30c,0x2053407d6d3680f5,0x9db0d0dc0d85054e,0xe3f4ee4e03501508,0xe0db890303230705,0xc6d389d0dc0d3a15,0x9e6dc0d303d0dc0d,0x80f317030389d0d8,0x90b90b90703a0307,0x35e071880f025e1e,0xb90e903a045e8907,0x2945e02050090250,0x327980f320303293,0x3a3735013393584e,0x38935955e3b93e93,0x871a80f039f6d30,0x6e0d3a8020d774e,0xd064d7c3d074014,0xdc9e0d65e3a0161e,0xc9e0dc973af6d0e6,0x5058071415741597,0x627270b80f5dc574,0x2b9275e694242053,0x275e85e019124249,88323117101573]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_13 : List (List Nat) := decS stop_W 11 [0x410e9823541074d7,0x9722c35410722c35,0x35410e9835410e97,0xe978935410e97892,0x351290e978923541,0x9bb820935410e982,0x235410e98235410e,234]
set_option maxHeartbeats 0 in
theorem stop_l_9_13 : LevelN true stop_T 9 stop_d_9_13 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 224 [0x41c80f895e878207,0xd80f848053784810,0x5030140c30a5e95e,0xa70a030300cb5e3,0x20830cd5e3c5e01,0xc0a0e5ed5e404238,0x659414040cf5e0a0,0x4071ce80f435747,0x574109070706e009,0x7109074763053040,0x7d26e6326e716e6,0x4a4141579436e140,0x5342c5e446e8424,0xb3017d46e5354746,0x9f80f32323433931,0x37d3527d3734313a,0x3258525450535309,0x53f953535353535,0x66e5dc50704556e]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_14 : List (List Nat) := decS stop_W 10 [0x10e97235410e9b98,0xe98263410e972358,0x9354104a77235410,0x1290789235417978,0x8920935410889235,0x1190889235410bb8,8987476]
set_option maxHeartbeats 0 in
theorem stop_l_9_14 : LevelN true stop_T 9 stop_d_9_14 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 291 [0x5e415050547976e0,0x70541e5e447d488,0x4027d586e46047d4,0x52ac5167d457d47d,0xf5eb5e0a77da5e02,0x1c090f04954987d5,0xd17d1c5107d053a9,0xd96e77d50a37d377,0x904040597d0adc57,0xd43050405790a900,0x91710997d0507067,0x5794591416109765,0xf669a6e65b646141,0x404b7da7d0b6e190,0xc6e620c7db6e2686,0x913073073030364a,0x92c1d7df0da7d31a,0xd6e6ef0d213d6e12,0x1d7d1f0d9a1391f0,0x290f1292c1d7de7d,0x509501d073073213,0x8152c109511d511d,0x1db7d5130532131,0x5101d21318152c15,0x740415139101d81,0x4640414009060d05,0x15794f6e1410945b,18216987664724]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_15 : List (List Nat) := decS stop_W 11 [0x30d08892354100a8,0x354130d078923541,0xd78923541040d82,0x8923581072354104,0x3410789235c7d107,0xa823541090d78926,0x54dc1072354dc104,35]
set_option maxHeartbeats 0 in
theorem stop_l_9_15 : LevelN true stop_T 9 stop_d_9_15 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 275 [0xe14109645b407304,0x1514157941405307,0x93c616109179143,0x1621d1093c6221d1,0x868286810913c686,0x3c698615a4e61f7d,0x9825181390f8f7d,0x6117ef7d3c81d6e8,0x94c616821d10964c,0x914c27e61621d10,0x121969424c273621,0xe391219613196242,0x47e61610924c3137,0x91490f6137e68109,0x7e68109590f61610,0x7e84d0d2d10915b2,0xd08d1a9107d011d5,0x177e11d67ee7d1c7,0x69169187e08d217e,0x67149690f109108d,0x8ed128d18d12181,0xdc6e18d16028de1e,0x7e338d837118d128,0x4a31313119a7e099,0x1319362727131097,0x421938d694212b7e,291561677574545]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_16 : List (List Nat) := decS stop_W 11 [0x3d072354123d04a8,0x3584d104a7235412,0xb4106231b4104a72,0x4a8294d354107231,0x410794a723541079,0x4a723541794a735,0x9354104a8235129,2]
set_option maxHeartbeats 0 in
theorem stop_l_9_16 : LevelN true stop_T 9 stop_d_9_16 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 262 [0xdd7e098348d73123,0x109310974a313158,0x6985130953787237,0x25181790f858d48d,0x71e7e58d48d81518,0x890ff7e09597897e,0xa7e714a10974a471,0x71b909f7e768dd7e,0x2e7fd71710908e71,0x68d18e17173e749f,0xe58e48e38e14928e,0x31990f4978e68d68,0x98e88e3176171030,0x9198e1832b8e1a8e,0x5b7e06e01a8e4914,0xc8e030aa18e09479,0x4057670090707009,0x76716e6700907640,0x36e4178dd8e63d8e,0xfa90f4a414157941,0x8e88d83202380b90,0x362b0d88e02028e0,0x388de8e4a7464030,0x9a3593098d88d304,0x31212b8e338ea8d3,0xa8d1734a3131c90f,5277333715]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_17 : List (List Nat) := decS stop_W 10 [0x904a8235410bb4a8,0x354100a4a8235411,0x4104a72358104a72,0x7235481d10798263,0x100c798235481d10,0x7982354100c72354,765678608]
set_option maxHeartbeats 0 in
theorem stop_l_9_17 : LevelN true stop_T 9 stop_d_9_17 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 259 [0x348e538359385121,0x313e930931d90f39,0x479512107e414135,0x1053030416a58e09,0x157941094744a404,0x1968e09479f6e314,0x41434313094a3731,0x12b78e095b18c7e1,0x9f8e4a461090707,0x1c8de7e1210a14a1,0x93f90fe90f149169,0xb8d1c8d98d378d1e,0x9119ec8d13e9309e,0x794546329e585610,0x19627562f950d8d5,0x9424239ee8d24363,0xee8d19124219e8d6,0x2959e54562525249,0x67f9546500a0f565,0x815411a0f8f8d828,0xe65b4e629f8d8654,0xef8d2a0f8469e8c8,0x59e29e042989e579,0x5d8d050579014aa,178888197]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_18 : List (List Nat) := decS stop_W 11 [0x12907972da354107,0xb820935410798235,0x541079823541079b,0x723541079b98ea23,0x6341079723581079,0x103a672354107982,573073502794293]
set_option maxHeartbeats 0 in
theorem stop_l_9_18 : LevelN true stop_T 9 stop_d_9_18 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 324 [0xa91a960aaf1e0aed,0x80c9ea9aab9ea9e0,0xe4042084a0f23a0f,0x4aae9ea9aad9eb9,0xf9e69e8439e26414,0x9d54794642a9e4,0x29532901019df9e5,0x93951b01b539029d,0x5a0f202d8d34290a,0x730537a0f296a0f,0x529d09d51313073,0x5039d29d40ae0505,0x505050935f949da9,0x15a9575052585254,0xf95053535c9ea95,0xe5aa507904576e05,0x95050547956e01a,0x41d9e42ae4849e41,0x9d2ae4039d53ae46,0x9e520280d5169d45,0x89d5e9e99ea979d7,0x50a1c8a0f549049,0xd578d11c054aea4d,0xae79d549da979d19,0xe020599da9aa59d5,0x504057900a00989,0x99d050790469d6ae,0xda9daa0f9a0f4009,0xd6941dba0f431db9,0x1d31d13e02e9fdbe,0x1de8ea6e4d4e83e4,0x9dc9d48ae7ae41d3,0xae4bae31daae9aeb,0x6dae219e2d3441dc,0xe9a59395909da7d3,0xae24219d9d21927a,14]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_19 : List (List Nat) := decS stop_W 13 [0x1929072351290bb7,0x97ea235129072351,0x512900a72351290b,0x5129072631290623,0xd823512906a7723,0x410f0d720935410f,0x720935410a4d8235,0x5410bb7235410a4d,521]
set_option maxHeartbeats 0 in
theorem stop_l_9_19 : LevelN true stop_T 9 stop_d_9_19 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 327 [0x5328282428282628,0x642528ae85b7d339,0xe4c6d06d2e9dfae8,0xbe4e9d8c9d45c40b,0xd30ad4f9de9d4821,0xd1ad6c622be019f2,0xe197a19242a9d2b9,0xd8698fa4be86823b,0x802adb4d825be82a,0xad03ad2ad4aae9ae,0x42196c6be4625ad4,0x3d6942424194319,0xd8be51d7be8a85d2,0xf695919d98dc7d17,0x29be8ad9d2baeca0,0xad8a7a3adf9d251d,0x213d0bbe51dabe6,0xa596b0d06cbe061d,0x261dea0fda0fcae1,0x8028dbe24ad00ad4,0x8a61d6ad8a61d8a2,0x451d4802ebe46424,0x59405f902508a419,0x934248a5ad42543b,0x7fbe32fa0f313631,0x9329190ce2919329,0x1799097497639922,0x29319dae79972347,0x19e919991ce73293,0x32313297319399e9,0x92ce29193297ad36,0x6d93ce673d920291,0x93197ad6d9626461,0x28203ced97ad6302,0xb0f81952c319859,25]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_20 : List (List Nat) := decS stop_W 11 [0x10b9820935411908,0x209356c107209354,0x6094106209358107,0x107209b4d3541082,0x3d23541072b4d354,0x9b7209354109b8c,0x2354109fd723541]
set_option maxHeartbeats 0 in
theorem stop_l_9_20 : LevelN true stop_T 9 stop_d_9_20 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 336 [0x229395322934ce29,0x93959299a2951529,0x955ce29792821291,0x6ce1229229198ad2,0x8921199a39159293,0x1fa2819290229053,0x21932129199ad295,0x593920aee6e36fbe,0x197ce219391b0f9a,0xad9a2939298ce242,0x20d396391ce29c9a,0x99ce9a39d127d629,0x2b0f9a3912918c93,0xbadc9aad39593b0f,0x23d4391429c98aad,0xce2ce20cecad95d2,0xdb8de7d37dbce1ba,0xdcecce59d9dcad49,0xcad9ad8adece21b2,0x21b4b0fbadfce7ce,0xe2de1de71d20deb9,0xb0f2939534de1b3d,0x299a295152922935,0x955ce29792942559,0x5252292129190de2,0x5794746489195194,0x9489459469425189,0x9617009328940954,0xd109159171691411,0x36b0f14909b90971,0x93421199a3917c29,0x91917c8ce2902291,0x1217161229191de2,0x9022910969417c4,0x10917c21097ceae0,0x19694594272622de,0x4241943395342]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_21 : List (List Nat) := decS stop_W 12 [0x10e7d723541afd07,0x7235410bfd72354,0x5410dfd7cfd23541,0xbb72efd35410723,0x23548b1190823581,0x11908a823548b107,0xb972354108a72354,37044624]
set_option maxHeartbeats 0 in
theorem stop_l_9_21 : LevelN true stop_T 9 stop_d_9_21 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 295 [0x492dad6262dad626,0x72dad27b0f621242,0x72ead724212ead72,0x9874642ead25de72,0x89f95f9828940944,0x1392617053489484,0x9b9091591716914,0x1096941598716149,0x2473623953180098,0xd5de868240954924,0x984518c983909881,0xc959818515c93953,0xe4eb3e0ca91d8c95,0x6de4ca5c64791d84,0xf56d010ca794840,0x6868de47deca418b,0xca5c626864f4e6ca,0xca5c696404084ce0,0xeca5c61649b0f610,0x13da4798691d409d,0xda891d41d6dab0f3,0xda47ade8405ec3e3,0xdde4cdeda483bde4,0xb0f7da6975978727,0x4d3e7da78747171b,0xaede748343da7fae,0x941594140ee3fded,5120]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_22 : List (List Nat) := decS stop_W 12 [0x4119082351193b07,0xa72aa3541072aa35,0x3541190835411900,0x907ea35411907ea2,0x235811907ea23541,0x5411908263411907,0x6a7735411907723,3490073]
set_option maxHeartbeats 0 in
theorem stop_l_9_22 : LevelN true stop_T 9 stop_d_9_22 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 327 [0x5ee3e29fadade864,0xfad8c9d40bd85941,0x2eefad484c4e1ee4,0x296a29bde6de3ee4,0xaa1d1ee294d6d56d,0xa4ee296a79429246,0xa479292292894296,0x7db0f6cb0f729896,0x896aa1d1be414629,0x69eb0fa1d4141898,0x46a6ee896a5eea1d,0x3052821982594141,0x257ee1ad51513525,0x547ee84157948ee5,0x8219819ee56a5179,0xbee09400942aee19,0x6d66d11bdede8641,0x415ee41bd40be84e,0x53bd42bd1bd40bd8,0xdfdecde9de7deac,0xdee5cee8954bd528,0xee895bd692ee5151,0xf5495496bd56ee4,0x898ad25bdf9d52fb,0xfe5bd212feeeee5,0x458bd7bd896a2bd,0xfe14140090250ee4,0x79421098c1a42fe1,0x79148c3bd4215215,0xe8de2941097bd151,0x3fe89b1d479292dd,0x9b1d8c1a3ee44fe1,0x212292b1d0ad8c28,0x8bd89b1d8915fe8c,0x9452548942459409,0x5794143b4189f95f,35138]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_23 : List (List Nat) := decS stop_W 12 [0x70d7ea23541070d8,0x23541033d8235410,0xb9723541033d7ea,0xea235400a7ea3541,0x5c4d107ea2358107,0x5b7ea2634107ea23,0x7234105b6ea23410,9483390973]
set_option maxHeartbeats 0 in
theorem stop_l_9_23 : LevelN true stop_T 9 stop_d_9_23 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 221 [0x19bd076fe5136053,0xc0f79bd760277fe,0x5352be7172340171,0x370509fe9bd8fe7,0x6afe1bbd0abd0652,99391519336523602,0xabd6535abd616264,0x1905359181bfebbd,0x903951405359142,0x18539cbd1ad68fe1,0x2b091fa1fa06c394,0x12616fe0531cfe09,0x53dfe12c0f16c119,0xfeefe521bfe29fe0,0x1d1091ffe691691f,0x91494c0f3c0f1597,0xfe7fe13b90910914,0xc1ddfe15c0f1212a,0x1d23e2ded6c0f491,0x1d1ae66e25ef3e1c,0xcfec1d219ee23bec,0x31491b9171426171,1282565]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_24 : List (List Nat) := decS stop_W 11 [0x1ec0723541ec0b98,0x23541060db982354,0xd10b9723541060d7,0x8250d354107235f7,0xab972354100ab9,0x97235400ab973541,0x263410b97235810b]
set_option maxHeartbeats 0 in
theorem stop_l_9_24 : LevelN true stop_T 9 stop_d_9_24 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 240 [0x9800960dbd8701,0x35e6d1d686080098,0x47c0f61d1d626861,0x8086ce0d1ddbd61,72335898722041871,0x98009200f078016,0x7e1d787270800980,0x7e1d787401718c0f,0x73083e1d4be7104e,0xf861400fe1d300f,0x9109800981095920,0xf170624e1f1d022,0xf1412181f1d5be50,0x1f1d600f1f1d1500,0x50254793000f8ee5,0x35252585800f700f,0x1800f58094257941,0x392395328aee2825,0xf861400941bee412,0x9800981096c300,0xebd89400f100f1fa,0xf149159600f1691,0xd53ad05900f0259c,0xda00f512159ad1eb,67596489195]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_25 : List (List Nat) := decS stop_W 12 [0x106ab97735410b97,0x723541d4d00a8354,0x106b0a823541d4d0,0xa72354106b72354,0xcc354107235108d0,0x4100a72358100a72,0x39672354100a8263,144656]
set_option maxHeartbeats 0 in
theorem stop_l_9_25 : LevelN true stop_T 9 stop_d_9_25 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 311 [0x902295911a1891,0x91092109ac0f4ad,0x90251213b414fbd1,0xf15b00f55ad050,0x343196302d37321b,0x7646264343431935,0x6164bc0f62c00f62,0xf02d602d0431902d,0xf37232630d00fc00,0x4343431934319e00,0xcc0f7f00f7632743,0x31976be472347171,0xff00f010f7700f34,0x9e00f464210f3110,0x3424279431942195,0xf2413273655e20cd,0x10f20cd39310fdc0,0xd1010f4641420cd4,0x541310f41cd694a9,0xf4f6d76d11cd4539,0xd1cd48439610f510,0xf110fd00f23cd42c,0x49259410f2692710,0xf2515395389ec0f2,0x22cd910f710f1810,0x94210f20254cd219,0x5389128912091a45,0x913cd4212a10f130,0xffc0f81094cd1517,0xa12d1d0f82b690d0,0x12d2b12ed0e8cbdf,0xef8e47e86e65e34e,0xd0bd812d9ce82b3a,0xb10f2b610f510fcb,0xfe10fd10fc10f12d,3856]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_26 : List (List Nat) := decS stop_W 14 [0x6723581072638106,0x62358106a7735810,0x2634109a7358106a,0x3414907263410cb7,0x1a1062634104b726,0xa341077264106263,0x7a826341051d726b,119755792]
set_option maxHeartbeats 0 in
theorem stop_l_9_26 : LevelN true stop_T 9 stop_d_9_26 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 509 [0xc969a5df4de3d43d,0xd157d120f81d020f,0x20fbadc9b10f6959,0x92cd12bd320f81d2,0xcd5cdc92b592d0f6,0x5d053d81d1420f6,0x1a6520f69d67d109,0x983cd3bd109c10f,0x95cd1091590620f,0xab5d15df3d63d9c1,0xa820f1720fc97cd1,0xf1920fc97cdd10f1,0xcdc97cdc9591aa20,0x141414149cc91096,0xf41400b25d0510b4,0x149c10b141415e10,0xdc99c10b3b141414,0x90b3bc5d35d04d73,0x9c93bc90bf10f3bc,0x8cd3d0f323293d34,0xf87d34932d3922d,0x2d36d0f5d0f1314d,0x7be4ae57e332d492,0xb20f4922dace38cd,0xf8cd49900f39cee,0x9c20f22d7d0f3902,0xd8d0f39202e5d394,0x89d04932d3942d9c,0x42d039e99d0f0101,0x399cd398be032d49,0x49390dee3942dbce,0xf0ad0f399cd120f0,0x93d5e20f4942dd20,0xed0fdd0fcd0fbd0f,0x2e0f1e0f0e0ffd0f,0x94bd532e39fede5d,0x9e67e5b20f4952d3,0xe0facd693e0f5490,0xe0f51516bd5252d4,0xdcecce52dacd9be5,0x54939810feee5249,0x52d6e0f39acd220f,0x7e0f249030f5f20f,0x92592692130f8e0f,0x530fd9e0f212492b,0xee249ece2577e339,0x2492130f320f549f,0x3e42ef0e1fd5230f,0x9e87e96e49bcd694,0xfcebcdae0f695ae1,0x910fa00fefe0fe49,0xcdce0fbe0f695969,0x45d14da3d49330fb,0xd20feac20fccdf5d,0xd530f430f99d197d,0xd230feaf20f6adcc,0x630f4cdfbd18bd7b,0xfccd830f730f71d,0xa30f930f6cd5cd33,0xade0feac30f1b30f,0x962d394bd539559e,0xf0ffe0fee0f87d3,0x515e20f4989d1f0f,0xd562d3de39dcdabe,0x5030f4922f0f526b,0xf549dcd3f0f6939,0x2d4962d4f0fdcd42,0x4951491b30fa30f6,0xf7f0f126f0f5f0f1,0x5491b91591691d30,0xe1d30f5bbe049039,0x49c30f109149054d,0xf0f010600902b3d0,0x20f03e30f3fe0098,0x9430f00907f30f7,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_27 : List (List Nat) := decS stop_W 11 [0x5410c982354107a7,0xab08235410c97723,0x823541ab07723541,0x54105a772354105a,0x106a772357b10723,0xd72354100e077254,592711895]
set_option maxHeartbeats 0 in
theorem stop_l_9_27 : LevelN true stop_T 9 stop_d_9_27 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 296 [0xa7400a040f78727,0x7301fe3040fcbe71,0x99f0f020090a520f,0xf4fe00972d010700,0x72d06820f240f140,0x68626109530f0090,0x2d616a9640a9340f,0x6a10f02fea9340f7,0x60d0b3d5009a972d,0xe30f10902050af0f,0x9097b1abf0f0140f,0xb21291097bdbe528,0xf1517b815920f17,0x50901e8786810963,0x84987b6985158909,0x897b818909828909,0x1a0282dcf0f20215,0x3009028128912109,0x13909212092240f1,0x82d13440f139a20f,0x27262109730f1091,0x242591219694282d,0x912196ae1319353e,0xf2193982d31620f3,0x10952e02fd109830,0xfe109df0f1a6f30f,0x1091591a440f0985,0x9bb055914109930f,0x181619c409457940,0x540fef0f61540f62,0x171b914978127161,1589122165735]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_28 : List (List Nat) := decS stop_W 2 [0x120e07235410e107,9044]
set_option maxHeartbeats 0 in
theorem stop_l_9_28 : LevelN true stop_T 9 stop_d_9_28 := levelStep_fast (nl := 579) (nx := stop_x_8) (decH stop_P_9 39 [0x5971694120536173,0x7061391591491b91,0x1818109149805f98]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((((((((((((((((((((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10) ++ stop_d_9_11) ++ stop_d_9_12) ++ stop_d_9_13) ++ stop_d_9_14) ++ stop_d_9_15) ++ stop_d_9_16) ++ stop_d_9_17) ++ stop_d_9_18) ++ stop_d_9_19) ++ stop_d_9_20) ++ stop_d_9_21) ++ stop_d_9_22) ++ stop_d_9_23) ++ stop_d_9_24) ++ stop_d_9_25) ++ stop_d_9_26) ++ stop_d_9_27) ++ stop_d_9_28)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10) stop_l_9_11) stop_l_9_12) stop_l_9_13) stop_l_9_14) stop_l_9_15) stop_l_9_16) stop_l_9_17) stop_l_9_18) stop_l_9_19) stop_l_9_20) stop_l_9_21) stop_l_9_22) stop_l_9_23) stop_l_9_24) stop_l_9_25) stop_l_9_26) stop_l_9_27) stop_l_9_28)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 309 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[378,215,214,6,209,248,431,373,7,144,3,5,228,51,11,17],[283,213,2,229,235,48,136,432,433,264,457,458,220,526,563,303],[570,582,583,286,315,643,15,314,666,670,683,684,18,24,41,736],[25,63,4,436,437,440,73,470,474,477,53,484,485,488,8,508],[509,512,216,541,544,47,549,552,10,12,52,13,14,91,151,651],[654,16,657,659,19,20,211,99,22,23,443,444,445,446,447,448],[449,450,451,452,453,454,455,456,459,460,461,462,463,464,465,466],[478,479,480,481,491,492,493,494,495,496,497,498,499,500,501,502],[503,504,505,515,516,517,518,519,520,521,522,523,524,525,527,528],[529,9,534,535,536,537,538,555,556,557,558,559,560,561,562,571],[572,573,574,575,576,577,578,579,580,581,584,585,586,587,588,593],[595,605,606,607,608,609,610,611,612,613,614,621,622,623,624,625],[626,627,628,630,631,632,633,634,635,636,637,638,644,645,647,648],[661,671,672,673,674,675,676,677,678,21,685,687,697,698,699,700],[701,702,703,710,711,712,714,715,716,717,718,724,434,435,438,439],[441,442,467,468,469,471,472,473,475,476,482,483,486,487,489,490],[506,507,510,511,513,514,530,531,532,533,539,540,542,543,545,546],[547,548,550,551,553,554,564,565,566,567,568,569,589,590,591,592],[594,596,597,598,599,600,601,602,603,604,615,616,617,618,619,620],[629,639,640,641,642,646,649,650,652,653,655,656,658,660,662,663],[664,665,31,667,668,669,679,680,681,682,686,688,689,690,691,692],[693,694,695,696,704,705,706,707,708,709,713,719,720,721,722,723],[725,726,727,728,729,730,731,732,733,734,735,737,738,739,740]]
def stop_d_10_0 : List (List Nat) := decS stop_W 13 [0x54f9107235410697,0x10d9723541059723,0x9972a93541072354,0x7235410e97235410,0x354104a789235410,0x5129062354107972,0x10bb720935410723,9044]
set_option maxHeartbeats 0 in
theorem stop_l_10_0 : LevelN true stop_T 10 stop_d_10_0 := levelStep_fast (nl := 309) (nx := stop_x_9) (decH stop_P_10 616 [0x65299b19f9499e95,0xadbb50aab54ad3ad,0xd11d8ad7adcb6ad5,0x1d5295f94e931d21,0x971d9b61d51d50a4,0x9ba1d91d40a81d42,0xe1dd1d0ac1d29b1d,0x92a71a031d21d11d,0x2d02df1d70a972a1,0x2ddb1a99032d22d1,0xb89ad762d52d0b94,0xadeb060badaada9d,0xbdfadfb7eaddad6c,0x2d082da972ddb0c0,0x1ca91a029e95a2d9,0x562c2bd0609981bd,0x6bd5bd4c4bd3bd3c,0x95d2dc2db2d1a0e9,0x13d5003df2de2d59,0x3d43d0b933d1c23d,0xd83d073d9963d1c5,0x195c29f94a92a793,0x7c73a6c78bd7bd67,0x94cbdbbd8cabd9bd,0xa19d2dc2db2d2a7f,0x5cd3dc3db3da3d73,0xc04df3d43ae3d419,0x4d34d3a24d1914d5,0x9cf2de2df1d741d4,0x84d74d64d754d4a3,0xbd6ceb7ebddbd39c,0xc4db4da4d94d0cdf,0xd1cd4a39c3d4d84d,0xb56bc4cd3cdac72c,0xc8cd7cd2c6cd5cda,0xcacd9cddc54a3c9c,0x3d12d02dccdbcde,0xcf4de4d54a3c9a3d,0x35d25d15d3c905dc,0x95a53c9355dcc45d,0xdfcd3cecddcdbb13,0xc12dd1dd6149fc0d,0x9b3d22d5597a16ad,0x85d75d65d6a54d54,0x6a49fc595d7a15a5,0xdfcd5dc5d1b5da5d,0x1d16a06d1f5d49e5,0x65de4d7200d13d75,0x9a599a78a285d75d,0xd36d26d200d16dd9,0xd8cfb4dd3dd56d46,0xd987dd66dd96dd5d,0x8dd26ac26276d00d,0xd9ddcb2495a58a39,0xddd10dcddbdd4cad,0xc0ed262fddedd398,0x39c3d32d5d98a26e,0x6d86d8a25a5264d5,0xc6d239b6d10da6d9,0x907d10df6de6dd6d,0x1ed7c1d99a7217d3,0x5920d4ed3ed0c2ed,0x7a1aabc16ed5ed61,0x4d7aa5923d761d49,0xa6d96d86d9a77a1f,0x47d37daa5920d27d,0xd5977d20d67d57d1,0x42d71d81aa97d187,0xd74d40d30dd3d33d,0x927db6d16d95d05,0xb7da7d40d30d7ed8,0xd30df7de7dd7dc7d,0xd081d28d18d40d08,0xb09ed8ed350dbae3,0xd26da5dbedaed2ce,0xdca3b9a7dba37dc6,0x8dba8cedba48d038,0xca350d68d350d305,0xfdfed60d0eedded,0xfd06c41fd0ab470d,0x90d43ca0da80d62,0x464044fd0a0d43fd,0xd47dd6d36db5d3da,0xd0404ca3dab7d80,1034123480]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_1 : List (List Nat) := decS stop_W 8 [0x2354107235411907,0x100a7235410b97ea,0x3410623581062354,0x4106a77235410726,565]
set_option maxHeartbeats 0 in
theorem stop_l_10_1 : LevelN true stop_T 10 stop_d_10_1 := levelStep_fast (nl := 309) (nx := stop_x_9) (decH stop_P_10 368 [0xc8fd7fd6fd5fdbb4,0xdea6919fd43d52d7,0x9fa4e6d46d115d94,0xbfd6169b0d8afd17,0xd890b1ea90d1cfd,0xd88dea38d469c7db,0x8db0d0b1fa4a8d98,0x1eae8dd8d1c8d69b,0x209d09f3d091df8d,0xddfd57dc5d25da4d,0x7d0900effd4cfbef,0x1b2a8d98d88d0b9d,0x810e19d092b892b0,0x6230e20e29d09d09,0xcb21b7940e2660d2,0xa480e70e8c60e50e,0xe2623b890e7969f,0x3d62d4091b26a0da,0xdd5d35db4d23b795,0x42448d23be7d7967,0x7959d49d39d1b2fa,0x99d89d279d3b69d,0xe0ed0e0cc0eb0e3c,0x60c0d8f0e89092b,0xa1d690b1670d01e,0x145dc4d0c0d8904d,0xb10b989f7df6d56d,0xd8959d49d39d2b00,0xb1d1c9d0b9dc0da9,0xe0dd0d814d63d72d,0xd07d66de5d55dd4d,0xd58de0dd0d11e877,0x98a9d69d19db8d78,0xf9de9de0dd9dd0d0,0xd73d82dc1d1ad0ad,0xd31e01d21e3f0d24,0x8df0d87d17d76df5,0x8d51e01d41e68d30,0x61ef0db9d79d29dc,0xe01d71e2ad3c9d9d,0x4b34d83d92dd1d81,0xa1e91e97d206d35b,0xb18d4bc1eb1eecac,0xec9d89d2e8dd8d35,0x2ef1ea0d60de1ed1,0x24b812ef9de9d4b0,0xc16b6b35b2ad35b3,0x90d132e2bc122e2d,0x8b7b52e270d142e2,0xb44d93da2de1d6b3,0x138b7b28d12138b7,0x1ad0ad7b199d2f8d,7026867]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10 : List (List Nat) := (stop_d_10_0 ++ stop_d_10_1)
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := (LevelN_append stop_l_10_0 stop_l_10_1)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 21 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[0,1,6,432,433,434,435,436,437,438,439,440,441,442,443,444],[445,446,447,448,449,450,451,452]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [37044486]
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 21) (nx := stop_x_10) (decH stop_P_11 30 [0x9291909872106543,0x9989796959214903,0xe9d92c91b90a9]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 16348878671624409429
def wit : Circuit := ⟨[⟨.and, [2,5]⟩, ⟨.or, [3,4]⟩, ⟨.and, [1,7]⟩, ⟨.or, [0,8]⟩, ⟨.not, [8]⟩, ⟨.or, [10,6]⟩, ⟨.or, [1,7]⟩, ⟨.and, [9,12]⟩, ⟨.or, [4,5]⟩, ⟨.or, [0,14]⟩, ⟨.and, [13,14]⟩, ⟨.not, [15]⟩, ⟨.or, [16,17]⟩, ⟨.and, [11,18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 1) (p2 := 17) (p3 := 19) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127883__k14

theorem PEqualNP.Outside.V_meta_127883__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16348878671624409429 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16348878671624409429 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127883__k14.upper, PEqualNP.Outside.V_meta_127883__k14.lower⟩
