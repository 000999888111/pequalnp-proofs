import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127868__k14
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 723401728380766730
def w4 : Nat := 17072280789786094828
def w5 : Nat := 18374966859414961920
def w6 : Nat := 17207390840222969548
def w7 : Nat := 5832250510525092080
def w8 : Nat := 17294086455919964160
def w9 : Nat := 18082228416801733360
def w10 : Nat := 14973571339666640844
def w11 : Nat := 11574427654092267680
def w12 : Nat := 11529390970613309440
def w13 : Nat := 6845575888801652480
def w14 : Nat := 720586935663331840
def w15 : Nat := 17654379923751630080
def w16 : Nat := 12249977906276641280
def w17 : Nat := 768438411859724970
def w18 : Nat := 1080880403494997760
def w19 : Nat := 11577242446809702570
def w20 : Nat := 18229723555195321596
def w21 : Nat := 3472328296227680304
def w22 : Nat := 2478931351460835054
def w23 : Nat := 18422818335611355050
def w24 : Nat := 18446462603027742720
def w25 : Nat := 17216961135462248174
def w26 : Nat := 18228584409609072880
def w27 : Nat := 18229710309516177648
def w28 : Nat := 18422537230001766400
def w29 : Nat := 281105609588650
def w30 : Nat := 18229723538015452408
def w31 : Nat := 19365474966228172
def w32 : Nat := 18228597638108347640
def w33 : Nat := 17363065391646375930
def w34 : Nat := 17361658008172560376
def w35 : Nat := 18413248040372076424
def w36 : Nat := 2478706466973164134
def w37 : Nat := 14738254668489084040
def w38 : Nat := 14738029784001413120
def w39 : Nat := 3708432819026329600
def w40 : Nat := 2459791053040053998
def w41 : Nat := 14757170082422194176
def w42 : Nat := 3684788551609941930
def w43 : Nat := 18446743708637331370
def w44 : Nat := 14757394966909865096
def w45 : Nat := 14757170374479970372
def w46 : Nat := 17361658016762494970
def w47 : Nat := 14738254960546860236
def w48 : Nat := 17363048856022282480
def w49 : Nat := 2459565876494606882
def w50 : Nat := 15987177832142724488
def w51 : Nat := 2483491249520583202
def w52 : Nat := 19140590478557252
def w53 : Nat := 1085086052652089348
def w54 : Nat := 4919131752989213764
def w55 : Nat := 17216886076613765802
def w56 : Nat := 17723336826295808240
def w57 : Nat := 23925373025976320
def w58 : Nat := 18446687487515413640
def w59 : Nat := 17361654709637676280
def w60 : Nat := 723406143607148046
def w61 : Nat := 12297904441321516782
def w62 : Nat := 1085086035472220160
def w63 : Nat := 18445336677350834170
def w64 : Nat := 1083695196212432650
def w65 : Nat := 18446727516610621680
def w66 : Nat := 24206478635564970
def w67 : Nat := 57421771435671756
def w68 : Nat := 9838338564826909900
def w69 : Nat := 723401745560635918
def w70 : Nat := 18412967080791375872
def w71 : Nat := 280959580700552
def w72 : Nat := 15986934255957377024
def w73 : Nat := 18302049378547658992
def w74 : Nat := 18446462895085518916
def w75 : Nat := 18427322304606961664
def w76 : Nat := 4919056694140731392
def w77 : Nat := 17650997757264326896
def w78 : Nat := 17723071912712929280
def w79 : Nat := 18446650250148948650
def w80 : Nat := 6148820867675914240
def w81 : Nat := 224884487670920
def w82 : Nat := 18422593451123684130
def w83 : Nat := 225176545447116
def w84 : Nat := 18445055228143861760
def w85 : Nat := 1083678660588339200
def w86 : Nat := 18422801799987261600
def w87 : Nat := 18445320141726740720
def w88 : Nat := 14757320200119158920
def w89 : Nat := 18229719139968940280
def w90 : Nat := 6148909172203540560
def w91 : Nat := 14178669461036646592
def w92 : Nat := 18229445395933298688
def w93 : Nat := 12316969680893815466
def w94 : Nat := 17365019180859715824
def w95 : Nat := 12297829674530810606
def w96 : Nat := 6076570103172059216
def w97 : Nat := 14757382013288497344
def w98 : Nat := 17940362863843014904
def w99 : Nat := 8608349214746279936
def w100 : Nat := 1012762419733073422
def w101 : Nat := 66992066674950382
def w102 : Nat := 17216698429492559872
def w103 : Nat := 262705969688302
def w104 : Nat := 18384537154654240546
def w105 : Nat := 18085043209519168250
def w106 : Nat := 361695345157406720
def w107 : Nat := 18377781652132396810
def w108 : Nat := 18422817605466914560
def w109 : Nat := 14757432788391882478
def w110 : Nat := 14757245141270676548
def w111 : Nat := 17361652519204354810
def w112 : Nat := 18374967589559402410
def w113 : Nat := 11574515958619894000
def w114 : Nat := 70932776479359228
def w115 : Nat := 278159262022908
def w116 : Nat := 868068828377776128
def w117 : Nat := 868082074056920076
def w118 : Nat := 12316969972951591662
def w119 : Nat := 57420895262343168
def w120 : Nat := 876173328588
def w121 : Nat := 3472540227093983472
def w122 : Nat := 1085099281151364108
def w123 : Nat := 71776995251257548
def w124 : Nat := 18389322083230547712
def w125 : Nat := 9838263505978427528
def w126 : Nat := 12297641735351828480
def w127 : Nat := 187647121205930
def w128 : Nat := 18446687779573189836
def w129 : Nat := 3689292520605548544
def w130 : Nat := 4957412933946328268
def w131 : Nat := 13889313184910721216
def w132 : Nat := 3038287259199220266
def w133 : Nat := 9799982325021313024
def w134 : Nat := 9259542123273814144
def w135 : Nat := 47851476196393130
def w136 : Nat := 17506321826814554866
def w137 : Nat := 15046755950319947984
def w138 : Nat := 17651002172490708212
def w139 : Nat := 12731870419501494448
def w140 : Nat := 14902075604643794638
def w141 : Nat := 14178673876263027908
def w142 : Nat := 15914838024376868060
def w143 : Nat := 10127624197330734220
def w144 : Nat := 12587190073825341102
def w145 : Nat := 11719107999768421026
def w146 : Nat := 13455272147882261178
def w147 : Nat := 9982943851654580874
def w148 : Nat := 5787213827046133840
def w149 : Nat := 14987134915110043596
def w150 : Nat := 17293822573129236480
def w151 : Nat := 14973624116224786380
def w152 : Nat := 17361376567555522560
def w153 : Nat := 1148698280712011520
def w154 : Nat := 67553994426286080
def w155 : Nat := 1081144286285725440
def w156 : Nat := 18442520853841248000
def w157 : Nat := 14770906057852898508
def w158 : Nat := 12320347724212513530
def w159 : Nat := 6124988953138320640
def w160 : Nat := 67555025218437360
def w161 : Nat := 18442521884633399280
def w162 : Nat := 12658122850304700330
def w163 : Nat := 17149969068787297792
def w164 : Nat := 17721934948970067440
def w165 : Nat := 18441958926089912302
def w166 : Nat := 17365582190942810366
def w167 : Nat := 17433700174704734704
def w168 : Nat := 1224997790627664128
def w169 : Nat := 1084254856221035532
def w170 : Nat := 12288221703838402696
def w171 : Nat := 18446744069414584320
def w172 : Nat := 18432332555757604044
def w173 : Nat := 6144110851919201348
def w174 : Nat := 18446744073692839680
def w175 : Nat := 4278255360
def w176 : Nat := 18070914270350592200
def w177 : Nat := 14128939168576050
def w178 : Nat := 361418285407011844
def w179 : Nat := 18084478051952425208
def w180 : Nat := 1084820013787778574
def w181 : Nat := 17723059766545413364
def w182 : Nat := 6148632112453145684
def w183 : Nat := 12659247667880046254
def w184 : Nat := 3617008641903833650
def w185 : Nat := 18374966855136706560
def w186 : Nat := 16208139425533583598
def w187 : Nat := 18374403900871474942
def w188 : Nat := 18398611856975790080
def w189 : Nat := 18085043209350738160
def w190 : Nat := 3617008641870147632
def w191 : Nat := 16927600443941511392
def w192 : Nat := 18302908165848628736
def w193 : Nat := 18374403896593350656
def w194 : Nat := 4278124286
def w195 : Nat := 71775010976366334
def w196 : Nat := 12297829382461893120
def w197 : Nat := 18374403900854828544
def w198 : Nat := 18446462603011031040
def w199 : Nat := 18374403896593415934
def w200 : Nat := 3689348814738567936
def w201 : Nat := 14757395259826621644
def w202 : Nat := 1291989857302614510
def w203 : Nat := 1229782941969608430
def w204 : Nat := 71777214277877760
def w205 : Nat := 12297829382304604320
def w206 : Nat := 17216961135226446048
def w207 : Nat := 68384065575908082
def w208 : Nat := 17364456273855836410
def w209 : Nat := 17578661999602102512
def w210 : Nat := 12297923205865206000
def w211 : Nat := 18085043205308416000
def w212 : Nat := 18446744073456906480
def w213 : Nat := 18374966859163299840
def w214 : Nat := 17365863605790044400
def w215 : Nat := 1085102592570167040
def w216 : Nat := 18446727516357980400
def w217 : Nat := 430663285767538170
def w218 : Nat := 18014673391583296000
def w219 : Nat := 361700868316920570
def w220 : Nat := 3617008641900556800
def w221 : Nat := 868082074107448332
def w222 : Nat := 3617008641061696050
def w223 : Nat := 58211229374533326
def w224 : Nat := 17709495984943580356
def w225 : Nat := 15987159432502824140
def w226 : Nat := 12297917686832230640
def w227 : Nat := 11719197408068956400
def w228 : Nat := 12659524727630441130
def w229 : Nat := 14974412466062085324
def w230 : Nat := 18374348710508022988
def w231 : Nat := 14829734328032808140
def w232 : Nat := 4991470824345029836
def w233 : Nat := 18374403900871343868
def w234 : Nat := 13455272147870071296
def w235 : Nat := 13455272147873217072
def w236 : Nat := 18441940234392235758
def w237 : Nat := 17362206638705144562
def w238 : Nat := 18445896337359437052
def w239 : Nat := 722836570814023688
def w240 : Nat := 1012762419732942348
def w241 : Nat := 3617008641903702576
def w242 : Nat := 17433981653976412656
def w243 : Nat := 13455272147881212586
def w244 : Nat := 14829735431805652428
def w245 : Nat := 4991471925827224900
def w246 : Nat := 1012762419749916174
def w247 : Nat := 12587190073842183854
def w248 : Nat := 3684563667122271010
def w249 : Nat := 15982393049595305420
def w250 : Nat := 18446744070840669440
def w251 : Nat := 12321755117702348800
def w252 : Nat := 12250071364765024000
def w253 : Nat := 12297829379609722880
def w254 : Nat := 3689348814455579170
def w255 : Nat := 18374966857988876800
def w256 : Nat := 17361641481306831610
def w257 : Nat := 18374966856562791680
def w258 : Nat := 2863311530
def w259 : Nat := 17216961131453612032
def w260 : Nat := 4008636142
def w261 : Nat := 71495735022846206
def w262 : Nat := 18374686483949813760
def w263 : Nat := 71776119077928960
def w264 : Nat := 18446462598732840960
def w265 : Nat := 4294901760
def w266 : Nat := 1008821709928664576
def w267 : Nat := 18370463191067066096
def w268 : Nat := 18441677528422547456
def w269 : Nat := 18446744069699801344
def w270 : Nat := 17221746279072137216
def w271 : Nat := 17149987760484974336
def w272 : Nat := 18374403900635672816
def w273 : Nat := 18446744073423220462
def w274 : Nat := 18374966859129744896
def w275 : Nat := 17361641481374203646
def w276 : Nat := 18374966855421923584
def w277 : Nat := 1229782937960972288
def w278 : Nat := 17213020425657839328
def w279 : Nat := 1229501458975559952
def w280 : Nat := 18442240478376099840
def w281 : Nat := 17289019829028581358
def w282 : Nat := 6148914691152302160
def w283 : Nat := 3689348814691381296
def w284 : Nat := 1229782938230460432
def w285 : Nat := 17289301308283481838
def w286 : Nat := 16204198715964976878
def w287 : Nat := 67253750442421998
def w288 : Nat := 18442505391958978800
def w289 : Nat := 17221746210067443438
def w290 : Nat := 17149970090989514478
def w291 : Nat := 66992070667988718
def w292 : Nat := 18442521884381737200
def w293 : Nat := 6148914691230946560
def w294 : Nat := 17216961135446650368
def w295 : Nat := 1229782938246189312
def w296 : Nat := 17149969068802895598
def w297 : Nat := 17365863670213570800
def w298 : Nat := 18446725308711104238
def w299 : Nat := 262709978263278
def w300 : Nat := 17216961135748574958
def w301 : Nat := 17216961131453673198
def w302 : Nat := 17361641481391042800
def w303 : Nat := 18374966855136771840
def w304 : Nat := 17438203843052630528
def w305 : Nat := 68117983761924338
def w306 : Nat := 17506321822738546688
def w307 : Nat := 17505758868271067888
def w308 : Nat := 18298404497500732912
def w309 : Nat := 15983518966682279376
def w310 : Nat := 3396328892856938274
def w311 : Nat := 3399988123170644514
def w312 : Nat := 18384294162584445474
def w313 : Nat := 2521771846362145314
def w314 : Nat := 18446500128729735714
def w315 : Nat := 6510615555426900570
def w316 : Nat := 6848390681519087370
def w317 : Nat := 17699416607230588320
def w318 : Nat := 5835065303242526970
def w319 : Nat := 14766965554206919918
def w320 : Nat := 18037191733322775120
def w321 : Nat := 3689348813882916864
def w322 : Nat := 17216961134889585868
def w323 : Nat := 5787213829909445370
def w324 : Nat := 1085102592486935050
def w325 : Nat := 14757395259540303598
def w326 : Nat := 18085043206655856720
def w327 : Nat := 70369817935872250
def w328 : Nat := 4210752250
def w329 : Nat := 3602934678316659200
def w330 : Nat := 12288259087233755784
def w331 : Nat := 6144129543616877892
def w332 : Nat := 1084258154755919628
def w333 : Nat := 18070969245931993800
def w334 : Nat := 361419384918639876
def w335 : Nat := 18432107379212156928
def w336 : Nat := 14482108531202509050
def w337 : Nat := 3674993371882992384
def w338 : Nat := 18085043208677017800
def w339 : Nat := 18374966858559310848
def w340 : Nat := 18157383382340401914
def w341 : Nat := 14468034568457485050
def w342 : Nat := 790956753599204090
def w343 : Nat := 18446744073441177600
def w344 : Nat := 12295014589755599520
def w345 : Nat := 6147507294877799760
def w346 : Nat := 18085043205476846090
def w347 : Nat := 18374966855388368640
def w348 : Nat := 12659530246579202730
def w349 : Nat := 11574427654260697770
def w350 : Nat := 18360329937284300492
def w351 : Nat := 14771469222554815742
def w352 : Nat := 360293467831665920
def w353 : Nat := 18446744069498471680
def w354 : Nat := 18086450601666805760
def w355 : Nat := 14829453952533974476
def w356 : Nat := 18014678889141436160
def w357 : Nat := 18374403900029324492
def w358 : Nat := 18446744073625336570
def w359 : Nat := 18374966859331074560
def w360 : Nat := 14757395259809791742
def w361 : Nat := 18374966855220593920
def w362 : Nat := 361700864106168320
def w363 : Nat := 18445331179792694010
def w364 : Nat := 70644695842880250
def w365 : Nat := 14771750482783227084
def w366 : Nat := 18086450584403049210
def w367 : Nat := 18014674465325120250
def w368 : Nat := 18432388629994982604
def w369 : Nat := 70369822130240250
def w370 : Nat := 18085043209502784000
def w371 : Nat := 361700864190055680
def w372 : Nat := 14771750701823216844
def w373 : Nat := 18014673391599680250
def w374 : Nat := 18446687778714209484
def w375 : Nat := 18446738554592361210
def w376 : Nat := 275955859520250
def w377 : Nat := 18085043209603382010
def w378 : Nat := 18085043205308480250
def w379 : Nat := 14844090874664635904
def w380 : Nat := 57984729979158734
def w381 : Nat := 14902075601174134784
def w382 : Nat := 14901512646100307660
def w383 : Nat := 792364149773434880
def w384 : Nat := 18288271243717967308
def w385 : Nat := 17709549861013353924
def w386 : Nat := 4268070196621216266
def w387 : Nat := 18377512271783528970
def w388 : Nat := 792363097690933770
def w389 : Nat := 18446473636967221770
def w390 : Nat := 12610271374108307200
def w391 : Nat := 6868094230541131600
def w392 : Nat := 12659530246651948800
def w393 : Nat := 6196671613727866880
def w394 : Nat := 18373840942327987964
def w395 : Nat := 1012199461189586444
def w396 : Nat := 17207128280282169344
def w397 : Nat := 3616445683360346672
def w398 : Nat := 6172840429334713770
def w399 : Nat := 13416428008381659696
def w400 : Nat := 18082139425079339520
def w401 : Nat := 216739039242486530
def w402 : Nat := 14954993707731570570
def w403 : Nat := 14974134298210127822
def w404 : Nat := 18230286513738808574
def w405 : Nat := 3472891254771167282
def w406 : Nat := 3511172435728281786
def w407 : Nat := 18301782248761654780
def w408 : Nat := 940140767623253260
def w409 : Nat := 3544386989794013488
def w410 : Nat := 11596945995831746800
def w411 : Nat := 12321567108377804800
def w412 : Nat := 8444378152304670000
def w413 : Nat := 17721757996317431040
def w414 : Nat := 17216923606038006988
def w415 : Nat := 18374401693258284284
def w416 : Nat := 1012760212119882764
def w417 : Nat := 17149931685391944704
def w418 : Nat := 17216923602029379584
def w419 : Nat := 1085102592318504960
def w420 : Nat := 18085032171453214960
def w421 : Nat := 13527462202737033216
def w422 : Nat := 12657946198299774720
def w423 : Nat := 12659353637523947520
def w424 : Nat := 18302062624226802940
def w425 : Nat := 940421143088401420
def w426 : Nat := 8608405508309975040
def w427 : Nat := 6869413300897386240
def w428 : Nat := 6872228114921226240
def w429 : Nat := 18374403900837788924
def w430 : Nat := 18084767257701908480
def w431 : Nat := 361695345325834240
def w432 : Nat := 6148914692668172970
def w433 : Nat := 13455272145557925936
def w434 : Nat := 18084954904823070720
def w435 : Nat := 217020518497387010
def w436 : Nat := 14974415776319703690
def w437 : Nat := 17578661999635788530
def w438 : Nat := 1085367506069793450
def w439 : Nat := 14974415777465028302
def w440 : Nat := 18229723555229007614
def w441 : Nat := 868082074090606094
def w442 : Nat := 3472328296261366322
def w443 : Nat := 3472328298552015546
def w444 : Nat := 17361376567723993770
def w445 : Nat := 3544668469048913968
def w446 : Nat := 6148914689804861440
def w447 : Nat := 12369888076039367594
def w448 : Nat := 48038393173158570
def w449 : Nat := 12249978636421081770
def w450 : Nat := 18230567980125650172
def w451 : Nat := 217020518514033408
def w452 : Nat := 12249977906287782570
def w453 : Nat := 18446740762239237372
def w454 : Nat := 12297829379609766570
def w455 : Nat := 18229723555245849852
def w456 : Nat := 13402917003337972224
def w457 : Nat := 52355144544288954
def w458 : Nat := 13455272144749461504
def w459 : Nat := 3132799674
def w460 : Nat := 17269879238550024106
def w461 : Nat := 14974415777468305152
def w462 : Nat := 18084480250975681272
def w463 : Nat := 17723060866057041396
def w464 : Nat := 12659248767391674286
def w465 : Nat := 795460421947099914
def w466 : Nat := 17940925822386501882
def w467 : Nat := 5859272520612467024
def w468 : Nat := 18085043209485482232
def w469 : Nat := 12659530246646574766
def w470 : Nat := 795741901202000394
def w471 : Nat := 17940362863876700922
def w472 : Nat := 11719107999734735008
def w473 : Nat := 5859553999867367504
def w474 : Nat := 17216398176918761196
def w475 : Nat := 15986896717943201244
def w476 : Nat := 2531624570060940066
def w477 : Nat := 17072843748329581806
def w478 : Nat := 4991190446555546948
def w479 : Nat := 9982380893111093896
def w480 : Nat := 2531904945526088226
def w481 : Nat := 17072282997399285486
def w482 : Nat := 4991470822020695108
def w483 : Nat := 17216961135428562156
def w484 : Nat := 13527612320703494842
def w485 : Nat := 2531906049315840546
def w486 : Nat := 17072280789819780846
def w487 : Nat := 3684544975424594466
def w488 : Nat := 1083689698654292490
def w489 : Nat := 14767002937602273006
def w490 : Nat := 17364467268972116730
def w491 : Nat := 9607678634631714
def w492 : Nat := 2464350951099802146
def w493 : Nat := 724809103264647690
def w494 : Nat := 17207390986251857646
def w495 : Nat := 18082228459751406330
def w496 : Nat := 3684563666837053986
def w497 : Nat := 1083695196128545290
def w498 : Nat := 14766965554777353966
def w499 : Nat := 17364456274023611130
def w500 : Nat := 6147507294793912400
def w501 : Nat := 3688504376876347440
def w502 : Nat := 17216961135460019916
def w503 : Nat := 18085043209518512880
def w504 : Nat := 5787213827056619760
def w505 : Nat := 5787213827040890880
def w506 : Nat := 3472328296224534528
def w507 : Nat := 12659530246663090090
def w508 : Nat := 14974415777481674700
def w509 : Nat := 2464351024113132066
def w510 : Nat := 724809124739156490
def w511 : Nat := 17207390840225197806
def w512 : Nat := 18082228416802388730
def w513 : Nat := 5788621223404523600
def w514 : Nat := 3473172734042714160
def w515 : Nat := 3689330049743462946
def w516 : Nat := 1085097073453959690
def w517 : Nat := 14757432788964536046
def w518 : Nat := 17361652519372782330
def w519 : Nat := 17216961134889594606
def w520 : Nat := 18085043209350740730
def w521 : Nat := 4919131753275540548
def w522 : Nat := 18446744072277895850
def w523 : Nat := 1229764173535182848
def w524 : Nat := 144680345676153346
def w525 : Nat := 2449995581255328256
def w526 : Nat := 15924971278159633664
def w527 : Nat := 18432388630850633676
def w528 : Nat := 18446744072850558156
def w529 : Nat := 4042322160
def w530 : Nat := 18084767257870336000
def w531 : Nat := 17316604797659443280
def w532 : Nat := 6125175870115086080
def w533 : Nat := 5787213829741015280
def w534 : Nat := 15987178196928613580
def w535 : Nat := 17723342345244569840
def w536 : Nat := 216176080698999552
def w537 : Nat := 14916149568230969088
def w538 : Nat := 13522827173100698538
def w539 : Nat := 9847833801217706154
def w540 : Nat := 17577817561837401072
def w541 : Nat := 12297829381900372104
def w542 : Nat := 6148914690950186052
def w543 : Nat := 1085102592520621068
def w544 : Nat := 13527612320434006698
def w545 : Nat := 9838263506551089834
def w546 : Nat := 18062524867779689130
def w547 : Nat := 1152657617521213440
def w548 : Nat := 3688504376926679856
def w549 : Nat := 12252792698994076170
def w550 : Nat := 17365598692207165440
def w551 : Nat := 18084954904991541930
def w552 : Nat := 723578337436019370
def w553 : Nat := 11574438692158220970
def w554 : Nat := 17294102948594384640
def w555 : Nat := 18085043208171727530
def w556 : Nat := 723401731075648170
def w557 : Nat := 12297829383820475130
def w558 : Nat := 12297829379778152970
def w559 : Nat := 14974415777431342284
def w560 : Nat := 18422724877122972330
def w561 : Nat := 12321754755499010730
def w562 : Nat := 18422818334185269930
def w563 : Nat := 47851479048563370
def w564 : Nat := 17361641481122672640
def w565 : Nat := 12321755120565660330
def w566 : Nat := 18446650248717314730
def w567 : Nat := 187649984473770
def w568 : Nat := 12297829383904668330
def w569 : Nat := 17361641477096079360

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
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 7378697629483820646
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 1943332892117048056
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (8738,3,[2,3],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (13056,3,[0,2],false) := mkSlice (w := 8) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(52428,3,[0,2,3],false),(8738,3,[2,3],false),(13056,3,[0,2],false)]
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
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,5,6,7,9,11,12],[0,1,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16,32,64,128,512,2048,4096]
def s2_QM : List Nat := [1,2,4,256,1024,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,3,8,6,2,4,5,7,17,9,10,15,11,12,13],[14,16,18,19,20]]
def s2_d_3 : List (List Nat) := [[w3,w4,w2,w5],[w3,w6,w2,w5],[w3,w7,w1,w5],[w0,w6,w8,w2],[w0,w1,w8,w9],[w0,w10,w8,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 6 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w3,w11,w1,w2,w5],[w11,w0,w4,w2,w5],[w0,w4,w2,w5],[w12,w0,w1,w2,w5],[w13,w0,w1,w2,w5],[w14,w0,w1,w2,w5],[w0,w1,w2,w15,w5],[w3,w16,w1,w2,w5],[w16,w0,w6,w2,w5],[w0,w6,w2,w5],[w0,w1,w2,w9,w5],[w7,w0,w1,w2,w5],[w16,w0,w1,w8,w2],[w17,w0,w1,w2,w5],[w18,w0,w1,w8,w2],[w19,w0,w1,w2,w5],[w18,w0,w10,w2,w5],[w0,w10,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 6) (nx := s2_x_3) (decHints s2_P 34 [1015386984171962912,15767482209140832,307]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 18 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[w11,w0,w1,w2,w5],[w3,w0,w1,w2,w5],[w16,w0,w1,w2,w5],[w0,w1,w2,w20,w5],[w21,w0,w1,w2,w5],[w0,w1,w8,w2,w5],[w18,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 18) (nx := s2_x_4) (decHints s2_P 93 [2308113792253321218,12745222173068943392,5422863070163689728,1949496788397196723,1031852484259573249,1947437681585574881,10018169425487828705,15500960471473]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 7 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 7) (nx := s2_x_5) (decHints s2_P 22 [9241387565041454593,2702380560]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 7668058320836127338
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (204,3,[0,2],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(204,3,[0,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64]
def s3_QM : List Nat := [1,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [736]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 2893606913523066920
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (170,3,[1,2],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(170,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32]
def s4_QM : List Nat := [1,2,4,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [480]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 2170205185142300190
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (85,3,[1,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(85,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16]
def s5_QM : List Nat := [1,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [736]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1939392182312639210
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(13107,4,[0,2,3],false),(21845,4,[2,1,3],false),(61680,4,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64,128,512,2048,4096]
def s6_QM : List Nat := [1,4,16,256,1024,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,1,0]]
def s6_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 8 [68177811606497]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 1880844493789993498
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (51,3,[0,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(51,3,[0,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16]
def s7_QM : List Nat := [1,4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [480]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 163820936154710598
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(3855,4,[0,3,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,64,512]
def s8_QM : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [1504]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 164081125273562858
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (16711935,7,[1,2,0,4],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (252645135,6,[0,3,1,4],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (252641280,4,[0,3,1],false) := mkSlice (w := 16) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (15728880,3,[1,0,4],false) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (251662080,3,[0,1,4],false) := mkSlice (w := 8) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (67372036,3,[3,4],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_7 : SliceProp true s9_R s9_T (786444,3,[0,4],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(16711935,7,[1,2,0,4],false),(252645135,6,[0,3,1,4],false),(4294901760,5,[0,1,2,3],false),(252641280,4,[0,3,1],false),(15728880,3,[1,0,4],false),(251662080,3,[0,1,4],false),(67372036,3,[3,4],false),(786444,3,[0,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_7
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,2)]),(1,[]),(0,[(1,1,2)]),(0,[(3,1,2)]),(3,[]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,0,2)]),(4,[]),(0,[(3,1,2),(2,3,4)]),(3,[(1,0,1)]),(2,[(2,1,3)]),(0,[(3,2,3),(2,0,4)]),(0,[(0,0,3),(1,1,4)]),(0,[(2,0,3)]),(0,[(0,0,3)]),(7,[]),(0,[(1,1,3),(0,0,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(0,0,3),(1,2,4)]),(0,[(2,2,3)]),(0,[(2,0,3),(1,2,4)]),(0,[(3,2,3)]),(0,[(2,0,2),(0,0,2)]),(5,[]),(0,[(0,0,2),(1,1,4)]),(0,[(0,0,2),(0,3,4)]),(0,[(0,0,2),(1,3,4)]),(0,[(0,0,2),(3,3,4)]),(0,[(0,0,2),(2,3,4)]),(6,[]),(0,[(3,2,3),(0,2,3)]),(2,[(2,1,3),(1,1,2)]),(0,[(0,2,3),(0,0,3),(1,2,5)]),(0,[(2,2,3),(2,0,4)]),(0,[(3,2,3),(1,1,4)]),(0,[(2,0,2),(0,0,2),(1,1,5)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,18,22,25],[0,2,4,8,12,16,19,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,4194304,33554432]
def s9_QM : List Nat := [1,4,16,256,4096,65536,524288,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 39 39 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[32,17,5,26,11,9,24,37,12,14,20,2,42,43,56,41],[44,19,16,45,46,52,53,60,49,51,54,55,59,65,93,8],[39,40,47,48,50,58,63,66,69,71,74,76,88,89,15,7],[0,36,21,23,57,67,68,70,72,78,81,86,87,90,91,98],[6,61,62,64,73,75,77,79,80,82,83,84,85,92,94,99],[101,104,106,117,1,4,27,95,97,102,103,105,22,107,109,119],[120,121,122,123,35,29,31,34,10,96,100,108,110,111,112,113],[114,115,116,118,13,124,125,127,128,129,130,131,132,137,138,139],[141,144,3,38,25,28,30,33,126,133,134,135,136,140,142,143],[145,146,18]]
def s9_d_3 : List (List Nat) := [[w22,w2,w23,w24],[w25,w26,w23,w24],[w25,w27,w28,w23],[w29,w25,w27,w23],[w25,w30,w23,w24],[w31,w0,w32,w24],[w0,w1,w30,w28],[w0,w1,w33,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 8 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w0,w1,w34,w35,w24],[w36,w37,w2,w23,w24],[w37,w25,w32,w23,w24],[w25,w32,w23,w24],[w38,w25,w2,w23,w24],[w39,w25,w2,w23,w24],[w40,w41,w2,w23,w24],[w41,w25,w27,w23,w24],[w25,w27,w23,w24],[w42,w25,w2,w23,w24],[w41,w25,w2,w28,w23],[w29,w41,w25,w2,w23],[w1,w25,w2,w28,w43],[w44,w25,w2,w23,w24],[w45,w25,w2,w23,w24],[w1,w25,w46,w23,w24],[w47,w25,w2,w23,w24],[w1,w25,w48,w23,w24],[w31,w49,w2,w23,w24],[w49,w1,w2,w28,w43],[w1,w50,w2,w23,w24],[w49,w1,w46,w23,w24],[w51,w1,w2,w23,w24],[w49,w1,w48,w23,w24],[w52,w0,w37,w32,w24],[w52,w53,w0,w1,w24],[w54,w55,w27,w5,w24],[w0,w1,w56,w28,w23],[w29,w0,w1,w56,w23],[w0,w1,w32,w28,w24],[w57,w0,w1,w32,w24],[w0,w1,w26,w23,w24],[w31,w0,w37,w2,w24],[w0,w37,w45,w2,w24],[w0,w37,w1,w46,w24],[w0,w37,w1,w48,w24],[w0,w38,w1,w32,w24],[w39,w0,w1,w32,w24],[w0,w37,w1,w26,w24],[w0,w38,w1,w2,w58],[w0,w37,w1,w59,w24],[w52,w0,w1,w46,w24],[w1,w55,w27,w23,w24],[w1,w55,w2,w28,w23],[w29,w1,w55,w2,w23],[w0,w1,w27,w28,w23],[w29,w0,w1,w27,w23],[w60,w61,w1,w23,w24],[w61,w1,w2,w28,w23],[w62,w0,w1,w28,w63],[w64,w0,w1,w28,w65],[w0,w44,w1,w2,w28],[w66,w0,w1,w2,w28],[w0,w1,w30,w23,w24],[w67,w68,w0,w56,w24],[w67,w69,w0,w1,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 8) (nx := s9_x_3) (decHints s9_P 38 [5412002244428415968,5718539554224533936,6174687346972951992,13382649904274361093,2226]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 56 = s9_d_4.length := rfl
def s9_d_5_0 : List (List Nat) := [[w0,w1,w2,w70,w35,w24],[w71,w0,w1,w2,w35,w24],[w37,w25,w2,w23,w24],[w41,w25,w2,w23,w24],[w1,w25,w2,w28,w23,w24],[w1,w25,w2,w23,w24,w43],[w29,w1,w25,w2,w23,w24],[w57,w1,w25,w2,w23,w24],[w40,w0,w41,w2,w5,w24],[w0,w41,w25,w27,w5,w24],[w0,w25,w27,w5,w24],[w0,w1,w72,w73,w5,w24],[w0,w1,w73,w5,w24],[w49,w1,w2,w28,w23,w24],[w49,w1,w2,w23,w24,w43],[w29,w49,w1,w2,w23,w24],[w57,w49,w1,w2,w23,w24],[w52,w0,w37,w2,w24],[w52,w0,w1,w2,w24,w74],[w52,w0,w1,w2,w75,w24],[w76,w1,w55,w2,w5,w24],[w76,w68,w0,w2,w5,w24],[w76,w0,w1,w77,w5,w24],[w0,w1,w77,w5,w24],[w54,w41,w55,w2,w5,w24],[w54,w0,w41,w27,w5,w24],[w54,w0,w27,w5,w24],[w0,w1,w78,w56,w5,w24],[w0,w1,w2,w28,w23,w79],[w80,w0,w1,w56,w23,w24],[w0,w1,w56,w23,w24],[w80,w0,w1,w2,w28,w23],[w29,w80,w0,w1,w2,w23],[w0,w37,w1,w32,w23,w24],[w0,w1,w32,w23,w24],[w0,w38,w1,w2,w23,w24],[w39,w0,w1,w2,w23,w24],[w0,w37,w1,w2,w28,w24],[w0,w37,w1,w2,w24,w43],[w29,w0,w37,w1,w2,w24],[w57,w0,w37,w1,w2,w24],[w0,w37,w1,w32,w24],[w0,w38,w37,w1,w2,w24],[w0,w37,w1,w2,w24,w58],[w81,w0,w37,w1,w2,w24],[w39,w0,w37,w1,w2,w24],[w0,w1,w2,w23,w75,w24],[w52,w0,w1,w2,w28,w24],[w29,w52,w0,w1,w2,w24],[w41,w1,w55,w2,w23,w24],[w1,w55,w2,w23,w24],[w0,w41,w1,w27,w23,w24],[w0,w1,w27,w23,w24],[w42,w0,w1,w2,w23,w24],[w0,w41,w1,w2,w28,w23],[w29,w0,w41,w1,w2,w23],[w61,w1,w2,w23,w24],[w0,w1,w2,w82,w23,w24],[w83,w0,w1,w2,w28,w23],[w62,w0,w1,w23,w63,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5_0 : LevelN true s9_T 5 s9_d_5_0 := levelStep_fast (nl := 56) (nx := s9_x_4) (decHints s9_P 224 [3106922649616826460,12684318647610761307,13668472821766817986,13524568099949035190,6934291085634935823,711986628023400626,6985306962127527262,17297130539792271119,7927109590108464000,14617769615108735204,52922452568363788,12690523427267731483,12593273843578047698,18286320683561582032,15712793068612619953,15712789787941597200,869156288929309438,274984435247676239,16073312916523442429,2162024722578053903,18284068631410241567,1009122550425334017,1459464539480330255,487866639]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_1 : List (List Nat) := [[w0,w1,w2,w28,w63,w24],[w0,w1,w2,w23,w84,w24],[w85,w0,w1,w2,w23,w24],[w64,w0,w1,w23,w24,w65],[w64,w0,w1,w2,w28,w24],[w0,w1,w2,w28,w23,w65],[w0,w1,w2,w86,w23,w24],[w62,w0,w1,w2,w28,w23],[w31,w0,w1,w2,w23,w24],[w0,w1,w2,w23,w87,w24],[w0,w1,w2,w28,w43],[w0,w44,w1,w2,w23,w24],[w0,w45,w1,w2,w23,w24],[w0,w1,w46,w23,w24],[w0,w47,w1,w2,w23,w24],[w0,w1,w48,w23,w24],[w0,w88,w1,w89,w5,w24],[w0,w1,w89,w5,w24],[w80,w1,w55,w2,w5,w24],[w80,w0,w1,w77,w5,w24],[w76,w0,w1,w56,w5,w24],[w68,w0,w1,w56,w5,w24],[w67,w80,w68,w0,w2,w24],[w67,w68,w0,w2,w24],[w68,w0,w41,w2,w5,w24],[w67,w80,w0,w1,w56,w24],[w90,w0,w1,w56,w5,w24],[w0,w91,w1,w56,w5,w24],[w67,w0,w1,w56,w24],[w0,w41,w1,w56,w5,w24],[w80,w0,w1,w27,w5,w24],[w0,w1,w92,w5,w65],[w0,w1,w92,w27,w5,w24],[w0,w1,w92,w27,w5],[w67,w0,w1,w2,w75,w24],[w67,w0,w93,w1,w2,w24],[w67,w0,w1,w94,w24],[w67,w0,w95,w1,w2,w24],[w67,w0,w41,w1,w27,w24],[w67,w0,w1,w27,w24],[w0,w1,w55,w27,w5,w24],[w0,w41,w1,w77,w5,w24],[w76,w0,w1,w27,w5,w24],[w0,w41,w1,w92,w27,w5],[w96,w0,w1,w27,w5,w24],[w0,w97,w1,w27,w5,w24],[w60,w0,w61,w1,w5,w24],[w60,w0,w1,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5_1 : LevelN true s9_T 5 s9_d_5_1 := levelStep_fast (nl := 56) (nx := s9_x_4) (decHints s9_P 113 [15051924051757708061,4345882294722822161,18064075763632452111,13677637681846353953,636218176617929919,2179677722378973196,14114299924883687904,10232989578233712131,3598379483231478545,54870032048327727,3314665819843132716]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5 : List (List Nat) := (s9_d_5_0 ++ s9_d_5_1)
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := (LevelN_append s9_l_5_0 s9_l_5_1)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 108 = s9_d_5.length := rfl
def s9_d_6_0 : List (List Nat) := [[w0,w1,w98,w5,w24],[w0,w1,w2,w35,w24],[w99,w0,w1,w2,w5,w24],[w1,w25,w2,w23,w24],[w0,w41,w25,w2,w5,w24],[w100,w0,w1,w5,w24],[w101,w0,w1,w2,w24],[w0,w1,w102,w2,w5,w24],[w0,w1,w102,w2,w5],[w103,w0,w1,w2,w5],[w0,w1,w2,w104,w24],[w0,w1,w72,w2,w5,w24],[w49,w1,w2,w23,w24],[w52,w0,w1,w2,w24],[w76,w0,w1,w2,w5,w24],[w54,w0,w41,w2,w5,w24],[w62,w0,w1,w105,w5,w24],[w106,w0,w1,w2,w5,w24],[w0,w1,w2,w107,w24],[w0,w1,w2,w78,w5,w24],[w3,w0,w1,w5,w24,w65],[w0,w1,w2,w23,w24,w79],[w80,w0,w1,w2,w23,w24],[w0,w37,w1,w2,w23,w24],[w0,w37,w1,w2,w24],[w52,w0,w1,w2,w23,w24],[w0,w41,w1,w2,w23,w24],[w83,w0,w1,w2,w23,w24],[w0,w1,w2,w23,w63,w24],[w64,w0,w1,w2,w23,w24],[w0,w1,w2,w23,w24,w65],[w62,w0,w1,w2,w23,w24],[w0,w1,w2,w28,w23,w24],[w0,w1,w2,w23,w24,w43],[w29,w0,w1,w2,w23,w24],[w57,w0,w1,w2,w23,w24],[w0,w1,w2,w108,w24],[w67,w0,w1,w2,w24,w79],[w0,w88,w1,w2,w5,w24],[w0,w109,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6_0 : LevelN true s9_T 6 s9_d_6_0 := levelStep_fast (nl := 108) (nx := s9_x_5) (decHints s9_P 565 [13947612993428754400,18303168950357421109,16169785242270321413,12767152682568953887,10236031643554939153,11392383427036569634,1220440318907871200,207503124339876446,14907229290014441726,16216613141701262868,18305658715331640064,8138111110779771912,157065983372235232,2657172193276726208,16144880083495216414,4922926836995290449,18243816042151607811,1020311738592125650,5621988634273908565,1055158969456397834,11664564978230238787,17063327565809059434,3534767928141171712,17604504837686353166,12749922405593440416,4602762708709543917,1152092528926655408,16154659932101144830,232832711434126388,3250754716739571518,1084874933517005792,152898070282178306,2234914747769029694,16276839408706264588,3316006062431411715,2248212046637040097,2242288901542588212,17357750387903312949,2282763358269731809,4900748046023003662,1027741140563919075,17357999142728635104,13164269302963156081,1084525486417959638,2256848788005188544,4675656094391988724,1108847218983650095,3671592787774619451,2589574211179918148,12913706897453085760,17370363886847844280,4895416824506803249,13164271303757394736,8061517978467197129,16147801230107797169,2755937028379017344,161567818571982655,31529214]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_1 : List (List Nat) := [[w0,w110,w2,w5,w24],[w0,w1,w111,w5,w24],[w0,w1,w2,w112,w24],[w76,w80,w0,w1,w2,w5,w24],[w80,w68,w0,w1,w2,w5,w24],[w68,w0,w1,w2,w5,w24],[w80,w0,w1,w2,w56,w5,w24],[w80,w0,w1,w56,w5,w24],[w0,w1,w2,w56,w5,w24],[w0,w1,w56,w5,w24],[w106,w80,w0,w1,w2,w5,w24],[w80,w113,w0,w1,w5,w24],[w67,w80,w0,w1,w2,w24],[w80,w0,w41,w1,w2,w5,w24],[w0,w1,w20,w5,w24,w65],[w114,w0,w1,w2,w24],[w0,w1,w2,w92,w5,w24],[w0,w1,w2,w92,w5],[w115,w0,w1,w2,w5],[w116,w0,w1,w2,w5,w24],[w117,w62,w0,w1,w5,w24],[w0,w118,w1,w2,w24],[w52,w67,w0,w1,w2,w24],[w119,w67,w0,w1,w2,w24],[w120,w67,w0,w1,w2,w24],[w67,w0,w41,w1,w2,w24],[w83,w67,w0,w1,w2,w24],[w67,w0,w1,w2,w24,w65],[w67,w62,w0,w1,w2,w24],[w0,w41,w1,w55,w2,w5,w24],[w0,w1,w55,w2,w5,w24],[w76,w0,w41,w1,w2,w5,w24],[w0,w41,w1,w2,w27,w5,w24],[w0,w41,w1,w27,w5,w24],[w0,w1,w2,w27,w5,w24],[w0,w1,w27,w5,w24],[w116,w0,w41,w1,w2,w5,w24],[w121,w0,w41,w1,w5,w24],[w122,w0,w1,w5,w24],[w123,w0,w1,w2,w24],[w0,w61,w1,w2,w5,w24],[w0,w1,w2,w124,w24],[w90,w0,w1,w2,w5,w24],[w0,w97,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6_1 : LevelN true s9_T 6 s9_d_6_1 := levelStep_fast (nl := 108) (nx := s9_x_5) (decHints s9_P 532 [2171139503738154976,594336544133836768,5976499966580869902,10660830430926089984,36863530690600990,8133592117846941221,738434216957378590,7926868736745997310,8223588852956872533,15273892104980749647,2458525616792555554,1382919555172992263,7349895564194882784,11813068199370612872,4576489416501019632,4493432322829447181,1864628892999021554,17459920314387390622,94313900067070707,5917993659443568942,16225912382444935573,10238335679199186512,5477222546786884576,3546832319555338979,3733818614534254817,3320052192977641230,3810462081318515427,9826297900912665363,351709443918931184,16179249839126480926,207463003101097491,13898254549960753633,3315212571782536129,2237734688386437148,6882333523508559368,17645191323768176642,657798291258667076,2450608627168914976,135739453969806832,17676676919621190629,16425226037942523205,2995825101113742927,2167661817999806738,3161695165044891881,11386754726038240786,13977153303075498465,17318018284781604237,8061481188866969701,16172624117611240977,157065403001352976,8502481165397058174,3023072]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6 : List (List Nat) := (s9_d_6_0 ++ s9_d_6_1)
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := (LevelN_append s9_l_6_0 s9_l_6_1)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 84 = s9_d_6.length := rfl
def s9_d_7_0 : List (List Nat) := [[w125,w0,w1,w2,w5,w24],[w0,w1,w25,w2,w5,w24],[w49,w0,w1,w2,w5,w24],[w54,w0,w1,w2,w5,w24],[w0,w1,w2,w105,w5,w24],[w3,w0,w1,w2,w5,w24],[w0,w1,w2,w23,w24],[w126,w0,w1,w2,w5,w24],[w0,w1,w2,w5,w24,w79],[w127,w0,w1,w2,w5,w24],[w80,w0,w1,w2,w5,w24],[w0,w1,w2,w20,w5,w24],[w117,w0,w1,w2,w5,w24],[w67,w0,w1,w2,w24],[w0,w41,w1,w2,w5,w24],[w0,w1,w2,w5,w24,w128],[w83,w0,w1,w2,w5,w24],[w129,w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7_0 : LevelN true s9_T 7 s9_d_7_0 := levelStep_fast (nl := 84) (nx := s9_x_6) (decHints s9_P 484 [14177859440560425184,16162027089737016518,2166708531534021023,12889596038191525856,14533645460391210517,15789023113133563415,13693688210853487329,16162874322805726897,17951255283010277882,18091801937879740561,54799522602285536,4274164596180733710,11358623686186037797,16189315731387836959,17356903750725398879,16586210627182141089,13578618822523407104,12466188080755998960,10447751681828195280,4497865634241044732,7712693641631630848,4476579038045331486,12750502675383725606,10233561551866954466,16199714906775412973,4472918653836066994,215613001896427746,2301605357113373922,3250773129262395392,7629201538130440251,16150472184367572495,6918129495795768928,4472742796119368206,17429266952133796156,351793083729194945,1143950457181692350,13051417362075566578,2242544258451398938,441104286991046368,4539666840488509487,193667639871025904,4076080649342896,17527767800832192546,2828018739532087107,7057395384445729547,8872129053325394043,1205522407726506014,1747201038149492558,16319675061898506978,1026200855126402008,16302189464083882496,16236304614663447042,10237281392479895650]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7_1 : List (List Nat) := [[w0,w1,w2,w5,w24,w65],[w62,w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7_1 : LevelN true s9_T 7 s9_d_7_1 := levelStep_fast (nl := 84) (nx := s9_x_6) (decHints s9_P 77 [14199657150905459424,7130009662091317501,17806984784633805858,16306992064555573840,16301638819152548090,352639638472638704,16491289946045287534,15145357388537617952,9767264009764]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7 : List (List Nat) := (s9_d_7_0 ++ s9_d_7_1)
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := (LevelN_append s9_l_7_0 s9_l_7_1)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 20 = s9_d_7.length := rfl
def s9_d_8 : List (List Nat) := [[w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 20) (nx := s9_x_7) (decHints s9_P 37 [818295084000439388,10123136548423294301,12330395135565892571,801180291920804701,130420575133]) s9_cfg s9_l_7 s9_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T : Nat := 7694517372380015304
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (41120,3,[1,3],false) := mkSlice (w := 5) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (61440,3,[0,1],false) := mkSlice (w := 12) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (52224,3,[0,2],false) := mkSlice (w := 10) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(41120,3,[1,3],false),(61440,3,[0,1],false),(52224,3,[0,2],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,128,512,2048,8192,16384]
def s10_QM : List Nat := [1,2,4,16,32,256,1024,4096,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,2,0,4,3,7,5,6,8,9]]
def s10_d_3 : List (List Nat) := [[w130,w125,w16,w2],[w125,w16,w131],[w132,w125,w131,w5],[w130,w16,w0,w131],[w132,w16,w131,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [994]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 5 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w125,w16,w1,w2],[w125,w0,w131,w5],[w133,w16,w0,w1,w2],[w130,w16,w0,w1,w2],[w16,w0,w131,w1],[w134,w0,w131,w1,w5],[w132,w0,w131,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 5) (nx := s10_x_3) (decHints s10_P 38 [16289801533670940706,508369388247778817,5926519124229]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 7 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w125,w0,w1,w2,w5],[w16,w0,w1,w2,w5],[w16,w0,w1,w2],[w135,w0,w1,w2],[w0,w131,w1,w2,w5],[w0,w131,w1,w5],[w117,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 7) (nx := s10_x_4) (decHints s10_P 80 [63403339325628433,1174912922040537091,10233354861184082494,207497686390222341,3533364514018222526,1432283288736715489,504946750]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 7 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 7) (nx := s10_x_5) (decHints s10_P 20 [37443938867347732,31600153]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 9114861777597660798
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64]
def s11_QM : List Nat := [1,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 3 6 2 4 1365 4095 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s11_d_2 : List (List Nat) := [[w125,w25,w2],[w0,w1,w136],[w0,w1,w137],[w0,w1,w138],[w0,w139,w1],[w11,w1,w105],[w0,w140,w2],[w0,w141,w2],[w0,w142,w2],[w143,w0,w2],[w0,w131,w20],[w144,w1,w2],[w145,w1,w2],[w146,w1,w2],[w147,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_2 : 15 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w125,w0,w1,w2],[w0,w1,w25,w2],[w49,w0,w1,w2],[w54,w0,w1,w2],[w11,w0,w1,w2],[w0,w1,w2,w105],[w3,w0,w1,w2],[w148,w0,w1,w2],[w0,w131,w1,w2],[w0,w1,w2,w20],[w117,w0,w1,w2],[w21,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 15) (nx := s11_x_2) (decHints s11_P 18 [802390081202897664,3877659]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 12 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 12) (nx := s11_x_3) (decHints s11_P 12 [196441185604656]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 4485090715960753726
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (85,3,[1,2],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(85,3,[1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32]
def s12_QM : List Nat := [1,64,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [480]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 1943578976563296968
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (858993459,7,[2,3,0,4],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (1347440720,5,[1,3,4],false) := mkSlice (w := 4) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (2694881440,4,[1,3,4],false) := mkSlice (w := 5) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (855638016,3,[0,2],false) := mkSlice (w := 24) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(858993459,7,[2,3,0,4],false),(4294901760,7,[0,1,2,3],false),(1347440720,5,[1,3,4],false),(2694881440,4,[1,3,4],false),(855638016,3,[0,2],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(2,1,2)]),(1,[(3,0,3)]),(0,[(0,0,1)]),(2,[(0,1,2)]),(0,[(0,0,3),(0,1,4)]),(0,[(0,0,3),(2,1,4)]),(2,[(1,1,2)]),(3,[]),(1,[(0,2,3)]),(2,[(3,1,2)]),(2,[(2,1,2)]),(0,[(0,0,3)]),(2,[(0,1,2),(1,1,2)]),(2,[(3,1,2),(1,0,3)]),(1,[(3,2,3),(0,2,3)]),(2,[(2,1,2),(1,0,3)]),(4,[]),(1,[(0,2,3),(3,2,3),(1,1,5)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,9,11,12,13,14,15,19,20,21,22,23,25,27,28],[0,1,2,4,5,8,10,16,17,18,24,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,33554432,134217728,268435456]
def s13_QM : List Nat := [1,2,4,16,32,256,1024,65536,131072,262144,16777216,67108864,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 21 21 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[19,2,21,22,8,11,23,24,10,25,13,18,1,9,12,14],[0,20,15,16,17,6,7,26,27,3,4,5]]
def s13_d_3 : List (List Nat) := [[w0,w149,w150,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w151,w150,w152,w2],[w153,w0,w1,w152,w2],[w153,w0,w1,w150,w2],[w154,w0,w151,w152,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 3 [27424]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 4 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w155,w0,w1,w150,w152,w2],[w0,w1,w150,w152,w2,w156],[w0,w1,w150,w2,w156],[w0,w157,w152,w2,w5],[w154,w155,w0,w1,w152,w2],[w155,w0,w151,w152,w2,w5],[w0,w151,w152,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (decHints s13_P 29 [10017727439627820546,49735341639327883,47436660747]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 7 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w158,w1,w2,w5,w24],[w0,w1,w150,w152,w2,w5],[w0,w1,w152,w2,w5,w156],[w154,w0,w1,w152,w2,w5],[w155,w0,w1,w152,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 7) (nx := s13_x_5) (decHints s13_P 87 [12330295998097149928,6931044374362897214,288336152073480992,16144906647664344619,4251491528279646320,15802203236172292155,19327568941285860,11143426]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 5 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w0,w1,w2,w5,w23,w24],[w159,w0,w1,w2,w5,w24],[w0,w1,w8,w2,w5,w24],[w160,w0,w1,w2,w5,w24],[w0,w1,w152,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 5) (nx := s13_x_6) (decHints s13_P 76 [1000084981875781146,3320823877587626990,1360225719890615016,1013556228205053950,1303194361795581413,71523094452756542,5404598905576758496,33094705931678]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 5 = s13_d_7.length := rfl
def s13_d_8 : List (List Nat) := [[w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 5) (nx := s13_x_7) (decHints s13_P 21 [1016427109705377201,423823365952151131]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def s14_T : Nat := 3377751260921868000
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (34952,3,[2,3],false) := mkSlice (w := 3) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(61680,3,[0,1,3],false),(65280,3,[0,1,2],false),(34952,3,[2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,64,128,512,1024,2048,8192]
def s14_QM : List Nat := [1,2,4,8,16,256,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,0,3,2]]
def s14_d_4 : List (List Nat) := [[w0,w1,w8,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 1 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 1) (nx := s14_x_4) (decHints s14_P 6 [857755617]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 7957419012188434030
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (240,3,[0,1],false) := mkSlice (w := 4) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(240,3,[0,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64]
def s15_QM : List Nat := [1,16,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 7 5 3 8 4681 32767 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [480]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 574780672900204538
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17476,3,[2,3],false) := mkSlice (w := 2) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(13107,4,[0,2,3],false),(3855,4,[0,3,1],false),(17476,3,[2,3],false)]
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
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s16_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 127 9 7 128 72624976668147841 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,1,0]]
def s16_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 11 [2166317345346033120]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 767875453316237992
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s17_B s12_B s12_L (by decide +kernel)
def s17_Z : List SliceD := [(43690,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,128,512,2048]
def s17_QM : List Nat := [1,2,4,16,64,256,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2016]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 211109453807616750
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,512]
def s18_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 13210494771850976
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (2863311530,6,[2,1,3,4],false) := mkSlice (w := 1) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
def s19_Z : List SliceD := [(16711935,6,[0,1,2,4],false),(2863311530,6,[2,1,3,4],false),(858993459,5,[0,2,3,4],false),(4042322160,4,[0,1,3,4],false),(1145324612,4,[2,3,4],false),(84215045,4,[1,3,4],false)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(2,0,1)]),(5,[]),(1,[(1,0,3)]),(3,[]),(4,[]),(0,[(1,2,3)]),(0,[(3,2,3)]),(1,[(3,0,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,6,7,9,10,11,13,14,15,17,18,19,21],[0,1,2,3,4,8,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152]
def s19_QM : List Nat := [1,2,4,8,16,256,4096,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 11 11 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[4,7,6,2,0,3,8,9,1,5,10,11,12,13]]
def s19_d_6 : List (List Nat) := [[w49,w1,w2,w5,w24],[w0,w1,w2,w5,w24,w65],[w62,w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 43 [657052619202666465,6981157792939913790,65036263394369566,237465760]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 3 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 3) (nx := s19_x_6) (decHints s19_P 24 [2179796142559792768,2180498799676625683]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 13599952493558414524
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (85,3,[1,2],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(85,3,[1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,128]
def s20_QM : List Nat := [1,2,64]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 7 5 3 8 4681 32767 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [480]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 12680078233500692472
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (17476,3,[2,3],false) := mkSlice (w := 2) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(13107,4,[0,2,3],false),(17476,3,[2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,8192,32768]
def s21_QM : List Nat := [1,2,4,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,3,4,5]]
def s21_d_3 : List (List Nat) := [[w0,w1,w8,w161],[w158,w1,w2,w5],[w162,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 3 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w0,w1,w8,w2,w5],[w0,w1,w2,w5,w161],[w160,w0,w1,w2,w5],[w18,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 3) (nx := s21_x_3) (decHints s21_P 14 [303469825102337]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 4 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 4) (nx := s21_x_4) (decHints s21_P 14 [4836867176092537312,5]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 13744632839234567870
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (85,3,[1,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(85,3,[1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,32,128]
def s22_QM : List Nat := [1,64]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 3 6 2 4 1365 4095 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [480]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 278664479026054110
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (255,4,[1,0,2],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(21845,4,[1,2,3],false),(13107,4,[0,3,2],false),(255,4,[1,0,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,64,128,256,512]
def s23_QM : List Nat := [1,32,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[1,2,0]]
def s23_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 10 [135528010336838624]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 863578405709024252
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (8738,3,[2,3],false) := mkSlice (w := 1) s24_B s1_B s1_L (by decide +kernel)
def s24_Z : List SliceD := [(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(8738,3,[2,3],false)]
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
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,128,256,512,2048]
def s24_QM : List Nat := [1,2,1024,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 127 9 7 128 72624976668147841 9223372036854775807 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[2,1,0]]
def s24_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 12 [1288062551259490272,30]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 287671815721845758
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s25_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2272]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 17976920629042666
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (65535,6,[1,2,0,3],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (252645135,6,[1,0,4,3],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (5570645,4,[4,1,2],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (50529027,4,[0,4,3],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
def s26_Z : List SliceD := [(65535,6,[1,2,0,3],false),(4042322160,6,[0,1,3,4],false),(252645135,6,[1,0,4,3],false),(3435973836,5,[0,2,3,4],false),(5570645,4,[4,1,2],false),(50529027,4,[0,4,3],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(5,[]),(1,[]),(4,[]),(0,[]),(2,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,5,6,7,8,10,11,12,14,15,16,17,18,19,20,21],[0,2,4,9,13,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,32,64,128,256,1024,2048,4096,16384,32768,65536,131072,262144,524288,1048576,2097152]
def s26_QM : List Nat := [1,4,16,512,8192,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 6 6 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[3,5,4,0,1,2]]
def s26_d_7 : List (List Nat) := [[w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 27 [16225944853166703408,4472607822508655953,482]) s26_cfg (LevelN_nil true s26_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 12442509728149187756
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,128]
def s27_QM : List Nat := [1,2,16,64]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 15 4 4 16 4369 65535 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 3 := lowSearch s27_B s27_l_2 (by decide +kernel)

def s28_T : Nat := 2017080461313842174
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (1285,3,[1,3],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
def s28_Z : List SliceD := [(13107,5,[0,2,3],false),(65280,3,[2,1,0],true),(1285,3,[1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[(1,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[]),(2,[]),(0,[(3,0,2)]),(0,[(3,0,2),(1,1,3)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11,12],[0,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,16,32,64,128,256,512,2048,4096]
def s28_QM : List Nat := [1,1024,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 8 8 31 11 5 32 1162219258676257 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[5,0,8,9,6,4,10,11,12,13,1,14,7,3,2]]
def s28_d_2 : List (List Nat) := [[w163,w25,w164],[w101,w25,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_2 : 2 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w159,w25,w164,w5],[w25,w164,w5],[w159,w163,w25,w2],[w101,w159,w25,w2],[w0,w163,w2,w165],[w0,w25,w166,w5],[w0,w25,w167,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 2) (nx := s28_x_2) (decHints s28_P 7 [50462770]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_3 : 7 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w159,w25,w2,w5],[w0,w163,w25,w2,w5],[w0,w25,w2,w5,w165],[w101,w0,w25,w2,w5],[w168,w0,w25,w2,w5],[w159,w0,w1,w164,w5],[w0,w1,w164,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 7) (nx := s28_x_3) (decHints s28_P 33 [9673978797506101845,1946118039024501892,111027]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_4 : 7 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w0,w25,w2,w5],[w0,w1,w2,w5,w23],[w159,w0,w1,w2,w5],[w0,w1,w2,w5,w161],[w18,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 7) (nx := s28_x_4) (decHints s28_P 62 [16179009166894826752,136252984184672278,76002926381763337,16144859378835405726,1165072473911321265,0]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 5 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 5) (nx := s28_x_5) (decHints s28_P 17 [5643116104718897744,32880]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 183146373435796136
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(2863311530,7,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,5,7,9,11,13,15,17,19,23,25],[0,1,2,4,6,8,10,12,14,16,18,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,32,128,512,2048,8192,32768,131072,524288,8388608,33554432]
def s29_QM : List Nat := [1,2,4,16,64,256,1024,4096,16384,65536,262144,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_7 : List (List Nat) := [[w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [135136]) s29_cfg (LevelN_nil true s29_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 12176885156383882376
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s30_B s21_B s21_L (by decide +kernel)
def s30_Z : List SliceD := [(4042322160,6,[0,1,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,7,10,11,12,13,14,15,18,19,20,21,22,23,27,29,31],[0,1,2,4,5,6,8,9,16,17,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,128,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,134217728,536870912,2147483648]
def s30_QM : List Nat := [1,2,4,16,32,64,256,512,65536,131072,16777216,33554432,67108864,268435456,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := [[w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [102368]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 182961526633267850
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,128,512]
def s31_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 4095 4 12 4096 68736258049 281474976710655 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 12163282290579646668
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s32_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := []
def s32_d_3 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 13195161738600686
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (2863311530,4,[4,3,1,2],true) := mkSlice (w := 1) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s33_B s18_B s18_L (by decide +kernel)
def s33_Z : List SliceD := [(1431655765,4,[1,2,3,4],false),(2863311530,4,[4,3,1,2],true),(4042322160,4,[0,1,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,6,7,13,14,15,17,18,19,21],[0,4,8,9,10,11,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,32,64,128,8192,16384,32768,131072,262144,524288,2097152]
def s33_QM : List Nat := [1,16,256,512,1024,2048,4096,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 3 3 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,1,2]]
def s33_d_5 : List (List Nat) := [[w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 4 [8720]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 12948046500200494
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,32]
def s34_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 4095 4 12 4096 68736258049 281474976710655 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_3 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 12172289627275438316
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := []
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := fun _ h => by cases h
def s35_C : List (Nat × List (Nat × Nat × Nat)) := []
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s35_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := []
def s35_d_3 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 3035725835192570
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s36_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (858993459,4,[0,2,4,3],false) := mkSlice (w := 0) s36_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (2863311530,4,[4,3,2,1],true) := mkSlice (w := 1) s36_B s35_B s35_L (by decide +kernel)
def s36_Z : List SliceD := [(3435973836,4,[0,2,3,4],false),(858993459,4,[0,2,4,3],false),(2863311530,4,[4,3,2,1],true)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,4,5,6,7,11,14,15,17,19],[0,2,8,9,10,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,8,16,32,64,128,2048,16384,32768,131072,524288]
def s36_QM : List Nat := [1,4,256,512,1024,4096,8192,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[1,0,3,2]]
def s36_d_4 : List (List Nat) := [[w3,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_n_4 : 1 = s36_d_4.length := rfl
def s36_d_5 : List (List Nat) := [[w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 1) (nx := s36_x_4) (decHints s36_P 6 [208929]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T : Nat := 3073753647438899880
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s37_B s11_B s11_L (by decide +kernel)
def s37_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,5,7,9,11,13],[0,1,2,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [8,32,128,512,2048,8192]
def s37_QM : List Nat := [1,2,4,16,64,256,1024,4096,16384,32768]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [53216]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T : Nat := 2304189318492200954
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s38_B s11_B s11_L (by decide +kernel)
def s38_Z : List SliceD := [(13107,5,[0,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096]
def s38_QM : List Nat := [1,4,8192,16384,32768]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [53216]) s38_cfg (LevelN_nil true s38_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 6 := lowSearch s38_B s38_l_5 (by decide +kernel)

def s39_T : Nat := 16918030148870662856
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
def s39_Z : List SliceD := []
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := fun _ h => by cases h
def s39_C : List (Nat × List (Nat × Nat × Nat)) := []
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s39_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := []
def s39_d_3 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def stop_T : Nat := 6158169147625717248
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9),(4,8,24),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,9,[3,5,2,1,0],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,9,[5,2,3,0,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,8,[3,5,0,2,1],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[2,4,3,1,0],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,8,[3,4,1,0,2],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914691236517205,7,[4,3,5,1,2],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (17361641481138401520,6,[5,3,4,1,0],false) := mkSlice (w := 4) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395258967641292,6,[3,4,5,2,0],false) := mkSlice (w := 2) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (217020518514230019,7,[0,3,4,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689292520605548544,7,[5,2,3,0],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4278255360,7,[4,1,0,2],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (858993459,6,[3,0,2,4],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (18374966855136706560,6,[2,4,1,0],false) := mkSlice (w := 40) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (280375465148160,6,[0,5,2,1],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (16557098929935,6,[3,5,0,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1085086035472220160,6,[3,1,5,0],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (71777214277877760,6,[4,2,0,1],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (6148914689804861440,6,[4,3,1,2],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3674993371882992384,6,[2,5,0,4],false) := mkSlice (w := 8) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (17361376567555522560,4,[5,3,1,0],false) := mkSlice (w := 20) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4042322160,4,[3,4,1,0],false) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (361700864190383365,4,[1,3,4,5],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (14699973487531969536,4,[0,2,5,4],true) := mkSlice (w := 10) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1229782938247303441,4,[2,3,4,5],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (64424509455,4,[5,0,1],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (6124988951712235520,4,[4,1,2],false) := mkSlice (w := 40) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (21845,4,[3,1,2],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (17294086451893370880,3,[0,1,4],true) := mkSlice (w := 44) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (11038065953290,3,[3,5,1],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (868068828377776128,3,[3,5,0],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (2314885530818453536,3,[5,3,4],false) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (365072220160,3,[1,2],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (216176080648667136,3,[0,4],false) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (4222124650659840,3,[0,1],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (217017207043915776,3,[0,3],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (144678138062962688,3,[3,5],false) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (16492674416640,3,[0,1],false) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,9,[3,5,2,1,0],false),(3689348814741910323,9,[5,2,3,0,4],false),(281470681808895,8,[3,5,0,2,1],false),(18446744069414584320,8,[2,4,3,1,0],false),(4294967295,8,[3,4,1,0,2],false),(6148914691236517205,7,[4,3,5,1,2],false),(17361641481138401520,6,[5,3,4,1,0],false),(14757395258967641292,6,[3,4,5,2,0],false),(217020518514230019,7,[0,3,4,5],false),(3689292520605548544,7,[5,2,3,0],false),(4278255360,7,[4,1,0,2],false),(858993459,6,[3,0,2,4],false),(18374966855136706560,6,[2,4,1,0],false),(280375465148160,6,[0,5,2,1],false),(16557098929935,6,[3,5,0,1],false),(1085086035472220160,6,[3,1,5,0],false),(71777214277877760,6,[4,2,0,1],false),(6148914689804861440,6,[4,3,1,2],false),(3674993371882992384,6,[2,5,0,4],false),(17361376567555522560,4,[5,3,1,0],false),(4042322160,4,[3,4,1,0],false),(361700864190383365,4,[1,3,4,5],false),(14699973487531969536,4,[0,2,5,4],true),(1229782938247303441,4,[2,3,4,5],false),(64424509455,4,[5,0,1],false),(6124988951712235520,4,[4,1,2],false),(21845,4,[3,1,2],false),(17294086451893370880,3,[0,1,4],true),(11038065953290,3,[3,5,1],false),(868068828377776128,3,[3,5,0],false),(2314885530818453536,3,[5,3,4],false),(365072220160,3,[1,2],false),(216176080648667136,3,[0,4],false),(4222124650659840,3,[0,1],false),(217017207043915776,3,[0,3],false),(144678138062962688,3,[3,5],false),(16492674416640,3,[0,1],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[(3,2,4)]),(0,[(1,0,4)]),(0,[]),(0,[(2,0,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,0,1)]),(1,[(0,2,3)]),(0,[(0,0,4)]),(1,[(2,2,3)]),(0,[(3,0,4)]),(1,[(3,0,3)]),(8,[(0,0,3)]),(0,[(0,1,4)]),(1,[(1,0,3)]),(0,[(3,1,4)]),(3,[]),(0,[(2,0,2)]),(1,[(0,2,4)]),(12,[]),(0,[(1,3,4),(0,0,1)]),(0,[(1,0,1)]),(1,[(3,0,2)]),(0,[(3,0,1),(1,3,4)]),(10,[(3,1,2)]),(0,[(1,2,4)]),(18,[]),(9,[]),(31,[]),(0,[(1,2,4),(0,1,5)]),(0,[(3,2,4),(1,0,3)]),(1,[(0,2,3),(2,4,5)]),(13,[]),(2,[]),(0,[(2,0,4),(1,3,5)]),(10,[(2,2,3)]),(0,[(2,0,4),(1,2,5)]),(1,[(2,2,3),(1,0,5)]),(0,[(2,0,4),(1,1,5)]),(0,[(2,0,4),(2,1,5)]),(1,[(3,3,4),(2,2,5)]),(0,[(2,1,3)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(10,[(2,0,2)]),(0,[(2,0,1)]),(9,[(0,0,3)]),(0,[(1,1,4),(3,3,5)]),(0,[(1,1,4),(3,2,5)]),(0,[(2,0,3),(2,4,5)]),(10,[(2,1,3)]),(0,[(2,0,2),(2,4,5)]),(0,[(2,0,2),(1,3,5)]),(0,[(1,1,2),(3,4,5)]),(0,[(1,0,3)]),(10,[(1,0,3)]),(0,[(0,0,1),(2,4,5)]),(0,[(0,0,1),(1,3,5)]),(0,[(0,0,1),(1,2,5)]),(0,[(1,0,1),(3,4,5)]),(0,[(1,0,1),(3,3,5)]),(0,[(1,0,1),(3,2,5)]),(8,[]),(17,[(3,2,3)]),(22,[]),(20,[]),(0,[(2,0,2),(1,2,4)]),(8,[(0,0,1)]),(2,[(1,2,4)]),(5,[(1,3,4)]),(10,[(1,1,2),(3,3,4)]),(32,[]),(23,[]),(28,[]),(0,[(1,3,4),(3,0,5)]),(1,[(0,2,4),(2,3,5)]),(10,[(1,1,2),(3,0,4)]),(14,[]),(0,[(1,0,2)]),(0,[(1,3,4),(0,0,1),(2,5,6)]),(24,[]),(8,[(0,1,2)]),(25,[]),(0,[(3,0,4),(1,3,5)]),(15,[]),(0,[(2,1,3),(1,2,4)]),(0,[(1,2,4),(1,1,2)]),(10,[(1,2,3),(3,1,4)]),(27,[]),(26,[]),(0,[(1,2,4),(1,0,3)]),(0,[(1,2,4),(3,0,5)]),(11,[]),(35,[]),(10,[(3,2,3)]),(16,[]),(0,[(0,0,4),(1,3,5)]),(10,[]),(36,[]),(30,[]),(0,[(3,1,4),(1,3,5)]),(0,[(1,1,2),(0,4,5)]),(0,[(1,1,2),(3,3,5)]),(10,[(1,1,3)]),(10,[(3,1,3)]),(4,[(3,1,4)]),(19,[]),(9,[(0,0,3),(1,1,4)]),(10,[(1,1,3),(1,0,1)]),(33,[]),(1,[(0,2,4),(0,3,5)]),(0,[(1,0,3),(0,4,5)]),(0,[(1,0,3),(3,4,5)]),(0,[(1,0,3),(3,2,5)]),(10,[(1,0,1)]),(0,[(1,0,3),(1,0,1)]),(2,[(2,0,1)]),(0,[(2,0,1),(1,0,3)]),(0,[(1,0,3),(1,4,5)]),(0,[(1,0,3),(2,4,5)]),(2,[(3,2,4)]),(0,[(1,0,3),(1,2,5)]),(0,[(0,0,1)]),(0,[(0,1,4),(1,2,5)]),(10,[(1,1,2),(0,3,4)]),(10,[(1,1,2),(1,3,4)]),(21,[]),(0,[(1,0,1),(0,4,5)]),(34,[]),(10,[(1,1,2)]),(17,[]),(7,[(2,0,2)]),(0,[(3,0,4),(1,2,5)]),(0,[(1,2,4),(1,1,2),(0,4,6)]),(10,[(1,2,3)]),(0,[(1,2,4),(1,0,3),(0,4,6)]),(0,[(1,2,4),(1,0,3),(3,2,6)]),(0,[(1,0,3),(1,2,4),(0,5,6)]),(14,[(2,2,3)]),(14,[(0,2,3)]),(29,[]),(10,[(3,1,3),(1,2,4)]),(6,[]),(0,[(1,0,3),(0,4,5),(1,2,6)]),(0,[(1,0,3),(3,2,5),(0,4,5)]),(0,[(1,0,3),(3,4,5),(1,0,1)]),(0,[(2,0,1),(1,0,3),(3,4,6)]),(0,[(1,0,3),(1,4,5),(1,0,1)]),(0,[(2,0,1),(1,0,3),(1,4,6)]),(0,[(1,0,3),(2,4,5),(1,2,6)]),(10,[(1,0,1),(3,2,4)]),(10,[(1,0,1),(1,3,4)]),(0,[(1,0,3),(3,2,4),(0,5,6)]),(10,[(1,0,1),(3,3,4)]),(0,[(1,2,4),(1,0,3),(3,2,6),(0,4,6)]),(7,[]),(0,[(1,0,3),(3,4,5),(1,2,6)]),(0,[(1,0,3),(1,0,1),(3,4,5),(1,2,7)]),(0,[(2,0,1),(1,0,3),(3,4,6),(1,2,7)]),(10,[(1,0,1),(3,3,4),(1,2,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,10,11,12,13,24,25,26,27,28,30,33,34,36,37,41,42,44,45,49,50,52,53,54,56,58,60,62],[0,1,2,3,4,5,6,7,8,14,15,16,17,18,19,20,21,22,23,29,31,32,35,38,39,40,43,46,47,48,51,55,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,1024,2048,4096,8192,16777216,33554432,67108864,134217728,268435456,1073741824,8589934592,17179869184,68719476736,137438953472,2199023255552,4398046511104,17592186044416,35184372088832,562949953421312,1125899906842624,4503599627370496,9007199254740992,18014398509481984,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,536870912,2147483648,4294967296,34359738368,274877906944,549755813888,1099511627776,8796093022208,70368744177664,140737488355328,281474976710656,2251799813685248,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 161 161 68719476735 28 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[94,29,72,131,98,110,78,63,96,99,143,129,135,28,27,93],[90,156,33,34,130,13,89,83,17,68,85,81,69,127,73,65],[20,100,82,74,141,104,105,64,8,95,26,0,126,88,66,47],[10,124,3,71,36,1,140,115,12,132,161,70,133,169,117,15],[173,163,171,142,183,162,164,165,108,193,97,45,139,166,168,172],[112,175,176,192,121,4,14,167,177,178,181,154,186,190,194,195],[197,205,23,25,16,170,174,179,182,196,198,91,212,215,216,217],[230,231,232,235,113,114,419,424,453,455,9,18,44,180,187,188],[191,199,213,214,218,219,221,222,223,236,256,267,337,364,6,46],[22,128,138,151,152,184,185,200,201,206,220,229,241,242,253,258],[261,269,277,278,329,345,38,123,55,119,189,202,203,204,207,211],[224,225,226,227,31,228,233,234,102,237,238,244,248,249,250,251],[252,255,257,260,262,266,273,276,279,285,290,296,301,336,350,368],[375,383,415,426,429,434,435,442,446,498,11,2,5,43,61,62],[146,147,67,87,209,210,239,240,122,243,245,118,254,259,263,264],[265,268,270,272,274,275,284,291,292,293,295,299,300,304,305,306],[307,311,312,313,314,315,318,320,330,332,333]]
def stop_d_6 : List (List Nat) := [[w169,w170,w1,w105,w5,w24,w171],[w169,w170,w105,w5,w172,w24,w171],[w169,w173,w105,w5,w172,w24,w171],[w173,w2,w105,w172,w24,w171,w174],[w175,w173,w2,w105,w172,w24,w171],[w169,w0,w176,w105,w5,w24,w171],[w177,w169,w0,w105,w5,w24,w171],[w169,w0,w105,w172,w24,w171,w174],[w175,w169,w0,w105,w172,w24,w171],[w0,w2,w176,w172,w24,w171,w174],[w175,w0,w2,w176,w172,w24,w171],[w178,w0,w2,w172,w24,w171,w174],[w175,w178,w0,w2,w172,w24,w171],[w169,w0,w179,w5,w172,w24,w171],[w180,w0,w2,w172,w24,w171,w174],[w175,w180,w0,w2,w172,w24,w171],[w169,w0,w181,w5,w172,w24,w171],[w0,w2,w181,w172,w24,w171,w174],[w175,w0,w2,w181,w172,w24,w171],[w182,w0,w2,w172,w24,w171,w174],[w175,w182,w0,w2,w172,w24,w171],[w0,w183,w2,w172,w24,w171,w174],[w175,w0,w183,w2,w172,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 64 [7357633705331461617,1292849464944446540,12759297071368444177,1004321775201620261,2387463115835056617,6174805215970440626,21]) stop_cfg (LevelN_nil true stop_T 5) rfl rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 23 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w184,w0,w25,w2,w185,w5,w24,w171],[w0,w1,w186,w105,w5,w24,w171],[w0,w1,w2,w187,w5,w188,w171],[w100,w0,w1,w2,w5,w188,w171],[w80,w1,w25,w189,w5,w24,w171],[w190,w0,w25,w189,w5,w24,w171],[w0,w1,w191,w189,w5,w24,w171],[w0,w1,w2,w192,w193,w5,w24],[w194,w0,w1,w2,w193,w5,w24],[w195,w0,w1,w2,w5,w24,w171],[w196,w1,w2,w187,w5,w24,w171],[w0,w1,w2,w197,w5,w24,w171],[w0,w1,w2,w187,w5,w198,w171],[w0,w1,w2,w199,w5,w24,w171],[w100,w0,w2,w5,w172,w24,w171],[w100,w196,w1,w2,w5,w24,w171],[w100,w200,w0,w2,w5,w24,w171],[w100,w0,w1,w2,w5,w198,w171],[w100,w0,w201,w2,w5,w24,w171],[w202,w0,w1,w163,w2,w24,w171],[w202,w0,w1,w2,w24,w171],[w203,w0,w1,w2,w5,w24],[w204,w205,w1,w25,w2,w5,w24],[w204,w0,w1,w206,w25,w2,w5,w24],[w204,w0,w1,w206,w2,w5,w24],[w0,w25,w2,w172,w24,w171,w174],[w175,w0,w25,w2,w172,w24,w171],[w0,w2,w136,w5,w172,w24,w171],[w207,w0,w1,w2,w5,w24,w171],[w184,w0,w1,w208,w5,w24,w171],[w184,w0,w1,w2,w5,w188,w171],[w126,w1,w209,w105,w5,w24,w171],[w80,w1,w189,w105,w5,w24,w171],[w80,w1,w209,w105,w5,w24,w171],[w210,w1,w105,w5,w24,w171],[w80,w1,w211,w105,w5,w24,w212],[w184,w0,w1,w189,w5,w24,w171],[w204,w184,w0,w1,w105,w5,w24,w212],[w184,w0,w1,w105,w213,w5,w24,w171],[w184,w200,w0,w2,w105,w5,w24,w171],[w184,w0,w1,w2,w105,w5,w198,w171],[w184,w0,w1,w214,w5,w24,w171],[w184,w196,w1,w2,w5,w24,w171],[w215,w184,w0,w1,w5,w24,w171],[w184,w0,w1,w2,w5,w198,w171],[w184,w0,w1,w5,w24,w216,w171],[w204,w205,w1,w2,w105,w5,w24],[w217,w0,w1,w2,w218,w24,w171],[w217,w0,w1,w2,w24,w171],[w219,w0,w1,w2,w5,w24],[w170,w1,w2,w105,w5,w172,w24,w171],[w169,w0,w1,w105,w5,w172,w24,w171],[w0,w1,w2,w176,w5,w172,w24,w171],[w0,w1,w2,w176,w5,w24,w171],[w170,w2,w105,w5,w172,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 23) (nx := stop_x_6) (decHints stop_P 489 [2171553894064062945,16772790100127133324,12348316886635650592,1216004965919809550,3188104423251566849,8133428824391822956,16163092567557149165,3305848538826795966,13693416631436107822,814794251956699412,5498369410456231198,16272033996319482382,3354142388324065457,2378461383906615876,16145786263467059650,7713271012896336320,16412490009698230891,16337773068061204001,9090736595756444598,18302877376570937019,3449790969090859267,16223339263742306738,1432726590044839457,2164909884572950860,15483760677575401051,9082438912213848302,4473175871087501601,1720478501943983772,14708195505065430014,2166778849747264062,5625523829200666316,207515273473822379,137016642457690382,1005684803523776814,1005113254741085800,1039238603925950056,16345505622262677985,16346554682749754881,2458567273510739968,6776595967492874752,14258592007133601324,10114534243307930604,19191498186558348,16213237981215860449,16983689784391880194,9803763228455140866,13165727946984067024,1186119063586932678,1246618302409477072,16240509121636081243,7740299891194264529,38295925059751409]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w173,w2,w105,w5,w172,w24,w171],[w169,w0,w105,w5,w172,w24,w171],[w0,w2,w176,w105,w5,w172,w24,w171],[w0,w2,w176,w5,w172,w24,w171],[w177,w0,w2,w105,w5,w172,w24,w171],[w178,w0,w2,w5,w172,w24,w171],[w0,w2,w105,w172,w24,w171,w174],[w175,w0,w2,w105,w172,w24,w171],[w220,w200,w0,w2,w105,w5,w24,w171],[w221,w0,w201,w105,w5,w24,w171],[w222,w0,w201,w2,w105,w5,w24,w171],[w223,w0,w1,w2,w5,w24,w171],[w0,w2,w224,w5,w172,w24,w171],[w3,w173,w2,w5,w172,w24,w171],[w0,w146,w1,w208,w5,w24,w171],[w0,w1,w225,w189,w5,w24,w171],[w0,w225,w2,w209,w5,w24,w171],[w0,w226,w1,w189,w5,w24,w171],[w227,w0,w1,w2,w5,w24,w171],[w0,w146,w1,w189,w5,w24,w171],[w228,w1,w189,w5,w24,w171],[w0,w1,w229,w189,w5,w24,w171],[w0,w1,w189,w230,w5,w24,w171],[w0,w1,w231,w189,w5,w24,w171],[w232,w0,w1,w2,w5,w24,w171],[w196,w1,w2,w233,w5,w24,w171],[w196,w146,w1,w2,w5,w24,w171],[w0,w234,w1,w2,w5,w24,w171],[w200,w0,w146,w2,w5,w24,w171],[w215,w0,w146,w1,w5,w24,w171],[w0,w235,w1,w2,w5,w24,w171],[w196,w235,w1,w2,w5,w24,w171],[w0,w1,w2,w179,w5,w172,w24,w171],[w169,w170,w0,w1,w2,w5,w24,w171],[w173,w0,w1,w2,w172,w24,w171,w174],[w175,w173,w0,w1,w2,w172,w24,w171],[w0,w2,w179,w5,w172,w24,w171],[w169,w170,w0,w2,w5,w172,w24,w171],[w180,w0,w2,w5,w172,w24,w171],[w0,w2,w172,w236,w24,w171,w174],[w175,w0,w2,w172,w236,w24,w171],[w0,w2,w237,w5,w172,w24,w171],[w0,w237,w5,w172,w24,w171],[w0,w2,w181,w5,w172,w24,w171],[w169,w173,w0,w2,w5,w172,w24,w171],[w173,w0,w2,w172,w24,w171,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 23) (nx := stop_x_6) (decHints stop_P 631 [1081195988851451360,18090678687967023110,7740299748897230016,1089403370939089377,2445708138405847290,3601051074049089387,2241626925971563023,1684272653505860082,2409071164925206815,1563284941397888514,1186130977980872113,13974985209841934081,81643140330626816,6562027232993263037,2369184521431151072,2257395854915727630,5497948400631488083,7931372970992079903,2021853320577947058,15496638180598323486,1018198696527986398,13321843278461607611,1864646449056328635,30987401150128190,16144861368176107026,4508912527985352208,16628382182282271202,16797876089791749650,16261177105829273089,567786072068844213,5902726977265723790,9291735418626915845,647986088542866238,2174216146778984938,16983162023117386721,16536684216678227473,2098126909174849583,16285577380934312478,648054226241970355,12961924869366264290,11409835244174333920,80512840886083680,16140057352548245521,12631555009166578064,15772005012920745493,66379586031432443,1005676135927640545,3392652651786166537,1432172229324399963,78163183539231778,2261354474168556558,4473412862283991495,12774757148394833090,12818529727091893445,2386575668457378277,17209820838906293741,11289980993540132370,7569971616508338588,7569971616508403998,16243250314638319902,1006150854452111819,16149367195318608233,1306282545853288952,1166108007436654177,76570866734986673,14179037134536511504,16550515403747368740,5481356787403664913,13091716202418075361,19989]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w175,w173,w0,w2,w172,w24,w171],[w182,w0,w2,w5,w172,w24,w171],[w0,w2,w172,w238,w24,w171,w174],[w175,w0,w2,w172,w238,w24,w171],[w239,w169,w0,w2,w5,w172,w24,w171],[w0,w183,w2,w5,w172,w24,w171],[w178,w169,w0,w2,w5,w172,w24,w171],[w169,w0,w2,w172,w24,w171,w174],[w175,w169,w0,w2,w172,w24,w171],[w240,w196,w1,w2,w5,w24,w171],[w241,w196,w1,w2,w5,w24,w171],[w200,w0,w2,w242,w5,w24,w171],[w200,w0,w243,w2,w5,w24,w171],[w215,w0,w1,w244,w5,w24,w171],[w215,w245,w0,w1,w5,w24,w171],[w246,w0,w201,w2,w5,w24,w171],[w0,w247,w201,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 23) (nx := stop_x_6) (decHints stop_P 242 [1319831970399572961,15067935075098603326,2471920594542603806,1225015245358065169,5692667636982276187,2662969614692774386,6797274668863152021,16509798154444557900,15125725414240882703,7949153435195207006,11028745707511132912,16071673544913460737,384470363198587040,10447558450363849488,702673407815294108,16522664782232482188,5989609735172591140,17480129643797294997,16055703177183028482,17120813456508407390,14186537750695678437,16191815111337190115,16984167913573442245,14874266960586072242,12817981556687679714,18311641448042969056,6163204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 118 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[w184,w0,w25,w2,w5,w24,w171],[w100,w0,w1,w105,w5,w24,w171],[w0,w1,w163,w2,w105,w5,w24,w171],[w18,w0,w1,w25,w105,w5,w24,w171],[w0,w1,w25,w2,w218,w5,w24,w171],[w0,w1,w25,w2,w105,w185,w5,w24,w171],[w204,w0,w1,w25,w2,w105,w5,w24,w171],[w0,w1,w25,w2,w9,w5,w24,w171],[w16,w0,w1,w2,w187,w5,w24,w171],[w100,w16,w0,w1,w2,w5,w24,w171],[w248,w0,w25,w2,w5,w24,w171],[w0,w1,w163,w2,w23,w24,w171],[w0,w1,w25,w2,w208,w5,w24,w171],[w0,w1,w25,w208,w5,w24,w171],[w0,w1,w25,w2,w5,w188,w171],[w135,w0,w1,w2,w187,w5,w24,w171],[w135,w100,w0,w1,w2,w5,w24,w171],[w0,w249,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w5,w24,w250]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 360 [14757448470142926823,12280756439012597836,16217741542363922400,17780580631859162800,13699070792487038112,4477403420044574224,3148857411445328609,144715297197269278,16337692489127431696,16167606132644319665,3665967565476129696,16144878974319911230,4468646306602028580,4917370184664145935,9080349964848075008,3314905310429053473,16158108681014143548,215674711902839747,1179908124124942304,11532029935419920894,16293465873436247010,3325876499204152840,11802248169594556387,1220494122286988066,16040432096415260251,2048610133108204515,12829364482191122990,12891775938964080099,1011801257590979817,424007899453385474,3316586958062477886,17305046446711753378,13970744408354185904,14630504157891396323,3476744269401677886,16397045363753607262,98688516]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w251,w1,w25,w2,w5,w24],[w0,w225,w25,w2,w5,w24,w171],[w252,w0,w1,w25,w2,w5,w24,w171],[w80,w253,w1,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w189,w5,w24,w171],[w0,w1,w25,w189,w5,w24,w171],[w253,w0,w1,w2,w187,w5,w24,w171],[w100,w253,w0,w1,w2,w5,w24,w171],[w254,w0,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w255,w5,w24,w171],[w0,w1,w25,w2,w256,w5,w24,w171],[w0,w1,w25,w2,w257,w5,w24,w171],[w258,w0,w1,w2,w187,w5,w24,w171],[w258,w100,w0,w1,w2,w5,w24,w171],[w258,w204,w0,w1,w25,w2,w5,w24],[w100,w0,w1,w187,w5,w24,w171],[w0,w1,w163,w2,w187,w5,w24,w171],[w101,w0,w1,w2,w187,w5,w24,w171],[w0,w1,w259,w2,w187,w5,w24,w171],[w260,w0,w1,w2,w187,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 432 [16142025087636079585,4479710529726296143,215616119465086944,1018145576368081633,1288062559849420512,1218983326951735390,16257444963435809614,16154037539863334401,13402888458817942222,16839486903773177578,3335819186505723399,1111890697996094259,14547948543303962172,16841967974027674102,9122918846876938517,2161976315037290497,3322827634440289597,2102620403931404000,12745698287156387870,2201416405612372970,12267028296572850656,16180744539846791392,18303998915119276993,16180903359968837910,16216937695381827094,3026457355306102285,16324998129615233054,16325004262413323781,16221440159942118932,2801324867652234790,2171826208561310384,4371344736169247456,16343003267694914142,2182941948334432433,2167887362092044770,10367320131503000039,13836397414323326496,16145686807423353316,2172107546513395754,1017866155679040224,4912866312992075293,3076004587780256512,16306165221799419950,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w1,w25,w2,w192,w5,w24,w171],[w0,w1,w25,w2,w193,w5,w24],[w194,w0,w1,w25,w2,w5,w24],[w0,w1,w25,w2,w187,w185,w5,w24,w171],[w175,w0,w1,w25,w2,w187,w5,w24,w171],[w184,w0,w2,w187,w5,w24,w171],[w0,w1,w2,w192,w187,w5,w24,w171],[w261,w0,w1,w2,w187,w5,w24,w171],[w0,w1,w2,w193,w187,w5,w24,w171],[w0,w1,w2,w193,w187,w5,w24],[w194,w0,w1,w2,w187,w5,w24,w171],[w194,w0,w1,w2,w187,w5,w24],[w0,w1,w2,w187,w262,w5,w24,w171],[w263,w0,w1,w2,w187,w5,w24,w171],[w0,w1,w2,w187,w185,w5,w24,w171],[w0,w1,w2,w187,w5,w24,w171,w174],[w175,w0,w1,w2,w187,w5,w24,w171],[w204,w0,w1,w2,w187,w5,w24,w171],[w0,w1,w2,w187,w5,w264,w24,w171],[w265,w0,w1,w2,w187,w5,w24,w171],[w266,w0,w1,w25,w2,w5,w24,w171],[w100,w0,w1,w163,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 475 [1030266734515355616,12848734819221286416,1144933118889561321,2328325952382631425,12691724439124685565,3225310707751846436,13487997252506268347,16984164971026833438,13488839108928125699,351911894951264526,18303440618849952366,2214414231696105998,13826154335227205088,3598904065908547826,3323904810882711776,2454218667913666528,4620973456213729294,10367319469826376418,17924854358986897600,16160041435935837346,16145686431163015184,801642734357627424,1011799349854608651,5629515086326268386,6783620469340836320,16302253434373746187,6130773292905458609,15483939071459593915,5476942463616683809,2170803995069521982,12817840599856782890,144645958980991931,815416174276905739,44508295117807646,3151313440449090018,16190970426907880370,16285190113099517477,4404002290728573873,16303289815069014818,814620597455404552,13033930659125911614,2657241888026658272,3367481940645175326,14330652213613831904,16252938967440959459,148056938304433850,1054898049590074190,37885298400]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w101,w100,w0,w1,w2,w5,w24,w171],[w100,w0,w1,w259,w2,w5,w24,w171],[w260,w100,w0,w1,w2,w5,w24,w171],[w100,w0,w1,w25,w2,w185,w5,w24,w171],[w100,w0,w1,w25,w2,w5,w24,w171,w174],[w175,w100,w0,w1,w25,w2,w5,w24,w171],[w204,w100,w0,w1,w25,w2,w5,w24,w171],[w100,w0,w1,w2,w262,w5,w24,w171],[w263,w100,w0,w1,w2,w5,w24,w171],[w100,w0,w1,w2,w185,w5,w24,w171],[w100,w0,w1,w2,w5,w24,w171,w174],[w175,w100,w0,w1,w2,w5,w24,w171],[w204,w100,w0,w1,w2,w5,w24,w171],[w100,w0,w1,w2,w5,w264,w24,w171],[w265,w100,w0,w1,w2,w5,w24,w171],[w0,w1,w25,w2,w267,w5,w24,w171],[w0,w1,w163,w2,w165,w24,w171],[w0,w1,w2,w267,w5,w24,w171],[w0,w1,w25,w2,w5,w268,w171],[w0,w1,w25,w2,w166,w5,w24,w171],[w101,w168,w0,w1,w2,w24,w171],[w0,w1,w25,w2,w5,w24,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 507 [11684273304325070477,5621093680743083530,14989072674900017634,3449813450813735400,16154004004872115152,65534054617372884,3233635251195093614,153419439624031006,1241890352020046523,4334948582956204992,4340344211953680418,13835638606744665088,1792472048434498339,2162327115281473025,7059615479614210133,15143567214972028384,16158507591622723800,13514775716010437154,796611430553018446,16777001603482116622,154180921180902676,6147057035382409698,2323340818152286417,155126950615919536,135901775583764994,17343559948433072610,11664886251669818337,13465965068138840106,4478513976264668395,16301970722587271680,15084049094129795079,16171902699923448296,23993559396182231,10235360949083235281,16339888629665637088,12538832862488698880,16149357537372713442,14114930956055891983,5641884507228209636,1872937685137797600,16167530265711673935,16934377176639099087,4261810432477823486,423793601067540558,11664356200629273854,4476824724506168874,16347520323285528800,5636501353667624452,6168032]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w1,w25,w270,w2,w5,w24],[w0,w1,w2,w167,w5,w24,w171],[w0,w1,w271,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w272,w5,w24,w171],[w0,w1,w259,w2,w5,w24,w273],[w0,w1,w25,w2,w274,w5,w24,w171],[w0,w1,w25,w2,w275,w5,w24,w171],[w0,w1,w25,w2,w276,w5,w24,w171],[w260,w277,w0,w1,w2,w5,w24],[w260,w204,w0,w1,w25,w2,w5,w24],[w0,w1,w278,w25,w2,w5,w24,w171],[w0,w1,w278,w2,w5,w24,w171],[w279,w0,w1,w2,w5,w24,w171],[w0,w1,w25,w2,w5,w280,w171],[w0,w1,w281,w2,w5,w24,w171],[w0,w1,w186,w25,w2,w5,w24,w171],[w0,w1,w186,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 260 [11199894703597150225,16516668001957306446,2390850518109782495,64389463011680270,1057059504787555809,12366886684358790112,4488714447169512014,16184700720122540768,431797109921198543,7929116965162712580,16149391493869471459,9081476273318800033,16840333731563704802,5625807846913482265,16401561388498280704,3319557409799384582,1013558466215824203,4331923952283817698,2162266276358127870,6477216306358656571,121567580416311806,13106920764852921806,8063638926423495139,16702137660466389936,16169732604694662679,72337128008065714,16794214252700885662,16795891273984221425,319]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w205,w1,w25,w2,w5,w24,w171],[w282,w1,w25,w2,w5,w24,w171],[w283,w0,w25,w2,w5,w24,w171],[w0,w1,w206,w25,w2,w5,w24,w171],[w0,w1,w206,w2,w5,w24,w171],[w284,w0,w1,w2,w5,w24,w171],[w204,w0,w1,w25,w2,w5,w24,w212],[w0,w1,w25,w2,w213,w5,w24,w171],[w0,w1,w285,w2,w5,w24,w171],[w0,w1,w286,w25,w2,w5,w24,w171],[w0,w1,w286,w2,w5,w24,w171],[w0,w25,w2,w5,w172,w24,w171],[w0,w1,w2,w5,w236,w24,w171],[w287,w0,w1,w25,w2,w5,w24,w171],[w287,w0,w1,w2,w5,w24,w171],[w0,w1,w25,w2,w5,w288,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 401 [5758608793268004067,4481114662063186192,3330709953091575467,16145510079850757344,9093302804409090875,12759796835395563115,12545312444025361894,1288115366470234592,2176048007024218402,8064453039440130816,16361891914634371344,16408285676184529589,18318074954113015298,16291176395599503367,2167887551985032720,16290612964784806495,16002382451085307408,2089117043907237602,496029345953996773,18328213116232524430,1020936121584968193,2030608029077869024,1039031826329764321,4472322657189225393,135489910972558876,1016738863759208555,17372040407639141163,279626058002919698,2048594684299652606,351771161195110462,16147340196957997982,1034439622723354641,14595040690336547296,6583029776497500323,4472883739288252897,4674487999833784543,1284667175073680876,2297009626038735328,16169611659585839200,1250598879316806305,8939083277248028928,24445759550]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w0,w1,w25,w2,w262,w24,w171,w174],[w175,w0,w1,w25,w2,w262,w24,w171],[w0,w1,w289,w2,w5,w24,w171],[w0,w1,w290,w25,w2,w5,w24,w171],[w0,w1,w290,w2,w5,w24,w171],[w0,w1,w25,w2,w214,w5,w24,w171],[w291,w0,w1,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w5,w292,w24,w171],[w196,w1,w25,w2,w5,w24,w171],[w293,w1,w25,w2,w5,w24,w171],[w200,w0,w25,w2,w5,w24,w171],[w0,w1,w294,w25,w2,w5,w24,w171],[w0,w1,w294,w2,w5,w24,w171],[w295,w0,w1,w2,w5,w24,w171],[w215,w0,w1,w25,w2,w5,w24,w171],[w215,w0,w1,w25,w5,w24,w171],[w0,w1,w25,w2,w5,w198,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 380 [1364937437266185819,6565697805457862881,1154576312048683806,16227860387374097022,495816021275500720,2310315555688882430,136147989895548418,12691114742714899230,11556201635525967843,2441036920229215786,16479482536324628590,16307037538294459943,6782708071221223188,16309441636591664748,7937248968098010371,1144809461953470465,2250798110310523824,16551257156744360487,1144088122153757105,352319259130789424,13322736222379875198,3306488742850475235,5637115214830823090,16370192250486786833,12890369627490299425,14323346969692347619,14106613367758131940,11401863222908359396,11872086820318650339,1288224201000495676,13754167078791276977,18304285862065472227,8490687262221087,7812669922800088802,2172670937754158794,16331391636249267723,13394090375047995571,16839260138455965667,4251677542735294511,10151668560322896606,16193230902573523890,40469]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w0,w1,w296,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w297,w5,w24,w171],[w0,w1,w2,w5,w24,w298,w171],[w299,w0,w1,w25,w2,w5,w24,w171],[w299,w0,w1,w2,w5,w24,w171],[w0,w1,w25,w2,w5,w24,w216,w171],[w0,w201,w25,w2,w5,w24,w171],[w0,w1,w300,w2,w5,w24,w171],[w0,w1,w301,w25,w2,w5,w24,w171],[w0,w1,w301,w2,w5,w24,w171],[w0,w1,w25,w2,w302,w5,w24,w171],[w0,w1,w25,w2,w303,w5,w24,w171],[w18,w0,w1,w136,w5,w24,w171],[w62,w0,w1,w136,w5,w24,w171],[w0,w1,w2,w304,w136,w5,w24,w171],[w305,w0,w1,w2,w136,w5,w24,w171],[w0,w1,w2,w306,w136,w5,w24,w171],[w0,w1,w2,w136,w262,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 318 [16485082023315357921,10237496432437386770,6779292095317540460,1008334694231447778,215611935383653963,11406279318264553115,18303279682130341861,13142594575656856069,11186478848882377696,648011343944081438,1039138478957457003,16311531949122461217,16290117852274679986,12540523705117412865,6774232709995562465,1001155639263494689,16221439260610046144,1504397859998000337,135846869763874990,16302495054514268702,5630872884917390849,5755932573343555809,16028662785561468528,2297180919422653418,16275446171564178945,1216110515749723810,14645147303672144046,17057348602309435518,12818122043778399748,2214414223916732651,16160306749174559968,17794036600431201819,274363058401]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w263,w0,w1,w2,w136,w5,w24,w171],[w0,w1,w2,w136,w185,w5,w24,w171],[w204,w0,w1,w2,w136,w5,w24,w171],[w0,w1,w2,w136,w5,w264,w24,w171],[w0,w1,w2,w307,w5,w24,w171],[w0,w1,w2,w308,w5,w24,w171],[w49,w0,w251,w1,w2,w5,w24],[w0,w1,w309,w2,w5,w24,w171],[w49,w0,w1,w2,w5,w280,w171],[w310,w0,w1,w2,w5,w24,w171],[w311,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w312,w24,w171],[w49,w0,w2,w5,w172,w24,w171],[w49,w0,w1,w2,w5,w288,w24,w171],[w313,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 188 [16149363870912094945,2377866991036878866,4478795876816305038,1018343112333909985,16234948959289614561,2179089111080578598,647977252249746954,2737714340041900003,9082319108893224928,215692312678793185,16700157887180414944,7938123407983181334,2386873739089391585,16142588060807206910,16168432698316956031,1589230048445862111,16240286894250683294,12745519671174148191,351630875277791922,16230411073692754222,1216110506622950916,112560415507734734]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w49,w0,w1,w2,w214,w5,w24,w171],[w0,w1,w2,w5,w24,w314,w171],[w49,w0,w1,w2,w5,w24,w216,w171],[w13,w0,w1,w105,w5,w24,w171],[w315,w0,w1,w105,w5,w24,w171],[w315,w0,w1,w5,w24,w171],[w316,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w317,w5,w24,w171],[w11,w0,w251,w1,w2,w5,w24],[w0,w1,w15,w105,w5,w24,w171],[w3,w80,w1,w105,w5,w24,w171],[w0,w1,w6,w2,w105,w5,w24,w171],[w318,w0,w1,w2,w105,w5,w24,w171],[w318,w0,w1,w2,w5,w24,w171],[w184,w16,w0,w1,w2,w5,w24,w171],[w64,w0,w1,w105,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 223 [16288976557058991328,18303121337430609427,6125082539073724699,12539394712800377057,12544020503875100641,4603184367392526311,1224422623857982976,783993816335715841,16646146667187994958,1584722054161497625,135074165920202722,9214404412777161102,1072140376755891730,16194400825865862672,6246561862601682481,1020046326001426462,16370024044369425888,1024534412007796227,2514062559351275753,2337336350808990638,355419204908423934,1039028370077262142,2219149725786753760,4602923000439787488,458257]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w0,w1,w2,w218,w23,w24,w171],[w0,w1,w319,w2,w105,w5,w24,w171],[w0,w1,w208,w105,w5,w24,w171],[w0,w1,w2,w320,w105,w5,w24,w171],[w0,w1,w2,w320,w5,w24,w171],[w0,w1,w2,w105,w5,w188,w171],[w135,w184,w0,w1,w2,w5,w24,w171],[w0,w1,w164,w105,w5,w24,w171],[w0,w1,w2,w105,w5,w24,w250],[w0,w251,w1,w2,w105,w5,w24],[w321,w126,w1,w2,w105,w5,w24,w171],[w18,w126,w1,w105,w5,w24,w171],[w126,w1,w2,w211,w105,w5,w24,w171],[w0,w1,w56,w105,w5,w24,w171],[w252,w0,w1,w2,w105,w5,w24,w171],[w80,w253,w1,w2,w105,w5,w24,w171],[w321,w80,w1,w2,w105,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 342 [35994806614261729,5921681428101522078,16365524565175361550,16878965706214022699,16263592397401891570,1220732859868470947,2186183983931437290,18316245124588249056,9093400850679655182,16221509426260033036,2329750929113366049,3341973178849224222,1017883754437713435,16144959491506447072,5693216236836680225,17060163283511696933,14627779467752635910,3328283134337474622,2382935464581591008,864144539344494622,3337467146421861915,829210853485067803,796671904773758990,215770230642893102,864300669455556949,10273610053340356693,2593516713362647296,9081858322989974246,5620739727458426971,1720567003505119457,12325801211207147582,17947372616108007595,16793365426771585504,10583474565582729401,16596009890433589342,2693666822152369]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w18,w80,w1,w105,w5,w24,w171],[w80,w1,w105,w5,w24,w171,w212],[w80,w1,w2,w211,w105,w5,w24,w171],[w0,w1,w322,w2,w105,w5,w24,w171],[w0,w1,w189,w105,w5,w24,w171],[w323,w0,w1,w2,w105,w5,w24,w171],[w323,w0,w1,w2,w5,w24,w171],[w184,w253,w0,w1,w2,w5,w24,w171],[w324,w0,w1,w105,w5,w24,w171],[w0,w1,w2,w105,w255,w5,w24,w171],[w0,w1,w325,w2,w105,w5,w24,w171],[w0,w1,w2,w326,w105,w5,w24,w171],[w0,w1,w2,w326,w5,w24,w171],[w0,w1,w2,w105,w257,w5,w24,w171],[w258,w184,w0,w1,w2,w5,w24,w171],[w258,w204,w0,w1,w2,w105,w5,w24],[w0,w1,w2,w218,w187,w5,w24,w171],[w327,w0,w1,w2,w187,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 389 [639916179298589417,4510039529166659886,2297241116920706991,1218416311623762672,17501519153985007598,13538009174987760096,714351577504276725,16145001030375972496,3092481141609769756,2163101905194982158,2179196235652185059,135588678048461546,9086960731109450542,431812364016347665,352721177965107680,16397081655385514318,2089142942068833877,16149395333051465387,3182952025863613633,15483426289723032879,16153617046060270290,18304286322152063023,10243684666802307342,16144558125573084384,11682865466722774569,9080068747958289122,16370029266590545122,16145723926606216705,18319432597790387124,6047987829026237198,13971768994913250366,16315998175491010542,7934038599621798838,3316868140276552161,2657139633379109634,4525095127444414510,16279592434963387618,2328326433180626524,1953205466359390222,16933783220206440704,4818902341498315744,11812]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w0,w1,w2,w211,w187,w5,w24,w171],[w328,w0,w1,w2,w187,w5,w24,w171],[w0,w1,w2,w105,w192,w5,w24,w171],[w0,w1,w2,w105,w193,w5,w24],[w194,w0,w1,w2,w105,w5,w24],[w329,w0,w1,w2,w105,w5,w24,w171],[w18,w184,w0,w1,w105,w5,w24,w171],[w184,w0,w1,w105,w5,w24,w171,w212],[w184,w0,w1,w2,w218,w5,w24,w171],[w327,w184,w0,w1,w2,w5,w24,w171],[w184,w0,w1,w2,w211,w5,w24,w171],[w328,w184,w0,w1,w2,w5,w24,w171],[w184,w0,w1,w2,w105,w185,w5,w24,w171],[w184,w0,w1,w2,w105,w5,w24,w171,w174],[w175,w184,w0,w1,w2,w105,w5,w24,w171],[w204,w184,w0,w1,w2,w105,w5,w24,w171],[w184,w0,w1,w2,w262,w5,w24,w171],[w263,w184,w0,w1,w2,w5,w24,w171],[w184,w0,w1,w2,w185,w5,w24,w171],[w184,w0,w1,w2,w5,w24,w171,w174],[w175,w184,w0,w1,w2,w5,w24,w171],[w204,w184,w0,w1,w2,w5,w24,w171],[w184,w0,w1,w2,w5,w264,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 549 [15176773465776578594,307054147208610529,16306129684765848368,5629976919859719682,2661261148150624224,9214372525860895550,6776195285798871474,16868511686441803291,16297965205273567763,3426796067648220688,16150495268956800706,203453643381346738,13970323051699642718,12273147503611741670,13321663968792489932,1967512346381132526,2462587216765575185,12836068247600115245,16158390098883118774,2172107409074445856,3260081571782207200,15997316738140200990,2174203922768489403,16297732302214189101,13164623006463241729,16190971509813169670,724583806574702086,13475544215033225772,2504614511424958651,189928264210145026,9184220873958080,10232791824967905836,2454708547384107025,2282763246803177952,3255295682910488241,157067309703279104,17356888496620596741,2162258052112322065,2170982070705062370,3260079338818812859,2462395674752536910,2370240176894877216,279904102293310286,16285558043356089346,17429124201468518915,7129392496765504295,13164551676450840075,13527526901377330374,2729388961865709026,3170576703779110974,2370234679634692322,16297723041664029006,13033485539887382022,49748911329247712,20949820112]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w265,w184,w0,w1,w2,w5,w24,w171],[w330,w1,w2,w105,w5,w24,w171],[w331,w1,w2,w105,w5,w24,w171],[w332,w0,w1,w105,w5,w24,w171],[w0,w1,w2,w333,w105,w5,w24,w171],[w0,w1,w2,w333,w5,w24,w171],[w334,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w105,w5,w335,w171],[w0,w336,w1,w2,w105,w5,w24,w171],[w337,w0,w1,w2,w105,w24,w171,w174],[w175,w337,w0,w1,w2,w105,w24,w171],[w0,w1,w2,w338,w105,w5,w24,w171],[w0,w1,w2,w105,w339,w5,w24,w171],[w0,w1,w209,w105,w5,w24,w171],[w0,w1,w2,w340,w5,w24,w171],[w0,w341,w1,w2,w105,w5,w24,w171],[w0,w341,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 313 [2462913399787363851,2173796258951490411,16325040540391333387,16214927794169605681,2164227775036198432,207640777503866395,3316867813256926974,11880981707004505627,16182256672811391806,11808913280290659216,18303158519004535598,16263026630356552451,12817982222109449733,2377596167833649900,13477511038015744,18303440019738467310,3319964459036174626,13971855986967581414,1958609613092688871,215610175249573534,63681612743573985,16293481278476902942,13695976108867850245,16257444272198902272,5620793759538806281,3319686524355747515,720034852227496674,6565715140914815456,16653848746410752031,16874454603513573455,16132155665755136437,12691108612769799714,10235360537071199461,6782596826393611803,2489867]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w342,w0,w1,w105,w5,w24,w171],[w18,w0,w1,w105,w5,w24,w171],[w0,w1,w105,w5,w24,w343],[w344,w1,w2,w105,w5,w24,w171],[w345,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w218,w161,w24,w171],[w0,w1,w2,w9,w5,w24,w171],[w0,w1,w2,w105,w5,w280,w171],[w162,w1,w2,w105,w5,w24,w171],[w19,w1,w2,w105,w5,w24,w171],[w18,w162,w1,w105,w5,w24,w171],[w18,w19,w1,w105,w5,w24,w171],[w18,w0,w1,w10,w105,w5,w24,w171],[w18,w0,w1,w218,w105,w24,w171],[w327,w18,w0,w1,w105,w24,w171],[w205,w1,w2,w105,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 238 [14631911516399254496,2297173402946625582,9214715229213955408,134672459388632688,5948792081260666907,18329344823442211070,2008131887360252697,16870017936848315662,10371421398797516368,1031863481175113296,1193427246169088481,18310332510266583566,10420803833206464514,16213238135970404094,16790261726571200144,1144484943748591148,2297309351086265680,1504416547939346112,13938606891436416673,18309997910820786400,16883591584815308804,2168780096925466735,6332956172669036256,1193430475988132654,16866295279219239438,4030971522246175317,483]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w282,w1,w2,w105,w5,w24,w171],[w204,w0,w1,w2,w105,w5,w24,w212],[w0,w1,w2,w105,w213,w5,w24,w171],[w0,w1,w211,w105,w5,w24,w212],[w204,w0,w1,w105,w5,w24,w212],[w0,w1,w105,w213,w5,w24,w171],[w0,w1,w346,w105,w5,w24,w171],[w0,w1,w105,w347,w5,w24,w171],[w348,w1,w2,w105,w5,w24,w171],[w349,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w105,w350,w5,w24,w171],[w0,w1,w2,w218,w63,w24,w171],[w0,w1,w2,w218,w105,w5,w24,w171],[w0,w1,w2,w350,w5,w24,w171],[w0,w1,w2,w105,w5,w84,w171],[w0,w1,w351,w2,w105,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 283 [16867667272046346979,1157395640188210694,1404860568222903841,16221433137272548897,16263027867437313623,16212966346858872344,1963074861013823028,12962254733823893534,1288504756822518241,2247221151700964846,1535850485596750846,12695613698398618110,71514310806737900,1239455276884692960,8083927583355681760,1949514250236003070,16149375885395353883,11520803898130321839,18311723951648017312,2227977798762684417,4520395448636036784,13483216446240726763,16080663228705792094,71524459909939408,1288507687269609440,1288749586270183550,17199782107981704094,215751745934856431,13177671165971443680,16315139446708117473,12988393656036873,129303971042]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w327,w352,w0,w1,w2,w24,w171],[w0,w1,w2,w105,w5,w24,w353],[w0,w1,w2,w105,w354,w5,w24],[w0,w162,w1,w2,w5,w24,w171],[w0,w1,w355,w2,w5,w24,w171],[w0,w1,w2,w164,w5,w24,w171],[w0,w1,w2,w356,w105,w5,w24,w171],[w0,w1,w2,w105,w357,w5,w24,w171],[w0,w1,w2,w211,w5,w24,w358],[w0,w1,w2,w105,w359,w5,w24,w171],[w0,w1,w360,w2,w105,w5,w24,w171],[w0,w1,w2,w105,w361,w5,w24,w171],[w328,w362,w0,w1,w2,w5,w24],[w328,w204,w0,w1,w2,w105,w5,w24],[w0,w1,w2,w105,w5,w172,w24,w171],[w0,w2,w105,w5,w172,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 350 [712052391401233179,16149381657926461182,9086899545696194104,10394274259053687520,16151595534939980286,10232997412287721903,18325938394753816296,3319973358892736543,16176460236922458848,13743611790959438523,1954001357222583979,1967516554129039454,1229447818317066366,503857868709227022,279819484526422496,3324784821546426912,2184493613307538144,1954222621179388641,3738269182850097646,1985534268009000707,16550977318075490398,1504833509601189393,3782880792912208613,16701229913128986336,284536077640821505,17573064499354730559,17820462396793162259,4568389478383739012,8938250177661481440,16507488023807635518,4540542122884800019,3341968233510888160,1290578508759589951,486212198118429937,6582905874843831119,5714664269989741025,283796107658350492,777720155]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w0,w1,w2,w5,w363,w24,w171],[w364,w0,w1,w2,w105,w5,w24,w171],[w364,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w105,w262,w24,w171,w174],[w175,w0,w1,w2,w105,w262,w24,w171],[w0,w1,w365,w2,w105,w5,w24,w171],[w0,w1,w214,w105,w5,w24,w171],[w0,w1,w2,w366,w5,w24,w171],[w0,w1,w2,w367,w105,w5,w24,w171],[w0,w1,w2,w367,w5,w24,w171],[w0,w1,w2,w105,w5,w368,w24,w171],[w0,w1,w105,w5,w292,w24,w171],[w369,w0,w1,w2,w105,w5,w24,w171],[w196,w1,w2,w105,w5,w24,w171],[w293,w1,w2,w105,w5,w24,w171],[w200,w0,w1,w2,w105,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 386 [16145651636056875099,16149367501663665810,16771705955856289807,1563558930772385896,3200805892851295665,14199271145590612075,2161980373290671006,3370115228675412198,1288048843027505510,16505150463699477937,1360282669825582364,1229008885617925199,13476843325642985,833468182912042977,10273015662139207982,63717067704896997,16581702857730680110,2167047387525488290,9086889670881048298,16263595971229688289,18302980614195642383,6802089137149698310,2465437465694978021,12891938939296484897,359883488392166635,16869949698861252299,11916151749411696161,16216934690709302458,7979021919220182675,2168023843318151145,1725655717546537954,5841417404246176482,12818847511781186350,18303722921144618977,1981031751062917401,3183520347870847790,16388048524220162667,13573600953625141427,796613634943561254,94]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w200,w0,w2,w105,w5,w24,w171],[w215,w0,w1,w105,w5,w24,w171],[w0,w1,w2,w370,w105,w5,w24,w171],[w0,w1,w2,w370,w5,w24,w171],[w371,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w105,w5,w198,w171],[w0,w1,w372,w2,w105,w5,w24,w171],[w0,w1,w297,w105,w5,w24,w171],[w0,w1,w2,w373,w105,w5,w24,w171],[w0,w1,w2,w105,w5,w24,w374,w171],[w0,w1,w105,w5,w24,w216,w171],[w0,w1,w2,w5,w24,w375,w171],[w376,w0,w1,w2,w105,w5,w24,w171],[w376,w0,w1,w2,w5,w24,w171],[w0,w1,w201,w2,w105,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 363 [13524915191910638051,16370112832295616038,16263313065802916245,16862319347033329945,6332974035298413076,2878620544097934901,2184551353397850850,16342121717686186474,3183125448559762994,3597169813697117115,13065345743417893299,10800570331867001579,7722585307131814369,16518670643422606050,12759231082341805619,4170383952437063649,1976694513466224686,2441344499421012926,7132962026150673214,6994338908853023458,1166398999886699310,16216935462674426190,1999054985313473007,71514305115185454,13527442995918495276,6188430639727578668,1013561973224244478,16019550432870599653,1218925608009880288,11388229187907283486,143582056635842075,1080392563142039526,3451356051270408416,17984720252644960,7712100923789534558,2307778917981422050,207846189918511778,25244787326]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w0,w201,w2,w105,w5,w24,w171],[w0,w1,w2,w377,w5,w24,w171],[w0,w1,w2,w378,w105,w5,w24,w171],[w0,w1,w2,w378,w5,w24,w171],[w0,w1,w2,w105,w303,w5,w24,w171],[w321,w0,w140,w2,w5,w24,w171],[w0,w1,w379,w140,w2,w5,w24,w171],[w380,w0,w1,w140,w2,w5,w24,w171],[w0,w1,w381,w140,w2,w5,w24,w171],[w0,w1,w140,w2,w262,w5,w24,w171],[w263,w0,w1,w140,w2,w5,w24,w171],[w0,w1,w140,w2,w185,w5,w24,w171],[w204,w0,w1,w140,w2,w5,w24,w171],[w0,w1,w140,w2,w5,w264,w24,w171],[w0,w1,w382,w2,w5,w24,w171],[w3,w383,w0,w1,w2,w5,w24],[w148,w0,w1,w15,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 328 [7053030517848335115,8643013172810645278,1216585516547498603,7052951618821762657,7972127669927404350,12543901061190127840,10097754380520285920,3956076036304583470,13836953286376035950,6996595381428430514,1004831711400420142,2513323451310186209,3530788289848982382,1233424309577574318,16257555826428567147,16243921876928036959,13249615271341149697,17164604341424630252,2454708148203008736,3667537445812363281,94020000004498867,39996380732723502,351845911671881237,16257478852021125422,3305991912411766927,1228955900638388526,9089924009454081250,4470752898081365984,16937473315332557281,2012743235015699342,3451303785818873886,8061474111112658448,12011713031701]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w0,w1,w2,w384,w5,w24,w171],[w0,w1,w2,w15,w161,w24,w171],[w3,w0,w251,w1,w2,w5,w24],[w0,w1,w2,w385,w5,w24,w171],[w3,w331,w1,w2,w5,w24,w171],[w3,w0,w1,w2,w5,w335,w171],[w386,w0,w1,w2,w5,w24,w171],[w3,w345,w1,w2,w5,w24,w171],[w3,w0,w1,w2,w5,w280,w171],[w3,w162,w1,w2,w5,w24,w171],[w3,w348,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w387,w24,w171],[w3,w0,w1,w2,w5,w172,w24,w171],[w3,w0,w2,w5,w172,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 168 [18303445521589272267,16508506059317635083,16144276663449817887,282800093850914847,1075437683330698110,18308843221400232446,16147091413253624336,12673714284549513311,3361629000339652097,359862107359993825,5769076208848388065,12689452785333187582,1010461082255040022,10236935026095554785,9182297470347174144,1216040171655270889,16260229830607246958,16237093011343710194,16266550922860103413,103463607857167]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w3,w0,w1,w5,w288,w24,w171],[w388,w0,w1,w2,w5,w24,w171],[w3,w0,w1,w365,w2,w5,w24,w171],[w0,w1,w2,w5,w24,w389,w171],[w3,w0,w1,w2,w5,w24,w374,w171],[w0,w390,w1,w2,w23,w24,w171],[w64,w148,w0,w1,w5,w24,w171],[w148,w0,w1,w208,w5,w24,w171],[w148,w0,w1,w164,w5,w24,w171],[w148,w0,w1,w2,w5,w24,w250],[w148,w0,w251,w1,w2,w5,w24],[w148,w0,w1,w189,w5,w24,w171],[w324,w148,w0,w1,w5,w24,w171],[w18,w391,w0,w1,w5,w24,w171],[w204,w148,w0,w1,w5,w24,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 176 [5647672130031071201,71600402845296097,5629974407775395552,16532309748719944677,3315053813886222383,1216022828593080037,1872968465507475534,18308786189371568098,7938413500846631460,16180972628935087331,3324868049508389279,121565158886596792,575914181443052862,13898529198192021477,1034436668842644462,1031330216857482723,13907137565697946851,16536671248764121070,14629941314541518346,431819042574112510,77793]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w148,w0,w1,w213,w5,w24,w171],[w148,w0,w1,w5,w292,w24,w171],[w0,w392,w1,w2,w5,w24,w171],[w148,w196,w1,w2,w5,w24,w171],[w148,w293,w1,w2,w5,w24,w171],[w200,w148,w0,w2,w5,w24,w171],[w215,w148,w0,w1,w5,w24,w171],[w148,w0,w1,w297,w5,w24,w171],[w0,w1,w6,w2,w9,w5,w24,w171],[w393,w0,w1,w6,w2,w5,w24,w171],[w16,w0,w1,w6,w2,w394,w5,w24,w171],[w16,w0,w1,w2,w394,w5,w24,w171],[w395,w16,w0,w1,w2,w5,w24,w171],[w80,w0,w1,w6,w2,w5,w24,w171],[w0,w1,w2,w394,w5,w24,w171],[w395,w0,w1,w6,w2,w5,w24,w171],[w395,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 281 [2175713476133921057,14982544123714609122,3234567662865874464,5756219142223883486,3598344002493997232,288510031105548334,13827491432079957502,9214943391167725104,1512750843963630128,16982567044556652065,18329068543846901054,1102821217726095625,12541432442298193647,9145436607288969701,14867444382990137317,11881564427385609963,3337417771576939790,265719759769713724,16195206707766061854,13974404928049802775,2173530751526374112,16623595612237857317,11664341632885182125,568519966217610254,1250644569325529963,16942096764875193435,16950771789740284942,13898722685932921390,5336238798313226720,14042262034797470688,712988205989626403]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w0,w1,w396,w6,w2,w5,w24,w171],[w62,w0,w1,w6,w2,w5,w24,w171],[w397,w0,w1,w2,w5,w24,w171],[w398,w0,w1,w2,w24,w171],[w16,w0,w1,w225,w2,w5,w24,w171],[w0,w399,w1,w2,w5,w24,w171],[w16,w0,w146,w1,w2,w5,w24,w171],[w16,w146,w1,w2,w5,w24,w171],[w0,w1,w2,w400,w5,w24,w171],[w401,w0,w1,w2,w5,w24,w171],[w0,w1,w402,w2,w5,w24,w171],[w0,w1,w403,w2,w5,w24,w171],[w0,w1,w2,w404,w5,w24,w171],[w0,w1,w208,w20,w5,w24,w171],[w21,w0,w1,w208,w5,w24,w171],[w405,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 226 [17226037754275548732,16195192191508676881,4468380916500066549,5827954789737369093,2369120289415619006,18326800600770274994,16213463334852419876,5639316035344584246,16243077846856544737,13912710789382381057,5621303778383632864,16296836346703428837,6776199443749645826,6188137584992070629,1310528459220526846,13826633589051234558,1656780747711381009,2209264235678171104,16865419990509945570,2441001721230327328,3071490004044418302,2381882205522504354,1728865390314580462,3308384563471917280,94458538398]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w0,w1,w208,w404,w5,w24,w171],[w405,w0,w1,w208,w5,w24,w171],[w0,w1,w2,w20,w5,w188,w171],[w159,w398,w0,w1,w2,w24,w171],[w406,w0,w1,w2,w5,w24,w171],[w135,w0,w146,w1,w2,w5,w24,w171],[w0,w1,w249,w2,w5,w24,w250],[w0,w251,w1,w249,w2,w5,w24],[w0,w1,w2,w407,w5,w24,w171],[w408,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w164,w5,w24,w250],[w0,w251,w1,w2,w164,w5,w24],[w409,w0,w1,w2,w5,w24,w171],[w410,w0,w1,w2,w5,w24,w250]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 176 [18113723523236014306,12259548202925667853,11448731766986133474,6985645846085362350,2188802067121037842,16143432879775469538,16145121092735742127,16407155230624325743,6909259170703118463,6773662689783852625,18359942689641604706,16757340600769503249,18359771597308988930,18303447875785908263,8985998763412291,16315980564830225150,1147492000845399040,3453331001781976577,143553131023367682,49510003542867941,5796111487179489790,7422]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w410,w0,w251,w1,w2,w5,w24],[w0,w411,w1,w2,w5,w24,w250],[w0,w411,w251,w1,w2,w5,w24],[w80,w0,w1,w2,w5,w24,w250],[w0,w1,w2,w20,w5,w24,w250],[w21,w0,w1,w2,w5,w24,w250],[w129,w0,w1,w2,w5,w24,w250],[w0,w1,w152,w2,w5,w24,w250],[w62,w0,w1,w2,w5,w24,w250],[w126,w0,w251,w1,w2,w5,w24],[w80,w0,w251,w1,w2,w5,w24],[w0,w251,w1,w2,w20,w5,w24],[w21,w0,w251,w1,w2,w5,w24],[w129,w0,w251,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 122 [17059324836807749861,16145684012552208687,16554670860291407451,15996873704239661695,575909763900902633,16554670035649576930,215612099415375935,647975530669379553,1161893622540480482,2008761640960726782,1229448340142293758,13862044472937668766,1584707287191130080,210192056797232715,18306821658559972862,9081193148852135174,51506180065]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w0,w251,w1,w152,w2,w5,w24],[w62,w0,w251,w1,w2,w5,w24],[w412,w0,w1,w2,w5,w24,w171],[w159,w146,w1,w2,w5,w24,w171],[w159,w147,w1,w2,w5,w24,w171],[w0,w1,w2,w413,w5,w24,w171],[w321,w0,w414,w2,w5,w24,w171],[w0,w1,w2,w415,w5,w24,w171],[w416,w0,w1,w2,w5,w24,w171],[w0,w1,w417,w414,w2,w5,w24,w171],[w0,w1,w418,w414,w2,w5,w24,w171],[w18,w0,w1,w414,w2,w5,w24,w171],[w419,w0,w1,w414,w2,w5,w24,w171],[w0,w1,w414,w2,w185,w5,w24,w171],[w321,w0,w1,w2,w420,w5,w24,w171],[w18,w0,w1,w420,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 216 [13871051680781508576,2089132432200609760,5922198342771822560,18328490147984729806,103553190483255332,4497880179407928318,7714980626036011241,16142869812598430558,1216052026851463903,11532205923323778016,16188752541721771530,4474862498878493311,4386873282019590377,1229019864038441470,16160066514535911904,16623596957066192309,18310766568790887936,16149445773087467776,11304330827285974674,11376442942861664574,16158522528807248846,16802379416048012947,16792513543510298671,463]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w0,w421,w1,w2,w5,w24,w171],[w126,w0,w1,w2,w209,w5,w24,w171],[w0,w422,w1,w2,w5,w24,w171],[w0,w423,w1,w2,w5,w24,w171],[w253,w0,w1,w225,w2,w5,w24,w171],[w258,w0,w1,w225,w2,w5,w24,w171],[w0,w225,w2,w20,w5,w24,w171],[w321,w0,w225,w2,w5,w24,w171],[w0,w1,w2,w424,w5,w24,w171],[w425,w0,w1,w2,w5,w24,w171],[w18,w0,w1,w225,w2,w5,w24,w171],[w0,w1,w225,w2,w5,w24,w171,w212],[w419,w0,w1,w225,w2,w5,w24,w171],[w0,w1,w225,w2,w185,w5,w24,w171],[w175,w0,w1,w225,w2,w5,w24,w171],[w253,w0,w1,w2,w56,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 267 [12664223752634336,10439394561537212586,16793461138407751806,2089110506577919498,12961375580801146853,2163485944859381984,17155020487768698849,16149370259300683371,1440589548894879251,7754636609307149286,8356067053226277353,3314877911167217259,11081600584899749553,765623631846835710,10398777036314290814,1050992863461903374,16623878445852516416,11388452329375743488,12771649861896417257,16819555023399739030,16797864646804512363,936352764065277361,16196317818766019041,16623597520825695892,16149370287721349136,16243933269402422928,1032415093035237439,3450142194663330273,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w0,w1,w56,w20,w5,w24,w171],[w321,w0,w1,w2,w56,w5,w24,w171],[w419,w0,w1,w56,w5,w24,w171],[w252,w0,w1,w2,w20,w5,w24,w171],[w80,w0,w1,w322,w2,w5,w24,w171],[w80,w0,w1,w2,w189,w5,w24,w171],[w80,w0,w1,w189,w5,w24,w171],[w80,w0,w1,w325,w2,w5,w24,w171],[w426,w0,w1,w2,w5,w24,w171],[w80,w0,w1,w2,w209,w5,w24,w171],[w427,w0,w1,w2,w5,w24,w171],[w0,w210,w1,w2,w5,w24,w171],[w283,w80,w0,w1,w2,w5,w24,w171],[w428,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w429,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 293 [11145862526751879136,12817260324550992030,796676303626084832,4029201173455038766,16149625209029508329,12564164032097230492,15051227750108410592,1009173608732165092,16260828294090399233,16261279024954059521,1650883792712183303,9085414131042410526,17357331328349902399,16209266227640525239,1039537747708104673,1038931827413670625,4470700069278989835,2185950018966261217,6558646408963964905,522186666578940414,14322256819566545678,16155238725808080886,16815880160195768351,16790824656757227024,10677925732052508831,17415394930071699966,7710691089188982487,16192330424005859041,1290106329542729236,9214558694747822926,2948363587842211408,16625570952035347486,2207291695981973163,3198963371]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w62,w0,w1,w322,w2,w5,w24,w171],[w0,w1,w189,w20,w5,w24,w171],[w21,w0,w1,w189,w5,w24,w171],[w190,w0,w1,w2,w189,w5,w24,w171],[w190,w0,w1,w2,w5,w24,w171],[w129,w0,w1,w2,w189,w5,w24,w171],[w0,w1,w152,w189,w5,w24,w171],[w62,w0,w1,w189,w5,w24,w171],[w0,w1,w2,w430,w189,w5,w24,w171],[w0,w1,w189,w429,w5,w24,w171],[w190,w0,w1,w189,w5,w24,w171],[w129,w0,w1,w189,w5,w24,w171],[w0,w1,w430,w189,w5,w24,w171],[w431,w0,w1,w189,w5,w24,w171],[w432,w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 402 [1288044959069247200,16311663733214544638,5412765910080612880,13844041073848724110,1056862373298222314,1057165776192740939,13567989614641854527,16478953529685224286,359807681212637897,7782500242188476092,5408824383998151518,4513142022142323742,3197200226941869756,16623388665525815808,1009059985550009524,14045232892882497899,864316531257770475,1089337439029337788,16212974124175069421,11390138743180361775,16071093805956077024,9177806415899531872,11628260461883624990,1080319544137867550,1972822609799781033,16230530083089205920,1056904514275184295,16918531668647004641,9100487116886835441,5669098088547634090,12334879024434178586,14429300989240454158,13550850855205128882,16479071391135640670,1061774378905838071,12271828965365976876,13592648916200635979,11609452804617339134,1087335760829411553,2297237601432641517,1354073588137850866,503865311876771134,3666463293513477741,16221632640832958689,6908979499583316319,4818867281676140080,504487950]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w0,w433,w1,w2,w5,w24,w171],[w253,w0,w146,w1,w2,w5,w24,w171],[w0,w1,w2,w434,w5,w24,w171],[w253,w228,w1,w2,w5,w24,w171],[w253,w0,w1,w229,w2,w5,w24,w171],[w435,w0,w1,w2,w5,w24,w171],[w0,w1,w436,w2,w5,w24,w171],[w0,w1,w2,w437,w5,w24,w171],[w438,w0,w1,w2,w5,w24,w171],[w0,w1,w439,w2,w5,w24,w171],[w21,w0,w325,w2,w5,w24,w171],[w0,w1,w2,w440,w5,w24,w171],[w441,w0,w1,w2,w5,w24,w171],[w442,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 174 [16158559556293762731,2164425935705597105,16987595270814321561,3207674277908200997,2163232915897511950,17428964097136791084,15046502924654034560,2082322144468800230,135422456392648958,11411698491885289774,6583749046030982113,16512164367268188670,12673329334576873951,1945081836187614720,16289181395863080928,3314099149565060403,13106070842548036074,3666512898221554400,16313759834571812834,1009474685162884779,18325217118033797650,36]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w204,w0,w1,w2,w256,w5,w24],[w443,w0,w1,w2,w5,w24,w171],[w258,w0,w146,w1,w2,w5,w24,w171],[w0,w1,w444,w2,w5,w24,w171],[w445,w0,w1,w2,w5,w24,w171],[w446,w228,w1,w2,w5,w24,w171],[w0,w447,w1,w2,w5,w24,w171],[w448,w0,w1,w2,w20,w5,w24,w171],[w0,w2,w20,w5,w172,w24,w171],[w0,w1,w2,w5,w238,w24,w171],[w449,w0,w1,w2,w20,w5,w24,w171],[w0,w1,w214,w20,w5,w24,w171],[w0,w1,w2,w450,w5,w24,w171],[w196,w0,w1,w2,w20,w5,w24,w171],[w196,w1,w2,w20,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 264 [18325479079595253733,794883280913621029,13452501411416048638,13715677748563844650,117059612793954273,575960337857905406,16502594227156357088,18307273085327123279,12289353641242911237,12836579341915774991,2162037449093881348,2701067322742561553,15424254976966159106,16838532858715570210,1043759979324171952,12830204750748627173,11646346388607756262,13323829138022391854,10273535035877271270,4497585171006643836,207867079425677536,16896983420291573022,9095878158034415136,2442370459671470050,2350849417426953518,12961955667079335822,16145247373846650848,1144109893566545441,2233234826692597488,2145433058]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w293,w1,w2,w20,w5,w24,w171],[w200,w0,w2,w20,w5,w24,w171],[w215,w0,w1,w20,w5,w24,w171],[w451,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w20,w5,w198,w171],[w452,w0,w1,w2,w20,w5,w24,w171],[w0,w1,w20,w5,w24,w216,w171],[w0,w1,w2,w5,w24,w453,w171],[w454,w0,w1,w2,w20,w5,w24,w171],[w0,w201,w2,w20,w5,w24,w171],[w0,w1,w2,w455,w5,w24,w171],[w0,w456,w146,w1,w2,w5,w24,w171],[w457,w0,w146,w1,w2,w5,w24,w171],[w0,w458,w146,w1,w2,w5,w24,w171],[w459,w0,w146,w1,w2,w5,w24,w171],[w0,w146,w1,w2,w185,w5,w24,w171],[w0,w146,w1,w2,w5,w24,w171,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 297 [18305828613181705739,3324191664547707677,12817210136305663499,18305775833585689315,11685328722976956936,16190970650738548266,18305793422022210271,11938515395808715294,2440967895843479130,16915714720512927214,837214241629921457,18305728293332391934,1128869198139745561,16293461575082058208,7710441885762511025,16311580590412587550,12889898761129603407,16503438684299845600,16144880081350462976,4490898749142343258,2765876479049069794,16149385858794578078,3182952030081516887,12538839463689898047,1081682012953241615,6404310140806004984,2692627975338647598,16020396850685292114,17432525221719332578,9291459973548526630,2323345787507040798,5773087571393388064,14753825736101965598,12]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w175,w0,w146,w1,w2,w5,w24,w171],[w204,w0,w146,w1,w2,w5,w24,w171],[w0,w1,w460,w2,w5,w24,w171],[w0,w1,w461,w2,w5,w24,w171],[w21,w196,w0,w1,w2,w5,w24,w171],[w21,w196,w1,w2,w5,w24,w171],[w21,w293,w1,w2,w5,w24,w171],[w21,w200,w0,w2,w5,w24,w171],[w215,w21,w0,w1,w5,w24,w171],[w0,w1,w2,w462,w5,w24,w171],[w0,w1,w2,w463,w5,w24,w171],[w0,w464,w1,w2,w5,w24,w171],[w465,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w466,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 189 [2886667662534926028,13694212960372525966,2370316317620044258,17677721788485883150,14853408197676032640,2404888206318264289,16316044394743341358,16081258049148530911,14034039707390887664,13178114298107143922,1007927505599749856,287680543582980991,287768444231626469,2346162297833160672,16505409115132940558,2381893681658339711,936239854330448830,9087031086957526763,16141461931635630097,16208115851045155727,18307185125151904143,8062011772752618011,2190985530882]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w467,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w468,w5,w24,w171],[w0,w469,w1,w2,w5,w24,w171],[w470,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w471,w5,w24,w171],[w472,w0,w1,w2,w209,w5,w24,w171],[w473,w0,w1,w2,w209,w5,w24,w171],[w473,w0,w1,w2,w5,w24,w171],[w321,w0,w229,w2,w5,w24,w171],[w0,w1,w474,w2,w5,w24,w171],[w0,w1,w475,w2,w5,w24,w171],[w476,w0,w1,w2,w5,w24,w171],[w0,w1,w477,w2,w5,w24,w171],[w18,w478,w0,w1,w2,w5,w24,w171],[w479,w0,w1,w10,w2,w5,w24,w171],[w478,w0,w1,w10,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 189 [143552512562954978,864210697678086117,16221439274244517547,18305695759391661569,3449803486820033027,2377349833797885472,1080313214125756387,7951982693599551978,16191252643766477034,16887947876781895695,3381091705542557185,6839882607458437344,359825084356206187,936444226461372389,16536825436431057377,13249659146078126127,18307185124430468844,2297411946295583259,1013556078423248385,2875986126081757410,10511522635052343710,16142025400611365582,1146551092627018002,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w478,w0,w1,w2,w5,w24,w171],[w480,w0,w1,w2,w5,w24,w171],[w0,w1,w481,w2,w5,w24,w171],[w482,w0,w1,w2,w5,w24,w171],[w0,w1,w483,w2,w5,w24,w171],[w204,w205,w0,w1,w2,w5,w24],[w0,w484,w1,w2,w5,w24,w171],[w485,w0,w1,w2,w5,w24,w171],[w0,w1,w486,w2,w5,w24,w171],[w487,w0,w1,w2,w5,w24,w171],[w488,w0,w1,w2,w5,w24,w171],[w0,w1,w489,w2,w5,w24,w171],[w0,w1,w2,w490,w5,w24,w171],[w170,w0,w1,w2,w5,w172,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 243 [16149363876679254249,71514778358517270,16149061687511488480,1872946718793577071,1015245117035917024,16132876907017408091,135422591156349616,18309923818381925150,4031814104277664799,16292050983287926241,13106040056075772085,864182947399417829,215611206024642530,8973178785349601,4026516025961865582,16186190708358189054,424251080388164787,4242687931335166923,11533333705461729534,7197629619540880174,3034865273873295918,7710441932018573793,6129837870726307630,4473782170480017889,16226024229428080235,17789618707630570448,1337405721689529937,2166483343381751071]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w173,w0,w1,w2,w5,w172,w24,w171],[w173,w0,w1,w2,w5,w24,w171],[w169,w0,w1,w2,w5,w172,w24,w171],[w169,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w172,w24,w171,w174],[w175,w0,w1,w2,w172,w24,w171],[w170,w0,w2,w5,w172,w24,w171],[w0,w2,w5,w172,w236,w24,w171],[w491,w0,w2,w5,w172,w24,w171],[w173,w0,w2,w5,w172,w24,w171],[w0,w2,w5,w172,w238,w24,w171],[w169,w0,w2,w5,w172,w24,w171],[w0,w2,w172,w24,w171,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 593 [2462907013904069088,1225517030926578145,483773984713431899,4552577241933438798,17550384840091669497,7715047752382095176,1218328968951308062,8061476709420425246,13166244986062138898,12745801006026123206,1438837094037696789,16624591349634731900,4585779230051475040,16699882545072134090,4405150609943158961,2515997483987937853,1054445851257998350,154636321393254626,16505972442844511534,1432339548782781368,17066305991098715212,5120017627318575281,3372455303835421486,12757348578623627240,17501186682226807776,3318014806547368752,1936744528048684555,17951205272912760638,7931471704521535057,3960553840316583531,2235190681755840993,16623878099915854325,3319648729676091891,13776066382694272076,6562042005834293697,17573492916224994923,16269507309845410152,16551257888051357426,9085556937469163770,16240282520810106475,17357205689601536079,7711567842891499277,197883509567775038,17573360781600623439,12817626082534440593,12961641679344828645,16254039613762113766,9869276500868433394,6562036300725217567,11020685368604289343,1565352250122510097,3344865645247522225,6873317318201632433,7739073910646633817,17719745726778882022,3344176379416279371,6854013949976964527,17320734329773383913,16813360637014658923,211922407918985409,4568342102619869231,17777593869917294180,213164721823170440,10442228635572548838,4543685174538694478,5777840099575178234,1544478001001680670,16726031994504809969,16072919731297107797,13253199698510869616,4391636357347]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w175,w0,w2,w172,w24,w171],[w492,w0,w1,w2,w5,w24,w171],[w493,w0,w1,w2,w5,w24,w171],[w0,w1,w494,w2,w5,w24,w171],[w0,w1,w2,w495,w5,w24,w171],[w496,w0,w1,w2,w5,w24,w171],[w497,w0,w1,w2,w5,w24,w171],[w0,w1,w498,w2,w5,w24,w171],[w0,w1,w2,w499,w5,w24,w171],[w500,w0,w1,w2,w5,w24,w171],[w501,w0,w1,w2,w5,w24,w171],[w0,w1,w502,w2,w5,w24,w171],[w0,w1,w2,w503,w5,w24,w171],[w196,w1,w502,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 218 [2256045153960599528,2167092398699649423,13766994941822983157,6809689748849626096,1229447634126647264,10368726694233113086,17517000143142449,6781363562546335339,16504001792391356059,16213800898129108649,18307167532596732351,2297411946295583259,16362982763389837825,18302857485888659535,8062879286593316097,11397736562279404064,2297854212441247717,16407222633878185648,13252318978604314901,6155922233415833056,2788548671873062371,9087031095551986478,16357634713749415185,13992089962630295075,16407228077550868212,13252318978604314901,10360288]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w196,w1,w2,w503,w5,w24,w171],[w504,w196,w1,w2,w5,w24,w171],[w295,w293,w1,w2,w5,w24,w171],[w505,w293,w1,w2,w5,w24,w171],[w371,w293,w1,w2,w5,w24,w171],[w295,w200,w0,w2,w5,w24,w171],[w506,w200,w0,w2,w5,w24,w171],[w451,w200,w0,w2,w5,w24,w171],[w0,w507,w1,w2,w5,w24,w171],[w0,w1,w508,w2,w5,w24,w171],[w215,w0,w507,w1,w5,w24,w171],[w371,w215,w0,w1,w5,w24,w171],[w215,w0,w1,w508,w5,w24,w171],[w451,w215,w0,w1,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 261 [16293488394244550193,16324408192510917555,3337467362480021682,16263032281626680859,5755794180923334671,3331465264631037488,3638873377276312032,4243941310413594734,49506735073010206,1016456967011310494,16419591175839805408,4260658940731924001,16840897519256539486,12890109445177337520,1216706321124824288,5827625219731255269,16315251869094711806,1152370778693427386,16297117859509800928,4255055225322398226,12252603688346969486,16298141534751960547,1055497842554748832,1434974942246539493,6781188362508244714,5838914855568236043,16190546087589482286,18305916608510075103,1030266937880]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w509,w0,w1,w2,w5,w24,w171],[w510,w0,w1,w2,w5,w24,w171],[w0,w1,w511,w2,w5,w24,w171],[w0,w1,w2,w512,w5,w24,w171],[w513,w0,w1,w2,w5,w24,w171],[w514,w0,w1,w2,w5,w24,w171],[w515,w0,w1,w2,w5,w24,w171],[w516,w0,w1,w2,w5,w24,w171],[w0,w1,w517,w2,w5,w24,w171],[w0,w1,w2,w518,w5,w24,w171],[w0,w1,w519,w2,w5,w24,w171],[w0,w1,w2,w520,w5,w24,w171],[w521,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 176 [12763172447104020448,16141462206385359331,431872361374285398,4497704432094478307,16506042836913809072,18316192347232265649,18312585947484841228,1017861888125427977,2665737225643135457,1872946709887201248,3571324946507374560,805751859154980862,5854645087658778366,7714356859613945342,16488207230300064270,16406073447846907401,16870028874898185831,16234925999562877440,1288611264765255330,16383543357973194270,2296836901065326115,24098]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w221,w0,w1,w2,w5,w24,w171],[w0,w201,w300,w2,w5,w24,w171],[w521,w0,w201,w2,w5,w24,w171],[w0,w201,w2,w455,w5,w24,w171],[w221,w0,w201,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 118) (nx := stop_x_7) (decHints stop_P 88 [8628380004210573538,18305775829277343243,16622803693030531875,16289773527715703598,805623041275731473,12691110894271848782,12835225956921642976,13106071942059663846,18311933002536497120,2774144956878236416,570297166]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26) ++ stop_d_8_27) ++ stop_d_8_28) ++ stop_d_8_29) ++ stop_d_8_30) ++ stop_d_8_31) ++ stop_d_8_32) ++ stop_d_8_33) ++ stop_d_8_34) ++ stop_d_8_35) ++ stop_d_8_36) ++ stop_d_8_37) ++ stop_d_8_38) ++ stop_d_8_39) ++ stop_d_8_40)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26) stop_l_8_27) stop_l_8_28) stop_l_8_29) stop_l_8_30) stop_l_8_31) stop_l_8_32) stop_l_8_33) stop_l_8_34) stop_l_8_35) stop_l_8_36) stop_l_8_37) stop_l_8_38) stop_l_8_39) stop_l_8_40)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 654 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w49,w0,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w105,w5,w24,w171],[w3,w0,w1,w25,w2,w5,w24,w171],[w16,w0,w1,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w5,w23,w24,w171],[w135,w0,w1,w25,w2,w5,w24,w171],[w159,w0,w1,w25,w2,w5,w24,w171],[w126,w0,w1,w25,w2,w5,w24,w171],[w80,w0,w1,w25,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 390 [80516014448457191,80146357992743115,5652492386586125086,16186200951744237520,10232654306108026482,16374537456332170011,5444293057757376512,16195493131599086051,16155256507586801679,914477093341933111,12893185487774475150,3593888115368800739,211312816635830286,364208609125350190,1289068622281376271,4252492192688394270,13694286543032684859,8139377200083254843,31027401885487072,714303091251798967,2178310337152826334,3409490878884761147,16369224885613305403,13178427700649521601,17325893274019008019,17298590126116118737,16839768791064664848,3340877136766304271,4170394691740451040,3449797947909422127,612770889463628720,71496711186433054,3674993843673151201,16167412831936721632,16162918649833721983,16335366128226299421,3738219622713495054,18305178700309901326,3106951776978206992,63557132709376046,24080]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w253,w0,w1,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w5,w24,w171,w522],[w258,w0,w1,w25,w2,w5,w24,w171],[w446,w0,w1,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w187,w5,w24,w171],[w0,w1,w2,w187,w5,w24,w171],[w100,w0,w1,w25,w2,w5,w24,w171],[w100,w0,w1,w2,w5,w24,w171],[w0,w1,w163,w25,w2,w5,w24,w171],[w0,w1,w163,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 534 [17430018925425012273,16181041447099391909,12325793536785194000,5439848137272963811,12322779871918600414,11177471510880280219,16359042036473716862,1648393261351321848,10250464207864463842,4570922932374618336,3376958898272181038,16357323585819450955,1215987521514695088,17136266827109163804,2382982610555961901,4481615656352080158,3670683552084701922,5408315041518585315,13249605711177048862,136108565395801577,16163026571307901870,16167392560991626423,33722089543295102,3390663164586492975,18304404657296870917,17634372360189271808,13942931143217242325,17303101875478603764,8349816577254940785,10259092698027685423,3099233422099578688,12623665187775373152,5692571867919108090,10733273304270865655,6849420261698086128,220118623870193167,814877814358484734,9155269727827545870,17906162544024813061,4650657314157813927,5359330847119933514,17359020258140109360,16208513276665000098,6048334776484393184,594413558825219647,4269091462060183119,3319962238962491470,136145996211121884,2022926529572893888,5409688556993778144,4251486786303488080,360596383263342463,4254124966355251477,15901675582591603003,2271311063882283854,1044975772770569860,6982878769775020975,50223592]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w0,w1,w25,w2,w5,w165,w24,w171],[w101,w0,w1,w25,w2,w5,w24,w171],[w168,w0,w1,w25,w2,w5,w24,w171],[w168,w0,w1,w2,w5,w24,w171],[w0,w1,w102,w25,w2,w5,w24,w171],[w523,w0,w1,w25,w2,w5,w24,w171],[w0,w1,w259,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w5,w24,w171,w273],[w260,w0,w1,w25,w2,w5,w24,w171],[w277,w0,w1,w25,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 439 [508630771981893600,9224748348374450430,17338361440258078432,4255355094799933642,1653071467585725363,4255339675853524539,280009457555905308,16407999595427019534,12829716322153799695,12974299890375656675,930471475832131614,16159162724018830094,17632121315846393287,8015032983731822600,16213237942567267842,16787995441769233286,15793708340115400800,16563779413068497640,13963094170852524143,7912283271446529,2173881861560962563,1016949307722106368,16209000424772395264,8002316958769742512,82469989300319200,12686124608671058190,2182941867469970965,12745255850474661043,16479707098689941993,5440082203167109167,16148864887494914062,11217073930104670897,11169027139571134558,16839015348252029327,4967558213740002828,16364097106012673760,3643181409136295940,3377046859202403118,16357323680308731467,1215987518293469616,17136249234923119388,1298583732638326799,5634304265571868193,16221458846263381808,4679486433154502195,16480043633396811235,16480887989600321026,5448794702449974018,94]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w0,w1,w25,w2,w5,w161,w24,w171],[w18,w0,w1,w25,w2,w5,w24,w171],[w62,w0,w1,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w5,w24,w171,w212],[w419,w0,w1,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w262,w5,w24,w171],[w263,w0,w1,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w185,w5,w24,w171],[w0,w1,w25,w2,w5,w24,w171,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 596 [16407508700232462823,16406877219249139202,17656049762379176950,16676437308166136052,14403559336535372722,16839718441528097009,17721970091385291547,3166637472829342248,16148800919096207503,16666435818687110161,16703306655256078097,1514618916064792687,12948103191259101617,2017891955750178419,13970442038195236878,2025544517490311617,3317197998647018240,16149369160230182428,2297748893758001215,18334404329108362992,16221439285792600840,13777847640023752881,2183047877988740661,3330059188961162209,3593923293882719131,12711111698395897347,3797870400545485540,16660195029546995355,11170895720942266806,11428761856077684830,1288799055860937959,13793243479158315,6785603101721277409,432380622733360924,2018423823542452543,16270026733425642383,3115958838942216465,13961411397001370414,1419671942127732977,3124109469797114305,12747914703937608734,13290011960543916514,3534763735474417897,2158037520157294139,11609700275284205441,12892033190526455355,16338180998504255970,16407182160727835181,7970014585672819381,2446547589071890864,13321998009035207457,7491824944395874276,16079471362278827583,1215709797322337041,5457226835587084773,5840593744580307376,12808534556507892145,215665779447697385,4255406944393510543,2517826604306465790,4261750222808563532,16379199392613863774,496260303781240307,1023408594978049851,11226333581765811099,2018174051708157375,3996394102975475]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w175,w0,w1,w25,w2,w5,w24,w171],[w204,w0,w1,w25,w2,w5,w24,w171],[w0,w1,w25,w2,w5,w264,w24,w171],[w265,w0,w1,w25,w2,w5,w24,w171],[w49,w0,w1,w2,w136,w5,w24,w171],[w0,w1,w2,w136,w5,w24,w171],[w524,w0,w1,w2,w5,w24,w171],[w525,w0,w1,w2,w5,w24,w171],[w49,w0,w1,w2,w5,w104,w24,w171],[w49,w0,w1,w526,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 419 [3596603565750286563,11183453390569904926,2585944262347600686,2450237966896849710,11178699503000875647,837277078558282078,5404337049340713822,2158320125565252366,12686160745799661666,16479164779564233699,16480607421513064980,13992091066410152688,16407260814248985588,5641621780923543829,9299354056789373807,16839064128664899807,12817295302014971919,18314818156905039081,11196093742957223942,14493110387373883566,14974076914441002481,3100445336206576048,3106624710289267806,2158036767566193470,1023107725462200290,16268073998403440176,16008890392193945138,16289837494837768226,805623041276714513,3954207937021796686,4026274142200457022,2176329395998810286,11390979556613611537,2176048067657545191,17503043082943246311,4648895551094617948,3099233422099689951,7850902126060494688,12464221264039890688,3750996250919632947,12674080305146902542,16419031579718516336,3653519225563323888,8063095744535344654,359751537446346240,16159443305863811040,8973244080131639,6440431102]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w0,w1,w526,w2,w5,w24,w171],[w49,w0,w1,w72,w2,w5,w24,w171],[w49,w0,w1,w2,w105,w5,w24,w171],[w49,w0,w1,w2,w5,w23,w24,w171],[w49,w159,w0,w1,w2,w5,w24,w171],[w49,w80,w0,w1,w2,w5,w24,w171],[w49,w0,w1,w2,w5,w161,w24,w171],[w18,w49,w0,w1,w2,w5,w24,w171],[w62,w49,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 257 [16725808152725429761,16072925406937211185,6982878769775021361,7927099367364647400,17285024358170048481,3459014643590757906,16145730111157796355,16397047351510900274,5755984594904083988,18438049127400033792,14844075347552625584,16158383089211292641,3326908953138335256,856051351631567072,207449248274309598,13179726097591373310,3593815102253119724,8929712335825726655,3319381516466703150,12745412281914759143,17357208439162581683,8710296899399259165,8151075795249295678,16217023346347242703,278687607645404797,3449811054821964558,7124796813005422096,26558853659283425]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w419,w49,w0,w1,w2,w5,w24,w171],[w49,w0,w1,w2,w262,w5,w24,w171],[w263,w49,w0,w1,w2,w5,w24,w171],[w49,w0,w1,w2,w185,w5,w24,w171],[w204,w49,w0,w1,w2,w5,w24,w171],[w49,w0,w1,w2,w5,w264,w24,w171],[w3,w0,w1,w2,w5,w24,w171],[w13,w0,w1,w2,w5,w24,w171],[w11,w0,w1,w105,w5,w24,w171],[w11,w0,w1,w2,w5,w23,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 319 [12844793195702455899,2168174799797661925,16730712614823716911,18336934947384714677,2010909131293790467,16240228114312014638,16226717071372771632,13538208684298658144,4908344555654938130,1531750599775740593,16407017930370022928,3678942877297270544,1025541012185135329,16248126405540188640,18319462486514852128,1787663059117924610,16730659541300949518,16478776457091677719,1239365100493385887,5409261082339697848,1859720653145366859,16410801628547781134,3111457275624951855,1938851732732571873,16232114560054861297,503887517344510031,10264143222311154913,3885155126994854771,12675132757944697086,143678744312720912,17575120002081599720,17286906723080136668,4526034191303028240,2154864767775133486,16285295605351058608,16141461887953727519,3657051907612180]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w159,w11,w0,w1,w2,w5,w24,w171],[w11,w0,w1,w2,w185,w5,w24,w171],[w204,w11,w0,w1,w2,w5,w24,w171],[w3,w0,w1,w2,w105,w5,w24,w171],[w3,w0,w1,w105,w5,w24,w171],[w16,w0,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w105,w5,w23,w24,w171],[w135,w0,w1,w2,w105,w5,w24,w171],[w159,w0,w1,w2,w105,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 402 [16270946772465873121,16158386880827694651,16223089940387986968,1460260688758017569,1292501130276048126,11399752053312129790,9083795507118100450,16297994772903374360,9080154054085996991,1155914099846971107,914477088750624782,3330260070202401678,2175625021985010335,1216849314446095072,17502023968741002416,3331008065916052765,230899500013450032,4521256561675206883,886699922517255470,265748594171970531,3593891310756778463,1288924844068770110,3595475475135324593,3449825603707658558,16169362974718296338,16264558597944566195,1976526084402540550,16077352460852658686,4210763606927489105,2160128989951915806,2158946330528848821,3581455847216112581,146119614451816750,12962237145938743775,1220494938495386593,16142024881852846320,4674842930326813178,17554469373582803168,27548379801449757,1368533213132817662,2164121320748670993,423688017745076292]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w126,w0,w1,w2,w105,w5,w24,w171],[w126,w1,w2,w105,w5,w24,w171],[w80,w0,w1,w2,w105,w5,w24,w171],[w80,w1,w2,w105,w5,w24,w171],[w253,w0,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w105,w5,w24,w171,w522],[w258,w0,w1,w2,w105,w5,w24,w171],[w446,w0,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w105,w187,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 500 [229684560164814337,230493042980152110,1220440719285420848,10234727025934020097,16199007753927005411,7052411745440156050,3739718450648845873,2157758644442154510,5052473498154316598,12745291383476810464,63963012551085569,1009021683739910171,459893888222899721,1014119230049487118,17276342730964730112,1153174452442323714,10583686067978757726,2159916246609477833,7521538242980570742,40545652683431742,6958244071813923302,7052423942765345822,2175906724477668923,16581687999844785015,2210051589389979163,5635799594881364707,2157306689966355168,16263592466087784694,7856195374348447235,3499261738947911259,208060589911564382,11385629892557463664,16230980630144803652,16148530704548306422,16357089456431259193,2158193849888072609,3851104557416375111,6787740124794904590,16069415349713522233,16297987056790013553,16221439268544729360,16374547161353494097,3593929256438290928,1022846744525675278,2176048471350476315,1958504060208298720,711901012171415710,445578079360649198,4501042361061540862,16183436706375474672,16192443905632312824,1990029944541355504,16205954714134475231,503442355]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := [[w184,w0,w1,w2,w105,w5,w24,w171],[w184,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w105,w5,w527,w24,w171],[w337,w0,w1,w2,w105,w5,w24,w171],[w129,w0,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w105,w5,w24,w171,w528],[w321,w0,w1,w2,w105,w5,w24,w171],[w0,w1,w8,w105,w5,w24,w171],[w0,w1,w2,w105,w5,w161,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 563 [121843935549083616,7129655470345689998,16143185797595427040,16152192988248284659,16161200217569893872,16098149801313967600,3317325397596436353,7728325080691963367,5095262984075610116,16090939081982438192,7052406176228509009,17343334737450753807,14419958117120911389,18411242939695858143,1041422337333791005,10511149960654938827,649523158688391602,1953155956227553550,13597747222319989175,4500382315073926369,7574475910445772315,4580293990551678491,10511226020231184864,224020820162973192,7633906925487993118,10511157988746265128,1951767143910343609,16230499573166059825,2003664095610273985,5841417404193236763,16509652946587279662,17573397718866440465,18303721495751403805,16585354339820824067,16169611950979178496,16234914880851828895,18167066663501959168,16388057947346087982,648089414767160918,3667356223975530011,2184774813771687726,7941169719333544721,2175758817715899184,3683384720858618651,10511245059912774112,16262632327175945854,639987930853154290,12817722699160183310,13214088034432458229,16596009818421883365,8192864873658654320,16551257176520137534,16221512165093269937,16069967664749011042,11664099729674302113,1953205449011568244,1031863481137184785,13848188018871180827,1972822979140787696,12267272184649475870,11664071978873957183,16262756381879624119,18310244798506109603,2016488840274769410,190]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := [[w18,w0,w1,w2,w105,w5,w24,w171],[w18,w0,w1,w105,w5,w24,w171],[w62,w0,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w105,w5,w24,w171,w212],[w0,w1,w105,w5,w24,w171,w212],[w529,w0,w1,w105,w5,w24,w171],[w419,w0,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w218,w105,w5,w24,w171],[w0,w1,w2,w218,w5,w24,w171],[w0,w1,w2,w105,w5,w63,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 631 [11664096673077854698,9289308556025818747,3524741937454530794,3320252069217153258,1054070904353852934,8838167629522706663,16232132666033049111,12545517700822736465,16074360755861970707,5363587752192843425,8192312786416439527,2157471775337931038,1950201436288704902,1950464886583529755,12732202873245015537,5337076836586201361,13813068904976485089,4054929105137167,3314093385285034086,10439359676780774634,2167832511476818656,7413820504033596384,16693142750075155683,16865443428279652687,2171032601011070832,12280810691591295457,13398458747201416756,2166708277617565171,16099866458160377398,12760982506545494369,1577131436739203505,6565671119127384506,16374546062459139299,11521187640312012272,16400735397036629488,1946081094695052138,14551164111011328736,10247632792975516160,16577197044041137691,432383009126768242,2196244308214822414,12820092645705627882,5849628229202256609,1238185543262594321,135402718079484176,7633895748435688254,2157482643013177008,1950373103568793640,11736716710129594624,16225996642148525402,1590298850890015152,2157699271119417627,1289456144126516187,1129860004632965553,1695698845430442780,13105772364981804676,5854265616862512110,2157761095710074901,1045594774856329338,7646531899476868742,6820228704432689120,21985676097597920,873117798423555592,51032081120]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := [[w327,w0,w1,w2,w105,w5,w24,w171],[w352,w0,w1,w2,w105,w5,w24,w171],[w352,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w530,w105,w5,w24,w171],[w106,w0,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w211,w105,w5,w24,w171],[w0,w1,w2,w105,w5,w24,w171,w358],[w328,w0,w1,w2,w105,w5,w24,w171],[w362,w0,w1,w2,w105,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 508 [16072814020366700059,8043906182674493889,10204905085421161130,3316304874859150875,10377104649840427723,8205281315794948320,2162257800806203913,16076623484560388322,2157699889594499249,16265033643705995308,261083471090155567,13969948207018411022,3097918824395775491,2157701274401638122,7931929788480413740,8135871602696442872,16744638686994251656,3317430394448416178,16141743655075315944,5755716735888191435,16585383041850802450,28710886483320832,64773313096388097,7930839931876925787,12745264040001993472,16180340481624575490,498257979216289843,13835592615653671182,3316304357064006415,12336204026210368179,16551680667451005742,5621389928826281456,12689766069271912219,5196573750143868676,11664798243996361136,16158382604426567451,3692418822648740514,12722136103761514011,17415426013032156661,17356837792366963741,5328568074892206249,16405520474769056272,2162216132996579332,4378026252169124635,3322282387288817678,1026189454452306147,4133797470024372448,16069419004112134718,2383779889525425537,2171045349813457166,2158074019731886561,2179673908430758380,10239828999581331680,16264444574666175712,17014020706265693703,40475]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := [[w0,w1,w2,w105,w262,w5,w24,w171],[w263,w0,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w105,w185,w5,w24,w171],[w0,w1,w2,w105,w5,w24,w171,w174],[w175,w0,w1,w2,w105,w5,w24,w171],[w204,w0,w1,w2,w105,w5,w24,w171],[w0,w1,w2,w105,w5,w264,w24,w171],[w265,w0,w1,w2,w105,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 670 [1153783927078281952,12889335191464508462,47320713438248706,8504516960855072246,1224130337426739302,1014688779411318193,4403946684274836454,16221562413899390454,135419267364175456,6981055400160660996,1644340623775306030,1036690893989158497,16072890635562504671,11321469189089028305,13533844289849844144,1036637352876729057,4477107093909880401,2170937459114800368,16578047246294983136,16262707279192252850,3739413899604270871,16253739069108597505,9358246621310828065,14780235297610800630,16221439557124599835,1946045223089709569,6638426914033099191,5843950162265578994,6981055090507275038,10800527286370106907,1017238350896953059,8655340944452465634,12186161018882064863,3594399367205776907,3739463351524319711,17418285323373976382,12759231082073374237,16275785723057943777,16076564369717095989,9087687217280824785,3682567624232993507,1949549434591448603,4475203854311482126,3339387367160950835,12916248131852670435,1955380403653173035,16297988156464160526,1289456239070040336,71524799552610737,13322174424417362352,1990061045428453601,16086325156625741598,1972824783860763361,4490390172550164750,13087212145905603041,9358246603862523425,1288615889120796153,17418691005062898222,12759231083147127581,1072340616624338145,3676029883622942254,670757836788995558,2158316792624050219,12889616710870506430,16605025599055357153,2159157291634319797,12673615228154279662,1089298140758405056,11460507076056445407,3815075821537911566,3667723528826657550,279819208268899726,12817809215473191503,16370128420680373472,1577172884619403537,3335790]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_13 : List (List Nat) := [[w3,w0,w1,w140,w2,w5,w24,w171],[w0,w1,w140,w2,w5,w24,w171],[w0,w1,w2,w105,w5,w24,w171],[w14,w0,w1,w2,w5,w24,w171],[w3,w0,w1,w2,w5,w107,w24,w171],[w3,w0,w1,w2,w15,w5,w24,w171],[w0,w1,w2,w15,w5,w24,w171],[w3,w0,w1,w2,w78,w5,w24,w171],[w3,w148,w0,w1,w5,w24,w171],[w3,w0,w1,w2,w5,w23,w24,w171],[w3,w159,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_13 : LevelN true stop_T 9 stop_d_9_13 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 336 [229687089451399651,7927201750755304318,4458649637293329921,16370025009884889214,16095432899469377140,6953638028329912305,16377887461602951856,2157236255465567233,16131645320801148863,3667672716275826417,648080616947712048,11488932506917351027,1953259301969468301,230494685297377763,4578033145762149347,12740651876122050188,18326809436905964270,10367710617568927746,11483617404994911744,16221457751047671298,1233489186439168095,11807520852017887,1386689996919997151,16751174195819503726,17431262501624360451,9417845331286569005,1144269348205921806,4603556679905938944,2809694089763634784,16379168324248989665,215736795203120626,16243920974180678369,16216899926177881591,18226349034270752783,16270943327857017825,16153870915989478971,103564275920411]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_14 : List (List Nat) := [[w3,w126,w1,w2,w5,w24,w171],[w3,w80,w0,w1,w2,w5,w24,w171],[w3,w80,w1,w2,w5,w24,w171],[w3,w0,w1,w2,w5,w527,w24,w171],[w3,w337,w0,w1,w2,w5,w24,w171],[w3,w129,w0,w1,w2,w5,w24,w171],[w3,w321,w0,w1,w2,w5,w24,w171],[w3,w0,w1,w2,w5,w161,w24,w171],[w3,w18,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_14 : LevelN true stop_T 9 stop_d_9_14 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 341 [16595261455082377699,3593891851702554162,16257437132357888270,6880937417602105535,18304846731178745345,7016377389642670349,10378262091959002081,16025409532988150041,17057325789024464301,13043233537202756920,71718463665074412,6930464699058961938,9164288573155389131,3310601795994022377,9862544178090664048,11418892330201231585,5805106515321807217,14979410451944156693,16162965024505071200,71513224627723801,9214482348089677792,6593320387745119761,8006827627790787342,8110954023392589031,16551292672997760366,12545875716850413179,16126206291797256423,4587600791840011010,5769089915738721966,13331463376479792661,8496617933959684844,138098857776439662,4675089225595407277,4749806646189326561,1946363197218369044,6127708120915276590,431801211515992801]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_15 : List (List Nat) := [[w3,w62,w0,w1,w2,w5,w24,w171],[w3,w419,w0,w1,w2,w5,w24,w171],[w3,w0,w1,w2,w262,w5,w24,w171],[w263,w3,w0,w1,w2,w5,w24,w171],[w3,w0,w1,w2,w185,w5,w24,w171],[w204,w3,w0,w1,w2,w5,w24,w171],[w3,w0,w1,w2,w5,w264,w24,w171],[w0,w390,w1,w2,w5,w24,w171],[w148,w16,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_15 : LevelN true stop_T 9 stop_d_9_15 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 349 [11392383359749116129,16211828008676630267,1301505155150766129,11417825601204118398,16851830876402209514,3361628426359463735,12563729048235892381,11327483641298173927,1346824430821827006,7137674357598404193,1144211594043646238,16090906139497143904,9085748842218876418,16573578639977852333,1217679432627512944,10237580142579880671,16239523821769593567,1590088297384636431,10367688947631722750,16364692503905902065,647981689437641747,2218886131217326421,1239365100493389281,6562041918177667544,16070248758223311195,143571690332233201,3233960144925695645,16086327809071374702,1939316483784842993,15196849595707633137,18308627889275167722,1158571754169491459,10178003267970000622,1046263239708407940,6984996057570506465,17358489799222582918,431883695043228957,12695617792564441571,2885767018222]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_16 : List (List Nat) := [[w148,w0,w1,w2,w5,w23,w24,w171],[w135,w148,w0,w1,w2,w5,w24,w171],[w148,w159,w0,w1,w2,w5,w24,w171],[w148,w253,w0,w1,w2,w5,w24,w171],[w148,w0,w1,w2,w5,w24,w171,w522],[w258,w148,w0,w1,w2,w5,w24,w171],[w148,w446,w0,w1,w2,w5,w24,w171],[w18,w148,w0,w1,w5,w24,w171],[w148,w0,w1,w5,w24,w171,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_16 : LevelN true stop_T 9 stop_d_9_16 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 309 [5849597722872516576,16041047375987106018,10817120050658290400,5899463717620473678,16316873467613821332,9090060525395829346,10800597461941681699,16159162032254887422,18327449622971146368,16529020427830026240,16186269057003105789,3779047005547265630,7854580041943528363,3885122013410037419,643667209688899499,382303400024367374,5841238994005986896,71598960266898478,4613624736067494371,16528667902018076640,16581674453629480436,5994821289257329493,359737136307700990,4613624750004907747,17204563794302258912,571608821704932866,16333994975639429966,16104290363297078791,4473454527008308498,1075303110101373715,11392109992244365287,16646991110692828023,3311237738478648861,844785]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_17 : List (List Nat) := [[w148,w0,w1,w2,w185,w5,w24,w171],[w148,w0,w1,w2,w5,w24,w171,w174],[w175,w148,w0,w1,w2,w5,w24,w171],[w204,w148,w0,w1,w2,w5,w24,w171],[w16,w0,w1,w6,w2,w5,w24,w171],[w0,w1,w6,w2,w5,w24,w171],[w16,w0,w1,w2,w9,w5,w24,w171],[w0,w1,w2,w9,w5,w24,w171],[w7,w16,w0,w1,w2,w5,w24,w171],[w159,w16,w0,w1,w2,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_17 : LevelN true stop_T 9 stop_d_9_17 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 425 [1019432968837536546,2442383536567217862,2512732606604240158,17068118258098769440,2445104831335506462,3954743411330179938,2512813094336397822,2603889061328584227,2512813248875717566,14331574753092304469,3701440900881068526,2228400161545204194,2297607875425515554,4534141925455953489,16113357551521817190,5756193915475469858,9102177423564766800,16348398635171581676,8227499614561775647,16082617118093127907,15901703306490034210,3311644282114609518,16551342105631580050,9115819672989679233,4264588004166741989,4268074011006464798,5637419178777317176,15856876310887952092,3313843243798227758,9817526571565768674,11197833163816579807,13275269789316670363,3718587005598167294,12912921563416819867,16999696848411115065,3450603931374081507,16517895164128460368,4225480270811181887,3826682228519707733,2512907362678017109,13050054385090910125,16514279490246985054,9358964176102614400,2176459433153615448,16946536211235530053,16762093378012702142,9503768385576742486,5828623293856547582,158]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_18 : List (List Nat) := [[w159,w0,w1,w2,w5,w24,w171],[w393,w16,w0,w1,w2,w5,w24,w171],[w16,w0,w1,w2,w23,w24,w171],[w80,w16,w0,w1,w2,w5,w24,w171],[w16,w0,w1,w2,w20,w5,w24,w171],[w21,w16,w0,w1,w2,w5,w24,w171],[w129,w16,w0,w1,w2,w5,w24,w171],[w16,w0,w1,w152,w2,w5,w24,w171],[w62,w16,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w20,w5,w23,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_18 : LevelN true stop_T 9 stop_d_9_18 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 315 [16781521516781973051,5598792573758204000,3333474357162139710,6164885489722973789,1739197726342505745,16365654153229295374,16361293887763779647,6779044430880104265,17357381225488992992,14101018111947039225,1016725959435374560,16221457779160826080,4575107474152153292,2300973143600009455,2214964936862477808,7286268191559314234,2375911263338112181,12411358593757676011,16407017988613481132,16505388138820133056,5993716123534513184,3665681964354941157,6264141158603238902,143653318850381310,867223213589813216,1383704265193585614,15892657932857304446,16240281450541091886,12673344777498968351,1743701271982579216,18368817278447694606,8933752873128289547,575986954477318974,16505130651048866273,18303086166640824447,4284579320560869888,1072575831426924654,582238]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_19 : List (List Nat) := [[w21,w0,w1,w2,w5,w23,w24,w171],[w248,w0,w1,w2,w5,w24,w171],[w64,w0,w1,w2,w5,w24,w171],[w16,w0,w1,w2,w5,w24,w171],[w0,w1,w319,w2,w5,w24,w171],[w0,w1,w2,w208,w5,w24,w171],[w0,w1,w208,w5,w24,w171],[w0,w1,w531,w5,w24,w171],[w0,w1,w2,w5,w188,w171],[w135,w159,w0,w1,w2,w24,w171],[w135,w0,w1,w2,w20,w5,w24,w171],[w135,w21,w0,w1,w2,w5,w24,w171],[w159,w0,w1,w249,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_19 : LevelN true stop_T 9 stop_d_9_19 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 464 [11055839444022984930,16158396359812723423,13262603030215168655,16409202650898981859,352422318129953640,4295890749318263024,219801368102437374,806952504461364543,434003757601731295,2158315341946728491,496132726607249509,17131745639588619294,4557227268643950133,15888192507440149231,2178389698751227358,2180367093889180471,5640675317741063667,14064162072116198971,1028243452547436091,1005517536221231995,11755016316969581381,4009091055296424559,16469961877743355427,16078891714721495841,16079869591553519154,14864430672640880434,7124210525240620978,12894653449221824783,16444633314334028723,17560067639310618416,17502027477663024173,17370237932651220752,18100499471868918544,17554539521777747707,2181497391842308961,7183877882796842635,17168538021996835300,5756519735314563807,7930244391001523264,12551165083044937956,16078945470536037087,13034111174567668786,2297438539733672626,16293462721869017584,12709125235602944559,1025428889060450531,3327653110953862502,10242982026515533350,3092264444905210591,16734814707973525678,14658655935195979267,14660393208374510303,16718204047418462974,3291403030018]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_20 : List (List Nat) := [[w0,w1,w249,w2,w5,w24,w171],[w159,w0,w1,w2,w164,w5,w24,w171],[w0,w1,w2,w164,w5,w24,w171],[w159,w410,w0,w1,w2,w5,w24,w171],[w159,w0,w411,w1,w2,w5,w24,w171],[w159,w0,w1,w2,w5,w24,w250],[w0,w1,w2,w5,w24,w250],[w159,w0,w251,w1,w2,w5,w24],[w0,w251,w1,w2,w5,w24],[w159,w126,w0,w1,w2,w5,w24,w171],[w159,w80,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_20 : LevelN true stop_T 9 stop_d_9_20 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 437 [16560864916045520221,9362052202300644865,1022895389951286542,3310291058958544477,2368718067298295956,9437344827265384931,613325740271973296,16158507409038279408,3310961169379747169,18325410629424171956,581772493949493277,14631635455028954115,17325493099336753182,15371595167076238381,16510441427195735689,1006000920830950992,14867598327811153490,5657049484325379647,16442064883520763877,17055202041665552613,18303387411704336543,16786092245305424640,16554670722849779186,16745559827178996399,17359305280921843440,17874349375332340781,4840953847678039085,9430553574983500513,4282707944022205774,4054428317757952479,12777520773757083871,16120338353973818349,2368813106441155410,9362337468402241015,1006309185319467076,6666596206381293426,1048697156264713006,3310401135181251295,1005403208554703028,6774513373439069826,16442093463740367592,17460256873782783488,16070565302477212604,8443670840648528898,5211473468494192863,11902438467006581726,2368754925471589451,16124344557817376248,2183492514257696800,16410571958712463584,16266443170977280273,8867304043320311919,71500037303705518,16081815509156361185,16158379257262641490,13697664104883164238,2920341472]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_21 : List (List Nat) := [[w159,w0,w1,w2,w20,w5,w24,w171],[w21,w159,w0,w1,w2,w5,w24,w171],[w129,w159,w0,w1,w2,w5,w24,w171],[w159,w0,w1,w152,w2,w5,w24,w171],[w62,w159,w0,w1,w2,w5,w24,w171],[w0,w1,w414,w2,w5,w24,w171],[w0,w1,w2,w420,w5,w24,w171],[w532,w0,w1,w2,w5,w24,w171],[w126,w0,w1,w2,w20,w5,w24,w171],[w337,w126,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_21 : LevelN true stop_T 9 stop_d_9_21 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 397 [16178106274002522080,16080631244432400512,16182891364973945426,4258995719804821583,16519219199485021198,16168169937182974060,3310956019713237120,5773579563658829830,743902278528982974,8903066763299513790,215619194781347854,4984917309811355617,18302804677389841121,7124428556033843475,16070811965874245121,1368562479024461138,12686212573395206112,8061728098057709503,17501380875112271360,3105793039745013037,1009654168960545566,16695937510132092459,3310258040283456176,9611490159349329974,5071861725922336379,13214369978096288227,17429696242668215815,16144889523517756973,244899705742626402,7161531885215231491,17524033967430895207,7737992500062955053,16609291347695821662,1045976998943395384,8867173736596049539,16743825862016338043,135524766574569393,12572764099983604526,16156151222294826976,3316443732587777632,868794024283471974,8912225296004341790,16226717401066705182,16337055051254861463,16243934710270517442,2812657626702023]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_22 : List (List Nat) := [[w321,w126,w0,w1,w2,w5,w24,w171],[w18,w126,w0,w1,w2,w5,w24,w171],[w419,w126,w0,w1,w2,w5,w24,w171],[w126,w0,w1,w2,w185,w5,w24,w171],[w0,w1,w225,w2,w5,w24,w171],[w0,w1,w2,w56,w5,w24,w171],[w252,w0,w1,w2,w5,w24,w171],[w80,w253,w0,w1,w2,w5,w24,w171],[w80,w0,w1,w2,w5,w24,w171,w522],[w258,w80,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_22 : LevelN true stop_T 9 stop_d_9_22 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 448 [16554215041757027889,6617527215137284928,4387264567450865678,16072841168880328491,13262592989203413602,3098756210797444837,6962539956310577518,1289860051005993238,16077305861316385166,7737992500082513762,16800148415387146030,3312840843595447830,6561340079267178998,4063055134597310811,16806871408764128014,3310674728625628598,3873392792107540886,18308505502551721022,14981749803934682114,17429086877317771953,32333536135496493,8277381980870505183,3312928250337092274,6281941243755783735,424104085138669664,16103600151501747892,16097961695672514162,17850424900405913714,17573061325917759277,54864332709709341,16072794064908398089,7450205986190527602,3312839392368564486,3312931950777231831,7173786021861058279,9288590596620850190,9779479628359382968,1004816125727008696,9360649711454646674,6166006230618695137,16262071018299346555,12745476314381783792,16261106390605434388,1228920714823594111,1612817704261092063,1612815530657252350,1219102406879479294,4688779024034436606,16214645351811858656,13033523355244690949,1405931491529014802,3310674634135887886,16143151287531266327,1218557394924187283,4094]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_23 : List (List Nat) := [[w80,w446,w0,w1,w2,w5,w24,w171],[w80,w0,w1,w2,w20,w5,w24,w171],[w337,w80,w0,w1,w2,w5,w24,w171],[w80,w0,w1,w2,w5,w24,w171,w528],[w321,w80,w0,w1,w2,w5,w24,w171],[w18,w80,w0,w1,w2,w5,w24,w171],[w80,w0,w1,w2,w5,w24,w171,w212],[w419,w80,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_23 : LevelN true stop_T 9 stop_d_9_23 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 326 [4482756061663981793,3315196760901558240,6787456112700436448,12542771115425929440,17501114459017311712,8277338928434956077,1009384691606097412,337785413501416159,16820383723096193534,2196470808059468544,10944135091133168401,16225953917385444366,904678510407377595,18310196510111031726,1649268334634347281,18314941332423836849,3315197225748814594,1009352660874354523,6354004789470059366,6610769191944326747,17358478125024075563,6583701844396857133,16334573327771361262,3116028385471361302,17371200347753343275,11064801016198293549,1617600536398260497,7052519235741717006,10439431341310324376,12745599459650508030,1246987911413272800,16831673613938033375,279520229584387610,5648006417432310505,1052015884830139057,13094665503931162655,13290930771793018517,7958668744364962021,6606380293714515758,94550363888675134]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_24 : List (List Nat) := [[w80,w0,w1,w2,w185,w5,w24,w171],[w175,w80,w0,w1,w2,w5,w24,w171],[w0,w1,w322,w2,w5,w24,w171],[w0,w1,w2,w189,w5,w24,w171],[w0,w1,w189,w5,w24,w171],[w533,w0,w1,w5,w24,w171],[w253,w0,w1,w2,w5,w24,w522],[w253,w0,w1,w2,w20,w5,w24,w171],[w21,w253,w0,w1,w2,w5,w24,w171],[w129,w253,w0,w1,w2,w5,w24,w171],[w253,w0,w1,w152,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_24 : LevelN true stop_T 9 stop_d_9_24 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 433 [16798674649519088025,16149695488320399288,16194996904747920919,11522757369278832276,16241702305720634930,1184421417796436472,16793372215712341790,1650919023711228031,16361299261488652046,3706995426261188112,3595186674081926827,17343332136788118861,1030020594764851245,5570297010399678029,13453278978710930143,4256710524326509114,15479749650511247267,16115204042767478262,13456055158816091266,16134196206795677610,10583297965523095426,11666242313497857600,7882305263032767199,5421031237573962270,15208167419935925747,3311467219508917974,5408335749162421065,10583281306548792685,8074923934731392727,6793394144227362558,11037742487668934119,16460094668110045155,16479482605111369216,18035666001184291511,16181060139335002157,12327190809955820720,13322971373374319361,16487936289966985194,13612906037482139904,3362864736754775018,1218992888639040324,1030496018124009131,18066159878585338640,10439500875401254957,13106798591261576713,16488492681522098154,1246737807010223634,12713627995211910477,16480521373038278372,18308840156971275873,1501059738199018764,2058953245894313726,12795535417196327950,16216334894307873770,70236383604799]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_25 : List (List Nat) := [[w62,w253,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w20,w5,w24,w171,w522],[w21,w0,w1,w2,w5,w24,w171,w522],[w129,w0,w1,w2,w5,w24,w171,w522],[w254,w0,w1,w2,w5,w24,w171],[w0,w1,w152,w2,w5,w24,w171,w522],[w62,w0,w1,w2,w5,w24,w171,w522],[w324,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w255,w5,w24,w171],[w0,w1,w325,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_25 : LevelN true stop_T 9 stop_d_9_25 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 389 [1015014295292952801,1014205045641522708,9214679628874945247,18019198981035798000,16148498785975216429,1144391472444014098,16296554544270736896,16298773551983222965,783820123599875568,3521868648852481470,4476595484524146912,18311319481350242272,3102420552020526595,17338824635101261793,16070533295784009280,16557631431474348450,15807667690538403969,3593943902250270814,37968400461520930,12961955869047664863,2413900481752499424,3521868649010895614,18303332457819009253,3521868648849334529,1306008746188583136,17325404117542308350,14044599653474777645,6925994227625656805,1359805930113359579,16192378129587642940,5827993127138419333,17447497949282099982,16442106357623101213,6130217259903757858,16748415221132709505,2223940381015179954,3634931779648024019,3711774281432572466,9434430590405238094,2369753269843398130,7091531082166563426,16528456246733216648,9574849493113464497,8064787074]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_26 : List (List Nat) := [[w0,w1,w2,w256,w5,w24,w171],[w0,w1,w2,w257,w5,w24,w171],[w258,w446,w0,w1,w2,w5,w24],[w258,w0,w1,w2,w20,w5,w24,w171],[w258,w21,w0,w1,w2,w5,w24,w171],[w258,w129,w0,w1,w2,w5,w24,w171],[w258,w0,w1,w152,w2,w5,w24,w171],[w258,w62,w0,w1,w2,w5,w24,w171],[w258,w204,w0,w1,w2,w5,w24],[w0,w1,w534,w2,w5,w24,w171],[w0,w1,w2,w535,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_26 : LevelN true stop_T 9 stop_d_9_26 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 372 [11827080043756138251,2177865581505946423,3310834407714222818,9287018941940687482,2918862214474380261,4491757570699176790,5697596380862680795,9647929852327567893,14448359242876404750,16556613308374745573,13900407728710692481,16083200885809591269,16203445563956279698,2166759247598063170,6498114691873779275,2297039092654944482,2336817618122146288,18312531243550056446,2526002220505113345,2639917583400482318,1034318143314351918,16288082807648677409,16226717032452088303,16802787401531646304,1872960749008150801,1014257870756707851,18326851208634671839,2395881333812965123,2283572614329078526,16275458464649450254,14980406115590779039,17188167057569750657,6130981436434357988,1008308140412642529,16443569450810474059,136372644947748020,16389408340364289070,568630038623825394,1721266822621881390,158]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_27 : List (List Nat) := [[w446,w0,w1,w2,w20,w5,w24,w171],[w21,w446,w0,w1,w2,w5,w24,w171],[w129,w446,w0,w1,w2,w5,w24,w171],[w446,w0,w1,w152,w2,w5,w24,w171],[w62,w446,w0,w1,w2,w5,w24,w171],[w536,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w20,w262,w5,w24,w171],[w263,w0,w1,w2,w20,w5,w24,w171],[w0,w1,w2,w20,w185,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_27 : LevelN true stop_T 9 stop_d_9_27 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 331 [8350996425469874144,14618735291411262151,13911584400849371882,13031337397977834,3367828322548649475,6826334425213876448,16154055819227608288,49059173710816439,16213800901855612419,18303086149343510607,16154658454105905939,16150750596497989696,350745171400200383,16081795777613923086,22484591934573986,16218023015531741438,8613188064265500806,6811147440920993400,8979633054714566119,6921583752044953486,16334802286556455647,3312026423579028576,7039934779800143371,5649011370208145020,16335717916542250539,2463013707104530017,1009345910021623307,16301673831757196786,16577227629063825010,2832726927816402800,2514735916818382369,1018139310596956350,2978448265548286795,12425680256917318398,2503627636414145182,196128]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_28 : List (List Nat) := [[w0,w1,w2,w20,w5,w24,w171,w174],[w175,w0,w1,w2,w20,w5,w24,w171],[w204,w0,w1,w2,w20,w5,w24,w171],[w0,w1,w2,w20,w5,w264,w24,w171],[w265,w0,w1,w2,w20,w5,w24,w171],[w0,w146,w1,w2,w5,w24,w171],[w147,w0,w1,w2,w5,w24,w171],[w0,w1,w537,w2,w5,w24,w171],[w21,w0,w1,w2,w185,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_28 : LevelN true stop_T 9 stop_d_9_28 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 338 [14042421421689534690,12889062108734300394,720056639626948134,2811088568185736743,13249039858983427918,5623776773502187235,5623794365688232930,18314673764429980203,16192106159122596608,18305793422020309055,2336840921535341088,1029919130967531278,2369091189241432962,10761701096641510950,16290098548305960523,792927743835680879,14979169036280745644,14618885661400968689,1012161123818977258,16194393451921186407,2360694544157302560,6981173356049360686,839073472685700878,16192096658019532321,8299560386677338287,16168192239914462704,8073444360870616928,4882710414187749326,4954768169760417408,6967041411531333424,3312330315802736128,16654024863572483980,1079472169604615741,445278997072831334,8854370430335673059,16683647131750295566,1079472483702648337,7795164592647825510,1019432968753647845,2172237927669164998,35999234727612389]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_29 : List (List Nat) := [[w21,w0,w1,w2,w5,w24,w171,w174],[w175,w21,w0,w1,w2,w5,w24,w171],[w204,w21,w0,w1,w2,w5,w24,w171],[w330,w0,w1,w2,w5,w24,w171],[w331,w0,w1,w2,w5,w24,w171],[w332,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w335,w171],[w0,w538,w1,w2,w5,w24,w171],[w539,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w540,w5,w24,w171],[w62,w337,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_29 : LevelN true stop_T 9 stop_d_9_29 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 404 [6837045762118775013,2480985737439986558,2372203920197665503,3327529963481128718,5631477547826077472,15194949803041604319,3738598256121609808,1017851099906981564,14042098638484847804,16502312786808868440,16480968928900669630,4603335375070307939,17159011833942609488,2370224798732879845,16072840116906959102,5904469105524486610,2158123543771177230,5615364088680080169,14996956063537951006,10511123160014128613,5044569516040668679,16069848282355883358,16560831072336872962,3310773333630393933,9099214301115054653,17575119726146371434,4585782753926531357,7958392718050321562,9880323767053187812,2180279545362842335,16599777744307556575,4259846573999582786,16072849428930027838,4263517120561919186,2513014082032796686,15194967276043034894,16369225229209232309,1760399358460922721,16078710423431297886,12922489371900383792,6128306433528034019,16659674780197248780,10044071561014784175,2198898165353750075,8879709677649493563,864152242010294334,16541289207616641511,207]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_30 : List (List Nat) := [[w337,w0,w1,w2,w24,w171,w174],[w175,w337,w0,w1,w2,w24,w171],[w18,w129,w0,w1,w2,w5,w24,w171],[w129,w0,w1,w2,w5,w24,w171,w212],[w419,w129,w0,w1,w2,w5,w24,w171],[w129,w0,w1,w2,w185,w5,w24,w171],[w175,w129,w0,w1,w2,w5,w24,w171],[w541,w0,w1,w2,w5,w24,w171],[w542,w0,w1,w2,w5,w24,w171],[w62,w0,w1,w2,w5,w24,w171,w528]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_30 : LevelN true stop_T 9 stop_d_9_30 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 302 [13107791840563225525,16442099194902024675,3334712409397616256,16482753041717429221,3413309669895323273,3413185477214147047,16225080836169747175,17863878085835645616,1650288879659785732,1215947085131094526,7147465517754148686,2809695376545853758,12876458062580182497,10871892797219398834,16667359800591470494,18305730600872574614,7967119864271726854,18308333047582363259,18343702718775708447,1445113481619444520,9863077041078668174,2089119449051573784,13245895050131289313,1024710639498780900,16395041899936812621,5570127881110938807,3710485667489324593,3895107963399129931,4066242372003113742,2162040892861336446,5755985337633345763,1490939076712391008,22484072157350654]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_31 : List (List Nat) := [[w543,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w339,w5,w24,w171],[w0,w544,w1,w2,w5,w24,w171],[w545,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w209,w5,w24,w171],[w62,w321,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w546,w5,w24,w171],[w17,w0,w1,w2,w5,w24,w171],[w18,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w24,w343],[w547,w0,w1,w2,w5,w24],[w344,w0,w1,w2,w5,w24,w171],[w345,w0,w1,w2,w5,w24,w171],[w548,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_31 : LevelN true stop_T 9 stop_d_9_31 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 493 [16659066504106413643,3102500241301839494,10760034248727858763,1023413890727607883,6133218654812420837,18323842944183721096,12891675235708722189,4679490727231360642,1098387789961093182,707873315276326372,16456200328960826950,14863251729144496373,6981614260180967133,15556384066664019428,12890110124273578477,16710920825735091424,3311033715500330480,13646715142133702605,792195810009673904,12876460623238427364,19159002969940656,13395310853757149106,16289057430987156978,16794325942380781744,12760641260264349873,7386151366046080992,1983865315991314656,16735769973538326558,1023697255501009921,3918395218822958749,2167971089453810174,1048564144515624935,4818938662435974771,16689795856424232798,17575207690385113119,18157168188203682333,16557561273939074614,2181403594572557746,3811173377082638262,17514194447323291406,16369192895235810243,2180555145790350176,16435131536852826083,1021736771832184405,3495043932389176560,6793120043594286564,4652268925669471200,16144915245054419006,5696555657086725698,3102482501746287551,6319082846516678203,3335728844427380661,12261]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_32 : List (List Nat) := [[w0,w1,w2,w5,w280,w171],[w0,w158,w1,w2,w5,w24,w171],[w549,w0,w1,w2,w5,w24,w171],[w18,w0,w162,w1,w2,w5,w24,w171],[w0,w162,w1,w2,w5,w24,w171],[w18,w19,w0,w1,w2,w5,w24,w171],[w19,w0,w1,w2,w5,w24,w171],[w18,w0,w1,w10,w2,w5,w24,w171],[w0,w1,w10,w2,w5,w24,w171],[w18,w0,w1,w2,w550,w5,w24,w171],[w18,w62,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_32 : LevelN true stop_T 9 stop_d_9_32 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 350 [11664178435369439100,4749241401963720185,6791965559491558430,7367407296927646438,13143162731628880096,16663388884222501359,17271554565139320389,7125607501095908960,16230565005269824484,14564070582709445169,18345182341923610601,206893587915401267,5111716287967496203,6935614002934197744,3099233422231399560,2441072098964685152,1218392834752637278,9088334286286874654,16832758920766762532,3967164271749378783,8134416697305285662,18222515231153582307,16099847368457042461,3452411678494159920,16407713083667130496,3310964943381200533,11376900381593278782,8008330521633829886,2195191317375349540,10750337858343109160,17832159340165604028,1006150170897699597,18344324463616728659,9576375723420541191,10367618386679030158,6045957232299738352,16645865046271785854,13826383987348885075,2031184]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_33 : List (List Nat) := [[w0,w1,w2,w551,w5,w24,w171],[w552,w0,w1,w2,w5,w24,w171],[w155,w0,w1,w2,w5,w24,w171],[w0,w1,w152,w2,w185,w5,w24,w171],[w175,w0,w1,w152,w2,w5,w24,w171],[w0,w228,w1,w2,w5,w24,w171],[w553,w0,w1,w2,w5,w24,w171],[w0,w1,w229,w2,w5,w24,w171],[w0,w1,w554,w2,w5,w24,w171],[w62,w0,w1,w2,w5,w24,w171,w212],[w62,w419,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_33 : LevelN true stop_T 9 stop_d_9_33 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 317 [18334683148021799655,4710355642659602716,16284167560780329264,13258852049887493750,16653773134686467560,8325039681698664623,16239545847979377150,2404888934263619193,4893079360937595902,1014257857874034260,16214364195407466004,3526494314479624415,16221679151649448206,16072816636776868018,18121972463422610850,1079536730004502670,6776529286351548339,1024818363675729893,4102700168304455607,3315743781711444878,26992314862893947,2232551960478724910,22774381694450437,16113363857976488166,17271840824843484882,6795984544249871176,12543351459556131552,16743955906321873800,18373400634775105460,1427103286206390530,16248471724034554670,13035350341701382351,16551929186656515311,4748478441049219256,7057063536157757019,580426225572670]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_34 : List (List Nat) := [[w62,w0,w1,w2,w185,w5,w24,w171],[w175,w62,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w555,w5,w24,w171],[w556,w0,w1,w2,w5,w24,w171],[w205,w0,w1,w2,w5,w24,w171],[w282,w0,w1,w2,w5,w24,w171],[w283,w0,w1,w2,w5,w24,w171],[w204,w0,w1,w2,w5,w24,w212],[w0,w1,w2,w213,w5,w24,w171],[w0,w557,w1,w2,w5,w24,w171],[w558,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w347,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_34 : LevelN true stop_T 9 stop_d_9_34 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 445 [1218141120158334485,5643537966677523451,1014451291687899625,6909029852386692627,1945004273860796592,5047979249847137249,7394422298700146494,16491742442633436923,16388286121525317173,3331222311728833638,4914287746232279775,1024710639498781155,4482611591980838271,1069588523754041823,15560249784322929891,9156323590459825535,16072841162099120125,1025289156401445858,1023458649239195190,17502000775917407798,3523557492808606633,16365519318847512654,16216954146648738560,16404632933817590585,17756435619821149810,16662183819542951437,4072062251622212148,8135577764767524638,805625538536334094,17447232966446736414,1576591875227377593,6155902275645792094,7778527576248905249,17660780036352766497,16226049331374190893,6130217259903757861,1045601370852879937,9110852312353160796,16406181211546026723,7354091280038683056,8335735067280045539,18090458879455454030,16393915595573388814,3349236710238315362,9360099503467246047,17272685686393528622,7333312]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_35 : List (List Nat) := [[w0,w348,w1,w2,w5,w24,w171],[w349,w0,w1,w2,w5,w24,w171],[w0,w1,w559,w2,w5,w24,w171],[w0,w1,w2,w5,w560,w24,w171],[w448,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w172,w24,w171],[w0,w2,w5,w172,w24,w171],[w0,w1,w2,w5,w288,w24,w171],[w0,w1,w2,w262,w24,w171,w174],[w175,w0,w1,w2,w262,w24,w171],[w0,w561,w1,w2,w5,w24,w171],[w449,w0,w1,w2,w5,w24,w171],[w0,w1,w365,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_35 : LevelN true stop_T 9 stop_d_9_35 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 657 [865499323712798948,463596999935918564,5047884401171358431,2730413011938336862,2298030235605404526,1024303103507107376,16369192895235810267,7939533585902199648,8020430854816095755,6421642580333376694,3346707506690673557,16672577276648666596,16721329429751414831,1709031259257432241,16212446219286933617,16070551542360813842,1237927990697263825,3320252105761971035,3812495004853685899,16072844654238949134,11461233402671149810,5636259323931310063,7800480820211621398,12762692169976231857,3142968157604485047,3110654863046393614,12950221687115030006,3943903589288828803,10029001107993588447,12732484348487239885,12891569855029534946,12747454323367540194,3312035134764182738,7490294798876044059,16338171618954776203,17915088388280416393,17064675682076733709,17306754826752811696,17500899288962268038,3375164190339575291,17764369250946436491,17359325970803650349,12748969048703594454,1170364158109582055,15604090281349212344,4746733498721144028,10763623858644174789,17574794163264054617,10745140320067224333,14116099941146715481,16581834804577563991,16577455619127512711,16072930244558532179,12732088399253530672,16527979826567257584,17848575345110697904,17719324789593313069,17680884178906079061,1033008667399743573,1027633319606501348,5867378809127405297,12817579825654869525,16082629090861970144,16737052280631652611,9792028405680451829,4893358788549076110,8079525836143751230,6931107930160623718,1027630360498320868,17357961784892211936,5782042356255768637,71553917684834531,3111413664908718564,16527720150152271163,4261315475430158383,1028318330936434165,4891679831456226859,3125748506629705275,6480004244702]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_36 : List (List Nat) := [[w0,w1,w2,w214,w5,w24,w171],[w0,w1,w2,w5,w562,w24,w171],[w563,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w368,w24,w171],[w0,w1,w2,w5,w292,w24,w171],[w196,w0,w1,w2,w5,w24,w171],[w196,w1,w2,w5,w24,w171],[w293,w0,w1,w2,w5,w24,w171],[w293,w1,w2,w5,w24,w171],[w200,w0,w1,w2,w5,w24,w171],[w200,w0,w2,w5,w24,w171],[w0,w1,w564,w5,w24,w171],[w215,w0,w1,w2,w5,w24,w171],[w215,w0,w1,w5,w24,w171],[w0,w1,w2,w5,w198,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_36 : LevelN true stop_T 9 stop_d_9_36 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 632 [16096471182053809650,5072013955463801041,7184049985296655902,16586236703165046590,17170226940693884480,8566460305996924384,7341480945936969308,928989018029239900,16077355776782427590,4108372537238239235,6993688959572624910,3521654551222435811,6794499647060774393,2180529251431882315,11749321103906704971,16078383581933220063,16556971816064772656,1004554225430992050,2507304268811996835,16451687781481913850,10761808972507104080,12699573592961982948,1059205684805277010,2212127193530623061,8134556724228255324,3883335310267773155,4507978114884067086,17357995693853326094,7345620780037906989,13092772512797274382,7347164494277914099,4459714129991654977,17577617460507313119,13141334332281127229,3311191030413073991,16463864971616205788,143631086732572597,17357823921066402672,12746137259600997917,16221388490147581490,1022565463545327843,16072840075204043487,16149403469718023216,14862688347010108994,17519352139623559995,14055157722207433021,13236887700380692707,18172269886106775027,14055162372687643405,1025470369936191711,12889036306799378319,4675776429599286202,12840817046041017166,12732553841160085299,13308945101047613360,16406488355819090147,4171562558845073328,4274265638258859835,12626676852983206879,3311040857215222707,5166665865244853058,9071511042557705054,16653826520127759454,18046273292307677391,17474316140681588253,12638611566371187501,3612955572200415716,4995105467974688250,3310773692825686798,805617473404777115,8886134982115124318,11618716477429919716,4880797947635037107,3595133964411435806,5401134481941413311,5166947408952026235,4026744955000845278,12889128290950520390,16599777744206980027,52802]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_37 : List (List Nat) := [[w0,w565,w1,w2,w5,w24,w171],[w452,w0,w1,w2,w5,w24,w171],[w0,w1,w372,w2,w5,w24,w171],[w0,w1,w2,w297,w5,w24,w171],[w0,w1,w2,w5,w24,w566,w171],[w567,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w24,w374,w171],[w0,w1,w2,w5,w24,w216,w171],[w0,w568,w1,w2,w5,w24,w171],[w454,w0,w1,w2,w5,w24,w171],[w0,w1,w201,w2,w5,w24,w171],[w0,w201,w2,w5,w24,w171],[w0,w1,w2,w302,w5,w24,w171],[w0,w1,w2,w303,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_37 : LevelN true stop_T 9 stop_d_9_37 := levelStep_fast (nl := 654) (nx := stop_x_8) (decHints stop_P 615 [9359656588553355492,9659813367242458910,3102565140131995406,64226880414171880,4464161257650709550,16357704901380334577,71554078692927584,6146229514729828836,12695618067566498020,5876667485949691108,9808359523276787221,13727729126400871243,16114479782655052773,17503295349034494433,16749698857799520829,12556410771483016690,5757899464983347941,16158429378787761664,824169660132888130,16070636030368359391,16442171802623806945,2584800331474803454,1024045406196534837,5045718473627360838,18327082783977900862,1360014648364903173,11461180694647948628,5035782928820024496,16480464008752916110,17352099996763938371,4676651891148131222,16457902215885284894,16581762238288623201,13720185918540426740,3330022915911347940,3967162882578591288,1043443363996409614,8897756091624885128,78733485282549777,8232002753594975006,6981567049900454115,16410749773057339619,17739174166709592936,5553355584109935405,3595580574545273630,12910444577709220110,16078812853900096178,13268222637984655651,12736987948106265058,3136773062145040610,17445869575646141326,3136790656381526589,17127720124358517470,16085771410737454901,3596327142942978545,13289598994628867614,13237802081161283511,17127725659807999623,17430673172758449973,2175773335452268265,12889977740952728806,2188999413518460384,16532174341375790715,6131072408386522901,9431204004963974024,13035702635833976760,11423635227540357607,2788]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((((((((((((((((((((((((((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10) ++ stop_d_9_11) ++ stop_d_9_12) ++ stop_d_9_13) ++ stop_d_9_14) ++ stop_d_9_15) ++ stop_d_9_16) ++ stop_d_9_17) ++ stop_d_9_18) ++ stop_d_9_19) ++ stop_d_9_20) ++ stop_d_9_21) ++ stop_d_9_22) ++ stop_d_9_23) ++ stop_d_9_24) ++ stop_d_9_25) ++ stop_d_9_26) ++ stop_d_9_27) ++ stop_d_9_28) ++ stop_d_9_29) ++ stop_d_9_30) ++ stop_d_9_31) ++ stop_d_9_32) ++ stop_d_9_33) ++ stop_d_9_34) ++ stop_d_9_35) ++ stop_d_9_36) ++ stop_d_9_37)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10) stop_l_9_11) stop_l_9_12) stop_l_9_13) stop_l_9_14) stop_l_9_15) stop_l_9_16) stop_l_9_17) stop_l_9_18) stop_l_9_19) stop_l_9_20) stop_l_9_21) stop_l_9_22) stop_l_9_23) stop_l_9_24) stop_l_9_25) stop_l_9_26) stop_l_9_27) stop_l_9_28) stop_l_9_29) stop_l_9_30) stop_l_9_31) stop_l_9_32) stop_l_9_33) stop_l_9_34) stop_l_9_35) stop_l_9_36) stop_l_9_37)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 392 = stop_d_9.length := rfl
def stop_d_10_0 : List (List Nat) := [[w0,w1,w25,w2,w5,w24,w171],[w49,w0,w1,w2,w5,w24,w171],[w11,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w105,w5,w24,w171],[w3,w0,w1,w2,w5,w24,w171],[w148,w0,w1,w2,w5,w24,w171],[w16,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w23,w24,w171],[w135,w0,w1,w2,w5,w24,w171],[w159,w0,w1,w2,w5,w24,w171],[w126,w0,w1,w2,w5,w24,w171],[w80,w0,w1,w2,w5,w24,w171],[w253,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w24,w171,w522]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10_0 : LevelN true stop_T 10 stop_d_10_0 := levelStep_fast (nl := 392) (nx := stop_x_9) (decHints stop_P 1059 [1126171684017872397,2288376303876509558,2265585692890542771,8637356515840053492,2267511796717976367,18243887611176272638,10067218498120736656,8060111814535364911,17488241878584457039,12876969130512676737,14264676774656860914,18234263636458782047,8602705591112005389,17352614844246779379,4867171778171548570,1007977341736664499,8427101264072405774,9070480424642458291,8376461297549537855,18401474068910526259,8587014104371114932,1042160063847757183,4676947593248433963,9167216898121134823,6967041265522965306,3703435756974832635,17831993329326290939,4595918468413865827,12681288792825390328,648147978182183675,8002324199621981159,18190759562803933407,7202820909834670076,10336252862592710015,5113688942000469238,4321642921138811583,13764683329385219263,5170004171506567350,5444811868818309599,8573885759500569023,2161666325256665199,1287925168452664465,13544364102926085947,1287822021037648115,2157763912924274175,17529095232703138578,17939935142110720864,15771253217020395319,17502991735941373434,2160279590681835273,1870996017595496354,2158130090745715415,3805327258262097906,17832797895655382259,16668699566338205627,1044185197136736944,7851517836354612852,18000729104815290319,18336075058624192428,1044608473469013762,16074505941641314230,16499904488151052865,6860462034545145648,4746622612136644046,17973733639367593783,13493311282613893340,4255677681223021640,17074381067562513372,14984601032203403492,15916879958787372111,18392661864003617247,1583090603607105523,9526030556235824959,1440042728056677508,17612730143363071803,12613166062577640684,17560469391259092912,5899484920131831069,5147130248307602357,12731406730631700270,16131404242803744327,5120109342838638417,16100901540649922334,17920355618532510545,17526657484471977245,5571479535108289411,11473797769162914291,18419491836018946995,13808029824845118457,2157331833929465415,7052487883882559510,8386229197872700914,16870356142463620856,7358310339472399857,9664149599113306075,6734284554470039028,10878599921387502207,2280543198694469860,15296621593663349242,9531267598828512757,9821895450464755549,11671676526209287300,17907407801165563039,16767308090512711329,8135948928988121968,10031519615524540043,3112866075885951806,13237045497455175667,12818242064938835447,17849932143586123250,8205333250763872029,3683495574998055782,8905619712960393695,2157480080896931763,13194967365559684007,16072937231030357643,3116746843605220465,18207977384937058831,17849946545760199197,16104165412689393181,584894693265767793,8897753191685414699,17489924762207683039,8897815997758257181,7386430185546285535,16104165343968592351,10050762886675413121,16476452157203891214,5512933400747566192,1058901049170851614,8013227149442828468,12824878667305439025,5417353721477427679,16450252088165761503,16436201279471088816,10511315747423722997,17528277416164785731,12617665055428506406,17131272831030992369,16087126776320422979,17415209719106172305,3376418710940147482,12648673980585578975,15812962622923283185,16086396643344244526,12821101909447658385,1020905319864]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_1 : List (List Nat) := [[w258,w0,w1,w2,w5,w24,w171],[w446,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w20,w5,w24,w171],[w21,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w527,w24,w171],[w337,w0,w1,w2,w5,w24,w171],[w129,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w24,w171,w528],[w321,w0,w1,w2,w5,w24,w171],[w0,w1,w8,w2,w5,w24,w171],[w0,w1,w2,w5,w161,w24,w171],[w160,w0,w1,w2,w5,w24,w171],[w18,w0,w1,w2,w5,w24,w171],[w0,w1,w152,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10_1 : LevelN true stop_T 10 stop_d_10_1 := levelStep_fast (nl := 392) (nx := stop_x_9) (decHints stop_P 843 [15837222485242469339,1070688059050014478,13732002870759321015,1070603109389234413,3593659950042399219,13159398235136607292,15033543175102395117,10591859688924126717,9531902537982933295,15801475198665030463,11664057893913118750,1028687544289914293,10252178777553440327,3823328366807802719,3333740274769261387,17502122976598767091,13376217884770219129,5232960611419885124,2158173331900194654,8516155298287576266,6861783040249830903,17402435811638975986,4542476110413166621,11461225735221588668,15784686471592218233,2157983703293182183,18059182846185168890,3124123694762418105,8871511717714981095,12747310231007479527,8362759756825977058,5899510032017514334,10511228575017213439,11105297933704699376,12817071584217726582,13171654502033377785,11464184491194133346,15704866480345769072,5179370350725245819,16199708921373081812,3134419437785394754,873127338112744235,4316129314036953572,3178964888148099551,11494243838499177531,5238726378881822329,10336289822233648004,6277446428840304114,4500371746878073643,12877907101189460196,4806106373954477554,13295829798393560846,13310585179366535858,3110733396983902946,3117584630516779915,16084876747313220366,16581681771395901985,2157666085784923003,143600109603643241,3102570557526751158,13158425156019680811,13529340477859295463,3787299553793980343,12934864981286470711,13969936090683798253,13223772601115992285,17129211229821072050,17574667193746726386,2223445740357422365,2157475039735110539,16490849421113746461,16337058821803154928,8128813671616711488,9358246016112783844,1005062154867252804,8278866139806371490,17647318052034784043,3959200003275578653,9819813094732628199,3102548936578825844,8705985686885937383,10263954740280685598,4549470464420119652,2158038348921042802,4674590990415357101,16442204515722333695,17585984580294468721,16086373183111774431,13781261099053041617,3107006356726214215,2157475928572093565,1027579259925882109,18157213956139508875,11404775894790118982,17878760491126352120,16102688766013071109,16462796254886098145,16275760585041776240,5725286482646943926,8187531987388937205,355871618398194639,8666102661005017567,5148890143637434447,9087683845279926030,8397029985403308100,4501877652455546702,10050897601977889119,18104339788769386254,10034230968883853853,1044188500768972558,15125534955000249972,13610405271453956055,15251383]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_2 : List (List Nat) := [[w62,w0,w1,w2,w5,w24,w171],[w0,w1,w569,w2,w5,w24,w171],[w0,w1,w2,w5,w24,w171,w212],[w529,w0,w1,w2,w5,w24,w171],[w419,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w262,w5,w24,w171],[w263,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w185,w5,w24,w171],[w0,w1,w2,w5,w24,w171,w174],[w175,w0,w1,w2,w5,w24,w171],[w204,w0,w1,w2,w5,w24,w171],[w0,w1,w2,w5,w264,w24,w171],[w265,w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10_2 : LevelN true stop_T 10 stop_d_10_2 := levelStep_fast (nl := 392) (nx := stop_x_9) (decHints stop_P 817 [2157480123746422411,12747649722103008238,17428665074199343586,9365025318499510448,16104346561214379071,3110715525248299601,5340699138041912822,2159396521067192799,17491631166781619020,8898582863506984221,11484726466507644555,2159392397758200686,2158604171072994127,13123001025484945247,13106611804042457023,4531815805402943042,16101261421621755407,16080932253856972593,3376432112250762881,17487328112335712735,3376418710976847658,3094728825036730847,9548831798196302303,16130679033488584932,13308679732329298929,1043975154770817773,17428773210697888223,9058841876666977918,13813529905615900478,16466396144544637807,16072872020380894003,5120101306954825730,16684500580970679732,2440765143950242545,1509074791887398015,17802239937455030751,5726296810393259796,3156538653046412529,7120081017492534319,207037078208821430,5238504232634071219,10044764303421256840,10038574115604062091,16769228166326704311,3310401588195481553,2200998281422015328,9431679098683686269,17600886140155366363,16704102257095110701,206899814625906241,1028806755210956362,2200903725618037471,13790795427512234724,12818404022260481274,3326786036477599218,5439858753189864676,14972481321995400495,16090520201611431156,8054399251070733826,801065353622330876,17306757519065079627,2160724821530633332,17574299194321331372,4895940315660140061,3463237925212024702,1449582347295604527,2181911965552807491,2390845914171248347,4696688931974885083,4268227120359137083,8887279229059985636,4977285927946973924,6193961844911510239,5121401223453268859,16089411893954010926,11614207891929450242,15799822505142825700,5135471208993080539,12992249076075191054,9724242410119310914,6865160449577721331,18059279414026837492,2157756878987321202,13555259143487958892,16088533936168105444,71573821255992561,1030219163987808991,1359821310834578143,4676707696870100558,17635057952508404875,2180659072171085651,16463876068063895419,16085654950437854705,62892125018373297,1006274001588078519,71577046777887600,9303863073334714155,17649938944468726239,17488009647892988461,4693559288951163677,13205155400963582135,4506799743195562984,10034633432454341343,2200960792426372894,1048056879934648535,13268413240519485623,16083114066011402984,2175775973112690961,13277785304350187307,4842186005165585122,4584589958779]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10 : List (List Nat) := ((stop_d_10_0 ++ stop_d_10_1) ++ stop_d_10_2)
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := (LevelN_append (LevelN_append stop_l_10_0 stop_l_10_1) stop_l_10_2)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 41 = stop_d_10.length := rfl
def stop_d_11 : List (List Nat) := [[w0,w1,w2,w5,w24,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 41) (nx := stop_x_10) (decHints stop_P 60 [18090784815737470221,3395981436760760256,3409493334006001914,2237675422204518907,15551160750285451486,6886268663017370103,15552142502020494842,16210741308421043959,5980269319867061039,9067425950645681967]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12288574926083834367
def wit : Circuit := ⟨[⟨.or, [0,2]⟩, ⟨.not, [4]⟩, ⟨.or, [0,7]⟩, ⟨.and, [8,2]⟩, ⟨.and, [0,5]⟩, ⟨.or, [9,10]⟩, ⟨.and, [3,4]⟩, ⟨.or, [1,12]⟩, ⟨.and, [11,13]⟩, ⟨.or, [6,13]⟩, ⟨.or, [3,5]⟩, ⟨.and, [15,16]⟩, ⟨.not, [17]⟩, ⟨.or, [14,18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 10) (p2 := 14) (p3 := 30) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127868__k14

theorem PEqualNP.Outside.V_meta_127868__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288574926083834367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288574926083834367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127868__k14.upper, PEqualNP.Outside.V_meta_127868__k14.lower⟩
