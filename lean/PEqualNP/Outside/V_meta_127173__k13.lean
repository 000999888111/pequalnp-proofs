import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127173__k13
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
def w0 : Nat := 18446462603027742720
def w1 : Nat := 18374966859414961920
def w2 : Nat := 12297829382473034410
def w3 : Nat := 17361641481138401520
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18229723555195321596
def w6 : Nat := 18446727516610621680
def w7 : Nat := 18374686483949813760
def w8 : Nat := 6148909172203540560
def w9 : Nat := 18422818335611355050
def w10 : Nat := 18085043209519168250
def w11 : Nat := 71777149870080240
def w12 : Nat := 6148820867675914240
def w13 : Nat := 18374950366740541440
def w14 : Nat := 71776119077928960
def w15 : Nat := 17216961135462248174
def w16 : Nat := 18446687779573189836
def w17 : Nat := 6124988953138320640
def w18 : Nat := 18442521884633399280
def w19 : Nat := 280375465148160
def w20 : Nat := 17365863605790044400
def w21 : Nat := 12297922840961417130
def w22 : Nat := 278159262022908
def w23 : Nat := 18229445395933298688
def w24 : Nat := 3674993371882992384
def w25 : Nat := 18158790778715962368
def w26 : Nat := 12250071364765024000
def w27 : Nat := 18374403900871474942
def w28 : Nat := 18350759642045021866
def w29 : Nat := 6076574518398440532
def w30 : Nat := 1080880403494997760
def w31 : Nat := 868082074056920076
def w32 : Nat := 18446740762289765628
def w33 : Nat := 18230567980125650172
def w34 : Nat := 14771750482783227084
def w35 : Nat := 1085086035472220160
def w36 : Nat := 18446650250148948650
def w37 : Nat := 216176080698999552
def w38 : Nat := 18442505391958978800
def w39 : Nat := 3689292520605548544
def w40 : Nat := 18422537230001766400
def w41 : Nat := 217017207094444032
def w42 : Nat := 18422724877122972330
def w43 : Nat := 70932776479359228
def w44 : Nat := 18432388630850633676
def w45 : Nat := 12297818344407081120
def w46 : Nat := 47851476196393130
def w47 : Nat := 18374388447579140336
def w48 : Nat := 17723336826295808240
def w49 : Nat := 18374123533996261376
def w50 : Nat := 18432332555757604044
def w51 : Nat := 18446742978492890880
def w52 : Nat := 6124983455580180480
def w53 : Nat := 18374963560880077824
def w54 : Nat := 1012762419733073422
def w55 : Nat := 18302908165848628736
def w56 : Nat := 18230289820863627264
def w57 : Nat := 6148895926524396612
def w58 : Nat := 48131851661541290
def w59 : Nat := 18158790830255569932
def w60 : Nat := 18374910784321932288
def w61 : Nat := 17578658688232845552
def w62 : Nat := 13522827173100698538
def w63 : Nat := 6124895494649937920
def w64 : Nat := 17577817561837401072
def w65 : Nat := 287949932034195696
def w66 : Nat := 18375530908880142336
def w67 : Nat := 18398892576038322000
def w68 : Nat := 18422801799987261600
def w69 : Nat := 17216698429492559872
def w70 : Nat := 6148913587429921876
def w71 : Nat := 12369888076039367594
def w72 : Nat := 12249983403834781440
def w73 : Nat := 6147507294877799760
def w74 : Nat := 70369817935872250
def w75 : Nat := 216453157629263616
def w76 : Nat := 18422812838053214890
def w77 : Nat := 18014673391583296000
def w78 : Nat := 1085099281151364108
def w79 : Nat := 18302062624226802940
def w80 : Nat := 361695345157406720
def w81 : Nat := 15987159432502824140
def w82 : Nat := 12249977906276641280
def w83 : Nat := 18445899635894321148
def w84 : Nat := 18374401693258284284
def w85 : Nat := 23925716623360080
def w86 : Nat := 18158794077250846464
def w87 : Nat := 1084258154755919628
def w88 : Nat := 3617008641903833650
def w89 : Nat := 1080863910820577280
def w90 : Nat := 72056494543077120
def w91 : Nat := 12153149036796881064
def w92 : Nat := 6076570103172059216
def w93 : Nat := 12321744061030441200
def w94 : Nat := 95983310678065232
def w95 : Nat := 17149969068787297792
def w96 : Nat := 12321755099096394490
def w97 : Nat := 287948901242044416
def w98 : Nat := 18432107379212156928
def w99 : Nat := 18398892232440938240
def w100 : Nat := 2459565876494606882
def w101 : Nat := 18374689782484697856
def w102 : Nat := 18445618178097414144
def w103 : Nat := 12297641735351828480
def w104 : Nat := 12321567108377804800
def w105 : Nat := 12369980804383309824
def w106 : Nat := 18229710309516177648
def w107 : Nat := 12370168451504515754
def w108 : Nat := 12321754755499010730
def w109 : Nat := 12658122850304700330
def w110 : Nat := 14771750688941657340
def w111 : Nat := 1229764173535182848
def w112 : Nat := 3472328296227680304
def w113 : Nat := 723401728380766730
def w114 : Nat := 17294086455919964160
def w115 : Nat := 12153153452023262380
def w116 : Nat := 18350760741556649898
def w117 : Nat := 275951648832250
def w118 : Nat := 281406257299440
def w119 : Nat := 18445896337359437052
def w120 : Nat := 281105609588650
def w121 : Nat := 18086439546337095920
def w122 : Nat := 18230554734446506224
def w123 : Nat := 3674937296789962752
def w124 : Nat := 18446738554676574970
def w125 : Nat := 18158791861047721212
def w126 : Nat := 14974412466062085324
def w127 : Nat := 1224997790627664128
def w128 : Nat := 18374873400926579200
def w129 : Nat := 71776995251257548
def w130 : Nat := 14973571339666640844
def w131 : Nat := 18350744205932556448
def w132 : Nat := 5859552896077615184
def w133 : Nat := 12322036599842974464
def w134 : Nat := 6196760605450260720
def w135 : Nat := 18374348710541708492
def w136 : Nat := 18445336677350834170
def w137 : Nat := 18374961361856821760
def w138 : Nat := 6144129543616877892
def w139 : Nat := 17361657973812822000
def w140 : Nat := 360293467831665920
def w141 : Nat := 67555025218437360
def w142 : Nat := 191968863329059498
def w143 : Nat := 144680345676153346
def w144 : Nat := 3688504376926679856
def w145 : Nat := 18206079313548737708
def w146 : Nat := 18254774089394027600
def w147 : Nat := 361699760383788036
def w148 : Nat := 6147501797319659600
def w149 : Nat := 6144110851919201348
def w150 : Nat := 18374683168235060476
def w151 : Nat := 15987177093408349404
def w152 : Nat := 1229781834440708112
def w153 : Nat := 18374311181117467306
def w154 : Nat := 71209853409623292
def w155 : Nat := 18085048707077308410
def w156 : Nat := 18014678889141436160
def w157 : Nat := 3689345503322124336
def w158 : Nat := 14771525306237779968
def w159 : Nat := 17721934948970067440
def w160 : Nat := 12295108391841366000
def w161 : Nat := 18445883091680293104
def w162 : Nat := 13527593556008217258
def w163 : Nat := 1084254856221035532
def w164 : Nat := 18442240478376099840
def w165 : Nat := 6148914326164296960
def w166 : Nat := 16204198715729174752
def w167 : Nat := 12295014589755599520
def w168 : Nat := 143834743924785392
def w169 : Nat := 143833713132634112
def w170 : Nat := 18398876083363901520
def w171 : Nat := 18375794791670870016
def w172 : Nat := 18230290851655778544
def w173 : Nat := 18422815028486536360
def w174 : Nat := 15982374357897628876
def w175 : Nat := 12288264601971765132
def w176 : Nat := 5859272520612467024
def w177 : Nat := 72339069031481344
def w178 : Nat := 18350479635947061248
def w179 : Nat := 12321473641299487486
def w180 : Nat := 6293587310266503248
def w181 : Nat := 18350759659224891054
def w182 : Nat := 18373277983784500986
def w183 : Nat := 18422762114489437320
def w184 : Nat := 18422799643913678506
def w185 : Nat := 14700029562624999168
def w186 : Nat := 71777192819753210
def w187 : Nat := 6148633211964773716
def w188 : Nat := 71777201409687804
def w189 : Nat := 18445331179792694010
def w190 : Nat := 18086450584403049210
def w191 : Nat := 3684563667122271010
def w192 : Nat := 18445320141726740720
def w193 : Nat := 17363048856022282480
def w194 : Nat := 18082233914359873520
def w195 : Nat := 17207409531920646092
def w196 : Nat := 6076855993375216724
def w197 : Nat := 12249996597974317824
def w198 : Nat := 18230514997409074380
def w199 : Nat := 18441677528422547456
def w200 : Nat := 18084767257870336000
def w201 : Nat := 14757451334060670924
def w202 : Nat := 12297848074170710954
def w203 : Nat := 12297834880031174570
def w204 : Nat := 13889313184910721216
def w205 : Nat := 5787213827046133840
def w206 : Nat := 16932104112457837306
def w207 : Nat := 11596945995831746800
def w208 : Nat := 18254760895254491216
def w209 : Nat := 18370463191067066096
def w210 : Nat := 1296755218007916544
def w211 : Nat := 17433980550169882864
def w212 : Nat := 18206082603493687210
def w213 : Nat := 18398423101753021524
def w214 : Nat := 6076762534886834004
def w215 : Nat := 18422817236099727018
def w216 : Nat := 47853675219649194
def w217 : Nat := 217016837727256490
def w218 : Nat := 18422540537126585090
def w219 : Nat := 5788621201930014800
def w220 : Nat := 940421143088401420
def w221 : Nat := 936480493413534732
def w222 : Nat := 868926498987248652
def w223 : Nat := 864704374335605772
def w224 : Nat := 13522620834281816064
def w225 : Nat := 18398611856975790080
def w226 : Nat := 71775010976366334
def w227 : Nat := 18374124624917954814
def w228 : Nat := 12370157413438562464
def w229 : Nat := 18158777584576425984
def w230 : Nat := 280006097960618
def w231 : Nat := 18445619260429172988
def w232 : Nat := 18398892593218191188
def w233 : Nat := 12153241395773635752
def w234 : Nat := 12250072094909464490
def w235 : Nat := 17221483504097755136
def w236 : Nat := 18445055228143861760
def w237 : Nat := 18086174632754216960
def w238 : Nat := 216739039242486530
def w239 : Nat := 17221708680643202252
def w240 : Nat := 72058693566333184
def w241 : Nat := 12153241756550888700
def w242 : Nat := 14762180333572836556
def w243 : Nat := 12288352837779914700
def w244 : Nat := 18442518586098515184
def w245 : Nat := 17197839236681367466
def w246 : Nat := 2459584568192283426
def w247 : Nat := 71495735022846206
def w248 : Nat := 280366875213566
def w249 : Nat := 12297922102227042046
def w250 : Nat := 14973568041131756748
def w251 : Nat := 12658117352746560170
def w252 : Nat := 17365598692207165440
def w253 : Nat := 1083695196212432650
def w254 : Nat := 71776849222369450
def w255 : Nat := 23925373025976320
def w256 : Nat := 281251638476748
def w257 : Nat := 12659524727630441130
def w258 : Nat := 18432385332315749580
def w259 : Nat := 17294087486712115440
def w260 : Nat := 14699974363705298124
def w261 : Nat := 9838263505978427528
def w262 : Nat := 11574427654092267680
def w263 : Nat := 13455272147882261178
def w264 : Nat := 18062524867779689130
def w265 : Nat := 17506321826814554866
def w266 : Nat := 18082228416801733360
def w267 : Nat := 17364456273855836410
def w268 : Nat := 12297266423929547432
def w269 : Nat := 17221203059913130224
def w270 : Nat := 18350757400072092832
def w271 : Nat := 18422818292661682080
def w272 : Nat := 6123871832144370940
def w273 : Nat := 18254774140933635164
def w274 : Nat := 18230848372770667520
def w275 : Nat := 191966621356130464
def w276 : Nat := 1296773840986116336
def w277 : Nat := 71495674893304048
def w278 : Nat := 18445056301885686010
def w279 : Nat := 432065120143606000
def w280 : Nat := 264913582878960
def w281 : Nat := 12609810730275769356
def w282 : Nat := 18254773745796643840
def w283 : Nat := 8598905852970496848
def w284 : Nat := 17149970168298925824
def w285 : Nat := 6076583348851203164
def w286 : Nat := 12249966911160360960
def w287 : Nat := 47862471312673450
def w288 : Nat := 12249977949226314250
def w289 : Nat := 12297271938667556780
def w290 : Nat := 6293027658847834960
def w291 : Nat := 70945970618895612
def w292 : Nat := 6076759957906455804
def w293 : Nat := 191968828969321122
def w294 : Nat := 12369699329406533632
def w295 : Nat := 12153151244410071722
def w296 : Nat := 68399450148765936
def w297 : Nat := 6076851578148835408
def w298 : Nat := 17433700174704734704
def w299 : Nat := 18302909256770322174
def w300 : Nat := 361419384918639876
def w301 : Nat := 70644695842880250
def w302 : Nat := 18422537960146206890
def w303 : Nat := 940140767623253260
def w304 : Nat := 15982149181352181760
def w305 : Nat := 17721929451411927280
def w306 : Nat := 18432294880304474760
def w307 : Nat := 18442516387075259120
def w308 : Nat := 6124706739427169364
def w309 : Nat := 17577814263302516976
def w310 : Nat := 18226349102469283824
def w311 : Nat := 12249979005788269312
def w312 : Nat := 144681445187781378
def w313 : Nat := 6148914669761680720
def w314 : Nat := 12297923184558800890
def w315 : Nat := 48038393173158570
def w316 : Nat := 18446465901562626816
def w317 : Nat := 18375811284345290496
def w318 : Nat := 17510259238084079616
def w319 : Nat := 12321848213987393450
def w320 : Nat := 1084821113299406606
def w321 : Nat := 281397667364846
def w322 : Nat := 18374948167717285376
def w323 : Nat := 262705969688302
def w324 : Nat := 17149987760484974336
def w325 : Nat := 17294102948594384640
def w326 : Nat := 18441940234392235758
def w327 : Nat := 17216979827159924718
def w328 : Nat := 17221746210067443438
def w329 : Nat := 18441902704967994572
def w330 : Nat := 15982393049595305420
def w331 : Nat := 6124970261440644096
def w332 : Nat := 3689330050029789730
def w333 : Nat := 217019414707634690
def w334 : Nat := 18432369939152957132
def w335 : Nat := 216172782164115456
def w336 : Nat := 3689348595698578176
def w337 : Nat := 217020505629328128
def w338 : Nat := 18229726853730205692
def w339 : Nat := 18446744009285042160
def w340 : Nat := 17362485906068730096
def w341 : Nat := 13522808481403021994
def w342 : Nat := 3674990073348108288
def w343 : Nat := 18445843354642861260
def w344 : Nat := 14758239683897969868
def w345 : Nat := 18062530365337829290
def w346 : Nat := 723407225938906890
def w347 : Nat := 18441958926089912302
def w348 : Nat := 18446725308997431022
def w349 : Nat := 93458488382720
def w350 : Nat := 14355223815585792
def w351 : Nat := 56075093029632
def w352 : Nat := 4222124651642880
def w353 : Nat := 16492674420480
def w354 : Nat := 12731870419501494448
def w355 : Nat := 16927600444109941482
def w356 : Nat := 4919131752989213764
def w357 : Nat := 15914838024376868060
def w358 : Nat := 17307597460963651632
def w359 : Nat := 57421771435671756
def w360 : Nat := 14916149568230969088
def w361 : Nat := 13902824189954408688
def w362 : Nat := 18216212550151634124
def w363 : Nat := 11718545041224934048
def w364 : Nat := 18384537154654240546
def w365 : Nat := 9570295239278626
def w366 : Nat := 14902075604643794638
def w367 : Nat := 18377781652132396810
def w368 : Nat := 2814792717434890
def w369 : Nat := 17207390840222969548
def w370 : Nat := 14766965554206919918
def w371 : Nat := 12288259087233755784
def w372 : Nat := 9847833801217706154
def w373 : Nat := 11577242446809702570
def w374 : Nat := 12610271374108307200
def w375 : Nat := 18374124564788412656
def w376 : Nat := 18398700161503416400
def w377 : Nat := 217017181324640250
def w378 : Nat := 18230009419628675322
def w379 : Nat := 18376370952943827972
def w380 : Nat := 286824075076763898
def w381 : Nat := 287952174007124730
def w382 : Nat := 18445623692835423492
def w383 : Nat := 216449833324575738
def w384 : Nat := 70372016959128314
def w385 : Nat := 5905152529510125808
def w386 : Nat := 17533059054800334928
def w387 : Nat := 18374123594125803534
def w388 : Nat := 6124703011395555568
def w389 : Nat := 70651249962975472
def w390 : Nat := 6124999948254600960
def w391 : Nat := 12322040997889486592
def w392 : Nat := 18302909265360256768
def w393 : Nat := 6269101942224474880
def w394 : Nat := 18230005030172097788
def w395 : Nat := 6196197707036315900
def w396 : Nat := 18230009076031291562
def w397 : Nat := 48128913903910142
def w398 : Nat := 18375251641516556802
def w399 : Nat := 144958522118045442
def w400 : Nat := 18350755243998509738
def w401 : Nat := 191977659422083754
def w402 : Nat := 280349695344378
def w403 : Nat := 18373262547672035568
def w404 : Nat := 17361656917250866938
def w405 : Nat := 5860678795984719952
def w406 : Nat := 18376374251478712068
def w407 : Nat := 191966664305803434
def w408 : Nat := 1296756094181245132
def w409 : Nat := 18374669922555916528
def w410 : Nat := 18374949189919502062
def w411 : Nat := 67007459837742830
def w412 : Nat := 361695121819107276
def w413 : Nat := 432069363571295436
def w414 : Nat := 18014673434532968970
def w415 : Nat := 18374630185518484684
def w416 : Nat := 71495520274481356
def w417 : Nat := 18229726870910074880
def w418 : Nat := 47907551289422762
def w419 : Nat := 17555858871516590240
def w420 : Nat := 47867968870813610
def w421 : Nat := 1013041687096658956
def w422 : Nat := 288243621897964556
def w423 : Nat := 18014662396467015680
def w424 : Nat := 18301502989988003840
def w425 : Nat := 18374405008973037568
def w426 : Nat := 287951830409740970
def w427 : Nat := 18445805816628685480
def w428 : Nat := 18375717834446842370
def w429 : Nat := 18230475268961577130
def w430 : Nat := 12273996737791000320
def w431 : Nat := 12297360243195183100
def w432 : Nat := 6196109746106073340
def w433 : Nat := 6292939354320208640
def w434 : Nat := 187647121205930
def w435 : Nat := 18374402809949781504
def w436 : Nat := 6124614019673161728
def w437 : Nat := 18157371240484696304
def w438 : Nat := 12370168820871703296
def w439 : Nat := 216454188421414896
def w440 : Nat := 17582036387954159856
def w441 : Nat := 18443349816889307376
def w442 : Nat := 12153711995340368042
def w443 : Nat := 216454239961022460
def w444 : Nat := 13522815035523117216
def w445 : Nat := 12658084221368831112
def w446 : Nat := 6076838332469691460
def w447 : Nat := 14762180402292313308
def w448 : Nat := 6144128444105249860
def w449 : Nat := 13522826073589070506
def w450 : Nat := 18226345855474007292
def w451 : Nat := 17366145149486297344
def w452 : Nat := 17433715636587003904
def w453 : Nat := 18379471558555009024
def w454 : Nat := 1224979098929987584
def w455 : Nat := 1225259474395135744
def w456 : Nat := 18374705175647490304
def w457 : Nat := 1229501458975559952
def w458 : Nat := 67253750442421998
def w459 : Nat := 1229782865232859392
def w460 : Nat := 14772032181098302720
def w461 : Nat := 14829509151453675520
def w462 : Nat := 18360329937284300492
def w463 : Nat := 432064089351454720
def w464 : Nat := 18376093858833694720
def w465 : Nat := 14829453952533974476
def w466 : Nat := 360287970273525760
def w467 : Nat := 360568345738673920
def w468 : Nat := 18374691981507953920
def w469 : Nat := 14829734327999122636
def w470 : Nat := 361700842715546880
def w471 : Nat := 3684507446000353280
def w472 : Nat := 1083678660588339200
def w473 : Nat := 3544386989794013488
def w474 : Nat := 17721664537829048320
def w475 : Nat := 18301782248761654780
def w476 : Nat := 12321717518132545740
def w477 : Nat := 3674974680185315840
def w478 : Nat := 18442428082547632800
def w479 : Nat := 1080874905936857600
def w480 : Nat := 15924952586461957120
def w481 : Nat := 2450014272953004800
def w482 : Nat := 3544667365259161648
def w483 : Nat := 17654374426193489920
def w484 : Nat := 720592433221472000
def w485 : Nat := 6144035793070718976
def w486 : Nat := 6147413492792033280
def w487 : Nat := 18226345803934399728
def w488 : Nat := 1084241610541891584
def w489 : Nat := 18432372086636605632
def w490 : Nat := 18441865175543753386
def w491 : Nat := 12297923133019193326
def w492 : Nat := 795460421947099914
def w493 : Nat := 17577549349719638016
def w494 : Nat := 6148839559373590784
def w495 : Nat := 17221671151218961066
def w496 : Nat := 17723341241522189556
def w497 : Nat := 18398892524498714436
def w498 : Nat := 18442465603381939392
def w499 : Nat := 1080877104960113664
def w500 : Nat := 12321755047556786926
def w501 : Nat := 795740797412248074
def w502 : Nat := 13474957005206628864
def w503 : Nat := 3688448095675219968
def w504 : Nat := 18445242875265067690
def w505 : Nat := 2531624570060940066
def w506 : Nat := 12657929705625354240
def w507 : Nat := 4991190446555546948
def w508 : Nat := 14973342864586309632
def w509 : Nat := 6148826365234054400
def w510 : Nat := 18086362279875422890
def w511 : Nat := 14699973539071577100
def w512 : Nat := 2531904945526088226
def w513 : Nat := 12610265876550167040
def w514 : Nat := 4991470822020695108
def w515 : Nat := 14916146269696084992
def w516 : Nat := 18216215848686518220
def w517 : Nat := 3684544975424594466
def w518 : Nat := 1083689698654292490
def w519 : Nat := 3688501078391795760
def w520 : Nat := 66992066674950382
def w521 : Nat := 18446743708637331370
def w522 : Nat := 18446556061516125440
def w523 : Nat := 1085097073538173450
def w524 : Nat := 18446743854666219468
def w525 : Nat := 18446518678120772352
def w526 : Nat := 18389322083230547712
def w527 : Nat := 18446479095702163200
def w528 : Nat := 18379188984066604800
def w529 : Nat := 1085102528146640640
def w530 : Nat := 12297642465496268970
def w531 : Nat := 18446744069414584320

def s0_T : Nat := 2170205185142300190
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16]
def s0_QM : List Nat := [1,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w15,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w15,w3],[w15,w3],[w100,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w2,w354],[w355,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w15,w3],[w356,w2,w3],[w2,w204,w3],[w112,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [1,2,4,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,3,2]]
def s2_d_1 : List (List Nat) := [[w261,w262],[w113,w100]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w261,w2,w3],[w113,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [4896]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w4,w166],[w357,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w4,w15,w3],[w100,w4,w3],[w262,w4,w3],[w205,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1930384845616847562
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,4,[3,0,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false),(71777214294589695,3,[1,0,2],false),(6148914691236517205,4,[2,1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(1,0,1)]),(5,[]),(3,[(0,1,2)]),(2,[(1,0,1)]),(2,[(3,1,2)]),(5,[(0,0,1)]),(5,[(2,0,1)]),(3,[(3,1,2)]),(5,[(0,0,2)]),(0,[(0,0,2)]),(5,[(2,0,2)]),(0,[(3,0,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,6,7,9,11,12],[0,2,4,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,64,128,512,2048,4096]
def s6_QM : List Nat := [1,4,16,32,256,1024,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 17 17 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,0,3,6,1,4,17,18,19,21,22,11,13,7,20,10],[23,24,12,25,26,14,15,5,8,9,27,28,29,30,16]]
def s6_d_1 : List (List Nat) := [[w206,w358]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w359,w206,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [6]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w4,w166,w114],[w112,w207,w2,w1],[w4,w206,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 1) (nx := s6_x_2) (decHints s6_P 1 [6]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 3 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w2,w4,w166,w3,w1],[w2,w4,w15,w114,w3],[w141,w2,w4,w15,w3],[w207,w2,w4,w3,w1],[w17,w2,w204,w3,w1],[w112,w17,w2,w3,w1],[w2,w263,w4,w3,w1],[w112,w2,w263,w3,w1],[w112,w2,w360,w3,w1],[w2,w62,w4,w3,w1],[w2,w361,w4,w3,w1],[w2,w4,w3,w264,w1],[w2,w4,w114,w3,w264],[w2,w4,w114,w3,w362]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 3) (nx := s6_x_3) (decHints s6_P 22 [10137726280209425425,86720531]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 14 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w2,w4,w15,w3,w1],[w205,w2,w4,w3,w1],[w17,w2,w4,w3,w1],[w2,w204,w3,w1],[w112,w2,w4,w3,w1],[w112,w2,w3,w1],[w24,w2,w4,w3,w1],[w2,w4,w114,w3,w1],[w2,w4,w114,w3],[w141,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 14) (nx := s6_x_4) (decHints s6_P 200 [7008748033535054643,3549983333303866368,4697850360343372371,3684857859506439444,3119620168895243689,5022426187239070027,135464321357517059,1228153062300926225,827267180175588161,18086527723336056330,5984213328629678353,167236819191157285,12809832849485079102,166076469000396881,9080325267980945378]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 10 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 10) (nx := s6_x_5) (decHints s6_P 28 [266138041268245347,11178087568339245713,0]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 192531821872546476
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[0,2,3],false),(71777214294589695,3,[0,1,2],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[]),(2,[(2,0,1)]),(2,[(2,0,2)]),(0,[]),(1,[(2,0,1)]),(1,[(0,0,2)]),(0,[(2,0,1)]),(2,[(0,0,1)]),(3,[]),(2,[(0,0,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7,9],[0,1,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128,512]
def s7_QM : List Nat := [1,2,16,64,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,2,5,10,0,7,12,3,13,15,16,18,21,14,17,19],[20,22,23,24,29,4,6,8,25,26,27,28,40,9,30,32],[33,34,35,37,38,39,44,11,31,36,41,42,43,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59]]
def s7_d_2 : List (List Nat) := [[w142,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 1 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w2,w265,w5,w1],[w46,w113,w31,w1],[w46,w113,w4,w18],[w2,w266,w5,w1],[w82,w2,w5,w18],[w2,w267,w5,w1],[w46,w2,w5,w18],[w87,w2,w5,w1],[w2,w64,w5,w1],[w43,w24,w2,w3],[w268,w4,w3,w1],[w167,w5,w1,w18],[w73,w5,w1,w18],[w2,w25,w5,w18],[w43,w2,w5,w18],[w142,w3,w5,w1],[w268,w3,w5,w1],[w43,w37,w2,w3],[w363,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 1) (nx := s7_x_2) (decHints s7_P 6 [6702084]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 19 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w2,w4,w3,w265,w1],[w143,w2,w4,w3,w1],[w2,w4,w3,w1,w364],[w365,w2,w4,w3,w1],[w46,w100,w4,w3,w1],[w100,w2,w3,w5,w1],[w100,w2,w3,w1,w44],[w2,w4,w366,w3,w1],[w2,w4,w3,w1,w367],[w368,w2,w4,w3,w1],[w46,w113,w4,w3,w1],[w113,w31,w2,w1],[w113,w2,w4,w1,w18],[w2,w4,w369,w3,w1],[w2,w4,w3,w266,w1],[w82,w2,w3,w5,w1],[w31,w82,w2,w3,w1],[w82,w2,w4,w3,w18],[w2,w4,w370,w3,w1],[w2,w4,w3,w267,w1],[w46,w2,w3,w5,w1],[w46,w31,w2,w3,w1],[w46,w2,w4,w3,w18],[w46,w30,w2,w4,w3],[w91,w2,w4,w3,w1],[w2,w3,w5,w1,w44],[w24,w2,w3,w5,w1],[w2,w4,w5,w1,w18],[w2,w4,w3,w1,w83],[w43,w2,w4,w3,w1],[w91,w2,w3,w5,w1],[w143,w2,w3,w5,w1],[w2,w5,w1,w18],[w2,w3,w25,w5,w1],[w2,w3,w5,w1,w83],[w43,w2,w3,w5,w1],[w37,w2,w3,w5,w1],[w371,w2,w4,w3,w1],[w87,w2,w4,w3,w1],[w372,w2,w4,w3,w1],[w2,w4,w3,w64,w1],[w167,w2,w4,w3,w1],[w167,w4,w3,w1,w18],[w167,w4,w3,w1],[w73,w4,w3,w1,w18],[w144,w2,w4,w3,w1],[w373,w2,w4,w3,w1],[w2,w4,w130,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 19) (nx := s7_x_3) (decHints s7_P 110 [370063867301163361,2500215462630486712,266753213236316565,338545130748412084,1946235718663340123,4934550631745766401,142778186747196555,13094707059053825243,6149579622452054809,139]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 48 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w100,w2,w4,w3,w1],[w113,w2,w4,w3,w1],[w82,w2,w4,w3,w1],[w46,w2,w4,w3,w1],[w2,w4,w3,w5,w1],[w2,w3,w5,w1],[w31,w2,w3,w1],[w2,w4,w3,w1,w44],[w24,w2,w4,w3,w1],[w2,w4,w3,w1,w18],[w30,w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 48) (nx := s7_x_4) (decHints s7_P 251 [2455467519484371489,12763219697363725234,12817810905478865284,4445372827539894278,18096345270584601345,113646772651082508,2459927650179750876,4269830727902387276,13907400290361851969,287135471615712280,5498811707777089600,15263490788684730644,554470648871523796,7857393632060164876,14995864239881110162,1169194360670138647,15477104660777605569,13883522131698703322,217017270681735179,865319710958128,50333635]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 11 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 11) (nx := s7_x_5) (decHints s7_P 26 [13407939754689832481,12689742634073197331,6]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 12298392341016521388
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s8_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 1080317444951510782
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s9_QM : List Nat := [1,256,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 1929821887073360584
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[3,0,2],false),(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,4,[2,1,3],false),(17361641481138401520,4,[1,0,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(0,0,2)]),(0,[(0,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0,2]],[3,6,7,9,11,12],[0,1,2,4,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,128,512,2048,4096]
def s10_QM : List Nat := [1,2,4,16,32,256,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,4,5,3,1,2,10,8,13,14,12,15,6,7,9,11]]
def s10_d_4 : List (List Nat) := [[w2,w4,w166,w3,w1],[w2,w374,w4,w3,w1],[w24,w2,w4,w114,w3],[w207,w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 7 [50332992]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 4 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w2,w4,w15,w3,w1],[w24,w2,w4,w3,w1],[w112,w2,w4,w3,w1],[w2,w4,w114,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 79 [4766784301503152401,36632442127336250,3819054770026840112,2599720820716929203,16300271062926504377,562]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 4 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 4) (nx := s10_x_5) (decHints s10_P 24 [6926695868701671793,150939611184]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 9852337469565601978
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,128,2048,32768]
def s11_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 17213583384201326306
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s12_QM : List Nat := [1,4,8,16,256,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 139050760241283566
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,256]
def s13_QM : List Nat := [1,16,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2272]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 119910169762726314
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,128,256]
def s14_QM : List Nat := [1,4,16,64,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2784]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 120186155771296940
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (3674993371882992384,4,[2,0,4],false) := mkSlice (w := 8) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (217020518514230019,4,[4,0,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (93823560602965,3,[3,1,2],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (1085102592571150095,7,[1,0,4,3],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (6148914691236517205,7,[3,1,2,4],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SliceProp true s15_R s15_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_18 : SliceProp true s15_R s15_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_19 : SliceProp true s15_R s15_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_20 : SliceProp true s15_R s15_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_21 : SliceProp true s15_R s15_T (281470681808895,4,[1,2,0,3],false) := mkSlice (w := 0) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_22 : SliceProp true s15_R s15_T (18374966859414961920,5,[1,2,0,4],false) := mkSlice (w := 8) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_23 : SliceProp true s15_R s15_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(6124988953138320640,4,[1,2,4],false),(3674993371882992384,4,[2,0,4],false),(1085086035472220160,4,[0,1,3],false),(217020518514230019,4,[4,0,3],false),(93823560602965,3,[3,1,2],false),(4222189076152335,3,[0,1,4],false),(1229782938247303441,4,[3,2,4],false),(3689292520605548544,4,[0,2,3],false),(1080880403494997760,4,[1,0,4],false),(2459565876494606882,3,[2,4,3],false),(3472328296227680304,3,[0,3,4],false),(361700864190383365,4,[3,1,4],false),(1085102592571150095,7,[1,0,4,3],false),(723401728380766730,3,[1,4,3],false),(6148914691236517205,7,[3,1,2,4],false),(1095216660735,3,[0,1,2],false),(71777214294589695,4,[0,1,2,4],false),(12297829382473034410,4,[1,2,4,3],false),(3689348814741910323,7,[0,2,3,4],false),(14757395258967641292,4,[4,3,2,0],true),(13889313184910721216,3,[0,3,4],false),(281470681808895,4,[1,2,0,3],false),(18374966859414961920,5,[1,2,0,4],false),(18446462603027742720,5,[0,1,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_23
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(0,1,2),(1,3,0)]),(2,[(0,1,2),(1,3,0)]),(3,[(2,0,2),(2,0,1)]),(3,[(0,0,1),(0,0,2)]),(4,[]),(5,[]),(6,[(0,0,2)]),(3,[(0,0,1)]),(6,[(2,0,2)]),(7,[]),(1,[]),(6,[]),(2,[]),(8,[]),(9,[]),(8,[(3,1,2)]),(3,[]),(0,[(2,0,1)]),(10,[]),(3,[(2,0,1)]),(3,[(0,0,2)]),(11,[]),(2,[(3,0,1)]),(7,[(0,1,2),(1,3,0)]),(3,[(2,0,2)]),(2,[(1,0,1)]),(12,[]),(11,[(3,0,2)]),(2,[(0,1,2)]),(2,[(3,1,2)]),(13,[]),(0,[]),(1,[(3,0,1)]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(7,[(1,0,1)]),(1,[(1,0,1)]),(22,[]),(12,[(1,0,1),(0,4,2)]),(14,[(0,0,3),(1,2,3)]),(14,[(1,2,3),(0,4,0)]),(8,[(0,1,2),(1,3,0)]),(11,[(0,0,2)]),(12,[(0,2,3),(1,4,1)]),(23,[]),(12,[(3,1,3),(3,4,2)]),(18,[(3,0,2),(3,4,3)]),(12,[(3,1,2),(3,4,3)]),(7,[(0,1,2)]),(14,[(1,1,2),(0,4,0)]),(12,[(2,2,3),(1,0,1)]),(8,[(1,0,1)]),(8,[(0,1,2)]),(14,[(1,1,2),(1,2,3)]),(12,[(3,0,3),(3,4,2)]),(14,[(1,1,3)]),(1,[(0,1,2)]),(14,[(3,1,3),(1,1,2)]),(14,[(1,1,2),(1,4,3)]),(14,[(1,1,2),(2,4,3)]),(12,[(1,0,1),(0,2,3)]),(14,[(1,1,2),(1,1,3)]),(18,[(3,0,3)]),(14,[(1,1,3),(2,4,2)]),(18,[(0,2,3)]),(6,[(0,0,1)]),(6,[(2,0,1)]),(14,[(3,1,3),(1,4,2)]),(14,[(1,2,3),(2,4,1)]),(14,[(3,2,3),(1,4,1)]),(14,[(0,0,3),(1,4,1)]),(14,[(2,0,3),(1,4,1)]),(14,[(1,2,3)]),(12,[(3,1,3)]),(12,[(3,1,2)]),(18,[(1,0,1)]),(14,[(1,1,2),(0,4,3)]),(14,[(1,1,2),(3,4,3)]),(14,[(1,1,2),(0,0,3)]),(12,[(0,2,3)]),(14,[(2,0,3),(1,1,2)]),(18,[(1,0,1),(0,4,2)]),(14,[(2,0,2),(1,4,1)]),(12,[(3,1,3),(1,4,0)]),(18,[(1,0,1),(0,4,3)]),(12,[(3,1,2),(1,4,0)]),(14,[(0,0,3),(1,4,2)]),(14,[(2,0,3)]),(1,[(3,1,2)]),(14,[(0,0,3)]),(14,[(2,1,2),(0,0,3)]),(14,[(1,1,3),(0,4,0)]),(18,[(3,0,2),(0,2,3)]),(18,[(3,0,2)]),(7,[(3,1,2)]),(18,[(3,0,3),(3,4,2)]),(7,[(3,0,1)]),(12,[(3,0,3),(3,1,2)]),(14,[(2,0,1),(1,1,2)]),(18,[(3,1,2),(3,4,3)]),(18,[(3,1,3),(3,4,2)]),(12,[(0,2,3),(1,4,0)]),(14,[(1,1,2),(3,4,0)]),(12,[(3,0,3)]),(12,[(2,2,3)]),(12,[(3,0,2)]),(14,[(2,0,1),(1,1,3)]),(14,[(2,0,1),(1,4,2)]),(14,[(3,1,3),(3,4,0)]),(14,[(2,0,2),(1,2,3)]),(14,[(1,2,3),(3,4,0)]),(14,[(1,2,3),(2,4,0)]),(14,[(1,1,2)]),(12,[(1,0,1)]),(14,[(2,0,1)]),(14,[(3,1,3)]),(18,[(3,1,2)]),(14,[(3,2,3)]),(18,[(3,1,3)]),(14,[(2,0,2)]),(14,[(2,1,2)]),(14,[(3,2,3),(3,4,0)]),(18,[(3,1,3),(0,2,3)]),(14,[(2,0,3),(3,2,3)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,7,10,11,12,13,14,15,17,19,21,23,24],[0,1,4,6,8,9,16,18,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,16777216]
def s15_QM : List Nat := [1,2,16,64,256,512,65536,262144,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 131 131 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[11,10,44,14,32,51,17,13,22,12,27,38,19,37,34,39],[15,36,6,31,41,40,35,0,5,16,86,96,25,71,81,20],[21,29,60,69,47,80,79,119,94,28,100,30,112,26,49,2],[23,110,62,120,46,18,8,131,82,61,108,65,95,111,157,159],[319,85,7,135,145,175,52,132,133,140,141,143,50,53,134,136],[137,139,150,156,171,45,238,66,125,142,183,231,54,56,432,3],[146,154,158,163,226,420,435,92,121,149,151,160,172,178,212,214],[283,358,444,458,102,144,147,148,155,161,162,164,166,167,201,203],[217,230,252,308,310,327,329,350,354,365,367,372,378,436,77,83],[123,126,1,138,152,153,169,176,179,200,219,236,240,241,253,262],[282,345,349,366,370,371,398,400,406,419,440,511,122,124,168,173],[177,205,206,207,215,216,218,224,227,228,229,234,235,242,244,245],[248,254,256,257,260,265,280,297,301,302,315,316,317,318,322,323],[328,333,343,353,369,375,376,384,387,391,405,415,428,433,439,442],[457,465,466,165,170,174,204,208,209,211,213,220,222,223,225,232],[239,243,246,247,251,255,259,261,264,268,269,274,276,277,281,286],[289,290,304,309,311,312,313,314,321,324,325]]
def s15_d_2 : List (List Nat) := [[w22,w168,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 1 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w5,w47,w7,w9],[w47,w84,w7,w9],[w4,w131,w47,w7],[w2,w269,w5,w7],[w92,w84,w7,w1],[w19,w92,w84,w1],[w22,w55,w9,w6],[w168,w5,w9,w0],[w22,w169,w3,w9],[w8,w5,w7,w68],[w8,w5,w13,w40],[w84,w7,w9,w6],[w8,w93,w5,w7],[w22,w168,w2,w1],[w5,w49,w1,w170],[w2,w5,w375,w7],[w5,w270,w7,w6],[w65,w45,w5,w7],[w84,w7,w271,w6],[w8,w84,w7,w1],[w272,w8,w13,w0],[w8,w145,w7,w6],[w8,w145,w13,w0],[w11,w5,w146,w0],[w94,w5,w7,w6],[w94,w5,w13,w0],[w11,w94,w5,w0],[w65,w8,w5,w7],[w8,w5,w13,w66],[w8,w5,w7,w171],[w8,w5,w172,w1],[w11,w8,w5,w172],[w5,w208,w13,w0],[w11,w5,w273,w0],[w11,w59,w273,w0],[w11,w94,w59,w0],[w5,w274,w67,w0],[w8,w115,w56,w1],[w52,w5,w376,w0],[w8,w145,w7,w0],[w94,w5,w7,w0],[w14,w94,w5,w0],[w5,w131,w7,w6],[w11,w5,w131,w0],[w275,w65,w5,w7],[w94,w65,w5,w7],[w11,w5,w208,w0],[w11,w5,w116,w0],[w11,w59,w131,w0],[w11,w59,w208,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 1) (nx := s15_x_2) (decHints s15_P 24 [15905830824582799307,16442445758177441276,5605703855596418256,213123295]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 50 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w54,w5,w7,w9,w0],[w5,w47,w1,w9,w0],[w69,w3,w5,w7,w9],[w15,w5,w7,w9,w6],[w4,w27,w7,w9,w6],[w4,w3,w47,w7,w9],[w47,w84,w1,w9,w0],[w4,w131,w47,w1,w0],[w4,w47,w7,w9],[w58,w15,w3,w50,w0],[w22,w2,w209,w1,w0],[w22,w210,w2,w3,w1],[w8,w95,w5,w1,w0],[w276,w2,w5,w1,w0],[w2,w5,w47,w7,w1],[w19,w2,w5,w47,w1],[w141,w2,w69,w5,w7],[w46,w211,w5,w1,w0],[w92,w84,w1,w0],[w92,w4,w47,w7,w1],[w19,w92,w4,w47,w1],[w2,w47,w84,w7,w1],[w19,w2,w47,w84,w1],[w277,w2,w4,w47,w7],[w2,w4,w269,w3,w7],[w10,w5,w60,w9,w0],[w4,w10,w1,w173,w0],[w10,w5,w53,w9,w0],[w10,w5,w1,w173,w0],[w10,w5,w101,w9,w0],[w10,w212,w5,w1,w0],[w58,w10,w5,w7,w0],[w88,w4,w7,w9,w6],[w58,w4,w10,w7,w6],[w4,w10,w7,w68,w6],[w58,w4,w10,w38,w0],[w22,w62,w10,w1,w0],[w46,w147,w5,w1,w0],[w10,w5,w1,w213,w0],[w214,w10,w5,w1,w0],[w377,w2,w5,w1,w0],[w74,w2,w5,w56,w0],[w22,w74,w37,w2,w0],[w2,w5,w378,w1,w0],[w74,w75,w2,w5,w0],[w2,w5,w1,w379,w0],[w74,w70,w5,w1,w0],[w74,w2,w5,w53,w0],[w74,w2,w5,w101,w0],[w380,w2,w5,w1,w0],[w2,w5,w7,w278,w0],[w381,w2,w5,w1,w0],[w2,w5,w1,w66,w124],[w117,w5,w28,w1,w0],[w2,w5,w1,w382,w0],[w117,w2,w5,w1,w102],[w383,w2,w5,w1,w0],[w10,w28,w1,w0,w32],[w10,w5,w28,w7,w0],[w14,w10,w5,w28,w0],[w22,w71,w10,w1,w0],[w46,w75,w10,w5,w0],[w46,w10,w5,w53,w0],[w10,w5,w53,w215,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 50) (nx := s15_x_3) (decHints s15_P 54 [13190988176151006669,1135185350147243196,1008163513756925367,13372065858484034448,17874635137417804988,4754882081370414965,6557302472027453279,13307568]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w216,w10,w5,w53,w0],[w384,w2,w5,w53,w0],[w8,w4,w77,w7,w6],[w279,w2,w4,w7,w6],[w48,w5,w7,w9,w0],[w12,w5,w7,w9,w6],[w12,w4,w3,w7,w68],[w100,w5,w7,w9,w6],[w22,w27,w1,w9,w6],[w5,w55,w9,w0,w6],[w5,w49,w1,w9,w6],[w5,w27,w7,w9,w6],[w3,w55,w9,w0,w32],[w22,w3,w55,w9,w0],[w169,w3,w5,w9,w0],[w3,w5,w49,w7,w9],[w8,w5,w7,w9,w6],[w8,w5,w13,w9,w0],[w8,w5,w1,w40,w6],[w8,w5,w1,w68,w0],[w8,w5,w7,w9,w0],[w8,w5,w1,w40,w0],[w8,w5,w1,w40],[w217,w2,w5,w1,w6],[w2,w5,w101,w9,w6],[w2,w5,w1,w218,w6],[w103,w5,w7,w9,w6],[w143,w5,w7,w9,w6],[w45,w5,w7,w9,w6],[w58,w2,w5,w7,w6],[w2,w5,w7,w68,w6],[w2,w5,w13,w40,w6],[w45,w5,w1,w40,w6],[w58,w2,w5,w38,w0],[w148,w5,w1,w40,w0],[w8,w4,w3,w7,w68],[w8,w4,w3,w13,w40],[w58,w4,w174,w3,w0],[w58,w149,w4,w3,w0],[w280,w2,w150,w1,w0],[w219,w150,w1,w0],[w8,w104,w5,w1,w0],[w2,w281,w150,w1,w0],[w11,w52,w2,w5,w0],[w8,w93,w5,w1,w0],[w2,w93,w5,w7,w6],[w2,w93,w5,w13,w0],[w17,w8,w5,w7,w6],[w17,w8,w5,w13,w0],[w11,w17,w8,w5,w0],[w17,w8,w5,w7,w0],[w14,w17,w8,w5,w0],[w17,w45,w5,w7,w6],[w8,w93,w4,w3,w7],[w46,w220,w5,w1,w0],[w2,w48,w5,w1,w66],[w2,w48,w125,w1,w0],[w87,w26,w2,w5,w0],[w26,w2,w20,w5,w0],[w26,w2,w3,w33,w0],[w221,w26,w2,w3,w0],[w31,w26,w2,w20,w0],[w222,w26,w2,w3,w0],[w26,w2,w20,w33,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 50) (nx := s15_x_3) (decHints s15_P 68 [13285473017721385335,7058863902944192437,1089518235058835405,8871174409786881470,17847988915224395279,12807318911865262048,12690881742995504305,9802086752299254268,3568022069195]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_2 : List (List Nat) := [[w223,w26,w2,w20,w0],[w11,w29,w12,w5,w0],[w2,w5,w282,w18,w0],[w11,w12,w2,w23,w5],[w205,w12,w5,w56,w1],[w175,w2,w5,w1,w0],[w8,w175,w5,w1,w0],[w22,w2,w224,w3,w1],[w176,w103,w5,w1,w0],[w8,w283,w5,w1,w0],[w78,w2,w5,w1,w225],[w46,w132,w5,w1,w0],[w385,w2,w5,w1,w0],[w2,w386,w5,w1,w0],[w2,w61,w5,w1,w225],[w151,w5,w1,w67,w0],[w8,w284,w5,w1,w0],[w152,w5,w1,w67,w0],[w2,w4,w28,w7,w6],[w4,w28,w7,w6],[w118,w2,w5,w49,w1],[w2,w5,w387,w1,w0],[w8,w5,w55,w1,w0],[w8,w5,w49,w1,w0],[w8,w5,w49,w1],[w22,w46,w27,w1,w6],[w22,w2,w55,w1,w6],[w168,w2,w5,w1,w0],[w11,w2,w5,w49,w0],[w46,w5,w49,w1,w6],[w226,w2,w5,w1,w6],[w2,w5,w227,w1,w6],[w22,w169,w2,w3,w1],[w141,w2,w5,w49,w7],[w8,w133,w5,w1,w0],[w388,w2,w5,w1,w0],[w132,w105,w5,w1,w0],[w389,w2,w105,w5,w0],[w8,w105,w5,w1,w0],[w11,w2,w105,w5,w0],[w8,w228,w5,w1,w0],[w11,w2,w228,w5,w0],[w29,w8,w5,w13,w0],[w11,w29,w8,w5,w0],[w28,w1,w18,w0,w32],[w5,w270,w1,w0,w6],[w65,w45,w5,w1,w0],[w45,w25,w5,w7,w6],[w45,w5,w1,w66,w6],[w43,w45,w5,w7,w6],[w8,w45,w23,w5,w1],[w75,w45,w5,w1,w6],[w45,w106,w5,w7,w1],[w45,w84,w7,w1,w6],[w285,w45,w7,w1,w6],[w45,w5,w7,w271,w6],[w390,w45,w5,w7,w6],[w8,w45,w5,w7,w1],[w11,w72,w2,w5,w0],[w11,w8,w2,w23,w5],[w11,w8,w2,w5,w7],[w8,w82,w5,w13,w0],[w46,w8,w5,w13,w0],[w2,w5,w13,w170,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_2 : LevelN true s15_T 4 s15_d_4_2 := levelStep_fast (nl := 50) (nx := s15_x_3) (decHints s15_P 83 [15544087321453376977,14391271161391347140,1971269511198127537,9654035048706471469,2268566205054302783,5512912495645315830,13672186374605511916,18147286265370459995,1066204589180272579,17059124990864129583,4591809008]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_3 : List (List Nat) := [[w8,w91,w5,w13,w0],[w8,w286,w5,w13,w0],[w8,w5,w13,w76,w0],[w287,w8,w5,w13,w0],[w52,w8,w5,w13,w0],[w8,w2,w33,w1,w0],[w11,w8,w82,w5,w0],[w11,w134,w2,w5,w0],[w11,w8,w96,w5,w0],[w11,w8,w288,w5,w0],[w11,w8,w2,w33,w0],[w11,w8,w2,w59,w0],[w11,w8,w91,w5,w0],[w2,w5,w146,w1,w0],[w289,w2,w5,w1,w0],[w8,w2,w5,w1,w66],[w290,w2,w5,w1,w0],[w8,w2,w5,w56,w1],[w8,w103,w23,w5,w1],[w8,w103,w5,w7,w1],[w8,w2,w125,w1,w0],[w92,w8,w5,w13,w0],[w11,w92,w8,w5,w0],[w41,w8,w115,w1,w0],[w8,w115,w5,w13,w0],[w11,w8,w115,w5,w0],[w52,w8,w5,w7,w6],[w11,w52,w8,w5,w0],[w8,w5,w13,w67,w0],[w8,w145,w1,w0,w6],[w85,w8,w5,w7,w6],[w85,w8,w5,w13,w0],[w8,w72,w5,w13,w0],[w11,w8,w72,w5,w0],[w5,w146,w1,w0,w6],[w94,w5,w1,w0,w6],[w65,w8,w5,w1,w0],[w8,w25,w5,w7,w6],[w8,w25,w5,w13,w0],[w11,w8,w25,w5,w0],[w8,w5,w1,w66,w6],[w8,w5,w1,w171,w0],[w43,w8,w5,w7,w6],[w43,w8,w5,w13,w0],[w75,w8,w5,w1,w6],[w11,w8,w23,w5,w1],[w11,w8,w23,w5],[w8,w86,w5,w1,w0],[w41,w8,w5,w7,w1],[w11,w8,w5,w7],[w8,w5,w13,w170,w0],[w8,w229,w5,w13,w0],[w291,w8,w5,w13,w0],[w8,w33,w1,w0],[w11,w8,w134,w5,w0],[w11,w8,w33,w0],[w11,w8,w59,w5,w0],[w11,w8,w59,w0],[w8,w391,w5,w1,w0],[w5,w79,w1,w67,w0],[w85,w5,w79,w1,w0],[w8,w25,w79,w1,w0],[w8,w23,w79,w1,w0],[w8,w5,w274,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_3 : LevelN true s15_T 4 s15_d_4_3 := levelStep_fast (nl := 50) (nx := s15_x_3) (decHints s15_P 114 [13091982816801926939,140789566400066044,16211093799403347915,7131607304970902475,1563610546601676108,2264311144677307592,17781389116100778776,1085437788812340032,18392493009250804724,14632550270180989762,17595301974122490715,2169399051520847682,5696521278745939691,12805638296955728112,7801062828495781553,2662967502799422031]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_4 : List (List Nat) := [[w8,w5,w392,w1,w0],[w177,w5,w1,w67,w0],[w8,w393,w5,w1,w0],[w37,w8,w115,w1,w0],[w52,w8,w5,w7,w0],[w14,w52,w8,w5,w0],[w8,w394,w1,w0],[w8,w145,w1,w0],[w85,w8,w5,w7,w0],[w8,w5,w146,w1,w0],[w5,w146,w1,w0],[w94,w5,w1,w0],[w97,w8,w5,w1,w0],[w8,w25,w5,w7,w0],[w14,w8,w25,w5,w0],[w8,w289,w5,w1,w0],[w8,w5,w1,w102,w0],[w8,w395,w5,w1,w0],[w8,w5,w1,w66,w0],[w8,w5,w1,w66],[w43,w8,w5,w7,w0],[w8,w290,w5,w1,w0],[w8,w5,w56,w1,w0],[w8,w5,w56,w1],[w75,w8,w5,w1,w0],[w14,w8,w23,w5,w1],[w8,w125,w1,w0],[w2,w5,w178,w1,w6],[w2,w5,w28,w7,w6],[w5,w178,w28,w1,w6],[w230,w5,w28,w1,w6],[w5,w131,w1,w0,w6],[w5,w28,w7,w0,w6],[w5,w28,w7,w6],[w14,w5,w28,w0,w6],[w5,w28,w13,w0,w6],[w11,w5,w28,w0,w6],[w11,w5,w28,w0],[w11,w97,w2,w5,w0],[w65,w2,w5,w7,w6],[w65,w2,w5,w13,w0],[w11,w65,w2,w5,w0],[w275,w65,w5,w1,w0],[w94,w65,w5,w1,w0],[w65,w2,w5,w7,w0],[w65,w2,w5,w7],[w14,w65,w2,w5,w0],[w142,w5,w13,w0,w6],[w11,w142,w5,w0,w6],[w2,w179,w5,w7,w6],[w2,w5,w13,w66,w6],[w2,w5,w7,w171,w6],[w2,w5,w7,w231,w6],[w22,w2,w71,w1,w6],[w11,w2,w5,w56,w0],[w11,w2,w5,w153,w0],[w11,w75,w2,w5,w0],[w11,w2,w23,w5,w7],[w11,w2,w5,w172,w0],[w11,w2,w23,w33,w0],[w134,w2,w23,w5,w1],[w2,w5,w396,w1,w6],[w46,w75,w2,w5,w6],[w11,w75,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_4 : LevelN true s15_T 4 s15_d_4_4 := levelStep_fast (nl := 50) (nx := s15_x_3) (decHints s15_P 141 [13093313625882319707,6614408721086479541,5542545727102405918,1951959965298858271,12889778023217175309,5185257098857634661,8897736902019701423,8871101516283337805,14662455904343891067,1065999590044277883,14119862292000296315,1980277687129130799,14750891592765140091,5515555996833922446,18018722253068434527,8870819659253574853,13078432343460528447,12808372593122885884,24583]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_5 : List (List Nat) := [[w11,w2,w23,w5,w13],[w11,w2,w5,w172,w6],[w22,w134,w2,w5,w1],[w397,w2,w5,w1,w6],[w11,w2,w107,w5,w0],[w5,w116,w1,w0,w6],[w11,w2,w86,w5,w0],[w11,w41,w2,w5,w7],[w11,w41,w2,w59,w0],[w2,w84,w7,w1,w6],[w292,w2,w7,w1,w6],[w180,w2,w5,w7,w1],[w2,w5,w1,w398,w6],[w285,w2,w7,w1,w6],[w11,w2,w5,w7,w119],[w154,w11,w2,w5,w7],[w2,w96,w5,w7,w6],[w2,w59,w7,w6],[w19,w180,w2,w5,w1],[w399,w2,w5,w1,w6],[w11,w2,w5,w76,w0],[w134,w2,w5,w13,w0],[w2,w5,w13,w225,w6],[w2,w96,w5,w13,w0],[w180,w2,w5,w13,w0],[w272,w2,w13,w0,w6],[w5,w400,w13,w0,w6],[w401,w5,w13,w0,w6],[w11,w5,w181,w0,w6],[w11,w293,w5,w0,w6],[w11,w59,w181,w0,w6],[w11,w293,w59,w0,w6],[w11,w65,w2,w59,w0],[w11,w180,w2,w5,w0],[w2,w59,w33,w0],[w11,w2,w56,w33,w0],[w11,w5,w181,w0],[w11,w59,w181,w0],[w11,w97,w2,w59,w0],[w28,w182,w1,w0,w32],[w402,w5,w28,w1,w0],[w5,w28,w182,w7,w0],[w14,w5,w28,w182,w0],[w5,w28,w403,w1,w0],[w404,w5,w28,w1,w0],[w97,w405,w5,w1,w0],[w22,w2,w294,w3,w1],[w70,w5,w1,w406,w0],[w147,w5,w1,w232,w0],[w132,w295,w5,w1,w0],[w61,w5,w116,w1,w0],[w407,w61,w5,w1,w0],[w296,w2,w86,w5,w0],[w14,w3,w5,w116,w0],[w148,w103,w5,w1,w0],[w292,w2,w1,w38,w0],[w233,w155,w5,w1,w0],[w297,w2,w33,w1,w0],[w8,w4,w156,w7,w6],[w85,w80,w4,w7,w6],[w21,w4,w20,w7],[w234,w21,w34,w3,w0],[w234,w21,w4,w20,w0],[w20,w25,w33,w28,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_5 : LevelN true s15_T 4 s15_d_4_5 := levelStep_fast (nl := 50) (nx := s15_x_3) (decHints s15_P 99 [13093325171492330619,17373769978372629495,8897928744366710753,6659922023538187356,17712427609533461340,14251023955062979457,6654067088198137041,16126084135950175516,1279045369786905776,14684932366015712028,2039320063978970189,13004086523074497308,835262]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_6 : List (List Nat) := [[w142,w20,w25,w33,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_6 : LevelN true s15_T 4 s15_d_4_6 := levelStep_fast (nl := 50) (nx := s15_x_3) (decHints s15_P 1 [203]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := ((s15_d_4_0 ++ (s15_d_4_1 ++ s15_d_4_2)) ++ ((s15_d_4_3 ++ s15_d_4_4) ++ (s15_d_4_5 ++ s15_d_4_6)))
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append (LevelN_append s15_l_4_0 (LevelN_append s15_l_4_1 s15_l_4_2)) (LevelN_append (LevelN_append s15_l_4_3 s15_l_4_4) (LevelN_append s15_l_4_5 s15_l_4_6)))
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 385 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := [[w54,w5,w1,w9,w0],[w69,w3,w5,w1,w9,w0],[w15,w5,w1,w9,w0,w6],[w15,w3,w1,w9,w0,w32],[w22,w15,w3,w1,w9,w0],[w15,w3,w5,w7,w9,w0],[w3,w27,w1,w9,w0,w16],[w54,w3,w1,w9,w0,w16],[w78,w15,w3,w1,w9,w0],[w15,w3,w7,w9,w0,w16],[w15,w3,w60,w9,w0,w16],[w15,w3,w1,w183,w0,w16],[w4,w27,w1,w9,w0,w6],[w4,w3,w55,w9,w0],[w4,w3,w27,w7,w9,w0],[w54,w4,w3,w7,w9,w0],[w4,w3,w47,w1,w9,w0],[w4,w47,w1,w9,w0],[w4,w69,w3,w7,w9],[w4,w15,w3,w7,w9,w6],[w4,w15,w3,w13,w9,w0],[w4,w15,w3,w1,w68,w0],[w126,w15,w3,w1,w9,w0],[w35,w4,w15,w3,w7,w9],[w15,w3,w7,w9,w50,w0],[w58,w4,w15,w3,w7,w0],[w54,w2,w5,w7,w1,w0],[w54,w2,w5,w1,w0,w51],[w19,w54,w2,w5,w1,w0],[w14,w54,w2,w5,w1,w0],[w2,w5,w209,w1,w0],[w210,w2,w3,w5,w1,w0],[w2,w95,w5,w1,w0,w6],[w2,w95,w3,w1,w0,w32],[w22,w2,w95,w3,w1,w0],[w2,w298,w5,w1,w0],[w2,w235,w3,w5,w1,w0],[w22,w127,w2,w3,w1,w0],[w2,w5,w47,w1,w0],[w2,w69,w5,w1,w18,w0],[w2,w69,w3,w5,w7,w1],[w19,w2,w69,w3,w5,w1],[w2,w211,w5,w1,w0],[w8,w15,w5,w1,w0],[w2,w15,w5,w7,w1,w6],[w11,w2,w15,w5,w0],[w408,w2,w3,w1,w0,w16],[w78,w2,w95,w3,w1,w0],[w2,w47,w1,w0,w16],[w15,w3,w1,w42,w0,w16],[w15,w3,w1,w184,w0,w16],[w2,w4,w49,w1,w6],[w2,w4,w27,w7,w1,w6],[w226,w2,w4,w3,w1,w0],[w2,w4,w3,w227,w1,w0],[w2,w4,w3,w299,w1,w0],[w8,w4,w95,w3,w1,w0],[w276,w2,w4,w3,w1,w0],[w2,w4,w409,w1,w0],[w2,w4,w3,w47,w7,w1],[w19,w2,w4,w3,w47,w1],[w92,w4,w47,w1,w0],[w2,w47,w84,w1,w0],[w277,w2,w4,w47,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 337 [17375133436532713654,7184930470110492864,5087245392647360461,6596507889293835184,15810778657720064955,13906233556297234447,11221090055516679049,15833417954226560955,15842385838286288415,7058300664668028175,17874560391588024027,1142592375547277680,11002585860929216766,5447299018810691789,795896582420619014,16282379284833570587,17363095515254817270,1918727744383880735,1088632586098155953,12249840582863162268,10447523731664468239,13021227127185060848,1202929492646675448,17907920706504166161,86115818108836609,7052973130732252078,12973631493277203129,13382923196198271920,17415904341809279409,18023651155841358720,17441051707689382413,11176557530800970659,10445008051522706331,12362396323841554191,11088691012589451673,3394475653128649131,9857002555876252574,11149744609362390299,1741400764430879]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w2,w4,w47,w7,w1],[w19,w2,w4,w47,w1],[w141,w2,w4,w69,w3,w7],[w21,w4,w69,w3,w1],[w2,w4,w3,w7,w410,w1],[w4,w15,w3,w13,w76,w0],[w411,w2,w4,w3,w13,w0],[w15,w3,w1,w42,w50,w0],[w10,w5,w1,w9,w0,w16],[w39,w10,w5,w1,w9,w0],[w4,w10,w1,w9,w0,w32],[w22,w4,w10,w1,w9,w0],[w4,w10,w5,w7,w9,w0],[w10,w23,w5,w1,w9,w0],[w10,w5,w1,w9,w0,w32],[w22,w10,w5,w1,w9,w0],[w41,w10,w5,w1,w9,w0],[w10,w5,w7,w9,w0],[w88,w4,w1,w9,w0,w6],[w88,w4,w3,w7,w9,w0],[w4,w3,w10,w60,w9,w0],[w4,w61,w10,w1,w9,w0],[w157,w4,w10,w1,w9,w0],[w4,w10,w7,w9,w0,w6],[w4,w10,w7,w9,w6],[w4,w10,w13,w9,w0,w6],[w4,w10,w1,w68,w0,w6],[w4,w3,w135,w1,w9,w0],[w3,w135,w1,w9,w0],[w4,w10,w7,w9,w38,w0],[w58,w4,w3,w10,w7,w0],[w300,w2,w5,w1,w0],[w2,w10,w5,w1,w98,w0],[w62,w10,w5,w1,w0],[w2,w158,w10,w5,w1,w0],[w22,w24,w2,w10,w1,w0],[w147,w2,w5,w1,w0],[w2,w10,w5,w60,w1,w0],[w2,w185,w10,w5,w1,w0],[w29,w10,w1,w0,w32],[w29,w10,w5,w7,w1,w0],[w29,w10,w5,w1,w0,w51],[w19,w29,w10,w5,w1,w0],[w14,w29,w10,w5,w1,w0],[w2,w10,w5,w1,w236,w0],[w2,w23,w5,w1,w136,w0],[w22,w2,w5,w1,w136,w0],[w74,w37,w2,w5,w0],[w74,w2,w23,w5,w1,w0],[w74,w2,w5,w1,w0,w32],[w22,w74,w2,w5,w1,w0],[w74,w41,w2,w5,w1,w0],[w74,w2,w5,w7,w0],[w2,w10,w237,w5,w1,w0],[w2,w10,w5,w137,w1,w0],[w2,w10,w5,w137,w0],[w186,w2,w10,w5,w0],[w2,w25,w5,w1,w0,w124],[w43,w2,w5,w1,w0,w124],[w186,w2,w5,w0],[w117,w2,w25,w5,w1,w0],[w117,w2,w5,w1,w83,w0],[w117,w43,w2,w5,w1,w0],[w117,w37,w2,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 334 [7060445446215770075,13518569616005127131,1007040161214215727,4552477298946682768,111388330536186877,6594131027684357556,284628441409477512,3743603292669273075,13214607500477694707,13320390060486643133,3688535899470263165,12937427517965809839,13294679837480040838,17388384911654944189,12745383805472434948,13369087949535392021,2661689343889552821,6564853023695899511,12719775168372899675,16265174156959046549,7615364985416709728,17319583783851866203,13093760375538278801,12318610635040600069,13078326184728203016,17617920522195051505,17319718748450999053,7629903553977101,6574511729594330243,12759777145618133976,12804634253575918549,5514014604308208389,16936753002867002865,14654174090512747232,16112487452944424712,2457468356008624]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := [[w2,w156,w10,w5,w1,w0],[w10,w5,w28,w1,w0],[w97,w2,w10,w5,w1,w0],[w2,w10,w25,w1,w0,w32],[w2,w10,w25,w5,w7,w0],[w14,w2,w10,w25,w5,w0],[w187,w10,w5,w1,w0],[w2,w10,w5,w1,w102,w0],[w2,w10,w5,w1,w66,w0],[w43,w2,w10,w5,w7,w0],[w71,w10,w5,w1,w0],[w2,w10,w5,w56,w1,w0],[w22,w37,w2,w10,w1,w0],[w75,w2,w10,w5,w1,w0],[w70,w10,w5,w1,w0],[w2,w10,w5,w53,w1,w0],[w2,w10,w5,w53,w0],[w188,w2,w10,w5,w0],[w2,w10,w5,w101,w1,w0],[w107,w10,w5,w1,w0],[w2,w10,w86,w5,w1,w0],[w10,w5,w7,w1,w42,w0],[w10,w5,w1,w42,w0],[w2,w5,w7,w1,w189,w0],[w2,w5,w1,w189,w0],[w301,w2,w5,w7,w1,w0],[w21,w10,w5,w1,w0],[w2,w155,w5,w1,w0],[w2,w190,w5,w1,w0],[w2,w10,w33,w1,w0],[w2,w10,w125,w1,w0],[w88,w2,w4,w7,w1,w6],[w412,w2,w4,w3,w1,w0],[w62,w4,w3,w77,w0],[w413,w2,w4,w3,w1,w0],[w8,w4,w77,w1,w0,w6],[w8,w4,w10,w7,w1,w6],[w279,w2,w4,w1,w0,w6],[w2,w4,w77,w7,w6],[w11,w2,w4,w77,w0,w6],[w2,w135,w1,w0,w6],[w4,w10,w1,w42,w0,w6],[w4,w10,w7,w1,w42,w6],[w11,w2,w4,w10,w7,w6],[w4,w10,w1,w76,w0,w6],[w11,w2,w4,w10,w13,w0],[w4,w10,w13,w76,w0,w6],[w11,w2,w4,w414,w0,w6],[w2,w34,w3,w77,w0],[w2,w4,w20,w77,w0],[w2,w4,w3,w7,w278,w0],[w2,w3,w415,w1,w0],[w416,w2,w3,w135,w1,w0],[w4,w10,w1,w42,w38,w0],[w81,w3,w5,w1,w9,w0],[w4,w3,w79,w1,w9,w0],[w4,w81,w3,w7,w9,w0],[w4,w48,w5,w1,w9,w0],[w48,w5,w1,w9,w0],[w4,w3,w48,w7,w9,w0],[w21,w4,w3,w7,w9,w0],[w3,w5,w79,w1,w9,w0],[w12,w5,w1,w9,w0,w6],[w12,w3,w5,w7,w9,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 354 [6587194392837577623,14631621693901069259,7502628504745146758,4457171594007743990,7392846722861232567,13452497852232118363,13369105506893791637,1439001214773736885,9265510270150505243,3717905830795854047,17811619639076018961,1979090082339691533,1950406144233103131,1954052078591852767,6881504600131698715,6599380741240953517,12720846415089480600,13296236359215789493,14653325158834993669,12735816588225275665,3484390879080220800,1945611230537549824,7149010426332381232,7722278643170721798,1006426609834220427,7786151586019799900,16086149213111957435,8911272826866480576,13518429061894421315,4887306625251584939,2286549086982241210,3763517475416955569,13671720865075704643,6576103239450210740,16107277228165516364,13221457967955490752,16094681881908659645,3858175936]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := [[w31,w12,w3,w7,w9,w0],[w12,w4,w3,w7,w9,w16],[w12,w4,w3,w7,w9,w6],[w12,w4,w3,w1,w68,w0],[w120,w12,w4,w3,w7,w9],[w4,w3,w5,w55,w9,w0],[w22,w191,w2,w3,w1,w0],[w78,w2,w5,w1,w9,w0],[w2,w3,w5,w60,w9,w0],[w2,w3,w5,w1,w183,w0],[w2,w61,w5,w1,w9,w0],[w2,w4,w5,w7,w9,w6],[w2,w4,w5,w1,w40,w6],[w217,w2,w4,w3,w1,w0],[w2,w4,w3,w53,w9,w0],[w2,w4,w3,w1,w173,w0],[w2,w4,w3,w101,w9,w0],[w2,w4,w3,w1,w218,w0],[w22,w2,w4,w3,w1,w40],[w2,w4,w3,w212,w1,w0],[w5,w27,w1,w9,w0,w6],[w3,w27,w1,w9,w0,w32],[w22,w3,w27,w1,w9,w0],[w3,w5,w55,w9,w0],[w3,w5,w49,w1,w9,w0],[w3,w5,w27,w7,w9,w0],[w8,w5,w1,w9,w0,w6],[w8,w5,w1,w9,w0],[w2,w23,w5,w1,w9,w6],[w22,w2,w5,w1,w9,w6],[w2,w5,w7,w9,w0,w6],[w2,w5,w7,w9,w6],[w2,w5,w13,w9,w0,w6],[w2,w5,w1,w40,w0,w6],[w2,w5,w1,w40,w6],[w2,w5,w1,w68,w0,w6],[w2,w3,w5,w417,w1,w0],[w22,w238,w2,w3,w1,w0],[w217,w2,w3,w5,w1,w0],[w2,w3,w23,w5,w1,w40],[w2,w3,w5,w53,w9,w0],[w2,w3,w5,w1,w173,w0],[w2,w3,w5,w101,w9,w0],[w2,w3,w5,w1,w218,w0],[w22,w2,w3,w5,w1,w40],[w2,w3,w212,w5,w1,w0],[w2,w5,w7,w9,w38,w0],[w58,w2,w3,w5,w7,w0],[w2,w5,w1,w40,w192,w0],[w2,w5,w1,w192,w0],[w58,w31,w2,w3,w7,w0],[w57,w4,w3,w60,w9,w0],[w57,w4,w3,w7,w9,w0],[w418,w2,w4,w3,w60,w0],[w2,w4,w3,w419,w1,w0],[w8,w4,w3,w7,w9,w6],[w8,w4,w3,w13,w9,w0],[w8,w4,w3,w1,w40,w6],[w8,w4,w3,w1,w68,w0],[w8,w4,w3,w7,w9,w0],[w8,w4,w3,w1,w40,w0],[w8,w4,w3,w1,w40],[w2,w4,w3,w7,w68,w0],[w58,w2,w4,w3,w7,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 261 [17669026923628924785,585269352366191668,18068687110583728667,13059085351847156864,9205628665473221874,14624401329204083895,13471873665309455798,12644853742575320971,15190887264751173885,12615375164486154236,12759893049575420926,9346576389620044261,12778113467666896888,17347706746553391893,10952296746837980740,13776766010733883411,4319853401452899058,3506038124419691507,460862476158090623,4897720682752962832,1945585413203901425,17805951927310843808,11598446912161823040,17850607278417969343,9216607563208012007,12805340890325383164,6319018911834681520,3744009681190629557,4556493846127510263,13438593400192693636,5715999605856204981,3687315376]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := [[w2,w4,w3,w7,w68,w6],[w2,w4,w3,w13,w40,w6],[w420,w2,w4,w3,w13,w0],[w52,w4,w3,w1,w68,w0],[w4,w174,w3,w7,w9,w0],[w58,w63,w4,w3,w9,w0],[w58,w63,w4,w3,w0],[w149,w4,w3,w7,w9,w0],[w58,w2,w4,w3,w50,w0],[w58,w2,w4,w3,w38,w0],[w58,w21,w4,w3,w7,w0],[w21,w4,w3,w1,w302,w0],[w148,w4,w3,w1,w40,w0],[w303,w2,w5,w1,w0],[w2,w304,w3,w5,w1,w0],[w2,w159,w23,w5,w1,w0],[w22,w2,w159,w5,w1,w0],[w2,w305,w5,w1,w0],[w63,w2,w5,w1,w0,w6],[w2,w3,w150,w1,w0],[w421,w2,w3,w1,w0],[w280,w2,w239,w3,w1,w0],[w2,w121,w5,w1,w0],[w31,w2,w121,w1,w0],[w219,w4,w121,w1,w0],[w2,w121,w150,w1,w0],[w422,w2,w121,w1,w0],[w2,w4,w423,w121,w0],[w2,w104,w5,w1,w0,w6],[w2,w281,w3,w1,w0],[w8,w104,w4,w3,w1,w0],[w78,w17,w2,w5,w1,w0],[w17,w2,w61,w5,w1,w0],[w17,w2,w4,w5,w7,w6],[w2,w3,w5,w424,w1,w0],[w2,w3,w5,w425,w1,w0],[w22,w240,w2,w3,w1,w0],[w52,w2,w5,w1,w0,w6],[w2,w93,w5,w1,w0,w6],[w17,w8,w5,w1,w0,w6],[w17,w8,w5,w1,w0],[w17,w2,w23,w5,w1,w6],[w22,w17,w2,w5,w1,w6],[w17,w2,w5,w7,w0,w6],[w17,w2,w5,w7,w6],[w14,w17,w2,w5,w0,w6],[w17,w2,w5,w13,w0,w6],[w11,w17,w2,w5,w0,w6],[w11,w52,w2,w4,w3,w0],[w8,w93,w4,w3,w1,w0],[w2,w93,w4,w3,w7,w6],[w2,w93,w4,w3,w13,w0],[w17,w8,w4,w3,w7,w6],[w17,w8,w4,w3,w13,w0],[w11,w17,w8,w4,w3,w0],[w17,w8,w4,w3,w7,w0],[w14,w17,w8,w4,w3,w0],[w87,w2,w5,w1,w0,w36],[w2,w3,w5,w1,w306,w0],[w2,w64,w5,w1,w0,w36],[w2,w25,w5,w18,w0,w36],[w426,w2,w3,w5,w1,w0],[w2,w3,w5,w1,w427,w0],[w2,w3,w5,w1,w66,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelN true s15_T 5 s15_d_5_4 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 315 [3387537273315981487,7731541759480804649,16203910839546440571,17848133839531008249,807261390865423335,7544015479360917790,11578956645919995403,13023479646509535006,17418992848396401844,17446746690762459912,1948875336963005192,13239069983718968091,12804220664594674871,10311865588560607159,2002724263219487153,12889791127132156303,14684860812899761340,12514688745224363547,8017548748623922363,16203860946258190768,502181160069215421,12806579051150643639,13095076951411596193,8004615469593571831,10330115245783852785,6557523656427138034,8003278653768801115,7473652426725131696,14389901622883588123,8897928788191981845,13820275650586015935,12823912508099293063,12338651263759272721,17535033812084281777,10336929866000807190,17893803141054671093,13409767652119265096,991137]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_5 : List (List Nat) := [[w2,w3,w5,w1,w428,w0],[w43,w2,w3,w5,w128,w0],[w2,w3,w5,w56,w1,w36],[w2,w3,w5,w429,w1,w0],[w2,w5,w1,w307,w0],[w2,w20,w33,w1,w0,w36],[w220,w2,w5,w1,w0],[w2,w48,w5,w1,w99,w0],[w26,w2,w48,w5,w1,w0],[w241,w2,w48,w5,w1,w0],[w29,w48,w5,w1,w0],[w2,w48,w25,w5,w1,w0],[w43,w2,w48,w5,w1,w0],[w2,w48,w23,w5,w1,w0],[w2,w48,w5,w7,w1,w0],[w14,w2,w48,w5,w1,w0],[w430,w2,w4,w3,w0],[w26,w2,w242,w3,w0],[w26,w2,w4,w193,w0],[w12,w2,w194,w5,w1,w0],[w12,w26,w2,w5,w18,w0],[w21,w4,w195,w3,w1,w0],[w26,w21,w4,w3,w44,w0],[w2,w194,w5,w1,w0],[w26,w2,w3,w5,w44,w0],[w26,w2,w4,w5,w18,w0],[w26,w2,w5,w18,w0],[w26,w2,w5,w1,w0,w6],[w26,w2,w3,w5,w83,w0],[w14,w26,w2,w3,w5,w0],[w14,w31,w26,w2,w3,w0],[w87,w26,w2,w4,w3,w0],[w26,w2,w4,w130,w3,w0],[w26,w2,w4,w3,w50,w0],[w26,w2,w4,w34,w3,w0],[w26,w2,w34,w3,w0],[w26,w2,w4,w3,w20,w0],[w26,w2,w4,w20,w0],[w243,w2,w3,w5,w1,w0],[w87,w12,w2,w5,w1,w0],[w12,w2,w64,w5,w1,w0],[w160,w2,w4,w5,w1,w0],[w2,w3,w25,w79,w1,w0],[w2,w3,w23,w79,w1,w0],[w29,w12,w5,w1,w18,w0],[w29,w12,w5,w1,w0,w6],[w12,w160,w2,w5,w1,w0],[w160,w2,w5,w1,w0],[w73,w12,w5,w1,w0],[w12,w2,w25,w5,w18,w0],[w12,w2,w23,w5,w1,w6],[w12,w2,w5,w7,w1,w6],[w11,w12,w2,w5,w0],[w2,w3,w5,w282,w1,w0],[w431,w2,w3,w5,w1,w0],[w432,w2,w3,w5,w1,w0],[w12,w2,w3,w5,w1,w66],[w433,w2,w3,w5,w1,w0],[w12,w2,w3,w5,w56,w1],[w12,w2,w5,w1,w38,w0],[w12,w2,w20,w5,w1,w0],[w12,w2,w3,w33,w1,w0],[w12,w2,w3,w125,w1,w0],[w221,w12,w2,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_5 : LevelN true s15_T 5 s15_d_5_5 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 287 [12805340925994842017,3583942296299679921,5425442317971164023,8791176825371942747,10037410488017680392,9850719006431426742,12614009759708252955,8939074111662686699,1058798849897271352,3124243885144454187,8896679676580575412,13238136493950307195,17870588666615215719,1625578426327595794,10325548121002585075,13154866023510542582,13528567118843622219,8865248407797308209,1564768934149426011,12278520197055563867,9769908549692652288,17907913008887828827,16570915968849249995,13915191763201208523,14524050656253292977,13808521668906127646,11164669540760099756,12929867486724858091,1951663303000701063,13767141892027748099,10]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_6 : List (List Nat) := [[w31,w12,w2,w20,w1,w0],[w222,w12,w2,w3,w1,w0],[w12,w2,w20,w33,w1,w0],[w223,w12,w2,w20,w1,w0],[w29,w2,w4,w7,w1,w6],[w2,w4,w3,w1,w213,w0],[w29,w2,w3,w1,w50,w0],[w29,w2,w4,w1,w38,w0],[w214,w2,w4,w3,w1,w0],[w308,w2,w4,w3,w1,w0],[w29,w2,w34,w3,w1,w0],[w29,w2,w4,w20,w1,w0],[w138,w2,w5,w1,w0,w6],[w8,w2,w5,w1,w44,w0],[w8,w5,w1,w44,w0],[w2,w5,w1,w98,w6],[w2,w5,w1,w98,w161,w0],[w2,w5,w1,w161,w0],[w2,w224,w3,w5,w1,w0],[w2,w62,w5,w1,w0,w6],[w2,w62,w3,w1,w0,w32],[w22,w2,w62,w3,w1,w0],[w176,w2,w5,w1,w0],[w103,w2,w64,w5,w1,w0],[w434,w2,w64,w5,w1,w0],[w2,w309,w5,w1,w0],[w2,w5,w122,w1,w0],[w24,w8,w2,w5,w1,w0],[w24,w8,w5,w1,w0],[w57,w2,w5,w1,w18,w0],[w73,w2,w5,w1,w0,w16],[w78,w82,w2,w5,w1,w0],[w46,w78,w2,w5,w1,w0],[w2,w3,w28,w1,w0,w16],[w3,w28,w1,w0,w16],[w2,w71,w3,w1,w0,w16],[w2,w5,w1,w244,w0],[w2,w162,w5,w1,w18,w0],[w132,w2,w5,w1,w0],[w82,w2,w61,w5,w1,w0],[w46,w2,w61,w5,w1,w0],[w245,w3,w5,w1,w0],[w2,w310,w5,w1,w0],[w39,w73,w2,w5,w1,w0],[w8,w151,w5,w1,w0],[w152,w8,w5,w1,w0],[w8,w4,w5,w1,w67,w0],[w8,w72,w4,w5,w1,w0],[w2,w4,w28,w1,w0,w6],[w4,w28,w1,w0,w6],[w2,w4,w25,w7,w6],[w2,w71,w4,w1,w0,w6],[w100,w2,w5,w7,w1,w6],[w2,w5,w7,w1,w50,w6],[w2,w4,w3,w28,w7,w0],[w14,w2,w4,w3,w28,w0],[w230,w4,w3,w28,w1,w0],[w4,w3,w28,w7,w0],[w14,w4,w3,w28,w0],[w2,w34,w3,w25,w0],[w2,w4,w20,w25,w0],[w2,w4,w3,w7,w231,w0],[w70,w4,w3,w1,w232,w0],[w70,w311,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_6 : LevelN true s15_T 5 s15_d_5_6 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 348 [134829930640865520,4266451718541983410,13284367377433178915,13234860672123844021,76955070987574145,12906009603996725264,16107717435114762416,2157874767322266113,12690563212386107552,8866182350388047963,5412940482969188272,12689737131151285067,6593798350699606225,12806086334384289883,13315836824891154801,13490532404912659317,13093572035767678566,1226781930237768113,2158831384492247713,1287766641931784672,13092210535969185552,818348079558668565,935259656811489803,12347651212939736923,16959278227951550737,18065540648195448667,12329361667737475868,5578749168158685873,16121614593327758262,7386200238701655569,16103600549638157007,14391168477078353712,12818215468140049862,3399355940735815159,7740416154942699186,1287954157208845243,14318828790723622838,4228880257130410433,9043118116813755]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_7 : List (List Nat) := [[w46,w2,w4,w3,w53,w0],[w2,w4,w3,w53,w215,w0],[w216,w2,w4,w3,w53,w0],[w4,w3,w5,w116,w1,w0],[w4,w3,w116,w1,w0],[w163,w2,w5,w7,w1,w0],[w163,w2,w5,w1,w0],[w246,w21,w3,w5,w1,w0],[w233,w21,w4,w3,w1,w0],[w312,w21,w4,w3,w1,w0],[w22,w54,w2,w27,w1,w0],[w54,w2,w5,w55,w1,w0],[w247,w54,w2,w5,w1,w0],[w54,w2,w5,w49,w1,w0],[w248,w54,w2,w5,w1,w0],[w22,w2,w27,w1,w18,w0],[w2,w5,w55,w18,w0],[w2,w5,w49,w1,w18,w0],[w118,w2,w5,w27,w1,w0],[w8,w5,w27,w1,w0],[w22,w2,w27,w1,w6],[w2,w5,w55,w1,w0,w6],[w2,w5,w49,w1,w0,w6],[w2,w5,w49,w1,w6],[w2,w5,w27,w7,w1,w6],[w19,w2,w5,w27,w1,w6],[w11,w2,w5,w27,w0],[w2,w3,w55,w1,w0,w32],[w22,w2,w3,w55,w1,w0],[w169,w2,w3,w5,w1,w0],[w14,w2,w3,w5,w55,w0],[w2,w5,w49,w47,w1,w0],[w2,w3,w5,w49,w7,w1],[w19,w2,w3,w5,w49,w1],[w226,w2,w3,w5,w1,w0],[w2,w3,w5,w435,w1,w0],[w2,w3,w5,w227,w1,w0],[w2,w3,w5,w299,w1,w0],[w436,w2,w3,w5,w1,w0],[w2,w133,w5,w1,w0,w6],[w2,w133,w3,w1,w0,w32],[w2,w133,w3,w5,w0,w51],[w2,w105,w437,w5,w1,w0],[w2,w105,w5,w1,w18,w0],[w2,w105,w5,w1,w0,w6],[w29,w2,w1,w18,w0,w32],[w118,w29,w2,w5,w1,w0],[w2,w228,w5,w1,w0,w6],[w29,w8,w5,w1,w0,w6],[w29,w8,w5,w1,w0],[w29,w2,w5,w7,w1,w6],[w19,w29,w2,w5,w1,w6],[w29,w2,w5,w13,w0,w6],[w11,w29,w2,w5,w0,w6],[w11,w29,w2,w5,w0],[w2,w3,w5,w1,w213,w0],[w29,w2,w5,w1,w38,w0],[w29,w2,w3,w1,w119,w0],[w2,w438,w3,w5,w1,w0],[w214,w2,w3,w5,w1,w0],[w29,w2,w139,w5,w1,w0],[w308,w2,w3,w5,w1,w0],[w29,w2,w20,w5,w1,w0],[w29,w2,w3,w33,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_7 : LevelN true s15_T 5 s15_d_5_7 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 350 [7749493586480827227,5421783488397357275,10058380303123569483,12199011938292754857,10044816467368341745,18126732390720800907,12782826919387296029,17496968911846947093,6049864112616987452,16088254668405937585,3322479076655086609,1259830447354919670,12885282692630295759,2159052825780362744,1974053398401194754,13310590698281611990,17544718992339890609,14633654820257182096,3521756641748523979,15123576491574480057,1983824757005557234,2440899449821580022,12804615410879472051,15050778865947181508,10017329528748871922,17990096403298594587,2044810606513545068,14662425307496391135,9375921196943499718,2440785575480373382,7605209639649962090,14637225529566831071,9633504986123531732,1250683610155890104,13130162000408984719,14750922168951354252,15118179104427208721,14898384424351615749,17013452198353375694,6680511454334929691,12617566638082429370,12734432622400965529,110652]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_8 : List (List Nat) := [[w73,w2,w23,w5,w1,w0],[w73,w2,w5,w1,w0,w32],[w22,w73,w2,w5,w1,w0],[w41,w73,w2,w5,w1,w0],[w5,w28,w1,w18,w0],[w97,w2,w5,w1,w18,w0],[w2,w25,w1,w18,w0,w32],[w2,w5,w56,w1,w18,w0],[w22,w37,w2,w1,w18,w0],[w2,w5,w153,w1,w18,w0],[w439,w2,w5,w1,w0],[w70,w2,w5,w1,w18,w0],[w70,w5,w1,w18,w0],[w2,w5,w53,w18,w0],[w2,w249,w5,w1,w18,w0],[w2,w107,w5,w1,w18,w0],[w2,w86,w5,w18,w0],[w21,w5,w1,w18,w0],[w313,w5,w1,w0],[w2,w314,w5,w1,w0],[w45,w25,w5,w1,w0,w6],[w43,w45,w5,w1,w0,w6],[w45,w23,w5,w1,w6],[w45,w106,w5,w1,w0],[w45,w5,w7,w1,w6],[w11,w45,w5,w0],[w72,w2,w5,w1,w0,w6],[w8,w2,w23,w5,w1,w6],[w8,w2,w106,w5,w1,w0],[w41,w8,w2,w5,w1,w0],[w8,w2,w5,w7,w1,w6],[w8,w2,w5,w13,w1,w0],[w8,w2,w5,w13,w0],[w11,w8,w2,w5,w1,w0],[w11,w8,w2,w5,w0],[w8,w2,w5,w79,w1,w0],[w8,w115,w2,w5,w1,w0],[w8,w2,w5,w1,w67,w0],[w8,w72,w2,w5,w1,w0],[w8,w2,w25,w5,w1,w0],[w8,w2,w5,w1,w83,w0],[w43,w8,w2,w5,w1,w0],[w37,w8,w2,w5,w1,w0],[w8,w2,w23,w5,w1,w0],[w8,w2,w5,w7,w1,w0],[w14,w8,w2,w5,w1,w0],[w92,w8,w5,w1,w0,w6],[w8,w115,w5,w1,w0,w6],[w52,w8,w5,w1,w0,w6],[w8,w5,w1,w67,w0,w6],[w85,w8,w5,w1,w0,w6],[w8,w72,w5,w1,w0,w6],[w8,w25,w5,w1,w0,w6],[w43,w8,w5,w1,w0,w6],[w8,w23,w5,w1,w6],[w8,w106,w5,w1,w0],[w41,w8,w5,w1,w0],[w8,w5,w7,w1,w6],[w8,w5,w13,w1,w0],[w8,w5,w13,w0],[w11,w8,w5,w1,w0],[w11,w8,w5,w0],[w92,w8,w5,w1,w0],[w8,w5,w79,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_8 : LevelN true s15_T 5 s15_d_5_8 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 674 [6952251109678668747,2440702945364706745,14662425554402900847,2159395185773411275,1034427666373021170,6558848600997145190,8870703094122093342,10930371926693450086,13236562773870622128,1233547716101256636,16149364970979269467,13093578960344718865,15332642301759873308,3593799647432143131,5758868841973095602,13660820445082746040,14920857446371987729,11527241215413767961,14953342958797962512,12811352373467222297,13596856277672967884,14635551771466710193,11462496710053055259,9879641020928319921,4015059516508190811,9441885613174881967,15921138394599897179,17371291915445671615,18433212373622528841,13094356783358501917,5699850733978230661,4746518095210659515,16135188130905661194,1517464867717119041,4746545593884717505,12766000571336470975,13263533114163682197,9633226095836464565,9681337450197530641,9635474621179738203,2674559310309660251,16075699318542258655,16094604720365659217,10949860772167255377,6583002307349050511,2159405562513545720,10840029191828982194,16115319778725839128,5726034180242799441,1715518866442667258,18082240704548442492,1265156694652793919,7052432635936759676,8511223942244754421,16111097669595655244,2157539486636907105,14937344762477170630,1274823050143731992,6564941598554529265,1278654734111392184,1950440752323563905,5899463799818099691,9941536861766881722,16499044846557466783,6854110373420836593,17662548533069727152,1966977151393463631,9358791767047627231,5899463841890038497,2220227291959502075,16220745338518101790,11465016672487196085,5701196755074199995,13430261056039468732,6854110327029743281,14194986974257552912,16120386315096103915,1953268045970283633,6565713478216864223,13650937531420331022,15640538728966453269,17416758645063267525,14552737604771505949,1956846961994882843,34653084651]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_9 : List (List Nat) := [[w177,w8,w5,w1,w0],[w8,w115,w5,w1,w0],[w52,w8,w5,w1,w0],[w8,w5,w1,w67,w0],[w85,w8,w5,w1,w0],[w8,w72,w5,w1,w0],[w8,w25,w5,w1,w0],[w8,w5,w1,w83,w0],[w43,w8,w5,w1,w0],[w37,w8,w5,w1,w0],[w8,w23,w5,w1,w0],[w8,w5,w7,w1,w0],[w14,w8,w5,w1,w0],[w2,w5,w28,w1,w0,w6],[w5,w28,w1,w0,w6],[w97,w2,w5,w1,w0,w6],[w65,w2,w5,w1,w0,w6],[w65,w2,w5,w1,w0],[w2,w25,w5,w7,w0,w6],[w2,w25,w5,w7,w6],[w14,w2,w25,w5,w0,w6],[w2,w25,w5,w13,w0,w6],[w11,w2,w25,w5,w0,w6],[w11,w2,w25,w5,w0],[w187,w2,w5,w1,w0,w6],[w2,w5,w1,w102,w0,w6],[w2,w5,w1,w102,w6],[w2,w179,w5,w1,w0,w6],[w2,w5,w1,w66,w0,w6],[w2,w5,w1,w66,w6],[w2,w5,w1,w171,w0,w6],[w43,w2,w5,w7,w0,w6],[w43,w2,w5,w7,w6],[w43,w2,w5,w13,w0,w6],[w2,w71,w5,w1,w0,w6],[w2,w5,w56,w1,w0,w6],[w2,w5,w56,w1,w6],[w22,w37,w2,w1,w6],[w11,w37,w2,w5,w0],[w2,w5,w153,w1,w0,w6],[w103,w2,w23,w5,w1,w6],[w75,w2,w5,w1,w0,w6],[w2,w23,w5,w7,w1,w6],[w14,w2,w23,w5,w1,w6],[w11,w2,w23,w5,w1,w0],[w11,w2,w23,w5,w0],[w82,w2,w23,w5,w1,w6],[w46,w2,w23,w5,w1,w6],[w45,w2,w23,w5,w1,w6],[w75,w2,w5,w1,w6],[w2,w23,w5,w13,w1,w6],[w2,w23,w5,w13,w6],[w11,w2,w23,w5,w1,w6],[w11,w2,w23,w5,w6],[w2,w5,w101,w1,w6],[w22,w82,w2,w5,w1,w6],[w22,w46,w2,w5,w1,w6],[w2,w107,w5,w1,w0,w6],[w2,w86,w5,w1,w0,w6],[w41,w2,w5,w7,w1,w6],[w11,w41,w2,w5,w1,w0],[w11,w41,w2,w5,w0],[w2,w106,w5,w7,w1,w6],[w2,w106,w5,w13,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_9 : LevelN true s15_T 5 s15_d_5_9 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 747 [13663740860869316187,2157700197122004725,1971199065439558472,16999765173702564699,9358282646452797919,6564856668597646534,6559202679362378572,16107157046723042283,16959407599078211185,13740962729517035823,1954099898333115825,12114107702691070431,12102781958314781531,6623421057315239247,13742084377385492427,9634805721832148661,2158574979587472401,5533222771784178648,9358217569269181419,14336302049258287551,2962794273485984223,10511150751942437659,6623468070003388691,12759238614321941739,18352645389291616766,12806145928933898525,1950359568567558581,9358228963865498079,13242184694246728118,1536254228148903813,16220762021384074433,9635387341474304433,5504839043543596703,17399971605355645979,9783435436741038502,14893891734733581147,9808261555401858548,12810803594770112491,1290595712150212894,7264840894135709531,3034847401451593206,18334008633794190171,14657560878050671522,17502828863135277003,1613406432340146205,17782030049691688810,11664071227967777309,7812460419164796349,16621279894146390886,3674833802177701569,2157536963428790139,13416077101922807034,1384964496411195319,13236976137465292721,2159396520191182535,11664072530679947098,17400529493422710262,2159389917889477149,80121541110214522,2162202839181537025,17059293036084513772,2048181383935934464,16263346604411826523,6571599580252694064,3593697654257088971,8049654310564262387,6931046088032984685,7666088767069232630,4013607077452832513,4489953548592690095,409889616384089875,12741696124834770779,12993411707460853239,1953169576722767345,2015063647517899622,12683825820104268646,2157525144346672305,12635835799729675163,18361205459171369396,8878489452791904541,15893730170727265270,522341819053360654,1283158515653652959,5111898853238294335,13813066799213779729,7552286015131229687,10732572552601631518,16696581175744294735,1569424969777815024,8205384484381770207,2158281810702627264,1230540287195683916,17415720755074634399,1592899964018719733,16096347118674231775,16103779309323664401,17849671882495723713,7387019010798478938,1941196512032719286,1982694051231674800,1950534859285316063,3904730258583908833,1563]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_10 : List (List Nat) := [[w2,w106,w5,w13,w0],[w11,w2,w106,w5,w0],[w2,w5,w1,w42,w0,w6],[w103,w2,w5,w7,w1,w6],[w11,w2,w5,w7,w0],[w91,w2,w5,w7,w1,w6],[w143,w2,w5,w7,w1,w6],[w2,w5,w7,w1,w42,w6],[w315,w2,w5,w7,w1,w6],[w45,w2,w5,w7,w1,w6],[w2,w5,w7,w1,w119,w6],[w154,w2,w5,w7,w1,w6],[w11,w2,w5,w7,w6],[w11,w2,w5,w7],[w19,w91,w2,w5,w1,w6],[w19,w143,w2,w5,w1,w6],[w2,w108,w5,w1,w0,w6],[w2,w33,w1,w0,w6],[w2,w125,w1,w0,w6],[w2,w5,w1,w76,w0,w6],[w82,w2,w5,w13,w0,w6],[w46,w2,w5,w13,w0,w6],[w11,w2,w5,w13,w0],[w91,w2,w5,w13,w0,w6],[w286,w2,w5,w13,w0,w6],[w2,w5,w13,w76,w0,w6],[w287,w2,w5,w13,w0,w6],[w52,w2,w5,w13,w0,w6],[w2,w229,w5,w13,w0,w6],[w291,w2,w5,w13,w0,w6],[w2,w96,w5,w1,w0,w6],[w2,w59,w1,w0,w6],[w11,w82,w2,w5,w0,w6],[w11,w2,w96,w5,w0,w6],[w11,w288,w2,w5,w0,w6],[w11,w2,w33,w0,w6],[w11,w2,w59,w5,w0,w6],[w11,w2,w59,w0,w6],[w11,w91,w2,w5,w0,w6],[w11,w2,w5,w33,w0],[w11,w2,w33,w0],[w11,w2,w59,w5,w0],[w11,w2,w59,w0],[w2,w3,w28,w1,w0,w32],[w2,w3,w5,w178,w1,w0],[w2,w3,w5,w28,w7,w0],[w14,w2,w3,w5,w28,w0],[w5,w28,w182,w1,w0],[w3,w28,w1,w0,w32],[w3,w5,w178,w28,w1,w0],[w230,w3,w5,w28,w1,w0],[w3,w5,w28,w7,w0],[w14,w3,w5,w28,w0],[w97,w2,w440,w5,w1,w0],[w2,w25,w5,w38,w0],[w2,w20,w25,w5,w0],[w2,w3,w25,w33,w0],[w2,w5,w1,w102,w161,w0],[w2,w179,w3,w5,w7,w0],[w2,w5,w1,w66,w441,w0],[w2,w3,w5,w7,w231,w0],[w43,w2,w5,w7,w38,w0],[w43,w2,w5,w38,w0],[w2,w71,w64,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_10 : LevelN true s15_T 5 s15_d_5_10 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 612 [1567728840918260763,16212989561291955713,2160815085696366003,7286258845699748828,76562317904497611,14749601851595603648,594212865510064561,13970108784101653296,12769882740040087487,15123030502899429692,13596542698453433136,12644836044285358439,5556867728334986743,17388663266821739281,16146394156139027461,8897929563604962073,17713184105668736687,1953161152762572061,122075596580828575,17782114790450246448,7796608835856067705,15122825802051617536,4746667692009752631,995077752558055680,17020195202523648479,1946030792530973151,16073365830554075615,18217587278711749585,17374884058740264221,11321470231457529117,5703526105573439985,17086091639156504506,13099741920684831199,14252378876249239815,16086046397994982149,7839583244497849041,487291260687365094,17051787010572181552,18211098799959309135,17374547746744939549,3682603373932880925,7634078267363602867,3580391397849653019,16276005883459518899,12610361654457007280,12951259546852114881,16099300843943899953,7839479196276355553,2073659099286986699,2216672486798835740,2166022375786552816,2002694575359123227,16069066787750988571,1268640643925786289,13597458394795728923,944469621772956081,16167392636183883803,17041090964375913922,14529139137451151051,2158315745001457345,14667694007727153246,1007084340064820302,11426159648367032011,16937458408150118623,6586069023419424796,16275936614226376121,2440787041414159868,16275840064832294255,2158951488274021742,14389460265641113342,11744947054945639925,3521564749782130299,2052369418122293706,2042978352320601884,11664058181275491405,1980206264801262441,1945558337587452956,1945556901995682588,12616447490979921923,176314633630467]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_11 : List (List Nat) := [[w2,w294,w3,w5,w1,w0],[w2,w71,w3,w1,w0,w32],[w22,w2,w71,w3,w1,w0],[w442,w2,w64,w5,w1,w0],[w2,w64,w5,w1,w0,w316],[w2,w64,w5,w56,w1,w0],[w22,w37,w2,w64,w1,w0],[w2,w5,w56,w122,w1,w0],[w2,w3,w56,w33,w1,w0],[w37,w443,w2,w3,w1,w0],[w46,w75,w2,w3,w5,w0],[w14,w75,w2,w3,w5,w0],[w2,w23,w5,w1,w38,w0],[w2,w3,w23,w1,w119,w0],[w2,w20,w23,w5,w1,w0],[w2,w3,w23,w33,w1,w0],[w147,w70,w5,w1,w0],[w70,w3,w5,w1,w232,w0],[w70,w311,w3,w5,w1,w0],[w46,w2,w3,w5,w53,w0],[w2,w3,w5,w53,w215,w0],[w216,w2,w3,w5,w53,w0],[w2,w5,w53,w244,w0],[w2,w107,w61,w5,w1,w0],[w295,w2,w61,w5,w1,w0],[w2,w61,w5,w1,w317,w0],[w2,w61,w86,w5,w1,w0],[w41,w132,w2,w5,w1,w0],[w296,w41,w2,w5,w1,w0],[w41,w3,w5,w116,w1,w0],[w3,w5,w116,w1,w0],[w14,w2,w3,w86,w5,w0],[w2,w5,w1,w42,w38,w0],[w315,w2,w5,w1,w38,w0],[w154,w2,w5,w1,w38,w0],[w91,w2,w5,w1,w38,w0],[w148,w2,w5,w1,w0],[w103,w2,w5,w1,w38,w0],[w21,w155,w5,w1,w0],[w233,w21,w3,w5,w1,w0],[w312,w21,w3,w5,w1,w0],[w91,w2,w139,w5,w1,w0],[w196,w2,w3,w33,w1,w0],[w138,w2,w4,w3,w13,w0],[w175,w2,w4,w3,w1,w0],[w8,w175,w4,w3,w1,w0],[w57,w62,w3,w1,w0,w16],[w78,w2,w62,w3,w1,w0],[w2,w62,w3,w60,w0,w16],[w2,w444,w4,w3,w1,w0],[w2,w62,w4,w3,w13,w0],[w2,w62,w126,w3,w1,w0],[w176,w2,w3,w1,w0,w16],[w2,w122,w1,w0,w16],[w297,w2,w4,w122,w1,w0],[w2,w122,w33,w1,w0],[w2,w4,w229,w122,w0],[w57,w2,w34,w3,w1,w0],[w8,w283,w4,w3,w1,w0],[w129,w197,w2,w4,w3,w0],[w57,w2,w4,w20,w1,w0],[w2,w445,w4,w3,w1,w0],[w2,w109,w4,w61,w1,w0],[w46,w2,w4,w3,w318,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_11 : LevelN true s15_T 5 s15_d_5_11 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 217 [18090381024786618907,720993071746118111,124326038763210678,7044156535050711475,12900019076888689457,6562126389979453297,13204305573596749595,13897857821394563505,8870749921714336178,7035004223499606811,2158897539158700511,2158836551996366959,6853906826128696911,13313167763642932045,5412076736088429784,12924058088457695711,13236561336281479095,17428784714233779637,2159673586027181497,2212874610743932831,13771434915622860209,10366148463688380763,1953166660927205818,2157713443502338528,1946033540795400399,12322324307097878541,15937040384]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_12 : List (List Nat) := [[w8,w109,w4,w1,w0,w6],[w2,w109,w4,w13,w0,w6],[w446,w2,w3,w198,w1,w0],[w2,w198,w1,w0,w6],[w8,w2,w4,w20,w1,w0],[w8,w4,w20,w1,w0],[w2,w4,w20,w13,w0],[w30,w45,w4,w7,w1,w6],[w219,w8,w4,w1,w0,w6],[w30,w8,w4,w7,w1,w6],[w11,w72,w2,w4,w3,w0],[w11,w8,w2,w4,w3,w7],[w8,w4,w3,w13,w76,w0],[w52,w8,w4,w3,w13,w0],[w8,w2,w110,w3,w1,w0],[w11,w8,w96,w4,w3,w0],[w11,w8,w2,w110,w3,w0],[w11,w8,w2,w4,w20,w0],[w8,w2,w34,w3,w1,w0],[w8,w4,w156,w1,w0,w6],[w80,w4,w1,w67,w0,w6],[w85,w80,w4,w1,w0,w6],[w80,w8,w4,w7,w1,w6],[w52,w8,w4,w3,w7,w6],[w11,w52,w8,w4,w3,w0],[w8,w4,w3,w13,w67,w0],[w85,w8,w4,w3,w7,w6],[w85,w8,w4,w3,w13,w0],[w8,w72,w4,w3,w13,w0],[w11,w8,w72,w4,w3,w0],[w89,w8,w4,w7,w1,w6],[w11,w8,w4,w3,w7],[w8,w4,w3,w13,w170,w0],[w8,w110,w3,w1,w0],[w11,w8,w134,w4,w3,w0],[w11,w8,w110,w3,w0],[w11,w8,w4,w20,w0],[w4,w151,w3,w1,w67,w0],[w8,w4,w284,w3,w1,w0],[w152,w4,w3,w1,w67,w0],[w52,w8,w4,w3,w7,w0],[w14,w52,w8,w4,w3,w0],[w8,w447,w3,w1,w0],[w8,w4,w193,w1,w0],[w85,w8,w4,w3,w7,w0],[w8,w34,w3,w1,w0],[w163,w2,w4,w7,w1,w6],[w2,w4,w250,w7,w1,w6],[w11,w89,w2,w4,w7,w6],[w2,w96,w4,w3,w7,w6],[w2,w108,w4,w3,w13,w0],[w2,w34,w3,w13,w0],[w14,w2,w4,w3,w76,w0],[w11,w2,w4,w3,w76,w0],[w2,w96,w4,w3,w13,w0],[w2,w110,w3,w13,w0],[w2,w251,w4,w13,w0,w6],[w448,w2,w4,w3,w13,w0],[w2,w449,w4,w3,w13,w0],[w11,w2,w450,w0],[w14,w21,w4,w3,w7],[w19,w2,w4,w20,w7],[w90,w2,w319,w4,w3,w0],[w90,w21,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_12 : LevelN true s15_T 5 s15_d_5_12 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 205 [6481581099115600859,9130891777687886619,13208418566315123251,213917637878587230,17771120695340300879,16088913895035871081,9147338187312332529,17867220066164471183,1953076382782316388,17537543992285081431,1537956315051542045,17418434009487181303,17432215808769727417,13456388362375108381,13220065655293416945,1211216627932180926,18347555282113076721,16553404702492690461,17606641717180496048,13452739853970815005,6139317915896411934,4231925556954255839,2067629127905566771,8175533334553969758,104712136760231924]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_13 : List (List Nat) := [[w19,w21,w4,w20,w1],[w21,w34,w3,w1,w0],[w21,w4,w20,w1,w0],[w14,w21,w319,w4,w3,w0],[w14,w234,w21,w4,w3,w0],[w14,w21,w34,w3,w0],[w14,w21,w4,w20,w0],[w90,w2,w34,w3,w0],[w90,w2,w4,w20,w0],[w196,w2,w34,w3,w1,w0],[w2,w190,w33,w1,w0],[w196,w2,w4,w20,w1,w0],[w196,w2,w20,w33,w1,w0],[w2,w20,w25,w33,w0],[w2,w20,w56,w33,w1,w0],[w22,w2,w20,w33,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_13 : LevelN true s15_T 5 s15_d_5_13 := levelStep_fast (nl := 385) (nx := s15_x_4) (decHints s15_P 104 [16954854948380559172,9132935301646336491,16068893997594572612,12773406186311467266,17818285496726408894,12912668074245352199,15109580055610864049,16082843215667802544,1958504757071835650,1976550216005955587,116435651843]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := (((s15_d_5_0 ++ (s15_d_5_1 ++ s15_d_5_2)) ++ ((s15_d_5_3 ++ s15_d_5_4) ++ (s15_d_5_5 ++ s15_d_5_6))) ++ ((s15_d_5_7 ++ (s15_d_5_8 ++ s15_d_5_9)) ++ ((s15_d_5_10 ++ s15_d_5_11) ++ (s15_d_5_12 ++ s15_d_5_13))))
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append (LevelN_append s15_l_5_0 (LevelN_append s15_l_5_1 s15_l_5_2)) (LevelN_append (LevelN_append s15_l_5_3 s15_l_5_4) (LevelN_append s15_l_5_5 s15_l_5_6))) (LevelN_append (LevelN_append s15_l_5_7 (LevelN_append s15_l_5_8 s15_l_5_9)) (LevelN_append (LevelN_append s15_l_5_10 s15_l_5_11) (LevelN_append s15_l_5_12 s15_l_5_13))))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 848 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := [[w15,w3,w5,w1,w9,w0],[w15,w3,w1,w9,w0,w16],[w4,w3,w27,w1,w9,w0],[w54,w4,w3,w1,w9,w0],[w4,w69,w3,w1,w9,w0],[w111,w4,w3,w1,w9,w0],[w4,w15,w3,w1,w9,w0,w6],[w35,w4,w15,w3,w1,w9,w0],[w4,w15,w3,w7,w9,w0],[w54,w2,w5,w1,w0],[w2,w95,w3,w5,w1,w0],[w127,w2,w3,w5,w1,w0],[w2,w69,w3,w5,w1,w0],[w111,w2,w3,w5,w1,w0],[w2,w15,w5,w1,w18,w0],[w2,w15,w5,w1,w0,w6],[w2,w15,w3,w1,w0,w32],[w22,w2,w15,w3,w1,w0],[w2,w15,w3,w5,w7,w1,w0],[w2,w15,w3,w5,w1,w0,w51],[w19,w2,w15,w3,w5,w1,w0],[w14,w2,w15,w3,w5,w1,w0],[w57,w15,w3,w1,w0,w16],[w2,w3,w27,w1,w0,w16],[w54,w2,w3,w1,w0,w16],[w2,w95,w3,w1,w0,w16],[w127,w2,w3,w1,w0,w16],[w2,w69,w3,w1,w0,w16],[w111,w2,w3,w1,w0,w16],[w78,w2,w15,w3,w1,w0],[w2,w15,w3,w7,w1,w0,w16],[w14,w2,w15,w3,w1,w0,w16],[w2,w15,w3,w60,w1,w0,w16],[w129,w2,w15,w3,w1,w0,w16],[w2,w4,w15,w3,w55,w1,w0],[w2,w4,w15,w3,w49,w1,w0],[w2,w4,w27,w1,w0,w6],[w2,w4,w3,w55,w27,w1,w0],[w2,w4,w3,w55,w1,w0],[w247,w2,w4,w3,w27,w1,w0],[w240,w2,w4,w3,w1,w0],[w2,w4,w3,w49,w27,w1,w0],[w2,w4,w3,w49,w1,w0],[w248,w2,w4,w3,w27,w1,w0],[w177,w2,w4,w3,w1,w0],[w2,w4,w3,w27,w7,w1,w0],[w2,w4,w3,w27,w1,w0,w51],[w19,w2,w4,w3,w27,w1,w0],[w14,w2,w4,w3,w27,w1,w0],[w2,w4,w3,w451,w1,w0],[w2,w4,w3,w452,w1,w0],[w54,w30,w2,w4,w1,w0],[w54,w2,w4,w3,w7,w1,w0],[w54,w2,w4,w3,w1,w0,w51],[w19,w54,w2,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1131 [10969514406358784185,10070312697020330128,2235481462611763353,9652655478909010163,11221000705438058761,17518926938570046395,16280529210279172449,2245936703825746176,4569794122931082677,3151160082090341050,4292979044203958169,15616666670946030265,2368765415574444444,12763446891435833521,11077616762449640339,1006953839628104697,13538662412543244787,13309740807991835611,10059091794441187810,18235035152463674203,17507496348486859057,7130934998902019572,1013028498073460548,1080982205667408143,3418792554838293943,11028067239277396470,16794742187710060811,7257070746345511269,4557914604955809355,10419518339569748880,7604797023722781097,9435051798912144569,17921153328707817339,11838638829530204948,25714437102287258,834150318436188313,11140106744697032889,7608982867805953819,11671552982240442633,10037293289978327521,12258318432028898431,5425530625073021003,2168688526730780555,2164685208295571942,7398138320230846473,8993954426281003787,9437998607840140049,7356939029539040051,10114820885015628555,1418650589823940200,4256265607448932667,12949644507062973361,13976465561500608147,1404994399743475958,5446031674458027617,17528255536604247225,9244641627366378400,17600340759524645259,453608714733687059,12771803925908045887,2203457445588003226,11190120966121008555,12734372941588351819,11146947407260502928,10498377483694999033,11149101303786606777,2589657025006507193,11172950847324356761,13022919940574495819,6893637308653812116,10579391039103801757,4260013497967620377,10498932766076427195,17735006055224676793,12887809267781559309,4952236626581254426,12744976028970751152,5407058759700647829,4674590363844102921,9893013662421624984,141415383330139045,13478741158303308668,11074833829462743835,1991169374649293083,3109806869952497691,12877598087382973227,13261829296662225910,1989072316529331072,11192970282056530795,12818003389005282155,13381692812437271220,15614461170817480370,4263549102225406347,18023171701130093494,13022328796399274913,1988825879868127673,12837151995151310747,13382877970124944054,3137649167022379444,6578592661038132002,13351924920113601355,3137616901492907905,6425276721546244715,6609631547870803243,18064183445499787595,13347380202745606669,7750898967933008275,12878759645531912459,13526202719349085880,11209663481739033491,12878759644995041547,2461421253243091384,12805836772033960747,2368645484336231090,13369938367288053233,3527778216043047718,3425869944289360299,6606948575177153415,1039]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w14,w54,w2,w4,w3,w1,w0],[w2,w4,w3,w209,w1,w0],[w210,w2,w4,w3,w1,w0],[w2,w4,w95,w3,w1,w0,w6],[w320,w2,w4,w15,w1,w0],[w2,w4,w15,w3,w1,w199,w0],[w2,w4,w15,w3,w1,w199],[w321,w2,w4,w15,w3,w1],[w320,w2,w4,w1,w0],[w2,w4,w3,w1,w199,w0],[w2,w4,w3,w1,w199],[w321,w2,w4,w3,w1],[w2,w4,w3,w1,w453,w0],[w2,w4,w15,w235,w3,w1,w0],[w2,w4,w3,w298,w1,w0],[w454,w2,w4,w3,w1,w0],[w2,w4,w235,w3,w1,w0],[w2,w4,w3,w47,w1,w0],[w2,w4,w47,w1,w0],[w455,w2,w4,w3,w1,w0],[w2,w4,w69,w3,w1,w18,w0],[w2,w4,w69,w3,w7,w1],[w19,w2,w4,w69,w3,w1],[w2,w4,w15,w3,w322,w1,w0],[w2,w4,w3,w322,w1,w0],[w2,w4,w3,w456,w1,w0],[w323,w2,w4,w3,w7,w1],[w2,w4,w324,w15,w3,w1,w0],[w111,w2,w81,w3,w1,w0],[w2,w4,w3,w211,w1,w0],[w2,w4,w324,w3,w1,w0],[w457,w2,w4,w3,w1,w0],[w2,w4,w15,w3,w1,w164,w0],[w109,w4,w15,w3,w1,w0],[w2,w4,w15,w3,w252,w1,w0],[w8,w4,w15,w3,w1,w0],[w152,w2,w4,w3,w1,w0],[w2,w4,w15,w3,w7,w1,w6],[w2,w4,w15,w3,w13,w1,w0],[w2,w4,w15,w3,w13,w0],[w11,w2,w4,w15,w3,w0],[w2,w126,w15,w3,w1,w0],[w2,w4,w15,w325,w3,w1,w0],[w35,w2,w4,w15,w3,w7,w1],[w19,w35,w2,w4,w15,w3,w1],[w4,w15,w3,w7,w1,w42,w0],[w4,w15,w3,w1,w42,w0],[w2,w15,w3,w7,w1,w50,w0],[w2,w15,w3,w1,w50,w0],[w2,w4,w3,w7,w1,w326,w0],[w2,w4,w3,w1,w326,w0],[w458,w2,w4,w3,w7,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1048 [18136567564027373746,4294625407749001741,13375197331108631481,1975791169002081168,4295120794568780667,11578958711351884697,13518001448360254235,17971252271364652953,6458646771620887309,12937516836912303605,2595394878150296626,3140150176325361474,13380956641580223307,12818374855773352178,12980011341039291140,4905850528282505913,4085524644724212740,16365553494497575460,2162257915696782913,49595551729299938,16464635648811393035,2170735226582736421,3018852256114942432,16285019551612396574,10428379140619582358,5281327382797695546,266471834183740197,10021908525866332219,12340066048147721035,11212460501116857115,11725326461382138709,6578469515735821099,3160325188046527307,2662923752466287403,1989364778005738015,13340395099981197535,10644604196830491314,13110464060052322619,11149101472943223273,17418148446776048537,3146498174112996257,1006248831244742879,10502639997188806924,13897857467638701934,16112643211695600050,4295110292569568192,11581447018248771947,7753424095707556635,12648841937279236505,11181058776636170681,13672293155991137179,13382926466041379257,16840015499622218164,16121649864037311008,3321053839965099456,13479624501603447227,2502799953261211871,13478758162901973803,1202866694464385973,6135406238787244299,10428500111189587282,6135406238787803403,12876397993939793234,1537822117596197106,16121526755408816955,12876557366657620224,12878348475463547291,5450496810801632178,13309457089026097035,12876549700059183280,12292208112348803512,7722290947088389049,8897788000676293483,3145396805336517451,4655432750001695019,6137168970592598596,13333833605270160539,12732433378160880530,13295668096421376178,13166467998375654840,3139207645776493490,5859377776325342265,16261082845953657611,16945843691590462337,3137778771735957803,17487787048519738042,18018745914323874829,12876974469116130289,3139775348395012851,16569043930502083435,1959366739468399004,1536126823198798619,12701281272440562148,5850652773305075194,18041251105572862741,12770883886109148173,13381526764739670202,9771537044578939156,13165634423233426991,12733286605771217666,10028209373185224882,3110592110224157547,18068687150499179419,16144168008665612085,13167035148773143473,13381519076731696052,3110670749023252708,2705434921640090443,370054187693779749]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w459,w2,w4,w3,w1,w0],[w21,w4,w15,w3,w1,w0],[w2,w4,w327,w3,w1,w0],[w2,w34,w15,w3,w1,w0],[w2,w4,w328,w3,w1,w0],[w2,w4,w15,w20,w1,w0],[w4,w10,w5,w1,w9,w0],[w10,w5,w1,w9,w0],[w88,w4,w3,w1,w9,w0],[w4,w3,w10,w1,w9,w0,w16],[w39,w4,w3,w10,w1,w9,w0],[w4,w10,w1,w9,w0,w6],[w4,w3,w200,w1,w9,w0],[w80,w4,w3,w1,w9,w0],[w4,w3,w10,w7,w9,w0],[w2,w10,w5,w1,w44,w0],[w24,w2,w10,w5,w1,w0],[w2,w10,w5,w1,w0,w16],[w39,w2,w10,w5,w1,w0],[w2,w4,w10,w1,w0,w32],[w22,w2,w4,w10,w1,w0],[w2,w4,w10,w5,w7,w1,w0],[w2,w4,w10,w5,w1,w0,w51],[w19,w2,w4,w10,w5,w1,w0],[w14,w2,w4,w10,w5,w1,w0],[w29,w10,w5,w1,w0],[w2,w10,w5,w1,w136,w0],[w2,w5,w1,w136,w0],[w74,w2,w5,w1,w0],[w140,w2,w10,w5,w1,w0],[w2,w10,w5,w1,w0,w124],[w2,w5,w1,w0,w124],[w117,w2,w5,w1,w0],[w80,w2,w10,w5,w1,w0],[w2,w10,w25,w5,w1,w0],[w2,w10,w5,w1,w83,w0],[w43,w2,w10,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1032 [6454266994835997760,804749122036515989,4916588336989122741,12990271983553941899,13033788229631808178,13407520323379924466,2389488541557827762,12948486662676298642,5418024622949614147,4919251416949867435,12155982873526738496,289431228969095721,12804589919445863092,4948219553604838449,5718267748775844740,3939110612075476404,13274500198793903926,4216398636827302789,12625335105194001848,4073764191563930364,7747233364186116927,4582852079895938488,9691555032875535860,17489881432191871878,9606010878055020218,4304187492256686979,6897249122923527100,3737158598334870335,13275354049032221160,17900452321545436035,13095831891628045069,13218828727120081586,9839164005246797938,3692732338303392731,17574110022860771571,8320040133516550071,3595636341554797363,13698862805652371,4208070224670065464,6605535404222943674,6558842533092638335,9184998641376667776,770303600201244271,4968005185343742224,3108712756822239,8819740181667477521,6583024138905711034,1979235834785018249,7609360294668380843,3108336786190110,17762027724399343121,8623001422599240448,13143605133788296987,7791076208651428787,7275121131717623654,13378946031712695910,5384397527884258122,10666876424404163456,12106805416518456235,7531397598226720870,7329709023427266184,16070797918518415166,14089570500912217568,9635513194051558282,9472015564176701019,6593458972626630747,1652833158060443064,9229529888261828379,16724258539520436392,5256702883865243150,590960141134661567,9624042163728134585,6595666264633596808,9635517891096195560,10909837256210013057,3979758063349456667,9635552032643914743,13208842287642581083,1202760935951513329,12151530282016641118,13816622743544161256,8494105685293758714,17525114027402954616,13094362932109764795,11065174656436172933,9695641261330294406,1974382857181726313,16097113452925679222,10629501388060358401,4035278160368563035,3925152852916681016,7166247482624777014,13359286757852863369,16622819169006937728,7379305455564514097,257011]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := [[w37,w2,w10,w5,w1,w0],[w2,w10,w23,w5,w1,w0],[w2,w10,w5,w1,w0,w32],[w22,w2,w10,w5,w1,w0],[w41,w2,w10,w5,w1,w0],[w2,w10,w5,w7,w1,w0],[w2,w10,w5,w1,w0,w51],[w19,w2,w10,w5,w1,w0],[w14,w2,w10,w5,w1,w0],[w2,w4,w3,w10,w55,w1,w0],[w2,w4,w3,w10,w49,w1,w0],[w2,w4,w460,w3,w1,w0],[w2,w4,w461,w3,w1,w0],[w88,w2,w4,w1,w0,w6],[w88,w2,w4,w3,w7,w1,w0],[w88,w2,w4,w3,w1,w0,w51],[w19,w88,w2,w4,w3,w1,w0],[w14,w88,w2,w4,w3,w1,w0],[w2,w4,w3,w77,w44,w0],[w300,w2,w4,w3,w1,w0],[w2,w4,w3,w200,w1,w44,w0],[w2,w4,w3,w10,w1,w98,w0],[w62,w4,w3,w10,w1,w0],[w2,w4,w158,w3,w10,w1,w0],[w24,w2,w4,w3,w77,w0],[w2,w4,w3,w77,w1,w0,w16],[w147,w2,w4,w3,w1,w0],[w2,w4,w3,w10,w60,w1,w0],[w2,w4,w61,w10,w1,w0],[w2,w185,w4,w3,w10,w1,w0],[w8,w4,w10,w1,w0,w6],[w157,w2,w4,w10,w1,w0],[w2,w4,w77,w1,w0,w6],[w140,w2,w4,w1,w0,w6],[w2,w4,w200,w1,w0,w6],[w80,w2,w4,w1,w0,w6],[w2,w4,w10,w7,w1,w0,w6],[w2,w4,w10,w7,w1,w6],[w19,w2,w4,w10,w1,w6],[w14,w2,w4,w10,w1,w0,w6],[w2,w4,w10,w13,w1,w0,w6],[w2,w4,w10,w13,w0,w6],[w11,w2,w4,w10,w1,w0,w6],[w11,w2,w4,w10,w0,w6],[w2,w4,w3,w462,w1,w0],[w463,w2,w4,w3,w1,w0],[w2,w4,w3,w77,w7,w0],[w14,w2,w4,w3,w77,w0],[w2,w4,w3,w10,w1,w236,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelN true s15_T 6 s15_d_6_3 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1150 [687110500033868217,8193845666392682587,123395105777262071,7161288415217512475,7392018215164834227,9695641261349784310,7162519007702480489,17416236103934939615,8680970846296667648,13122112042999707065,3419843419119368433,934245643304257264,10836170273190911479,7386107235426276955,7404470182303561270,17756601980054998518,7381120373201604390,10499498294162168727,1979200212326265240,1008436049129627443,3992266349305620037,4394263484876939507,17524618172793643257,17893915603098414176,10083626652362391837,17003060975909320209,3490231657069491063,9224358375563432851,3971672608037297024,13224986869200018297,18119795179559275765,1386511510646157795,4076702792661667840,17416379096879980379,4590068919581213213,1062863470228274355,12949663002011963395,5040287404961309426,4263548799982615192,5407563903419004600,9829963029683907339,9347701885651431608,12732996352339064891,831065523288848514,9991406783536720651,18084346933589162011,1953333044254284680,1964688033504934024,6594777652973300984,1987415807627496953,795786127447559672,4849167727714321515,1011981998357170955,17535642876020701227,17449355862020404114,13455097451108839965,3144270769866061867,10041684921471902394,10789134536965209727,3117086837491415737,3137350842184350507,3117086820378131328,3101690465160479851,12734696176112855819,5433516790899978422,8388889019531438859,2462187724526104759,4674502730494031979,9167968876173948342,482650607222213625,1007257543190977339,1979133347202037668,11176733240063638331,11389031791973837723,17417419888941836199,8699961038979424797,8591526171445240287,8625534533571619481,13124016566549777034,17914062033526696842,13526487331342352925,9807462521678994939,3754670149456305051,12142181472986575283,10025540032374148026,8769572284399122872,16770168727927228535,9833462140382196657,11221733919966372319,17554360477679039643,18383537677021074421,15893057114546485356,16789334986707294131,8583362466187540599,16680061580846178527,5454980631307074225,13518550167423230431,17831949397101624091,8192530919926272797,11272993064468855579,13453245459153288055,1991186915834626481,1953343101023545588,4843477357030420959,5149614503606990663,16105919258234680391,5827459230133553952,3101585324891548072,5407481233884796315,2462249124691053387,13166444066113095787,12877681063139699574,12747071174299269047,13066468071987280823,3593779242908079794,7731471391692899395,13786991470545486644,16336011063841235381,0]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := [[w2,w4,w3,w1,w236,w0],[w2,w4,w3,w1,w464,w0],[w74,w2,w4,w3,w7,w0],[w2,w4,w3,w10,w237,w1,w0],[w2,w4,w465,w3,w1,w0],[w466,w2,w4,w3,w1,w0],[w2,w4,w3,w237,w1,w0],[w2,w4,w3,w135,w1,w0],[w2,w3,w135,w1,w0],[w467,w2,w4,w3,w1,w0],[w2,w4,w3,w10,w137,w1,w0],[w2,w4,w3,w10,w137,w0],[w186,w2,w4,w3,w10,w0],[w2,w4,w3,w137,w1,w0],[w2,w4,w3,w137,w0],[w186,w2,w4,w3,w0],[w2,w4,w3,w468,w1,w0],[w2,w4,w3,w156,w10,w1,w0],[w2,w4,w469,w3,w1,w0],[w80,w2,w4,w48,w1,w0],[w2,w4,w3,w156,w1,w0],[w4,w3,w10,w7,w1,w42,w0],[w4,w3,w10,w1,w42,w0],[w2,w4,w10,w7,w1,w38,w0],[w2,w4,w10,w1,w38,w0],[w2,w4,w3,w7,w1,w189,w0],[w2,w4,w3,w1,w189,w0],[w301,w2,w4,w3,w7,w1,w0],[w470,w2,w4,w3,w1,w0],[w21,w4,w3,w10,w1,w0],[w2,w4,w3,w155,w1,w0],[w2,w34,w3,w10,w1,w0],[w2,w4,w20,w10,w1,w0],[w2,w4,w3,w190,w1,w0],[w63,w4,w3,w1,w9,w0],[w17,w4,w3,w7,w9,w0],[w4,w81,w3,w1,w9,w0],[w4,w3,w48,w1,w9,w0],[w12,w4,w3,w99,w9,w0],[w12,w26,w4,w3,w9,w0],[w26,w4,w3,w1,w9,w0],[w12,w21,w4,w3,w1,w0],[w21,w4,w3,w1,w9,w0],[w21,w4,w3,w1,w0],[w12,w4,w3,w5,w1,w9,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelN true s15_T 6 s15_d_6_4 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 993 [49551704559170619,13275352632684853760,9982791526973648515,4780798754259591816,10313839296201356036,17058269005227530933,5827476720449166891,4662552405772251833,13021412544605814964,3119599446927937009,3142152904313088779,3725386856277969771,842449172885658555,11867189186795641675,2886414952694434228,9489621437903481730,1005635002473117755,11140299286168423349,12731880332310526123,16086446232905416322,13022667721694284577,13383497123936523449,5425442525127673523,13302263494740576779,4263672358394084998,12876402156057345323,3132098198088438454,1346989357297785661,8265181423358621531,6571932612169058133,3982408037606595571,3128641899267323223,8803992674137221949,2166764844199784058,1233514280233906663,16007452369480928791,2163574107321292260,797333844545222117,5932689145503197345,16335215056145562485,3153660988058465201,813914905628068651,12734010557586955083,13295388849618230144,9789465680725914291,13164786331944400699,13020105193817617078,13526193929218401978,13328885474148922039,12928474897498815183,12877398493421591347,10070644645096563781,12878785004891237163,18253335223648629433,12948381073595591623,12949733176810517425,12281801866101371825,4578853687117841775,13309457080302024117,3108981463029459794,12877111522707496741,3765933245605250112,13435779915148063603,3105087983812195251,6157181856387450289,13219418910856754407,2480207048322626224,12341046277994326059,4921032172648930803,4765973002771411883,4914609942555201947,1946030247126102811,1993479706858730418,5311848100082648308,12916061906698257198,2894461835831980720,10028209236948517412,5023963593896635179,4916588749825263284,3297315744028444338,6609977327666508466,13093853858299362062,716371377742132149,3137826934016286603,13310591527328385835,17907354120050095803,3137649237576903465,2180274064251348011,10032677654446222123,13166192907220888411,5167796681777113922,4912053293038257844,1681342649271342187,12989555101971196757,8481475859679230786,1465283159062252356,1233514282179749662,16533918327521943063,12766522902552755447,281717]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := [[w12,w3,w5,w1,w9,w0],[w31,w12,w3,w1,w9,w0],[w12,w4,w3,w1,w9,w0,w16],[w12,w4,w3,w1,w9,w0,w6],[w12,w4,w3,w7,w9,w0],[w14,w12,w4,w3,w9,w0],[w12,w4,w3,w1,w40,w9],[w120,w12,w4,w3,w1,w9,w0],[w120,w12,w4,w3,w1,w9],[w4,w3,w5,w27,w1,w9,w0],[w191,w2,w3,w5,w1,w0],[w2,w3,w5,w1,w9,w0,w16],[w39,w2,w3,w5,w1,w9,w0],[w2,w4,w5,w1,w9,w0,w6],[w238,w2,w4,w3,w1,w0],[w2,w4,w3,w23,w1,w9,w0],[w2,w4,w3,w1,w9,w0,w32],[w22,w2,w4,w3,w1,w9,w0],[w41,w2,w4,w3,w1,w9,w0],[w2,w4,w3,w5,w7,w9,w0],[w2,w4,w3,w5,w1,w40,w0],[w3,w5,w27,w1,w9,w0],[w2,w5,w1,w9,w0,w6],[w238,w2,w3,w5,w1,w0],[w2,w3,w23,w5,w1,w9,w0],[w2,w3,w5,w1,w9,w0,w32],[w22,w2,w3,w5,w1,w9,w0],[w41,w2,w3,w5,w1,w9,w0],[w2,w3,w5,w7,w9,w0],[w2,w3,w5,w1,w40,w0],[w31,w253,w2,w1,w0],[w31,w2,w3,w7,w9,w0],[w31,w2,w3,w1,w40,w0],[w471,w2,w4,w3,w1,w0],[w191,w2,w3,w1,w0,w16],[w57,w4,w3,w1,w9,w0,w16],[w57,w4,w3,w1,w9,w0],[w39,w2,w3,w1,w9,w0,w16],[w78,w2,w4,w3,w1,w9,w0],[w2,w4,w3,w7,w9,w0,w16],[w2,w4,w3,w60,w9,w0,w16],[w2,w4,w3,w60,w9,w0],[w2,w4,w3,w1,w40,w0,w16],[w2,w4,w3,w1,w183,w0,w16],[w2,w4,w3,w1,w183,w0],[w2,w4,w3,w61,w1,w9,w0],[w472,w2,w4,w3,w1,w0],[w253,w2,w4,w1,w0,w6],[w8,w4,w3,w1,w9,w0,w6],[w8,w4,w3,w1,w9,w0],[w157,w2,w4,w3,w1,w9,w0],[w35,w2,w4,w1,w9,w0,w6],[w2,w4,w3,w7,w9,w0,w6],[w2,w4,w3,w7,w9,w6],[w2,w4,w3,w13,w9,w0,w6],[w2,w4,w3,w13,w9,w0],[w2,w4,w3,w1,w40,w0,w6],[w2,w4,w3,w1,w40,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelN true s15_T 6 s15_d_6_5 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1131 [296666622614014859,13296749744622345867,14949057241401832885,10082215930407209149,10041720446952085681,9912804384926539355,1566888317937223515,6608113179729572187,7214191266357566712,12949746353434261748,17554825004633647939,15842534254102630217,4268081646665417948,1142581369588921060,16952767622682688945,12876965111974348779,5599253462021522355,13016799144948579140,4807791320237360219,4294282593849529643,45234664472158054,10956037585854177328,11036962821388651275,17604488431468260096,9563011307356600401,13258892255009915359,6970148356878789112,11148157692105182479,2252326540989665718,13114485667565091584,3868675210434274227,12876665446475161648,2241016155275946371,1521641312367634419,17475007458079743474,17874581440975680797,3115177377390720631,17730462784172270155,2724187250644029319,16114354475899334832,6133332822096310081,6596590162884123483,17921665048254062427,11897938163289523485,13050860757514095499,11503053250590902411,14830208689784457159,1973540150272439735,17548434303996613087,216232284376616841,3536193642517896691,13310819720153335359,2157528470960398484,223823221411224438,9261860095742833840,7052461572716716399,9822878393822486009,2158550937410870155,10991228476687511734,17496730323080635632,7052461514961350502,17295149265366152440,4554844985617221405,13365441313627829043,4152037630400214967,6643888039589774083,10057488981320505075,430779009769466041,3846601048994298426,4562047595139451747,4066196309797636376,6593411149826883715,13365438153575237048,505328884256802743,3458784169052468016,1034585161213194251,12948377315166075450,12728493859356783282,12682219015305692083,2643613303574317828,13453576666457879042,2158547714535129636,16337004141787287399,10032677821313365681,11500354151295691611,12948888292443885818,7656646453357583250,765417116415407787,2645427034356842255,7726811427146498133,12978806484688923451,12733173821971918848,6980300468792717316,4746560065400143874,1991077019448773388,13438495756373414837,2986413336749011635,5425442524853123858,4157635249552202507,3004802120053109171,12911821998685008434,13220021718053564961,14347904068895053297,10028209236952423925,3121756688737836587,6583071852811498421,13310436470412743345,8205325338287143042,5416488034100431359,13669471173490307362,16653736364446809945,17444726095758981279,1043484870113598833,4417818212110301651,9358439563715140403,2159969423905993522,9358237151506063287,4265925839328484436,1385907689622289259,12836200248571570963,11844994747413575003,3142731694108947355,4558170356492394283,11214986923690254815,3684826613254805939]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := [[w2,w4,w3,w1,w68,w0,w6],[w2,w4,w3,w1,w68,w0],[w2,w4,w126,w3,w1,w9,w0],[w35,w2,w4,w3,w7,w9],[w35,w2,w4,w3,w1,w40],[w19,w2,w4,w3,w7,w9,w0],[w58,w2,w4,w3,w7,w1,w0],[w63,w4,w3,w7,w9,w0],[w2,w4,w3,w7,w9,w50,w0],[w2,w4,w3,w7,w9,w38,w0],[w58,w2,w4,w3,w7,w9,w0],[w58,w2,w4,w3,w7,w0],[w120,w2,w4,w3,w7,w9,w0],[w19,w21,w4,w3,w1,w9,w0],[w19,w2,w4,w3,w1,w302,w0],[w120,w2,w4,w3,w1,w40,w0],[w2,w4,w3,w1,w40,w329,w0],[w2,w4,w3,w1,w329,w0],[w2,w4,w3,w1,w40,w192,w0],[w2,w4,w3,w1,w192,w0],[w120,w21,w4,w3,w1,w9,w0],[w2,w242,w3,w1,w0],[w2,w4,w193,w1,w0],[w2,w330,w3,w5,w1,w0],[w303,w2,w4,w3,w1,w0],[w2,w4,w304,w3,w1,w0],[w2,w4,w159,w5,w1,w0],[w2,w159,w5,w1,w0],[w473,w2,w4,w3,w1,w0],[w2,w4,w3,w474,w1,w0],[w17,w4,w3,w1,w42,w0],[w63,w4,w3,w1,w42,w0],[w2,w4,w174,w3,w1,w0],[w2,w4,w3,w305,w1,w0],[w63,w26,w2,w4,w3,w0],[w63,w2,w4,w3,w5,w1,w0],[w63,w2,w3,w5,w1,w0],[w31,w63,w2,w3,w1,w0],[w63,w2,w4,w3,w1,w0,w16],[w63,w2,w4,w3,w1,w0,w6],[w17,w21,w4,w3,w1,w0],[w2,w4,w239,w3,w1,w0],[w2,w239,w3,w1,w0],[w2,w4,w3,w121,w1,w0],[w2,w4,w121,w1,w0],[w2,w104,w4,w3,w5,w1,w0],[w2,w104,w3,w5,w1,w0],[w31,w2,w104,w3,w1,w0],[w2,w104,w4,w3,w1,w0,w16],[w2,w104,w4,w3,w1,w0,w6],[w17,w2,w3,w5,w1,w0,w16],[w39,w17,w2,w3,w5,w1,w0],[w17,w2,w4,w5,w1,w0,w6],[w17,w2,w4,w3,w1,w0,w32],[w22,w17,w2,w4,w3,w1,w0],[w17,w2,w4,w3,w5,w7,w0],[w14,w17,w2,w4,w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelN true s15_T 6 s15_d_6_6 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1073 [7205040184077701343,10804877924673477050,11257647991222410396,17998215756335754043,4200463494391489565,9358255404177016122,5432101713604158001,3419114135646315035,3736636601073352118,11683352283355758003,5833625696394781346,17447198617826448308,6129235559479733225,9808266858060035140,12114107763870237151,13229877736198865375,17601491362313149949,13066587517018146845,12952312404550755126,15823430236348724925,13511325922346233819,3292837076026269181,17560135988929646834,13498734717183946576,793953095938024370,338530502106434306,5889102633439873822,2158386061890421330,2567821014553227256,12876832244432614171,12732996330140414385,2676575625620960052,6074147599604165155,2305895793893975780,16437612949295718430,2170735226582736421,12685265906312290784,13423823299718896432,13022902394603812020,1266038782800995506,7756621303561950385,5407428264052669259,11205150178359847771,6613238861254662997,4270461728180618315,1809869466032452324,12732988627283037019,3110580566923691072,10019131530536487731,12329636540181584776,7715134601605876619,10054489219318954091,13310591608126931768,9982853855567196592,1960045619144891275,8870746691808170463,10019176817354291123,16472853845243398955,4916597848725304497,10062361757558028468,4805873697413444282,4806383393823212587,5094762203779402564,4270656179812379483,3115131032087268164,13020665956150225723,13428409884797613749,12876929377584066742,12805907143109817266,813756851635691000,7753962069110238027,3110645132125563818,10046170965568334683,5434185635697724251,16108122048990393899,13135675659625477265,8902309537797158840,12734138638350900059,10062648747356434613,8888735628778650203,3119604327998507787,13059079114295000991,4806541654980998163,6596431241161229397,13453065980099093611,12835060592629037748,12734412979632294820,13650212193411416752,17634321410022776314,9880328832981158689,1964612029095732379,17415905270182058820,13650159004706122013,1088634426682814896,13450484219402893755,1953293726430236226,16436969987651703263,5661551714188835249,810166050734447390,2262015694500219723,10073368952558359442,1088632088828885643,7833093937614777003,12835014815163875478,827390956435124476,12834989601109758495,12468507698932949488,12186161951564061613,13093574903895625499,2158450635206604727,5454052162994088730,11664264836124731051,9864837338573798274,13596678877788989099,12994339902591269269,7400120852784001715,3401921934113076095,310074]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := [[w2,w3,w5,w475,w1,w0],[w240,w2,w3,w5,w1,w0],[w17,w2,w5,w1,w0,w6],[w17,w2,w3,w23,w5,w1,w0],[w17,w2,w3,w5,w1,w0,w32],[w22,w17,w2,w3,w5,w1,w0],[w41,w17,w2,w3,w5,w1,w0],[w17,w2,w3,w5,w7,w0],[w14,w17,w2,w3,w5,w0],[w31,w17,w2,w3,w7,w0],[w14,w31,w17,w2,w3,w0],[w331,w2,w4,w3,w1,w0,w16],[w331,w2,w4,w3,w1,w0],[w2,w476,w4,w3,w1,w0,w16],[w78,w17,w2,w4,w3,w1,w0],[w17,w2,w4,w3,w7,w0,w16],[w14,w17,w2,w4,w3,w0,w16],[w17,w2,w4,w3,w60,w0,w16],[w17,w2,w4,w3,w60,w0],[w129,w17,w2,w4,w3,w0,w16],[w17,w2,w4,w3,w61,w1,w0],[w52,w2,w4,w3,w1,w0,w6],[w52,w2,w4,w3,w1,w0],[w2,w93,w4,w3,w1,w0,w6],[w17,w8,w4,w3,w1,w0,w6],[w17,w8,w4,w3,w1,w0],[w157,w17,w2,w4,w3,w1,w0],[w17,w2,w4,w3,w7,w0,w6],[w17,w2,w4,w3,w7,w6],[w14,w17,w2,w4,w3,w0,w6],[w17,w2,w4,w3,w13,w0,w6],[w17,w2,w4,w3,w13,w0],[w11,w17,w2,w4,w3,w0,w6],[w17,w2,w4,w126,w3,w1,w0],[w35,w17,w2,w4,w3,w7],[w17,w2,w4,w3,w1,w50,w0],[w17,w4,w3,w7,w42,w0],[w17,w2,w4,w3,w7,w50,w0],[w17,w2,w4,w201,w3,w1,w0],[w254,w12,w4,w3,w1,w0],[w2,w3,w5,w1,w44,w0,w36],[w24,w2,w3,w5,w1,w0,w36],[w332,w2,w3,w5,w1,w0],[w2,w4,w5,w1,w18,w0,w36],[w2,w4,w3,w25,w1,w0,w36],[w37,w2,w4,w3,w1,w0,w36],[w333,w2,w4,w3,w1,w0],[w2,w4,w3,w5,w128,w1,w0],[w2,w5,w1,w18,w0,w36],[w2,w3,w25,w5,w1,w0,w36],[w2,w3,w5,w1,w83,w0,w36],[w43,w2,w3,w5,w1,w0,w36],[w37,w2,w3,w5,w1,w0,w36],[w333,w2,w3,w5,w1,w0],[w2,w3,w5,w128,w1,w0],[w31,w2,w3,w128,w1,w0],[w87,w2,w4,w3,w1,w0,w36],[w2,w4,w3,w1,w306,w0],[w2,w4,w3,w64,w1,w0,w36],[w477,w2,w4,w3,w1,w0],[w144,w2,w4,w3,w1,w0,w36],[w2,w4,w3,w1,w478,w0],[w2,w4,w130,w3,w1,w0,w36],[w479,w2,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelN true s15_T 6 s15_d_6_7 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 973 [12939009631422832411,2001556128490699964,5425611655406571743,12760283100897364859,1029939998200738996,13093572297998027643,13308621447237056440,9827331258004938228,2069582008110096287,14088258788257680145,18132019496510404023,11664177486192828186,12089334290849278,7361448019263402463,13141980555233364939,12871815000455452852,2159392014103000631,5465714047177418297,12912772027144424395,8904046946939254711,9779983957336488721,16869904657137327995,11082007622474244575,12809138712949011171,6980354224408015132,1815795603948304307,10932905461859989785,8863094627232676731,12991489718578327552,3137778254789784242,13164782620284203706,7598771806517114296,12925576161687363499,6032418545281946964,13165067018691654971,3106187782518884279,17490226800719492116,12876560096946784797,12878653963115869360,13094416787413707334,13087942838307806134,7718595480692334066,16085492229668452180,3142138147941055137,10052363513423352402,3105827832517396523,13095238322997635874,6274713554744462069,15846511175606486709,8887070699738575835,11317118829038001988,13240479410716603311,4952613477348928951,6155103163008135647,2860542188621050335,7725557593539260723,13498813566413944123,8873352935836969787,12817038199384814443,5136147243957165561,13669957464336620404,6425311815763736509,5598229098244884153,4292696887688184756,8452610242135820347,15789048966071800945,1157508155666460688,12256283714468384950,10955868131006181722,1259523085518199563,9489842019911559509,6146247254930576745,5409130170343439323,8480642464904276770,8798708808874147351,9765411153521632438,7451518668109738951,74222603039639579,18094891662148370711,17544630096174147407,1837486360914959219,18209110883544777183,17432059700574025270,7041028231252368413,7471476948142962873,1664943777207400088,1229073236381536030,8896763927847730042,2159393241389143927,12757414687445029196,8825382206302654736,3845433139670290807,16088058210239080255,15826135146409172401,12817002319212925109,12948608363470904222,266750392769034772,4878589190430855499,8811093707849430900,6186577767826826618,13021226708478636979,281250348637058736]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := [[w2,w34,w3,w1,w0,w36],[w2,w4,w20,w1,w0,w36],[w2,w4,w3,w128,w1,w334,w0],[w2,w4,w3,w1,w334,w0],[w2,w4,w3,w1,w307,w0],[w2,w4,w81,w3,w1,w99,w0],[w26,w2,w4,w81,w3,w1,w0],[w12,w2,w81,w3,w5,w1,w0],[w12,w2,w4,w3,w79,w1,w0],[w2,w81,w3,w5,w1,w0],[w24,w2,w81,w3,w1,w0],[w39,w2,w81,w3,w1,w0],[w2,w4,w3,w79,w1,w0],[w220,w2,w4,w3,w1,w0],[w2,w4,w480,w3,w1,w0],[w481,w2,w4,w3,w1,w0],[w2,w4,w81,w3,w7,w1,w0],[w14,w2,w4,w81,w3,w1,w0],[w2,w4,w3,w48,w1,w99,w0],[w26,w2,w4,w3,w48,w1,w0],[w12,w2,w4,w48,w5,w1,w0],[w12,w2,w48,w5,w1,w0],[w2,w4,w48,w5,w1,w0],[w2,w48,w5,w1,w0],[w482,w2,w4,w3,w1,w0],[w30,w2,w4,w48,w1,w0],[w35,w2,w4,w48,w1,w0],[w2,w4,w3,w483,w1,w0],[w484,w2,w4,w3,w1,w0],[w2,w4,w3,w48,w7,w1,w0],[w14,w2,w4,w3,w48,w1,w0],[w12,w4,w3,w1,w42,w0],[w63,w2,w4,w3,w99,w0],[w12,w2,w3,w5,w1,w99,w0],[w31,w12,w2,w3,w1,w99,w0],[w2,w4,w3,w7,w99,w0],[w12,w108,w4,w3,w1,w0],[w12,w2,w242,w3,w1,w0],[w12,w2,w4,w193,w1,w0],[w255,w26,w2,w4,w3,w0],[w12,w2,w4,w195,w3,w1,w0],[w12,w2,w4,w3,w194,w1,w0],[w12,w26,w2,w3,w5,w1,w0],[w31,w12,w26,w2,w3,w1,w0],[w12,w26,w2,w4,w3,w44,w0],[w12,w26,w2,w4,w3,w18,w0],[w26,w21,w4,w3,w1,w0],[w26,w2,w4,w195,w3,w1,w0],[w2,w4,w195,w3,w1,w0],[w2,w4,w3,w194,w1,w0],[w26,w2,w4,w3,w5,w1,w0],[w26,w2,w3,w5,w1,w0],[w31,w26,w2,w3,w1,w0],[w26,w2,w4,w3,w44,w0],[w24,w26,w2,w4,w3,w0],[w26,w2,w4,w3,w1,w0,w16],[w26,w2,w4,w3,w18,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelN true s15_T 6 s15_d_6_8 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1165 [3796552134113367108,8391019899623103249,9056862365545972191,12773374181322209076,12760020129114468532,815350662886476564,17805873084867749202,8595976730709556253,6136055147373754039,804215466602763698,13526925559703769419,13092723588042787654,816195752040302002,5416470579498414257,13021237255062027215,11867746681795271409,12365073340602974331,13021236608529144879,5452492121367163570,5452535043540601753,12876120161828676786,13517858522829394096,13020109980893400027,6103850104948897208,1966748242871909583,5414007673451125579,818313140578768187,7731355696655715083,16072884728410696482,6578452126865077824,12876842670096079787,12733565875072185270,1991915627768623284,12948986971622259307,12806631276870849876,7740345621821475748,667863123744238411,14049741771045948219,1984882643803484431,12873569803278910091,13000691165965660038,10570277266812091064,13970037519550023545,8686249472176683196,9784273289865639345,9851766622289180551,1957705858283542411,12803929147411251359,8195057887357733040,11529411518017354423,10052447276677315514,13970037988441722428,13292527667050941325,13308332305693063352,16107839268225846017,15122836843381505729,1420797134888875888,12732442165615309745,17921430101226336804,3106106379275580429,13295342028818619179,2932559945785899449,13306495995738814378,9987818196835006899,4281581202218645946,10055302578749270827,10028294513346956043,7726975655172378219,12733000717505574229,13165065506886431158,9705021869472723382,12345047430667548571,12676323105076419355,12818010567141931895,6596441100543832758,4806383393555823496,4403944476889525083,4565395765878502468,13598646282249866040,3829265940796693388,4261845786808233984,6378296305109938747,12700913704031763269,12835896872597127860,12989554797455728450,195255959423595586,16087616679163639987,12989142480166602193,6576455924548584888,5031048047988363743,10661346022794173252,8337432466922181131,13310313665061638623,16107989350412580984,4806004432218818513,16074551936710034098,3110710499052271825,17849932135389705556,16121597400479145245,7713341713561811153,4674473566498173620,10661344914802009278,2966476923231909050,1953290633547824018,12732996323720745439,9420024878489265844,7645717210401019938,17851092306203396939,10930649143298018589,12284442838928832442,16105164237397341366,17850219122788906832,17849944357201476499,17849946556224761117,10662184952496066077,10930536993129054075,6597783742081774010,17429457286192659323,16088060394055441693,12889829093466700753,3128606645642005321,7753909292822194987,13509526796204968811,5096871167566067131,13605901433633940603,5095739945845071351,1179]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_9 : List (List Nat) := [[w30,w26,w2,w4,w3,w0],[w26,w2,w4,w3,w1,w0,w6],[w26,w2,w4,w3,w7,w0],[w14,w26,w2,w4,w3,w0],[w12,w241,w2,w4,w3,w1,w0],[w29,w12,w4,w3,w1,w0],[w12,w2,w3,w5,w1,w44,w0],[w24,w12,w2,w3,w5,w1,w0],[w39,w12,w2,w3,w5,w1,w0],[w12,w2,w4,w5,w1,w18,w0],[w12,w2,w3,w5,w79,w1,w0],[w2,w3,w5,w79,w1,w0],[w177,w2,w3,w5,w1,w0],[w12,w241,w2,w3,w5,w1,w0],[w29,w12,w3,w5,w1,w0],[w12,w2,w5,w1,w18,w0],[w12,w2,w5,w1,w0,w6],[w12,w2,w3,w25,w5,w1,w0],[w12,w2,w3,w5,w1,w83,w0],[w43,w12,w2,w3,w5,w1,w0],[w37,w12,w2,w3,w5,w1,w0],[w12,w2,w3,w23,w5,w1,w0],[w41,w12,w2,w3,w5,w1,w0],[w12,w2,w3,w5,w7,w1,w0],[w14,w12,w2,w3,w5,w1,w0],[w31,w12,w2,w3,w7,w1,w0],[w14,w31,w12,w2,w3,w1,w0],[w485,w2,w4,w3,w1,w0],[w12,w243,w2,w4,w3,w1,w0],[w243,w2,w4,w3,w1,w0],[w87,w12,w2,w4,w3,w1,w0],[w12,w62,w4,w3,w1,w0],[w12,w2,w4,w3,w64,w1,w0],[w12,w2,w4,w3,w7,w1,w16],[w486,w2,w4,w3,w1,w0],[w12,w160,w2,w4,w3,w1,w0],[w160,w2,w4,w3,w1,w0],[w73,w12,w4,w3,w1,w0],[w144,w12,w2,w4,w3,w1,w0],[w12,w109,w4,w3,w1,w0],[w12,w2,w4,w130,w3,w1,w0],[w12,w2,w4,w3,w7,w1,w6],[w12,w2,w4,w3,w13,w0],[w11,w12,w2,w4,w3,w0],[w12,w2,w4,w3,w1,w50,w0],[w12,w2,w4,w3,w1,w38,w0],[w12,w2,w4,w34,w3,w1,w0],[w12,w2,w34,w3,w1,w0],[w12,w2,w4,w3,w20,w1,w0],[w12,w2,w4,w20,w1,w0],[w2,w4,w3,w5,w55,w1,w0],[w2,w4,w3,w5,w49,w1,w0],[w2,w133,w4,w3,w1,w0],[w2,w105,w4,w3,w1,w0],[w29,w2,w3,w1,w0,w16],[w29,w2,w4,w1,w0,w6],[w29,w2,w4,w3,w7,w1,w0],[w29,w2,w4,w3,w1,w0,w51],[w19,w29,w2,w4,w3,w1,w0],[w14,w29,w2,w4,w3,w1,w0],[w138,w2,w3,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_9 : LevelN true s15_T 6 s15_d_6_9 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1148 [17776467177061983930,7740451269578014237,13077252082030261946,17086077746692654497,3705148949324856251,7722383987107511076,13165395960676428651,17601399145639687863,16275802649568173597,6150710601465077239,12817771266198086452,13066397565962652516,3122449488702833330,11036963188039699243,13310213736143608715,16275728178513571946,12703252365170310841,453573528334229384,9298684961498390395,7690659932876223873,11050652738672991728,9852802194422378267,5443527363372627383,1082022758436115641,3394406751153729968,13682462657414885820,7515100932752678388,16479937172700089238,5430034526878806016,12805059426576730955,14708181006972137912,8614131873361726310,10082302298690008241,16770773751163457931,2158831400566174896,8414369733295442942,16068857453631708007,57275609893025745,13295454992096763376,14653405931690139132,14649961061827211743,11484655920518564236,2159408852013806399,1563049793701138191,8006830092593520444,2159625494224220433,16275842721881482988,13038448174787415149,17428649684194160737,17428766601297759929,18154537285985012586,14924353831666383901,2159403582280665931,9659649125640444895,17158144258123813343,9562815326165961590,7707740020569312105,4177242000616097971,13366805868533707231,3310148885074118840,9130782291263991568,16089665315059337563,207048715617210882,12732850335305822339,16191648111190389428,6141575477796422320,11651298268654799675,17430121476039684276,12905964907064696349,16087669167454131122,3119634801113610977,4289847330417117995,6609977532042521403,3115218840204785323,4809509536209297887,4945718449997040395,6030983504337222314,13020104114102727135,2572868523736670388,17428785208143135666,4268045913316374450,3108086462277833860,13093569343068527496,13065707445776567042,7723158287711689554,6596457017280183176,16070562123954752443,16091308106723308513,7725770258821445361,6129042264212026299,1226479197109887349,17804230466472212272,4963493475565797149,4285219333864110377,10377618110968618795,5425434668128217387,17625719105793010480,17600423923563130397,11176584366960607277,4284187812623988787,10377101889437204267,4157300785407870807,4920430942032634436,3311556258950300907,13281360878592345952,2981869576145865600,13497534089750334267,6440634089966406528,1020974797393972027,7738938319949227579,13505088459947547477,11185549678343830379,4268117675988989542,7393619426054709867,13143363449445354315,4903849748245378669,11969276529350630808,7523504424606197930,6734585650632253308,1042035718339126742,17468173674155565960,8083390273049694253,3311601048709675811,8506726516496491952,16113038200259227122,3869615725969903106,10426036017469892911,17296514187992437131,258093]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_10 : List (List Nat) := [[w87,w2,w5,w1,w0],[w2,w5,w1,w44,w0,w6],[w2,w3,w5,w1,w98,w0],[w2,w62,w3,w5,w1,w0],[w2,w64,w5,w1,w0],[w123,w2,w3,w5,w1,w0],[w2,w158,w3,w5,w1,w0],[w24,w2,w5,w1,w0,w6],[w24,w2,w3,w1,w0,w32],[w22,w24,w2,w3,w1,w0],[w57,w2,w3,w5,w1,w0],[w2,w5,w1,w18,w0,w16],[w78,w2,w5,w1,w0],[w2,w3,w25,w1,w0,w16],[w37,w2,w3,w1,w0,w16],[w2,w3,w5,w60,w1,w0],[w2,w162,w3,w5,w1,w0],[w2,w61,w5,w1,w0],[w2,w185,w3,w5,w1,w0],[w39,w2,w5,w1,w18,w0],[w39,w2,w3,w5,w7,w1,w0],[w14,w39,w2,w3,w5,w1,w0],[w73,w2,w4,w5,w1,w0],[w8,w2,w4,w5,w1,w0],[w8,w4,w5,w1,w0],[w2,w4,w25,w1,w0,w6],[w37,w2,w4,w1,w0,w6],[w2,w4,w5,w7,w1,w6],[w11,w2,w4,w5,w0],[w2,w4,w3,w28,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_10 : LevelN true s15_T 6 s15_d_6_10 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1008 [3510045785055228387,5432206548770971824,16126110419902281291,3798306226019134177,3310461298294358064,4195725608693395713,77517816217350586,16227279939990269968,13598823083977209443,4696677248797384204,3873959976730049082,16144015650464687286,13094425371587839153,2968226362295476,17346036968370905227,7002516919493349677,17501130186380468107,3310673924227240237,16275922389444976545,479246335275436907,5432667189019017502,16076526485318111712,12258318432028900370,13020207653549965329,12731358933336953108,14362551040159217,13912147336662876342,12153914869451591937,72340180897800627,2192992293044281105,16097555017887320843,2454767893627582226,6999176197310360353,3310535093637242982,7378671974436011905,13022334448240666385,13227266411971251076,1459412069698533237,2512728315428469137,49645561919276929,16169641918985145099,8083713349967179794,1688973516858658998,2512837844412708363,3034849055024094706,8530211643214688535,7287632768213676311,7761496976306954422,1061561324291902238,21218572800060416,237339805184052070,5473667957558852272,34819462955371415,8104130390762945402,1251010360244572528,1564351381547036851,8901110307358839201,9380427998865436928,7256625638553346443,16643935190828851935,72357443170689505,1613615001466478865,1856096511882092902,3310622535030202136,50860527968719314,13268413209697452209,459650209096104586,1161472065999348447,8550947056447173905,5434354571347518641,13092157632155767062,9635470827168926469,2512777731234377728,6582867448480063233,6562178552015401137,13093302297513470705,9808300917499872689,17645632402447478257,1971187967258128941,3311747933054651483,1229814686652031267,13024890359324421617,7220078769776582161,12008469284779134454,7377378217146672694,16121615025188529819,8290546422243636530,11197693716224407136,12803763430038903579,123769485105214257,17398300337480556976,1886977586240872433,12768121762434978577,16103566715156569623,1153223999551292722,13596381228406190048,72060893077291441,12839528803338477824,13261805863178517426,3665818609598521216,3122572526630955875,700850975455]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_11 : List (List Nat) := [[w4,w3,w28,w1,w0],[w97,w2,w4,w3,w1,w0],[w2,w4,w3,w25,w7,w0],[w14,w2,w4,w3,w25,w0],[w187,w2,w4,w3,w5,w1,w0],[w2,w4,w3,w5,w1,w102,w0],[w2,w4,w3,w1,w102,w0],[w2,w4,w3,w1,w66,w0],[w43,w2,w4,w3,w7,w0],[w2,w71,w4,w3,w5,w1,w0],[w2,w4,w3,w5,w56,w1,w0],[w37,w2,w71,w4,w3,w1,w0],[w2,w71,w4,w3,w1,w0],[w335,w2,w4,w3,w1,w0],[w2,w4,w3,w56,w1,w0],[w2,w4,w3,w153,w1,w0],[w75,w2,w4,w3,w1,w0],[w70,w2,w4,w3,w5,w1,w0],[w70,w4,w3,w5,w1,w0],[w2,w4,w3,w5,w53,w1,w0],[w2,w4,w3,w5,w53,w0],[w188,w2,w4,w3,w5,w0],[w70,w2,w4,w3,w1,w0],[w70,w4,w3,w1,w0],[w2,w4,w3,w53,w1,w0],[w2,w4,w3,w53,w0],[w188,w2,w4,w3,w0],[w2,w249,w4,w3,w1,w0],[w2,w4,w3,w101,w1,w0],[w2,w107,w4,w3,w5,w1,w0],[w2,w4,w3,w86,w5,w1,w0],[w2,w107,w4,w3,w1,w0],[w2,w4,w3,w86,w1,w0],[w2,w4,w3,w5,w1,w42,w0],[w2,w3,w5,w7,w1,w50,w0],[w2,w3,w5,w1,w50,w0],[w2,w4,w5,w7,w1,w38,w0],[w2,w4,w5,w1,w38,w0],[w2,w4,w3,w7,w1,w119,w0],[w2,w4,w3,w1,w119,w0],[w154,w2,w4,w3,w7,w1,w0],[w165,w2,w4,w3,w5,w1,w0],[w336,w2,w3,w5,w1,w0],[w337,w2,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_11 : LevelN true s15_T 6 s15_d_6_11 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1030 [4840801041621319142,3151159793376736870,13529708243134919391,12876551909789383531,7618413863241363635,7616121792671492710,16099123118587950747,5419721201259297842,12693030218672860011,8886497048873985713,483387869148572539,17522928906732232478,18138866384343117824,2358482144428020525,813826669717205024,13093288700563199418,1949578200573739074,4255421525117350330,193561345934260,4916597866668177978,7396782395210380900,5783430213419687462,6578434290612174898,160898181663247147,5418027214338651577,5412406619883151435,10028191519497464590,4268061401093450603,3122572769170438912,7146638346324761483,1949578406197410699,11190067710674037579,17121519387101838094,13020921420173216749,1948292864595507641,7740363171707621019,13261805865207016294,2480196663980252032,3110645024492854059,5433212974857063227,13503686583159331618,13405891501487778662,6563069230280559509,1492012070465615047,1670295338288854455,13913619527233522455,5407434834705695924,8194892481237699339,12775406246958933174,1568577263054296244,1963029239281686318,96005737980277015,4835463799005905470,72342381206291531,12948152073141424400,13065987820134578035,12686405958384426515,3310904282539564626,1662143076134497044,12876835755245299022,12917131963042017971,16692489631309017462,2193782013852722514,16531399413541822315,6796467430137884945,13512883522506722,9274420296581283408,6031078730411647160,2157984751564514229,7668047650543266613,5425523794881373542,4296728125406653275,13118415498263247125,1593044237965899531,10028191519498521381,4256248249431305115,6596475702720799339,16099008827715443675,13238246114612983618,11649611245924322160,2478304396181942705,12982570822873495222,7113054856955605173,3312471055737400139,13824556290812898179,11664476505774239220,1266687924174998347,13424004234342001483,806338996060402868,1038935897496727563,16076473718953152672,13453151157655812610,8192523474383778224,12803934615004887735,12284308752663228592,13822024121020992283,16479147901175706291,2676628380672373168,827363072474960459,4846634516817333067,12250635456822153259,49733113078755370,13065541829615333553,7359550295060427443,299067431204437]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_12 : List (List Nat) := [[w2,w21,w4,w3,w5,w1,w0],[w21,w4,w3,w5,w1,w0],[w2,w201,w3,w5,w1,w0],[w2,w4,w139,w5,w1,w0],[w2,w4,w3,w338,w1,w0],[w2,w108,w4,w3,w5,w1,w0],[w2,w34,w3,w5,w1,w0],[w2,w4,w20,w5,w1,w0],[w2,w4,w3,w33,w1,w0],[w54,w2,w5,w27,w1,w0],[w2,w5,w27,w1,w18,w0],[w2,w5,w27,w1,w0,w6],[w2,w3,w27,w1,w0,w32],[w22,w2,w3,w27,w1,w0],[w2,w3,w5,w55,w27,w1,w0],[w2,w3,w5,w55,w1,w0],[w247,w2,w3,w5,w27,w1,w0],[w2,w3,w5,w49,w27,w1,w0],[w2,w3,w5,w49,w1,w0],[w248,w2,w3,w5,w27,w1,w0],[w2,w3,w5,w27,w7,w1,w0],[w2,w3,w5,w27,w1,w0,w51],[w19,w2,w3,w5,w27,w1,w0],[w14,w2,w3,w5,w27,w1,w0],[w2,w133,w3,w5,w1,w0],[w2,w105,w3,w5,w1,w0],[w29,w2,w5,w1,w18,w0],[w29,w2,w5,w1,w0,w6],[w29,w2,w3,w1,w0,w32],[w29,w2,w3,w5,w7,w1,w0],[w29,w2,w3,w5,w1,w0,w51],[w19,w29,w2,w3,w5,w1,w0],[w14,w29,w2,w3,w5,w1,w0],[w73,w2,w5,w1,w0],[w2,w25,w5,w1,w18,w0],[w2,w25,w5,w18,w0],[w43,w2,w5,w18,w0],[w37,w2,w5,w1,w18,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_12 : LevelN true s15_T 6 s15_d_6_12 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1072 [4806596107344672945,3128412995228207915,8480740090668193355,16225277784157274847,1221567842859708786,10453229766105805079,11934839703589296459,1156100240153646458,12327852698628120587,8120284183277187499,5814346259836776753,3115177487101897227,7727636762953460539,813826669933906722,12324464938804005467,1021240914758467,12682341060428474922,338071102058859264,338079691274334943,206956350133021611,3315497096466071742,219271208845355783,144945516656699934,1946879606948329371,3458817301983441843,3580889791542255664,16810624159945074251,10817251277659670914,16128566694629706598,5971575143031684674,7379262661133726896,1987889021364980683,12697105266302407391,1986246744343687169,3310630068362171103,12805923552883140693,7040965035584239029,3310630728442765101,3312770119093662597,10499562958413214117,2001056166886448017,15111983936711674651,13351923916602209890,12804527256520405428,5425479977517002228,7379594807321658552,8027222267499143017,7084971266204418550,18398013058907501270,17878036554177149469,8872923272759206957,2159397640244460393,1992931755892112293,16103495242907271035,9690485455593124690,17667056545131350934,17847874033479797579,4818723489263916589,373227142165234111,2253476245474600987,18109501220472047098,13453674829761448773,17990226482381073905,16110833758220797229,15457584850636241490,8863219629475842962,10972508065493896011,12775334545746173846,17877937006040811700,5439051730692027405,8314453292427338463,13019913544454485807,1114128472191015816,13266219542243519988,11749320106411602020,13331045084377772095,13441990814710320024,1708667898524229735,16097667951185243633,7124531207922412130,13133919233032034236,11143701450413025464,2190913290946111069,7338175113292833503,10405118020577401630,9695795759427334326,10837628958060950966,7021920834283401951,17732543299152414747,8277347186105579053,6592160575949014658,7338130905530294107,7434868433581858078,16106893155835015903,13127415559776405874,17753347373831906774,8277437547563015424,17727124770142969184,3310584670562199341,7814553868967463095,15505319601061621763,2194061609667362927,17848613662841866422,36837378079317517,13850301881925512694,13598156180663508737,2068762638230985909,576607779159847259,12966390386355124315,17618890124609171463,9258001939451303981,555855253580150475,8533483493495867312,16097557105057738230,7471480236373600642,13813067597157006206,8907670168978529788,425210174633281456,2162262196239649566,8192244423107656888,432451562689277431,34628480962337542]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_13 : List (List Nat) := [[w2,w487,w5,w1,w18,w0],[w2,w23,w5,w1,w18,w0],[w2,w5,w1,w18,w0,w32],[w22,w2,w5,w1,w18,w0],[w41,w2,w5,w1,w18,w0],[w2,w5,w7,w1,w18,w0],[w19,w2,w5,w1,w18,w0],[w2,w5,w1,w164,w18,w0],[w2,w5,w1,w0,w339],[w118,w2,w5,w1,w18,w0],[w118,w2,w5,w1,w0],[w45,w5,w1,w0,w6],[w8,w2,w5,w1,w0,w6],[w8,w2,w5,w1,w0],[w8,w5,w1,w0,w6],[w8,w5,w1,w0],[w2,w25,w5,w1,w0,w6],[w2,w5,w1,w83,w0,w6],[w43,w2,w5,w1,w0,w6],[w37,w2,w5,w1,w0,w6],[w2,w23,w5,w1,w0,w6],[w2,w23,w5,w1,w6],[w22,w2,w5,w1,w6],[w41,w2,w5,w1,w0,w6],[w2,w106,w5,w1,w0,w6],[w2,w5,w7,w1,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_13 : LevelN true s15_T 6 s15_d_6_13 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1014 [766709779964264888,792666933722248710,17870573276361351350,7365687705543952429,3312316574494864902,1950373542136755928,14661547949070250719,16100231089284636551,7449435445833460098,8073034347988808119,506411826182951024,461203454555612679,17827411947317258166,7378447459459409197,7380136309176369887,8611360306393847399,4120221576647940891,7864093206852403483,7383214973036392886,13149111991606753297,506381212709493601,18210164432564127518,533425234631936301,1187678168736135943,556418304929984512,11531380766606916475,12714471059223937184,4468099824506483132,12690600455243165899,13258881043517190144,1982008877869180,16175522557422403707,7053034137477898353,18208053405295927569,12684301982451324205,1153732372965563927,9784207064757811200,10583243722065451132,11037743362322854327,3310454764737524449,9839400772854866361,17525935930701100561,1953291789278501165,11664178410317640415,16073770457158393370,733507432241634962,11736119644687278815,9825216051417051411,3311753911649808657,16070444952864536954,17705840957378116002,14431554064305644845,13411145435075376567,12262725390811862984,18276416297270747871,18027329465751824941,1953184747520974609,17632400936375857887,17400833735277894445,16073831623448820525,16081820674937461170,12889071359352576946,2284133350206791453,3310641464413831903,14042025923411369772,10101001955606015477,12406847163844006204,2144522440619573983,3310461023420100081,7502203089075435772,12262729281107261052,7040927888412488415,6995887728997327206,7377851471414242806,6714294982259369580,15195001304154297055,9685785806470246408,13415644610669240195,16587236142156537627,18217868840723919667,1359835518634941741,9722477715452400404,18434041854252430950,16347797705468546605,16125751939325046257,3595621167373613234,16347841514530071263,9346626051337367556,3310621888121366067,12804016322482724718,13664729526919310833,964252139197836785,13238245025380885215,3312510355492679681,6853899310000466094,7380769627877596945,7017119910788783971,16347804818329723182,16577519270748877086,3399654020835388919,17373078525093736879,17500810485050632493,3311820142175966820,16613548093347926383,16097736877894741497,440784259589236562,3342763675361211103,17500852779666170591,7922640105088582076,12889038950270831406,2230090051454329195,9682743455695167249,3312708219018242075,7040874882026828281,797452012615739934,1298126381785243830,7367957095691518943,2159651917285834232,1256255742353334250,13122203722520175327,16009719306595937777,1374461015037763345,1256572401334038035]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_14 : List (List Nat) := [[w2,w5,w7,w1,w6],[w19,w2,w5,w1,w6],[w14,w2,w5,w1,w0,w6],[w2,w5,w13,w1,w0,w6],[w2,w5,w13,w0,w6],[w11,w2,w5,w1,w0,w6],[w11,w2,w5,w1,w0],[w11,w2,w5,w0,w6],[w11,w2,w5,w0],[w2,w3,w5,w28,w1,w0],[w3,w5,w28,w1,w0],[w97,w2,w3,w5,w1,w0],[w2,w3,w25,w1,w0,w32],[w2,w3,w25,w5,w7,w0],[w14,w2,w3,w25,w5,w0],[w187,w2,w3,w5,w1,w0],[w2,w3,w5,w1,w102,w0],[w2,w179,w3,w5,w1,w0],[w2,w3,w5,w1,w66,w0],[w43,w2,w3,w5,w7,w0],[w37,w2,w71,w3,w5,w1,w0],[w2,w71,w3,w5,w1,w0],[w37,w2,w64,w5,w1,w0],[w335,w2,w3,w5,w1,w0],[w37,w2,w3,w5,w1,w0,w316],[w37,w2,w3,w5,w56,w1,w0],[w2,w3,w5,w56,w1,w0],[w37,w2,w3,w1,w0,w32],[w22,w37,w2,w3,w1,w0],[w2,w3,w5,w153,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_14 : LevelN true s15_T 6 s15_d_6_14 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1041 [17943431309627491295,12699581418795915053,18022833635550526331,11736118640988914655,16127458394461908465,17525426857250090499,3310445909425995309,3531380089393582575,1607239794565332464,12254593765438723601,17443531819708388319,4013799612178196269,1432005048095610803,17740595091446392883,17580667539448484157,18429537887966925106,16226471579900673325,16106582968001105921,4464019267959781537,3310473577900453761,17417903414534321883,278965834789637677,1376590412084089106,10465786322805790640,8587785810098773777,18236165337214817247,3310491170200740157,1946186097479639019,16226537570789436913,1301286390472777650,16076503231403784209,12258255181030044691,16083253935892050234,1486996094500778673,16076500045003731679,16074472067781629938,74612717648748291,445300139287904993,914264581593934398,12478894897481108270,17374855337478058720,89499163615625005,4463984489491599840,8232003297174729554,16077573451821884383,3310622609822914835,3322692112049430919,17500725106137473759,16073365847747276312,4463290486078115843,4466484371316268962,4465041811908268242,10893640963748514561,1229251766233534923,13251447137446659039,2519959908781324471,14671156235066828427,16302460452935118326,10021056993788790710,4463883150995502047,3310962079912093219,13237880524971370013,4465517165424616184,11749317705532672851,13310796883697917819,14315366612427733656,7836094555119890022,14295220024200322918,2584895141109786214,1614196071829069678,7811049791616317030,3945155364259652790,8863996625731837798,8625373190580220895,13238669614568397947,13238000011484985265,8868004703715701559,17429876603046558539,3737788892841222973,13921716329430856507,3315145326225210865,8000119621800671,5425582539850594979,10319361589999396489,2164187085130740538,11004890944171135711,14068668687562034059,18217868855548842719,16480442776529657133,461156506000561712,678221281865673312,15194969661307472768,13360774777840852846,7403669240892328856,17756121158813444704,73005789184261421,3676960660192716288,17661532372333435,16083252861844340211,21193306711913186,5431370993081338699,13021517031303502667,412796067331487668,17769066887752562864,10073245440277558333,4890702753304011487,7368978929131844789,13205644047313535158,434034859430919668,10059145869024167547,1030129342857132363,1966695877840817019,4890642075394710395,16095947944379618487,3582080563816437827,10058994199050450102,6980559489983693279,15767434323304586154,16347815879920971950,4890687213924134390,940490481291286075,16103600455910688331,15052356385338864707,5425444586597319856,21193202809376027,7350409797372896843,4890761989435154251,16100089250381129321,6586107833041185666,11991032329162765030,17782513678938920374,34730108034395693,20292706187]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_15 : List (List Nat) := [[w75,w2,w3,w5,w1,w0],[w2,w3,w23,w5,w7,w1,w0],[w14,w2,w3,w23,w5,w1,w0],[w70,w2,w3,w5,w1,w0],[w70,w3,w5,w1,w0],[w2,w3,w5,w53,w1,w0],[w2,w3,w5,w53,w0],[w188,w2,w3,w5,w0],[w2,w249,w3,w5,w1,w0],[w2,w3,w5,w101,w1,w0],[w41,w2,w107,w3,w5,w1,w0],[w2,w107,w3,w5,w1,w0],[w41,w2,w61,w5,w1,w0],[w41,w2,w3,w5,w1,w317,w0],[w41,w2,w3,w86,w5,w1,w0],[w2,w3,w86,w5,w1,w0],[w41,w2,w3,w5,w7,w1,w0],[w14,w41,w2,w3,w5,w1,w0],[w2,w3,w5,w7,w1,w42,w0],[w2,w3,w5,w1,w42,w0],[w2,w5,w7,w1,w38,w0],[w2,w5,w1,w38,w0],[w2,w3,w5,w7,w1,w119,w0],[w2,w3,w5,w1,w119,w0],[w154,w2,w3,w5,w7,w1,w0],[w165,w2,w3,w5,w1,w0],[w337,w2,w3,w5,w1,w0],[w2,w21,w3,w5,w1,w0],[w21,w3,w5,w1,w0],[w2,w139,w5,w1,w0],[w2,w3,w5,w338,w1,w0],[w2,w108,w3,w5,w1,w0],[w2,w20,w5,w1,w0],[w2,w3,w5,w33,w1,w0],[w2,w3,w33,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_15 : LevelN true s15_T 6 s15_d_6_15 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1098 [7684935812782799033,8890125317882006334,14856801671067812831,4465237723021898463,16347915963761503460,17727643642288104301,7085252246176666941,1289223498332239632,5425581921442429607,17823973431518955705,17921147505654305053,17372373297652534016,8310231059268102189,12993975139267464075,17830051577156943352,14174172859205154861,10884346053831783604,6043749464780880267,8823165161933182902,1233547124063041402,1246191201158915254,8291654093057230435,6043684861284932727,8147417546560454135,13238082691927457271,218162310042400196,72955014619869187,14174161405084496691,1257381787920175473,1279577216402548327,555799187636841126,1592354479583369392,8927533837149678838,16607980916701882982,1225282007285817105,6997289410340932427,13309845400553474891,1565716949167813813,12684309673577658545,10027596578656000104,4464393060699927263,12758898316425513893,7380647582844141044,17671545912169938417,8864417034983052897,5425548980595417371,17417138592302523359,1602709415171682589,15145033464627824569,8870884062142769082,8925903502663979743,5425536855758823798,453476407641336940,7259506690940959542,4463091743741752928,4465240654826403622,11546652574385933110,10041772888139608377,6596472667026994703,13426345087874091867,13135707864819534757,3908552389467641972,13073804144495846367,16103494949813729207,554851171811438659,16082911823530506096,3709760126026102371,4465232947567098747,8930389534812921718,1953177119701414879,9170418573499898635,4014857338274427319,18437685968953113399,7472799704156177453,5448355952589609783,17632084923532818617,2182974010690343981,5431736199363449823,7305928423329957475,13402848261111537500,604806946607057720,10073201297283160208,5443606688447860992,223879355213164041,2159295091011752222,5827529777702102993,12038536039476213943,7256625742862939995,1714483329053202555,7196602092811656817,16972795460664031418,5273142803716708235,8628543632348942823,8607732517465192209,8932658902004949983,797542542199978803,3709683031929928247,5446852171988539163,5438974059569092793,6557347737114147601,17374310512463753219,1116903035721132595,3689314368749091211,16076473854381199839,12900551772577214850,17307333587212698416,735176577073230624,3473149935904224048,2895239192566242051,5404374210070680761,12849859559886634483,7986623973594280148,13597267784147088566,993940935802746036,3683384843770716107,50452129940323827,3473595640330837811,0]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_16 : List (List Nat) := [[w2,w3,w125,w1,w0],[w31,w2,w3,w7,w1,w42,w0],[w31,w2,w3,w1,w42,w0],[w31,w165,w2,w3,w1,w0],[w31,w2,w21,w3,w1,w0],[w31,w21,w3,w1,w0],[w221,w2,w3,w1,w0],[w31,w2,w108,w3,w1,w0],[w31,w2,w20,w1,w0],[w138,w2,w4,w3,w1,w0,w6],[w35,w138,w2,w4,w3,w1,w0],[w256,w24,w2,w3,w1,w0],[w488,w2,w4,w3,w1,w0],[w87,w2,w4,w1,w0,w6],[w8,w2,w4,w3,w1,w44,w0],[w8,w4,w3,w1,w44,w0],[w2,w4,w3,w13,w44,w0],[w2,w4,w3,w1,w98,w6],[w2,w4,w3,w1,w489,w0],[w2,w257,w4,w3,w1,w44,w0],[w35,w2,w4,w3,w1,w98],[w21,w4,w3,w1,w44,w0],[w2,w4,w3,w1,w490,w0],[w2,w4,w3,w1,w98,w161,w0],[w2,w4,w3,w1,w161,w0],[w2,w491,w4,w3,w1,w0],[w2,w34,w3,w1,w0],[w2,w4,w340,w1,w0],[w492,w2,w4,w3,w1,w0],[w2,w224,w4,w3,w1,w0],[w2,w62,w3,w1,w0,w16],[w2,w62,w4,w3,w1,w0,w6],[w35,w2,w62,w4,w3,w1,w0],[w176,w2,w4,w3,w1,w0],[w2,w3,w64,w1,w0,w16],[w2,w4,w3,w493,w1,w0],[w24,w2,w71,w4,w3,w1,w0],[w24,w2,w341,w4,w3,w1,w0],[w24,w2,w3,w1,w50,w0],[w2,w341,w4,w3,w1,w0],[w123,w2,w3,w1,w50,w0],[w2,w4,w3,w309,w1,w0],[w123,w2,w3,w1,w0,w16],[w494,w2,w4,w3,w1,w0],[w24,w2,w202,w4,w3,w1,w0],[w24,w202,w4,w3,w1,w0],[w24,w2,w201,w3,w1,w0],[w2,w202,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_16 : LevelN true s15_T 6 s15_d_6_16 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1008 [7839412367126810470,821356516383842251,4100053837277431398,1034438783186481200,8902309535018584971,13428508895188291163,16143998047721429272,10455546380984909873,797332713988227123,6623488261328279313,42143832849490401,13094130048877157913,3810183900112491966,3310456689804589536,12685265773941350432,11111406927456776192,16155784447300598016,3471702994651717179,3106256550976675888,16590696990101967957,795750697318761138,4261022365575557154,11172106086305704747,3581269569165790003,3614617210177854259,3696130602060487490,17743604337812382235,13453008632009163448,16217794287872982514,5841480435639196338,12732026220220464405,1457672408324563728,11759427634662150468,12768287827919346595,12757323436724040371,2381085566670879248,1246172479243530922,5997276979155053090,1291173292925374943,5855036767814816836,818400775242953797,2676699084568070955,12912152125047550500,12876832688692140473,12732577827165156019,1970803791111696564,5134461271523140901,5365934163385210180,16435670383706457122,2170735226582736421,6791958413453435360,135670951661421026,12876831344309690910,4268110640817877938,39127988405885366,4263566940875786928,11795965365664288299,3310145980510935835,773124122226655313,104672506471496624,1359820664655776683,12364918048122420727,16070343701982585529,10689080382142150162,12684783341300390699,3137666484009190064,10028279785376622907,1359958456189116160,13219154524356079625,12725777314392768516,8875252547529883146,11572844423567573168,12682323509288155675,13083285994611499700,49738263986981635,12733007331692923707,10028191519494310656,4272556204625701739,12947870591190872762,12343200391307692803,120272279417393483,1966713195405736731,12805053930643657439,13021227838088458672,12729989126803797686,12326948120058049725,3001501865470547200,528329043382451090,4263664960420916043,13454245162488900427,16234088295964938612,5764690002328619857,1536326363358776069,16513311093317297950,12949742801560605617,1596475028147]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_17 : List (List Nat) := [[w202,w4,w3,w1,w0],[w2,w4,w495,w3,w1,w0],[w2,w158,w3,w1,w0,w16],[w2,w4,w3,w122,w1,w0],[w2,w4,w122,w1,w0],[w2,w34,w3,w1,w0,w16],[w24,w57,w2,w3,w1,w0,w16],[w78,w24,w2,w3,w1,w0],[w24,w2,w3,w60,w0,w16],[w129,w24,w2,w3,w0,w16],[w342,w2,w4,w3,w1,w0],[w24,w8,w2,w4,w3,w1,w0],[w24,w8,w4,w3,w1,w0],[w24,w2,w4,w3,w13,w0],[w24,w2,w257,w4,w3,w1,w0],[w24,w2,w126,w3,w1,w0],[w24,w2,w4,w3,w1,w42,w0],[w24,w2,w21,w4,w3,w1,w0],[w24,w21,w4,w3,w1,w0],[w111,w57,w2,w3,w1,w0,w16],[w197,w2,w4,w3,w1,w0,w16],[w57,w2,w4,w3,w60,w1,w0],[w129,w57,w2,w4,w3,w1,w0],[w2,w4,w3,w496,w1,w0],[w57,w2,w4,w3,w1,w497,w0],[w57,w197,w2,w4,w3,w1,w0],[w197,w2,w4,w3,w1,w0],[w57,w2,w4,w3,w1,w18,w0],[w30,w57,w2,w4,w3,w1,w0],[w57,w2,w4,w3,w7,w1,w0],[w14,w57,w2,w4,w3,w1,w0],[w73,w2,w4,w3,w1,w0,w16],[w144,w2,w3,w1,w0,w16],[w2,w4,w3,w1,w498,w0],[w2,w109,w4,w3,w1,w0,w16],[w499,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w42,w0,w16],[w2,w108,w4,w3,w1,w0,w16],[w2,w4,w20,w1,w0,w16],[w2,w4,w3,w1,w184,w0,w16],[w2,w4,w3,w60,w1,w184,w0],[w2,w4,w3,w1,w184,w0],[w2,w4,w3,w1,w244,w0],[w2,w500,w4,w3,w1,w0,w16],[w501,w2,w4,w3,w1,w0],[w2,w502,w4,w3,w1,w0],[w2,w162,w4,w3,w1,w18,w0],[w30,w2,w162,w4,w3,w1,w0],[w132,w2,w4,w3,w1,w0],[w30,w2,w4,w61,w1,w0],[w2,w4,w3,w318,w1,w0],[w39,w2,w3,w1,w50,w0],[w39,w2,w34,w3,w1,w0],[w39,w2,w4,w340,w1,w0],[w2,w4,w245,w3,w1,w0],[w4,w245,w3,w1,w0],[w2,w4,w3,w310,w1,w0],[w503,w2,w4,w3,w1,w0],[w39,w73,w2,w4,w3,w1,w0],[w39,w2,w109,w4,w3,w1,w0],[w39,w2,w4,w20,w1,w0],[w118,w30,w2,w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_17 : LevelN true s15_T 6 s15_d_6_17 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 1065 [5958560461143044577,16509758513658401054,10034217929850691077,11210068227008368048,8349580254333582139,942027482124562440,12876845618961428960,12817474534755009203,11190893875104520960,11196546971640524059,4466921833746156458,17296564466455011479,17429079258128492349,702229187399825213,341275074482948926,770417970965908235,4463476107394417154,12732275449161325511,12350588833759706608,49738278737219853,2450040666265923870,1990955227773876992,3111447141558590027,16072022719917982896,12334140945429872146,1923412047771147137,2169240861151197873,1959404310143164267,6129693009090646891,338070187767700145,2644216289793662727,2646623011576630043,10777442941727191627,1111143057606226612,13205698641923585713,12758534008662488759,5429389181946249495,3163565393131485963,2770241067032787753,16081355773509284793,13074995846512180851,13020952639583246163,6141620312420873395,3110625402858646331,12949737157026327445,12878723850874172595,12877681063147951026,2512775047624701879,12948012286486459056,16110135302033153938,12731974661632400499,12687253620752994996,2643613303574317828,12876836292170920450,11560752341041218227,9994062665671661479,4266404749320588075,7713341572485163819,12744974134309238647,3116556175362698052,5134291777369672523,3492267999098794975,12744905608457624375,4273998557715238389,13092726094274148018,13308906217225500850,6393470607344971957,3115208578003350843,826254598390623035,8605102043373964107,5416495910347974005,4263549005364679691,13144637780656853307,12948659866484564915,1991630158358033330,1231646791548607083,9380418730889153387,797439159115649387,7719780244400061195,4674502814956886697,16077315357329264922,7359359120445649283,11680967130286103451,2899744982475912122,3319347587971068283,765631088370098618,13020207012784681233,813932496285270192,2355383370771415216,4523528297321275,12991718620958228555,5404321890190865156,13308902931546786560,12817573529930348210,12155982926817856272,17717603114568858475,12878239640945017389,13164550761504174774,3115131101775313079,1202754746653209009,2759486573525035822,1990673752797166434,12703252327900514891,3551980620582163522,3491586977228668401,8073458796632185627,3616392845461554944,547]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_18 : List (List Nat) := [[w21,w4,w3,w1,w18,w0],[w2,w4,w3,w1,w504,w0],[w2,w4,w3,w1,w164,w343,w0],[w2,w4,w3,w1,w343,w0],[w313,w4,w3,w1,w0],[w2,w314,w4,w3,w1,w0],[w2,w344,w3,w1,w0],[w2,w4,w20,w1,w0],[w505,w2,w4,w3,w1,w0],[w2,w506,w4,w3,w1,w0],[w2,w109,w4,w1,w0,w6],[w507,w2,w4,w3,w1,w0],[w2,w4,w508,w3,w1,w0],[w2,w4,w130,w1,w0,w6],[w30,w2,w71,w4,w3,w1,w0],[w30,w2,w251,w4,w3,w1,w0],[w30,w2,w4,w1,w38,w0],[w2,w251,w4,w3,w1,w0],[w2,w4,w250,w3,w1,w0],[w89,w2,w4,w1,w38,w0],[w89,w2,w4,w1,w0,w6],[w509,w2,w4,w3,w1,w0],[w30,w2,w203,w4,w3,w1,w0],[w30,w203,w4,w3,w1,w0],[w30,w2,w4,w139,w1,w0],[w2,w203,w4,w3,w1,w0],[w203,w4,w3,w1,w0],[w2,w4,w3,w510,w1,w0],[w2,w4,w3,w198,w1,w0],[w2,w3,w198,w1,w0],[w2,w4,w252,w1,w0,w6],[w2,w4,w20,w1,w0,w6],[w30,w45,w4,w1,w0,w6],[w30,w8,w2,w4,w1,w0,w6],[w30,w8,w4,w1,w0,w6],[w30,w2,w4,w7,w1,w6],[w19,w30,w2,w4,w1,w6],[w30,w2,w4,w13,w0,w6],[w11,w30,w2,w4,w0,w6],[w30,w2,w4,w3,w1,w42,w0],[w30,w2,w21,w4,w3,w1,w0],[w30,w21,w4,w3,w1,w0],[w45,w4,w3,w7,w1,w6],[w45,w4,w3,w13,w1,w0],[w45,w4,w3,w13,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_18 : LevelN true s15_T 6 s15_d_6_18 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 989 [3312134685547017339,4932642772793521993,13308897946756281460,6393470607344971957,5407498250544161362,5412768967711437744,802294194596717744,3458797850859553291,16293550533481173727,13066146781960740433,2572718990365339920,2730326417533768626,16149380498974696478,2172393213344816673,2440984120825741796,3110645105672003107,7184286195109278523,13020437772259513675,796621717219523253,12948750095423851339,12905972597639559987,16088843568641424058,3692304750678324099,3119652259398714335,3134699645159344955,4265385911873411925,3696060336125459243,3508501143947529035,3594351038019341067,7656112930925107,13165060441710704227,7724635668549949554,11793356441928315818,12877683262204469946,12876830049720906425,12914981464818021304,12876831149334050232,13381521267117830835,3966276475475505332,12805631222029159179,15796224730063910774,11202459858955344795,4945147076172527479,6133396596411867786,12878161792251685651,12784341785882310323,12906884088552824438,4211803754920782422,12877675790712787498,8591472881968239294,4275388478121536315,5962399454423625239,16509758513658401054,804749272818589237,13382484242446568011,11965488842107171763,15328484993042950971,11196553657109750960,17632927012782541579,4160690236011272253,11190942064076271662,12355411936946097483,18118952900685741555,16088906547349108531,1431917875083310979,8301158459102397236,2531913061878674291,13220458413029383987,5120014135583852401,9832562477980676535,17835344257317991323,8192535372221859597,17907402222857558814,8609901581887293197,4227111706758182891,9502449194295211827,3684642905051905530,12932995223091537834,2483580692225749815,3997691298273836531,4014811200120633203,2482384383040501662,9621706696497264419,16963796150006231732,1638942938009135979,5149843545684145988,5830428262350841671,15818758524685705073,3521627268600164839,14102912392615974235,10482624947742688185,1260536100074742161,11258286008416932252,2185619594929347645,6181351]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_19 : List (List Nat) := [[w11,w45,w4,w3,w0],[w80,w8,w2,w4,w1,w0,w6],[w72,w2,w4,w3,w1,w0,w6],[w8,w2,w4,w3,w7,w1,w6],[w8,w2,w4,w3,w13,w1,w0],[w8,w2,w4,w3,w13,w0],[w11,w8,w2,w4,w3,w1,w0],[w11,w8,w2,w4,w3,w0],[w2,w4,w151,w3,w1,w0],[w8,w2,w4,w3,w1,w67,w0],[w8,w72,w2,w4,w3,w1,w0],[w72,w2,w4,w3,w1,w0],[w8,w2,w4,w3,w7,w1,w0],[w14,w8,w2,w4,w3,w1,w0],[w80,w8,w4,w1,w0,w6],[w52,w8,w4,w3,w1,w0,w6],[w8,w4,w3,w1,w67,w0,w6],[w85,w8,w4,w3,w1,w0,w6],[w8,w72,w4,w3,w1,w0,w6],[w8,w4,w3,w7,w1,w6],[w8,w4,w3,w13,w1,w0],[w8,w4,w3,w13,w0],[w11,w8,w4,w3,w1,w0],[w11,w8,w4,w3,w0],[w8,w4,w151,w3,w1,w0],[w152,w8,w4,w3,w1,w0],[w52,w8,w4,w3,w1,w0],[w8,w4,w3,w1,w67,w0],[w85,w8,w4,w3,w1,w0],[w8,w72,w4,w3,w1,w0],[w8,w4,w3,w7,w1,w0],[w14,w8,w4,w3,w1,w0],[w35,w2,w4,w7,w1,w6],[w2,w4,w3,w1,w42,w0,w6],[w11,w2,w4,w3,w7,w0],[w2,w4,w3,w7,w1,w42,w6],[w2,w4,w3,w7,w1,w50,w6],[w89,w2,w4,w7,w1,w6],[w11,w2,w4,w3,w7,w6],[w11,w2,w4,w3,w7],[w2,w108,w4,w3,w1,w0,w6],[w2,w34,w3,w1,w0,w6],[w14,w2,w4,w3,w13,w0],[w2,w4,w3,w1,w76,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_19 : LevelN true s15_T 6 s15_d_6_19 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 971 [8147326576614071780,15818794619633439455,3411210602939130293,11186242045068520945,15253434615442830203,2894662538352012793,11253231822499441467,5954567909183025631,6247509092398734869,14953041049418850590,4192278484380892665,16105631721499361809,17450093234098213267,2161374561971460157,16081936315144396699,16945143237229618800,5277639566503080159,8592886803781115735,17803262720894639700,13047967239260690989,1246137069875188051,2480141283087814987,12877676083261291339,9417786077331424642,7726939107820222549,12733000717505574229,13065983424520958387,4055411967667909299,8205324886530485051,12950153105086696190,4463446828392328066,3313437526142466168,8193899158270867211,13300219836379154203,17416518829327103869,16116480858409376805,16088990782899220627,6615432245943170226,8205372820016354748,12889100458510458364,1008452908902596085,17776516679166532439,17983963411899218237,16100748951029786941,8188634320572849330,6151553519800540958,17882593638983005675,16134495295053433149,9766022648461467539,10655268717845172967,2187006228565736944,8207069381895614737,2211596771282773278,9502453068018787295,13516392504523851640,2284133637626396350,5954848730333308734,13348104926687914782,11808287663266717457,8205886441602250615,16216386897420870942,9961383006852701777,1233743166965985627,6605473908239372715,3137743587371209131,1536178538766316216,17920152402467558065,3124111325209363245,6137019750903679873,13092723598830969311,18132582108191534584,16981453483064412733,5670366092936817643,13742385579945045492,12876275238059485982,17704407884118711234,17920588251138873917,3164670958278273597,13591853908425528619,13093176542592807605,13809126465917955576,12370014554555592942,13570896756255431553,1367056750258303711,18132582277312590127,16279437292351126077,6824456843528995155,17432047367307914014,9817275353605933885,16990460670633146487,6151555837526728561,3596013503735994807,2440763338538204597,4692710838524390220,5919176035050698051,8087887705761792549,10313864726744224992,6042477336949815229,12689804493186084340,3996719935853033917,12913915405144087331,16362479818316135927,17677847065005348209,278995759418173501,3725566727729512735,3458938533027128629,1957730907813057503,12961132394730206538,1554831767733775141,230831330386031583,1374463275335633665,4463930489642071007,2168118041304617819,6004832343603147571,6139868785306743775,11967154013263240693,3835012855683479003,9141]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_20 : List (List Nat) := [[w11,w2,w4,w3,w13,w0],[w2,w4,w3,w13,w1,w76,w0],[w2,w4,w3,w1,w76,w0],[w2,w4,w3,w13,w1,w258,w0],[w2,w4,w3,w1,w258,w0],[w2,w4,w3,w13,w76,w0,w6],[w52,w2,w4,w3,w13,w0,w6],[w89,w2,w4,w13,w0,w6],[w2,w4,w3,w13,w76,w0],[w52,w2,w4,w3,w13,w0],[w2,w4,w3,w13,w258,w0],[w342,w2,w4,w3,w13,w0],[w2,w96,w4,w3,w1,w0,w6],[w2,w110,w3,w1,w0,w6],[w2,w110,w3,w1,w0],[w11,w2,w96,w4,w3,w0,w6],[w11,w2,w110,w3,w0,w6],[w11,w2,w4,w20,w0,w6],[w11,w2,w110,w3,w0],[w11,w2,w511,w3,w0],[w11,w2,w4,w20,w0],[w512,w2,w4,w3,w1,w0],[w2,w513,w4,w3,w1,w0],[w514,w2,w4,w3,w1,w0],[w2,w4,w515,w3,w1,w0],[w35,w2,w4,w1,w38,w0],[w35,w2,w344,w3,w1,w0],[w35,w2,w4,w20,w1,w0],[w2,w4,w3,w345,w1,w0],[w4,w3,w345,w1,w0],[w2,w4,w3,w516,w1,w0],[w35,w2,w4,w3,w7,w1,w50],[w35,w2,w4,w7,w1,w38],[w35,w2,w34,w3,w1,w0],[w2,w4,w3,w1,w42,w50,w0],[w2,w4,w3,w1,w42,w38,w0],[w19,w2,w4,w3,w1,w42,w0],[w517,w2,w4,w3,w1,w0],[w518,w2,w4,w3,w1,w0],[w2,w4,w174,w3,w7,w1,w0],[w63,w2,w4,w3,w1,w50,w0],[w149,w2,w4,w3,w7,w1,w0],[w163,w2,w4,w3,w7,w1,w0],[w149,w2,w4,w3,w1,w50,w0],[w149,w2,w4,w3,w1,w0],[w163,w2,w4,w3,w1,w0],[w148,w2,w4,w3,w1,w0],[w519,w2,w4,w3,w1,w0],[w2,w4,w250,w3,w7,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_20 : LevelN true s15_T 6 s15_d_6_20 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 987 [12961099228471049715,5995302920800902682,17621246086134846286,2378183285447537074,6134524282622124835,3834035990321392421,2173949079899036459,5407463105368894395,12949321529992913594,5409479731435213298,3115106319062841009,1246112476119640891,2381085566668874938,18411805563049341525,17920912610400125245,2157707136254429213,8926484039907384427,1979066073520929583,13508467339852476855,12959601744255776631,2238847273325212630,15263177541665532689,7725181580378837491,7725557593539260828,8893269420751410446,18066950568260889467,1255121874403969853,16098984730889499059,3941128059013742003,4747193205854130449,2584832244952210219,4876036874080828913,13016492614619185473,5404602209811029818,12961099225240769331,16437617351419044138,2440984121359478785,16090022202802508574,17677809080390863283,17380256488465096626,10655306991945886525,3901207145498271507,16361879885279068419,17614831799467499380,4463941867493869885,3978705084311679842,17510006228726595107,2323333014595088957,12961131031540286622,16446622051283852814,2176893051051638793,4256248506121661243,3110689591140229707,12731925408001536999,4267006403714004148,809288160163820347,9273114403030109047,2196702045501082411,5407498288930433851,12733777773048056695,13230219401972365168,8301176082702759609,332100109399194039,11186433651307989835,4188518560029950435,11881467175987557027,12963377722978677667,804749321256743606,3115148900008884811,13092723560230126120,3128595459052256950,8265146226109262827,7743686785259760414,6301503870473014027,13669682380590136755,4481683135187431497,5405081153859432753,4463828835543265972,3144553451300434742,4263549006020588468,1419673628533467947,5430016424502604720,5425442524853123931,12948820569329707787,6596607471596022579,4254498994961118047,12948042757579863216,3029518518000236018,16140087061280730615,3119634769001513395,11725326393151273771,3116685231076870955,12876835564470348619,13020386668676494258,795790279737390256,1987263851719146163,3169720134456253259,3137666484550699819,10028191065311947579,17921426818366143275,4263549006172091965,1918827333440719691,1966695673279220384,4467519952353708907,43]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_21 : List (List Nat) := [[w2,w21,w4,w3,w7,w1,w0],[w21,w4,w3,w7,w1,w0],[w19,w14,w2,w4,w3,w7],[w2,w21,w4,w3,w7,w0],[w21,w4,w3,w7,w0],[w2,w34,w3,w7,w1,w0],[w2,w4,w20,w7,w1,w0],[w2,w4,w20,w7,w1],[w90,w2,w4,w3,w1,w0],[w90,w2,w4,w3,w7,w1],[w90,w2,w4,w3,w1],[w165,w2,w4,w3,w7,w0],[w90,w2,w4,w3,w7,w0],[w90,w2,w4,w3,w0],[w19,w14,w21,w4,w3,w1],[w246,w2,w4,w3,w1,w0],[w346,w2,w4,w3,w1,w0],[w14,w2,w21,w4,w3,w0],[w21,w4,w327,w3,w1,w0],[w246,w21,w4,w3,w1,w0],[w21,w4,w3,w155,w1,w0],[w346,w21,w4,w3,w1,w0],[w63,w21,w4,w3,w1,w0],[w14,w21,w4,w3,w1,w0],[w14,w21,w4,w3,w0],[w19,w2,w34,w3,w1,w0],[w19,w2,w4,w20,w1,w0],[w19,w90,w2,w4,w3,w1],[w19,w2,w4,w20,w1],[w14,w90,w2,w4,w3,w0],[w19,w14,w2,w34,w3,w0],[w19,w14,w2,w4,w20,w0],[w2,w34,w20,w1,w0],[w2,w34,w259,w1,w0],[w2,w34,w328,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_21 : LevelN true s15_T 6 s15_d_6_21 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 892 [13167879963328332468,12879666306335646643,6190037259716874486,2736849322139534679,17522982049729994565,8205933468796980285,2536060316599151390,2193782246364107483,1289555444271222635,6282048583316595057,16155612675640898527,2180325931794705972,8206441306197798466,3326440629166109666,2531554184166125572,809315578786602798,7936800657497524992,5765205671407796772,5918383249300792069,16154944173657699106,2441828416436379186,16285019551612396574,8454623418306479159,12994325436555964961,2482454332437928781,8588383201412267508,2185168585503363619,5963855827152471824,14114127596824163412,4257402565818668099,12948892065841520939,1106497010161505206,12732722148670117041,7726834918355940532,9131249947821954363,6289067153238101575,12759026571719881502,13191351939312651762,1004631656711813298,17705641019524322668,1248982211759686701,1271191508193317163,17824098522168997745,8266175776906778173,10021326475035428535,5094774830979105503,4749023316317796181,12877809537388337940,7735929903545795654,5493812398517302491,8594095410140942660,4690310837657359445,6151833387787372308,16074609575527726580,8595616728305715395,2184781410655223285,14114071525654075153,4765392328336612932,4765392315185378370,2175766515620765511,3617199955617522215,17606029036534854174,3833976177955253309,14114074538255987493,882127313534207043,7935342749616856642,156152499678749733,4983006676259910177,1928630398323925812,162730131537542644,17616889730589463074,3612522565761014845,4747460586990985074,3611326021372149790,4747460602851373538,16293462572047466526,2179812881554611761,4765998853436780619,4919707]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_22 : List (List Nat) := [[w2,w34,w3,w33,w1,w0],[w222,w2,w3,w1,w0],[w123,w2,w34,w3,w1,w0],[w2,w260,w20,w1,w0],[w2,w260,w259,w1,w0],[w2,w4,w20,w190,w1,w0],[w2,w4,w20,w33,w1,w0],[w2,w20,w33,w1,w0],[w223,w2,w20,w1,w0],[w89,w2,w4,w20,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_22 : LevelN true s15_T 6 s15_d_6_22 := levelStep_fast (nl := 848) (nx := s15_x_5) (decHints s15_P 284 [4464275884635108528,5405642128702496972,208060517866713568,6774326454367399970,207074382132937187,4953313206151093764,337771076744033025,3459296806933102608,16365556724311924736,4495124721228332577,4747390362956227042,4450646261342880580,1959545449416235779,5311848100082648308,16087337469454560004,12730319362165968579,3310175626368921610,3461499521884881651,17415908711873658355,13313168037260819517,216176286812351996,2176386369284940767,1953785928040371167,3954216561643017183,6200888041274226656,135985412085833645,3965896317585962046,129776891703]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := ((((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ (s15_d_6_3 ++ s15_d_6_4))) ++ ((s15_d_6_5 ++ (s15_d_6_6 ++ s15_d_6_7)) ++ (s15_d_6_8 ++ (s15_d_6_9 ++ s15_d_6_10)))) ++ (((s15_d_6_11 ++ (s15_d_6_12 ++ s15_d_6_13)) ++ (s15_d_6_14 ++ (s15_d_6_15 ++ s15_d_6_16))) ++ ((s15_d_6_17 ++ (s15_d_6_18 ++ s15_d_6_19)) ++ (s15_d_6_20 ++ (s15_d_6_21 ++ s15_d_6_22)))))
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_0 s15_l_6_1) (LevelN_append s15_l_6_2 (LevelN_append s15_l_6_3 s15_l_6_4))) (LevelN_append (LevelN_append s15_l_6_5 (LevelN_append s15_l_6_6 s15_l_6_7)) (LevelN_append s15_l_6_8 (LevelN_append s15_l_6_9 s15_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_11 (LevelN_append s15_l_6_12 s15_l_6_13)) (LevelN_append s15_l_6_14 (LevelN_append s15_l_6_15 s15_l_6_16))) (LevelN_append (LevelN_append s15_l_6_17 (LevelN_append s15_l_6_18 s15_l_6_19)) (LevelN_append s15_l_6_20 (LevelN_append s15_l_6_21 s15_l_6_22)))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 1031 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := [[w4,w15,w3,w1,w9,w0],[w2,w15,w3,w5,w1,w0],[w2,w15,w3,w1,w0,w16],[w2,w4,w15,w3,w27,w1,w0],[w2,w4,w3,w27,w1,w0],[w54,w2,w4,w3,w1,w0],[w2,w4,w95,w3,w1,w0],[w2,w4,w15,w3,w1,w347,w0],[w2,w4,w3,w1,w347,w0],[w520,w2,w4,w3,w1,w0],[w127,w2,w4,w15,w3,w1,w0],[w127,w2,w4,w3,w1,w0],[w2,w4,w69,w3,w1,w0],[w2,w4,w15,w3,w1,w0,w348],[w2,w4,w3,w1,w0,w348],[w323,w2,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 961 [10418110209783828027,702826043147894795,689810641301482384,52143995543882132,4901076566491533200,13285490609947165696,12971493102788215011,13131257194639560928,10073598921158310804,15679516000595450041,10181296956981698808,12939769652718371769,17633729214403961332,13319555304452393891,7257176473867365258,3408033007384442443,13334608285549949438,10941453242535083418,17857820459441683857,17963684606757878181,1670722422321007489,10465095853966052249,15758898507719592763,4587790603252314386,5697479036386796528,9915003773037633712,11135577691179751755,13454946685743708459,10570248832141265656,17490123227292862872,15461624067512912336,5446181583619394968,13266348418845742639,17545772967849302913,4580709144930167733,11597531736294770673,10644774430688410719,13333763874517727499,2997582715455519123,17967490703295379753,17931056842287962893,1985394304519498208,2241527868616995256,12325782293242908159,11041578035866481385,13347421035910457611,10961636831855721360,14527092442003380766,5097143352610363807,7762934563465574068,13375625580862064308,10633765718655453588,9419608060819939870,5304871884133255380,1004659010445488351,5270388198570103836,10417392057756879177,16078741420867464736,16085747323067314880,12835923102976058560,4260601214513842979,16330652799661188018,3325320550182691411,2171554354821674217,9409226063128437219,8939065898125765515,3141625317208687593,196235469109433017,17491523056088400896,6607712126961879953,10570768200570221867,13342919645365029163,5445015316084679156,10046198621407056655,12891913149039217579,9292026692127755155,11028070536324364265,3357204267858368827,11072696287853083034,9204104853964007721,9195113564136514039,1842733013470474520,13337394461337688460,10472310124040656786,16807800700678539457,6395926396127508852,8436056947975886617,17502524879812093214,6030853324530855181,13059120283805332747,2690238138888293203,10585040863432996133,3337703416956622745,1987391]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := [[w111,w2,w4,w15,w3,w1,w0],[w111,w2,w4,w3,w1,w0],[w2,w4,w15,w3,w1,w18,w0],[w30,w2,w4,w15,w3,w1,w0],[w2,w4,w15,w3,w1,w0,w6],[w35,w2,w4,w15,w3,w1,w0],[w2,w4,w15,w3,w7,w1,w0],[w2,w4,w15,w3,w1,w0,w51],[w19,w2,w4,w15,w3,w1,w0],[w14,w2,w4,w15,w3,w1,w0],[w4,w3,w10,w1,w9,w0],[w2,w4,w10,w5,w1,w0],[w2,w10,w5,w1,w0],[w2,w4,w3,w10,w27,w1,w0],[w88,w2,w4,w3,w1,w0],[w2,w4,w3,w10,w1,w44,w0],[w24,w2,w4,w3,w10,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1129 [3137748425317200273,11066107250945049272,10572529509407701323,4560757849283205419,11597535947887130820,13484536751417637515,2246050163168549503,17634173720177246100,17407742193962633635,11217212865785678144,7235112632223243025,10446856384937212740,1953331519706893056,3108207378648277578,13007674144341316852,3146673916273985610,13020104107240898399,17489363201171042484,860498383600194449,6849600683887716456,7714087520903539381,9550647701766547130,17931845417789086388,17378048542903090257,12817617251146980621,13455085189314375952,4445298756322796785,6166924950404143795,12328631105012625707,1446847289920400369,12732717052095662383,11172036130962404538,11059168514927671193,7387742384349817617,15127849226521773558,6168712353293644218,289467324570278043,881381647036660480,17600278870635588411,646795271145729250,6859771953675971595,8005415215838786044,12920663691025768336,1105774014111330854,1007320513559871319,4692609163484782388,12987048734455238980,50677594850280515,5855282291439261683,2252558653377300757,1419779453825549451,12758895328692125483,11030746050619070800,3315779915958721208,12744944997353074500,12617116790630279993,4257099449569202524,12732875091059882820,11043461979903895840,14142584329112365896,10804667687947486272,4876006403433624560,16470523628364608546,9476475830567647249,3694138890022358827,16408178440747201348,17546932912757376128,9455452795918917389,3147750024224983610,3779913229725856440,15967684868247339828,13359430858834680490,10788755081018292469,9803172055846598667,12384216658172811946,12384224698351589007,10644639503416526735,1735495932537321483,17764714494608651867,18212443625120014365,2160822703161518662,14739380841066842224,13799237997097094344,10016532925039290621,135072933180341951,16072486229236588031,16096179471892935441,9601488535739234065,14437276750304549016,16815221850082154636,13270844453957501362,2157985410274241410,4294897493003171793,834214021207461256,6365987937450469512,9910603743516237304,10991467589369577353,16738635963610478984,17784535676012862963,5063898194969047581,12912786854523913140,11045839586322330800,2675665165569702474,4805947880064434724,11072963290647110111,10316527642509582815,1953335474080363196,10516666748592751802,7611679268962670720,13454098904290387561,15759384362416910522,12834685794867919261,3009482354338482]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := [[w2,w4,w3,w10,w1,w0,w16],[w39,w2,w4,w3,w10,w1,w0],[w2,w4,w10,w1,w0,w6],[w2,w4,w3,w77,w1,w0],[w2,w4,w3,w10,w1,w136,w0],[w2,w4,w3,w1,w136,w0],[w74,w2,w4,w3,w1,w0],[w140,w2,w4,w3,w10,w1,w0],[w140,w2,w4,w3,w1,w0],[w2,w4,w3,w200,w1,w0],[w2,w4,w3,w10,w1,w0,w124],[w2,w4,w3,w1,w0,w124],[w117,w2,w4,w3,w1,w0],[w80,w2,w4,w3,w10,w1,w0],[w80,w2,w4,w3,w1,w0],[w2,w4,w3,w10,w7,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelN true s15_T 7 s15_d_7_2 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 963 [13247548750486429099,826318136862784371,15325954800075385675,8824690747201002173,12685551494112119031,3122548527633749370,3115252098796607735,17446366315797756715,5409581301368531739,10939037523419729707,13452673582000150169,5407498291085277434,12322054316593084793,9991829005891491227,14445503322745003964,3593797991531297675,12691670973042072449,8195064171045436081,3593734178373073039,9767454956186206643,13291173374590251448,14949607677009129907,17410765569263652091,13306070072277248553,1117100413154797699,12993480810530605957,1007717661434584566,16734121138768624517,9622093173601017333,5094940030540046213,17896086971743110047,9825610392640456923,14160480711499734856,9544334841998748554,9548900333705397380,2356194079066878720,9476192512956828450,4261009026190368291,12835824134826140322,2683628760761838112,9245470993798909730,16297967271698629087,4049266459609804418,3136801415210644921,2159576640572247927,16725111736096032944,12876692021551687745,4662836532734457264,5959876067735406660,3351443569859747771,12401649726410471476,13453860347236101211,12432273750945467061,9981024506941303579,855273746394032187,9275379065575185912,13046355420421785611,4288474304489167803,2659530563458402472,11202593282396387368,17003440708415304680,9766156498602473608,6133483470040760184,17590488278706145159,9331889987599168628,9495061559034522414,12890760189333731089,8279155947134997840,2676578492000105445,6030853392324437333,816648314517412442,2676639721694934437,9432119290095803893,5900030582097674632,10918729185666131998,4806897421004647259,9635499188168236532,13296925365786051039,8685324407624874113,17489256222686915447,17488541266056272800,9822878257105779636,3136625781081910046,13270849722387499455,12347651212907492289,5726357170163513243,3693877171743833225,14103675203010868147,13766438974224774064,17349538104565366715,2157710500586764636,13218551971399720885,13288873179122474239,3138817485874099954,2581368488574275435,5150347045796987359,292676]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := [[w2,w4,w3,w10,w1,w0,w51],[w19,w2,w4,w3,w10,w1,w0],[w14,w2,w4,w3,w10,w1,w0],[w17,w4,w3,w1,w9,w0],[w12,w4,w3,w1,w9,w0],[w2,w4,w3,w5,w1,w9,w0],[w2,w3,w5,w1,w9,w0],[w31,w2,w3,w1,w9,w0],[w191,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w9,w0,w16],[w39,w2,w4,w3,w1,w9,w0],[w253,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w9,w0,w6],[w35,w2,w4,w3,w1,w9,w0],[w2,w4,w3,w7,w1,w9,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelN true s15_T 7 s15_d_7_3 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1121 [10323292937503650884,10866910468941008697,4765998396094065556,4805947880064447831,13203224927936733663,12212277003620420082,8463905213635910263,14696058412110759816,3611306513369880311,8552941211828057924,13011941951334020949,16083671317910789626,2157985256070988897,4918146591711445590,3836843060033241923,17596764556310175491,11187544159756927948,3667058077301250901,216206069171807156,4259901542821650944,17704413069395751438,17920585652482311709,7202021862034609693,16120104883124051444,16497446659558653025,8205377162785912943,12989991806796798448,13500567882218882491,10055258443670570123,2160514938407792735,12248584211758036055,628328663363592020,12912822017363544269,12951441845180035763,10408346281360527506,49551819521130648,17345365406481648432,720745089578616605,153191046127946240,8205282209282786822,11468449374202219007,1177724220396665245,10053023398583126144,4072248622086259167,11094820592598363187,10305091930245070848,3690957126718065290,17906839016473768704,16120667827930634269,3472512935854115969,689219176357738227,52072920361505536,11027512534122926224,13356540759282532352,12105852441921623797,691645835110117424,72059320064150639,153750894591097744,12829359024946216970,361011307118934819,4133056073386528773,8205287335050953257,4115710136258461851,147127485671276553,683856581540906962,4286648008634858505,16139199647010470699,3096980842613873,7885536245367149023,8727404435379628896,16111942058667794329,386062580573022865,5775072201720536560,13486938636827566117,10511261716006051627,10511125209837787646,10304404241726317058,18139286241521768437,11344444363300198173,385533700339359840,3678037612376044472,12872169683758292467,3698391025503976227,2486981390780893368,16082357776327150468,2930447733600849793,3617296541811966750,3719707157725991410,13563441281634154552,2157683676362255163,7161636686117592874,4193949635537926571,11743197644471876154,11664140644599243507,3641756198092354358,3866936188050813490,3625990318041543509,12876833378418176597,11518551953237603003,789144999361654685,9189023874348626467,3727778981668422450,9478440608187725366,16112528435944872760,12987047893538135969,4759218917983140675,10416891582999830002,2464458007451279872,13991261493022368307,167366707087621677]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := [[w2,w4,w3,w7,w9,w0],[w19,w2,w4,w3,w1,w9,w0],[w14,w2,w4,w3,w9,w0],[w2,w4,w3,w1,w40,w9,w0],[w2,w4,w3,w1,w40,w0],[w2,w4,w3,w1,w0,w521],[w120,w2,w4,w3,w1,w9,w0],[w120,w2,w4,w3,w1,w0],[w255,w2,w4,w3,w1,w0],[w2,w4,w330,w3,w1,w0],[w127,w17,w2,w4,w3,w1,w0],[w2,w4,w3,w159,w1,w0],[w140,w17,w2,w4,w3,w1,w0],[w63,w17,w2,w4,w3,w1,w0],[w63,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w0,w522]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelN true s15_T 7 s15_d_7_4 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 983 [8426450410383995076,15797305539525095620,884783462412890591,5196573802011407579,12732503238881673695,17571647793720730125,11664098125290517285,16134741590482230773,3292732607646528945,5219477832297954037,3672742159633855412,3747593860123848898,153126490135994948,13484378919644901923,4300413945392079442,16430328543121224418,7430362021904008242,16299122994842698496,2469155680307781169,5061970405648712626,40690978108687426,2536408619784601634,15790248268014488795,2471054399423312354,4909560489232829506,15798849266472770363,13183586278987904012,16071939841282612720,2962798667149605809,3684570873413623552,17994764194798050810,11185430606263481098,2718831812057997791,16311548441952164667,2170735226588905041,2170770969840001509,6783867077572305381,12990755513227492133,16407220594271097779,153336014453226224,18131285676184978484,3612731335208310557,4477896473495675443,6030854216418153397,6149483118883837195,888681526000428378,6062482021693866530,5774178842369711166,2474009899024195152,2157261652756681253,16082963539185230348,6791642516847206849,135670951661421026,11045519961458074142,10706345232756390804,5446255220878494020,4941655281841127903,4331886992251655353,17598819093312681124,11893430352948251677,835732512156213163,3141709527859347520,13011432106729614267,10706229779747842882,5208490715406252212,4916666645571208328,2157708317076784200,12432962711990545500,16464067271757938868,4937260528314266033,12151902848000164936,4487068782537163704,9819134396768467592,12982527850551423672,4806514566636652610,13000638386146068552,9884094505643324738,7201788913805437835,3116001333774300203,14429299313814844644,5704860189856936624,13601398140458546611,15914628128749368562,4912093160164995556,17704411183065089599,945181700757908509,13093846048680733579,11208187310572324537,6031800830171460715,5900860202533862226,16509705098882255662,6031697887445210530,33338940532027]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := [[w349,w17,w2,w4,w3,w1,w0],[w349,w2,w4,w3,w1,w0],[w2,w104,w4,w3,w1,w0],[w17,w2,w4,w3,w5,w1,w0],[w17,w2,w3,w5,w1,w0],[w31,w17,w2,w3,w1,w0],[w24,w17,w2,w4,w3,w1,w0],[w17,w2,w4,w3,w1,w0,w16],[w39,w17,w2,w4,w3,w1,w0],[w30,w17,w2,w4,w3,w1,w0],[w17,w2,w4,w3,w1,w0,w6],[w35,w17,w2,w4,w3,w1,w0],[w17,w2,w4,w3,w7,w1,w0],[w17,w2,w4,w3,w7,w0],[w19,w17,w2,w4,w3,w1,w0],[w14,w17,w2,w4,w3,w0],[w12,w4,w3,w1,w0,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelN true s15_T 7 s15_d_7_5 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1073 [6598848635854701611,16432582499140077867,4806541654980998161,15876673807666439253,6507900838580281167,1446875185689548119,2168220567522800756,4271635059156341060,4903017009891226692,12732208710138778079,5175163106572388928,4916596270576216606,18001414982762372876,17992413435095277345,16112505393717951773,13308141179279310033,5443493081779056816,16076667185849683487,5424131355082601921,2159920655967236788,13310542118446371308,10416987238602880437,14389906500090657944,693222152611896831,13504925753459678704,16275933316366000607,14751745652115250674,13450783880494456314,6781850069657176936,8989116547117647563,9857403892801517451,9477882077350770860,12433510037623191691,8911687457974496387,16108845867634490163,4314975640292817377,11512802334516048763,11155363233781275403,10063293435172655248,2158835666005023660,11155943686459731213,6599384279703722136,16275863559333230600,863636619996986125,4254653374470372155,9705400286833819712,307382915337055129,1471438232219594932,12734817627519750804,5457037884303016006,7708357901280129807,16140371042912821077,2242216836136780017,12948609449565603796,11221206362645929458,3395142433623248571,17428767070496223711,5184170003375529461,4921101867555703705,18211214574797656753,10858784226406243832,12370087130745057289,2157383211357419926,4889743419258830061,13441621164639369900,2984542104623264819,5094804982724999298,9544371745021183050,3777178350360146562,13524796402637187939,15122900060377613553,6145990584250004156,10001303722626667819,17488518263028822915,12465152320153308957,10439871267141509599,16985532203452527071,3312309577332553648,12839813055086816016,5704824362553761574,3115209698712437883,14679970413433928491,12370089895932339898,9922936003106642854,13239378645212644227,7728215286630854141,4270451239151907892,6076599738025882964,4270456636700865604,10932402640119604292,13288790353644028639,7744919684833307527,8511227444344398372,8388877256980982540,12949070158361769067,4666868601224647750,5188955853369619468,8924812523853253691,17537262956619948511,1006839150298258973,3895037472913713974,17329811145824627675,4919622803432079405,5094613194450355525,4270605545518086924,7744935079535573307,4847759969091339960,4764321688365319275,12834768722013437378,2612725656349000259,6045012555244552676,14852295297572987988,15782004934358998512,12819247977240473075,16244788299241274290,16117915972859813460,14924546]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_6 : List (List Nat) := [[w2,w4,w3,w5,w1,w0,w36],[w2,w3,w5,w1,w0,w36],[w31,w2,w3,w1,w0,w36],[w2,w4,w3,w1,w44,w0,w36],[w24,w2,w4,w3,w1,w0,w36],[w332,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w18,w0,w36],[w30,w2,w4,w3,w1,w0,w36],[w523,w2,w4,w3,w1,w0],[w2,w4,w3,w7,w1,w0,w36],[w14,w2,w4,w3,w1,w0,w36],[w2,w4,w3,w128,w1,w0,w36],[w2,w4,w3,w128,w1,w0],[w254,w2,w4,w3,w1,w0,w36],[w254,w2,w4,w3,w1,w0],[w12,w2,w4,w81,w3,w1,w0],[w2,w4,w81,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelN true s15_T 7 s15_d_7_6 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1108 [3115131101634463928,1767682200717498649,801109681888821983,3310445553681240241,1232316685245979104,1237914028628474394,1492193774985942353,9912440583252742879,9851777604199681224,1231519506930043019,8178845299877535608,16102516739839979944,3312136801571697938,3312223190648952705,8156477618941663121,10489331106906146871,10993586552429056401,13912069059089357720,12110645694419204120,76844529133740401,17384339400997190041,797335134529503277,11073051225621496961,3247903559442834468,3110645496551920677,9300742338705376315,5832493506791559577,16076638533574481173,1202754744356510978,1421335525074843158,17370842625593674769,2387454457112764717,11028070519140299025,13356435789208719743,10455634497848300949,5884932264787546513,8667251924238946581,10913368548143456116,5208601429536858004,4996502050918005319,2604580477950156660,2462898603764169608,7743191377110962911,9472008403685617143,9550646579719550855,13296920947054847860,17831733428920022899,3615818021646442797,12122374861661611815,10054154398382262456,12328728738112309432,8207114912012769969,15842303647334233431,95017121080890708,6292996903127187797,3337848219362477381,2512749741713110354,9531062529527223364,4995974406615680343,6144973900298387829,12876835124805784133,1808016808813322931,6292969557079707929,6144569214854970197,14822389209121243332,883844913277123392,11614206276436604244,17735983521273556465,4751629619402207789,9380425979019990708,7742892219188603815,13059120358866908503,10643206260265497155,4988646249982298433,12695072602759381189,2618127758921125911,2572156005037303077,2459856141390316043,2730320621546978858,3461863896528471086,3594490450995453952,13315221125934752597,13453853773026030770,3311756660428227317,15182678034528049570,17488235541908796855,17914083171790205485,6033614337331675693,5853440132301558709,6599384632037585849,13094525272296284639,14542736675836262596,16297951703197324472,5450973080494610633,13423844202424316639,16089995541406232053,4292133902110536498,12762127858818268207,1463308532264442]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_7 : List (List Nat) := [[w111,w12,w2,w4,w3,w1,w0],[w12,w2,w4,w3,w48,w1,w0],[w2,w4,w3,w48,w1,w0],[w80,w12,w2,w4,w3,w1,w0],[w63,w12,w2,w4,w3,w1,w0],[w12,w2,w4,w3,w1,w99,w0],[w2,w4,w3,w1,w99,w0],[w255,w12,w2,w4,w3,w1,w0],[w12,w26,w2,w4,w3,w1,w0],[w26,w2,w4,w3,w1,w0],[w12,w2,w4,w3,w5,w1,w0],[w12,w2,w3,w5,w1,w0],[w31,w12,w2,w3,w1,w0],[w12,w2,w4,w3,w1,w44,w0],[w24,w12,w2,w4,w3,w1,w0],[w12,w2,w4,w3,w1,w0,w16],[w39,w12,w2,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_7 : LevelN true s15_T 7 s15_d_7_7 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1144 [3137748567915039641,12878343960882594488,12878239641184715764,12878247212835648184,8771241554138471858,3115508742053607607,7146641663745040267,14351612434210545547,12954800813040694195,16108112725670333384,10059954011374139698,4939212509510576939,8686186631164935099,13283212862006266824,9899439246192920755,3665678895727283132,12954670417799148490,10019131496485466296,8195057887357973215,9346034077830527671,3312264745090998043,12865413865589935075,13306068973243346417,12142341072887229939,4807789110584121207,6569444723697159092,12876855848637870776,9767659667907654331,3110619866696366263,3137752384706659039,3124106345503765176,3311319502755146587,10035387890939376708,6596536790018632491,3311003040829342907,2469172022370089827,2158436657573678004,4916597864034682022,12998564955910259899,4952697950791505051,4819518196137833627,216223644108596146,147248936640504320,3328901344214049326,2460006507155943906,9524537345940142885,5227716309845760841,12989573764122599307,13308984303179444425,4950632417105953842,4925683742359700148,4592442563415100338,7722402031078340537,4950632417108804063,4268211085593262907,13637708404284993017,3448696651909901195,12982676741687063217,16137573934842231627,11212761396909158482,13785479036647883700,3831983525452432470,13348444093054997215,3312033943518946992,12973986647799134980,15874560022376002115,5503926356758187460,3312322436418880732,13281924077671604069,5971609593583716023,5096871086573616058,17851515617497862879,5715876530886534445,795882664395404395,5443675669428642527,13272916933066934847,7362165191005646321,5416426472757535455,1063376616587917839,13225815057132498416,4263567220589491637,14701752435452365867,10126494158098602265,8614337350513943263,1241979944894292703,9761441509336106171,13489089285188352186,8515733550144455624,7124578259713942239,12922003807325358954,8207939161282502456,9852970246745918664,14738486677234442123,4359740382980311179,7124545335632618207,18402517207095917709,8585881729642727213,8277465787727573727,11008399175147260821,14523145355111536841,14245950749671526808,451168160120683139,2204603139425693787,8133388155611482503,4360548876358882751,8587785143184226328,7690659473312648001,10749516188686099012,16078486344320283691,4966143941807130994,14079060890163065915,13199479072284251288,12697040107397815193,12694243491710716683,4304082003352009651,13373645626340295739,3311477993584047449,7690659472246262754,11902440676215929707,1854281856027799449,13525598964751195929,12974617299662869851,11192253216856635232,6448493823155606933,6465780874359421781,13501355036975321429,4268017768509822037,12759044140175700921,5312166289294965522,17450869779342924052,43744872029162257,16093993543663065531,1766730569058]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_8 : List (List Nat) := [[w12,w2,w4,w3,w1,w18,w0],[w30,w12,w2,w4,w3,w1,w0],[w12,w2,w4,w3,w1,w0,w6],[w35,w12,w2,w4,w3,w1,w0],[w12,w2,w4,w3,w7,w1,w0],[w12,w2,w4,w3,w1,w0,w51],[w19,w12,w2,w4,w3,w1,w0],[w14,w12,w2,w4,w3,w1,w0],[w2,w4,w3,w5,w27,w1,w0],[w29,w2,w4,w3,w1,w0],[w2,w3,w5,w1,w44,w0],[w24,w2,w3,w5,w1,w0],[w2,w3,w5,w1,w0,w16],[w39,w2,w3,w5,w1,w0],[w2,w4,w5,w1,w18,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_8 : LevelN true s15_T 7 s15_d_7_8 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1123 [4945429280042169927,3153977640393503266,9430293812220472820,4878602673085144896,5221967945772807227,4340562041544008415,9564317708668762441,13491464156620347832,4265668627605993139,12951141641793514427,11207283108267351955,13527241780918459221,13505075628202995185,8613368680735814194,5208479199470861243,11203451058465913787,10255504713675609335,10070153733582849413,4346734181331744085,13506670839212466033,17706841480030016856,8455652196092311597,9960620437702065195,13228114129806914490,12350374891128313241,12283536295243523739,6402917417306764187,16070347170055223128,12941960141762835506,4261042662308628146,11179978126215525300,12876837469757300587,15792782056204021241,17673617789873676219,11061649472040683309,9980785506905153435,4919436808386738075,2468948069056861269,6148614659971462468,6165837163003204923,12988914886259463553,5860225131691846483,3463551674090018649,13526408952327615351,2685648759566980427,14029903864354026532,4268080406361031600,14502936799858581321,9533701359106126984,13056743483773310268,2460165630057116425,16088111604384527515,16093382324884096625,6586597490794198898,10996877004676621974,7257070745480498646,7185939724793735499,17883218759144224331,15448667306529344256,13275355684111006616,2748997028573416291,3311929505057680886,9698090127232436521,16081108233983070905,17768554961184395874,3311982488316361005,17767509054046234697,7149169088963508525,218480657931389795,14681785348696235832,7135391075701842655,3938729871679041594,3703651481043047135,7257048132208337830,14496509969837198155,13660225846482334512,10583297498904846836,5418404754754032830,10583260173041272429,18065638147667310351,555714391246809960,1007965050919319472,432452082442887062,7398127078997994339,7107488676849018400,17825382598159082207,16097191282373781419,1007805620357559186,1664210979322453828,3312222569173802872,8176961417923491418,8803963782477346726,7356461259995526731,1689368445112002167,808239115990333297,11814272931190033166,15329024835834717825,1593512809485476193,17380713810119052202,12355901237517601325,16069984721841119702,1008474122353507697,12349117247902388484,8169836123215733471,17633112415833646262,1080986655886797357,17789325944004463369,3313733444903308077,819655544505281126,16068949026527731712,6919338423794820514,6917729141710872582,24054679582235]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_9 : List (List Nat) := [[w2,w4,w5,w1,w0,w6],[w2,w4,w3,w25,w1,w0],[w2,w4,w3,w5,w1,w83,w0],[w2,w4,w3,w1,w83,w0],[w43,w2,w4,w3,w1,w0],[w37,w2,w4,w3,w5,w1,w0],[w37,w2,w4,w3,w1,w0],[w2,w4,w3,w23,w1,w0],[w2,w4,w3,w5,w1,w0,w32],[w2,w4,w3,w1,w0,w32],[w22,w2,w4,w3,w1,w0],[w41,w2,w4,w3,w5,w1,w0],[w41,w2,w4,w3,w1,w0],[w2,w4,w3,w5,w7,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_9 : LevelN true s15_T 7 s15_d_7_9 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 927 [5700256851620458774,16653739420735726002,1275327377291992956,13343586350623011551,1231190334758580502,17730965374336307382,7371035731287554861,819948773560116753,1157711945154818321,16096910594974069471,7184995576379828146,3387038953884354230,6968940705486891954,16607637101444753062,7353083679953958561,7409237478826305030,3312038753880860006,5425548592088002731,12889179633629815222,7408527352967208556,1969744733029054027,5432667629884154598,3325314593058905958,447653944960885307,7075966480052932134,2675752474398040931,2453093670019283746,801837142713213610,16499832177783202466,7089758995969482277,16288444470475809310,433299479446347665,13126917527336018528,17502759789029713076,7257070745479669333,13135626136331597318,13025218521870873780,14412112279343604,5430133624299808352,13142828308165950389,1360011680732111281,7410230524890189297,17765062209165288198,3310627519979735893,7953474618431821387,18281909372775691835,13035276671400008649,7444004220600740448,6968874437006027310,7548841539075465550,13135675655471083990,16109881751516788321,2189064337763539394,13142015403819841099,7257070781599211873,17418847975385421086,7380769627633142829,17827368246041490417,5828184587938946816,3311618338663512878,1612683833590543852,7450384133042073953,16091593324860223063,5968078000931099090,6031820997185059614,13088880354501743883,3311593943281765200,2158040900790736205,13975375391715911200,4192280495386649055,10512917641363284965,6995804804810658527,13021707991696540853,15128407309352835940,13142830231761236454,7356179515354538337,1102112170305631414,3311466314600791482,7553345519921314652,18282040648083917598,2118551174653926361,1686341098541572566,1268732381831586230,13528580600737246363,15195028125815430991,16275806872005631897,13236276337207673602,13887925734052066480,3709832693894394034,1990607127994379387,1995018619070501599,12779858884931815175,15195124449406249839,14042060134656696175,16079472085062563269,309741661630658,17]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_10 : List (List Nat) := [[w2,w4,w3,w5,w1,w0,w51],[w19,w2,w4,w3,w5,w1,w0],[w14,w2,w4,w3,w5,w1,w0],[w2,w3,w5,w27,w1,w0],[w29,w2,w3,w5,w1,w0],[w2,w5,w1,w18,w0],[w2,w5,w1,w0,w6],[w2,w3,w25,w5,w1,w0],[w2,w3,w5,w1,w83,w0],[w43,w2,w3,w5,w1,w0],[w37,w2,w3,w5,w1,w0],[w2,w3,w23,w5,w1,w0],[w2,w3,w5,w1,w0,w32],[w22,w2,w3,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_10 : LevelN true s15_T 7 s15_d_7_10 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 987 [5007795634813235696,3315180250552767199,3096984972821251,2162540218497564851,5837263500673550865,16070165247214093845,16347812664967234530,795761409066413556,11578949741242933009,12778500640647339889,198552099322998260,5173494082013441808,1373880493365215807,8205872989472494355,17946845706143343211,3310146484993826349,3311001193593110702,16347867645995516094,10804183884680405036,10583262720889909451,3315497246843330312,13912147220949556999,6168526451809378049,9839671172911857819,14440825159242639494,10078367022037305532,3310630477565714317,10368094601393789166,5432667485508213645,3311467282712031967,3815357251786563375,17500811327988424523,7124496114071336118,12623020152117472761,822652988591698655,7162527193523489638,16097667607694597990,9693718782052699634,14450794154957367430,7522818299970422972,10372598531277910751,1170362396137354726,12971456750047855583,918438417043172860,279164948130348208,18186344309340372149,9240805923354533949,792646317279609823,18159604070534939615,279129366286291005,16069146793934577423,8936289409934684691,11492340922038870751,7124432361644488654,4463625719569577933,1432005309665369953,13924561685674278393,2239379598233899999,2467393307236515313,3620314811843940619,2584875137125065695,1431889748878835190,2584963098190536466,80491306354359803,16302457608994193894,3421384946339333766,12026350373138673138,4494793254982344886,4464165025404552159,16097667607592036001,7350787134547455779,3737767458002302902,5425539453237982050,3737767801414418486,8026223550529404083,7679445635373729280,3703707543306059251,3474076636561159891,7521863718334095152,822652849273254879,8531562510309591910,5647741971381220966,3313724717529772035,16086409284849755655,8304060599783812115,3737850517922721840,1985349523213251769,7148313417191404511,13241495478515747686,17417358464282517364,13135675643207037213,17875595981437252407,7304677385924761101,4463549052345138675,13129790848864016081,8884199354101087732,16098150273476081587,10961185757995753795,3312244004440896607,13161389528834287143,1431931835874487904,4464868470868229630,4463602091157186084,7434589094889355060,279052413072001895,16275728654260961520,17834661122372211064,17825553419901293629,17430925146766884925,17633363868312300077,8583147815262679869,1748486783682705169,7502549769478436627,822652849273586655,17754935646675995494,16600582645598303293,9358411814718615026,3343660463524135419,16573877685020591071,31832458916019702]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_11 : List (List Nat) := [[w41,w2,w3,w5,w1,w0],[w2,w3,w5,w7,w1,w0],[w2,w3,w5,w1,w0,w51],[w19,w2,w3,w5,w1,w0],[w14,w2,w3,w5,w1,w0],[w31,w2,w3,w7,w1,w0],[w31,w2,w3,w1,w0,w51],[w19,w31,w2,w3,w1,w0],[w14,w31,w2,w3,w1,w0],[w138,w2,w4,w3,w1,w0],[w24,w2,w3,w1,w44,w0],[w87,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w44,w0,w6],[w35,w2,w4,w3,w1,w44,w0],[w2,w4,w3,w7,w1,w44,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_11 : LevelN true s15_T 7 s15_d_7_11 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1030 [17635326344201893963,4890657975454111277,4464394855483568606,377725448278499251,13191570091111699423,17604816567012826465,16117853051571652637,15128108155796943952,17825724336552407478,7371095949878628925,6043680226791614071,17730666509129218867,17904922601848803117,17850123729873356093,17848847371350047773,3190569401876200989,4464848302046421774,16084394652525634421,16139620407248895747,8933874693706740515,11906947128465112566,3545423054051866550,17830669976817843699,2177339985239680317,18210853611250070479,3495762080173334589,3593925282240525184,149708416782376467,447845873568922122,3472683490621732355,18254179419024724784,8609225284995114301,16102086823196447711,8301013411000946787,12623017257307698543,8877574737605644511,8286972904047997207,8896598633817927987,518812771145972531,3691271859743219512,17525206696010605535,16096765587100743229,3698567173894243683,3748085381081201843,3312253201639485488,3607105125135417431,158715732738432819,3698545422340322096,18090445143524193027,12520186196443312,4593587026513362988,1006382852884789627,14335092910187854102,17370771752365193136,18121257826161747757,1295754640972251251,823599484135091713,2166759316000911360,1288177094015058064,6773695523384762398,17372935386163097601,1006869090387596861,16153305346951193079,8588647261570928657,16226472885197211571,16068844226672071026,4463225607829719907,15437762281715269830,16155502768663732704,1273936082011954743,16154714357975446239,4296368366870995475,2572862028451693732,6090887548036493835,10706350757216076884,11037759501738000866,2665180766243733449,2663384347385393986,4268861604810056740,3954756708279927264,4757839657609071406,12926373688985727803,11754993945277247664,5987322346284458162,5063229357576958803,7742496227230434338,3906369827038778870,7142188576727773218,4229498195587579379,4465622606984116280,1986895788365443383,11759192268392849761,3558233430404866979,1302199165814650465,17379765987414241586,10836243809995749181,813826670883009503,2528557832281924369,7196615342841864754,1601656641275781951,3861623348156130838,12696810925531108213,3702911079928564480,1432727500298068530,2435506]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_12 : List (List Nat) := [[w19,w2,w4,w3,w1,w44,w0],[w2,w4,w3,w1,w98,w44,w0],[w2,w4,w3,w1,w98,w0],[w2,w4,w3,w1,w0,w524],[w256,w2,w4,w3,w1,w44,w0],[w256,w2,w4,w3,w1,w0],[w350,w2,w4,w3,w1,w0],[w2,w62,w4,w3,w1,w0],[w127,w24,w2,w4,w3,w1,w0],[w2,w4,w3,w64,w1,w0],[w37,w24,w2,w4,w3,w1,w0],[w123,w24,w2,w4,w3,w1,w0],[w123,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w0,w525],[w351,w24,w2,w4,w3,w1,w0],[w351,w2,w4,w3,w1,w0],[w2,w4,w158,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_12 : LevelN true s15_T 7 s15_d_7_12 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 993 [3176783956276249,2603692055379129867,3612766657019331108,5280792862305362481,12685270296308236836,3689049760511041536,1360740274179612850,3783619570823873058,13021945007416033828,699255604730788275,9573636932558636,13907900359980624907,14356906284651036930,1375636353965716447,14535776676531827679,16290128641035143968,2460005664766975554,2185338733883048507,3648516727812317698,6967069419261548002,4765584738461885971,4463632525733151778,16290050028098224135,6031821727597935443,6149483118883837195,4765384896435397978,2185464225315897409,521837160933951248,5919263613962621669,17303457736132112930,16287336166852851517,16437617351872883361,2171262915359813633,651211033169506579,4652989377214884761,8277382549369491529,2818842873314204,4292972829319726047,10377706424705679545,17334518312110468592,4465512836642715709,13372317615303658312,13373831321538019331,338966867242365204,337770294254604363,1953267015196821833,469463993107364614,8133467039511666462,16802357159728197106,792833654135326214,7459050624724764160,7040815479858319360,4463079782397030427,4465783453409890440,1492492477514992536,2163469448814836657,6944633108914988550,16110784872649327792,13166341612887128707,21115777230922938,337770057420178608,14428967729437362990,15581879338590752587,16090209446608390956,5425463166038095298,13164029097035873712,3174917750053777689,12766596102746202187,73950614189944838,6148454613411555118,16523151779605378363,16514142429797987586,5814961880500098466,17407186707595725650,2103059059981621565,198182687586467312,1319894994584752,13042756593509225729,2185815781374031187,6509204881857133371,482420626860364485,5899734233888216752,17310480195587671838,11681771940886899005,795361533124210139,9007959317016576,3316782238682620639,2164423684217761802,3170546240920268970,68211346878944]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_13 : List (List Nat) := [[w24,w2,w3,w1,w0,w16],[w30,w24,w2,w4,w3,w1,w0],[w24,w2,w4,w3,w1,w0,w6],[w35,w24,w2,w4,w3,w1,w0],[w24,w2,w4,w3,w7,w1,w0],[w19,w24,w2,w4,w3,w1,w0],[w57,w2,w4,w3,w1,w0,w16],[w57,w2,w4,w3,w1,w0],[w39,w2,w3,w1,w0,w16],[w2,w4,w3,w1,w18,w0,w16],[w30,w2,w4,w3,w1,w0,w16],[w78,w2,w4,w3,w1,w0],[w2,w4,w3,w7,w1,w0,w16],[w14,w2,w4,w3,w1,w0,w16],[w2,w4,w3,w60,w1,w0,w16],[w2,w4,w3,w60,w1,w0],[w129,w2,w4,w3,w1,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_13 : LevelN true s15_T 7 s15_d_7_13 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1125 [5405180793515274315,795064414158470640,16068861129280932622,17294140294642841491,15761104319704705341,1007593674318547888,13452264987223331095,12327094209176318235,10655440856548152287,3522024450916618765,12006790902485591760,795729966136912697,2487869921148233250,3490407799895293962,9487718984816157280,1993593885484680159,1536121805471685547,1176870315150405963,11808317083171084976,1270823970700254992,3039350377537430369,12328065956806963467,1302149687795193777,12684208227961386592,11147433683383447561,13453576602781461259,16106674032676507824,7395387476405826947,12337108340174443931,2624196136265979579,792830100843704370,5787243169099855184,13164140001247596544,12685435351690382087,13165898992608878592,369578989498104582,10574470276203612933,3427546784001048049,795730005013303485,2469855243711945398,12682230353029524227,2412539694916074246,1775507940890989826,71527588486493199,15255263187455026143,9027779876632551191,6465266845753432405,17679623467337994581,3137983351796120125,3155402627415783820,11808173369289506191,13809127079602694957,10131194329445389234,11469427422705326281,17926907201070005663,6452700357197384237,6276678636925744917,16229633806023516021,2270903903159664881,15491733899913857822,16534655000927124443,5421763343653331125,406132588734707832,12961078299851754270,12078777759955378277,4465037922546091623,16111172479120200299,12342971348490565555,6158215096689680203,3843634509008303799,8193137920268282679,434169342220483511,4284720339058588279,8120191767063099255,10033447490649726238,11964745576168761127,7455377090519759542,17744428243126468831,16104062367462534941,12351892870593472162,7451037449866482655,4465633763414995429,4548064504116345243,1669496210771619317,17887727833775649035,6302619887375551409,384218862332630327,13333667419648053867,435453886438699008,5787219486477860343,17677841427336216364,3491702949229837117,9436539106454996821,2161694696684117905,16092810684881035161,13479468345802717859,978371538608686047,6157918119812994389,382909675954286773,13197251145035164716,1008441140614919094,16070726873200147238,13068239893697333905,794652279153044491,198161435995417644,18103898457236636352,7741695974445116327,13045609559984797015,55133430535860736,795730486049636537,3193140855692419190,4464567510547562575,384229371477362618,3337820456728473717]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_14 : List (List Nat) := [[w129,w2,w4,w3,w1,w0],[w2,w162,w4,w3,w1,w0],[w111,w39,w2,w4,w3,w1,w0],[w2,w4,w3,w61,w1,w0],[w41,w39,w2,w4,w3,w1,w0],[w123,w39,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w526,w0],[w350,w39,w2,w4,w3,w1,w0],[w2,w185,w4,w3,w1,w0],[w39,w2,w4,w3,w1,w18,w0],[w30,w39,w2,w4,w3,w1,w0],[w35,w39,w2,w4,w3,w1,w0],[w39,w2,w4,w3,w7,w1,w0],[w14,w39,w2,w4,w3,w1,w0],[w73,w2,w4,w3,w1,w0],[w144,w2,w4,w3,w1,w0],[w30,w2,w4,w1,w18,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_14 : LevelN true s15_T 7 s15_d_7_14 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1056 [153318354376205234,2464210114759848927,6791641591123796642,16285019552269746914,3842448043292295683,11031876875131703778,1806386249549920555,1232319133619665809,1302318605245989855,10428431917669617938,1265953022654688753,14114152848056430873,3310509738480459284,16842055555294607090,5410147029183176209,1494557057037833393,17446366297118349593,16074386182579017243,1008403756293682627,17424820712726716324,13120411463654488621,1252306455501015824,14114029863611797969,1303725979978830182,2166432247547891986,5409229393226340966,8147375753221552896,5433052752170589718,10717926235319656801,1253331889515524427,17887718351561863168,12682436721662800203,2466615961190404116,3323656731206362034,3324465905984998176,16290049945974219306,13343057436045615282,16116982959599257869,1453554372412705475,81627832118154315,16074386108842291201,1418980352329718723,12930080258005143809,1229676341548287671,11606299873315457797,1156040896415804433,1157426204031886047,73149868652826881,12806556782684266369,2372339205977284769,14114158732749382146,792827107030838031,11197649276150769504,12759643521719644245,11146642034944323862,6168636264989543179,12368987578710227099,2790730599361666843,6946634658338989746,13117591129278888624,8174237401089482928,9684710190830258961,11216803184143337905,13070964979613983025,12761425861741843481,792829385111548614,13392456251173052779,801256864982351289,5769305785817233841,385534370383574608,801835004171670784,17294026037695090699,16116982335974448189,11174574533164138963,1158025438014027092,8432146951834546176,5711761369823773952,4879839605449820997,5724883558294790715,9550666431277057349,9404324473383165480,13857644200603082668,17315001294467148938,2642639674067713085,2466641426520454180,2355395141319002978,5787385271935527466,4909563791800534016,7410219650627150559,458027889722271328,4756366038111625824,2180273538217533470,3074302706251089378,584310622]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_15 : List (List Nat) := [[w2,w4,w3,w7,w1,w18,w0],[w19,w2,w4,w3,w1,w18,w0],[w2,w4,w3,w1,w164,w18,w0],[w2,w4,w3,w1,w164,w0],[w2,w4,w3,w1,w0,w339],[w118,w2,w4,w3,w1,w18,w0],[w118,w2,w4,w3,w1,w0],[w352,w2,w4,w3,w1,w0],[w2,w109,w4,w3,w1,w0],[w140,w30,w2,w4,w3,w1,w0],[w2,w4,w130,w3,w1,w0],[w37,w30,w2,w4,w3,w1,w0],[w89,w30,w2,w4,w3,w1,w0],[w89,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w0,w527],[w353,w30,w2,w4,w3,w1,w0],[w353,w2,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_15 : LevelN true s15_T 7 s15_d_7_15 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 982 [278994762554558536,3720993785033809935,8206247306906972706,5152718659828524834,3721662573784060895,297873377395372666,2459812157936713203,2675744156250420003,1431916267161798690,11682953305945825281,2482092705102050211,340008724413162791,16130551654176214964,5138452004560651475,9574526044057755,12731796259461127947,8225606674387058169,13204476842057644595,13413261346435217215,2184776188728341033,16079015817604965298,2440987547988395987,2315046067753837854,2675718163041215806,3072197366934570056,1431916267159354151,4463685303095394307,17670809794956636973,6130818921887272253,3036932846315524277,4847914172914207834,293824077403935778,17519692074455269649,12835912208754224445,16069442370279711779,4463949086480804307,2180272589315957421,16299122994842698496,6857719633229782577,4866201212736135055,9430303985142563656,9273964131456846644,13275285912598815803,9454521528103156355,13237169312583877091,15266983076187422197,13128902795145196429,13508383841399891633,9819033231800409656,7141381108976235371,16083395726888291147,10740507868583390931,3855890062259659487,7135394397146211181,3510049172305000011,4599265086299048714,4464020533081748789,16105072791718671886,7738978563663507939,3899613935915744119,13453065086528020480,16419989238519455841,4464029744466658994,3941611981558462270,3582300637543719787,13039808661904112491,13106564647826963419,16419872500933733878,13671448196196827062,8770394371877706545,3941770196474870199,3707367639286920883,1401582105258769911,6031820988601459486,805674709513987039,11903828682932794709,11900096695720322341,11402542028135159077,7429644570758669279,3941564138989543223,3842540127229514603,16126895439540991854,5859382381208559075,6151846401586563925,2186131716655493601,424778939505710865]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_16 : List (List Nat) := [[w2,w4,w3,w252,w1,w0],[w30,w2,w4,w1,w0,w6],[w30,w2,w4,w3,w7,w1,w0],[w19,w30,w2,w4,w3,w1,w0],[w45,w4,w3,w1,w0,w6],[w8,w2,w4,w3,w1,w0,w6],[w8,w2,w4,w3,w1,w0],[w8,w4,w3,w1,w0,w6],[w8,w4,w3,w1,w0],[w157,w2,w4,w3,w1,w0],[w35,w2,w4,w1,w0,w6],[w2,w4,w3,w7,w1,w0,w6],[w2,w4,w3,w7,w1,w6],[w19,w2,w4,w3,w1,w6],[w14,w2,w4,w3,w1,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_16 : LevelN true s15_T 7 s15_d_7_16 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1003 [12890329137485496283,8769602743018184499,17581558109377018295,8769602536621674301,4195898958439659959,2567864460877685539,16082833536070165283,16419897413515460051,16076630913146810800,17415969373984864227,16082140909174750781,12915111771969272531,17572842396406217659,3582037219075815283,12805829112206834355,13490519349851536891,12246377155083695071,12907886847940310186,13201074863221223350,13307923560123413814,7726606216775035702,13488899031298204639,5941129869083997151,16102896684163048275,13143184281012403187,8836972743719626362,3612004756239893027,3611384094485992307,1743499107877386034,10072433108373805244,16100676790342837692,3339751532177462547,4492432935193442177,17239202017750938967,21943240882077173,1174867389310919397,351056054453966071,8919130657029204562,13952679119628087775,4493402214929210875,16100743674699439985,17667707054805320947,351093099351851085,17703844947779968854,12950112899353509965,17428696617560749000,18015769749506510330,9491518343764226125,9764116016632033969,11664089648640280636,16554262400277920898,17564516693584364209,3980602887876211005,4360548858104266225,15009922908663280984,351137855346471393,2399839248401387007,1431987525351359205,17502979251872554520,1504014756824309565,6130770544978505299,6149406765652172590,14107271935201201649,1504115749031305075,17564527096000237052,14356377285290634029,6129860746344128275,16234904178127223921,2013409454033526613,13122663652703687601,797438478069784336,16076555519652177317,16643968174892626481,7355875653821612255,13119519395915634205,17430924320755293025,11666432164332705684,13536592315486911294,16501837707440166885,17875435600577800871,16092941500989693818,17708239450838222466,7016910739213508941,13233730341409215761,6896484039666843129,3834029298845802327,5617436997051953893,14986626736122320162,13390086659378986938,207019582456543159,17511366811033926096,16139593942733762893,1451530307176698915,13815409048451887483,18157233120006879799,2657118793488086835,2545201982007891280,16548729109869896927,1920034436330247586,8877575026406028062,6188317789075346405,16534261511010611998,3928126571387442465,4463975522112785905,18110094861924971311,17677846865803164879,2584839623598788685,6148314486132769046,2677993470019588947,21797]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_17 : List (List Nat) := [[w2,w4,w3,w13,w1,w0,w6],[w2,w4,w3,w13,w1,w0],[w2,w4,w3,w13,w0,w6],[w2,w4,w3,w13,w0],[w11,w2,w4,w3,w1,w0,w6],[w11,w2,w4,w3,w1,w0],[w11,w2,w4,w3,w0,w6],[w11,w2,w4,w3,w0],[w2,w257,w4,w3,w1,w0],[w80,w35,w2,w4,w3,w1,w0],[w2,w4,w126,w3,w1,w0],[w41,w35,w2,w4,w3,w1,w0],[w89,w35,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w528,w0],[w352,w35,w2,w4,w3,w1,w0],[w2,w4,w325,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_17 : LevelN true s15_T 7 s15_d_7_17 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1008 [11465593671051149199,11250042419990880156,16092492725767585269,1591478700685595668,4466365386167768382,6148415412669507454,6006295227134596439,14001116441290168242,12969235742445793621,13388679285943694262,2158240632754009779,6177584287839798154,16071961664492122555,4464950354895568676,16098980359365136889,13420647424906826403,6142825727473958838,7720196314539709783,8583326685480478203,17996723720956637343,6914115429558723405,1230913022592343854,3337499745248755191,6286558144736734833,5913046149193686965,14410387898073084245,6468634574791593465,1728009790203375093,8166459015154775263,5617501351232649211,5616330148779260066,3688234734700597651,18110094863350490538,4624619807526826399,7011529988859319380,3680936498085224241,3834064365168827959,14001116415510334965,4261007933177746002,801124190286651570,11665076466426749451,4782331056989316322,2584837488855237346,3604375050091896330,17447883055453839602,3613327429505851981,5616294884345066719,6283598236857995715,18112392343018856238,6065881642553520609,16093337150032970975,5900192966039901972,2186284671676862510,5616039539945652802,5917997230284813043,17614226794995458575,3311645683868763282,16078121917820760200,3554749745166486563,8683705528615728981,8608762091038017656,4287628143092004619,8246729594178664279,16684292596842526578,4196780600345975681,9817416692484506087,3312286929209685819,8655480778239744995,11203189299018839963,13224687804886775943,13245638784679458425,7455203742623430515,18176774223966257375,7450767803660324909,5349700996179293799,821754171659215222,12801331475870141943,8169835897079335776,8613624360485679383,13230280943085400337,11203180236615087737,2537667434209244775,17841970560750960056,13230302140900529229,3978787600415038329,5159844736352335735,3333291692021441118,802239636293288704,3648516728157253122,2674622116366836270,16076503234781361978,8380621925451511364,700033332808479539,2177294943912080183,1004444416060981471,4962817551587588022,3941625178927610745,13232787328561215155,16675478580761147248,4197275113243507249,8320179530706351474,7566110]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_18 : List (List Nat) := [[w35,w2,w4,w3,w7,w1,w0],[w35,w2,w4,w3,w7,w1],[w19,w35,w2,w4,w3,w1],[w14,w35,w2,w4,w3,w1,w0],[w2,w4,w3,w7,w1,w42,w0],[w2,w4,w3,w1,w42,w0],[w63,w2,w4,w3,w7,w1,w0],[w2,w4,w3,w7,w1,w50,w0],[w2,w4,w3,w1,w50,w0],[w123,w2,w4,w3,w7,w1,w0],[w2,w4,w3,w7,w1,w38,w0],[w2,w4,w3,w1,w38,w0],[w89,w2,w4,w3,w7,w1,w0],[w19,w2,w4,w3,w7,w1,w0],[w19,w2,w4,w3,w7,w0],[w19,w2,w4,w3,w1,w0],[w14,w2,w4,w3,w7,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_18 : LevelN true s15_T 7 s15_d_7_18 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 1088 [13166085535854533492,2821342042114992047,13672288247374624631,8771242596572444537,8825459113664686519,3698953938317702007,13230302159821035347,18133633927008352121,15814147267913986618,4449471872760659839,16869907903738010523,11182982903429461939,3709729245685826783,13815421073417282427,8598272701711464249,13220938455566079861,2531996423838310015,12931858903120367383,8868453469272912695,18119012825943974371,3734695730144099768,12264274088402014710,700033332808479573,4445953828073911125,8060039210292557102,9508984149611597238,13166276669228178283,13142593626082752950,12689156775046565365,17374847281564350653,15794772595174732561,2788928510701658075,13032251024813133019,4805556632877802841,4666902445649157931,12737450716192681796,11325978788176538434,6596496087701607391,500656803074531140,4464669583690369835,13471356395892464539,6115760350052690856,926575538708805810,6115692253212226484,12845308728409119552,13236931097064836534,5715876529540121654,15784108752072551198,13238250525477166955,10050745102244335094,4930152532622928747,3887391396029970868,12895024950728869087,17677999910005834463,7731276237694086445,13824284704921977823,4526926040892358618,1964940813309203679,76602041757118465,3171854167060927899,16068902843460531039,13020028891634726658,1240170315820387827,3173862218891100895,14176069245879894091,14114017429933276658,15194946864419966936,12763158827544323263,198352245727871690,12979386223682137089,15401628914632381,7772046834565976331,4464954750663355355,13454145144035389656,309751828625079,4962821085635407889,8018573784725655039,7295259361773845319,3310333861440486267,17776187096625033453,11172985921823272509,11761005587152468859,8590460514964564787,12329486020102306227,12906125889560058795,14191321502463506367,15352201947209480987,13678240326316384119,3584781719489035775,2016818724206656179,4230975424334600971,18094124363689443255,6074783292202607583,4014857189617236859,13669589954781215543,4014590094765584454,7772046835425179555,7717950864551013339,9202740174645539251,8618653089701410743,5619741228212384563,2546592424478922213,3672323430466581538,8319043583207762907,17676053653135455534,12560931744759280981,2193782250098705751,16244785007956843371,6115702675446636116,12818921285154485599,6507900838580278195,293897399831254359,1184730261143958644,8279078616404337153,5616026403306857045,2550408695422919206,229193328818846514,5900368973465314158,1004767]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_19 : List (List Nat) := [[w14,w2,w4,w3,w7,w1],[w14,w2,w4,w3,w1,w0],[w2,w4,w3,w7,w1,w0,w51],[w2,w4,w3,w7,w1,w51],[w2,w4,w3,w7,w0,w51],[w165,w2,w4,w3,w1,w0],[w336,w2,w4,w3,w1,w0],[w529,w2,w4,w3,w1,w0],[w19,w2,w4,w3,w1,w51],[w14,w2,w4,w3,w0,w51],[w19,w2,w21,w4,w3,w1,w0],[w19,w21,w4,w3,w1,w0],[w2,w21,w4,w3,w1,w0],[w21,w4,w3,w1,w0],[w19,w530,w4,w3,w1,w0],[w2,w4,w201,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_19 : LevelN true s15_T 7 s15_d_7_19 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 879 [4254844073990372066,5621337047158374946,17676051165816435170,2453093670019283746,3035620426911268336,14042973634638896946,216249010315484736,5989263176221450752,4995690604287746613,23925520089694756,2464407099206938658,6135420977035747923,16154418334253863650,17448391287238778404,4702358852437435981,5921769193346385728,72357146672815954,2823289911034130001,5617561371783865682,2252996856003253670,11819167207041272651,4748266544102777780,4748276278379340859,7196483184414830064,5999397327570347064,266911200129709173,2817095814029056,793163546434462431,12339933625572020400,16347785263986123828,2449991526267362818,17524415731058431248,3311046273447233053,4193381918338756670,4846788313583132250,2450855617944175650,3683473018949031168,4261850361151763747,4531184187979212260,16527722114855223266,16293548463608835617,14145333995553037905,16093427800200164445,16653768147413630292,1225512825052919473,8453914773681305392,6148466571527673681,17678692695848080721,8205933804118861133,1233518721175087902,16533529100953144855,6625552898400341490,9062520025725869508,15122891580206537799,12732209352570952771,12036745648647378674,15899912639828807467,6031459180773356764,4464442578367067474,11808231616084308437,6159785055610819862,16088353638033214967,8144564210427174500,2679069101538768095,5716717432106502255,4463600759981924126,1703450388782323622,9003785768612622677,17677020925193484117,17653483085185894221,9607714390502872405,5136145648631221333,16506890970740155678,1176616354625045617,13191389729608937729,11542145364029045434,1183934265244849489,1289440801947910401,12687098722051289505,12778160246954724096,1496526889877616]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_20 : List (List Nat) := [[w2,w4,w3,w139,w1,w0],[w2,w4,w3,w7,w1,w0],[w2,w4,w3,w1,w0,w51],[w19,w14,w2,w4,w3,w1,w0],[w19,w14,w2,w4,w3,w1],[w19,w14,w2,w4,w3,w0],[w2,w108,w4,w3,w1,w0],[w14,w2,w34,w3,w1,w0],[w2,w4,w34,w3,w1,w0],[w2,w34,w3,w1,w0],[w14,w2,w260,w3,w1,w0],[w14,w2,w4,w20,w1,w0],[w2,w4,w3,w20,w1,w0],[w2,w4,w20,w1,w0],[w14,w2,w4,w259,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_20 : LevelN true s15_T 7 s15_d_7_20 := levelStep_fast (nl := 1031) (nx := s15_x_6) (decHints s15_P 905 [5725121000100248241,8455362286456355709,3971985615618236273,1689045084478573335,3690477059199576851,11791399580447007711,4851918817872986039,926399308390204428,4666891132545184692,793526405282437973,9573201599278124,4591061652978938197,6151837237701210663,16509674945745605346,13515350241065761,2355982986276838944,2533875304701959712,6149188044379775570,3820465649940385268,8421452182454150453,3613985727955665446,14730449910047271,2545997386280665122,17476022580324683253,379528757406692941,4315281108099216645,8485911795430623,16115935507671810051,6290963963703548516,8421452311802559205,17686529042086498347,2185168585503405389,2802402414283523856,10322448825732817950,4924156179137643586,4270612787532903588,7196644649699394484,4463139954123595521,4045603780292358315,154285825757291739,17518489580501852683,2730349390322657101,16149380498974762030,8421518143471362849,17310499979767252043,4765992215782863912,16068845818600092692,17501021274799868642,17339030355209922877,12690616742947376685,153170768795729920,5725446500889833747,16088021441162895168,17331222510856782882,9573552129852989,3684562991401571295,2760140618892649695,2491091210255945202,2559415893607529968,6792205465159595550,135670951662469858,2395390608566006302,15514320303607129122,3326526402900984290,3325314890489619679,2440984120825742052,5509273702130458147,3694154688799966379,2608493778358449076,3310991079531377730,15437762279663072190,7196537674666127411,504440555362781956,2531623389214417579,8380621882767831779,3691317885178882611,7778881154903128634,17600670100955722756,7515928233145291309,153184530659247327,2374273580423396848,17523292789818056482,17457726713313073229,2460124459854427981,16096396026271768104,18099451041919673476,2305895798189991396,4477109223160930334,7]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := ((((s15_d_7_0 ++ s15_d_7_1) ++ (s15_d_7_2 ++ (s15_d_7_3 ++ s15_d_7_4))) ++ ((s15_d_7_5 ++ s15_d_7_6) ++ (s15_d_7_7 ++ (s15_d_7_8 ++ s15_d_7_9)))) ++ (((s15_d_7_10 ++ s15_d_7_11) ++ (s15_d_7_12 ++ (s15_d_7_13 ++ s15_d_7_14))) ++ ((s15_d_7_15 ++ (s15_d_7_16 ++ s15_d_7_17)) ++ (s15_d_7_18 ++ (s15_d_7_19 ++ s15_d_7_20)))))
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_0 s15_l_7_1) (LevelN_append s15_l_7_2 (LevelN_append s15_l_7_3 s15_l_7_4))) (LevelN_append (LevelN_append s15_l_7_5 s15_l_7_6) (LevelN_append s15_l_7_7 (LevelN_append s15_l_7_8 s15_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_10 s15_l_7_11) (LevelN_append s15_l_7_12 (LevelN_append s15_l_7_13 s15_l_7_14))) (LevelN_append (LevelN_append s15_l_7_15 (LevelN_append s15_l_7_16 s15_l_7_17)) (LevelN_append s15_l_7_18 (LevelN_append s15_l_7_19 s15_l_7_20)))))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 336 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := [[w2,w4,w15,w3,w1,w0],[w2,w4,w3,w10,w1,w0],[w2,w4,w3,w1,w9,w0],[w17,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w0,w36],[w12,w2,w4,w3,w1,w0],[w2,w4,w3,w5,w1,w0],[w2,w3,w5,w1,w0],[w31,w2,w3,w1,w0],[w2,w4,w3,w1,w44,w0],[w24,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w0,w16],[w39,w2,w4,w3,w1,w0],[w2,w4,w3,w1,w18,w0],[w30,w2,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelN true s15_T 8 s15_d_8_0 := levelStep_fast (nl := 336) (nx := s15_x_7) (decHints s15_P 897 [4484190202999029307,16193834900229340109,9291805267141054710,2271491103164023289,17302722153405091734,15870601477523836835,10228511306542867192,13267556081571592543,3527360545600284643,2207906928052031035,4575865957070926008,359681245358325214,11623578024002760669,11166875333479954602,11599776513885731103,1008066499648144888,4268122779564433227,17435373365604793293,10019931805947214651,12744917225263795696,803363808784556091,1004543569824517616,17555794351168300011,2021539040858471181,17454841592050290235,17780456915322686477,12397832873706683405,4665662964609271026,5380688084963163055,17357922178217539455,4605760547853283274,5637365409859481411,14612632663814848508,17726110408908272719,12456127515003405484,3405776078494233023,9167987265074357177,3393291834657505053,10445267079825506064,10335918898441818293,8032831907357480305,8024283273093844464,12866545486602854225,17779942550809342435,18031299707295534904,16114937468993191803,5736454462841223664,4367994010542753015,15561031519876102971,10343775462513970747,14681607379820790728,4343426951357962488,18054716346537017823,13817021645096722461,12252900182189994208,1143947237931001647,1007908023573920968,13820676429303499931,17357077520488718522,16190741785084625181,16191304735038049520,7686005135882648224,14946197504355865055,2160621572405024499,152558414627917777,4764231307635783119,18215558838913147359,1007899364926710301,10361929507757083819,17503945966999363767,18095990665132026568,18384221345682539037,3593629639172546428,6776690249877652723,1007593417616519658,1006079489273921527,14960106181503782903,2608978313956015354,14768494112971928642,16071951927771136756,10307345336089227281,3138773864405917887,16191178645823332154,11519348046403096816,4746565102351982371,16282095558581801718,5695484576952005552,17357077495591214587,2159087946364335133,16190530678872465380,950098799272907505,13546035257617110256,17938928791860480779,491139411570798091,17785649373466926576,455390251282547997,15010340193596017419,9058981707006311799,4276466173406187349,12740414014960301983,13145794054637614560,2159376094470795440,17844753716485642165,5899650594891613469,17590485417571261951,1419055055903193247,4259348917968396767,6205381538880057099,2159302159460267583,2159865108956574148,17401713297121472868,18352413775469051786,12735263926434881303,16192252097401527792,15880219079787540944,17650997926830600465,17454619694729921762,4652007797918249653,16898101711912739951,50305895560651265,12349396888642849183,12030498438784839486,2770240811067114994,17392665854989695647,18190566347500632933,15500812722491339539,12209153806893478367,1737813080134508318,6865770565097128415,7345910122144559606,16097538041298599731,2674561164284700417,14275836185243678047,12274593713553341098,4303345950202]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := [[w2,w4,w3,w1,w0,w6],[w35,w2,w4,w3,w1,w0],[w2,w4,w3,w7,w1,w0],[w2,w4,w3,w1,w0,w51],[w19,w2,w4,w3,w1,w0],[w14,w2,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelN true s15_T 8 s15_d_8_1 := levelStep_fast (nl := 336) (nx := s15_x_7) (decHints s15_P 473 [14603507808390148849,6615173087028317691,6032714496642702325,12114112908887808527,11731783330796634591,3827480352056585359,17369069637273195857,17575957381419554845,6660815181560392374,4115712342813646325,6530040720226816479,2159636410319895967,8336866231199063961,4283556328606765535,16797860988122610975,11460247865583695311,8169276964966883196,9193520844484288991,17420168721324495346,4515579318326378279,2253240161555578143,18062450418551945085,11664140644665405414,14798560283893035206,11664175828973965232,17351718015790723272,9163682590360546317,14556160716996210892,18128381315947392242,3222921445631789868,14199617370950053643,9724053825745395186,12663737185021590267,13434233272313815519,18411243022543880127,3094869746033621958,6565670324614115807,12624433558668620255,16086935037758386930,134920264965375152,12817037500160817995,11308594868053466889,5328333409481662979,3987149267112231090,2160516018565979946,2157914671711235947,16095216216156533467,16135023022543467185,4562641061228183473,1203933600720747971,11892633608782070239,17523409229687037431,7790654781814595370,9062844298887484401,6186885949213958108,12461887827986030271,6131177961203818263,1809872549462433649,4562902005883985781,12851857998216961527,50167710426349379,3297162469981274591,2355592344994464223,2787461116861734714,18280637736768450911,5026544013343157277,17456874306091894815,13784145483683486733,269354565934112527,2454249930681679906,11664097162009190642,2161078968120226550,390720511868]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := (s15_d_8_0 ++ s15_d_8_1)
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := (LevelN_append s15_l_8_0 s15_l_8_1)
def s15_x_8 := toC16 s15_d_8
theorem s15_n_8 : 21 = s15_d_8.length := rfl
def s15_d_9 : List (List Nat) := [[w2,w4,w3,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelN true s15_T 9 s15_d_9 := levelStep_fast (nl := 21) (nx := s15_x_8) (decHints s15_P 42 [11798321870069812539,13262884513358090043,2237028927753896435,2237146556691057574,18055206488309362878,17807201024674626130,242]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 10 := lowSearch s15_B s15_l_9 (by decide +kernel)

def s16_T : Nat := 6148257893957815512
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,35,51),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18446462603027742720,10,[1,2,3,5,0],false) := mkSlice (w := 16) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(18446462603027742720,10,[1,2,3,5,0],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[3,6,10,19,20,30,33,35,45,49,60],[1,2,16,28,51,53,57,61])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,64,1024,524288,1048576,1073741824,8589934592,34359738368,35184372088832,562949953421312,1152921504606846976]
def s16_QM : List Nat := [2,4,65536,268435456,2251799813685248,9007199254740992,144115188075855872,2305843009213693952]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 11 8 256 (ofL [72340172838076673,1052688]) (ofL [1152921504606846975,268435455]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_10 : List (List Nat) := [[w2,w4,w3,w1,w0,w531]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_10 : LevelN true s16_T 10 s16_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [200672]) s16_cfg (LevelN_nil true s16_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 11 := lowSearch s16_B s16_l_10 (by decide +kernel)

def T_raw : Nat := 12298486179751736103
def wit : Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [10]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 4]⟩, ⟨.and, [9, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s16_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 5) (p3 := 7) (by decide +kernel) (by decide +kernel) s16_B (by change LowN true s16_R s16_T 11; exact s16_L) h hlt

end PEqualNP.Outside.V_meta_127173__k13

theorem PEqualNP.Outside.V_meta_127173__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298486179751736103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298486179751736103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127173__k13.upper, PEqualNP.Outside.V_meta_127173__k13.lower⟩
