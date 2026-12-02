import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127829__k14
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
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [258]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 7957419012188434030
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_s_0 : SliceProp true s1_R s1_T (240,3,[0,1],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(240,3,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64]
def s1_QM : List Nat := [1,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_3 : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := decS s1_W 1 [8451]
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_3 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)
def s2_T : Nat := 7668058320836127338
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (204,3,[0,2],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(204,3,[0,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,32,64]
def s2_QM : List Nat := [1,4,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P_3 : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := decS s2_W 1 [8451]
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_3 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)
def s3_T : Nat := 9404222468949967490
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_s_0 : SliceProp true s3_R s3_T (170,3,[1,2],true) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(170,3,[1,2],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,128]
def s3_QM : List Nat := [1,4,8,16,32,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_3 : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := decS s3_W 1 [8451]
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_3 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)
def s4_T : Nat := 7695080330923502282
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : SliceProp true s4_R s4_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
theorem s4_s_1 : SliceProp true s4_R s4_T (61680,4,[1,0,3],false) := mkSlice (w := 4) s4_B s2_B s2_L (by decide +kernel)
theorem s4_s_2 : SliceProp true s4_R s4_T (43690,4,[2,1,3],true) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(52428,4,[0,2,3],false),(61680,4,[1,0,3],false),(43690,4,[2,1,3],true)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,6,7,9,11,13,14],[0,2,4,5,8,10,12,15])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,64,128,512,2048,8192,16384]
def s4_QM : List Nat := [1,4,16,32,256,1024,4096,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s4_P_5 : List (List Nat) := [[1,2,0]]
def s4_d_5 : List (List Nat) := decS s4_W 1 [205060]
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_5 4 [513]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)
def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (85,3,[1,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(85,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_3 : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := decS s5_W 1 [8451]
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_3 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)
def s6_T : Nat := 2170205185142300190
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_s_0 : SliceProp true s6_R s6_T (85,3,[1,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(85,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16]
def s6_QM : List Nat := [1,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_3 : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := decS s6_W 1 [8451]
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_3 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)
def s7_T : Nat := 2232130624925867770
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
theorem s7_s_1 : SliceProp true s7_R s7_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
theorem s7_s_2 : SliceProp true s7_R s7_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(52428,4,[0,2,3],false),(21845,4,[2,1,3],false),(65280,4,[0,1,2],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096]
def s7_QM : List Nat := [1,4,256,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s7_P_5 : List (List Nat) := [[1,0,2]]
def s7_d_5 : List (List Nat) := decS s7_W 1 [205060]
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_5 3 [528]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)
def s8_T : Nat := 10995706271387654296
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (240,3,[0,1],true) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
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
def s9_T : Nat := 10993454437213706384
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
theorem s9_s_1 : SliceProp true s9_R s9_T (240,3,[0,1],true) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(65280,4,[0,1,2],false),(240,3,[0,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,128,2048,4096,32768]
def s9_QM : List Nat := [1,2,4,8,32,64,256,512,1024,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xd0d0d0d0d0d0d0d0,0xb0b0b0b0b0b0b0b0,0x2222222222222222,0x4444444444444444]]
def s9_P_3 : List (List Nat) := []
def s9_d_3 : List (List Nat) := decS s9_W 3 [0x27140621403544]
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 3 = s9_d_3.length := by decide +kernel
def s9_P_4 : List (List Nat) := [[1,0,2,3,4]]
def s9_d_4 : List (List Nat) := decS s9_W 4 [0x2185035215032145,839947523]
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 3) (nx := s9_x_3) (decH s9_P_4 13 [21995333886480]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[1,0,2,3,4,5]]
def s9_d_5 : List (List Nat) := decS s9_W 1 [12820]
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decH s9_P_5 9 [269505586]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)
def s10_T : Nat := 4390513680654941422
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s10_B s3_B s3_L (by decide +kernel)
theorem s10_s_1 : SliceProp true s10_R s10_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s10_B s5_B s5_L (by decide +kernel)
theorem s10_s_2 : SliceProp true s10_R s10_T (21760,3,[1,2],false) := mkSlice (w := 8) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(43690,4,[3,1,2],true),(61680,4,[0,1,3],false),(21760,3,[1,2],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6,7,10,11,12,13],[0,4,8,9,14,15])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64,128,1024,2048,4096,8192]
def s10_QM : List Nat := [1,16,256,512,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s10_P_5 : List (List Nat) := [[2,0,1]]
def s10_d_5 : List (List Nat) := decS s10_W 1 [205060]
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_5 4 [513]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)
def s11_T : Nat := 3327647950551526958
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32]
def s11_QM : List Nat := [1,16,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P_2 : List (List Nat) := []
def s11_d_2 : List (List Nat) := decS s11_W 1 [8451]
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_2 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)
def s12_T : Nat := 12442509728149187756
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,128]
def s12_QM : List Nat := [1,2,16,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s12_P_2 : List (List Nat) := []
def s12_d_2 : List (List Nat) := decS s12_W 1 [8451]
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_2 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)
def s13_T : Nat := 12609145457021333244
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
theorem s13_s_1 : SliceProp true s13_R s13_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s13_QM : List Nat := [1,2,256,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0x5500550055005500,0xfcfcfcfcfcfcfcfc]]
def s13_P_3 : List (List Nat) := []
def s13_d_3 : List (List Nat) := decS s13_W 2 [90248905284]
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 2 = s13_d_3.length := by decide +kernel
def s13_P_4 : List (List Nat) := [[0,2,3,1]]
def s13_d_4 : List (List Nat) := decS s13_W 1 [66100]
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 2) (nx := s13_x_3) (decH s13_P_4 4 [12816]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)
def s14_T : Nat := 2232376090896825914
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,2,10),(4,6,22)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_s_0 : SliceProp true s14_R s14_T (1431655765,6,[2,3,1,4],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
theorem s14_s_1 : SliceProp true s14_R s14_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s14_B s7_B s7_L (by decide +kernel)
theorem s14_s_2 : SliceProp true s14_R s14_T (4042322160,6,[3,4,1,0],true) := mkSlice (w := 4) s14_B s9_B s9_L (by decide +kernel)
theorem s14_s_3 : SliceProp true s14_R s14_T (3435973836,6,[0,3,4,2],false) := mkSlice (w := 2) s14_B s10_B s10_L (by decide +kernel)
theorem s14_s_4 : SliceProp true s14_R s14_T (65535,5,[3,0,2,1],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
theorem s14_s_5 : SliceProp true s14_R s14_T (255,3,[0,2,1],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
theorem s14_s_6 : SliceProp true s14_R s14_T (21845,3,[3,2,1],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
theorem s14_s_7 : SliceProp true s14_R s14_T (13369548,3,[4,0,2],false) := mkSlice (w := 2) s14_B s12_B s12_L (by decide +kernel)
theorem s14_s_8 : SliceProp true s14_R s14_T (1426063360,3,[1,2],false) := mkSlice (w := 24) s14_B s0_B s0_L (by decide +kernel)
theorem s14_s_9 : SliceProp true s14_R s14_T (855638016,3,[0,2],false) := mkSlice (w := 24) s14_B s0_B s0_L (by decide +kernel)
theorem s14_s_10 : SliceProp true s14_R s14_T (1077952576,3,[3,4],false) := mkSlice (w := 6) s14_B s0_B s0_L (by decide +kernel)
theorem s14_s_11 : SliceProp true s14_R s14_T (2155905152,3,[3,4],false) := mkSlice (w := 7) s14_B s0_B s0_L (by decide +kernel)
theorem s14_s_12 : SliceProp true s14_R s14_T (1145307136,3,[2,3],false) := mkSlice (w := 18) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(1431655765,6,[2,3,1,4],false),(4294901760,6,[0,1,2,3],false),(4042322160,6,[3,4,1,0],true),(3435973836,6,[0,3,4,2],false),(65535,5,[3,0,2,1],false),(255,3,[0,2,1],false),(21845,3,[3,2,1],false),(13369548,3,[4,0,2],false),(1426063360,3,[1,2],false),(855638016,3,[0,2],false),(1077952576,3,[3,4],false),(2155905152,3,[3,4],false),(1145307136,3,[2,3],false)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 22 [72077386052665344,0x200600400c010212,0x1401011200101031,0x700a0090080211,0x200b042210322005,0x2203031404221022,1048833]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,28],[0,2,6,7,8,16,18,24,29,30,31])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,268435456]
def s14_QM : List Nat := [1,4,64,128,256,65536,262144,16777216,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 22 22 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f00000f0f00000,0xf000f000f000f000,0xcc00cc00cc00cc00,0xf00ff000f00ff00,0xf0f00000f0f0,0xee00ee00ee00ee00,0xcc00cc00cc00cc,0xfafafafafafafafa,0xf0000000f0000000,0x3030303030303030,0xf000f0f0f000f0f0],[0xeeeeeeeeeeeeeeee,0x5050505050505050,0xcc00cccccc00cccc,0xff000000ff000000,0xeeaaeeaaeeaaeeaa,0xf000f000f000f0,0xcccc0000cccc,0xff000000ff0000,0xc0ccccc0c0ccccc,0x30f030f030f030f0,0xf0f000f0f0f000f0,0xc0c0c0c0c0c0c0c0,0xf0f03030f0f03030,0x4444444444444444,0xfff0ff00fff0ff00,0xcccc0000cccc0000],[0xeaeaeaeaeaeaeaea,0x5500550055005500,0xffaaffaaffaaffaa,0xe0eeeee0e0eeeee,0xfff00000fff0000,0xaa00aa00aa00aa00,0xf030f030f030f030,0xff000000ff00,0xf0fc00ccf0fc00cc,0xaa00aa00aa00aa,0xffffff00ffffff00,0xf000f000f000f00,0x22aa22aa22aa22aa,0xaafaaafaaafaaafa,0x3300330033003300,0xfcf0cc00fcf0cc00],[0xee00ee00ee00ee,0xfafa0000fafa0000,0xfafaaaaafafaaaaa,0xff00cc00ff00cc,0xaa0aaa0aaa0aaa0a,0xaaaa0a0aaaaa0a0a,0xffccffccffccffcc,0xccc0ccc0ccc0ccc,0xf0000000f00000,0xaaaa0000aaaa0000,0x10f010f010f010f0,0xcc0ccccccc0ccccc,0xeeee0000eeee0000,0xf0ff0000f0ff0000,0xaaaafafaaaaafafa,0xcf00cf00cf00cf00],[0xffffccccffffcccc,0xe0e0e0e0e0e0e0e0,0x30f0303030f03030,0xa0a0a0a0a0a0a0a,0x2222222222222222,0x5555000055550000,0xee000000ee000000,0x2a2a2a2a2a2a2a2a,0xfc00fc00fc00fc00,0xfcfcccccfcfccccc,0xf0cffcc0f0cffcc,0xff00fff0ff00fff0,0xa0a0a0a0a0a0a0a0,0xeecceecceecceecc,0xfaaafaaafaaafaaa,0xc0cc00ccc0cc00cc],[0xcc00ccc0cc00ccc0,0xeeaaeeeeeeaaeeee,0xeaea0000eaea0000,0xffcc0000ffcc,0xfc00cc00fc00cc,0x3030f0f03030f0f0,0xff000f00ff000f00,0x8888888888888888,0x44cc44cc44cc44cc,0xff00cc00ff00cc00,0xccffccccccffcccc,0x10fa10fa10fa10fa,0xfc30fc30fc30fc30,0xd0d0d0d0d0d0d0d0,0xb0b0b0b0b0b0b0b0,0x50f050f050f050f0],[0xeeeecccceeeecccc,0x5500ff005500ff00,0xf0f0f000f0f0f000,0x4444cccc4444cccc,0xaaaa0000aaaa,0xc000c000c000c0,0xccc0cc00ccc0cc00,0x3000303030003030,0xf000f0c0f000f0c0,0xff00ffaaff00ffaa,0xff30ff30ff30ff30,0xf0f00030f0f00030,0xff00ffccff00ffcc,0xfc00cc00fc00cc00,0xff0aff0aff0aff0a,0xdd00dd00dd00dd00],[0xf500f500f500f500,0xa0aaaaa0a0aaaaa,0xffffaaaaffffaaaa,0xc000c000c000c000,0xfcfcfcfcfcfcfcfc,0xf0f00000f0f0000,0xfcccfcccfcccfccc,0xccc0ccc0ccc0ccc0,0xcccc0c0ccccc0c0c,0x3333000033330000,0x10f0f0f010f0f0f0,0xf00c00ccf00c00cc,0xf0cc00ccf0cc00cc,0x11ff000011ff0000,0xee00eeeeee00eeee,0xf0f01010f0f01010],[0xccccccc0ccccccc,0xf2f22222f2f22222,0xfa00fafafa00fafa,0x404cccc0404cccc,0x500ff000500ff00,0x5000505050005050,0xfaaafafafaaafafa,0xeeaa0000eeaa0000,0xf000f030f000f030,0xf0003000f0003000,0xc00cc000c00cc,0xf00cf000f00cf00,0xf000fcccf000fccc,0xff0cffccff0cffcc,0xf00000f0f00000f0,0xc4c4c4c4c4c4c4c4],[0xff22ff22ff22ff22,0xaa00ff00aa00ff00,0xcc000000cc000000,0x33ff000033ff0000,0xfa00fa00fa00fa00,0xf5f50000f5f50000,0xf0affaa0f0affaa,0xaaa0aaa0aaa0aaa,0x5050f0f05050f0f0,0xffaaff00ffaaff00,0xff005500ff005500,0xcc0ccc0ccc0ccc0c,0xfcf0fcf0fcf0fcf0,0xf000ff00f000ff00,0xffcc0000ffcc0000,0xff33ff00ff33ff00],[0xcc00ff00cc00ff00,0x5000500050005000,0xf0f0f000f0f0f0,0xc0c00000c0c00000,0xe000e0c0e000e0c0,0x10fafafa10fafafa,0xfef0fe30fef0fe30,0xee00eeccee00eecc,0xe000e0e0e000e0e0,0xe000f0f0e000f0f0,0xe0ee00eee0ee00ee,0xe00ee000e00ee,0xf1001100f1001100,0xeeeeeee0eeeeeee,0xe0a0e0e0e0a0e0e0,0xfc0cfcccfc0cfccc],[0xee0aee0aee0aee0a,0xf0fe00eef0fe00ee,0x5050005050500050,0x32fa323232fa3232,0xfafaaafafafaaafa,0x55aa55aa55aa55aa,0xfaaffaa0faaffaa,0xc00cc000c00cc00,0x30ff303030ff3030,0xf3003300f3003300,0xf0303030f0303030,0x33cc33cc33cc33cc,0xfff0ccc0fff0ccc,0xfccc0000fccc,0xf0ff00ccf0ff00cc,0xf0fcccc0f0fcccc],[0xff0fff00ff0fff0,0xfcccfcfcfcccfcfc,0xff0affaaff0affaa,0xcfccffcccfccffcc,0xff0ff000ff0ff00,0xe000e000e000e000,0xf010f010f010f010,0xeeee0000eeee,0xdddd0000dddd0000,0x55ff000055ff0000,0xaaff0000aaff0000,0x32fa32fa32fa32fa,0xce0ace0ace0ace0a,0xaf00ff00af00ff00,0xfaf0aa00faf0aa00,0xf050f050f050f050],[0xf0fa00aaf0fa00aa,0xfff0aaa0fff0aaa,0xff00aa00ff00aa00,0xff00aa00ff00aa,0xf000faaaf000faaa,0xa0a0f0f0a0a0f0f0,0xff55ff00ff55ff00,0xea00ea00ea00ea00,0xeaaaeaaaeaaaeaaa,0xeaeaaaaaeaeaaaaa,0xf0c0f0c0f0c0f0c0,0xf0f0c0c0f0f0c0c0,0xffccff00ffccff00,0x3300ff003300ff00,0xf000c000f000c000,0xff003300ff003300],[0xc0c0f0f0c0c0f0f0,0xa000a000a000a000,0x3000300030003000,0xfffff000fffff000,0xf0000000f000,0xff00ff00ff00ff0,0xeeeaeeeaeeeaeeea,0xaafaaaaaaafaaaaa,0xfa00aa00fa00aa00,0xafaaffaaafaaffaa,0xcccccc00cccccc,0xcccccc00cccccc00,0xcccc00cccccc00cc,0xeeeececeeeeecece,0x4444c4c44444c4c4,0xf0fff0f0f0fff0f0],[0x5050000050500000,0xfc00fc00fc00fc,0xfcfc0000fcfc0000,0xf3f30000f3f30000,0xfff0fff0fff0fff0,0xfff00000fff00000,0xc800c800c800c8,0x10f0103010f01030,0xe0aeeee0e0aeeee,0xf0100000f0100000,0xf0001000f0001000,0xf00ef000f00ef00,0xe000eeeee000eeee,0xe00ee000e00ee00,0xff0effeeff0effee,0xee0eeeeeee0eeeee],[0x10f0101010f01010,0xeee0e0e0eee0e0e,0xf02ff220f02ff22,0x2f22ff222f22ff22,0x32fafafa32fafafa,0xfafe00ccfafe00cc,0xc8cc00ccc8cc00cc,0xfa000000fa000000,0xdc50dcdcdc50dcdc,0x1050101010501010,0xea000000ea000000,0x1500ff001500ff00,0xeaea0a0aeaea0a0a,0xf00ff300f00ff30,0x3c3cfcfc3c3cfcfc,0xf0f030f0f0f030f0],[0xfccffcc0fccffcc,0x5aaa5aaa5aaa5aaa,0x3ccc3ccc3ccc3ccc,0xffff0000ffff000,0xfffff000fffff00,0xf030f000f030f0,0xeeaeeeeeeeaeeeee,0x5450545454505454,0xbafabababafababa,0xe0e00000e0e00000,0x1010f0f01010f0f0,0xeee0eee0eee0eee,0xee0eee0eee0eee0e,0xeeee0e0eeeee0e0e,0xd000d000d000d000,0xf020f020f020f020],[0xf222f222f222f222,0xfa32fa32fa32fa32,0xfafa3232fafa3232,0xfffaff00fffaff00,0xfafafa00fafafa00,0xfafa00fafafa00fa,0xc400c400c400c400,0x5000ff005000ff00,0xcc88cccccc88cccc,0x4400cccc4400cccc,0x5000f0f05000f0f0,0xf5f05500f5f05500,0x5000f0005000f000,0xf0a0f000f0a0f000,0xeeaacc00eeaacc00,0xfaaaf000faaaf000],[0xf000a000f000a000,0xf000f050f000f050,0xf0005000f0005000,0xf000f0a0f000f0a0,0xf050f000f050f000,0x50f000f050f000f0,0xeaea0000eaea,0xffc00000ffc00000,0xaaeaaaeaaaeaaaea,0xfc000000fc000000,0x3ff000003ff0000,0xfc00fcfcfc00fcfc,0xfcf00000fcf00000,0x30f0000030f00000,0xcf0f0000cf0f0000,0xeeaaaaaaeeaaaaaa],[0x30f0f0f030f0f0f0,0xcf0fcc00cf0fcc00,0xfcc0fcc0fcc0fcc,0xf0c00000f0c00000,0xffcc0f0cffcc0f0c,0x30f0f00030f0f0,0xf0fc0000f0fc0000,0xfcf00000fcf0000,0xf030f0f0f030f0f0,0xf0300000f0300000,0xfcf00cc0fcf00cc,0xeafaeafaeafaeafa,0xf3f03300f3f03300,0xee00aa00ee00aa00,0xcf000f00cf000f00,0xf0c0f000f0c0f000],[0xf00cfcc0f00cfcc,0xeaeafafaeaeafafa,0xf030f000f030f000,0x30f000f030f000f0,0xeccceccceccceccc,0x4ccc4ccc4ccc4ccc,0x2aaa2aaa2aaa2aaa,0xfccc0000fccc0000,0xaaaafaaaaaaafaaa,0xaaaa0aaaaaaa0aaa,0xccccfcccccccfccc,0xcccc0ccccccc0ccc,0xfff0f000fff0f00,0xf0fff000f0fff000,0x222a222a222a222a,0xc00cccc0c00cccc],[0xf0fff000f0fff00,0xf0f0ff00f0f0ff00,0xececccccececcccc,0x4c4ccccc4c4ccccc,0xffa0ff00ffa0ff00,0x5f00ff005f00ff00,0xfa00aa00fa00aa,0xf5005500f5005500,0xff50ff00ff50ff00,0x2a2aaaaa2a2aaaaa,0xffc0ff00ffc0ff00,0x3f00ff003f00ff00,0xff30ff00ff30ff00,0xcf00ff00cf00ff00,0xaa0aaaaaaa0aaaaa,0xccfcccccccfccccc],[0xa0aa00aaa0aa00aa,0x3300333033003330,0xaafafafaaafafafa,0xffff0000ffff00,0xfafafaaafafafaaa,0xfcf0fcfcfcf0fcfc,0x7070707070707070,0xff88ff88ff88ff88,0x7700770077007700,0x7777000077770000,0x4040404040404040,0x4400440044004400,0xff44ff44ff44ff44,0x44004400440044,0xbb00bb00bb00bb00,0x4444000044440000],[0xbbbb0000bbbb0000,0x4c4c4c4c4c4c4c4c,0xffa0ffa0ffa0ffa0,0x5f005f005f005f00,0x5f5f00005f5f0000,0xc8c8c8c8c8c8c8c8,0xfa00fa00fa00fa,0xfafa0000fafa,0xcececececececece,0xffff0a0affff0a0a,0x8c8c8c8c8c8c8c8c,0xff50ff50ff50ff50,0x50005000500050,0xaf00af00af00af00,0xafaf0000afaf0000,0xcc88cc88cc88cc88],[0xf0a0f0a0f0a0f0a0,0xffaa0000ffaa0000,0x55000000550000,0xcc44cc44cc44cc44,0xff550000ff550000,0x88cc88cc88cc88cc,0xa0f0a0f0a0f0a0f0,0x5500000055000000,0xcccc8888cccc8888,0xf0f0a0a0f0f0a0a0,0xcccc4444cccc4444,0xf0f05050f0f05050,0x8888cccc8888cccc,0xffc0ffc0ffc0ffc0,0x3f003f003f003f00,0x3f3f00003f3f0000],[0x5454545454545454,0xfcfc0000fcfc,0xaeaeaeaeaeaeaeae,0xff0cff0cff0cff0c,0xf300f300f300f300,0xffff0c0cffff0c0c,0xbabababababababa,0xcfcf0000cfcf0000,0x5544554455445544,0xaaeeaaeeaaeeaaee,0xf0fcf0fcf0fcf0fc,0xcc000000cc0000,0xff330000ff330000,0xbbaabbaabbaabbaa,0xc0f0c0f0c0f0c0f0,0xccff0000ccff0000],[0xeeeeaaaaeeeeaaaa,0x5555444455554444,0xaaaaeeeeaaaaeeee,0xbbbbaaaabbbbaaaa,0x5550555055505550,0x3330333033303330,0xfff00000fff0,0xff0f0000ff0f0000,0xafaaafaaafaaafaa,0xc0ccc0ccc0ccc0cc,0xffff0f00ffff0f00,0xa0a00000a0a00000,0x3030000030300000,0x5555505055555050,0xccccc0c0ccccc0c0,0xff00f000ff00f000],[0xff00f000ff00f0,0xccccfcfcccccfcfc,0xafafaaaaafafaaaa,0xc0c0ccccc0c0cccc,0xff0fff00ff0fff00,0xffaaaaaaffaaaaaa,0x5555550055555500,0xaaaaffaaaaaaffaa,0xaaffaaaaaaffaaaa,0xc0c0c0c0c0c0c0c,0xfffff0f0fffff0f0]]
def s14_P_3 : List (List Nat) := []
def s14_d_3 : List (List Nat) := decS s14_W 4 [0x9c5dd9443919b5d4,0x9113d4d5d0dc1401,929]
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 4 = s14_d_3.length := by decide +kernel
def s14_P_4 : List (List Nat) := [[22,23,24,18,12,25,14]]
def s14_d_4 : List (List Nat) := decS s14_W 44 [0xe5d195401921d295,0x95401921dd954390,0x2398c99539019dcd,0x199954239f5d354,0xdad5439691935439,0x40193c5d5401921d,0xd019154391906d35,0x11c540191ead54d5,0x1503a19dc1543a19,0x19113dd954019b5d,0x11cc1d5401919c50,0xd1f9520991aa5519,0x1aa5202c1aa52016,0x536d03126d52060d,0x3956d9955a03146d,0x510a56b0492a1542,0x5956b5159c95231d,0x1556971595a96b01,0x56b049159503a497,0x971e1d5049d1d159,0x23d315fa06931556,0xd69315023d314fa0,0x70d150f1d3185033,0xfad566d031850649,39389553101201]
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 4) (nx := s14_x_3) (decH s14_P_4 13 [0x4350254321160]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 44 = s14_d_4.length := by decide +kernel
def s14_P_5 : List (List Nat) := [[13,18,16,12,14,15,53,28,52,27,5,43,17,61]]
def s14_d_5_0 : List (List Nat) := decS s14_W 250 [0x9019d95439019295,0x98c3623903cd9543,0x642398c3e9642a93,0x390193642019321d,0x1d54390193e964a9,0x439019dc36401932,0x79996439019343d6,0x64239053d3642390,0x4076d34423969793,0x9dc2a164076d1935,0x1540192a143d6401,0x640b91929540da19,0x5191295401911c29,0x7912962fa0579160,0x1915403a19150549,0x9640b919d9540e5d,0x19dc1d95401911cd,0x8c991605191d950,0x311c5420f5d31642,0x19991540191eb525,0xcc1d640691931640,0xd6519311c5401911,0x1906d31640193113,0x191f9540191f9540,0x317b6286d0531605,0x17b6053187b60549,0x50bd317b686d053,0x3d1bd316203c1eb5,0x162063d312bd6206,0x2a9031aa64203bd3,0x57999162031aae96,0x7931620553d31620,0x962049791f962569,0x204931aa6207918f,0x31aafb65a2031aa6,0xaa4bd620318aa620,0xd65bd2031aa62031,0x6d031aa62031aa26,0x46d620579173d623,0x65a0497931620531,0x56bd316205792c1,0x6d3162057960d162,0xbd64207919c62051,0x6420318bd6420317,0x5319bd62541d318,0x31abd6283d031862,0x1d162551d1f95205,0x625351d186254935,0x4914a2962fa0514a,0x9371642031bbd605,0x316493d037164396,0x31b3da3d62cbd8b0,0x96d628b03dbd1620,0x42031a6d642391a3,0x1a6d64239080d996,0x4239693c3d642099,0xbd03162396949316,0x96469371896293de,0x531898c9621a5318,0x6931896205991896,0x18965a0493189625,0x42b6d1a38962052c,0x910cd6420fbd9916,0x642d3d6938964209,0xb5361d5269493189,0x31d6d62053c6d529,0x318620531d6d6406,0x207a90da3d502d05,0x2cd6207a90d1cd36,0x2057af95207a90d3,0x57a386205497a36,0x2053ec86203cd342,0x26b052a1625310a5,0xfc09915054972a16,0x14cd612d05493164,0xb9540696c3162053,0x4231d010a64231d0,0x710a596231d05716,0x59c95407159ba625,0x1596426b01596571,0x16057159e96a9057,0x626b051596203a57,0x4971596205159e6d,0x71596057159fb605,0x6d6531598c964069,0x620599159620531f,0x3a4931625693159,0x15cdf96203a31862,0xf96207d051596205,0x201598f962049159,0x15973d620517d316,0x5965a04931596205,0x6205319c6205d1d1,0x420dab952052c159,0x205b9295406b9295,0x25b930a546b930a5,0x540b9ab420b9a0d4,0xb9e3dd954203ab9,0x5b9d95406b9d952,0x5b9f95406b9eb52,0x5da7162530a3b52,0x4c310a52fa053162,0x5310a620510af962,0xf95200d510a526cd,0xd5205127d52510a,0x715207110d50671a,0xab5407137d52022d,0xd71640f3d7150571,0x15403a6716403a04,0xd504971d95a903a7,0x56b0531c96067147,0x505693716a96b031,0xd56b049315569371,0xd604971f950571b0,0x69493716406971e1,0x3110d6205317cd60,0xd8620533d3162049,0x2022d49316203110,0xa0563162022d3186,0x531c960563114d6f,0x31296fa031e95fa0,0x1fb5569312950569,0xd5fa0531b0d6fa03,0x533d312960493114,0xc0d8606949312960,0xd86257d053162031,0xb605318ab6203167,0x3a3124d657d0531a,0x31620f1d49316a90,0x532d053186205f1d,0x20534d31632d0318,0x42019cd542038cd5,0xd06493162031acd5,0xa31ba62031bcd520,0x8f96266d05316201,0xd15056360d160631,0x5d0d069631640670,0x1a534b60670d109,0x4b8c962054934b62,0x53bb620534b86053,0xb86053bb8c96201a,132411]
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 44) (nx := s14_x_4) (decH s14_P_5 491 [0x10f13710f610f131,0xf09a10f1313910f8,0xfe10fd10f713610,0xf10f1910f3810f61,0x3b00f70a10f020f7,0x1b00fd10f093109,0x1341011901010119,0x1210151010105150,0x20f3410132021212,0x13420f320f1220f1,0x220f520f23710f23,0xf220f0121012323,0x2420f3232120132,0x2421620f23910f2,0x212410410902a10f,0xf3102720f0370103,0x4820f10151210d10,0x620f10121212820f,0x120241210020f302,0x20f2920f10130242,0x202a20f324323139,0x19c20f41c20f2941,0x20f12d20fd20f291,0x20f132920e20f23e,0x4131720f3a20f2c,0x193b00f70f20f312,0x1010101010101042,0x390030f101030f20,85833457083617794,0xf1230f01041130f,0x1630f6081330f033,0x630f1601310f230f,0x730f202068208840,0x21010101010730f1,81347526728425729,72340172838076705,0x1210121012120121,0x1012101040201210,0x2660360160101012,0x330f0230f2010460,0x30f2830f02801202,0xf046020120630f0,0x410f930f05930f83,0xf0b30fa30f930f3,0x49490c30f3b30f41,0x510f1e30f0154935,0x9e30f0f30f1f30f0,207129612035]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := decS s14_W 39 [0x3177d86403177d86,0x53cb8620535c8605,0x9918520d05318620,0x570d152069318620,0x19c620580d991620,0x62d3d56931620599,0xd569316256931c3d,0x186256931e1d6287,0xd0560d1697d053,0x31ccd505318b0d62,0x18544d05318642d5,0x520a7d18f9644d03,0x493d1d152031b7d,0xdcd2c165a031b7d5,0xc1852052c19c6205,0xa99152054d315202,0x316201a54d316201,0x1621a69315201a69,0x80d19c6206954d3,0x991642056d991642,0xde3d99164080d19,0xd16420991ecd6208,69245436]
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 44) (nx := s14_x_4) (decH s14_P_5 55 [0x40f239030202020,0x410f0120830f2020,0x2020249b30f3140f,0x20202920202730f0,0x202f20f0720f303,2]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ s14_d_5_1)
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append s14_l_5_0 s14_l_5_1)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 289 = s14_d_5.length := by decide +kernel
def s14_P_6 : List (List Nat) := [[13,18,16,12,14,5,6,15,4,20,7,17,8,10,9,11],[145,3,171,198,121,161,41,214,228,22,24,36,43,56,77,124],[148,155,157,159,160,163,170,172,177,181,184,185,197,209,218,219],[232,235,236,239,258,278]]
def s14_d_6_0 : List (List Nat) := decS s14_W 159 [0x7929620531e0d87,0x354239079d964239,0x9364207a3542398c,0x3643901935423901,0x723903c35423903c,0x793e9742a9390793,0x354207964d542390,0x420193ac6452d079,0x203c3ac540193ac5,0x4079290b5420b935,0x20192a16401930b5,0xda791640192a154,0x7912964019129542,0x7916205791296406,0xd9540191d954203a,0x16205791d96203c1,0x7200dd315420c7d3,0x8c31e9742a908c31,0x11c7420b91936420,0x16420311c6420193,0x6401931c96406193,0x2019310962051931,0x1931e964a9019316,0xc7d31640b9193540,0x3164019311c64019,0x40193143d64019dc,0x5051931540519316,0x420d7d3160193109,0x205317b6406317b6,0x5317b640d7d317b6,0x317b09505317b540,0x63c31620311dd50,0x63d315203c31c962,0x91eb620631e7d620,0xba7420312dd64207,0x4203dd3164207931,0x791f964205791f97,0x1aa6420531aa7420,0x972a905793174203,0x5791f962057931e,0x2031aa520531aa62,0x5793172054979317,0x872057931fb75a20,0x6204dd3152057931,0x2053d31642079991,0xdd31642069793174,0x31642641d3164205,0x162541d31542541d,0x4206dd316474d063,0x9062d3674d205316,0xd31640662d316423,0x642390f7d3620562,0x283d0316427dd031,0x31bc87283d053164,0xaa0d525351d15205,0x296420da14a62014,0x520514a29640614a,0x4203a14a64014aab,0x514af9620514ad96,0x4a8720549314a720,0x52053130d8720531,0x390308d64239040d,0x90318d642034b542,0x81d64239071d5423,0x42390384d6423903,0x3128d642037128d7,0xd742390394d17420,0x4d037164239031a4,0x90371728b037164b,0x164390371e974a93,0xb4d031296428dd03,0x36a1728b0312964,0x96429dd03162a939,0x42031b3d628b031d,0xb031ea61b28b0316,0x31628b031a3d628,0x28b031b3d6add28b,0x391a31642bdd0316,0x3991742cdd031642,0x1642390991642390,0x4293d03164239693,0x2d03716452d038a5,0x716472d03ddd1647,0x42038d37172c4d03,0x348d1642038d316,0xd189742031edd642,0x203189a4d7420394,0x89e974a903718974,0x2a9036a189740371,0x189ba74204931897,16899]
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 289) (nx := s14_x_5) (decH s14_P_6 1123 [0x131010a313131310,0xf131011a5710f313,0xa313101a10f5910,0xc10f10169b10f131,0xe10f710f0a1d10f5,0x6911a51020f5f10f,0x5695691a16956915,0xf10c10f690910f31,0xa10f3320f220f120,0xa0101510169d10f0,0xf513153131310312,0x151515151312a520,0x404504145404010,0xf13134101031041,0x40820f741720f062,0x20f120ad9820f313,0x13c20f1343413a3a,0xf31341d20f3a3434,0x20ff20f310105e20,0x5130f12710f030fe,0x413131a330f230f,0x5164121741330f31,0x430f5202910f012,0x970102a10f0530f1,0xa20f41010141010d,0x630f212120212412,0x1202121730f74141,0x2124121010102134,0x1010120630f1213a,0x35053c10f013104,0x930f124a01320253,0x30fd9102503d10f0,0x121730f741412100,0x4120213a30f41212,0x4b30f212130fa20f,0x620f735f10f20121,0x4a0252c30f1230f2,0x20f35020f2d30f12,0x21e30f2124125257,0xf30f3a414151330f,72340392228622098,0x40f140f012040f01,0x340f010103101712,0xf71241515101440f,0x1012504121012540,0x10101740f640f010,0x1730f0410101710,0x840f12012021540f,0x9024101313102023,0x2510165e30f04131,0xf230a40f5940f120,0x40f10b40f1020940,0x1311910a40f235ac,0xe40f51f30f216104,0xf050f512021f40f,0xf450f1350f250f15,0x850f4750f650f550,0xf2950f12d20fe40f,0xf23a50f0140f050,0xb50f4a50f102015,0x410250f235ac50f1,0xf2f40fe50f12d50f,0x545131515240f350,0x95430ff50f03120f,0x220fb40f3654a052,0xf075060f1530f350,0x530f310320f31c40,0x415a360930f160f1,0x1313101513134123,0x101010260f319134,0x41310131360f0190,0x3131312012412413,0x231460f19313131,0x60f82460f31560f2,0x860f0760f660f412,0x1960f34010431351,0x34010105104a60f3,0x50660f4101043101,0xa60f01760f892040,0x34310410860f8014,0x3431313131313434,0x2021410131513414,0x23132b60f1031414,0x2134121213410201,0xf52023504212121,0x131317325d60f0c6,0x13250409132e60f3,0x3836237313131313,0x1232121028152495,0x6492323f60f60212,0xf60f281070f52312,0x538170f531249528,0x20f3138385353838,0x70f365050270f101,0x93470f2903293293,0xf339570f320f362,0xf10103639670fc6,0x313101770f3393d6,0x3131213131312131,0x3410134031313121,0x4243431213131531,0x3870f43430413101,49]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := decS s14_W 178 [0x3189c96263189096,0x8909642031898725,0x972a905318972531,0x53189ea71b205318,0x18972053189e9720,0x5a20531897205493,0x3189872053189fb7,0x9742091d31897205,0x21a318964201a318,0x9189642039918974,0x9642069318974209,0x49a2040d54269318,0x540d16420640d16,0xd109520540d1542,0xf0d642061f0d6204,0x952051f0d542051,0x64263161d6201f0d,0x253161d54253161d,0xa2053ca64203c6d5,0x937ca6420b93ca69,0x3164250d03ca640b,0x6429b03ca64258d0,0x9b053ca6258d0531,0x31ba749a06493172,0x6420531d4d749a06,0x2054931742031d4d,0x1d4d69a20531879a,0x1095420fdd152053,0xb520538a0b6268d3,0x64278d031640b930,0x53180b7278d0531,0x311ed642010ed52,0x531640638ae4d642,0x620538a82d622ed0,0x20571d15420671d1,0x61a1d62071d1095,0xa1d0952051a1d542,0xf4d6420313ed6201,0x3162531f4d542631,0x64204ed316405d06,0x36a181d605d20531,0x181d64063181d620,0xc64205ed3162053,0x6426ed0316420b93,0x35c0c54250d030c,0x3188d74207ed3162,0x1874203188d64206,0x298d0531692d2053,0x8ed31620531a8d6,0x63164209ed31642,0x316420aed316402d,0x6415d0631602d205,0xb8d6317215d0531,0x8b1d7420b8d31642,0x3162531c8d520531,0x6d8d205316420bed,0x53184d642031ced,0x90d315420e8d3162,0xd364207ae8d3620,0x5207a90d354207a9,0x42067a36207a3ded,0x52057a3542057a36,0x642063ec6207a309,0x952053ec542053ec,0xa6420f8d35203ec0,0x52053a2d16420310,0x64203fed5eed2031,0x20531c1d6420da31,0x420b92a542009d35,0x20572a1640672a16,0x4932a172052a1f96,0x31620532a187205,0x164fc031e964a9fc,0xc0311fd64fc0fd03,0x31642b2d099164f,0x16412d06316422fd,0x206c310a712d2053,0x6c31c964066c3164,0xc310962056c31640,0x1e964a906c316206,0x964231d0716406c3,0x6420b9595420b975,0x710a5974207593b,0x159c964067159642,0x1596420571597407,0x5962071590962057,0x6407159e964a9071,0x3159ba7420159eb,0x9c9642025d159642,0x64205159f9725315,0x90531597420159f9,0x53162053159e972a,0x597205159f96203a,0xa205315972054931,0x159872053159fb75,0x59642031f6d62053,0x4206931597420991,0x20b9295420b933b6,0x919376420b930a64,0xb9376406b937640b,517]
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 289) (nx := s14_x_5) (decH s14_P_6 980 [0x3413143b91341343,85903955832448783,0xb70f14b914320134,0xf201d70f341346a,0x91236ae70f4143d7,0x83b9831341a70f3b,0x501403b95f70f35,0xf3293180f080f029,0x80f33936a3931b70,0x3174131380f870f2,0x1512341412325341,0x420420404020413,0x3424193243423454,0xf31580f032480f4,0x1040140701014258,0x1915141342421410,0x131480f421234234,0x780f0131031680f0,0x80f2031021202119,0x4240404341041015,0x1310630780f20240,0x3423131231313613,0x2043151234132041,0x4342342054042040,0x4040204246434342,0x424243424040420,0x3401542430434032,0x2014312141342101,0x9011910201902131,0xf040404042041011,0x4042040204102880,0x1035163880f20140,0x410131213135125,0x1010101012164101,0xa80f10980f101010,0x10101010101b80f0,0x80f0c80f10101010,0x1010f80f101e80fd,0xf01901010101010,0x4179010101510109,0x5904103131079120,0x1010410101010102,83614565069492240,75577066350786831,0x390f01020119d80f,0x95050090fe80f101,0x52025023917a0528,0x923917a025289589,0x57a0290290525203,72346780981069062,0x21690f02590f0101,0x1212121241202121,0x2502025451012079,0xf74890f01020790f,0x70200fa90f070990,72340172838111503,0x8a71990f0407041,73201208822007617,0x710e90f19a010101,0xf410c9a90f1baaa0,0x5a0f4a0f08aca2a0,0x7070741010519a01,0x1ba056a0f05aa070,0x47910101c90f2010,0x217a0f9a01010150,0xaa02020101501010,0x1ba20da9a0f18a0f,0x1da0f0202ea990c9,0xffa0f520ea0fca15,0xf1590f992fa100b0,0x3b0f04a0ffa0f2b0,0x10b03b0f14b0f201,0x1205a0f20da6b0f4,0x57a0f0b0f0ea5ca,0xf09a0f1058a0f05,0x40101da6a0f0179,84191636883181313,0xbb0f01ab0f010101,79658522234590425,0x42b01012120ab0f1,5068820461850642]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := decS s14_W 169 [0x7c420b954db20b95,0xb9e3d36420b9d95,0x6b9354206b93642,0x205b93640b93c954,0x20b93095205b9354,0x6373b642030a3b6,0x20633b6205373b64,0x20533b5420533b64,0x420da7162033b095,0x2057129640671296,0x2053129640631296,0x5d53716435d63716,0x710a723fd0371623,0x10a7463710a64063,0xfd7253710a620537,0x5fd310a7420310a4,0x10a64206310a7420,0xa742310a2b64263,0xa6205310a6420531,0x9625310a5425310,0x42310ac2d620310a,0x20317fd64206fd35,0x420127d542099154,0x2019d7164db06716,0x71a0d5db2057164,0xc2057167c4067162,0x71ab542029d7167,0x671d964203a7164,0x9071d9520571d964,0x671eb64d2d06716a,0x371ba64049371640,0x6371096056371640,0x640637164037bb50,0x624c0371605371c9,0x6a9053716426b031,0x626b0531605371e9,0xd0571620531e6d,0x549371620571f962,0x205371605371fb60,0x45d37164208fd316,0x319fd64069371640,0xa0d655d206316420,0xd720afd31520631,0x4203110d64205311,0x53187db20549317,0x10d52053110d6db2,0xcfd5bfd203152031,0x12962022d3152031,0x205da312972dfd03,0xa31efd7420da15b6,0x3164205da317420d,0x1620da31096205da,0x20515b296420ffd3,0x4931296205631297,0xa29640631ba29740,0x964056312974031b,0x5063129096056312,0x531c9296403bb29,0xfa0531724c031296,0x53129642fa031642,0x12970531e9296a90,0xd62fa053162fa053,0x500e312972053114,0x1296205493129720,0x970531fb29605493,0x4203110e62053182,0x9312964045d31296,0xa15b642020e35406,0x31620515bd964203,0x620515bf96230e05,0x2050e31642040e31,0x1c0d6420631c0d74,0xc0d62531c0d52053,0x642060e3162a9031,0x53149d639d20531,0x36acb52036a1862,0x59d316201a36a162,0x63164203137d6420,0x18740631ab6401d0,0x62053167d67c2053,0x1d05315201d0531,0x60531ab520531ab6,0xf3d316401d059d31,0x31740f3d31ab6420,0x2004d3164203a04d,0x24d64203a3124d74,0x164203a631742031,0x420f1d3162a903a3,0x9d0531632d205316,0xd31642034d631726,0x97204931d9642034,33907485]
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 289) (nx := s14_x_5) (decH s14_P_6 1156 [0xeb0fdb0f01cb0f01,0xf0c0ffb0f030f01,81383630441611548,0xc0f10102011b2101,0x10102a101200c0f2,0x201011c0f2101010,0x1010101202b3c0f1,0x140474314c0f0404,0x20420404c0f40420,0xf035404204204040,0x237013b0707037b0,0x202b23b32102031b,0x217109012a901013,0x412010791204101,0x7010270101210121,0x8a01041010ab0f71,0x24bb0f01018a0102,0x2020201020204c0f,0x207c0f207120201,0x208c0f125921012,0x2010414202020201,0x2024142010599c0f,0x910202bc0f0ac0f1,0x6060313107920107,0xf31201cc0f306030,0xf01010101041dc0,0xf0fc0f3ec0f12cc,0xd0f12041dc0f03cb,0x1010414b31204130,0xb03db0f012d0f010,0xfc93d0f03eb0f014,0x24d0f325d0fc94d0,0xc931060e92030c0f,0x35d0f0e92031c0f2,0x7017d0f01071e90,0x70712302042c0f21,0x2c90f02012502e90,0x410212121212410,0x4145042a04010101,0x8d0f041204101710,0xf10104109a10101,0x2e90f0131210127c,0xf209d0f21212020,0x5b210502aa02599d,0x290f02313ba0206b,0x121cd0f202012a0f,0x90120401218d0f20,0x12ac0f124102ca05,0x21c90106dd0f0120,0x20bc0f8c0f243c0f,0xd0f212092420ed0f,0xa0f390fed0f2021c,0xa0f0206b5b210404,0x2120107910120415,0xc60f301012010410,0xf6a0f01fd0f0870f,0x1010201316b5b0e0,0x10105120101dc0f0,0x3e0f092e0f21e0f0,0x92e0f3212021f920,0x10ec0f12e0f0f91f,0x16e0f5e0f0fc0f15,0x31013b0913707010,0x5923b1020207010,0x2cc0f06060303101,0x7040700903702101,0x7e0f121009070093,0x9e0f04031010097b,0x1370701310090431,0xa907030901009009,0x90309ae0f01707,0xb8b0903ae0f09059,0x60fc20f309020239,0xf00900902101319,0x99e0f7e0f0159de,0x93591a9032ee0f1,0x203e0f09a97bab0,0xd20fab090090f0f2,0x4de0f090104a60f,0x131091e0f39b8b09,0x9b8b1f0f03010313,0x2513231010130101,0x5052103105020101,0x6120212060120202,0x2065654022f0f65,0x5202603212506506,0x5022f0f020252012,0xf03120105050504,0xf0f021017102010d,0x2120215f0f24f0f3,72621652114870112,0x5f0f0094b0123f0f,0x102031096f0f04b1,0x1012d0f71012d0f0,0x2021020329903d0f,0x4d0f02021207f0f3,0x97f0f995d0f03299,0xf06039f0f8f0f039,0x9f0f10102bf0faf0,0xf0f0703702020310,0x2cf0f06e909936c,7]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := decS s14_W 180 [0xc031d964203170e6,0x18d96205318d9724,0x79d1542080e35203,0xe316465d06316253,0xe665d20531642090,0x406375d1642031a0,0x6b0e16205375d16,0x389d642061c0e642,0x250d0493174250d0,0xe4d64250d031ba74,0x4206f8d36420385d,0xd0a2d1642063d0e6,0x642d2d031ba742d2,0x63147d62e0e0631,0x31eb7420199deb62,0x34b620531eb62056,0x1c9642063bb64206,0x4931640631862563,0x62064931097a9d20,0x6204931096420318,0x2063f0e61b204931,0x611e164206301e64,0x6317420621e16420,0x316421a63164201a,0x2031bab9d64d0d06,0x31ba097420696317,0xba09642069316206,0x9d62031baea62031,0x164231c9d542631c,0x972563109645a063,0x2091d5316205631f,0x605631865a056316,0x642063cb6420635c,0x635c096420d0631,0x6310972063cb0962,0x962069310962069,0xd063109620d0631,0x611d164203131e6d,0xe031642069916420,0xe2d5420d9d354241,0x420e2d51e5420d9d,0x20534b620534bc96,0x2034b09520534b54,0x2053bb62053bbc96,0x203bb0952053bb54,0x203e9d5205325d16,0x5318c974202c154,0xa531c9740318c964,0x31c97201a5316201,0x975a0531c9620549,0x605318c96205318c,0x4c031ea61b24c031,0x318624c03161e62,0x2b61ba90312b624c,0x74209912b6421a31,0x9b531096429b0318,0x31ea71b29b053172,0x1642f9d031629b05,0x40531b0d6442d053,0x5a20531620531f96,0x53180975aa90315,0x30ad187253180962,0x31864201a3187420,0x1809620531861b20,0x535c520318e96203,0x53f2d162053cb520,0x531620d20531620,0x5d6205311ad62d0d,0x16253195d5205319,0x2053171e620532ad,0x1e0531620533ad16,0x53991620511d1528,0x569316205991520,0x20591e1525693152,0x1e2053162051a1e5,0xb0531720531c1e6b,0x31629b0531875a29,0x620531d1e62f9d05,0xe1e0531697d20531,0x531620531882d72,0xd35205348d16f1e2,0x316205302e520509,0x62053122e612e205,0xd05317203a5d18,0x316200d0531875a2,0xd642d05315242d05,0x70531b0d520531b0,0xd205316203a531f9,0x31f96207d0531644,0xf96205318f972049,0x1632e20531620318,0x2053173d620542e3,0xa0493155a2049316,0x2031862053d1d165,0x5352e52053e9d55a,0x532c1620562e1520,0x318fb62052c1520,0x72e8720530ad1872,0x205a7d318720531]
theorem s14_l_6_3 : LevelN true s14_T 6 s14_d_6_3 := levelStep_fast (nl := 289) (nx := s14_x_5) (decH s14_P_6 1181 [0xaf0f201031310101,0x7365bf0fea01706,81082462805295361,0x2043234120121071,0x2313142df0f14140,0x410201012df0f13,0x2012ef0f7101402,0x717d0f0102120102,0x121205012121ef0f,81350670662242320,0xff0f203820712012,0x8062038001f06020,0x320101f20360360,0x203102040204102,0x202032020328bb02,0x321060bbff0f2890,0xb101f20320606060,0x9062020373100f0b,0xb20301f203106204,0x4925012313401f07,0x1f2121202067b212,0x101828401f212150,0x49601f014010410,0x340101031339001f,0x36010701f2601040,0x49801f0339001f0,0x203401032701f01,0x4903206203102032,0xf043131013101012,0x101b01f01a01f901,0x101c01fa01f01010,0x1f04019d01f0103,0xf01f01904010404e,0x1079101205045404,0x8032011f02060313,0x138020d01f901f80,0x1f28905010b9813,0x80349260805919a,0x8920f01fc01f8901,0x2020e01fb01f111f,0x9037a0f80a70f801,0x201010102810324,0x2072032802817313,0x202620203270203,0x1023525432023131,0x1010325201211914,0x6034926030101010,0x2411f311f211f490,0x280132320320260,0x1010313202060202,0xf208360320820259,72623616253952257,0x1f0190401211f069,0x11f0301010510431,0x960603902411f017,0xfa10632020202033,0x2560360603204313,0x5028010313050251,0x2313050505101050,0xf03142012492501,0xf290600b10603b4,0x70f293603811f09a,0x511f60911f29063b,0x10106a3931313202,0x60101068b5bda390,0xfa11f1905a3202cb,0xb06d11fc11f03b11,0x42042341620269b6,0x4101914234242420,0x1190313123119341,0x4102e11f04341903,0x212031e11f201423,0x3420412016123121,0x201201202026260,0x262022f0f0202402,0xf260a910f11f1020,0x121f125101201021,0x21f009dd0f012a90,0x5109ee0f0dd0f10,0x2321f221f060301,0xa0f0103109f0f101,0x4e40fab99060202e,0x20106ed0ffa0f020,0x21fea0f91601221f,0xb0f0f40f60421f43,0x42012121201401f0,0xf02850f0fa106191,0x50f320521f2032b0,0xf063d70f510f360a,0xf6ab621f03b0f510,81135372509128481,0x2060621f24b0f025,0x3142042041201020,0x90600b10603b50f0,0x293603821f06b0f2,0xf60921f29063e70f,0xba21f0521f202a21,0xf9421f021320202c]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := decS s14_W 39 [0x360d16205360d187,0xd15201a53187205,0x952011d10954207,0x952035ccb520991,0x52015ad095204ad1,0x4adcb095203f2dcb,0x109520cb5ad09520,0x1620182e0952070d,0x5420392e542017d3,0x2a90693162a90991,0x31a2e52a9091d316,0x1742b2e091d31720,0xa3196d742b6d01a3,0x964201a493174201,0x620991ea5201a31e,0x6911d16206931ea,0x9916426ad0991642,0x916420319c642069,0x2c2e0991642080d9,0x693174209919c64,0x4206931c3d742d3d,0x1e1d74287d069317,0x206949316420693]
theorem s14_l_6_4 : LevelN true s14_T 6 s14_d_6_4 := levelStep_fast (nl := 289) (nx := s14_x_5) (decH s14_P_6 217 [0x1a9d50f03100921,0x1f090310ff11f051,0xf601f03028202050,0x4151514036051711,0x4343454504504540,0x351801f03711f05,0x20203606036031fa,0xf13231320b21f320,0x31170f3138313f70,0xb21fd21fc21f02bb,0x3c21f03f21fe21f,0xf21fe21fb21f031f,0x603606036060303,0xb029f50f0293136,0x231f131f03370f03,0x31f4a0331f180f29,0x290531f29811f364,0xf631f306297a0290,0x11f029131f029180,0x3136a11f3280f139,0x9c11f010b11f570f,0x1ffd0f01790f0603,0xf0e0f380f670fd1,833055]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := ((((s14_d_6_0 ++ s14_d_6_1) ++ s14_d_6_2) ++ s14_d_6_3) ++ s14_d_6_4)
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_0 s14_l_6_1) s14_l_6_2) s14_l_6_3) s14_l_6_4)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 725 = s14_d_6.length := by decide +kernel
def s14_P_7 : List (List Nat) := [[18,13,12,14,6,16,5,1,9,2,15,0,8,4,3,10],[7,379,562,26,38,134,296,300,380,401,422,434,561,574,184,344],[377,378,557,572,580,582,591,615,141,174,179,297,301,353,417,461],[526,563,634,635,642,698,714]]
def s14_d_7_0 : List (List Nat) := decS s14_W 62 [0x2031d2e6420314a6,0x31f2e64e2e203164,0xe0d74203103e6420,0x420531e0d7420631,0x1e0d09620531e0d6,0x3ac6423907936203,0xb649a20793642079,0x420792a164207930,0x791d96420791296,0x193164208c31642,0x20317b6401931542,0x4203c31640317b54,0x72031e7d5203c315,0x7931c9742067931,0x7931642057931742,0x9317207931096205,0x4207931e9742a907,0x4d2031642041d316,0x7d31642062d31647,0xbc6423903bc6420f,0x7420631bc749a203,0x20531bc6420531bc,0x3113e62031bc096,0x123e6420351d1642,0x3e6433e203164203,0x6420353e16420314,0x20373e164203163e,0x14a5964202a14a64,0xa2964db2014a6420,0x967c42014a642014,0x4206314a742014ad,0x5314a64205314a7,0x3183e620314a0962,0x2031642031896420,18750]
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 725) (nx := s14_x_6) (decH s14_P_7 748 [0x202310310201010,0x2010101012020202,0x1010303101031010,0xf17910303030320,0x10f710f023601361,0xfc10fb10fa9910f8,0xf6f10f01e10fd10,0x620220f10120f02,0x20520f6420f320f,0x3720f13131b90101,0x2023029063820f1,0x20f20921a20f920f,0xf209720f710f21b,0xf6e20fd20f209c2,0x6030f262810f62f2,0x910fa90230f2130f,0xf080430f401330f,0x31b9730f0630f653,0x820f1310320fb10f,0xc20f2920f0920920,0x30f830f0330f5209,0x30f10a30f5451459,0x30f5d30f1c30f50b,0xf3040f03f30f16e,0xf096420fc10f082,0xf0140f030fa20fc2,0x540f440f6340f240,0x40f20123740f640f,0xf01a40f20940f18,0x1d40fc40f09231b4,0x30f609d10f63e40f,0x6464645156146041,0xf09030520fe10f3,0x464f40f60430f413,0x3250f8150f3050f6,0xf1930301350f092,0x90330f19d20f2045,0x940fa30f190550f1,0x19010350f10050f5,0xf0101023010650f1,0xb30f10230201750,0x50f850f0130150f1,0xfa50f04230f6029,0x46c40f10540f5b5,0x6c50f06019119108,0xe20fe50f3030d50f,0xf060ff50f0430f4,0xf6d40fa40f640fc3,0x460f360f260f160,0x30f023060560f686,0xf10f60e40f1740fd,0x596530f212126121,79116931955777862,0xf616660f102c50f,0x12020f62860f0176,0x6f30f16396630f26,0x1960f0290d50f24,0x2c60fb60fa60f024,0x9f60f20e60fd60f1,0xf20960f2092070f2,0x42046370f270f170,0x20201370f070f02,0x7960f190470f1902,0x30170fd60f2a60f0,0x7040570f79020130,0x2623040802b60f0,0xc60f0704670f0202,0xf2792303270ff60f,0x101a930206020770,0x101b90870f606013,0x3131329320102310,0x3070131329606106,0x970f101630610101,0xfb70f2121a70f229,0xf229d70f1060c70,72922976008410855,0x7313010b70f10101,0xf70f10101303016,0x303870f073030101,0x80f180f1c70f080f,72340172838404354,539172914]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := decS s14_W 68 [0x31b3e642031a3e6,0x30d742037130d742,0x42053130d7420631,0x130d0962053130d6,0x38a6423903ca6203,0xc64239030c642390,0x4203c3e16423903c,0x9031297423903717,0xd974239036a17423,0x42b4d03164239031,0x28b031642031d3e6,0x2031e3e528b03154,0x39031742a9390317,0x974239031ea71b42,0x420f3e154239031e,0x2064d15420364d16,0x2d0315452d203164,0xd03154272d031645,0xd031604e20315472,0xaac62c4d031542c4,0xc74203ccac642038,0x4203114e6420371a,0x4e203164203185d6,0x44e164203134e642,0xe16420317ad64203,0x7420371897420354,0x36a1897420318929,0x8974203189d97420,0x4203189c97420631,0x531896420531897,0x8909642031890972,0x9742a90318972031,0x3189ea71b420318,0xd154203189e9742,0xd542031f0d64204,0xa64203161d64201f,0x64203108d6420318,0x20371ca749a203ca,17237658212]
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 725) (nx := s14_x_6) (decH s14_P_7 891 [0x212302020202020,0x2020203206202023,0x303202032023020,0x2303030303202023,0xf3236023380f279,0x3c90231580f3048,0x980f880f3201780f,73086801480386608,0x20303010101a902,0xf2fac80fb80f0101,0xf50202009010e80,0x90f010090f5010f8,0x390f0202023290f1,0x490f20202710f32,0x60101063030590f2,0x30690f64015062fa,0x810f32790f020206,0x203890f20202032,0xf190119015020202,0x452457525490ff80,0x4202032712171c92,0xf40452501404030,0xfa90f990f424789,0xc90f0403030303b9,0xfd90f47590f090f,0x92f10f71023178e9,0x2fa6161202325925,0x592459690f2190f0,0x6023269269624592,0x90f269a90f269269,0xa0f49206320269f,0x9249621a0f492492,0x320b90f249249624,0xf39203a0f2a0f202,0xf25a0f3923924a0,0x290f616123923902,0x9027092924392392,0x9120f60101120f02,0x9171296a0f217102,0x12027106a0f220f2,0xa0f0292767a0f202,0x9276271082927628,0xa0f2027029a0f602,0xfaa0f20608020206,0x7a0f210100901ba0,0x60620202309a0f21,0xc923204020301013,0xf420234523032020,0x3023da0f42340ca0,0xf20b023031031030,0x1b0f0b0f02020fa0,0x3602020231020203,0x2b0f0620b0236510,0x230202320206036,0xb0f21b0230310303,0x2023035b0f20204,0x102306b0f2020231,0x207b0f1b23030303,0xb0fab0f9b0f05a20,0x5a303030303cb0fb,0xc0ffb0feb0fdb0f,0x3202020230326b0f,0x32025a303205a202,0x2432402161595b0f,0xb2b0f20b0f00b259,0x32020266929b0f01,0x201c0fab0f669232,0x493c0f2c0f206023,0x2020232bb0f64926,0xf6c0f205c0f4c0f,0xf1b0f2392161397c,0xf098c0f480f29cb0,0xf2bc0fac0f029c0,0xf291363131320cc,0xd0f1fc0fec0f31dc,0xd0f3243203293230,0x20202023d0f2d0f1,0xc0f12426580f2346,0x915d0f2314d0f28,0x32136d0f12310930,0x237d0f6309635231,221971]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := decS s14_W 64 [0x631ca74031ca296,0x31ca6420531ca742,0x38a62031ca096205,0x17420364e1649a20,0x649a0631649a2063,0x2074e31649a031c9,0x20531649a2053174,0x203169a20310969a,0xe164203194e6484e,0x642068d3164203a4,0x4b4e2031649a2031,0x3710b642038a0b6,0x6310b74031290b64,0x10b64205310b7420,0x4e620310b0962053,0x642031d4e642031c,0x20318d1642031e4e,0x6a18a74203718a74,0x8a64206318a74203,0xa740318ac9640631,0x6205318a64205318,0x42071d1520318a09,0x201a1d542031a1d6,0xd2031642031f4d64,0x1cc64203181d6405,0xc64203710c74203,0x720310cd962036a1,0x205310c64206310c,0x3f4e1620310c096,0x531692d420631742,0x1642005e31692d20,0x42031a8d64298d03,0x25e316420315e16,0xd0316402d2031642,0xd72036a1b1d64215,1107702193]
theorem s14_l_7_2 : LevelN true s14_T 7 s14_d_7_2 := levelStep_fast (nl := 725) (nx := s14_x_6) (decH s14_P_7 624 [0xdc0f9c0f32309632,0x8d0f5201d0f37307,0xf5ec0fac0f323193,0x38322d0f373429d0,0xf3525623ad0f794,0xf3734bd0ffc0fbc,0x23525d0fcd0f303d,0x323030d0fcc0f63,0x310210101b901072,0xed0f1dd0f310101,0x2101014017017102,0x1310e0ffd0f04151,0xe0f1e0f15d0f0804,0x120210133e0f0402,0x31024e0f00912414,0x1314317363131329,0x24141202105e0f13,0x63136e0f12104d0f,0x312309136137e0f1,0xf79310121030720f,0x13123438313418e0,0x16e0f30349e0f320,0xe0f376313ae0f179,0x2020c9201201215,0xf12090780f20202,0x242410ce0f202be,0x1910102023012032,72341285771501829,0x7020201902027032,0x20102292052de0f0,0x2020202040802020,0xffe0f0304ee0f05,0x80f010201020526e,0x1f0f4020f0f09298,0x913631313242f0f2,0xf0f14f0f4313f0f2,0x3730316f0f383245,0x9f0f1238f0f47f0f,0xf0f231bf0f20af0f,0xf0fcf0f23980f206,0xff0f5206020ef0fd,0x23001f1213109312,0x36cf0f3096321313,0xf32323096363636,0xf0f52101f53f0f0f,0xdf0f9f0f27f0f376,0x1f0f3251353201f5,0xfbf0f8f0f3474f0f,0xf63301f635234ef0,81082601132061424,0x601f501f401f151,0xf801f03701f14101,0xf12808701401f901,0xa01f201801f20401,0xb01f3631313901f1,0x1fc01f1283138731,0xf10b01f1e01f20d0,0x1f3136136011ff01,0x1f23b01f5211f11,13155369468]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := decS s14_W 65 [0x3135e620531b1d6,0x2031642031c8d642,0xcc74203184d64d8d,0x6420631cc7420371,0x2031cc09620531cc,0x207a32a64207a316,0x2032aec64207a354,0x203a2d164203ec54,0x31c1d6445e203164,0x5d164203155e6420,0x164203165e64203a,0x74202a15b642072a,0x20532a17420632a1,0x32a109620532a164,0xc03164203175e620,0x318ad64fc031542f,0xd031640318ad5420,0x85e529ad0315429a,0x742a9b2d03172031,0x395e1642b2d031e9,0x2031642032a16420,0x31542b5e03164a5e,0x1542aad0316c5e20,0x64203d5e162aad03,0x4206c316412d2031,0x2071596420e5e316,0x159c974206315974,0x5964205315974203,0x9720315909620531,0x3159e9742a90315,0xb9316420b9371742,0xb935420b9376420,0x373b64203713b742,0x7129642033b5420,0xd037174203129642,16949]
theorem s14_l_7_3 : LevelN true s14_T 7 s14_d_7_3 := levelStep_fast (nl := 725) (nx := s14_x_6) (decH s14_P_7 826 [0x1f141011fe01f303,0x1f60720820120331,0x206611f20511f141,0x20811f26a80f711f,0x501010206101260,0x251010202020201,0x4811f611f411f047,85603990188983584,0x80a11f401911f013,0x1f01010101029010,0x11f1d11fc11f01b1,0x121f021f01f11f0e,0x910101a9010221f1,0x521f421f0321f102,0x912721f1010621f1,0xa21f107102bd9102,0x3b12e9129b21f28,0x4102912e21f10101,0x3f21f10101014161,0x131f031f10109171,0x1321ff11f0101010,0x31f101010101010,0x41601421f021f010,0xf121f01010101080,0xf231f3b2b0804521,0x1010431f331f1131,0x6030101621f221f0,0x5709760303030360,0x3631f16531f14514,0x31f6731f70976030,0x7092317127127128,0x7090306346461476,0x5961670923176464,0x31f16146531f1614,0x6161a31f61613909,0x130130146631f139,0x71210101029a9010,0x7102317171010131,0x1301317101410131,0x1260603036031710,0x3c31f10e9b31f109,0xd31f010965313030,0x31f1e31f545145d9,0x241f5141f1041f5f,0x645156146416341f,0x6109101441f0964,0x130741f3641f541f,0x941f191841f01603,0xf1c41fb41f0a41f1,0x190f41fe41f10d41,0x51e31fb31f191e9,0x190941f190051f19,0x1301d901010151f1,0x10f31f101010251f,0x510180351f10a41f,0x41f551f451f04080,0x6651f0610191191b,0x41fc31f046a0751f,0x1fa51f6c41f951f0,0x6351f0d51fc51fb5,0x616d41f141f01060,0xf16461241f191461,0x51f61651f0119e41,0x161061f0f51f161e,0x751ff41f16341f16,72341805161532176,0x7e0f16d0f0101091,0x3009020201001f0,0xf101294b261f1014,0x61f461f10541f361,0xf1641ff21f0661f5,0x961f861f261f761,0x1f07e0f1040f730f,0x61f1c61fb61f01a6,0x71f1f61fe61f0d,0x131313134b101301,0x741f171f1313b94b,0x471f1329371f271f,0x13771f1671f571f3,0xa7a12261f1871f27,85842760238760232,0x71f101090101d901,0x1f1010910e71f10d,247]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := decS s14_W 63 [0x20310a64203710a7,0x31a4d6420394d164,0x207164db20716420,0x6371742071d967c4,0x371c964063716420,0x537174203712b740,0x3710962053716420,0x3716420371c2d720,0xf5e640371e964a90,0x164db20631742031,0x4db20531742019d3,0xb2031096db205316,0xd20315455d20316d,0x306e162031a0d555,0x312974203716420,0x6420da312974216e,0x4203126e6420da31,97717327312847638,0x3129642063129742,0xb2974031c9296406,0x6420531297420312,0x2031290962053129,0x3129642031c2d297,0xe164031e92964a90,0x6420356e16420346,0x2015bd9642066e31,0x5315b74206315b74,0x5b096205315b6420,0xd642076e3162031,0x6439d2031642031c,0x20636a174203149d,0x36a1642036a12b74,0x6a162036a1096205,0xe62036a1ea62a903,69218694]
theorem s14_l_7_4 : LevelN true s14_T 7 s14_d_7_4 := levelStep_fast (nl := 725) (nx := s14_x_6) (decH s14_P_7 980 [0xf1010109841f1302,0x41f1013171f13361,0x81f281f181f081f8,0xf09d31f101013033,85589582173783169,0x1f0781f681f10101,0x1fb81fa81f981f88,0xf101e81f0d81f1c8,0x1010bfa212912f81,0x14140a141414091f,0x1f10141fa0fe80f2,0x491f391f291f1276,0x12861f10691f591f,0xa91f991f891f791f,0x1f12961f12b91f0a,0xb61f10e91fd91fc9,0x1071191520471f52,0x191095781f681f17,0x561f0151517a391f,0x1503030271f3c61f,0x71f0107095897a10,0x1f91f01181f081fd,0x1f1941f031f00a1f,0xa1f2a1f5b5c91f79,0x1a15a1f3134a1f13,0x1fa41f1013d61f10,0x11a510901009107a,0x1881f0101308a1f5,0x1f52e61f10101519,0x419a1f5151352057,0x81814b81f981f171,0xf891fb41f1095141,0x1faa1f51515b5d91,0x71f3f61f661f03ba,0xa1031303050671f3,0xb14da1fca1f54f98,0x381f281f07e71f02,0xf1ea1f01c81fa81f,0x591fc41f131f0fa1,0x1f1b1f0b1f5108a1,0x71f102a137a1f13a,0xfd81f1013771f120,73097684870888769,72392027221741833,0xf190f610501e81f,0xf5be91fe41f1810b,0x90f25b1f10916aa1,0x20ba1ff41f11b0f2,0x16b1f19391f1230,0x491f08b1f7b1f891,0x512010809b1f4017,0x4101bb1fab1f041,0xdb1fcb1f1591f08,0xf9fb1feb1f9b1f04,0x41412010c1f68101,0x1f4017b1f0923141,0x92c1f8241c1f19b,0x8b1f691f0923970f,0x12b9101020920201,0x2a1a109d91013029,0x2089101012e91912,0x1912010871f13c1f,0xfb20f34c1f119189,0x1910101012020a70,0x190171915c1f871f,0xf7c1f011946c1f14,0xf200a1209c1f18c1,0xf291f14141241ac1,0x190101bc1f2095c1,0xa1902cc1f0107a12,0xfd20f31190101a7,0x16b19101012020b7,0x1d1f0d1ffc1fec1f,0x13d1f20127102d1f,0x2016b1f04d1f1289,0xf120105d1f208910,0x417c1f0147d1f6d1,0x6b1410f12418181,0x39d1f8d1f1010d1f,0xbd1fad1f42a8a130,0x1f33b14dd1fcd1f1,0x20c70fe20f8c1f4c,0xc1f08a1010103130,0x1f0e1ffd1fed1f1b,0x204d1f1d1fcc1f1e,0xf02d1f19c1f201f9,0x3e1f101201012e1,0x2188d1f6b1210f92,0x101039d1f124e1f1,0x961010295e1f010,0xe1f2166e1f141601,0x5119101a17010107,72343501437731073,0xa048e1f05107e1f1,0x601051bc1f9e1f2,0x60961ae1f060101,0x1ce1f67be1f61616,0xf1fe1fee1fde1f60,0x61616091f1f100f1,0x165130205202f1f1,0x51451651ce1f0165,0x1501010451510601,0x4047480150340304,0x2f1f1f1fee1fde1f,0xf1f63153f1f41040,0xb0f690f616016144,0x5f1f614109fe1f12,150357500257]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_5 : List (List Nat) := decS s14_W 69 [0xc2053167c4206317,0x1d031642029d3167,0x31ab6401d0315420,0x396e164031ab5420,0x3a31642036a16420,0x316432d20316420,0x97420631d974269d,0x20531d96420312bd,0x3a6e162a9031d96,0x20316420379d1642,0x3d7420375d16465d,0x2053103d64206310,0x3189d7203103d096,0x164250d063174206,0x20631e4d74250d03,0xa2d1742063185d74,0x742d2d0631742063,0x42031eb6420631eb,0x631c9742063199d7,0x31c9642631c96420,0x9316420649317420,0xd7a9d42063174204,0x20631ba7420631b9,0xad2631642031ba64,0x56316420563174b,0x6310964206310972,0x631742a90631720,0xe97420631ea71b42,0x642031b6e6420631,0x420e2d154203e2d1,0xcad203164201c6e5,0x31d6e5cad203154,0x34b1642034bc962,0x3bbc9642034b542,0x325d164203bb542,0x2031fb6420631642,0x12bc964e6e203164,72590077555747]
theorem s14_l_7_5 : LevelN true s14_T 7 s14_d_7_5 := levelStep_fast (nl := 725) (nx := s14_x_6) (decH s14_P_7 992 [0x916f1f1910791f10,0x9f1f8f1f1017f1f1,0xf1f0af1f141891f0,0xf1fef1fdf1fcf1fb,0x28087016f1f991ff,0xf1f108f1f106f1f1,0xdf1f801002f0923c,0xfa91f1102f201092,0x1a91f09ef1f209f1,0x923d70f091202f0,0x16016082060ff1f8,0x2020e70ff20f314,0x1f10101010183232,0x2f302f1086e1fb9,0x2f876a8602f502f4,0xf0a12802f6a80170,0x402f128a02f10902,0x5d02fc02f1b02f20,0xc91f12702f01402f,0x12f01f02f07b1190,0x10112f2010201010,0xa02f6a8080430810,0x20f70f230f3b02f,0xb47e1fd91f101012,0x10f02f312f212f17,87393483959205935,0x12f1071029412f01,0x12f10712f612f125,0xa12f912f10130208,0x2f612f501010b12f,0x2f512f04701510a1,0x1060105104b12f81,0x1d0f30d12fc12f3,0x12f5032523e12f52,0x22f2f12f0205050e,0x1f8d0f0153050200,0x2720303202402720,0x2023de0f23122f53,0x50520122f5053203,0x30322f52222f1010,0x1910781f681f1010,0x422f19015151422f,0x22f119015f91f190,0x10622f5891970105,0x910190101903722f,0x91822f5103031198,0x301922f01010a1f1,0xf051f13450fe9101,0x22f190e31f510a22,0x1c22fb22f2350508,0xc9271279a1710120,0x2f12f52027127129,0x2f51e22f51dd0f19,0x41191032f5594f2,0x9591410421b59242,0x45153a417b46b5b1,0x51451f22f5128b99,0x2f1532f432f25151,0x32f832f245732f63,0x251b32f5151a32f9,0xf52022faa510120,0x5451ec1f51522fed,0x42404d32f539b32f,0x1650f247514a4140,0x1151f39124b0f392,0xf32f4515fc1f2a1f,0x2242f142f712042f,0x5105105305020520,0x4518545f02f00d1f,0xe22f342f51458585,0x503050303ba5757,0x5a22f922f02b503,0x1fcc1f03a1f5542f,0x5ba9a7458ca5451d,0x942f29a7842f742f,0x42f25454aaa1a42f,0x2f991032f01a32fb,0xc42f27ba17f32fd3,0x9032fdae42f1d42f,0x203152f052f1ba79,0xf1010102025b0f70,0x9145120172d1f4a1,0x518b512510154515,0x451712515151252f,0xf5151932f832f271,0x5452f352f1251042,0x201514512aa0552f,0x10101029652f0130,0x927102852f752f3,0x1782710231712723,84199437209374755,0xf1020102020952f2,0x52f1b52fa52f0b22,0x2f1312c22f1c920c,0x2f3d1f5a1f1329d5,0x62f1f52fe52f3c2,0x2f251fd910102013,0x1010120202020316,0x2f2717451450891a,0x124a362f10912926,0x7172242f71414124,0x4154181e52fa52f2,0x562f462f12418181,1054480]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_6 : List (List Nat) := decS s14_W 66 [0x31c909620531c96,0x307e164203f6e162,0xc031617e20315420,0x312b724c0315424,0xa71b420312b742a9,0x312be97420312be,0xb0316429b0531742,0x31742053182d7429,0x420531f974200d05,0x5a20531742031f96,0x205318745a203164,0x2053109642031864,0x62a9053162531095,0x620531ea61b20531,0x2053127e620531e9,0x53182d629b05316,0x3a5d16205317ad62,0x1f96200d05316205,0x952053137e62053,0x5316205493162031,0x318620531fb65a20,0x7e164203147e6205,0xe64267e031642035,0x542035c164203177,0xd164203cb542035c,0x31642053164203f2,0x642d0d0316420d20,0x31e90962a903109,0x35c0952035c10962,0xcb0952031cb09620,0x962087e31096203,0x96205315203f2d1,0xd0d03109620d2031,0x3a7e16420397e162,0xd3164b7e20316420,270405]
theorem s14_l_7_6 : LevelN true s14_T 7 s14_d_7_6 := levelStep_fast (nl := 725) (nx := s14_x_6) (decH s14_P_7 1210 [0xfd52f3b52f952f03,0x62f4162f103b1f52,0x2039a74862f81ea6,0xf7010102026b0f70,0x862f4d1f7a1f1351,0x19a7b62fa62f962f,0x371271062fc52f27,0x2310101020230230,0x1040304202031710,0xf3a4147112f40410,0x403030303d62fc62,0xf475d1f8a1fe62f0,0x154515912f62fc62,0x1072f25151591245,0x91512552fc62f515,0x91012313a5072f16,0x19d62f51512172f4,0x272f102252f5151,0x401515145151239,0x472f40372f242045,0x672f572f4304015,0x230701772f04ad0f,0x3264323434302303,0x6019141045040242,0x8046972f10872f50,0xf481018167901464,0x51f1414143031850,0x1810130141014144,0x9b551f1313950f17,0x81414101513a5412,0xfab1018342f12481,0x5854801012027c72,0x311f701f52372f48,0x4541212faf1f5119,0xe72fd72f449462f5,0x501912050f72f245,0x4182f148082f0510,0x7b0f49211917f62f,0x5312f3f1f1194912,0x82f1bb5562f1e22f,0x2f084482f182f143,0xf782f808682f3858,0x25a720203982f882,0xd72f199416710101,0x72f617871ba7382f,0xfe72f2414161244,0x431049b0f59241c5,0x2f404651f5915142,0xf14748d1faa1f1a8,0x15c82fb82f404c72,0x2ab0f6925572f685,0xd82f161615161083,0x58e82f182f8b5108,0x2f8083808408ca51,0x72f64ea849092ff8,0x6151612bb0f49256,0x2f04340451515161,0x43947392f292f419,0x41d50f28592f492f,0x751f39142cb0f392,0x15482f49d1fba1f1,0x8f0f34792f692f35,0x4035234992f892f,0x2fa92f43472fcd0f,0x2f303d92fc92f0b9,0xf242fe0f34f92fe9,0xf1a2f411f04030a2,0x3a2f4040504042a2,0x9b401503434a2f43,0x6a2f5a2fee1fde1f,0x1f040157a2f41040,0x39a2f8a2f49b06ea,0xda2fca2fba2faa2f,0x1f16aea2f0810430,0xf30b2fcd1ffa2fda,0x404013030080fe50,0x1ffa1f1951f231f0,0x3b2f2b2f11b2f49e,0xf4b2f512f040542f,0x71023178356045b2,0x943404180f160f79,0x45791e0f5db0f597,0x59331f1b2f6b2f40,0xd1fcb1f0b1f5a51f,0xbbc82fb82f4fd1fe,0x62f5958b2f7b2f99,0x6925a92f21260f28,0xa2f102310132eb0f,0x109b2f1b51f69158,0x58b2f7b2f410cd1f,0x5962f1742fcbbbcb,0x34bb2f04058101ca,0xfeb2f4db2f04cb2f,0xf2ab592f492ffb2,0x39142fb0f3924136,0x2f40e1f1b1f1c51f,0xc2f0501c2f35150c,0x2f0503c2fda1f532,0x2f498abcb55c2f4c,0x70f460f610f4ea6c,0x80f0a2fb92f280f7,0xae0f2e0f50c0f493,0x3b2f2b2f9a2f7a2f,0xfdb1f5d51f49431f,0x4382fe72fd72f1e1,0xf49842f50c2f4cb5,0x101063020b62fa62,0x1f2027127127120,0xf108301f20608203,0xf1f1329582f80942,0x16682f831a42f84,0x420203782f161816,0x73a4141484101048,0x42f1097c2f124848,0x1014128882f104ab,0x91241818982fa32f,0x399c2f8c2f124109,0xb80202060db21da2,0xb60c42f1020582fd,0x32323cc2fbc2f63d,0xec2f3682fdc2fdb8,0x6013d42f132fc2f,99492813731750145,0x9b04030303031616,0x882f27bbab48f92a,0xda052f1d2f0d2f1,0x152f1099128982f1,0x2101010202302303,72374391364661617,0x14741473e1f4b1f1,4]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_7 : List (List Nat) := decS s14_W 23 [0x311ad64c7e20316,0x31e964203195d642,0x31642031e962a90,0x1642031d7e61b2a9,0x42091d31642032ad,0x33ad164203e7e16,0xa903164201a31642,0xf7e162031e9ea642,0x1542011d1e964203,0x6420991e9642011d,0x9742099154203991,0x6931e97426ad031e,4537250309152]
theorem s14_l_7_7 : LevelN true s14_T 7 s14_d_7_7 := levelStep_fast (nl := 725) (nx := s14_x_6) (decH s14_P_7 303 [0xa82f12d2f2012020,0x82f127141293d2f2,0x1285d2f4d2fc82fb,0x2414a2390a109124,0x7d2f6d2f072f8b1,0xd82f161616160602,0x1c0f69205208d2f6,0x8051751616161612,0x206d2f8ca51587ca,0x6f82f16161616020,0xf4920ad2f209d2f,0x1616123c0f2c0f0a,0xf14bd2f85f1f1616,0x2f832f87ea83a082,0xcd2fea8172f49193,0xcd2f7d2f14101412,0x20202012ed2fdd2f,0x923141fd2f200a1,0x8c2f1192f401352f,0x2f1e2f0e2f209124,0xf212660f1201414d,0x1f2e2f1014c0f2a0,0x123e2f292ff51f93,0x2f4e2f15c0f3a0f2,0x1392f4272f452f5e,0x10dd2f24d2f49c2f,0x414124a391390e2f,0x2391391e2ffd2f12,0xf21860f241415d2f,0xa0f39207e2f206e2,0x8e2f127c0f6c0f4,0x1f1061f39109e2f1,0xe2f43917aa4e1f5b,0x492f4391aa47da1a,0xd2f25d2f4da1592f,14]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := (((((((s14_d_7_0 ++ s14_d_7_1) ++ s14_d_7_2) ++ s14_d_7_3) ++ s14_d_7_4) ++ s14_d_7_5) ++ s14_d_7_6) ++ s14_d_7_7)
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_0 s14_l_7_1) s14_l_7_2) s14_l_7_3) s14_l_7_4) s14_l_7_5) s14_l_7_6) s14_l_7_7)
def s14_x_7 := toC16 s14_d_7
theorem s14_n_7 : 480 = s14_d_7.length := by decide +kernel
def s14_P_8 : List (List Nat) := [[13,18,1,2,9,0,12,14,5,6,157,278,377,378,434,435],[482]]
def s14_d_8 : List (List Nat) := decS s14_W 42 [0x207931642031e0d6,0x20314a642031bc64,0x3903164203130d64,0x3189642031ac642,0xa2031642031ca642,0x318a6420310b649,0x420316420310c642,0x1cc642031b1d692d,0x31642032a164203,0x964203108e642b2d,0x3164203716420315,0x5b6420312964db20,0x31642036a1642031,0x3d642031d967c420,0x3164206316420310,0xb642031c964bad20,0x3154205316420312,0x109618e420316205,0x1c2d620310954203,0x31642a903164203,0x1e9642031ea61b42,16899]
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := levelStep_fast (nl := 480) (nx := s14_x_7) (decH s14_P_8 1488 [0xf810f710f52610f5,0x10f0153a10f54910,0x1e10f0d10fc10f1b,0x20ff10f7610f3510,0xf381220f7120f10,0x32620f520f420f32,0xa20f920f820f720f,0xf31d20f4c20fb20f,0x130f030ff20f1e20,0x5430f8330f1230f8,0x4730f630f530f323,0x3a30f930f53830f5,0xf6d30fc30f16b30f,0x1202f30f15361e30,0x40f240f0140f040f,0x40f0404540f440f3,0xf740f1810735356,0xfb40fa40f940f084,0xf40fe40f1d40fc40,0xf150f53501050f0,0x550f54450f350f25,0xf16750f86650f152,0xf161a50f6950f850,0xf7250f25930ff10,0x71d50f7c50f171b5,0x1060f32f50fe50f1,0x60f2360f260f160f,0xf4760f660f560f4,0xfb60fa60f960f286,0xfe60f2d60f35c60,0xf270f170f070ff6,0x670f570f5470f437,0xf1870f770f52020f,0x313f30f126286970,0xc70f7b70f15a70f1,0x7f70f1e70f7d70f1,0x17172525080f7414,0x380f280f180f1717,0x780f680f580f480f,0xb80fa80f980f880f,0xf35e80fd80fc80f,0x90f52190f090f5f8,0xfb50f490f54390f2,0x90f6790f690f7590,0xb90fa90f76990f88,0xa30f120f167c90f6,79157205469073653,0xf90f03340f03e90f,0xf122a0f11a0f0a0f,0xa0f04a0f3a0f2d70,0x7a0f64046a0f0515,0xa0f9a0f528a0f535,0x7ca0f220fba0f54a,0xf7fa0fea0fda0f0,0xf19672b0f01b0f0b,0x3b0f1313140f1aa0,0xf654b0f6212b70f,0xfc50f16b0f64145b,0xf16ca0f519656770,0xf9b0f168b0f167b0,0xb0fcb0f1bb0f6ab0,0xf5fb0f3561eb0f6d,0xc0f2c0f521c0f0c0,0x564d50f5c0f4c0f3,0xf8c0f7c0f866c0f7,0xbc0f6ac0f09769c0,0xc0f015c0f4561609,0xfec0f410dc0f34c,0xf4351d0f0d0f42fc,0xd0f4d0f3d0f422d0,0x707d0f46d0f07455,0xf1313540f18d0f4,0xfad0f6212f70f9d,0x15cd0f7a0fbd0f5b,0xf145456870fe50f,0xfd0f0916ed0f86dd,0xf1e0f1506090e0f6,0x5e0f4e0f53e0f2e0,0x710740f320ff30f7,0xe0f7e0f6e0f03210,0xe0f1404ae0f9e0f8,0xfde0fce0f03123b,0x1f0f00f0ffe0f1ee,0x31817172f0f25101,0xf5f0f4f0f3f0f232,0x9f0f48f0f7f0f6f0,0x5cf0f2bf0f8af0f2,0x1f4ff0fef0fdf0f2,0x7107201f101f200,0xf35301f30202321,0x601f34501f401fdf,0x701f32381717840f,0x1fa01f901f1801f,0xe01f8d01f1c01f8b,0x1f111f011ff01f50,0xf0511f411f311f21,0x70f060f650f03140,0xa0f790f690f180f9,0xf29dd0f6c0f7b0fd,0x1f202811f6e0f711,0x404b11f03a11f91,0xf701f303ce0fc11f,0xf11fe11f03290d11,0x321f221f121f021f,0x721f621f521f421f,0x567940f3921f821f,0xb21fd11f36a21f3,0xe21fd21f23c21f1,0x31f303711f01f21f,0xf65030231f4131f0,0xf431f2905340f331,0x1f631f202531f8e0,0x931f0404831f0373,0xf160f6a40f0420f3,0x3030ea0f890f280,0xc31fb31f0a31f329,0x41ff31fe31fd31f,0x441f341f241f141f,0x31f641f3235541f3,0xde0f38107741f344,0x1f10941f841fa31f,0xf8501c41f0b41fa4,0x80f260f540f85d41,0x46d0f7c0f88b0f03,0xf0e41f82028ae0f0,0x3051f831ff41fb11,0x1f0151f304308080,0xf09451f0351f0925,0x567b40f3651f0551,0x851f34e11f751f3,0xb51f42a51f951f41,0xf51fe51fd51fc51f,0x261f161f42061f45,0x60fc40f520f8361f,0x808048c0f6480f3,0x461f434841ff11f,0x1f3761f661f4561f,0x1fa61f961f323586,0xc61f438107061fb6,0x9e61f0d61f0910,0xd40fb30fe20fb10f,0x71f171f071f5f61f,0xf2750fb70f371f2,0xf0a0ff90f990f58,0xf9c0fab0f9b0ffa,0xf471fed0f7d0fdc,0xf771f671f3571f6e,0x21f801f2ee0f871,0xc31fb31fb21f121f,0x461f851f151f941f,0xc71fb71f4939c61f,0x81ff71f4e71fd71f,0x1f4939281f2181f0,0x1f681f581f481f38,0x67a81f981f881f78,0x1f2c81f016b81f25,0x1f281f20e81f23d8,0x91f4091ff81f20b7,0x91f391f291f65021,0xf0691f5591fd70f4,0xf4939791f03038e0,0x91f6404991f02891,0xa0f6680f260f20fa,0x221f0901f20bb0f1,0x91fb91f24939d31f,0x91f202e91f0d91fc,0x1f4891f0a1f2325f,0x717173a1f2a1f21a,0xf251fe31f321f171,0x5a1f4a1fb91f2561,0x30fc10f7a1f6a1f,0xf8a1f509e40fc30f,0x50ff70f09aa1f9a1,0xf3a0fa90f780f28,0xc0f4ac0f09cb0f0b,0xfae0ffd0f098d0fe,0xf309da1fca1f3ba1,0xd21f421fa01f2fe0,0xf4351f09a41ff31f,0x94d61f09661f951,0x991ffa1fea1fd71f,0x91f381f21b1f0b1f,0x1f44b1f09269594c,0xd10f7b1f096b1f5b,0x8b1ff40fd30f130f,0x950fbb1fab1f9b1f,0xb0f4a0fb90f880f2,0xb1fdb1fcb1fdb0f1,0x21fb01f0f0ffb1fe,0x959b41f041fe21f5,0xc1f2c1f1c1f0c1f6,0x567d91f481f4c1f3,0x4242326c1f05c1f2,0x9c1f0c1f8c1f7c1f,0xcc1f434bc1f5ac1f,0xf28fc1fec1fdc1f,0x8200e0f4bc0f698,0x420581fe61f4451f,0x1f1d1f0d1f426959,0x1f5d1f4d1f3d1f2d,0x1f8d1f69597d1f6d,0xf230fe10fad1f9d,0xfa80f2a50f050fe3,0xfeb0f2b0f5a0fc90,0xff21f621fc01f1f0,0xfe91f681fc41f141,0xfdd1fcd1f2325bd1,0x717178d1fdc1fed1,0x421409241f721f14,0x960f60330f609409,0x5b0f65fd1f05b80f,0xf03b11fd01faf0f0,0x51f341f821f030e1,0x1f020d71f09761f5,0x94a1f0781f2091e,0xf7904090d1f04b1f,0xa60f879044e1f3e1,0x80805e1f456c80f,0x45a1f0881f346e1f,0x1f4e1f427e1f5b1f,0x429e1f43458e1f3e,0x80fb60f8be1fae1f,0x981f4651f080806d,0x50ce1f6b1f46a1f0,0xf831f057a0fde1f6,0xf0f1f030fe1f3ee1,0x23f1f991f2f1f1f1,0x1f79645f1f4f1f20,0xe80fc60f60430fbe,0x41f921fe01fbf0f0,0x7b1f097a1fa81f4,0xce1f479091d1f]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 42 = s14_d_8.length := by decide +kernel
def s14_P_9 : List (List Nat) := [[22,23,24,25,26,27,28,29,30]]
def s14_d_9 : List (List Nat) := decS s14_W 1 [4326165]
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := levelStep_fast (nl := 42) (nx := s14_x_8) (decH s14_P_9 42 [0x20ff10f876543210,0x20f320f220f120f0,0x20f720f620f520f4,0x20fb20fa20f920f8,0x30ff20fe20fd20fc,0x30f330f230f130f0,0x30f730f630f530f4,0x30fb30fa30f930f8,0xf30fe30fd30fc]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)
def s15_T : Nat := 2893606913523066920
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_s_0 : SliceProp true s15_R s15_T (170,3,[1,2],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(170,3,[1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32]
def s15_QM : List Nat := [1,2,4,16,64,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 2 6 64 65 4095 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s15_P_3 : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := decS s15_W 1 [8451]
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_3 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)
def s16_T : Nat := 783638292533873376
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_s_0 : SliceProp true s16_R s16_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
theorem s16_s_1 : SliceProp true s16_R s16_T (34952,3,[2,3],false) := mkSlice (w := 3) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(13107,4,[0,2,3],false),(34952,3,[2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [16]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,64,128,512,2048]
def s16_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf000f000f000f0,0xf000f000f000f00,0xaaa0aaa0aaa0aaa,0xaaa0aaa0aaa0aaa0,0xf000f000f000f000,0xfff0fff0fff0fff0]]
def s16_P_3 : List (List Nat) := []
def s16_d_3 : List (List Nat) := decS s16_W 3 [0x35442107421064]
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 3 = s16_d_3.length := by decide +kernel
def s16_P_4 : List (List Nat) := [[0,1,4,2,3]]
def s16_d_4 : List (List Nat) := decS s16_W 4 [0x3450921035218035,8861864464]
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 3) (nx := s16_x_3) (decH s16_P_4 12 [36421592170800]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 4 = s16_d_4.length := by decide +kernel
def s16_P_5 : List (List Nat) := [[0,1,2,3,4,5]]
def s16_d_5 : List (List Nat) := decS s16_W 1 [135220]
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 4) (nx := s16_x_4) (decH s16_P_5 8 [1412567056]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)
def s17_T : Nat := 3182967604875373612
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (170,3,[1,2],false) := mkSlice (w := 1) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(170,3,[1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32]
def s17_QM : List Nat := [1,2,16,64,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s17_P_3 : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := decS s17_W 1 [8451]
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_3 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)
def s18_T : Nat := 1076939693690588914
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_s_0 : SliceProp true s18_R s18_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
theorem s18_s_1 : SliceProp true s18_R s18_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s18_B s12_B s12_L (by decide +kernel)
theorem s18_s_2 : SliceProp true s18_R s18_T (34952,3,[2,3],false) := mkSlice (w := 3) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(21845,4,[1,2,3],false),(3855,3,[3,0,1],false),(34952,3,[2,3],false)]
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
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [72638136445960192]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,16,32,64,128,512,1024,2048]
def s18_QM : List Nat := [1,4,8,256,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c,0xfff0fff0fff0fff0,0xf000f000f000f00]]
def s18_P_4 : List (List Nat) := [[1,3]]
def s18_d_4 : List (List Nat) := decS s18_W 3 [0x1306552130521044,2]
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_4 4 [4112]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := by decide +kernel
def s18_P_5 : List (List Nat) := [[1,0,4,2,5,6]]
def s18_d_5 : List (List Nat) := decS s18_W 1 [135940]
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decH s18_P_5 7 [88285200]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)
def s19_T : Nat := 3378314219465354978
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_s_0 : SliceProp true s19_R s19_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s19_B s11_B s11_L (by decide +kernel)
theorem s19_s_1 : SliceProp true s19_R s19_T (255,3,[2,0,1],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
theorem s19_s_2 : SliceProp true s19_R s19_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
theorem s19_s_3 : SliceProp true s19_R s19_T (17476,3,[2,3],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(65280,3,[0,1,2],false),(255,3,[2,0,1],false),(3855,3,[3,0,1],false),(17476,3,[2,3],false)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [1099511824416]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,5,6,7,9,10,11,13],[0,2,3,4,8,12,14,15])
set_option maxRecDepth 100000 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,32,64,128,512,1024,2048,8192]
def s19_QM : List Nat := [1,4,8,16,256,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P_5 : List (List Nat) := [[1,0,2,3]]
def s19_d_5 : List (List Nat) := decS s19_W 1 [205060]
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_5 4 [12816]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)
def s20_T : Nat := 211109453807616750
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,64,128,512]
def s20_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P_3 : List (List Nat) := []
def s20_d_3 : List (List Nat) := decS s20_W 1 [205060]
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_3 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)
def s21_T : Nat := 12316407014408104684
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 100000 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s21_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P_3 : List (List Nat) := []
def s21_d_3 : List (List Nat) := decS s21_W 1 [205060]
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_3 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)
def s22_T : Nat := 211385654564552226
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,2,10),(4,2,18)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_s_0 : SliceProp true s22_R s22_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
theorem s22_s_1 : SliceProp true s22_R s22_T (2863311530,6,[3,4,1,2],true) := mkSlice (w := 1) s22_B s9_B s9_L (by decide +kernel)
theorem s22_s_2 : SliceProp true s22_R s22_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s22_B s18_B s18_L (by decide +kernel)
theorem s22_s_3 : SliceProp true s22_R s22_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
theorem s22_s_4 : SliceProp true s22_R s22_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s22_B s20_B s20_L (by decide +kernel)
theorem s22_s_5 : SliceProp true s22_R s22_T (65535,4,[3,0,2,1],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
theorem s22_s_6 : SliceProp true s22_R s22_T (983055,3,[4,0,1],false) := mkSlice (w := 0) s22_B s12_B s12_L (by decide +kernel)
theorem s22_s_7 : SliceProp true s22_R s22_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s22_B s11_B s11_L (by decide +kernel)
theorem s22_s_8 : SliceProp true s22_R s22_T (2155905152,3,[3,4],false) := mkSlice (w := 7) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(1431655765,6,[1,2,3,4],false),(2863311530,6,[3,4,1,2],true),(4042322160,6,[0,1,3,4],false),(252645135,6,[0,1,3,4],false),(4294901760,4,[0,1,2,3],false),(65535,4,[3,0,2,1],false),(983055,3,[4,0,1],false),(855651072,3,[0,2,4],false),(2155905152,3,[3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := decC 18 [85568393725476880,0x3021212005004021,0x1001100700602121,0x80320120320100,0x2212032210010211,3]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,5,9,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,2,3,4,6,7,8,16,20,24,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,32,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432]
def s22_QM : List Nat := [1,4,8,16,64,128,256,65536,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 18 18 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xcccc0000cccc0000,0xcccc0000cccc,0xff000000ff000000,0xffffff00ffffff00,0xff000000ff00,0xff000000ff0000]]
def s22_P_6 : List (List Nat) := [[10,14,9,16,6,2,5,8,4]]
def s22_d_6 : List (List Nat) := decS s22_W 8 [0x643210664321506,0x2106432108643217,0x296194321064309,73809073160993]
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_6 101 [0x301804605210301,0x30170700f146071,0x501030101010501,0xfc00fb00f010101,0x20103040204012d0,0x201032060101050,0x314202110f3f00f,67241217]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 8 = s22_d_6.length := by decide +kernel
def s22_P_7 : List (List Nat) := [[1,2,0,3,18,14,19,20,21]]
def s22_d_7 : List (List Nat) := decS s22_W 1 [4399365]
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 8) (nx := s22_x_6) (decH s22_P_7 15 [0xf610f01876541032,9968485988112]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)
def s23_T : Nat := 3233633873789201632
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_s_0 : SliceProp true s23_R s23_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
theorem s23_s_1 : SliceProp true s23_R s23_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s23_B s17_B s17_L (by decide +kernel)
theorem s23_s_2 : SliceProp true s23_R s23_T (34952,3,[2,3],false) := mkSlice (w := 3) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(34952,3,[2,3],false)]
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
def s23_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268566528]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 100000 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [32,64,128,1024,2048,8192]
def s23_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s23_P_5 : List (List Nat) := [[1,0,2]]
def s23_d_5 : List (List Nat) := decS s23_W 1 [205060]
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_5 4 [8208]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)
def s24_T : Nat := 215050163612025596
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_s_0 : SliceProp true s24_R s24_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s24_B s6_B s6_L (by decide +kernel)
def s24_Z : List SliceD := [(43690,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,128,512]
def s24_QM : List Nat := [1,2,256,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s24_P_4 : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := decS s24_W 1 [205060]
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_4 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)
def s25_T : Nat := 215613122155512574
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_s_0 : SliceProp true s25_R s25_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s25_B s11_B s11_L (by decide +kernel)
def s25_Z : List SliceD := [(13107,3,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,512]
def s25_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P_3 : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := decS s25_W 1 [205060]
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s25_P_3 1 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)
def s26_T : Nat := 215327034383859404
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,4,20)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_s_0 : SliceProp true s26_R s26_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s26_B s23_B s23_L (by decide +kernel)
theorem s26_s_1 : SliceProp true s26_R s26_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s26_B s7_B s7_L (by decide +kernel)
theorem s26_s_2 : SliceProp true s26_R s26_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s26_B s24_B s24_L (by decide +kernel)
theorem s26_s_3 : SliceProp true s26_R s26_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s26_B s25_B s25_L (by decide +kernel)
theorem s26_s_4 : SliceProp true s26_R s26_T (252641280,4,[0,1,3],false) := mkSlice (w := 16) s26_B s17_B s17_L (by decide +kernel)
theorem s26_s_5 : SliceProp true s26_R s26_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s26_B s1_B s1_L (by decide +kernel)
theorem s26_s_6 : SliceProp true s26_R s26_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) s26_B s5_B s5_L (by decide +kernel)
def s26_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(2863311530,6,[1,2,3,4],false),(4294901760,5,[0,1,2,3],false),(4278255360,4,[0,1,2,4],false),(252641280,4,[0,1,3],false),(168430090,4,[1,3,4],false),(1347440720,4,[1,3,4],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := decC 12 [0x50010102100000,844837783928836,0x3231003201103201,3146016]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25],[0,1,4,5,8,16,17,24,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432]
def s26_QM : List Nat := [1,2,16,32,256,65536,131072,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 12 12 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xaa00aa00aa00aa00,0xff000000ff000000,0xa0a0a0a0a0a0a0a,0xff000000ff0000]]
def s26_P_5 : List (List Nat) := [[7]]
def s26_d_5 : List (List Nat) := decS s26_W 1 [52826198]
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s26_P_5 1 [0]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 1 = s26_d_5.length := by decide +kernel
def s26_P_6 : List (List Nat) := [[4,7,6,10,1,5,2,12,8]]
def s26_d_6 : List (List Nat) := decS s26_W 4 [0x1046321055321075,215021544230]
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 1) (nx := s26_x_5) (decH s26_P_6 37 [0x1725262504300f24,74442438793605135,335363948355937]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 4 = s26_d_6.length := by decide +kernel
def s26_P_7 : List (List Nat) := [[4,0,6,2,12,13,14,15]]
def s26_d_7 : List (List Nat) := decS s26_W 1 [3280965]
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 4) (nx := s26_x_6) (decH s26_P_7 12 [0x760202015431]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)
def s27_T : Nat := 4389950722111454444
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_s_0 : SliceProp true s27_R s27_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
theorem s27_s_1 : SliceProp true s27_R s27_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s27_B s5_B s5_L (by decide +kernel)
theorem s27_s_2 : SliceProp true s27_R s27_T (43520,3,[1,2],false) := mkSlice (w := 9) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(43520,3,[1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 100000 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s27_QM : List Nat := [1,2,16,256,512,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 127 9 7 128 72624976668147841 9223372036854775807 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P_5 : List (List Nat) := [[2,1,0]]
def s27_d_5 : List (List Nat) := decS s27_W 1 [205060]
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s27_P_5 6 [1052704]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)
def s28_T : Nat := 4395017349002837246
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_s_0 : SliceProp true s28_R s28_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s28_B s3_B s3_L (by decide +kernel)
theorem s28_s_1 : SliceProp true s28_R s28_T (21760,3,[1,2],false) := mkSlice (w := 8) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(43690,4,[3,1,2],true),(21760,3,[1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,13],[0,8,9,14,15])
set_option maxRecDepth 100000 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,16,32,64,128,1024,2048,4096,8192]
def s28_QM : List Nat := [1,256,512,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xf300f300f300f300,0xcf00cf00cf00cf00,0xc0c0c0c0c0c0c0c,0x3030303030303030]]
def s28_P_3 : List (List Nat) := []
def s28_d_3 : List (List Nat) := decS s28_W 3 [0x271046210435404]
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s28_P_3 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 3 = s28_d_3.length := by decide +kernel
def s28_P_4 : List (List Nat) := [[0,1,2,3,4]]
def s28_d_4 : List (List Nat) := decS s28_W 4 [0x1085352105321405,13438588210]
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 3) (nx := s28_x_3) (decH s28_P_4 12 [71481411306000]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 4 = s28_d_4.length := by decide +kernel
def s28_P_5 : List (List Nat) := [[0,1,2,3,4,5]]
def s28_d_5 : List (List Nat) := decS s28_W 1 [205060]
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 4) (nx := s28_x_4) (decH s28_P_5 8 [1412567056]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)
def s29_T : Nat := 12306273760625339080
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 100000 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s29_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s29_P_3 : List (List Nat) := []
def s29_d_3 : List (List Nat) := decS s29_W 1 [205060]
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s29_P_3 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)
def s30_T : Nat := 1148693848305761016
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,3,19)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_s_0 : SliceProp true s30_R s30_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s30_B s10_B s10_L (by decide +kernel)
theorem s30_s_1 : SliceProp true s30_R s30_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s30_B s27_B s27_L (by decide +kernel)
theorem s30_s_2 : SliceProp true s30_R s30_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s30_B s28_B s28_L (by decide +kernel)
theorem s30_s_3 : SliceProp true s30_R s30_T (252645135,4,[3,0,1,4],false) := mkSlice (w := 0) s30_B s29_B s29_L (by decide +kernel)
theorem s30_s_4 : SliceProp true s30_R s30_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) s30_B s5_B s5_L (by decide +kernel)
theorem s30_s_5 : SliceProp true s30_R s30_T (572653568,3,[2,3],false) := mkSlice (w := 17) s30_B s0_B s0_L (by decide +kernel)
theorem s30_s_6 : SliceProp true s30_R s30_T (1145307136,3,[2,3],false) := mkSlice (w := 18) s30_B s0_B s0_L (by decide +kernel)
theorem s30_s_7 : SliceProp true s30_R s30_T (1140868096,3,[2,4],false) := mkSlice (w := 10) s30_B s0_B s0_L (by decide +kernel)
def s30_Z : List SliceD := [(3435973836,6,[0,2,3,4],false),(858993459,6,[0,2,3,4],false),(2863311530,6,[1,2,3,4],false),(252645135,4,[3,0,1,4],false),(855651072,4,[0,2,4],false),(572653568,3,[2,3],false),(1145307136,3,[2,3],false),(1140868096,3,[2,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := decC 12 [72639236762828800,0x1312021012006002,0x4322132200700502,48]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,20,21,22,23,24,25,26,27],[0,1,2,8,10,16,17,18,19,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,16,32,64,128,512,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728]
def s30_QM : List Nat := [1,2,4,256,1024,65536,131072,262144,524288,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 12 12 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xff000000ff000000,0xf000f000f000f00,0xf0f00000f0f0000,0xf0f0fafaf0f0fafa,0xfff00000fff0000,0xf0000000f000000,0xf0ff0000f0ff0000,0xf00ff000f00ff00,0xf000ff00f000ff00,0xfff0f0f0fff0f0f0,0xa0a0a0a0a0a0a0a],[0xaaaa0000aaaa,0xf000f000f000f000,0xf0f00000f0f00000]]
def s30_P_5 : List (List Nat) := [[5,8,9,2,10,11,3]]
def s30_d_5 : List (List Nat) := decS s30_W 9 [0x9632104096328105,0x6632291046321041,0x463210439635104,0x1046251047632149,13714]
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s30_P_5 30 [0x1040101012020210,0x60103010105320]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 9 = s30_d_5.length := by decide +kernel
def s30_P_6 : List (List Nat) := [[5,9,11,8,2,14,6,7,16]]
def s30_d_6 : List (List Nat) := decS s30_W 7 [0x4632107953210695,0x463210466321890,0x1046321047632199,805]
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 9) (nx := s30_x_5) (decH s30_P_6 96 [0x3c00f0101300f030,0x1241241621610101,0xf0524121d00f02,0x302038124141717f,0x5303202110f12302,0x10f32303032210f1,0x410f243040310303,1104629663765]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 7 = s30_d_6.length := by decide +kernel
def s30_P_7 : List (List Nat) := [[0,1,9,4,12,13,14,15,16]]
def s30_d_7 : List (List Nat) := decS s30_W 1 [3280965]
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 7) (nx := s30_x_6) (decH s30_P_7 17 [0xf8726101010543,146313122037]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)
def s31_T : Nat := 3082760984134691528
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
theorem s31_s_0 : SliceProp true s31_R s31_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s31_B s1_B s1_L (by decide +kernel)
theorem s31_s_1 : SliceProp true s31_R s31_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s31_B s17_B s17_L (by decide +kernel)
theorem s31_s_2 : SliceProp true s31_R s31_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s31_B s11_B s11_L (by decide +kernel)
def s31_Z : List SliceD := [(43690,4,[1,3,2],false),(61680,4,[0,1,3],false),(52428,3,[0,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [4538788294557696]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxRecDepth 100000 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,64,128,512,2048,8192]
def s31_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xcc00cc00cc00cc,0x2a2a2a2a2a2a2a2a,0xcc00cc00cc00cc00]]
def s31_P_3 : List (List Nat) := []
def s31_d_3 : List (List Nat) := decS s31_W 2 [13509858148]
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s31_P_3 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 2 = s31_d_3.length := by decide +kernel
def s31_P_4 : List (List Nat) := [[5,2,4,3,1]]
def s31_d_4 : List (List Nat) := decS s31_W 3 [0x4125504172501324,0]
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 2) (nx := s31_x_3) (decH s31_P_4 6 [17185]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 3 = s31_d_4.length := by decide +kernel
def s31_P_5 : List (List Nat) := [[3,0,4,5,1,6]]
def s31_d_5 : List (List Nat) := decS s31_W 1 [16676]
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 3) (nx := s31_x_4) (decH s31_P_5 7 [5517825]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)
def s32_T : Nat := 786453085251308266
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,32,64,128,512,2048]
def s32_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s32_P_3 : List (List Nat) := []
def s32_d_3 : List (List Nat) := decS s32_W 1 [205060]
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s32_P_3 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)
def s33_T : Nat := 1080317444951510782
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_s_0 : SliceProp true s33_R s33_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s33_B s11_B s11_L (by decide +kernel)
def s33_Z : List SliceD := [(21845,3,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s33_QM : List Nat := [1,256,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s33_P_3 : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := decS s33_W 1 [205060]
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s33_P_3 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)
def s34_T : Nat := 211384323124690156
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_s_0 : SliceProp true s34_R s34_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s34_B s31_B s31_L (by decide +kernel)
theorem s34_s_1 : SliceProp true s34_R s34_T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) s34_B s32_B s32_L (by decide +kernel)
theorem s34_s_2 : SliceProp true s34_R s34_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s34_B s20_B s20_L (by decide +kernel)
theorem s34_s_3 : SliceProp true s34_R s34_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s34_B s33_B s33_L (by decide +kernel)
theorem s34_s_4 : SliceProp true s34_R s34_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) s34_B s17_B s17_L (by decide +kernel)
theorem s34_s_5 : SliceProp true s34_R s34_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) s34_B s6_B s6_L (by decide +kernel)
theorem s34_s_6 : SliceProp true s34_R s34_T (168430090,4,[1,4,3],false) := mkSlice (w := 1) s34_B s1_B s1_L (by decide +kernel)
def s34_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(1431655765,4,[1,2,3,4],false),(4294901760,4,[0,1,2,3],false),(4042322160,4,[0,1,3,4],false),(251662080,4,[0,1,4],false),(2852170240,4,[1,2,4],false),(168430090,4,[1,4,3],false)]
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
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := decC 18 [0x300100010060000,0x4031110030210005,0x203201003131000,0x422302200322100,5629706766586144,0x3222004203112002,1026]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,1,4,8,9,16,20,24,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432]
def s34_QM : List Nat := [1,2,16,256,512,65536,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 18 18 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xff005500ff005500,0xaaaaa0a0aaaaa0a0,0xff00f000ff00f000,0xaaaa00aaaaaa00aa,0xaaaa0000aaaa0000,0xaaaa0000aaaa,0xfffff0f0fffff0f0,0xf0f00000f0f0000,0xff000000ff000000,0xff000000ff00]]
def s34_P_5 : List (List Nat) := [[7,12,13,15,16,14,17]]
def s34_d_5 : List (List Nat) := decS s34_W 4 [0x1035241065251035,605062439]
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s34_P_5 8 [1615872801]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 4 = s34_d_5.length := by decide +kernel
def s34_P_6 : List (List Nat) := [[4,10,7,1,2,14,11,3,5]]
def s34_d_6 : List (List Nat) := decS s34_W 6 [0x2410319624103096,0x2410339629241036,0x2410359624491036]
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 4) (nx := s34_x_5) (decH s34_P_6 61 [0xf010384074040374,0xf13600f30804210,0x2410f1252600f331,0xf25800f25800f3,0x10f0101012900f09,78926320229]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 6 = s34_d_6.length := by decide +kernel
def s34_P_7 : List (List Nat) := [[0,1,4,18,19,7,20,21,22]]
def s34_d_7 : List (List Nat) := decS s34_W 1 [2363445]
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 6) (nx := s34_x_6) (decH s34_P_7 11 [0x710f8765043210]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)
def s35_T : Nat := 3237011625050123500
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_s_0 : SliceProp true s35_R s35_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s35_B s1_B s1_L (by decide +kernel)
def s35_Z : List SliceD := [(43690,4,[1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 100000 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s35_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s35_P_4 : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := decS s35_W 1 [205060]
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s35_P_4 1 [0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)
def s36_T : Nat := 3233844155388062752
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10),(4,6,22)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_s_0 : SliceProp true s36_R s36_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s36_B s23_B s23_L (by decide +kernel)
theorem s36_s_1 : SliceProp true s36_R s36_T (2863311530,6,[2,3,1,4],false) := mkSlice (w := 1) s36_B s4_B s4_L (by decide +kernel)
theorem s36_s_2 : SliceProp true s36_R s36_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s36_B s19_B s19_L (by decide +kernel)
theorem s36_s_3 : SliceProp true s36_R s36_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s36_B s35_B s35_L (by decide +kernel)
theorem s36_s_4 : SliceProp true s36_R s36_T (1145307136,3,[2,3],false) := mkSlice (w := 18) s36_B s0_B s0_L (by decide +kernel)
def s36_Z : List SliceD := [(4294901760,6,[0,1,2,3],false),(2863311530,6,[2,3,1,4],false),(4042322160,6,[0,1,3,4],false),(4278255360,5,[0,1,2,4],false),(1145307136,3,[2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := decC 10 [0x2120010000030020,0x2021012021011010,70579216458017]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[5,10,11,13,14,15,21,22,23,26,27,29],[0,1,2,3,4,6,7,8,9,12,16,17,18,19,20,24,25,28,30,31])
set_option maxRecDepth 100000 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [32,1024,2048,8192,16384,32768,2097152,4194304,8388608,67108864,134217728,536870912]
def s36_QM : List Nat := [1,2,4,8,16,64,128,256,512,4096,65536,131072,262144,524288,1048576,16777216,33554432,268435456,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 10 10 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcc00cc00cc00cc00,0x2222222222222222,0xcc00cc00cc00cc,0xcccc0000cccc0000]]
def s36_P_6 : List (List Nat) := [[9,6,1,5,8,4,7]]
def s36_d_6 : List (List Nat) := decS s36_W 5 [0x5352410536241065,0x410835210375210]
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s36_P_6 38 [72638214295277648,0x6060202101012303,4210752]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 5 = s36_d_6.length := by decide +kernel
def s36_P_7 : List (List Nat) := [[0,3,2,10,11,12,1,13,9]]
def s36_d_7 : List (List Nat) := decS s36_W 1 [2363445]
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 5) (nx := s36_x_6) (decH s36_P_7 14 [0x2e00f8765401031,2]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)
def s37_T : Nat := 9403659510406480512
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_s_0 : SliceProp true s37_R s37_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s37_B s8_B s8_L (by decide +kernel)
def s37_Z : List SliceD := [(43690,4,[1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[7,9,15],[0,1,2,3,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 100000 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [128,512,32768]
def s37_QM : List Nat := [1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 8191 3 13 8192 67117057 549755813887 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s37_P_4 : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := decS s37_W 1 [205060]
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s37_P_4 1 [0]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)
def s38_T : Nat := 12460524401540771052
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
def s38_Z : List SliceD := []
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := fun _ h => by cases h
def s38_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 100000 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s38_QM : List Nat := [1,2,16,256,512,4096,16384]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s38_P_3 : List (List Nat) := []
def s38_d_3 : List (List Nat) := decS s38_W 1 [205060]
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s38_P_3 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)
def s39_T : Nat := 1077203610841054970
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,3,19)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
theorem s39_s_0 : SliceProp true s39_R s39_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s39_B s28_B s28_L (by decide +kernel)
theorem s39_s_1 : SliceProp true s39_R s39_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s39_B s18_B s18_L (by decide +kernel)
theorem s39_s_2 : SliceProp true s39_R s39_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s39_B s35_B s35_L (by decide +kernel)
theorem s39_s_3 : SliceProp true s39_R s39_T (2863311530,5,[4,2,3,1],true) := mkSlice (w := 1) s39_B s37_B s37_L (by decide +kernel)
theorem s39_s_4 : SliceProp true s39_R s39_T (252645135,4,[3,0,1,4],false) := mkSlice (w := 0) s39_B s38_B s38_L (by decide +kernel)
theorem s39_s_5 : SliceProp true s39_R s39_T (1426085120,3,[1,2,4],false) := mkSlice (w := 8) s39_B s11_B s11_L (by decide +kernel)
theorem s39_s_6 : SliceProp true s39_R s39_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s39_B s11_B s11_L (by decide +kernel)
def s39_Z : List SliceD := [(3435973836,6,[0,2,3,4],false),(4294901760,6,[0,1,2,3],false),(1431655765,5,[1,2,3,4],false),(2863311530,5,[4,2,3,1],true),(252645135,4,[3,0,1,4],false),(1426085120,3,[1,2,4],false),(855651072,3,[0,2,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_6
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := decC 23 [0x1110020010030000,9325026935328800,0x3201102131002101,0x2110321110211100,4522292167118898,0x2100401021201021,0x2110313130201212,4613351800864]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,17,20,21,22,23,25,26,27],[0,2,8,16,18,19,24,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s39_QM : List Nat := [1,4,256,65536,262144,524288,16777216,268435456,536870912,1073741824,2147483648]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 23 23 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_W : List (List Nat) := [[0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c,0xfafafafafafafafa,0xf0ff0000f0ff0000,0xf000f000f000f00,0xa0a0a0a0a0a0a0a,0xfff0fff0fff0fff0,0xccc0ccc0ccc0ccc,0xcc0ccc0ccc0ccc0c,0xff0f0000ff0f0000,0xf000f000f000f000,0xf000f000f000f0]]
def s39_P_3 : List (List Nat) := []
def s39_d_3 : List (List Nat) := decS s39_W 1 [26452]
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s39_P_3 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
def s39_x_3 := toC16 s39_d_3
theorem s39_n_3 : 1 = s39_d_3.length := by decide +kernel
def s39_P_4 : List (List Nat) := [[23]]
def s39_d_4 : List (List Nat) := decS s39_W 4 [0x3095067135206855,1900367985]
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 1) (nx := s39_x_3) (decH s39_P_4 1 [0]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 4 = s39_d_4.length := by decide +kernel
def s39_P_5 : List (List Nat) := [[18,20,23,4,24,25,26,15,19]]
def s39_d_5 : List (List Nat) := decS s39_W 11 [0x8621906136206155,0x8096201509520613,0x1429520148562013,0x4901345201394520,0x713450713486]
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 4) (nx := s39_x_4) (decH s39_P_5 26 [76299797685993735,0x600f026700f5510f,27398198320]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_x_5 := toC16 s39_d_5
theorem s39_n_5 : 11 = s39_d_5.length := by decide +kernel
def s39_P_6 : List (List Nat) := [[18,6,3,1,4,14,16,20,17]]
def s39_d_6 : List (List Nat) := decS s39_W 7 [0x4552013095206135,86802050757976577,0x1348620134696219,32]
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 11) (nx := s39_x_5) (decH s39_P_6 101 [0xf810f02710ff00f,0xf0a10f624243491,0xf16871510fb10f50,0x80a10f8710f70700,0x700fc10f10700f71,0x10f0800f02023030,0xf010a00f50800fd,0xf15101b00f500f81,0x10e10f1612030c00,0x321010f10fd00f04,0x120f020f501900f2,0xc10f900fb10f910f,331792]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_x_6 := toC16 s39_d_6
theorem s39_n_6 : 7 = s39_d_6.length := by decide +kernel
def s39_P_7 : List (List Nat) := [[3,1,0,2,23,24,25,26,27]]
def s39_d_7 : List (List Nat) := decS s39_W 1 [2102085]
theorem s39_l_7 : LevelN true s39_T 7 s39_d_7 := levelStep_fast (nl := 7) (nx := s39_x_6) (decH s39_P_7 19 [0x8762310101504102,16392372495]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
theorem s39_L : LowN true s39_R s39_T 8 := lowSearch s39_B s39_l_7 (by decide +kernel)
def s40_T : Nat := 16918030148870662856
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
def s40_Z : List SliceD := []
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := fun _ h => by cases h
def s40_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 100000 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s40_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s40_P_3 : List (List Nat) := []
def s40_d_3 : List (List Nat) := decS s40_W 1 [205060]
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s40_P_3 0 []) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide +kernel)
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)
def s41_T : Nat := 12306359522532325576
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,9,25)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
theorem s41_s_0 : SliceProp true s41_R s41_T (65535,4,[1,2,3,0],false) := mkSlice (w := 0) s41_B s40_B s40_L (by decide +kernel)
theorem s41_s_1 : SliceProp true s41_R s41_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s41_B s29_B s29_L (by decide +kernel)
theorem s41_s_2 : SliceProp true s41_R s41_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s41_B s12_B s12_L (by decide +kernel)
theorem s41_s_3 : SliceProp true s41_R s41_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s41_B s11_B s11_L (by decide +kernel)
def s41_Z : List SliceD := [(65535,4,[1,2,3,0],false),(4294901760,4,[0,1,2,3],false),(855651072,3,[0,2,4],false),(1347440720,3,[1,3,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [2199023321136]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[3,6,7,11,12,13,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,8,9,10,16,17,18,20,21,24,26,28,30])
set_option maxRecDepth 100000 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [8,64,128,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s41_QM : List Nat := [1,2,4,16,32,256,512,1024,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 4 4 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xff000000ff000000,0xfcccfcccfcccfccc,0xf000f000f000f000,0xddccddccddccddcc,0xeeeeeeeeeeeeeeee,0x5500550055005500,0x3030303030303030,0xff000000ff00]]
def s41_P_3 : List (List Nat) := []
def s41_d_3 : List (List Nat) := decS s41_W 1 [352516]
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s41_P_3 0 []) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
def s41_x_3 := toC16 s41_d_3
theorem s41_n_3 : 1 = s41_d_3.length := by decide +kernel
def s41_P_4 : List (List Nat) := [[4]]
def s41_d_4 : List (List Nat) := decS s41_W 3 [0x7305426105421805,81]
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 1) (nx := s41_x_3) (decH s41_P_4 1 [0]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 3 = s41_d_4.length := by decide +kernel
def s41_P_5 : List (List Nat) := [[3,6,2,4,5,1]]
def s41_d_5 : List (List Nat) := decS s41_W 6 [0x4213019642109306,0x5421730642130296,36491003842864]
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 3) (nx := s41_x_4) (decH s41_P_5 11 [343899509763]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_x_5 := toC16 s41_d_5
theorem s41_n_5 : 6 = s41_d_5.length := by decide +kernel
def s41_P_6 : List (List Nat) := [[3,0,1,2,4,5,6,7,8]]
def s41_d_6 : List (List Nat) := decS s41_W 1 [4330245]
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 6) (nx := s41_x_5) (decH s41_P_6 25 [0x7320610321501041,9899673330448]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
theorem s41_L : LowN true s41_R s41_T 7 := lowSearch s41_B s41_l_6 (by decide +kernel)
def s42_T : Nat := 12307469994916899520
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
theorem s42_s_0 : SliceProp true s42_R s42_T (3435973836,5,[0,2,4,3],false) := mkSlice (w := 2) s42_B s13_B s13_L (by decide +kernel)
def s42_Z : List SliceD := [(3435973836,5,[0,2,4,3],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [0x1100303100300100,555810849]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[6,7,9,11,13,14,15,18,19,22,23,25,27,29,31],[0,1,2,3,4,5,8,10,12,16,17,20,21,24,26,28,30])
set_option maxRecDepth 100000 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [64,128,512,2048,8192,16384,32768,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s42_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 4 4 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s42_P_5 : List (List Nat) := [[0,1,2,3]]
def s42_d_5 : List (List Nat) := decS s42_W 1 [4399365]
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s42_P_5 4 [12816]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
theorem s42_L : LowN true s42_R s42_T 6 := lowSearch s42_B s42_l_5 (by decide +kernel)
def s43_T : Nat := 623758066183571624
def s43_R : List Nat := [0,1,2,3]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
def s43_Z : List SliceD := []
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := fun _ h => by cases h
def s43_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [8,32,128,2048]
def s43_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 0 0 4095 4 12 4096 68736258049 281474976710655 s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s43_P_3 : List (List Nat) := []
def s43_d_3 : List (List Nat) := decS s43_W 1 [205060]
theorem s43_l_3 : LevelN true s43_T 3 s43_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s43_P_3 0 []) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide +kernel)
theorem s43_L : LowN true s43_R s43_T 4 := lowSearch s43_B s43_l_3 (by decide +kernel)
def stop_T : Nat := 2302762868802383008
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,2,18),(5,9,41)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,10,[1,0,5,2,3],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (18446744069414584320,8,[4,0,1,3,2],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,8,[4,1,0,5,2],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,4,2,3,5],false) := mkSlice (w := 1) stop_B s30_B s30_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,8,[4,0,1,3,5],false) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (3689348814741910323,8,[4,0,5,2,3],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (14757395258967641292,8,[4,0,3,2,5],false) := mkSlice (w := 2) stop_B s39_B s39_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (1085102592571150095,7,[3,1,4,5,0],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (71777214294589695,6,[2,4,1,0,5],false) := mkSlice (w := 0) stop_B s42_B s42_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (14757395255531667456,6,[4,0,3,2],false) := mkSlice (w := 34) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348813882916864,6,[4,0,2,3],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (3674993371882992384,6,[4,0,5,2],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (187647121205930,6,[1,2,3,5],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (3689292520605548544,6,[5,2,0,3],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (18446462598732840960,6,[2,3,0,1],true) := mkSlice (w := 48) stop_B s9_B s9_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (281470681743360,6,[0,1,3,2],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (5787213827046133840,6,[4,1,3,5],false) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (9838263505978427528,6,[4,2,3,5],false) := mkSlice (w := 3) stop_B s28_B s28_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (4222189076152335,4,[4,1,5,0],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (361700864190383365,4,[1,4,5,3],false) := mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (723401728380766730,4,[3,1,4,5],false) := mkSlice (w := 1) stop_B s29_B s29_L (by decide +kernel)
theorem stop_s_21 : SliceProp true stop_R stop_T (3689292519746568192,4,[0,2,3],true) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_22 : SliceProp true stop_R stop_T (14757170078986272768,4,[2,3,0],true) := mkSlice (w := 50) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_23 : SliceProp true stop_R stop_T (3458817291183992832,4,[4,0,5],false) := mkSlice (w := 12) stop_B s17_B s17_L (by decide +kernel)
theorem stop_s_24 : SliceProp true stop_R stop_T (5764695485306654720,4,[4,1,5],false) := mkSlice (w := 12) stop_B s17_B s17_L (by decide +kernel)
theorem stop_s_25 : SliceProp true stop_R stop_T (6124895494649937920,4,[1,5,2],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_26 : SliceProp true stop_R stop_T (5787125522518507520,4,[1,5,3],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_27 : SliceProp true stop_R stop_T (4919131751843889152,3,[4,3,2],false) := mkSlice (w := 34) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_28 : SliceProp true stop_R stop_T (14355442855575552,3,[2,4,0],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_29 : SliceProp true stop_R stop_T (57421771422302208,3,[2,4,0],false) := mkSlice (w := 34) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_30 : SliceProp true stop_R stop_T (6124988951712235520,3,[4,1,2],false) := mkSlice (w := 40) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_31 : SliceProp true stop_R stop_T (3674993371027341312,3,[4,0,2],false) := mkSlice (w := 40) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_32 : SliceProp true stop_R stop_T (217020518463700992,3,[3,4,0],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_33 : SliceProp true stop_R stop_T (3472328295419215872,3,[4,0,3],false) := mkSlice (w := 36) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_34 : SliceProp true stop_R stop_T (4629771061636907072,3,[4,3,5],false) := mkSlice (w := 6) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_35 : SliceProp true stop_R stop_T (37529424232448,3,[2,3],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_36 : SliceProp true stop_R stop_T (150117696929792,3,[2,3],false) := mkSlice (w := 35) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_37 : SliceProp true stop_R stop_T (37383395353088,3,[2,5],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,10,[1,0,5,2,3],false),(18446744069414584320,8,[4,0,1,3,2],false),(18374966859414961920,8,[4,1,0,5,2],false),(12297829382473034410,8,[1,4,2,3,5],false),(17361641481138401520,8,[4,0,1,3,5],false),(3689348814741910323,8,[4,0,5,2,3],false),(14757395258967641292,8,[4,0,3,2,5],false),(1085102592571150095,7,[3,1,4,5,0],false),(71777214294589695,6,[2,4,1,0,5],false),(14757395255531667456,6,[4,0,3,2],false),(3689348813882916864,6,[4,0,2,3],false),(3674993371882992384,6,[4,0,5,2],false),(187647121205930,6,[1,2,3,5],false),(3689292520605548544,6,[5,2,0,3],false),(18446462598732840960,6,[2,3,0,1],true),(281470681743360,6,[0,1,3,2],false),(5787213827046133840,6,[4,1,3,5],false),(9838263505978427528,6,[4,2,3,5],false),(4222189076152335,4,[4,1,5,0],false),(361700864190383365,4,[1,4,5,3],false),(723401728380766730,4,[3,1,4,5],false),(3689292519746568192,4,[0,2,3],true),(14757170078986272768,4,[2,3,0],true),(3458817291183992832,4,[4,0,5],false),(5764695485306654720,4,[4,1,5],false),(6124895494649937920,4,[1,5,2],false),(5787125522518507520,4,[1,5,3],false),(4919131751843889152,3,[4,3,2],false),(14355442855575552,3,[2,4,0],false),(57421771422302208,3,[2,4,0],false),(6124988951712235520,3,[4,1,2],false),(3674993371027341312,3,[4,0,2],false),(217020518463700992,3,[3,4,0],false),(3472328295419215872,3,[4,0,3],false),(4629771061636907072,3,[4,3,5],false),(37529424232448,3,[2,3],false),(150117696929792,3,[2,3],false),(37383395353088,3,[2,5],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 484 [9011601647599616,0x210010110010010,0x1003121003101001,0x412100411100313,0x1210021010041310,0x1003001002131002,0x303100302100301,4508010827481104,0x1002021002011002,0x321100433100203,0x5042310042010,0x1004301002004301,0x501310200030320,0x4010120053010120,0x4332004301012005,0x2100430103200101,0x43010220001043,0x5423102001024332,0x1310200540310200,0x1020052231020054,0x2103102000b15302,0x310200310213200,0x210040110002140,0x3102003104032004,0x2200201310200200,0x31020320031020,0x3104332004303102,0x322200320310200,0x2110042031020031,0x3111003104232004,0x2312200520311200,0x1220040031220054,0x2004303122002033,0x312423200420312,9043621920903200,0x2005422102004101,0x400410200522410,90355667638157856,0x4102004102032002,0x3100320410200430,0x1120053041120032,0x2005204112005334,0x203412200400412,81348468131762720,0x2102005022102005,0x200430210200541,0x42021020032021,0x2002114332002111,0x542213200212430,0x4030120021343320,0x3022005123022005,0x3200542303200522,0x51240020042030,0x2014002005324002,0x433200430400200,0x2220032040020040,0x2005304012004003,0x522402200532402,0x3040320020240320,0x4332004034332004,0x1100201430200200,0x3020020143320043,0x2002024332002024,0x203433200431203,0x2020320032020320,0x4302005114302004,0x200501430200512,0x54232020050243,0x5214302005224302,0x3430200420430200,0x3120051043120042,0x2005224332005204,0x423433200420433,86133543257972768,0x3202005023202005,0x1200420320200541,0x51232220051032,0x4203222005423222,0x420200512420200,0x2020051342020051,0x2005034202005014,0x532420200530420,0x30012053342020,0x5324222005024222,0x301200420313200,0x1320041132020042,0x2003204032003204,0x1430213200211430,0x4232010030021011,0x1606423201033006,0x2160090212190212,0x3064253010130032,0x4203004301304231,0x2160312150633101,0x205401013000f020,0x1603201603201306,0x420130323160321,0x2254010130042210,0x1013203004301206,0x652430101300643,0x3310130051243320,0x3004321400016224,0x433120642320101,0x1052243220010215,0x6224331023004301,0x2320102300432110,0x1026001143311064,0x4003004101105213,0x300310101601310,0x1042030064050131,0x6013102133006013,0x300602310420300,0x1020330062254031,0x6413104203006413,0x300620541310300,0x1020330064231020,0x6423104203006423,0x3300642522310300,0x2231030062231042,0x3202103103006405,0x310213300213111,0xd065140031030032,0x4222004204002000,0x401200101170400,0x330042040220052,0x2013103006513104,0x1310300421140653,0xe050042124064020,0x2306513102023000,0x2430310300521402,0x64232031030062,0x4223004203203103,0x2322310300320310,0x42031032230064,0x4302306514203103,0x630420310300521,0x2330063342031030,0x5024322406513104,0x311200501422200,0x62054031130054,0x3123006524203113,0x2200423140620542,0x1230041211052231,0x3124203006425223,0x2300320312200622,85888352501498161,0x6402013123006302,0x2300622430312300,0x2031230064232031,0x3203124223004203,0x2300651312420300,0x2331230063042031,0x1105401032006324,0x201400410300310,0x53241220031211,0x5224123005224122,0x2622412320300632,0x65320141230002,0x3203006402014123,0x300431110651412,81349568482312481,0x6012104203006435,0x300601210430300,0x1042030060121032,0x1021810420a16022,0x200200532403200,0x1030043020320043,0x3202103006403202,0x632420210300642,0x1330064253021130,0x2133223006425322,0x642213420300642,0x1330065143021330,0x3202133006224332,0x612420213300642,0x2030064030142030,0x3034203006533014,0x651303420300642,0x3003131d03101d,0x4003203006224334,0x632420400300651,0x2020060142040030,0x6314204003005314,0x2300630420402300,0x2040230063142040,0x6334204023006324,0x171640201430300,0x62243220130020,0x4333006532014323,0x3201433300201522,0x61254020130065,0x2013006315402013,0x320203300632540,0x62243320330064,0x2033006423202033,0x2512430300632420,0x62243042030062,0x4333006225124333,0x3522433300611522,0x60152243330061,0x4333006025224333,0x2542320300640522,0x62243342030062,0x4333006224334233,0x2423433300632420,0x51154232030063,0x3000316405113203,0x2320300642512320,95740113233187412,0x3006425023203005,0x320300502542320,0x2054232030054142,0x3006115423203004,0x422300612542320,0x3142032030064232,0x3006324203203006,0x322300642322420,94861603442668098,0x3006325104203006,0x1420300510532420,0x1153342030053151,0x3006335114203005,0x420300632512420,0x1253242030051253,0x3005015304203005,0x2420300531501420,0x3050142030050153,0x3006325034203006,0x420300503532420,0x3353242030053153,0x2606401014123005,0x21300800c0202212,0x230007140213020,0x1012024006401012,72374339293611584,0x6054232323073364,0x2300700c15423222,0x3101500d1430423,0x2323032119030317,0x3202603221005403,72428284884813074,0x4232023041015074,0x4000b05423232605,0x2260740101512433,0x5232319051232,0x3223006401013203,0x230312101640101,0x120a00610f153242,0x4321705023102000,0x622310420300051,0x3074262231042040,0x4000322101013231,0x3211742320210310,0x1021332240043221,0x6224333103004203,0x742320420310400,0x76142031032040,0x4007423224203104,0x3180751310530420,0x2042031240004130,0x6305224123007423,0x1740501502210400,0x4032050121040009,0x7012105423204007,0x1701210532420400,0x24322103201f008,0x4322033003231f01,0x1530402420400622,0x3163042040240076,0x7615334024204006,0x2433400530421240,0x4020140074020152,0x5402014007126305,0x3400430170710631,0x2040073242351243,0x4203007015105324,0x323430230630511,0x4053061053142040,0x5335324204004301,0x2060402210201761,0x4012102010e100]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,7,10,11,13,14,15,18,19,21,22,23,26,27,29,30,31,37,39,41,42,43,48,50,52,53,54,55,56,57,58,59,60],[0,1,2,3,4,6,8,9,12,16,17,20,24,25,28,32,33,34,35,36,38,40,44,45,46,47,49,51,61,62,63])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,128,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912,1073741824,2147483648,137438953472,549755813888,2199023255552,4398046511104,8796093022208,281474976710656,1125899906842624,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976]
def stop_QM : List Nat := [1,2,4,8,16,64,256,512,4096,65536,131072,1048576,16777216,33554432,268435456,4294967296,8589934592,17179869184,34359738368,68719476736,274877906944,1099511627776,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,2251799813685248,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 484 484 2147483647 33 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,9007199258935296,36028797035741184,144115188142964736,576460752571858944,1073741824,4294967298]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xffffffff00000000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff0000000000,0xa0a0a0a0a0a0a0a0,0xf0f0f0f000000000,0x3333333300000000,0xcc00cc00cc00cc00,0xf000f000f000f000,0xa0a0a0a0a0a0a0a,0xaaaaaaaa00000000,0x5555555500000000,0x5f5f5f5f00000000],[0xf0fff0ff00000000,0xf000f00ff00ff00,0xf000f000f000f00,0xecececececececec,0x55550000ffff0000,0x5f5f00005f5f0000,0xaa00aa00aa00aa00,0xf0f0f0f00000000,0xf000f0f0f0f0f0,0xee00ee00ee00ee00,0xff00ff00000000,0xcccccccc00000000,0xffffffffcccccccc,0xff00ff00cc00cc00,0x4c4c4c4c4c4c4c4c,0xcc00cc00cc00cc],[0xeeeeeeeeeeeeeeee,0xf000f00000000000,0x3300330033003300,0xaa00aaaaaaaaaa,3435973836,0xeeeeeeeecccccccc,4278255360,0x33ff000033ff0000,0xffff0000cccc0000,0x5f005f005f005f00,0xff0fff0f00000000,0xf5f5f5f500000000,0xaa00aa00aa00aa,0x5500550055005500,0xe0e0e0e0e0e0e0e0,0x55ff000055ff0000],[0xa0aaa0aaa0aaa0aa,0xffa0ffa0ffa0ffa0,0xffa0ffa0a0a0a0a0,0x4444444444444444,0xcc00cc00cccccccc,0x44444444cccccccc,0xa0a0a0aaaaaaaaa,0x33ff33ff00000000,0xf000f000f000f0,0xeca0eca0eca0eca0,0x2222222222222222,0xdddd0000dddd0000,0x55ff55ff00000000,0xf0a0f0a0a0a0a0a0,0xfcfcfcfccccccccc,0xff55ff5500000000],[0xffaaffaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xeeaaeeaaeeaaeeaa,0xc0c0c0c0c0c0c0c,0xffff000000ff0000,0xfff0fff0f0f0f0f0,0xf000f000ff00ff00,0xee00ee00cc00cc00,0xaaa0aaa0aaa0aaa,0xfff0fff00000000,0xffccffcccccccccc,0xccffccffcccccccc,0xcf00cf00cf00cf00,0xa0a0a0a0f0f0f0f0,0xfff0fff0fff0fff0,0xffccffccffccffcc],[0x5050505050505050,0xc0c0c0ccccccccc,0xbbbbbbbb00000000,0x30f030f030f030f0,0x22aa22aa22aa22aa,0x3030303030303030,0xaa00aa0000000000,0xfff0fff000000000,0xa000a000ff00ff00,0xf000f0000000000,0xaaaaaaaaa0a0a0a0,0xa0f0a0f0a0f0a0f0,0xaa00aa00ff00ff00,0xfafafafafafafafa,0xa0a0a0a0aaaaaaaa,0xffaaffaaffaaffaa],[0x11ff000011ff0000,0xf000f000f0f0f0f0,0xcc00cccccccccc,0xec00ec00ec00ec00,0xa0a0a0a0ffa0ffa0,0xffffffffa0a0a0a0,0x55005500ff00ff00,0xecececec00000000,0x5f005f0000000000,0xa0a0a0a000000000,0xff33ff3300000000,0x3f3f3f3f00000000,0xf0a0f0a0f0a0f0a0,0xfff0fff0ff00ff00,0x8888888888888888,0xaaffaaff00000000],[0xff0aff0a0a0a0a0a,0x30ff30ff00000000,0xeeeeeeee00000000,0xffa0ffa000000000,0x5f5f5f5f4c4c4c4c,0xa000a000a000a000,0xfc00fc00cc00cc00,0x50f050f050f050f0,0xf0f0f0f000f000f0,0x3300330000000000,0xf0f0f0f0a0a0a0a0,0xffffffffaaaaaaaa,0xf000f000c000c000,0xc000c00cccccccc,0xf050f05000000000,0xaa0aaa0a0a0a0a0a],[0xb0b0b0b0b0b0b0b0,0xb3b3b3b300000000,0xa0a0a0a0ecececec,0xffccffcc00000000,0x3f003f003f003f00,0xf050f050f050f050,0xaaa0aaa0aaa0aaa0,0xcc00cc0000000000,0xdd00dd00dd00dd00,0xfcfcfcfcfcfcfcfc,0xcc00cc00ff00ff00,0xfafafafa00000000,0xffaaffaa00000000,0xff00ff000f000f00,0xfafafafaaaaaaaaa,0x5500550000000000],[0xffffffffff00ff00,4042322160,0xffa0ffa0eca0eca0,0xf000f005f005f00,0x5f555f5500000000,0xff00ff0f0f0f0f0,0x33ff0000ffff0000,0x1f1f1f1f00000000,0xdddddddd00000000,0xb300b300b300b300,0x1313131300000000,0xf0c0f0cffccffcc,0xf0fcf0fc00cc00cc,0xf0fff0ffc0ccc0cc,0xf500f500f500f500,0xa000a00ff00ff00],[0xee00ee00cc00cc,0xaa0aaa0aaa0aaa0a,0xf5f0f5f00000000,0xf0f0f0f0c0c0c0c0,0xf0f0f0f030303030,0xc0c0c0c0f0f0f0f0,0xfffffffff0f0f0f0,0xaa00aa00aaaaaaaa,0xe0eee0ee00ee00ee,0xff0cff0c0c0c0c0c,0xe000e000e000e000,0xfc00fcfcfcfcfc,0x4c4c4c4c00000000,0x5f005f00000000,0xff5fff5fff00ff00,0xa0ffa0ffa0a0a0a0],[0x3f003f0000000000,0xc0ccc0cc00000000,0xfcfffcffcccccccc,0x3033303300000000,0xc0ccc0cc00cc00cc,0xf500f50000000000,0xce0ace0ace0ace0a,0xffddffddcccccccc,0xbb00bb0033003300,0x55ff000000ff0000,0xa000a0aaaaaaaa,0xaa0aaa0a00000000,0x5055505500000000,0xafaaafaaffaaffaa,0xa0aaa0aa00aa00aa,0x55ff0000ffff0000],[0xaaa0aaa0a0a0a0a0,0x22aa22aaaaaaaaaa,0xe0e0e0e0e0e0e0e,0xee00ee00ee00ee,0xbb00bb00bb00bb00,0xff00ff00cc00cc,0xfa00fa00fa00fa00,0xf030f030f030f030,0xc0f0c0f0c0f0c0f0,0xaf00af00af00af00,0xeecceecceecceecc,0x44cc44cc44cc44cc,0xffaaffaaff00ff00,0xa2a2a2a2a2a2a2a2,0xfc00fc00fc00fc00,2863311530],[0xb3ffa0a0b3ffa0a0,0xff00ff004c004c00,0xffdd0000cccc0000,0xff55ee00ffffcc00,0xdf55df5500000000,0xe000e000e000e00,0xe0ffe0ff00000000,0xffe0ffe0e0e0e0e0,0xe0ffe0ffe0e0e0e0,0xee0eee0e00000000,0xe0eee0eee0eee0ee,0xee0eee0e0e0e0e0e,3974950124,0xffffffff4c4c4c4c,0xff00ff00a000a000,0xf5f5f5f5a0a0a0a0],[0xdfdfdfdfcccccccc,0x80808080cccccccc,0xeeaaeeaacc00cc00,0xdd55dd55cc00cc00,0xf300f30000000000,0xa0eca0eca0eca0ec,0xf000f000c000c00,0xf000f00cfcccfcc,0xcfcccfccffccffcc,0xc4c4c4c400000000,0xfdfdfdfdcccccccc,0x8080808cccccccc,0x3131313100000000,0xfff5fff5ff00ff00,0xf500f500000000,0x3f0f3f0f00000000],[0xf000f003f003f00,0xff0aff0ace0ace0a,0x3f003f000f000f00,0xa0a0a0aff0aff0a,0xaff0aff0a0a0a0a,0xc0f0c0f0f0f0f0f0,0x55ff55ff44cc44cc,0x3311331100000000,0xf050f05050505050,0x20aa20aa20aa20aa,0xffafffafaaaaaaaa,0x5505550500000000,0xf300f30033003300,0xeeeeeeeeecececec,0xffaaffaaffa0ffa0,0xeecceecccccccccc],[0x44cc44cccccccccc,0x55aa55aaaaaaaaaa,0xeeaaeeaaaaaaaaaa,0xf0c0f0c0c0c0c0c0,0x7070707070707070,0x7700770077007700,0x7777777700000000,0x1f001f001f001f00,0xee00ee0000000000,0x11ff11ff00000000,0xe0e0e0eeeeeeeee,0xee00eeeeeeeeee,0xd0d0d0d0d0d0d0d0,0xf2f2f2f222222222,0xff22ff2222222222,0xf4f4f4f444444444],[0xff44ff4444444444,0xf300f300f300f300,0xf3f3f3f300000000,0xccffccff00000000,0x33003300ff00ff00,0xff00ff0033003300,0xfa00fa0000000000,0xfa00fafafafafa,0xf0c0f0c0f0c0f0c0,0xf0f0f0f0f000f000,0xafafafaf00000000,0xcfcfcfcf00000000,0x30303030f0f0f0f0,0xfaf0faf0aa00aa00,0xf0a0f0affaaffaa,0xf0faf0fa00aa00aa],[0xf5f0f5f055005500,0xaaaaaaaa00aa00aa,0x50505050f0f0f0f0,0x2a2a2a2a2a2a2a2a,0xffc0ffc0c0c0c0c0,0xa8a8a8a8a8a8a8a8,0x8a8a8a8a8a8a8a8a,0xff30ff3030303030,0xdd55dd5500000000,0xfcf0fcf0cc00cc00,0xaa00aa22aa22aa,0xfff0fff0fcf0fcf0,0xf000f030f030f0,0xf555f55500000000,0xf500f50055005500,0x550055005f005f00],[0x555500005f5f0000,0xe000e000eccceccc,0x93939393cccccccc,0xa05fa05fff00ff00,0x39393939cccccccc,0xaf50af5ff00ff00,0x55a555a5aaaaaaaa,0x3c333c33cccccccc,0xaffaaffafafafafa,0xffe0ffe000000000,0x1f001f0000000000,0xe000e000ff00ff00,0x1fff1fff00000000,0xfef0fef000000000,0xf1fff1ff00000000,0xef0fef0f00000000],[0x10f010f0f0f0f0f0,0xe000e000f0f0f0f0,0xeee0eee000000000,0xe0eee0ee00000000,0xf111f11100000000,0xeee0eeeeeeeeeee,0xe000e000eeeeeeee,0xe000eeeeeeeee,0xe000e0eeeeeeee,0x1f111f1100000000,0xe000e00eeeeeeee,0xffddff0000000000,0xb0ffb0ff00000000,0xb0bbb0bb00000000,0xf444f44400000000,0xf444f44444444444],[0xf4fff4ff44444444,0x4f444f44ff44ff44,0x44f444f4f4f4f4f4,0x13ff000013ff0000,0xec00ec00ecececec,0xffff00004c4c0000,0x5fff5fff4ccc4ccc,0xa000a000eccceccc,0xcc4ccc00cc4ccc00,0x3313330033133300,0xff5fff0000000000,0xdf5fcc00df5fcc00,0xeca0eca0cc00cc00,0xdfdf0000cccc0000,0xccdfccdfcccccccc,0xcc80cc80cccccccc],[0x5fff000000ff0000,0xdf5fdf5fcc00cc00,0x135f135f00000000,0x5f4c5f4c00000000,0xa080a080ffccffcc,0x5fdf5fdf00cc00cc,0x5f135f1300000000,0x135f0000135f0000,0xeca0eca000000000,0x5f5f00004c4c0000,0xa000a020a020a0,0xffffa0a0ececa0a0,0xeca0eca0ffa0ffa0,0x5f5f0000005f0000,0xffffa0a0a0ffa0a0,0xeca0eca0ecececec],[0xfdfd0000cccc0000,0xfdf5fdf5cc00cc00,0x31f531f500000000,0xf5c4f5c400000000,0xa080a08ffccffcc,0xf5fdf5fd00cc00cc,0xf531f53100000000,0xccfdccfdcccccccc,0xcc08cc08cccccccc,0xf5ff000000ff0000,0xce0ace0aff0aff0a,0xeac0eac000000000,0xba30ba3000000000,0xae0cae0ceecceecc,0xf0d0f0d0c0c0c0c0,0x30ba30ba00000000],[0xf0faf0fac0eac0ea,0xc0eac0eaf0faf0fa,0xa0f0a0f0ecfcecfc,0xa0f0a0f0fff0fff0,0xee00ee00cccccccc,0xcc44cc00cccccc00,0x3311330033333300,0xff55ff0000000000,0xdd55cc00ffffcc00,0xafaaafaaff00ff00,0xeca0eca0fcf0fcf0,0xa0eca0ecf0fcf0fc,0xa0ffa0fff0f0f0f0,0x20aa20aa00000000,0xce0ace0aeeaaeeaa,0xeca0eca0eeaaeeaa],[0xf0ccf0cc00cc00cc,0xfcc0fcc00cc00cc,0xf555f555c444c444,0x5f555f554c444c44,0x50f050f070f070f0,0xf050f050d050d050,0xaaa0aaa2aaa2aaa,0xaaa0aaa0a8a0a8a0,0xaa0aaa0a8a0a8a0a,0xa0aaa0aaa2aaa2aa,0xa0aaa0aaeceeecee,0xaaa0aaaffaaffaa,0xeeceeececccccccc,0x55f50000ffff0000,0xa0aaa0aaffaaffaa,0xfff0fffff00ff00],[0xf0faf0faaaaaaaaa,0xf0a0f0a0aaaaaaaa,0xaaf0aaf0f0f0f0f0,0xf0aaf0aaaaaaaaaa,0x33cc33cccccccccc,0xccf0ccf0f0f0f0f0,0xf0ccf0cccccccccc,0xf8f8f8f888888888,0xff88ff8888888888,0xffe0ffe0ffe0ffe0,0xfef0fef0fef0fef0,0x10f010f010f010f0,0xeee0eee0eee0eee,0xeee0eee0eee0eee0,0xee0eee0eee0eee0e,0xe0e0e0e0eeeeeeee],[0xee00ee00eeeeeeee,0xdd00dd0000000000,0x22ff22ff00000000,0x2020f0f02020f0f0,0xffddff00ffddff00,0x2200ff002200ff00,0xf222f222f222f222,0x22f222f222f222f2,0x22ff22ff22222222,0x4f004f004f004f00,0x4f4f4f4f00000000,0xbb00bb0000000000,0xf444f444f444f444,0x4f444f444f444f44,0x4f4f4f4f44444444,0x5fff00005fff0000],[0x5fff5fff00000000,0xa0ffa0ff00000000,0xdfdfccccdfdfcccc,0x8080cccc8080cccc,0xff5fff00ff5fff00,0xa000ff00a000ff00,0x5f005f00ff00ff00,0x5f5f0000ffff0000,0x5f4c5f4c5f4c5f4c,0xb3a0b3a0b3a0b3a0,0xececececa0a0a0a0,0xb3b3b3b3a0a0a0a0,0xa000a0a0a0a0a0,0x5f5f5f5f5f005f00,0x32fa32fa32fa32fa,0xfa32fa32fa32fa32],[0xfafafafa32323232,0x5ff05ff00000000,0xfa00fa00000000,0x5000500ff00ff00,0xfafafafafa00fa00,0xfafafafa00fa00fa,0xfa00fa00fafafafa,0xaff0aff00000000,0xf5c4f5c4f5c4f5c4,0xace0ace0ace0ace,0xf5f5f5f5c4c4c4c4,0xa0a0a0acececece,0xfa0afa0afa0afa0a,0xfafafafa0a0a0a0a,0xf5f5f5f5f500f500,0x50ff50ff00000000],[0x50005000ff00ff00,0xff50ff5050505050,0xeecceecc00000000,0xbb33bb3300000000,0xddffccccddffcccc,0x8800cccc8800cccc,0xa000f0f0a000f0f0,0xa000a000f0f0f0f0,0xeac0eac0eac0eac0,0xba30ba30ba30ba30,0xaa00aa00eecceecc,0xaa00aa00faf0faf0,0xfffffffff0a0f0a0,0xffaaffaaf0a0f0a0,0xffaaffaa0f0a0f0a,0xf0a0f0a0ffaaffaa],[0xf0a0f0a000000000,0xf0a0f0a00000000,0xa000a0f0f0f0f0,0x30ba30ba30ba30ba,0xff55ff55cc44cc44,0xaa00aaf0faf0fa,0x5f0f5f0f00000000,0xeeffeeffcccccccc,0x44004400cccccccc,0xd5c0d5c0d5c0d5c0,0x5d0c5d0c5d0c5d0c,0x55005500ddccddcc,0xaaffaaffa0f0a0f0,0x55005500f5f0f5f0,0x5f0f5f0f55005500,0xddddccccffffcccc],[0x8888cccc0000cccc,0xa0a0f0f00000f0f0,0xff55ff00ffffff00,0xaa00ff000000ff00,0xeaeaeaeac0c0c0c0,0xbabababa30303030,0x55445544ffccffcc,0xaaeeaaee00cc00cc,0xfaaafaaaf000f000,0xaafaaafa00f000f0,0xfff0fff0aaa0aaa,0xfff0fff0aaa0aaa0,0xff0fff0faa0aaa0a,0xf0fff0ffa0aaa0aa,0xfff0fff0ffa0ffa0,0xf000f000faaafaaa],[0xf000f0aafaaafa,0x5f005f000f000f00,0xd5d5d5d5c0c0c0c0,0x5d5d5d5d0c0c0c0c,0x55dd55dd00cc00cc,0xf555f555f000f000,0xaaa0aaa0fff0fff0,0x55f555f500f000f0,0x5f555f550f000f00,0xd500d500d500d500,0xd5d5d5d500000000,0xfc00fc0000000000,0x3ff03ff00000000,0xfc00fc00fcfcfcfc,0x5d005d005d005d00,0x5d5d00005d5d0000],[0x5d5d5d5d00000000,0xcf00cf0000000000,0x30ff30ff30303030,0xcf0fcf0f00000000,0xcf0fcf0fcc00cc00,0xf3f0f3f00000000,0xf0c0f0c0ffccffcc,0x55dd000055dd0000,0x55dd55dd00000000,0xfcf0fcf00000000,0xfcf0fcf00cc00cc,0xf3f0f3f033003300,0xdd00dd0055005500,0xcf00cf000f000f00,0xfff0fff0ccc0ccc,0xfff0fff0ccc0ccc0],[0xff0fff0fcc0ccc0c,0xaa00aa0088008800,0x55005500dd00dd00,0x55550000dddd0000,0xf000f00cf00cf00,0xf000f000fcccfccc,0x33ff000000ff0000,0xfaaafaaa00000000,0xfcccfccc00000000,0xf333f33300000000,0x555f0000555f0000,0x555f555f00000000,0xfffafffaaaaaaaaa,0x5550555000000000,0xfffcfffccccccccc,0x3330333000000000],[0x55f555f500000000,0xffcfffcfcccccccc,0x3303330300000000,0xfafffaffaaaaaaaa,0xfa00fa00aa00aa00,0x444444444c4c4c4c,0x55005500f500f500,0xffaaffaaafaaafaa,0xaa00aaa0aaa0aa,0x5f005f0055005500,0x50f050f0f0f0f0f0,0xf0a0f0a0a0a0a0a,0xa0f0a0f0f0f0f0f0,0x30f030f0f0f0f0f0,0xaa88aa8888888888,0xaa22aa2222222222],[0xf030f03030303030,0x88aa88aaaaaaaaaa,0xaaa0aaaaaaaaaaa,0xa0aaa0aaaaaaaaaa,0x5555000055ff0000,0xffffffffaa00aa00,0xf0a0f0a0f0a0f0a,0xf0f0f0f0a0a0a0a,0xff00ff00aa00aa00,0xf0f0f0f050505050,0xff00ff0055005500,0xfcfcfcfc00000000,0xaa88aa88aa88aa88,0xaa22aa22aa22aa22,0x88aa88aa88aa88aa,0x22222222aaaaaaaa],[0xaaaaaaaa88888888,0xaaaaaaaa22222222,0x88888888aaaaaaaa,0xfaaafaaafaaafaaa,0xfcccfcccfcccfccc,0xccc0ccc0ccc0ccc,0xfffffffff000f000,0x5555555550505050,0xff00ff00f000f000,0xaaaaaaaa0a0a0a0a,0xaaaaaaaaaa00aa00]]
def stop_P_6 : List (List Nat) := [[441,455,482,410,481,483,54,459,425]]
def stop_d_6 : List (List Nat) := decS stop_W 36 [0xa8ed160350a7bba6,0x325f5d180d70350,0x1695a6025a978d16,0xd6032519ed6388d5,0x44970989703541ae,0xc4170fa250c1632,0x70279417ea703279,0x4d294163279417eb,0xd41634a794176039,0x9170943d70394d33,0xc41639b279416327,0xd603251bed6039bd,0x372d4189603541ce,0x416098d2553d4170,0x8d5caec160a8d5ec,0x897258a41b90970a,0x1b909f972541b909,0x70364c449a4d7254,0x959c6325b8d4182d,0x2541b4dea73a327,0x54ded60341c4d6a6,0xd4d703251eed6032,0xfed1c4d70254163d,804]
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_6 34 [0x262462024804373,0x1051010105f21f05,1001517072]) stop_cfg (LevelN_nil true stop_T 5) rfl rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 36 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[441,482,459,425,410,54,481,455,401,303,291,50,180,433,430,424],[451,408,247,440,431,363,398,407,213,436,405,413,479,202,236,467],[414,233,443,508,478,484,412,409,302,491,497]]
def stop_d_7_0 : List (List Nat) := decS stop_W 168 [0xa43b7050a471d3b6,0x703265b1ac703580,0xa1ba70306d257a1,0x350a199ba703529,0xdba70350a16d1ba7,0xa171dba60350a1c8,0x1703257a7bba7050,0x6541e4d70325d8d4,0x41703e0d25b41732,0x32dc5b417032795b,0x8d41703e8d254170,0x30fd25b4170325f,0x5b4170325b411fd7,0x325b2fd417032d8d,0xb4173265b41e4d70,0x2f8d5b41703e8d25,0x60250a4171de9803,0xa4100d70350a4fc,0x1703e0d50a417035,0x350a47b6031b50a4,0xa4aa6037950a4170,0x170350a41f970350,0xa413fd703581d0a4,0x7034fd50a4170350,0xd0a417035fd50a41,0x580a4171d70356f,0x7fd7050a4171de97,0x50a8fd4170350a41,0x41703580a180d703,0x32509d41703259fd,0xd417032592d47b70,0x32bfd54170325af,0xdfd417032541cfd7,0x18032541efd70325,0x41ffd7031b2509d4,0x3519d16d4170325,0x4110e703254100e7,0x3257a18980d80325,0xd41703258f5d4180,0x257a91daa70325f5,0x4170326529d41803,0xe252c416032529d,0x2c4170258a2c4172,0x2582c4189801b25,0xc41f970252c41897,0x73265f4d4aa70252,0x9473d170325430e1,0x73258a490d170327,0x5490d170325440e1,0x7325c5890d173279,0x590d17325490d189,0x25490d1f97310d26,0x1ab703251ab26d73,0x3250e54173a32795,0xe541703260e54170,0x703254180e703270,0xa905d1703254190e,0x70325a983d170325,0x1d15a70325a1d15a,0x3265a915a80325e,0x1d418038b5a1d417,0x8b65a9418038b25e,0x9703a2d25a941803,0x1d41c97025a9191c,0x8325e1d41697025a,0xa90c173265a94169,0xd7025a917ea70325,0x25a94180325a9193,0x7038b25a9597039b,0xe1d18038b5a9a1d1,0x8b65a917038b25a9,0x1d703a2d25a91703,0x9a1d10b70325a91f,0x970365a910b7035a,0xa91c97025a9a1d1c,0x70325a91f0d70265,0x939d7325a9e1d169,0x265a91697325a916,0xa0e7325a9169da73,0x39b25a917025a917,0x91770325a91b1d70,0x70325b0e160bc25a,0x1695a8325483d169,0x3251b2d5a732654,0x5175a7034a5175a7,0x3505d10b5a70fa2,0x75a749d3251695a7,0xe25175a70388d51,0xa732583d1695a70c,0x510b5a703251f1d5,0x5a702651c95a7036,0x651695a703251f0d,0x5a73251695ada732,0x251b1d5a7039b251,0xd0e70bc25175a703,0xfa2541c2d7032541,0x41c97032541e0e70,0xa2d2541c9708b65,0xd5417c1d38b65417,0xd3a2d25417038b59,0x1f0d7039b25417c1,0x38b6541697038b54,0x9f1d73a2d2541697,0x541c90b09802541c,0x10b706541c90b702,0x6541690b7c1d3654,0xdc970fa25410b73,0x2654169c9702541f,0x41c97254169c9da7,0x2541b2dc970250c,0x93dc9704a5417c97,0x709b2541c9702541,10000997833]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 36) (nx := stop_x_6) (decH stop_P_7 1095 [0x3b0f803a053c81f3,0x350392080753b0f8,0x4ca3804384383230,0x91f34383435e1f43,0x43b984ca38048433,0x241aca4183030343,0x6892893947404da4,0x352a4ab950ea5052,0x4a24b9404da4044a,0x1510150519404246,0x40b9419352a53432,0x4da404394da41a19,0xc1f508420404b940,0x26893890604b9462,0x32a419b9505ea505,0x43404342391903b9,0x980a1f8383a09943,0x42424083921a1f8d,0x1369352a33913542,0x7b1fa93569434a1f,0x6a1fa9d9ca7a1fa9,0xa94691f404394a94,0x9d93b0fa93a94740,0x695153037569790a,0x694043943a1f4343,0x2a32a3543a1f4743,0x4691f404394a9435,0x4a1f6936934740a9,0x500950503535043,0xa03a0b9054340095,0x9569530375697903,0xa380805053943436,0x2293694313693512,0x49d0f49d0f37424,0x7940207407982474,0x3407027947404040,0x47a1943793631349,0xa407449ca1f19407,0x45896e1f0ca1f041,0x4204da1f79206e1f,0xd93041479474040,0x269796979420159,0xc1f4204236943037,0x142420742c92341c,0x841a31231407039,0x860686798494a474,0x9849819e970819,0x91e9049da1f60496,0xe919819839259e90,0x7408297082970229,0x2592970829708194,0x8132602409896043,0x410092500963752,0x6262656328892515,0x910251363020392,0x3960962376092097,0x91f62b91f6562529,0xf50962036090575b,0x91609560958097e1,0x13b1f39102510210,0x9625131f923b1f63,0x9262896263392658,0x2571718916251263,0x9474264247547516,0x1509609209724173,0x2939609017524239,0x2176257121295295,0x507097e1f5091896,0x1289516251265609,0xb910160970929097,0x6515290924721609,0xa119f907010101,0x9329e9100a131f91,0x9098e1f189291291,0x9309168e1f100a11,0x712e901906100a11,0x10175291532170e9,0x1015105295257125,0xa13290910707120,0x9133917101016010,0x9125923153132139,0x1f7101991671718,0x5107271716712120,0x1704271252025250,0x13438a3271201712,0x7517617152901714,99203445239783456,0x7103091610091991,4574101817856018]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 208 [0xc901e6025f0e1c96,0x1611e2541c960251,0x2520d1c9602521e4,0x31e417025bb1c960,0x70254102dea70325,0xd136d703269d5469,0x65416936d8032579,0x5d702541e4169732,0x15d46d80325189d1,0x65416915d8032541,0x970356d541f1d732,0x51e1697356d65416,0x7032561e16970325,0x1e69703541f0d46d,0x6541f0d697025417,0xe41703541f0d1a73,0x3254191e7032581,0x1916970254169ea7,0xe7032541a1e73654,0xd2541697032541b1,0x1e7032541c1e73a3,0x2d2541697032541d,0x169836541696a731,0x654169098326542a,0x697032520d169732,0x24497b3d70325bb1,0xd47703250c449703,0x254497ea7032599,0x4970983284497097,0x7032449789732654,0x5a9d477039b25449,0xd703250c4597032,0x2794759703247590,0x7597032475989703,0x3264759e97032dc4,0x66d597039b254597,0x70325bb759703254,0x41722d703241776d,0xc17032b9d4177326,0x50c41e1e73a03250,0xc4170325f1e41702,0x320c41997032290,0xc41e9703280c417,0x11a703650c417032,0x25478d1770350c4,0x7ea9970229417ea7,0xe97028417ea70241,0x2417eb99802417ea,0x1b2d7328417eb703,0xfa2519177032519,0x725d703279419178,0x7036541c9d703241,0x193d9a703235d417,0x8032794179a80325,0xa178980327942a17,0x2541b2d02e703242,0x94177034a2941770,0x73a327941770fa22,0xa41799703245d417,0x4170fa2417997034,0x94d4a54170394d25,0x177034a54112e703,0xa417d9d7034a33d4,0x9d7022e254177034,0x32532e417032417e,0x7097032794170980,0x3241709898327941,0x9e98328417091a80,0x39b2294173264170,0x41770322941b1d70,0x279486d1780bc229,0xd803296d79417803,0x17a6d80327941743,0x3279417898032794,0x417da73267941770,0x97039b2419973279,0x241799703241b1d9,0x8032f9d4178980bc,0x178970324b6d1789,0x1703417891a70364,0x3284166d7039b284,0xbb177032820d1770,0xe97036dc41770328,0x39b28a417039b241,0xc417039b24101d70,0x541b1d42e7039b24,0x2e16052e25417702,0xfa255d541703256,0x54170321ad50ad17,0x513ad2ad70272e2b,0x2e703282e5417032,0x22b541ea70325419,0xe5417322b541eb70,0x7032541b2e7032a2,0x2e54173a3d22b541,0x17032d2e5417032c,0x5e2e17034adc6d54,0x322b5f2e170322b,0xd5ad70322b81d417,0x3e2b54170354165,0xd170354165d1a702,0x22b5bb170322b520,0x3970324176d39703,0x325d6d173264122d,0x3970328d6d4173a0,0x2841eb39702841ea,0xd3970fa251913973,0x235d413970324125,0x397032416ad39703,0x22941397034a2941,0x17032417ad3970fa,0xad4a5417038ad254,0x7034a33d41397038,0x13e417032419ad39,0x328a41093980325,0x1aad70372d229417,0xbc22941397032294,0x397032d2d8413980,0x4189391a70364189,0xbad70372d2841703,0x32820d1397032841,0x8a4170328bb13970,0x264cad13980372d2,0xd7034a541e2d703,0x5416bf97025416ba,0x9803530d413c702,0x2523e4173258413c,0xdad60325433e1703,0xfa5191d96035191,0x411d603258443e18,0x34a5c3d41703232d,0xd4170fa25c3d4170,0x6d6c51917036c530,0x36c553d4191803e,0x41803e6d2553d418,0x6c25417036c2553e,0x32553d41ead8098d,216159108720]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 36) (nx := stop_x_6) (decH stop_P_7 898 [0x20230fa023093020,0x965009705a507070,0x10299e1f613b1f12,0x630390269e1f2916,0x2709710ae1f1650,0x6b1f15010ae1f127,0x5010297415b1f10,0x5053405603923906,0x76709055b1f01036,0x1627870701026739,0x202702072290297,0x20a9070606260762,0x619060906703a606,0x101ab1f0b162600b,0x2020360360610610,0x201202161219a101,90371193335575041,0x2058050193191612,0x7ce1f02163908030,0x5026030303095050,0xde1f808656362607,0x6560206050251732,0x9951016060862020,0xa7e1f60707063056,0x373650d81f3a6055,0xee1f031f3683031f,0x683a050605058053,0x165682632fe1f60,0xa1ce1f31010f901,0x1ffa021ade1f1310,0x130413510fe1f1ee,0x710190105012910,0x613160f1f15a1f16,0x16101b1819101193,0xf1f5591631b15119,0xf1f5591510101500,0x1995013915101502,0x2f1f10515a1f1010,0xa01b91b1511916,0x1905075081816101,0x903f1f195021909a,0x31517156101900b1,0x211a216019019161,0x54f1f1528923f1f8,0xf1f1201212195252,0x2eb1f15013153124,0x9214a2fb1f121816,0xf1f5260602290913,0x12015f1f20c1f265,0x15f1f21c1f151256,0x7151012594f1f120,0x1f2161050a01b910,0xf1f49134302672b9,0x6f1f091049090296,0x806049080490808,0x2020978709849849,0x2072097f1f172070,0x9174104907f1f127,0x1808080819720720,0x4931849068098079,0x316a013181910813,0x1080107981890149,0xf1991016a16a5917,0x28080790191802c1,0x249879149312dd1f,0x14924c1f2498f1f1,0x94add1f8f1f14910,0x88f1f2c1f2020927,0x2e94107020363534,0x4350250803453925,0x5851908239403038,0x1085903809363160,0x59018fa9f1f58090,0x1903928983199f1f,32920]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 179 [0x1913b80fa51913b6,0x3273e5417035c58,0x8413b80325483e17,0x3254193e703d2d5,0x1a3e7032794121d7,0x325caf6d1703254,0xec1cb60325ec1cb7,0xb96025ec41b97035,0x541b975d605ec41,0xc1b96025caec1b97,0x5ca1b975d605cae,0x8aca170265ca1b97,0x98031b25ca170325,0x5ca189703258ca18,0xaa7037c265ca7032,0x325ca1f9703265ca,0x1b9cb70325b3e160,0x9703258a1cb70265,0x251cbf9703251cb8,0xd3e6025c3e1b9603,0xe3e2541b960251b9,0x3e41602530d41b97,0x602541b9a0d7025f,0x41b909812d2541b9,0x725841b909702529,0x8a41b9726541b909,0x89801b2541b97025,0x541b9897025841b9,0xf9702658a41b9802,0x2520d1b9602541b9,0x149098025bb1b960,0xb2541490983258a4,0x9832541490989831,0x4e1898325414909f,0x7c258a4498032540,0x497032654c449803,0x32514e41703264c4,0x140d703254124e70,0x32dc4140d7032794,0x140d703254134e70,0x131d07de980325bb,0xd7035bb131d60254,0x54159831b2545917,0x3265fad459832679,0x41803258a459aa80,0x2d0bd80325b8d30d,0x4182d44e80325418,0x70325bb182d70325,0x59c9973a0325299c,0x70327959c473a032,0x59c4f970325c589c,0xd703254b0df97032,0x417bea70327941a0,0xdb70279541ea7025,0x25c581ea702541ea,0xaaa70254151dea70,0x2541eaf9702541e,0x41eb70325417beb8,0x7325c581eb732795,0x529191732541ebf9,0x73a3279519170fa2,0x19199703245d5191,0x3254191b4d80fa25,0x4e417032554e4170,0x310d5191aa703256,0x4170365419163d80,0xcc8a416a7036574e,0xe7034101df96a703,0x9a80ddb803654184,0x703294e541703251,0x2541fc7034a541fc,0xd7034a541d3d70fa,0x1b25416034a54185,0x17b7032541a4e7fa,0xfa25417b7034a54,0x533d41734a795416,0x34a541b4e70345d,0x1d4e7034a5c4e417,0x34a541e4e7034a54,0x5e7034a541f4e70,0x3254115e7034a541,0xd731b254127d0980,0x51d0983279510943,0x3254125e7326541,0x535e170bc2541fc7,0x1b254145e7031b2,0x17d7031bd25427d7,0x254155e7032542bd,0x7b7032f2d417b703,0x7954137d80bc2541,0x327954137dda8326,0x541703296d586d17,0x51a6d43d703d2d79,0xdb80327941f97032,0xd541db8032d2d541,0x342dd2d54170323b,0xd8035447d1891a80,0x4d89803254b6d157,0x54165e897032541b,0xbd6032675e541803,0x6585e418035bd254,0x9703264c41e98032,0x17bdf9703256bd1f,0x60254167df970325,0x25495e17032548bd,0x417037c25477d703,0x7c25463d703cc24c,0x1d70325a5e41703,0x38b64c4170324c41,0xc4170364c41a4d70,0x64c4195d8c1d3264,0xa73264c4195d7032,0x1d4daa7032548bda,0x703259bd4f970254,0xd4df970325487df9,0xd803251b5e602541,0x5e41703254e3d163,0x3cc2abd4170325c,0x4177d70325d5e417,0x9703241c4d60328a,843171039]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 36) (nx := stop_x_6) (decH stop_P_7 986 [0x9019497081900903,0x7020323027042034,0x20706c1fa90a9020,0x9a90a9af1f020203,0x9bf1f02020207030,81100116984899882,0x6928c1f207424204,0x1f4242074242c972,0x170240410212149c,0xac1f169371469017,0x2c98120397247392,0xc98492807e928070,0x932309302059371,0x209202020fa0092,0xa0093df1faa019aa,0x9020c92cc1fef1fa,0x232c91aacc1f0900,0x1f2c9200902070c9,0xc1f20dc1f2df1fdc,0xec1f2c900910712d,0x936aa0820231ef1f,0x1f0bdf1f83fc1f36,0xf1216021626242ef,0x1030303030102ff1,0x1310313120159a10,0xf0917a1421610399,0x9b983902002f002,0xa0f474084902002f,0x5a88a0480404808f,0x48f9488a102f4040,0x95079474081a102f,0x6d98796370d97960,0x2f4783849137161,0x40478ee1f5a43782,0x8065009497070809,0x70505a03031f0406,0xfe1f84932f902596,0x434359e944950449,0x8414841102f89a43,0x1f9143434343404,0x70207020202f77a,0xd1f40a12712059d9,0x2181d1f302f24240,0x3932d1f21994302f,0x9099182971081929,0x3510399503293192,79154053362293033,0x8a18290991192971,0x6a1b191319293391,0xa691f4d1fd99a419,0x1986194d1f46ad96,0x6099561964163995,0x1fa0f15290991191,0x6d1f151019950139,0x991191510991191,0x1f369313298a1829,0x987229083f1f43fc,0x2f1237269232932,0x2292402f17d1f324,0x93298d1f2c94c947,0x2f40912421213132,0x2f4646194964850,0xa853284034149405,0x4962124040421652,0x91ea632120202021,0xc989d1f169371e93,0x40252e941071371,0x520204201710125,0x91370203910d9205,0x159520255917121f,0xc903907a2418912,0x20ad1f259f920702,0x890893135617a21a,0x5ff1fbd1f505ad1f,0x3202ea2632301503,0x405972595250202,0x68635a0879593585,0x602f05ec1f137161,0x814b940485101596,0x7905a1f390580803,0x9370819602f77902,0x2c94740841924195,0x2f2cd1f25251cd1f,0xdd1f12ba58482570,0x4ba302fd91ba2842,6166055860953]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 555 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[441,459,425,482,401,410,398,180,54,408,455,303,202,481,433,421],[213,291,432,50,430,451,247,431,188,477,210,302,440,397,197,215],[407,436,435,236,184,208,411,439,424,467,217,233,194,203,212,284],[269,429,363,246,460,181,190,295,286,183,393,163,437,405,267,193],[179,175,462,413,406,471,256,191,261,418,412,192,324,244,138,450],[277,280,420,231,343,357,370,474,395,187,189,205,214,229,251,245],[281,296,463,342,377,426,573,582,584,608,399,428,228,414,409,243],[265,275,826,294,908,443,326,341,485,486,182,427,547,206,555,591],[219,616,626,633,637,48,659,694,695,704,708,710,235,755,756,445],[765,772,778,271,808,831,849,298,878,887,900,925,320,327,336,345],[348,165,999,373,376,394]]
def stop_d_8_0 : List (List Nat) := decS stop_W 52 [0x1cbd80326541bbd8,0x252941dbd8032584,0x1803258a4152d803,0x152d898032e5e584,0x3f5e26541803254,0x43b603254152df98,0x32587a43b80350a,0x57a1ac80325b1ac6,0xa603250a1ba70326,0x5297a1ba80350a1b,0x703257a199ba8032,0x541e4d7032541ebd,0x970350d25b417032,0x25b41e970325b419,0x11a8032655b41803,0x6e25b41703255b4,0x4d70325b41ebd703,0x3265b4170325b41e,0x197d70325b411a70,0x324197d1a703264,0x171d60250a4171d7,0xd70325fbd4170254,0x5290a4170325410c,0xfb70350d50a41703,0x350a419970350a41,0x41e98032580a4180,0x703650a41703250a,0xa16d4170350a411a,0x70316e50a4170350,0x4126e70350a41c8d,0x7050a4171d60350a,0x410cd70350afbd41,0x9703580a4170350a,0x5841a7d70350a41e,3]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 951 [0x9129829129129129,0x1012912912912922,0x1018c2192109018c,0xc109179494149019,0x1019014914149bb1,0x1291492959149029,0x410197a416157959,0x2959141590b0f50d,0x297a32907a38137a,0x4121934910937931,0x2b0f69792b939c2c,0x26264e1ff0d24669,0xb4f0d47c4f2df0d4,0x19045f2d47c47c43,0x2003d20939739040,0x1003d10107e1f310,0xe1f2726926972020,0x1f6900d27279e1f8,0xf291fbe1f2ae1f09,0x42542127291f7ce1,0x240542452458e1f2,0xea459e1f2524de1f,0xaee1f60613d092cb,0x68970c13d6096cbe,0xc090e90649189149,0x39fe1f70e9070970,0x200f1f2092092092,0x39039e939092cb39,0x5209109cb1f1f390,0x2f1f392397392a52,0xe910709739090e9,0x9509703d8717ba7,0x787019868093f1f8,0x809398109509fe1f,0x92e9070e98395109,0xd14f1f891da2727e,0x7272417209239110,0xf209209209209202,0x513d092cbea205f1,0x9ea7f1f50506f1f,0x970c13d5209209cb,0xf1f492892496f1f8,0x7097090c090e908,0x9503d7ba9f1f70e9,0xe96f1f809af1f80,0x27272e92e909f1f7,0x2727209bf1f2da27,0x1e929b0f7ba0a027,0x202172ab0f271727,0x626201d4e1f24ad9,0x206cf1f586262062,0x7ba6baf962601d4a,0x2f90611d60961676,0x269211d711d70e98,0x6db7272727270921,0xc00d1ecdbdf1f6db,0x621a1f26168e1fe,0x1f521581812ef1f6,0xf1f23a23a220d21a,0x126c002f2fa2620f,0x26cb102f3a218182,0x3a6202f3a0626a1f,0x1f523a60969e1fcb,0x57287f2d83b43b6a,0x8d9809268528209,0x81c1d682828687f9,0xa6512124717c1d10,0x73a147123d613a23,0x91017f9cf1f23d01,0xd670302f6ba670e,0x2f63a676d9627670,0xd27272e9070e9040,0xd92727502f23a200,0x6ecdbdf1f6db7272,0xde9626ae1fec00d,0x263a602f6064a06f,0xd2391f523a58283a,0xa20702f23a23a220,0xde93a6cb102f3ae,0x3a6802f3a064a06f,0x1f523a63a6be1fcb,0xa26c902f2fa26249,0xf4af0d4a23afa823,0x62626ce1f01d4e1,0x2f6bab02f0a02f2,0x2f63a6700d67ba3,0x27611d624a0611dc,0x3a200d27211d70e9,0x2024c0f2727d02f2,0x8700de02f7f2d3b7,0x7a02fc1d82868286,0xa73a03a7c1d3ac1d,0x723d063a23a00d03,0x2f23d3a73a0c73a,0xf16c0f73b5a03a7b,95936]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 57 [0x2d41803541e9a7d7,0xd2592d4180325299,0x32592d41fb80350,0x4fc7032592d41998,0x3254136e703257a,0x100d803258a7a418,0x32546e41703257a4,0x41703e0d257a4180,0x1b257a418032556e,0xd41703257a47b703,0x327957a418032519,0xcd8032587a180d80,0x25411cd703258411,0x90342d2587a41903,0x41898032587a4189,0x32566e41703257a,0xa4aa80325dc7a418,0x3257a4aa7032657,0x2cd8032657a191d8,0x325412cd70326541,0xf9903cc2657a4190,0x7a41f98032657a41,0x18032576e4170325,0x3cd418032581d7a4,0x325f3d4b0d703265,0x196e7032586e4170,0x3258f3d41803254,0xd411a70365f3d417,0x252c41a6e7035f3,0x1c6e70b6e252c417,0x25292c4170252c4,0x82c4170252c41fb7,0x11a702652c417025,0x2529f4d4180252c4,0x41c83265f4d41703,0x2d6e54170361d258,0x6e703258a411c803,0x1b25411c8032541e,55305581107203]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 929 [0x9515db041710e941,0x5219525109515050,0x21bac20d251b50e9,0x2521b2020f02f2ac,0xa025012ffa2fa2ac,0xa21b209109fa6c2f,0xf5050515112fea5e,0x251b51b50e952212,0x1f4394db421b5195,0xbdf1f4db409db40a,0xc0fdb1db4119524d,0x9517c0f4312f1017,0x95150575c939510c,0xa150950412f5050,0x95c951c5bb55a565,0x512f53a1f1047101,0xf5109513a1f15151,0x39215b80f5bb1ef1,0xf02f220d397220d2,0x39232ac123923920,0x2f8269ff1f20f1f,0x926c21ac2612f32f,0x1c923a20012f26c0,0x209290d32fa121c9,0xf712f269002f20a1,0x52fa2fa2812f3012,0x7a1f39214392c9fa,0xea102f6ea239de1f,0xa525239ea112f519,0x2ea09912f52cb392,0xa12f5050212f522a,0x394c52a525239239,0xf51f1f395bc50575,0xa202f50b12f50212,0x59c0f53959c0f55,0xe02f80090090407,0x8187c9040c12f2c9,0x59c959c97c970d90,0x591c965973b59e90,0x59c973b70e906c91,0xc70e90759e9059c9,0xc91818109592092a,0xc12f51d12f083905,0xbc955a8590959509,0xc91e12f58b653958,0x15095158b515cc0f,0x5c95cc0f55a5654b,0x970e906891649739,0x6541414170e91073,0xa5bb1652f1f15051,0x51bab95150510152,0xb91565ba6f12f57c,0x1ba3903925b92195,0xc2397c302f67c392,0x535626f12f507107,0x3535350751373032,0x3150937ba2535305,0x5257ba2e9070951,0x183b97273e9270e9,0x22f030fa5181838,0x97c9538380a83b91,0x1122fc9fa09c930c,0x9c9314fa1202190,0xc91402f8c9090ac9,0x92fa5fa2c9c821d1,0x7272727210927276,0x502f210921095412,0x2028010101052521,0x701209010390101,0x1391010139010169,0x2080706081010109,0x2ae9192ae9190170,0x2a272100f2e92ae9,0x2f92a2f9222fe9f9,0x3d119522a12ec1f9,0x7391422f2fa12103,0x622f522f133d9bf9,0x133d5f9721010717,0x243d2727171722f3,0x1521210951201271,72622826002588402,0x1091051510410101,0x5105051533dbb11c,0x121202026c101951,0x21232422f19fc0f2,26770624584464]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 57 [0x11c8990324cd5417,0x325411c898032584,0x5417035cd2654180,0x37c26541c8035cd2,0xcf980326541caa80,0x32541f6e70325411,0x117e703254107e70,0x32473d199703254,0x73d18032473d1e97,0x325427e17032654,0xb7d183a0325b7d17,0x2529490d18032584,0x170325490d199803,0x65490d173258490d,0xb8032604d51ab832,0x1ab9983a0325291a,0x3237e54173a0325,0x147e703258a41ab8,0x3279541ab803254,0xd54170326cd58418,0x325c581ab80326c,0x157e7032541ab898,0x37cd26541803254,0x651ab8037cd25417,0x32541abf980310d2,0xa94180325a915a70,0x325a9410b8038b25,0x41698025a941c970,0x325a9191780325a9,0x7ba80325a92a1780,0x25a1d41780325a91,0x1790325e1d417803,0x8b25a91703265a94,0x1c960325a910b703,0x70325a91697025a9,0x9a1d1780325a9759,0x325a9e1d1780325a,0x1780325a91739d80,3302825]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 1099 [0xd09591010102390,0x51051050515522f5,0x1b0f150d15101951,0x150535051415622f,0x2290201009272072,0x2b96910321313520,0x231901822f56167c,0xc9121935fa103031,0x690343722f9c12c1,0xf404230d4ea01201,0x40c30d52464ea922,0xa22f439040c0908a,0x439094392a592439,0x9340954694ba0499,0x984990840646940,0x696ba20842aa0994,0x84049928a009846,0xaa40499697906999,0x46840943b9969990,0x190499798990840,0x9040949149db104,0x3d49449404491924,0xa4c22f5940489405,0x92489d22f594040a,0x2f991994993b4591,0xa0f22f59453d49e2,0x99ba08a404940408,0x453d7a032f992069,0xa28a08a404132fb9,0x229129232f314298,0x40490494048c7a8c,0x332f59040aa4897a,0x19104147a4897a2b,0x45341f49210432f1,0x40940a4094532f49,0xc94153d49ca4bb1c,0x4394019044947494,0x592439c22f40422a,0x632f59a22f43952a,0x1a41d0f2ac22f7a4,0xf594759439d22f59,0x44999c941d0f4332,0xd90818499598a059,0x95949404993b4759,0x8a409908a0659464,0x2984909490929990,0x905929594490e22f,0x540197a48b6732f5,0xa43d0f50d40944b4,0x439598b41f22f591,0x8437a3994399902a,0x6931937a38a307a3,0x40934098969ba692,0x99908a0699908a40,0x3290437a032f2962,0x7c9409832f49427a,0x9c2c4c9421904494,0x39b9491132f495b4,0x29019932fda1da79,0xda7939a32fda29da,0x2f79190791b32f79,0x1d239093909790c3,0x2721da210921020d,0xa149e32f149231d3,0x931d3f32f27171d,0x142f2042f1091091,0x1519175212bda010,0x5151965109519109,0x9291242f293929,0xa492939291342f29,0x539da3290da0329d,0x9291493949392951,0xf496a442f2914900,0x8d0f1da1e1d81542,0x1094917949242f19,0x910249742f198198,0xe94905250da291b4,0x1b4929181b094929,0x1491379137f1d329,0x34929e9304293093,0x2f12da81b32f4971,0x949342f19ad0f6e3,0x1094979491497917,0x79493a1494a08198,0x9f32f50291c32f49,0x9442fa929e949054,0x1b4929181b094914,0x42f5942f10d1d149,0x8183818542f29e90,0xf109a42f10918380,0x1d3c42f197e1db42,0x19d42f1091091093,0x3d19171da197e42f,0x2f1519052f109176,0x939291939291915,0x1352f39291252f39,0x9f1d329da4939129,0x31929452f3163d33,0x52f2914939093929,0x2f752f31939652f5,0x9793979397932985,0x939cd0fa42f39793,0x319399a399a799a2,0x32f49da51e1d8129,0x19ad0f052fb42f1b,0x981094917949252f,0x97949149952f1981,0x49da49291b493a14,0x929e9495c42fc32f,0x929181b0949552fa,0x1379137f1d3291b4,0x29e9303293093149,0x169d1d32949652f3,0x2fd42f63d31a52f3,0x52f37352f1973d15,0x1931093183818317,403]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 60 [0x5a9170325a917da8,0x780325a911a70326,0x483d1780325405d1,0x70325410b5a80325,0x41695a802541c95a,0x8032547595a80325,0x5175a80325175a9a,0x325175a0983a032,0x175a8032654175a9,0x325175a8032505d,0x7032583d175a849d,0x51c95a6032510b5a,0x95a703251695a702,0x3265175a8032575,0x515a70325175ada8,0x7e70254167e60326,0x542a1c2d80325417,0x83a032541c2d8032,0x2d098032541c2dba,0x8b2541c97032541c,0x698c1d038b254180,0xb2547598038b2541,0x8038b25417099038,0xd254178038b65417,0x70325417f1d803a2,0x25410b802541c90b,0x32541690b8c1d03,0x170b90325470b598,0x54170b099032542a,0x1d703654170b8032,0x3254187e7032541f,0x10b8032542a10b80,0x25410bba83a03254,0xb70325410b09803,0x35410b1a7036541,0x7c95970254169c97,0x802541917c980254,0xa17c98025417c99a,0x3a025417c9802542,0xc9098025417c9ba8,152599]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 1238 [0x3149179317b52f31,0xe9101c52f2919309,0x793129349852f329,0xd109310957197931,0x73d171e91973d773,0x91717191d52f7171,0x612932f897212171,0x9132a92121a92aa1,0xa2490a32f492901a,0x949e52fa90aa4907,0x2b12089490182900,0x17a21792127a2621,0x90239023907a17a2,0x6a0a910392979303,0x7a079497903e52f0,0x52f490a910390491,0x90497939a9279a9f,0x79a9217921a92023,0x379a921a92aa1a92,0x1002d890130aa389,0x2f314909009312d0,0x7901019262f0116,0xa2490a9790180149,0x8307089490aa4907,0x2f08a7a27ab9d1d1,0xa92932f8909083f5,0x92aa362f12792121,0xa9029a91a921a91a,0x2d8901462f30aa30,0x14909009312d0100,0xfa919662f01562f3,0x7a2490794901a32,0x80149762fa90aa49,0x362f179120894901,0x9962f1083d1917a2,0xa62f390239023901,0x10397949002d3010,0x3d339762f462f0a9,0x319390190b62f318,0x30239790d62fc62f,0xa399a03912d9a12d,0x3183071d1d032399,0x962f16983d31e62f,0x62f399a62f19dd0f,0xf30231931093131c,0x193090112d010f62,0xd62f308a129072f0,0x3109802101690349,0xa69dd0f99dd0f109,0x93902394a9920698,0x163390375730539f,0x395ed0f539ed0f63,0x15754ed0f1636319,0x57a924a92d952752,0x172f38c1303d9320,0x1931993d32136349,0x32732422d2372f32,0x95891575051532d9,0x12505d9520578921,0x91310572f472f109,0x72f309109109109b,0x3d30872f319772f6,0x72f31231d321901a,0x10912910196a316a,0x236ac72f319b72f3,0x3399a19a23a42f21,0x31d01809131db932,0x2f189492fd0f5492,0xf63131692d42f04,0x72f672f3472f190e,0xf19319309310231b,0x1a3d31692e42f142,0x72f3572f191e0f63,0x19310983231c72f8,0x3d5193103830a3d3,0xb3d19a0d183d7a16,0xb3d1291019318313,0x5f72f1e72f321190,0x951310163103191,0x10163196082f3091,0x3125213131912910,0x79101ea182f31196,0x281239a231319392,0x184922e0f252525,0xf497a2b209157a1,0x1931069149e72f3e,0x131962f7a1152f53,0xf082f3f72f1932d3,0x42d1930931831182,0x51a0d60931606761,0xd15a0d51831917a,0x91690171a0d6138a,0x5275152191519161,0x30342b0352524252,0x631309353132b635,0x21219319282f3213,0x3252752326214263,0xf7a12b052b12b35,0x52b53e0f4942b43e,0x1601332d67606549,0x32d51831931317a5,0x32d1613832d10965,0xc3d1915210190161,0x3919019019390190,0x382f31b3d3390290,0x82f482f339291039,0xa394a393390394a5,0x9a399a02399a0394,0xf8194a019aa10339,0x14a02242f4901682,0x9212922901020210,0x913a92922919aa12,0x902290291b0d9492,0x904a0d9302021b04,0x10782f8901302931,0x31490900932904a0,0x4a010982f301882f,0x2293d93030901010,0x8014902902932490,0x2f24902989d94901,143954151]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 60 [0x7c9da80265417c98,0x2597e41c9702541,0x41c9702541a7ec97,0x2541c7ec970b7e25,0x41c970254191c970,0x2541c96a7060d25,0x2a1c9702541c99a7,0x9702541c90970254,0x2541c91a7026541c,0x1e7e6032541d7e70,0x325419102d80254,0x2d803254102d9a8,0x4102d098032542a1,0x8032654102d80325,0xd54178c1d3265417,0x325476959803259,0x176980325417f0d8,0x32541769da832654,0x16980325416936d8,0x416915d8032579d4,0x3254189d6980325,0x169803254169f1d8,0x416946d80356d254,0x32541f0d6980325,0x191698032541f0d7,0x360d254169803254,0x99a8032541696a80,0x2542a16980325416,0x6980325416909803,0x3265416970326541,0x1691a83254169da7,0x803248c497703254,0x4979a80325419497,0x32542a497803254,0x4497703254497098,0x7803284497703229,0x269d547703265449,0x9ac703248c759703,0x3254197598032475,0x7598032547596a80,3298346]
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 1071 [0x2f01352f2919d919,0x72fb3d31a82f31a6,0x3031482f3f9f72f4,0x2f304a0193109318,0x1030901014a010b8,0x49582f30302919d9,0x22a022a02a022a23,0x91f91d82fc82f22a,0x2f0f92f92a2e82ff,0x2090103904a0f9f8,0x2902010291201020,0x2090102912922921,0x8924902290102920,0x90293081021010f9,0xf910931098290102,0x12f91192f092f201,0x1519101619171010,0xf81f93902394a196,0xb0490aa107101292,0x9212101d3d019813,0xa929aa1217129012,0x905250290290a919,0x9029029149a90d94,0x4905250789018014,0x16931690171490d9,0x3c3f901d91616916,0x9901719319018301,0x1d9082f672f3131,0x319309310313c3f9,0xf161a3d319901719,0x30313f901d916772,0x492f313193109318,0x3949193033904901,0x4917931036a3139a,0x452fa94a03193231,0xf1941d6a72f1b62f,0x42f1931373493382,0x131c62ff52f752f5,0x82f193c182fb72f3,0x1313193093491814,0x2f852f4919303093,0x149582f196e0f1d6,0xf49e52f0a9149029,0x2f49a904927a0592,0xa9293707592fa969,0x349c3d792f293493,0x2949129094939290,0x92f495892f49442f,0xf4907a92f49a9299,0x134930349a903892,0x57a31a0d31029303,0xa981a0d6b92f3183,0x2f34919631b92f31,0x2f291636a33919c9,0x19091391e92f01d9,0x92f31992f32c72f3,0xdf92f36349a9119f,0xa2f03c3d349a941,0x160311a2f3836a31,0xf90641d628160676,0x41d5493191a93961,0x41d2a2f64941d15,0x1507304a2f3a2f49,0xd0294903900c0105,0x96a2f08015a2f0c3,0x10198a2f317a2f32,0xa2f316a9a2f29129,0x2f06a1949ba2f30a,0x92329da2f01019ca,0x5212329491292a92,0x2902908291a92951,0x2f4929149a905250,0x90129039490107ea,0x3fa2f49a9052502,0x3c63693139363107,0x9fa2f3ea2f029303,0x16a3c31930138130,0x39318a92f692f33c,0x3c1a2f31c92f3169,0x1819313152d152d1,0x83c8da2f16a2f838,0xa1013c6a3c109309,0x1349a96a3c6a3096,0xf1291490106e0f3,0x10b2f2916313916e,0x3c3190913911b2f0,0x1910192a2f310701,0x913b2f492b2f0390,0x2f019291014b2f04,0x91290cc12101015b,0x492949291319791a,0x291b4929101b01b,0x894901790149049,0xccdb1f3de3d08949,0xa396a191cc149191,0x4906a39cc390396,0x8b2fcce3d6a29149,0x2f316a8e0f38e0f1,0x1f3d30793031319b,0x9a79391931931cc3,0x919497915939492f,0x4a3399a399a220fa,0xa01934a319393193,0x390390239029a09,0xb2f490179ab2f049,0x430f24904904939b,0x29a13949020204a0,0x49049290a934903,33686089]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 58 [0x7599970322947597,0xe970328475970324,0x3265475980324759,0xb3d7032547591a80,0x3241722d7032417,0xcd4177032648c178,0xc80329cd41770328,0x250c41780326417a,0x17ea703250c41703,0x780325417eb80254,0x94191783a0325191,0x8032419179980322,0x1917e98032841917,0xa803654191780324,0x541f7e7035419171,0x780360d284178032,0x541c9d703a3d2541,0xa80312d254178032,0x654176a803284176,0x1780325408e17803,0x5179aba80325acd4,0x98032294179a8032,0x84179a80324179a9,0x780324179ae98032,0x417bcd8032518e41,0x80322942a1780325,0x42a17803242a1799,0x903242a17e980328,0x17b2d80326542a17,0x8032541b2d703254,0x4179983a03229417,0x70324a541783a032,0x5417c7d7034a5417,0x93d780fa25417703,0x3254193d7032541,0x17ba8032ccd54178,0x3241799ba8032294,3458565281664]
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 1120 [0x24909a1db129adb3,0x93232cb2f9a39493,0xb2f39db390392391,0x2322b3239ea39ead,0xa393b9a09a3b3193,0x9a2934909a09a6a9,0x90396aae0f39eb2f,0xc397b36afb2f3903,0x4d32a129106a390,0x73391c2f303ba36a,0x93139a3492079303,0xcb1f3193004d3133,0xc2f2792392c2f123,0x9023012329a1393,0xd0092b2f209414d2,0x7845c2f00900914,0x2025c2f014d80808,0x8010224d03924d21,0x1d4942020171024d,0xa49682f1934d1dae,0x8198da491901491d,0x3a1414da491494a0,0x1ddabb2f3b2f03a1,0x7c2fda34dda1da7e,0x9f98c2f34d781780,0xac2f4a2f4909c2f4,0x2fcc2f4934dbc2f1,0xa0fc2f20ec2f82dc,0x742f2944aaa0d2f4,0xd3d49682680da01d,0x5b2f4a44a5a2f490,0xd2f492d2f1d2f4da,0xa2f490102084d2f3,83599481403670788,0x490aa49052507494,0x37c2f0386d2f5d2f,0x30307907d2f30aa,0x121ac2f818d2f013,0x491d2f2192121db2,0xf89d2f1040149132,0x2d2f21921ea21bc2,0x39cc2f848325d2f3,0x8080803903b04908,0xd2f496a3d2f051d0,0x4910104014980106,0x2f02a4010c01dc2f,0x807490ec2f84044d,0xc06a0806a2f4908a,0xc2f0101792080303,0x3910194908a1071f,0x119179107a2f1979,0x1fe0f18129fe0f37,0x329169017129ad2f,0x7919a2f329e97a2f,0x10191da719310931,0x19bd2f1519daba2f,0xa2f30aaba2f30107,0xf49101491090101c,0xf310493010109cd2,0x2f308a3071030bd2,0x922f0f27919301da,0x2927a9132a92121a,0x4142291a929e9a92,0x92a92dd2f3229282,0x1438212329aa3237,0xd2f8212481321212,0x2828a9321438212e,0x12928298a97a9290,0x4a9290a912124829,0x29e94905250da7a9,0x1b4929180da49149,0xaa827a9214229229,0x492492494292a929,0x2f401b4924924040,0x2949438921b21bfd,0x91009049049a9049,0xa940401b0e2f4902,0x525b95070704a929,0x44902912ea2f0d9,0x362d4a0379137913,0x82f0362d302d4979,0x63793902d7934937,0x62df91e2f0631313,0xd893496a7d2f796a,0x34936936a62d4962,0x490930934930db31,0x3193e2f3212e2f31,0x40d4e2f389349219,0xf389323ea315e2f3,0x3193197e2f3216e2,0x36318e2f31869037,0xf90361d636936936,0xe2f8180930979383,0xb361d361d36e2f2,0x9e2f363099162f79,0x6af9882f61d6ae2f,0xfbe2f8796a790b79,0x7916a61d6a61dce2,0x7916af901d916901,0x3099262f79ab36a1,0x9de2f4a282f3293d,0x2f796a2ab796a4ad,0xa7e2f8923e2f498d,0xf30daf1da96a26a4,0xda22d6a982f038f0,0x1d2946a349301930,0x6a8f0f632630da7f,0xdd2fda024da9f0f0,0x32736a2498f0f46a,0x943832d936326321,0x941412db32323140,0x2f22d34324932320,0x89323423212ea2ee,0x908a4907ab949079,0x894901879094]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 57 [0x170980325414d178,0x3241709998032294,0x9e9803284170980,0x3265417099032417,0xd70325417091a90,0x3262941780324170,0x417703229417da80,0x8032641799803279,0x41789703241799da,0x71a8032684178032,0x8032dc4177032841,0xb2541780326417e9,0x417039b265418039,0x32654138e8039b25,0x701d803268a41780,0x3254148e7032641,0x1b1d7032541b1d78,0xd70bc25417703254,0x2520d17703254166,0x158e70325bb17703,0x3d7d54191703254,0x5416a703268e5417,0x703278e541703d7d,0x54188e7032dcd541,0x3224ddcd5418032,0x8e703224d54198e8,0x2624d5418032541a,0xd803224d5411a803,0x541ecd70326541ec,0x417032b8e5417032,0x241d5bb17032c8e5,0x5418032d8e541703,0x5d5410983a03255d,0xe7032c6d54170325,0xb540ad18032541e8,0x321ad2b54180322,0x3ad80322b5412ad8,52606273]
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 995 [0x8a807901fe2f804,0x4a0198080801079,0x219281809018c498,0x9894904924920494,0xf0f2f894925c0894,0x2b892892192811f2,0xa90180394904903,0x2f2f490e3d2949a9,0x904989089049044d,0x8070154da9012904,0x2f0d95695b950701,0x89054d89493f3dfa,0x2707014989079525,0xb2f10910144d0d95,0x3691af0f149af0fc,0x1310931832315f2f,0x91db316f2f323193,0x97f2f19319309314,0xb2f3923134916916,0x2faf2f9f2f08f2fd,0x2f64ded2f19d2fbf,0xd1f2f0f2f4e2f3fd,0x64d164d09cf2f110,0x931264def2f74d3,0x8323691ff2f74d31,0x31003f3109323193,0x103f2319328921ea,0xf0818b1092ef2f31,0x3151d090303f8203,0x18b1094b0939cf2f,0x8eb2f8b2f351d18b,0x1d2f2f30e2f51d81,0xf37351d503f84d35,0x9309083038339603,0xf383cf0f384d8180,0x3f29139703f1cf0,0x2a0091391903f018,0xd44d30310d173730,0xb2f13df0f503f110,0x94d109149ef0f10f,0xf394d1093101ef0f,0xd30293004d371b03,0xff0f30c1f1ff0f54,0x1e62fb9a52f942f1,0x18313a82f19dc63,0xc03f8b9319310983,0x3693dc138bad03f,0x1101f1dc173dc383,0xf39b2f19031031b9,0xc7803730b98181c2,0xf098ff2f5f2f1b9d,0x3f8dcd03f1031e03,0x31903173b03f1360,0x690171dc103693dc,0xf901d9171691dc31,0x19310931b9369373,0x8309c03f3ba83193,0x1f3184d81383803,0xd1093101201f3832,0x383431d03f74d394,0x17101301f381301f,0xfb52fa96a1016a19,0x6ab82f19401f1f62,0xa34914a031901491,0x1f6316306a029016,0x1490106af9f03f40,0x9401f003f6f2f129,0x7c52f290fc36a194,0xa63263099072f073,0x2fc4a6a4ad9013f4,0x3f7f2f802804906a,0x16901716a26a4a10,0x3f1522c2f161019,0x601f191692179197,0x1790b2f129092f19,0x9aa1113fda19803f,0x2f1da1b2f10192f1,0x4040390903f1da3c,73186174524953602,0x60754ba04040101,0xf5801f2801f00a29,0x19b09b2126212801,0x410a026010291010,0x510a00a04b064b0,0x1026010107920101,0xb9321930ab930104,0xba2372d372d300a,0x4ba172d0a00a029,0x4172d372d0a2901,0x21204104b604b04b,0x4635404574043206,0x19319213f3246340,0x48c21950547548c3,0x1961031c95150540,0x1f60a5a01f647343,0x9169471a01f319a0,0x95c04294c9194161,0x3f5929a9040313f5,0x3f29329305932931,0x4904734a9c01f41,0x9129039a904513f3,0x45513f5929c94295,17045]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 65 [0xb54180322b541918,0x22b5416a80360d22,0xa180322b5419a803,0x2b5410980322b542,0x80322bc6d5418032,0x15ad8034ad22b541,0x2b54165d80322b54,0x41803254165d7032,0x22b5411a803262b5,0x39703241b3d39703,0x648c13980324122d,0x3970325d6d417032,0x2541eb39802541ea,0x983a032519139803,0x4191398032841913,0x97032f8e54170365,0x2841398032fcd413,0x3a3d25413980360d,0x4139703254109e70,0x12d2541398032e7d,0x6a8032841396a803,0x4f7d139703654139,0x980328419a398032,0x19e5417032842a13,0x73a0322941398032,0x541398032a5d4139,0x7034a5413970324a,0x5413970354139c7d,0x9703254129e70fa2,0xc5d1397032b5d413,0x325414d13980324,0x9398032294109398,0x6541093990328410,0x9703239e29417032,0x4100d3970328a413,0xa803262941398032,0x9e8417032294139d,0x80325c8413980324,0x4139803284180d39,0x2841893980342d28,0x1398032418939703,0x32841391a8032684,0x54170372d2654180,0x654103d3990372d2,886800171761714]
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 943 [0x613f594043903b0,0x813f0c01f4713f59,0x159040473913f07b,0xf319b13f31a13f34,0x3f30d13f3417bc13,0x29429429319410e1,0x40a9294294294294,0x3929404029429039,0x25402949012905c0,0x3031c93c93c90405,0x3193c96f13f31319,0x319319631f13f341,0x223f139123f023f4,0x19323f3410a31963,0x423f03c01f3159a9,0x1f323f36359a9593,0xf64b0675418b13e0,0x3191a94b1f906e01,0x3e01f523f64b5454,0x310a40293073030a,0x3a4d3a4d3a4d6369,0x139723f623f41a4d,0xf34131963139223f,0x5cb4d2424019523,0xd0404923fb4d05c,0xab0f202923f0b4d6,0x19439a23f4043a41,0x44a0b23f713f4040,0xf44a44a813f4044a,0xf04040713f590c23,0x4d23f04040404913,0x1304037904a23f03,0xb039b23f404e23f0,0x70d040905903903,0x404d23f597bc23f,0x3080d07b0405b948,0xa13f191792060d0,0x4a90119109179419,0x929f23f159109109,0xc13f329a13f3291a,0xf101941931093179,0x419109414194e13,0x59109041019e13f3,0x1010109033f59101,0xf240923010341030,0x29429429429a9133,0x4029409059029a94,0x1f6346340d7940d0,0x4343437b111f7b11,0x321233f340934343,0xd7909319319333f,0x11f1433f0979a904,0x20b634533f3437b2,0x93479382d640b69,0x382d482d30b233f4,0x7b82d6633f0b790b,0x82d7b733f0b790b0,0x9ab37b417b19417b,0xb07b4a213f32ab37,0x27b333fabe23f79a,0x904047b04194147b,0x90409402404d940,0x33f5904833f05c79,0x4a01902940404049,0x92409018c2494040,0x392959a9092d4321,0x1045992d05901290,0x12492d304045b950,0xc91c910a090a092,0x71d409009371d109,0x371d1094b0992d34,0xf31411f41094171d,0x3231931310a41b33,0xf19319309341c33f,0x939023160d2d33,0xf5909029592959a9,0x9040905904291e33,0xb590941591404040,0x9105909592a10314,0x959095915970d095,0x14b094b5970d0910,0x14b170d09059418b,0xd5970d4370d1418b,0x30370d043fc4d370,0x310a02930339143f,0x4c1f32a301c4d359,0x3f4139243f1611f3,0x302a009139443f34,0xb93711f043f15940,0x130a3530a543f30a,0x180d380d380d380d,0x34319031031c91c9,0xb33f0ab980d7b947,0x80d31903143f543f,0x3f45b95b9180d10a,0x43f360d360d32064,0x4d60d1360d3430a5,0x71d360d371d31c]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 54 [0xd4139703259e5417,0x7032541aad70320d,0x541397032f2d4139,0x97032541bad70bc2,0x5bb1397032520d13,0xe703281d41397032,0x41908d1703254169,0xe7035408d16a7035,0x6541dd1803254179,0x80326544970d8032,0xb170d70389e26541,0x2518d416b70325b,0x1d9803518d191d97,0x4a9e1d98032599e4,0x8025416b28d70325,0xe2d83a03251d928d,0x41e2d0983a032541,0x80326541e2d80325,0x3c6b7032541e2dda,0x54191d96b702541,0xd96b80541d96b6a7,0x41d96b0983a02541,0xb7025b9e416b7025,0x1d9e6b702541c9e6,0xd702548c16b70254,0x41916b7025416bc0,0x6b7025416b9a7025,0x25416b09702542a1,0x416b702529416b70,0x7d60265416b70258,0x354191d0d7025416,0xd0d803541d0d6a70,0x41d0d098032542a1,0x32541e9e3c80325,0x13c70325413cc0d8,0x35413c6a7035419,216158945432]
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 565 [0xb1094101197b1941,0x7b0190634b029017,0x19c33f4b040194b0,0xa904b64b0294097b,0x4b09040900901090,0x904afc37ba11f109,0x4afc07b4a6326302,0x7b27bd33ffc02fc0,0x419243f416101941,0x19343f4623f12919,0x19443f4723f10194,0x92392191094223f1,0x212009067923923,0x2010101012010101,0x8308b93201010101,0x3920210123810383,0x202392924a239292,0x229e921b0291523a,0xaa289201021b579,0x9023902390189102,0x30130aa289a97923,0x2149202492523631,0x2a492743f4928949,0x2894925289217102,0x9121282821021216,0x239281492122a824,0x2d9202024a239239,0x9502013890292190,0x9d92018902292638,0xa022a02a022a2508,0x239f9190292a192,0x290239023901939,0x1f02939512965129,0x3f2103904a0f90b1,0x2922921290102084,72781081966871185,0xbb612a1205250229,0x39f910161516101,0x6816829103929029,0x3051021010f91039,0x1f9943f616506029,0x73af93902394a20,0x90291b0171010606,0x892029512d951b02,0x23950d9589078901,0x25229452a92a9239,0x2722923929a43f5,0x2029027a15010202,11613962836]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 59 [0x413c8032529413c8,0x703265413c803258,0x5413cda73265413c,0x22d80325f9e41732,0x2540ae17032541d9,0xd9803530d41d9703,0x1d9a0d803252dd41,0x802541d9ea703254,0x191d98032541d9eb,0xa035191d973a0325,0x96a803584191d983,0x541d93dd8035841d,0x70325842a1d99032,0x5d41d98032541dad,0x7034a541d970325a,0x5411ae70fa2541d9,0x80325b5d41d98032,0xd1d9703254c5d1d9,0x25841d9099035414,0x4170324dd5841803,0x5c5841d990324dd5,0x325841d980d9032,0x1d9f980325412ae7,0x325f2d41d9803254,0x195d70bc2541d970,0x5d03232d41703254,0xd41703232d41e97d,0x2d4195d73ae03232,0x703258415dd80323,0xd2584180325415dd,0x361d25411d70334,0x4d5417034ae25417,0x35ae254170361d4,0x541e9803256ae417,0x4d257ae4180334d2,0x334d25418ae8033,0x10983a0325c3d418,0x2541c0d80325c3d4,0x18036c541917036c,0x41ead803e6d6c254,0x36c2541098036c25,0]
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 797 [0x3921525212109512,0x90d9081009339070,0x515b43f6b050503,0x6201231281039019,0x6201381352393232,0x2392621262826272,0x21023920c43f239,0x3f242890aa289289,0x96a43f3a794240d4,0x529e954294293a67,0xaa24082641214294,0x4aaa2181201843f2,0x1022954082062462,0x952850aa24520518,0x5256927920aa2437,0x20d11f897969020,0x8080784f43fe43f,0x1401010101010798,0x5070529aa8a921b2,0x27909212510d9252,0x26be43f26b2d92f9,0x8d98092181282189,0x96b019889796bf90,0x9743f60b69906796,0x8796796bf906d967,0x92ab93d2066b0889,0x926bf43f26bf92d,0xd924240926b26b24,0x202089026b26bf92,0x7969088908a80101,0xd92525015070106,0x592a81593905b43f,0x9497239239259d98,0xf180829e94971095,0x8a25920907510053,0x3231239239239280,0xc14fa121937a5012,0x10718383943f9c12,0x901d916109109128,0x31019010505016bf,0x26b26bf92d926262,0x1094109011910941,79165941081560272,0x10479d4d01094109,0xc901041090119410,0x59c9590d905a059,0xa02903b59c95905a,0x43b10195919c905,97396531083907329,0x4d417905a1010091,74608706097578909,76473271399298561,0x941021d03901009,0x1010101009119101,97391445765324944,0x5a010090105a0101,0x494044948901010,0x924253f494040949,0x48c22a4919353f4,0x9049404892192409,0x29429453f4693924,0x3f02294294294294,0x20404b94653f6955,0x53f36929553f6930,0x32969fb343853f47,0x129693021f953f29,0x69296929229069b9,0x290229694b94a53f,0x6902920690b90b91,137980318793]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 55 [0x9ae8036c2553d418,0x6c258418036c2541,0x13b7032541aae703,0x351913b703530d4,0x417035841913b83a,0x5a5d413b803bae25,0x3b7034a5413b7032,0x54c5d13b80fa2541,0xb9035414d13b7032,0xd584180325841093,0x90326dd54170326d,0x1cae70325c58413b,0x7032541dae703254,0x9121d80324121dac,0x2542a121d8032541,0x9703254121dba803,0x121de970324121d9,0x8032654121d80324,0x62d1703254121dda,0x562d1fae70325eae,0x1803258462d18032,0x5462d1703265462d,0x17325462d1da7326,0x25411be703250be4,0xd8032544bb0d703,0x5412be70325414ba,0x70325b5d414b8032,0x547b4b7032544bfc,0x18032795414b8032,0x7dd54170327dd584,0x4b7032543be17032,0x25414be70325411d,0xbe70344d5414b703,0x32544baa70325415,0xd4b70325414bf980,0x5f2d414b8032548d,0xb970325ca1cb7032,2476609]
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 641 [0xf45a653f29029039,0x95c1f15a3a53f753,0x5c1f15c1f5a10933,0x39b939121f1339a9,0x1f1121f339339093,0x470702902903912,0x103909339221f15a,0x40439221f1221f5a,0x3a2943940b53f419,0x97969029479453f4,0x3b043ac53f07906,0x989479404079d53f,0x1f69fb421f409340,0x94e53f89489fb42,0x4019047989fb0d94,0x21f0253f690b6963,0x1ffb521f43679fb5,0x3f2ab2992792fb52,0x94892fbc53f2fb35,0x79604040404f53f8,0x790449592701069,0x919b39a2d5a5939,0x2a47594759439a2d,0x5a39a2d5a3959a2d,0x7c49710959497a2d,0x9039063f4d53f794,73060529066555650,0x902900c021d3929,0x10090c1019063163,0xd010102103190929,0x4a01921017902120,0x3020404022901020,0x27920941010163f,0x1011952263f10132,0x1eb3107101010109,0x9310931830319616,0x179010363f31931,0x301904a01930901,0x9907010107010169,72340172838048059,0x9019010710169071,0x6019611961217161,81100046655262977,0x201091f020102101,0x1320202090409040,0x5419152161619414,0x515151616263f139,0x1901059151950151,0x1015981015903959,0x10139193b1910197,0x90101010101010,0x10c1917101080607,0x5303103010161910,0x381818141219037a,0x14b1010101010361,0x3f01039501040109,0x663f563f03903946,0x392910390390691,0x390963f1863f763f,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 49 [0x414970325ec41498,0x35414975d7035ec,0x1d1d70338d25ca17,0x8025ca1b960325ca,0xc14970325caec149,0x5ca14975d7035cae,0xa1703265ca149803,0x325ca1fb7032529c,0x65ca1703258ca170,0x4980325ca11a7032,0x41b9cb703254f6d1,0x325f6d149cb8025,0xb9cb603251d1dcb7,0x703265149cb80251,0x2581cb70325291cb,0x19dd8032651cb703,0x38d2541b97032654,0xd1d802541b9d1d70,0x36541d1d70325841,0x9b9803541d1d1a70,0x56be41b970265414,0xb97025417beb9702,0xe2541b97025418be,0x9702541abeb9709b,0x41b9c0d702548c1b,0xb970254191b97025,0x541b96a7060d2541,0x1b9702541b99a702,0x2541b909702542a,0x1b9fb70252941b97,0xb97025841b970254,0x2541b91a7026541]
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 586 [0xd03a03a201563f07,0x901010291763f081,0x3a03a663f070101,0xa0293a863f081d3a,0x921f169071081d3,0x390101010101963f,0x3f1b63fa63f39019,0x3f01010d63f390c6,0xa63f081d03a03a56,0x3a03a01010190101,0xab63f081d3a663f0,0x1690101081d3a103,0x1016901c63f0921f,0x101d63f0e4d01010,0x1b21f1ec10319010,0xa1916c1b21f10f4d,0x9b7391916cf63f1f,0xc21f173f073f1f4d,75472641755911993,0x19039373f179273f,0x7e4d1473f31f4d57,0x171e4d171e919e4d,0x10191717191573f7,0xa912aa0212463f02,0xf039023902390291,84055606688752739,0x3902390239010101,0xf01012010710673f,0x90101012673f0d21,0x21005d1191014231,0x9105d49039992a49,0xa10103902a0873f5,0x5d7a29921019902,0x21f99d21f1973f31,72349591795181213,72340172838076673,0x1080607081010101,0x1673fd63f0d9010,0x22a2310101201012,0x292a192a022a02a0,0x2a219390239f9190,0xff91f91b73fa73f2,0x390f92a2f92a2c73,0x3f29129029023902,0xf9e73f02939291d7,0x20f73f2103904a0,0x83f0f9010291201,0x1029129229212902,0xf022901029202290,0x2383f283f0892183,0xb2129101bb2a12a1,0xf20121015d1183fb,0x3929029039f91583,0x115d9b283ff92910,0x1010f910783f683f,0x1029029302912f92,0x115d883f383ff920,0xfa83f201f91983f3,318315395]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 56 [0x49b3d80325bbe417,0x3254cbe17032541,0xd417032530d41498,0x254149a0d8032599,0xdbe70254149ea703,0x3254ebe17032541,0xd1498312d2541497,0x2942a149903254f7,0x3252941490990325,0x980325414909fb90,0x4149098325841490,0x98032fbe54173265,0x540ce1703258a414,0x98031b2541498032,0x14989903254d5844,0x3254149898032584,0x9aa8037c26544980,0x658a414990326544,0x9703254149f98032,0x5bb1497032520d14,0x4170325411ce7032,0xce254170350d213d,0x1723d31b25417032,0x24ce5417033ce254,0x4d703213d4199703,0xce213d417032541a,0x703213d41a4d7035,0x5417ce703256ce41,0xac70325418ce7032,0x419140d80324140d,0x3254140d6a80325,0xd997032542a140d8,0x24140de970324140,0x1a8032654140d803,0x31d07d703254140d,0xd70254107d602541,0x131d6a7035419131,0x8032584131d80354,216158903785]
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 839 [72342986394144825,0x39102b2f12aa12cb,0x4161412914174294,0x91291d73f29d60f1,0x902974b2f0992912,0x1010f90d90107010,0x73f0aa1406c01010,0x69001d0f9aa0101f,0x31f5b2f02604d3d0,0x9071070170103900,0x10083f1999169012,0x2131f21272912910,0xf045252517229cc1,0x7492417104952341,0x9183f331f0454501,0x2d83fa902707b2d4,0x908903b0291d2fa1,0xb2d0e3d89283f048,0x204690170bae83f,0x2d029b9f3d383f02,0xd41f4d51041f83fb,0xdbb11c1cc109b105,95081438845374741,0x431f19b3b2dca707,0x3ffa1910101431f1,0x9fc0f120916921f6,0xf3730310312583f1,0x919b100939191d83,0x73f101059703905,0x3f50d09590959159,73465604338375016,0x1173f51531f9b107,0x3f531f150d1873f4,0x3f1a158b2f11a178,0xba273f0531f1a1e8,0x3f3293f13193f030,0xf51ba1fb03030139,0x931901b936161373,0xf1c55a55a5107a51,0x31311a1193f30883,0x121939b073031030,0x12c1973f41473ffa,0x31ff83f313983f9c,0xf29601f191692076,0xa016907901291a83,0x91ca410101b83f0a,0x9209239ca41ca011,0x92eb239eb239eb20,0x25b2092120920924,0x52752391a395b25b,0xa21a095392391a27,0x390922b391a23922,0x152091a391a039d9,0x31f0922b2ea1a209,0x21a60965209ea1a7,0xb2eb2092092092eb,0xa1a731f0922b2eae,0x11a20920952091ae,0x12fa1ca1ca119104,0x2b2ea19149215b19,0x5209ea106831f092,0xf80090279831f609,0x8080390790209493,0x3f3020204a0831f0,0x3020209139009059,0x9202020904902290,0x909109693f390903,0x903902a32322b323,0x29103909109793f3,0x36339310746a32a1,0x9309083033c3019,0x3f32383830313398,0x139993f279239189,0x262d920232123209,0x4a26a93f3820626,0x679f96260229029,0x924b310703b0202,0x50503b6bf908d98,0x51631216b1010198,0x31f010746b101910,0x6b101f9a93f9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 59 [0x31d1a703654131d7,0x703259ce41703541,0x448d597032541ace,0xd70325a9d4170325,0x159a0d80325459b0,0x8032541bce703254,0xe54170325e7d4159,0x3258a41598032cc,0x15990325415900d8,0x2541dce703265294,0x59803254d3d59703,0x541ece703e0d2541,0x97031b2541598032,0x2541fce731b25415,0x1598032547b59703,0x6541599990327954,0xb703258459db8032,0x258415990325459d,0x325841598990342d,0xd597032541598980,0x25dc415980325451,0xaa832654159e9803,0x25459aa703265459,0x98032658a4159903,0x15901d903254159f,0x3254e5d597032654,0x415980325bb15970,0x3250de417032581d,0x1add803251de4170,0x3254176d7032654,0x26541832654122d7,0x803bdd2541703bdd,0xde54170326541cdd,0x170325413de70322,0x8d5411a703658d54,0xd7032654126d8035,0x24de541703254126,0x6de60325415de703,0x80325417de702541,13527946381]
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 880 [0x6ba206a31f26b606,0x66ba31f829065050,0x202d926bb93f26b2,0x23902027909a06b,0xf099039039239039,0x3903902020901ab2,0x9029a09a40403902,0xf920901020c902c,0x9a129a19a1020d9,0x1f101391b31f4102,0xc9139c939a4545b3,0x901bb1cc95159a0a,0x90705c99a39c910c,0x13a1f139101901ac,0x1454ca1019127039,0xb2f1bbb80fbb1093,0x31ca123513101cac,0x2392392392392392,0x9239239239239239,0x9a21020921239233,0x3232109231213c92,0x9213c903ca23239,0x213c9c93f29a2092,0x922a2093ea22b239,0xea32a323239a9323,0x926ea39ea7a1f239,0x23239a9323903931,0x693f393394545193,0x94cdb2f39c31f515,0xca39c2d1a70701a3,0x30301a25d1c31f1a,0x91312351325dca1a,0x591c95919a39590c,0xb393b396a3959190,0x317b19392910393,0x590910818bc93281,0x8b63519a5909591,0x94541ad31fc9107,0xa31d31f5150934b3,0x7b31a1c958beb2f9,0x2910390390c39039,0x13101045456a1939,0xf1bb2abb793f1316,0xca019101710cafb2,0x17f9121013c31ca1,95367571789131027,0x631ba32e93f3d931,0x31f319301f93fb91,0x6ba7cba39ba3923e,0x130fb23929010390,0xf93fc93055a15a53,0x730339309a1311a1,0x94c9343232193c90,0x30313c93c93c93c,0x23142d351325dca3,0x269993f212392039,0x19a12023c2f0b93f,0x1ca2129a1239129a,0x92390390101269ca,0x3201019010210103,0x928a078466916060,0x908404992b4d14d8,0x5c2f899206999699,0x98692b9080923f4,0x308a28a084040984,0x92693837a383087a,0x473478690130138,0x179908a06999084,0x1929173291961291,0xe960a72961291293,0x7101e91694176129,0x76e960a729161741,0x7119417171f31f76,0x5353535335d70a73,0xf735d70a7129135d,0x691735d0a7291232,0xa020169717119104,0x23902390f93943d4,0x99f90d9010210169,214765244466]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 54 [0x265418032b9d5417,0x80306d254170306d,0x410bd80326541ddd,0x3258de417032530d,0xd7032530d4182d80,0x6530d41703254182,0x41803530d411a703,0xedd2541703edd265,0x70326541c0daa903,0x3259c60325419de,0x49970325299c473a,0x7032589c4703259c,0x2659c4703259c4e9,0xb0d80325fdd41703,0x5fdd4b0d70326541,0xd70325294b0d7032,0x2654b0d7032584b0,0xd9970325ade41703,0x241a0de9703241a0,0xea70326541a0d803,0x2541ea9970252941,0x1eae97025841ea70,0xeb8026541ea70254,0x541eb99803252941,0x1eb7325841eb7032,0xa032529191832654,0x9163a03251919983,0x32541917b80fa251,0x1db8032795419180,0x20ed584180325419,0x19180320ed541703,0x5419151d80325c58,0xaa80325bde417032,0x54191f9803254191,0xa703654191aa8032,55843098]
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 1013 [0xa00a99210124d0a0,0x8a300a7a39926928,0x1697e1f231937a32,0x29908a0690a69010,0x9294171961291799,0x3f512e9179124231,0x21947917913a410a,0x42941404611a3f34,0x74747521747404e9,0x9e9451a3f295e952,0x7152912a3f464742,0x9710d40959693a3f,0x94529410d7405e92,0x67454559e9429472,0x41f767293a684867,0x41f767141f409671,0x474e942947473a41,0xf3545474241f7437,0x947241f429414241,0x4194269421561632,0x3f694a3f79742917,0x94990aa0990aa05a,0x4646404db4a3f697,0x230d4ea4341f5240,0x464ea5a3f6a3f404,0xb99797a3f9930d52,0x4840408a06846803,0xc69479499084040,0x96994040c99408a4,0x6698a3f646ba997,0x926698a28a099084,0x1021010392390399,0x3903903201020210,0x5210161610412392,0x902a06816899392a,0x692101990810103,0x9908109a3f61669,0x414049926698a219,0x9aa3f4040908a40,0x9409430d52425124,0x740934740104019,0x9940954010199084,0x464bb46420842aa0,0x46425031f1d2f40,0x3f40ba3f424230d4,0x1f2d2f430d5242ca,0xf590d3d80f9425fd,0x80c23f43d2f80da3,0x4689901dea3f9904,0xf9fa3f404f940468,0x60480f94994d2f4,0x991b3f646990b3f6,0x5240954751521669,0x6545454944904519,0xaa42b3f04740405,0x9195245213b3f505,0x89919949945d2f5,0x480d23f46d2f8059,0x8a0684684b3f990,0x9920699908408404,0x405b3f6696406048,0x3044a3f58c08a608,0xf521540505454945,0x7b3f5050aa4306b3,0x4535a3f42b8b3f50,0x8d2f999b3f521545,0x799c53ff43fe23f2,0x9908a9b3f26b3f99,0xb3f0121217921992,0xf21942123a41ea2a,0x44c161322b3f3ba3,0x519d2f439416a3f,0xf475475aa3f43945,0x51a5ca3f541f4190,0x1f4547b3f5473b3f,0x1901bb3f5914654,0x801da3f0195913b,0x80d2d49101598059,0x8994759d9899598a,0x2d99048015901804,0xd2d784749d2d499d,0x907a3f82999d2d99,0x980999d53f859805,0x4b3f99ea3f298490,0xcb3f491590159e98,0x4fa3f0194910c041,0x19949908a4041040,0x2103a21ba0101790,0x8410101010b3f019,0xc94219084094320d,0x42c489a3f418a3f4,0xd5b3fb95b41b3f9c,0x6508480b9644945,0x60db3fb9d90f0fb3,3986704833425]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 59 [0x419180310d651917,0x3654191f9803cc65,0xcde70354191e5d70,0x32584125d8032541,0xde41703254125d70,0xe702541ede60325d,0x25410ee7032541fd,0x418312d2541e9703,0x235d541703235d58,0xd6a80325411ee703,0x5416aaa8036541d0,0x6a8035416aaa7036,0xc65416a803658a41,0xa8036541f96a803c,0x416ad703654101d6,0x80325417b9a80325,0xe58418032795419a,0x3258419adb90322e,0x80d80325419adb80,0x4151d9a80325819a,0x80325419aaa80325,0x3ee4170325419af9,0x1803254ee4170325,0x42a17b803258a42a,0x803279542a180325,0x2a1898032542a1db,0x32542a151d803254,0x1f98032542a1aa80,0x32541fc8032542a,0x94170325415ee73a,0xfa2529417034a52,0x54173a032541d3d8,0x36ee254170350d4a,0x85d80fa50d254170,0x31b254173a032541,0x1fb7037ee254173a,0xfa2541fb7034a54,0x954173a0325417b8,0x703245d54173a327,883245465]
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 1014 [0x767629db3f603036,0x41f7841f7699841f,0x1fb91c4eb4048148,0x1f59a41fb95963a4,0x4945d449eb3f08a4,0x54945db92c85bb98,0x901e9410245db96,0x9170d905a7101741,0xe9295a759fe0f295,0x729e9295a7129159,0x175a429f23fad2f1,0x19104175a59e9129,0x90f93943d4a29171,0x410908a41239023,0x9010101041019941,0x98a05a0849101594,0x2f1059d900914915,0x95a9901010033fcd,0x8a05a19959491019,0x419908a41995a990,0x3208a31073529199,0x191010301019151,0x491301049fb3f501,0xb9b41f0c3f510195,0xc41f3590c3f3431c,0x21934932cb9c41f3,0xc3f5d41f1c3f3493,0xf5415a5019541592,0x971492189e41f1c3,0x90972133f092e926,0x1a92a92162162176,0x5454646454132a92,0x475051ed2f465654,0x4825928519504bc5,0x9840459e92474041,0x13c3f29809592945,0x2912901291989712,0xf087047029474319,0x12941840aa8483c3,0x28962294a9294290,0x164629b92901621,0xb984848414219841,0x414042101269b9fa,0xa9054517472e9429,0x9475454094754490,0xeaa921b7a940d954,0xd2f451a924a92412,0xc545475439405a9f,0x291b5d9504594755,0x54a9052915905250,0x50e2f4540d954757,0x91b0449042905954,0x9022910b97c21b02,0xa42d90454fa4a904,0xd940473b9fa2c4f,0x340a1f44c3f38c43,0x96c3f3215c3f34a9,0xca01191ca4141931,0x2f85c3f606ecca41,0xccaf41f68233f42e,0x1f64caf41f6ca69e,0x55d293d52ca649f4,0x3fab23e2f4926c3f,0x2ab526b3fecca233,0x52ab2ca2d95d955d,0x272ca249249ab2ab,0x3232021302d92890,0x19327c3f38928921,0xb69320697c3f3892,0x9d969023832695b0,0xd69321321389eb6,0x2eb2198193269eb4,0x72eb2ab2ab220d99,0x9289232021328902,0x6990d219328c3f38,0x49490d6925b23243,0xf695b25b09492494,0x43696c9c3f5b2151,0x9490b6932132132,0x5b251f695b251f5b,0x9eb69368c3f69069,0x932324325b069d96,0xb383249284243186,0x5b25b2ca29926c25,0x903732492ab29c3f,0xf5ac3f32b130d938,0xa93ea3132b3897a1,0x19cc3f321bc3f389,0xe2f40d332fbc4193,0xbc351f545c2d5894,0x51f4351f540d7b3f,0xd5e2f89dc3f1a653,0x1f5452b150518940,0x3f540d8b3fcb1a45,0x451f1a451f1a09ec,0x1a0bcbbc3f62b61a,0xdc3f1a61a064d1f6,0xb892b8960b6e2f89,464042774540706]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 60 [0x417ad70fa2541997,0x324a5411ed80325,0x3ed8032ed24a5418,0xa5418ee70324a541,0x17034a5411ed7034,0xd4a5417034a533d4,0x7034a5413ed7032e,0x419ee7034a541d9d,0xee702541aee60325,0x325cee417032541b,0x7bba8032541e9d70,0x325419ad7032541,0x4109fc802541dee6,0x803258a410980325,0x3d0980325410900d,0xd2541098032541d,0x803254185d09803e,0x541097031b254109,0x80325417b09831b2,0x5410970327954109,0x803254109db83279,0x1091a80325410989,0x3254151d09832584,0x9e980325dc410980,0x254109aa83265410,0x9803254109f9803,0x1d41098032541e5d,0x32eee52941803258,0x4170324ed5294180,0x326541fc80324ed5,0x9418032541fcda80,0xfe529418032fee52,0x7032654100d80320,0x100dda732654100d,0xe60bc25294173254,0x325412fe7025411f,0xe8033fee0d254180,0x2541803e0d25414f,0x25416fe8035fee0d,0x80325417fe703e0d,0x25418031b254127d,3259675]
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 1070 [0xab52cbcc3fab2ab5,0xf891a2d95d9ab2ca,0xab9b3fcb1a2ab7e2,0x609cb162b61a2ab2,0x96433f09891a0619,0x1a609cb1a2b892b8,0x7913b9e2d7984b93,0xd363636136b96363,0xa1d0930b646343e2,0x8b93a1d3a1d694eb,0x46b93b0d5b693031,0x67963b0d3b0d3686,0x906d9fc3f60b6990,0x66b08898796796bf,0xb30b89ae2f37960,0x9679fbe2d00d3f89,0xe2dfbe2d63679fb7,0xbe2f81d3f606ecfb,0xbb5d1fbb68733f0b,0xcabb5d1f65b6ecca,0x89ca6490b80b860b,0xb20d3a1d00b2d3f3,0xd3a1d0b5b3eb0b60,0xd3f3030ae2f3eba1,0xb36c5bb0d0b66c3,0xbb0d60b66c3b0d38,0xcb4d3f62b65bb0d5,0xdc3f1a61a06d960b,0xb892b8960bce2f89,0x1691a60b60bcb1a2,0x1424f93943d4a020,0x1a240941a230d469,0x4ca1ca11910411a4,0x2ee2f41a230d4142,0xea2125d3f321a41a,0x324de1fa92732412,0x9908a009cb160632,0x4a06099906833f09,0xd948974049962699,0x49c91a9421924a90,0x49890491c5494057,0x40d9549057b2d92d,0x540475047404851f,0x4944954954954954,0x902d928928910215,0x21926959212a924a,0x695969ac89059089,0x9289289102172d90,0x9291d6949212a92a,0x69fa249d83f24908,0xa91d49291d69495b,0x449291d690990d2f,0x4496990d2496d3f2,0x12b0892b91d69249,0x8921926189ea8915,0xc1a92b54a90d9050,0x90f2f592a545c594,0x1a50575c2d589058,0xbc5cbc65d565d559,0x5c2d5891f2f5cbc6,0x5d55c7d3fbc65d54,0x2901295289290296,0x5598905750545901,0x950d5598b15c50d9,0x99a51f5e83f2f2f5,0x744d474f945c4894,0x5c02901e9459499,0x18d3f49052890129,0x4492a54054749549,0xf499490545494490,0x4d997479904698d3,0x10892902d9b94745,0x49fa034b90189ba0,0x9169492d9b949890,0x9f83fb9b51fb949c,0x8901890229b51f44,0x9240954749258950,0x1505454944904521,0x9b09b10101cc41cc,0x9a19a419a1219210,0x975d19a131c975d1,0x339a91947c947343,0x4175d31975d6316,0xf319319341431961,0xf1931930934109d3,0x9541231a9194ad3,0x1519521751515171,0x9210505101010954,0x93415d51fca64121,0xd51f1ca51d51f510,0x164161616412171,0x27f2f8ad3f606241,0xd752752ca2d33ffc,0x685dca06d9625255,0x394abb85d4928fc2,0x2392392392f93902,0x182321339eb59239,0x59ac693282392392,0x1231932e93269eb3,0xac25928219269592,0x92392392e9859693,0x1216921bd3ffa123,0xd3f312cd3f19fc0f,0xf31916d3f389321d,0x490a490949232dd3,34746899]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 70 [0x2bd8031b254117d8,0xe1b25418031b2541,0x31b25419fe8038f,0x5417b8032541b4d7,0x80325417bda80326,0x137d8032afe79541,0x795486d180327954,0x803296d795418032,0x1a6d80327954143d,0x27958a4180327954,0x4180327954189803,0x3267954170326795,0x199f973279541da7,0x7032f2d419970324,0xd5418980bc254199,0x32bfe5841803254,0x11a9032654d58419,0xed5841803254d584,0x80325c541db80325,0x89db803254180ddb,0x3265841db9032541,0x41db80325ed54170,0x342d25c541803265,0x84180325c5418980,0x23bd58418032d2d5,0x180325418980d803,0x47d18990342d6584,0x584157d899032584,0x1a80365841898032,0x447d189803584189,0x3254157d8980325,0x18980325f9d41898,0x3654189703254b6d,0x5841903541891a70,0x3265841aa9037c26,0x41f9803cc2684180,0x70325820d1703268,0x25416ed703258bb1,0xd11d6025417ed603,0x32511dcfe603254b,0xed7035bd25411d70,0x11d7ed60325411d6,0x18032541dfe70254,0x1ffe803efe244d54,0x541000f703244d54,0x17032654151d8032,0x35dc411a70365dc4,0xe99037c26541e990,13527946829]
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 1374 [0xd3f3109321923491,0x31213121949c93fe,0x932c903c92ed3f32,0x932695b34990dfa6,0x269492126931932e,0xd369fa249289219,0x730a9392e9269499,0xe51f6316339037a9,0x9a9e51fa91ab3f39,0x16101071e51f3193,0x9316323196153196,0x91ea310fd3f31931,0x3f1931930e3f131a,0x3923191a9191a91e,0x1f5f51f5391a594c,0x693f394c394545f5,0x790394c39061f515,0x1061f8b0c939c2d0,0x1b8f2f453e3f2e3f,0x4e3f55c545475405,0x95899f2f595aa504,0x559574e3f594c517,0xa5e3f5161f5059bc,0x5414c541a5161f55,0x453951a5261f2a47,0x46e3f540522daf2f,0x594c5261f47d3f5,0x958959bf2f4592a5,0x5e952956e3f59757,0xa5c9510a10d514c,0x950a1361f2a5195d,0x505914c55a1361f0,0xb51cf2f4b1461f2a,0x5356461f5a509598,0x5d50a25d51514c10,0xd2a5c0d655a10a9,0xa451c0d11a55a1c,0xc54c0d62e3f5174d,0x65a60a60ac0d5a6b,0x161616bc6c0d6c0d,0xf13e3f51ef2f4b45,0x661f64b545459661,0x195d609109109609,0xf21d63761f621d45,0x670e3f6761f65761,0x1f1091094511a609,0x1a60915454091a86,0xa06d962671e3f626,0x5255d1a2103ffc21,0x9598b1a85dfc85d6,0x961f0939598b1593,0x94b5909598b0959,0x9961f55a15916559,0x9509070705059b5,0x8081a61f68281239,0x920918a61f1080d9,0x9102910809393715,0x10d019b010939093,0x10981057a5817591,0x8109139c61f68160,0x599959789108081,0x2918929545995929,0x2918e3f0929593b,0x7a25907590929759,0x909e3f1009103b0,0x5910515a103c3f59,0x13b59d61f615a14b,0x913059091d61f159,0x915196101359181c,0x1319612107190161,0x4ac1931901029303,0xc474994804892121,0x4749959ae3f4494a,0x59e940594591927,0x5995754599957589,0x988b5159095950e9,0x85e61f55a5650955,0x3f810e33f88e3f79,0x8499809509749706,0x9394929e986ae3f,0xf087470d90749098,0x98f61f4041489e3,0x908484f61f684674,0x645a418b17545a49,0x9475922d059071f,0x71f409c12f4071f,0x71f685a593212159,0x1f59d91859093591,0x1c95909591591817,0x905a599b59095918,0x9809559859859d90,0xd5a5909859d0d50,0x59d948095095a49d,0x1659a5d5910d591,0xb54c01371fc91079,0x95a18b1098b45458,0x3f6c98b51371f510,0x1961ce3fa96101be,0x1471f50d1451471f,0x94689795161de3f5,0x5203f5951529e955,0xce3f059559559559,0x303f4540aa546475,0x1ad0d61a60659545,0x8c4d5984d8595596,0x965d0d5591ad0d6,0xf5ad0d1a6595d0d6,0x541be3f65a09ee3,0xf503f14511aa5d59,0xaa5d54541aa5d043,0xf10a831086212681,0x10ab936181038fe3,0x1f383671f0931568,0x809309b930a37367,0x71f383771f30a686,0x43f803f129129177,0x129129e9295a7293,0x3f10101075a171e9,0x108a05a990443f90,72346789772085520,0x9739f93902394a01,0x399971973970f3f3,0xd4d410f3f0991999,0x9f9d901010101039,0x6301010f93929103,72215965740523568,0x7101b9103030130a,0x6301b96161b90d90,0x1910161917101363,0x13c3196121071915,0x319018d3f3029303,0xab5d60a94d145119,0xb5d6ca49b5d5406c,0x161b5d160a60a6ca,0xf0162621ca101194,0x5312f3f352d011f3,53882161156690]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 60 [0xe9f97032641e9f98,0x32520d1e9703241,0xd41e970325bb1e97,0x7032656bd1703281,0x41100f80326517bd,0x702654167d703265,0x41d0d8037c254d0d,0x41d0d91d80310d25,0x32541d0df980325,0x25418037c258a418,0x37c2541f9803cc7c,0x418037c254101d80,0x3264c417032654c,0xad418032641200f7,0x325464daa703265f,0xaa803254e3d1aa80,0x191daa80310d2541,0x3254103daa803254,0x9aa803258a41aa80,0x6541300f8032541f,0x803cc254164d8032,0x9bd4703254164df9,0x32654187d803265,0x1400f803265487d7,0x26541d4d7032654,0x1f980310d25e3d17,0x541500f803254e3d,0x310d258a4180326,0x1f9803cc10d25418,0x254101d80310d254,0x3265abd4180310d,0xf4180326541600f8,0x103d91d703265700,0x3258a4191d80325,0xf8032541f991d8,0x654cad1803265418,0x803cc254103d8032,0x900f803254103df9,0x3cc28a4170326541,0x63d8032654177d80,0x24101df970326541,0xf60326541a00f803,39066368]
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 555) (nx := stop_x_7) (decH stop_P_8 1304 [0x1db9386349360a15,0x1090a09b1d3b1d3b,0x1d14fa1090a60a09,0x9415bb1d49b1d43b,0x108a41717417121e,0xa109410910104199,0x296396179679317c,0x71f7a71f3f3f6167,0x169a71f171e919a,0x9908104f3f616021,0x17019926698a2190,0x898102b71f109310,0x71f1981810951849,0x21010f9b71f8181b,0x3f61650602930510,0x6f3fba679601f95f,0x61080810ba105126,0x5329e93089695730,0x732051029068956,0x7f3f30302aa34943,0x413f3ffa121937a5,0x835f3f9c12c14f3f,0x9c9193f5c95c71f3,0x9101901635454607,0xc91cbb60ac909c90,0x31b908f3f3b9155a,0x1d71f031dc319f3f,0x136b9af3f303d71f,0x9b93b921900a303,0x9132c39c30ac9093,0x1e71fbf3f42d1b97,0x2d1545442d15154c,0x93fba1e71f1cf3f4,0x9080798029070702,0xe0d686981dc80950,0x8099f3f809809178,0xe0d2f3f08e0dcf3f,0x290393fba201e0d1,0x9829020290793080,0xf3fcf3f809e03f30,0x4fff3f08e0def3fd,0x202e0d2e0d104f00,0x102907930ba0a020,0x201f71f2f71f290,0x849898710e93f102,0x93108081f1010951,0x81f8181081f1980,0xa191b96f3f6204f3,0x8081010510167cb,0x910ba08480295061,0x373304f01929b1b,0x37c2969313038969,0x3fb389db3fb9ba31,0x494307329730290,0xf12f02029b1010ba,0x8962912989030b9,0x109bf3f9b451b929,0x93f155a51bb1c10a,0x81f101963160290f,0x910ab910910a311,0x281f1b91ba39c2c1,0x9060931073281fb9,0x8383036860830301,0x3837f3f84834323,0x21937a5313810351,0x9979669383848343,0x990840404f646ba,0x21019926698a28a,0x9921010320102101,0x190990810504f616,0x93474019926698a2,0x95409b0899084040,0x80f920842aa09940,0x4f64699304f60604,0x3697969796699960,0x7499704f7692924,0xf49804f087697084,0x404f4c942aa04904,0x9604f9c42c504f41,0x291902917a75b3fb,0x30307a5231929171,0xa5094381f4537a51,0x9b93381f5381f567,0x93eb34a04f894ac6,0x373481f4481f7346,0x3581f69373435690,0x35b30a31309309b9,0xb04f589581f3581f,0xa57a464589bc50e9,0x987a897983010152,0xa04f847019846980,0x681f47e9429e9809,0x9f90d90692901690,0xb053041032015129,0x540647474095459,0x76972542aa509345,0x40243260799704f,0x4b04f54510697084,0x40aa545303034545,0xc2c40940a4309473,0x96101732aa354739,0xf810123192917612,0x1f609309478b9643,0x47e94781f7686778,0x9b92a904f889781f,0xb989084b9840b948,0x1fb92c83c9fa2e98,0x9615319610107188,0x6451193193163631,0xc40c3f631cc04f0a,0xa31c16d04f0a651,0x9101dc316901711c,0x312373f901d91016,0xc04f818343198f3f,0x9010a31071931931,0x893804f1af3f3131,0x619319310931eb3f,0xc5db9131d04fe04f,0x3f63c5d145195d63,0x101071c5d65c5d1c,0x9316343196153196,0xf93902394a1931]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 1101 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[202,459,441,180,425,401,421,408,213,398,432,188,455,247,42,303],[410,3,477,482,54,215,184,197,2,208,397,194,411,34,480,481],[236,210,267,190,30,284,269,439,212,244,203,433,431,191,436,163],[286,295,183,430,138,205,451,302,48,181,418,139,162,157,193,35],[434,291,186,237,45,66,80,158,81,400,207,435,440,95,148,36],[192,109,89,233,96,307,37,262,52,268,168,288,171,111,125,135],[141,142,152,329,164,178,50,263,272,75,82,87,98,110,114,115],[116,172,144,127,131,132,133,145,146,147,151,153,155,160,161,487],[407,38,543,40,589,618,630,675,676,677,678,726,727,728,729,730],[53,57,59,61,64,68,934,78,995,996,997,998,86,94,1116,1184],[99,100,312,1234,106,169,112,241,1370,1415,200,149,150,156,159,167]]
def stop_d_9_0 : List (List Nat) := decS stop_W 38 [0x41cbd7032541bbd7,0xd8032541dbd70325,0x4152d80325294152,0x32654152d803258,0x7a1ac703257a43b7,0x1703257a1ba70325,0x60325b41603255b4,0x3250a4170324197d,0x541a7d60350a4160,0xa418032592d41703,0xd257a4180325297,0x9803257a41fb8035,0x587a41803257a419,0x1803257a41e98032,0x57a411a8032657a4,0x41703253cd417032,0x70252c4160325f3d,0xd2541c70325f4d41,0xc8032541c3b70361,0x411cfb8032529411,0xc803258411c80325,0x5411c1a803265411,0xd170325473d17032,0x325490d1703254b7,0]
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1097 [0x9080707070707078,0x8691194e1f17a16,0x1391418619867a86,0x6819086961195e1f,0x20606e1f8197a819,0x81611927a21927a0,0x56e1f10a1020f170,0x20f1263d1020f51,0x1f0e907088e1f190,0x90190192920b0f5e,0xeb29e1f2b163d6a1,0x69963192eb121202,0x49680968ae1f4e1f,0x3d1941216d919296,0x39121be1fa9163d7,0xa6194265b4392192,0xe1f64a6c1d6c1d64,0xfde1f5b81f5454ac,0xa0b81f3b0f4653b0,0xee1f05a0f81f0305,0x30303242fe1f405a,0x31f1f0f1f00d600d,0xa34327a3f1f42f1f,0x7675aee1f75a75a4,0x1f5f1f73760d4f1f,0x8f1f03760d7f1f6f,0xa60daf1f39f1f60d,0xcf1fbf1f7ee1f5a4,0xef1f60ddf1f3760d,0x1a5a4af960dff1f3,0xa102f3002f1a9b0f,0xce1f64a64a9b0f31,0x9047090f1f5a4a,0x9302f202fd0d1a74,0x2f09502f43402f0,0x902f09802f702f46,0x9d0db02f3a02fd0d,0xb81f3d02f43c02f0,0xe02f1f1f5ace1f4a,0xfd0d112f012ff02f,0xfd0d412f3312f212,0xa4a89d0d612f3512,0x2f3712f1a6c0f1a5,0x3735a4a6c0f31a81,0x2f34932936402f30,0xb2c12fb12fa12f91,0xaa4b131a323b2323,0xbba14baa5aad12f5,0xe12f1aa72f1f4b14,0x2f09aaf91aa17aa,0x2faa83daa891aa16,0x3d7983d04aa40a91,0x83d040022f127929,0xd40483d794179db,0x2f46702f46f1f047,0x4048ba12f434012,0x45c6ba45c42222f4,0x422f48a1f4aa322f,0x6802f4f914745c41,0x1db1db404fab12f4,0xea0ea00c522f0ea4,0x2f020720faa0622f,0x7f1f03f1f0c0ea72,0xa891ea1902f09ea4,0xea48ac12fea720fe,0x1f2a30720f794040,0x2f37303ba822f3de,0xa02f3f9037a22f92,0x493293712fe9512f,0x2f4db4b22f93ddb3,0xdb0db023b2d22fc2,0x30323b20303b020,0x2f040e22f3030ba2,0xf1f0309b03023bf2,0x3812f1612fb02f38,0x3d9323b120349329,0xe1f326132f032fd9,0xef1f9f1f3ba232ff,0x2f3402f093002f99,0x3893c02f09432f33,0x532f93d79349329,0x79479079732f632f,0x434343b43b2323b2,0x32f40832f436ba43,0x2f1ff1faf1f31439,0xa02434346d02f410,0x32f4037070707075,0x6082bab32f06242a,0x922923710725a260,0x2f13c32f22924924,0xf0941e32f23912d3,0x801a82042f42f32,0x29142f0295a1a308,0x42f0442f342f242f,0x842f3742f03642f5,0x6c32f30730408319,0xb0204942f3493293,0x9126868a42f34323,0xc1d6ba0260b42f23,0x14b139439460c1d6,0x2fa3d1a3d170c42f,0xb10815942f10a144,0x10a3d12b3d1a3d14,0x2f48a1f41406e42f,0x414542f3910d41f4,0xe907152f052f3041,0x3642f293bbe32f3,0xf1b3db61f3b42f03,0x1213023b2352f252,0x52fa32f39936323b,0x93893c32f09552f4,0x3742f2936b3f32f0,0x652f213d9a42f359,0xb3d7932640752f18,0x923239121852fa91,0x436952f134313b43,0xd042f4614341ba43,0x4a24143842f39e0,0x972957aa52f767ba,0x52fc52f7bab52f71,0x1a519e52f57a51ad,0x67a29606764a7a19,0xf57a54062f63f52f,0x194a7a1946519162,0x96f52f19019719ba,0x362f6262f197a291,0x1927a2462f1927a2,22063]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 35 [0x51ab703204d51ab7,0x3252941ab83a032,0x41ab8032541ab998,0x32541abe9803258,0xa941780326541ab8,0x9160325a91770325,0x703254175a80325a,0x32515a60325175a,0x254178032541c2d7,0xb703254170b8038b,0x25417c970325410,0x254102d702541c96,0x698c1d0325417803,0x325416970325417,0x2547597032544977,0x17ac703248c17703,0x7803254191780324,0x54176a80360d2541,0x17803254179a8032,0xa03254178032542a,0x170980325417ba83,12884]
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1357 [0x62f17a1691190808,0x62f819062f869136,0x7a201927a2862f67,0xf9576962f56aa192,0x1262f50a5b20f575,0x5b20f762f5685aa5,0xb62f50b20f52c3d,0x50c62f525c20f5ea,0x362f58a5c20fc52f,0x2f192ac20f862f50,0x9719f90197e62fd6,0x2923d0f162f19e91,0x192a30462f195919,0x5c3d6a190198f62f,0x56a52525b2072f2b,0xb0172f51925b5252,0x2f5019525b519859,0x252519019292ebd5,0x2f272fe52f6996d9,0x19296496f52f0937,0x2f6d93d9562f1959,0x5c3d73d198472f66,0xb21925b525572fab,0xd3d3a0194265b45,0x72f6906c872f772f,0x72f8078a72f06909,0x7d72fc72f86c81b,0xc9f72f86c81e72f8,0x6916a082f3907078,0xc282f182f0bad3d0,0xf482f030382f6c06,0x82f6c81682f07582,0x982f390707882f87,0x8306c808086ca82f,0x82f6c0376c07075a,0xa13a07086cc82f3b,0x82f3ac93a7cd82f3,0x7cf82f040d3d80e,0x292f192f020092f2,0xf3a7c392f3a13a07,0x692f40707592f492,0xf13a0705ad3d0242,0x992f892f3a7c792,0xb92f7c07ca92f06,0x90707d92fc92f019,0xf60ba7cf92fe92f3,0x707f81f1907cf81,0xc6190a2f7c07077c,0xe20fbc0ba05a307,0x1092a2f0301a2f29,0xd04df3de3de20f09,0x1e20f10910939014,0xfbc1064182f772f,0x9a2f8a2f7a2f39f2,0x2fa94813a17aa2f1,0x2f39ca2f170717ba,0x9071813a1639c9da,0x282f872f1c9ea2f3,0xf39bc010a92ff82f,0x2b2f11b2f0b2ffa2,0x174b2fa93b2f3917,0x16090ea0395b2f17,0xb2f09bc707613093,0xea1ea7b2f1309316,0x109717ea1ea39010,0xab2f9b2f8b2fbc09,0x391717bc1717bb2f,0xbcdb2f1091cb2f09,0xa391a39eb1a391a0,0x92f382f972f0391,0xf029fa2f7a2fb92f,0x2f10c2f07fb2feb2,0x2f4c2f3c2f2c2f1c,0xa7c2f16c2f07075c,0xc2f29709c2f8c2f1,0xa01a01a01a0bc2fa,0xc2fcc2f7071a2901,0xf290d2ffc2fec2fd,0x92d2f070707071d2,0xf060ba05a303d2f2,0xb05d2f290130f4d2,0x44d130f34d124d0f,0xf1c964d39054dc9,0xb2f8a2f019203013,0xfbc90c902920490,0x93a6912074ac90c9,0xbd2fc9390707078c,0xf0c939c91a21cd2f,0x86a8a93a6a14add2,0xfa91ea2fa9073aa9,0x2f482fa72f0fbed2,0xfb1b2f9a2fc92f19,0x7dd2f0c90eb2ffb0,0x907076afbd1d16a0,0x9b0fb0e2ffd2fa93,0xf3e2f32e2f61e2f0,0xf6b2f5e2f70764e2,0x9e2f8e2f7e2f66e2,0xfb9b09b09b09b0fb,0xe2fae2f7079b0c90,0x9ee2ffbde2fce2fb,0xb0707fb0707fe2fc,0xf2f2fc91f2f0f2ff,0xf04a0c90f90fb3f2,0x330f6f2f15f2f4f2,0xf9f2f08f2fc97f2f,0x330f1c9bf2f39af2,0xf582f804a0cf2f4a,0x2b2faa2f0d92f292,0xddd2fc90fb2ff0d,0xfff2f8ef2f0df2f2,0x20d8c9103ff0d003,0xf0d303f020d0203f,0xd503f0c90403f20d,0x7f0d703fc9603ff0,0x2f243a873a74a7f9,0x903f803f3adf2f4f,0xfb03f3a0242a03f4,0xf43aef2f05a30c03,0x3fe03f3a5242d03,0x23a5ab72f3a03a1f,0x2f0c2f74d0914091,0x821ae2f6a224d1cc,0xd130d45803a14a3a,0x3a13aff2f5f2f230,0x93a013f1a3a74d87,0xf3a74d3a1113f3ac,0xa74d413f313f1213,0x713fb94613f513f6,0x1801641812813f42,0xdc2f39730f39913f,0xf10171818be2f169,0x13a39c9b13f39a13,0x9397103a103ac13f,0x397a13a5a3d13f1c,0x3a003fce2f12ec2f,0x3f82f13fe13f1239,0x9884d3a780808602,0x9146392f85123f8c,0xfc2f1c2f84d09140,0x858de2fd1d6934d1,0x3f1223f884d16f2f,0x1523fb984d423f32,0x694b91b94623f1b9,0x2f3a316a3723f3a5,0x3b2f4e3d6a23a3c7,0xd2f2c2fa30f8b2f,0x2821ee2f6a244d6a,0x13a103f7f2f24581,0xa30f823f3a13a73a,0xa23f923f582c93a8,0xf4c23fb23f6aa30f,0x219492f80b242d23,0xd9b2fa96a96f3da9,0x3f8081c9293c2f94,0xa8081c980bf23fe2,0x9033f6a8c9213f84,0x8787c994d133f8ca,0x333f233fc994d081,0x4d533f81a433fc91,0x4ac90733f633fc99,0x3fc91c97c903a0c9,0x3a3d72f858c30f83,0x30fab2fa9404da92,0xd200d2c9294c2fc,0x3f5c9223f3ac9450,0x8c94c9c30fa33f93,0xf81878080819b33f,0x9592f89a3aa4dc33,0xf66a6ba2f14d6a21,0x2f5c2fa4dbb2f4b2,0x8fe2fd1d254d6a1d,0xcd33f6ac98f2f89a,0x3f6aa4de33f8c6a8,0x3f2143fa4d043ff3,36]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 33 [0x2417997032294177,0x417e970328417703,0x4178032654178032,0x325417da874d0325,0x4191803254171a80,0x41d5416a803241d5,0x803241d542a18032,0xd541703241d541ba,0x803224d5417032d7,0x1d5418032641d541,0x41d541da874d0324,0x703241d5411a8032,0x22b541703255d541,0x139803248c139703,0xd25413980325419,0x98032541396a8036,0x42a13980325419a3,0x83a0325413980325,0x10939803254139ba,0x7032294139703254,0x2654139803284139,0x74d03254139803]
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1173 [0x1aa1aa1767897f97,0x3faa1aa9f2f3978,0xf323f1313f73a72,0x3f933f033f923fe3,0x3f443f39343f70d3,0x6643f073a0e30f54,0xf423f1413f303f0,0x3fa33f133fa23ff3,0x7f30f843f1743fe3,0x72a02a07c97597f9,0xaf2f0b4d2a02a078,0x513f73a7403f2ac9,0xfb4d523fe13fa13f,0xd0943f7f33fc9b23,0xb4db43fc9a43fb4,0x503f0c907c43f03a,0x23f140f623f1613f,0x1d43f140f043fc9c,0xf082f6199140f1c9,0x2f692f31b82f3982,0xfa90091d90a2f6e9,0x153f0053ff43fe43,0x10916b2f09ea2fa9,0xf095b2f16189ca2f,0xda92d2f6c2fcccb2,0xd2fa931593bd2f64,0x99d91d91f2f0f2ff,0xf2f398a918a91d91,0x3f1a03fb9603fa9b,0x8b93aa98a93ab9d0,0xfccb9f13f1713fb9,0x253f7b9143fa9d23,0xf443f10353f17a91,0x3f1a9a43fb9cc743,0xcc1c91cc39ccc9d4,0x1c9292149162131,0x124a101c9453f1c9,0x9c910171c91813a2,0x4ac90653f553fc93,0x7c90c93ac98c90c9,0x53f1ac9c4dccc9a9,0xf2313a82f6921b17,0x916161091219f92,0xf0e2fc9297c2fc4d,0xb9212c93921b22f2,0x9c4d843f543f1691,0x3f101c4dc91c939c,0x3f3a1953f8101685,0xc82f31cc397101a5,0x9e0d39db2f161641,0x703f3f2f1c93d2f3,0x3f1243fa94813f14,0x6525202839c939b4,0x52421a2e1db53f48,0x12d53f486126c53f,0x24328652526e53f5,0x252452f53f483525,0xfc53f4346131654a,0x63f09e1df9848e53,0x9e1d163f4309310,0x2f94af94ae1d4091,0x9828692823262326,0x2363f62063f263ff,0x63f640f0640f463f,0xd999d9640f663f25,0x6921269269239965,0x3f763f99063f0999,0x9499929996990986,0xf4901f29923563f9,0x963f251242421901,0x21b321b242102323,0x1b21a2e1d299a63f,0x63f58421262091b2,0x45199c63f401016b,0x61051aa1243663f,0x3165aa1aa3901081,0xd63f5740f3953561,0xf63f09740ff9e63f,0x9109073f3930931,0x2a0f92a02a0740f1,0xda001d2a02a02a0,0x3f3273f6173ff92a,0x673f573f3473f637,0xa973f01d873f773f,0xff63fb73ff9a73fd,0xf73fe73fd73f6c73,0x83fda083f01d001d,0x249c82f99c8701d1,0x2483f4383f283f9c,0x59c0583f5053a524,0x14a58573f525840f,0x5059c52530d52505,0xf5da5683f1a5840f,0x983f883f5840f783,0x9b83f3980512a83f,0x83f10c83f5673f16,0x83f1039dae83f39d,0xda39093f105109cf,0xf5773f12395193f1,0x580565339393f293,0x8873f5695457a58,0x85858585858493f5,0x3535053a569593f5,0x28973f525254959c,0x1a5395059c525251,0x80ba92693f5da585,0x1fd63f0b60b1920b,0xb793f80b80bda231,0xa893f0b8da883f80,0x9311f520b993f87d,0x93fda1b93f8a93fa,0xda01d839d93f81ac,0xf50512850dae93f5,0x535c95851a539f93,0x252500d2da254956,0x39a1929a25da5da5,0x940fe63f9a69a89a,0xf729a8a73fd1d29a,0x25940f1a3f8580a3,0xf3a3f2a3f9ada89a,0xa3ff972524a3f940,0xa39818151aa1f965,0x40f3959c19c5aa1a,0x7a40f02a3f893f5a,0x8a3f397a3f171d4d,0xaaa3ff97a40f9a3f,0x8702a02a02a0f9d,0x9c72ada0f1d2a02a,0x83f983f7ca3fba3f,0x693ff1d593f293fd,0x3fda3fd4d73a3fda,0xb3ff1d0f1dfa3fea,0x9cc991f1d1b3fda0,0x93b3f2b3f9969939,0x902d0999699f63f0,0x99951d9083fa9da9,0x9a9398a918a9199d,0x584b3f58a95483f9,0xa9502d39393fa83f,0xa3fd4d5b3f994a3f,0x102d3902dda0b3f8,0xda01da395102d1da,0xa107b3f1da56b3f1,893853]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 33 [0x391a803254139da8,0x325408d17032541,0x4970d7032541dd17,0x325419170d803254,0xd803254170d6a80,0x170dba8032542a17,0x32654170d803254,0xda874d03254170d8,0x170d1a803254170d,0x32518d41d9803254,0x2d7032541d928d80,0x2541d96b7032541e,0x541d0d7025416b60,0xc00f032541d98032,0x413c7032541d93c8,0x8032548c1d980325,0x91d98032541d9c0d,0x354191d97032541,0x1d99a803541d96a7,0x32542a1d9803254,0xd9ba83a032541d98,0x32541d9098032541,3458140854656]
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1025 [0xda8210da8b3f1bda,0x9b3f7da1b5da8251,0x3f1adac40f99daa9,0x1b61b2692c91b1ab,0x391b21b2dac40f09,0xa39da9a3f1b251b2,0x6bb3f101c40fda1d,0x3f10db3fcb3f5101,0x83f1da39519939eb,0x648039da391b3f51,0xfb3f0302904941a0,0x9408481c3f0c3f4,0x606280eb4eb4091,0x20691201a0492c3f,0x208030213c3f2eb1,0x8214c3f2eb120691,0x20c3f4643a202802,0x1a211d4721252028,0x6121280202724242,0xa20283824121c3f4,0x2023242472125243,0x2524c92472120283,0x9ccd916d93d92424,0xd96d9009d905c3fd,0x993c3fd93d911d09,0x692692b9124c3fd9,0x11d17b917b969212,0x242111d411d212b9,0x8202102323272124,0x282723202324214,0x921a211d2d927212,0x71212121b209262c,0x9416c3f484710101,0x64062414141414d,0x4040407c3f4d40f4,0x3f48944a40488c3f,0x6ca41c803404ca9c,0x420bc3f47a40ac3f,0x70707040cc3f41c0,0xdc3f407070707070,0xb0d3ffc3f407ec3f,0x39439404f40feb4e,0xf02901abc3f7c3f0,0x3d3f2d3f40e4d1d3,0xa10910905d3f4d3f,0x298d3f07d3f6d3f1,0x1a01a01a029f40f,0xad3f09d3f1a2901a,0x9dd3fcd3fe4dbd3f,0x3f0e4d0fd3fed3f2,0x30e4d291e3f0290e,0xe3f290ecdc0ba05a,0x905d1f4d090fc02,0x10939025dca15dec,0xc4029449404ec109,0x4fc4040404ca404f,0x843404040401d3f,0x77e3f07464343464,0x4040fc4a4643484,0xe3f9e3f48e3f0404,0xffc04ce3fbe3fcaa,0xfe3fee3f40ca0de3,0xf3f40fcca40f3fca,0x4209d3f47a40601,0xf45040402f3f4ca4,0xf3f09889184083f3,0x805f3f8ca84eb44,0xad3f69080d7a069,0x9794081858e3f069,0xd4509645a484a466,0x4044a4209bd3f412,0x7f3f412d6f3f4146,0x99f3f41c8f3f4ca,0xa464209412b94094,0xf12d30d8c3f1c5a4,0xc89e3f42f4d092d3,0xaf3f1c12d1c230d1,0xc828230d2bf3f12d,0x5d13d3f350f11c61,0xf350f1c21ae3f420,0x964640868212cf3,0x964840940941c41,0x43409cd3f4510f45,0xd46343404179b948,0x4215ddd3f47a45e3,0x2ef3f4ca48df3f41,0x4f3da919cc3f8645,0x450f2dc3f40ba90b,0x3f848081ca294d3f,0x98caaf3f9f3f86ff,0x41004fca450f7947,0x8428981104f809a9,0x6304f46450f204f,0x4d464348404f414,0x4ca41c4ca2944945,0x504f8180819484ca,0x86550f604f098891,0xc3f49a799a414d79,0x79ed3f5d3f550f2e,0x79ca868be3f4225d,0x948c2704f550f794,0xf9170f910514b127,0xa1fd3f35d135d171,0x910914104ace3f10,0x910910935d179410,13776]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 33 [0xd984d80325841d98,0x326541d98032541,0x2d417032541d9da8,0xf603232d41603253,0x1d25841803241d00,0xd5d0361d25418036,0xe980361d254184d8,0x4d254170361d2541,0x4170325c3d417033,0x2541c0d3b8036c25,0x13b803541913b703,0x2541093b83a03254,0x84d803258413b803,0x254121d70325413b,0x14b80325462d1703,0x25414bac8032548c,0x4b8032541914b803,0x5414bba8032542a1,0x98032529414b8032,0x58414b80325414b9,0x8d5d0325414b8032,0x4be980325414b84d,206145]
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1093 [0x7904f804f019030,0xca00e3f29022d2a,0xf8a04f4b90e9de3f,0xf1bf3fb908b94b04,0x4fcaef3f22db9cf3,0xa022d09b9109b970,0xa022d1b91b922d1c,0x4ca8ca0cac04f0c,0x42ebca09a91ca0ca,0xca2920490202690,0x79120ca0692120cb,0xf0999096093462a9,0x96b09d9ca5940fc3,0x3f09593091e3f290,0x914a09414fe3fee,0xa947914a94098940,0x4f09109794890948,0x39091a9b91b914d0,0x4ca394a94ca09894,0x8240094a4090ca4a,0xf40fe04f09109409,0x91b092696f04f409,0xa4ca29209490d3f0,0x209791289120f3fc,0xa4ca09ca2b912169,0x90d57618761374ac,94421080953423237,0x89214f114f790d89,0x68690d676874a90d,0x9414f314f790d898,0x686a50f64af990d8,0xae9b42f2aa50f898,0xe923e91956926922,0xf614f514fe97e97,0xff9e90e97e971aa,0x14fe9aa0fe9021aa,0x14f58814f12e9237,0xbe92620914f21201,0x14f2cb32a14fcb2c,0x212f920272712cbb,0x139c14f19b0512cb,0x29120214f515e912,0x2824a213d14f1491,0x4f89828232623268,0xb50f0f14f72027e1,0xab50f89d14f2714f,0xf11feb5707021a21,0x7f11f89124f024f6,0x60d90f11f897070,0x907b021dd90d9089,0x4f6324f89224f06d,0x67b621d3524f6342,0x824f07724f89624f,0xd8907b0924f21d07,0x5030a24f5021d021,0xf56224f06956957a,0x4695858585854b24,0x30d64a68324f61c6,0xfc50fc24f6c50f62,0x60b6196864252d24,0x1d6867b2421f024f,0x258c24f6868e24fc,0xf861f24f7b2421f5,0x1d839134f8426034,0x4f69a68643619262,0x8624fd1d26d50f12,0x50f334f626234f85,0x52434fd50f68686d,0x634f534f01903026,0xf924f07b045de907,0x61f58734f50e9de1,0xf7b545de9d24f58b,0x5de917b045de9434,0xb82507b834f07b04,0x9042eb7bcb07b047,0x3b0f27b204902026,0x2cb07b0692120cb0,0x97497bc70767874a,0xfa34f74a934f7372,0x4fc34f8391a81b34,0x44f39f34fe34f7d3,0x24a391a391a144f0,0x344f2325a3244f26,0x61320172010271ba,0x121a492492292dc2,0x1444f23912169128,0x1744f2644f544f39,0x472f95268844f282,0x80944f2024124842,0x2821842a34f10212,0xb34f452625a2685a,0xdb44f41a44f4821c,0x526838242421a231,0x62424692142c34f4,0x62d44f41286c44f2,0x1524242d34f45232,0x971f910f91aa109,0x44f1aa1091091091,0x910912179450912e,0xea0bc10397941210,0x12143914a0df44f1,0x9e34f1010915054f,0x9179410910910910,0x2a192a32a3979410,0x2af902a7254f154f,0xe9444f2a32a31d07,0x9b9691b912692692,0x12131d131d09b910,0x54f10821212b931d,0x54f23212128454f3,0x4f09289122a28235,0x21212cb20720265,0x139126919b0754f1,0x29f34f1013152a12,9325100681335953]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 34 [0x14bda803265414b8,0x325ca4149803254,0x25ca160325ca1497,0xcb703254149cb803,0x703251cb60325149,0x25414980325419dd,0x3254149d1d80338d,0x49b97032541d1d70,0x49802541b9602541,0x4149c0d8032548c1,0x8032541914980325,0x496a80360d254149,0x32541499a8032541,0x9098032542a14980,0x2529414980325414,0x49803254149fb803,0x3265414980325841,0x9418032541491a80,0x50d2541823d03252,0x3d032541fb823d03,0x41723d0325419982,0x3213d416032513d,13490847990]
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1073 [0x44fd999096093d9,0x929094909009d959,0x9644f544fd95930,0x928a92791289854f,0x989954f091096920,0x89439212b92b9120,0x28232dc232424209,0x1d2b54f091a54f28,0x232144f091b21a23,0x655d20212126744f,0x2020d54f240d2020,0x4f1f54fe54f20691,0x164f0ba55d020206,0x8364f40d040d264f,0x664f1564f464f030,0x80808212764f3902,0x964f0864f5a8340d,0xb64f40d03a64f40d,0x64f2120340dc64f3,0x64f2b0d24055d20d,0x5a055d206912020e,0xd074f0602f64f120,0x9000d0174fb0d0b0,0xd60ba212274f3901,0x60374f00d19b0d00,0xfb0d0190474fb0d0,0x707070b0d619574,0x769120707070707,0x6164f21674f2eb12,0x121774f2160fdc20,72186178462421602,0x826232121874f2dc,0xc071072623232620,0x1201024a2323282d,0x912974fdc1691269,0x2dcb74f12a74f093,0x4f364fd54f029390,0x1a874f774f174fe6,0xa12c74f069120290,0x29f74f0e74fd74f1,0xa01a01a0184f084f,0x4f0284f1a2901a01,0x4f684f584f484f38,0xa84f984f29884f78,0xd84f029c84fb84f0,0x2190f84f20e84f29,0xf0284f27a240625a,0x2020094f212324f2,0x4f6913203194f693,0x980d69050ba50329,0x21969031690384f6,0x24d2625a2190394f,0x4f27a2642f4d0925,0x94f215f2f2024a48,0x2121594f240d2694,0xf39694f13016413,0x69131691584f6973,0x259212019794f219,0x7a2605d1625a894f,0x36232123921684f2,0x96693692994f3180,0x510f6940969534d6,0x6916916f2f784f69,0x15d2544d26231930,0x37f2f23884f27a24,0x9d0f4a94f6923232,0x2323192192031932,0xd29a54d219232323,0x8f2f984f2c0d2625,0xfd94f2c94f8cb94f,0x374f51864f4b1e94,0x32d132d170f94f10,0x210a9f2f1aa1a84f,0xb94f0aa94f32d131,0xf1032d1265d132d1,0xf1fa3912131071a4,0x10d1641964f5c2a4,0x4fa941fa14b84f39,0x4f190a64f30391c9,0xe9070f9070f9047,0x90c84f29075d974f,0x203af2f04a3a4f05,0x1fd94f5969120323,0x5d5a4f4a4f165db6,0xf31975d5975d1207,0x74f6274f2b64f764,0x9674f19919964d15,0x1892091d96189200,0xfc74f85da74f0926,0x24c3fbf2f12d9d84,0x939207a4f14a6a4f,0x9692123232312d95,0xfa9165d8a4fe94f5,0x493985d5985d19a4,0x101614a10185d121,0xba4f21aa4f31014a,0x61641c64f3159391,0xe84f39e0d39b74f1,0xaaa239123921314,0xa57946a3794314aa,0xa70a70ada0f044b0,0xada0f040ca4f0a10,0x9794f90a10a70a76,0x4f404040da0f10a0,0x408bea4f48b40da,0xa74fa4ffa4fa40a4,0x7476a404fa0b4f4f,0xf0a04a0d04f9414,0x8a1b4fea08a08a66,0xa0400c8a579408a0,0xf18a0979402b4f8,0x190376737594a066,0x7673493193193193,0xda4f759297493b4f,0x9492959290492b4f,0x931931937594a592,0xb4f4b4f734931931,0x9592949295929495,0x93493193193194af,93492370]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 34 [0xf417032f00f5417,0x32110f5417032501,0x8d80325294168d80,0x54140d7032541fb6,0x59803254131d7032,0x54159ac8032548c1,0xa803254191598032,0x42a1598032541596,0x8032529415980325,0x59fb80350d254159,0x3254159998032541,0x59e9803258415980,0x326541598032541,0x1add7032541591a8,0x7032541b3d703254,0x6548c1803254122d,0x417032541cdd7032,0x2210f541703258d5,0x1a8032604d541803,0x54148d703204d541,0x4170328cd5417032,0x326541ac80329cd5,216159608176]
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1157 [0x419436436434344a,0x900974047093419,0x9449294594494094,0x9707590594494592,0x7070707349319311,0x9315914912970590,0x9593390108106101,0x9319119361319311,0x9010107107133931,0x5929149295913912,0x4f10514b15914939,0x10a10a1760f1706b,0xa760f179760f1312,0x15c1707b4f100a10,0xa391218a1f143914,0x7874a3916a41fa1f,0x7029795d8b4f7676,0x4f8ab4f9b4f74afb,0x8c9cb4f895d81abb,0x1a95d1aeb4fdb4f7,0x5dc91a0c4fc9fb4f,0x904709648644a9,0x2c4f1c4f860f1a74,0xf484844afc4ca009,0xf094098ca4c4f3c4,0x946c4fca5c4f860,0x1fca8c4f40947c4f,0x2f9521989c4f28a3,0x402432df2f20d247,0x40bc4f280ac4f202,0x82ef2f049b4f0202,0x625a2198cc4f2820,0x2823c4f46ab4f452,0xdec4f40ff2fdc4f,0xfc4f219242421a2f,0xb4f4120d4f402819,0x3824003f24c4f46b,0xf232cb4f45262319,0xa4baa42424323103,0x91aa7aa1d4f1aa5a,0xa1ea0f0941aa7aaf,0x43140aaa203f20da,0x4fa0f0a4db143db,0x3d4f10aa5ddbea0f,0x4f41db1dbea0f040,0x8404b31f0a40a4d,0x4040486d4f05d4f4,0x478d4f47427d4f40,0xd4f9d4f45924aa48,0x404fa420d414741a,0xea0bd4fea041a9db,0x960faa04a0dcd4f0,0x5ea0ceadd4f08a0,0x60f0941eadb4f0ea,0xa0d8a40ea303f09,0x2aeb8a48aed4f404,0x2af902a0f92a1923,0x292495c4f2ae92a7,0x3f20d0e4ffd4f2a0,0x9232302323192a40,0x4f4db41e4fa5ddb6,0xdb0db024923e4f2e,0xb059249202049020,0x40234e4f09b0fb9,0x523525902495e4f,0xc4f9b19b2eb4f09b,0x12059503f0292496,0xd96e4f5924912069,0x989fb4fd999d9623,0x7c4f09d989d9009d,0x3fd959d9229249d9,0x2323238e4f7e4f60,0xa5d9e4f594242323,0x4f0be4fae4fa90a9,0x6e4f59249ed4f44d,0xfc46459424494492,0xe4f48ce4f4848404,0xc4f41459ee4f40d,0x5943703f418c4f46,0x2927afe4f060ba24,0xa07a26060f4f0190,0x3686042421f4f40b,0x7632f4f67a294706,0x19094f4283f5803f,0x1946575747546764,0x4f199a319819027a,0x903f7197a291962f,0x19262f3f2383f9a2,0x927a219727a29a67,0x3fb91f4f6d93f4f1,0x40ab20b92483f5a0,0x4f095f4f4f4f6319,0x4f1959192964962f,0x95257b957b96993f,0xa194265b45b2192b,0x808308080808085,0x10810869136f4f39,0xdf95a831b5d10108,0x5d8f4f137f4f09b5,0xb5daf4f139f4f09b,0xf4f3f93690808303,0x3693b69349329367,0x1691d96f4f99662f,0x4f09993993691879,0xf4f09cf4fbf4f37f,0xc5d1c5d3c5d38939,0x4f1361ba531c5d13,0x6af4f51316913bdf,0x60ba0313b133914,0xff4f290b60fef4f,0xb60f0606005f019,0x4242105f40babc4f,0x9641414860b03ff9,0x19463205f67a294f,0x208190c03ff927a,0xf196205f19f91902,0x6c60f619c60f0c60,0x5f305f99105f6d9,0xf19296496205f094,0x9194121d03f99fe1,0x8194265b45b29969,0x3908083080808080,1762873439]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 37 [0x2dd417032530d417,0x80326541c0d80325,0x59c46032541c0d1a,0xd6032541b0d7032,0x32541a0d703254b,0x32541eb702541ea6,0x419183a032519170,0x3254191998032529,0x91e9803258419180,0x326541918032541,0x41911a7036541917,0x17032541310f7035,0xd2584180325fcd4,0x70360d2541e98036,0x41410f703a3d2541,0x170325e7d4170325,0x258416a80312d254,0x6a7032541e96a803,0x32541510f7036541,0xcd41703254f7d170,0x8032519aba70325a,0x19a998032529419a,0x803258419a803254,13509958377]
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1156 [0x9757850605f8058,0x4f80d09b24f54f3f,0x5f580d70565a8329,0xd5757905f805f370,0x53a05f0980d53780,0x3f757830380db05f,0x6705f3051936955f,0x6937575753493293,0x5f36505f3d9353b5,0x3893705f09d05fc0,0xb95b9342da05f09,0x3695798790e05f69,0xd342d57b95779399,0x5f5342d5342d542,0x43b5ba530169536f,0x5353b05f56543569,0xa015fba353b56913,0x1a7a1a215f6115f4,0xf67a1a415f19315f,0x60ba7a191a619515,0xba615f019041d5a2,0x4f019041da44f060,0xba242715f40badc,0xa815f19041db32f6,0xa15f41d060915fb,0x41d619b15f41d019,0x97d5d5a567ba0787,0x4f56f3f7bac15f51,0xaec4f19494fd5db4,0x15fd5de15fd15f7b,0x7a297a1ad5d5195f,0x13fba297a6297a29,0x4f1a67f3f683f1a0,0x25f6025fba1a1959,0x6425f325f19225f1,0x9019719891981902,0x2113f197a2919631,0x525f19268f3f783f,0x2725f1927a2625f6,98825789368275578,0xf3f9f3f883f2213f,0x925f193192c24f6a,0x9170f19170fa25f6,0x25f19170f2891961,0x9915f51115f5aa5b,0x47914509313f5250,0x552d575f9576f916,0xa525f50a5025f52d,0x50952d925f552d65,0xc25f54552d50952,0x2562d565a56355a5,0x5051215f5ead25f5,0xf50547914509413f,0xa5125f62d562dd15,0x9a25f562d625f58,0x90315f192a1962d5,0x25f2b224db9a15f1,0xb92983f5513fb92e,0xf25f192d24f5bf3f,0x2d3719f90197035f,0xf195919225f29197,0xd19e9195a135f725,0x72d09b9509b91972,0xf5251972d51972d5,0x95a5190335f50235,0x415f59b195570f51,0x5052530d613f5051,0x9325f295570fe15f,0x6d91952519570f51,0x25b9b15f715f515f,0xf699626435f09209,0x9425f296ac359f15,0x1965a09825f19591,0x96535f0950919ac,0x19ac619ac4ac19ac,0xf2f4d09a83f2713f,0x9ac195919735f635,0xf935f0919ac835f1,0x35f6ac6ac19aca35,0xe0f625813f1965ab,0x819ee0f19ee0f19e,0x9890808308080890,0x670f1c83f7018786,0x5f137670f895a831,0x16913670f89789c3,0x92a30d83fa13f169,0xfd35f3737e93e936,0x1690371693b69e35,0x51349329e91313b,0x195131413bf35f13,0xe83f8b13f3491291,0x3738938369830389,0xf0f30f0f8930f0f0,0x45f2906b0890ba0,0xba08916145f0190,0xa1093f70187ba289,0x89ba0d4f191770f7,0x9789245f1197770f,0x89193fd13f2770f8,0x198919894f281902,0x89345f19870f0197,0x192a19870f19870f,0x90197545f445f190,0x212119291949e971,0x2e9cf3f293fe13f1,0x6a12125b2e92e919,0x1019645f119e9121,0x45f1915931291495,0x319125119125b513,0x5f393f2f13f19e5d,0xf19945f845f05d74,0xdd45fc45fb45fa45,0x8608e5d6e5d19e5,0x7604876960808308,0x1f65a43994f4493f,0x6131f67e45f63713,0x303735a345123f83,0xf636343b5453636,0xf5345223f3636397,0x5606350951363970,0x509509509a70f656,0x4b64b47914323f54,0x35a70f53509a70f5,0xf560cf45f545356,0x505095055f0935b7,0x4423f509509b70f6,0x32a3b70f50c54791,0x1937303736155f30,0xf255f6934db9382d,0xb9593f5523fb9355,0x382de936455f3695,0x82d582d09b9509b9,0xf569530565382d53,0x53535453b5653555,0x353569623f535353,53]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 35 [0x1610f703265419a8,0x70325413dd703254,0x2942a18032541bcd,0x8032542a19980325,0x42a1e980325842a1,0xf70326542a180325,0x2529418032541710,0x3a0350d254183a03,0x419983a032541fb8,0x325a5d4173a0325,0x34a54160324a5417,0xa2541603541c7d60,0x417032541810f70f,0x32ccd54170325b5d,0x9ba803252941ba80,0x2541910f70325419,0x4d1703254c5d1703,0x3252941098032541,0xfb80350d25410980,0x5410999803254109,0xe980325841098032,0x2654109803254109,55336636622851]
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1280 [0x6363196363636363,0x55f0940945b96363,0x4755f09509363696,0xa34363b43b434b95,0x6132927a855f360b,0x955f367303834030,0x73695df3f732957a,0x36303636357a5693,0x7a545345823f367a,0xf52e3d514aa53434,0x76316479a94f4923,0x231f50a54b5231f5,0x55f545231f52f5d5,0x58a5c70f5635350b,0xf4a23f514eac55f,0x8a59a5c70f54799d,0x244d6a19319c70f5,0x3f5b23f6a2d55f2b,0x931931925ef3f269,0x1931931931931931,0x2e55f2b5f5d6a193,0x249525356a525249,0x51931930f55f5253,0x5352c23f53195249,0xd23f631952535353,0x34065fab215d7925,0x6363636363636364,0x5165fab5f5d79193,0x9436494492324952,0x8598490808085a1,0xd79762f4b5939083,0x3f6a279265f525f3,0x1d795796a893f503,0xa925f4baa0a10a5,0xa70a70a51d0b64b,0x1d0b560b5365f0a1,0xa097951d10a76a5,0xa51d0a890a1465f,0xf68c670d551d565f,0xd19648b1a942665,0xf8b60b60b58b68b7,0x5f8b68b649626765,0x8b39965f8b48b686,0x51965ca65f62692d,0xffa6fa24251f60a6,0xa96c65f5c6fa6b65,0x460b65c64fa1a945,0x65ffa61fa76a46a5,0xdfa39e65ffa4fa6d,0xcf65f0ba0d0b510,0x75f8a0b8aa2d0a0b,0x62f175f0c0b8a0b0,0xaa2d79579133f0b8,0x9a8aa25f0cea8a18,0x8a0979a2d0b60b8a,0x8aa2d8a898a1275f,0x3f7078785a2d375f,0x84929f24f8004f99,0x29749475f7675a59,0x3f85929492973759,0x80575f8009a93f23,0x9298034f68104f09,0x5f0675f7095a5984,0x65f6465f09009777,0x94929275f09d65f7,0x9492959294929592,0x875fb93f333f8592,0x75f5a5984929975f,0x929d75fc75fb75fa,0x8895929492959294,0xa5984929c93f433f,0x3f533f8592949295,0x5a591a134f204fd9,0xe65f965f565fb25f,0x492959294929375f,0x6be75f060ba05929,0x492606059f75f290,0x70587ba5940ba032,0x929d44f5404ff93f,0x49085f767ba59294,0x5295374976559295,0x486045833f459549,0x9459449545067659,0x5aa5596496596492,0xa5080f576185f561,0x4933f5204d2f1f50,0x60a50a080f50a50a,0x80f515ea506285f5,0xa180f385f5458a51,0x8a58a4a33f3f1f58,0x80198080808088a5,0x4f0a3f7802819390,0x485f7675a234f250,0x1925b21971929749,0x4f091a3fc33f8028,0x37190192334f6260,0x919585f29196b19,0x91925b21925b2096,0x14b16aaa79aa6a17,0x97976a577974b19,0x4d795795c0d09795,0x33f6a279685f5251,0xc0d795796a2a3f5d,0xa60a4bfa0f79b94f,0x885f50a06d79c0d9,0x79c0d6ac0d9a569a,0x69a70d12b470dc0d,0x68c4280f1962670d,0x670d42b48c42985f,0x2a85f6280f69a69a,0xf626361926280f64,0xf63624fc1f64bb85,0x55c16a45cd85fc85,0x4f456a4fc1f4676a,0x46a5469a65c46ac9,0xa1929afc1f6a466a,0xa0ce85f9aa0d9a39,0xff85f9a39ab2d4b9,0x2bea79ea2b179095,0x2d0979509799a0c1,0xd795799ae33f8c5b,0x69a8a0ca0d798cb2,0x193193b2d79b2d9a,0x1931937319373193,0x195f2b254d6a3c2d,0xf23a3f2b2f33f6a2,0x6a193d94f434f704,0xd295f2b66a62b06d,0x3c2d2b6a2b6a9ac2,0x193c2d395f3c2d9a,0x69a193495f9a29a3,0x31939a3249595f9a,0xa194931953199a19,0x49529a3258c043f9,0x9319319319695f32,0xf3d2d19319361931,0xab225d794a3f2143,0x93e94f262792795f,0x895fab9aab06d791,0x95f3d2d796799a79,0x193d2d63d2d6d2d6,0xf69a6193995f6263,0x1953194363249a95,0x25345243f4493196,0x26496395f32495]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 37 [0xfc8032a10f529418,0x32541fc703252941,0xf8032b10f5294180,0x8a41703252941c10,0x10f0325294180325,0xd70325294100d8d,0x3265294180325410,0xd3d703252941da80,0x3e0d25417032541,0xb2541703254185d7,0x54170325417b7031,0x8032654199803279,0xd5841803254199da,0x70325841db803254,0x25c58418032541db,0x418032584180d803,0x258418980342d258,0x5841803254189703,0xd703258411a80326,0x325411d603254111,0xf541703254e10f60,0x32541020f7032f10,0x151d703244d54170,886052851036756]
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1469 [0x1717680f0517aa75,0xab95f1680f1f917,0x61d1f917851680f1,0x761d5170c95f50a1,0xdf9060603061d171,0x44fd12fd95f03061,0x685f265f561d395e,0x7161df95fe95f390,0x80f1717880f16575,0x351880f10a0a5f18,0x5761a5f10a1980f1,0xd63d980f1717980f,0xd4d70787c3db3d93,0xa5d0a65d3c09e909,0xf5d3c09e90976737,0x3c72c73cbb706d0a,0x2c17c80f513ce90a,0xc5172c13517c80f1,0x1018181012c17172,0x1017013176531356,0x15022f172cf91613,0xd4f0a12c7a3f343f,0x172c1885f0a52c53,0xf0a13a5f2a5f2c17,0xf1d90957912c14a5,0x98a3f443f109e95,0x94d4f79171d091aa,0x890954b795356130,0x990a59170967971d,0x5f2a5f095930971d,0x8917097b9f90913a,0x971d09179b971d09,0x9aa09171d10a098,0xaf910a5094b7951,0x981d09709f91097,0xf120957915a5f81d,0x81d9a3f543f12f95,0x979579535213090a,0x94a5f0a10a81d098,0x81d0a096a81d098,0xa5f290f80f890603,0xf80f0897a5f0306,0x89985f665f46d4f,0x8906222f0f80f89,0xb092d89a5f088a5f,0x5f63aa5f6f97d4f8,0x9f9a85f8b692d3ba,0x890603092d092d8,0x4089ca5f03029049,0x39489089b85fa65f,0x7997f42f422f6394,0xfa5f8ea5f0da5f89,0xffa2a4f10d80b5f0,0x67997ad4f9d4ffa4,0xa610d32b5f631b5f,0x789d85fc85fb65ff,0x89997fa710d99799,0xbc060603010d710d,0x4f522f3b5f03016d,0xf1c25fcd4f016df4,0x5ff65fb55f16df45,0xb5f4b5f390e85f38,0x43fc62f722f016d5,0x87b5f086b5f0f96,0xdd4f8a0e2d054fe9,0xab5f39b5f68b5ff9,0x55fe9d25f3bb5f6,0x85f075f8ac55fe2d,0x5fe97cb5ff9095ff,0xfeb5fe2d0e2dbbdb,0x9e2de90c5f8afb5,0x599960934b5f09d9,0x959309f2d0970999,0xf995791fb5feb5f0,0xd0989091ea091743,0x950c795ed4f791f2,0x1c5f099979f2d890,0x18a0989f2d099989,0xa09108abb098af2d,0x91b5090c795109e,0xf03d0903d092c5f7,0x935b5f0920913c5,0xc5f8a098a03d096,0x8a03d1843f1b5791,0xd8a091b61b795795,0x873a4f2a72a72a03,0x7069269232a19272,0x92a702a61f4c5f74,0x292ae95c5f2a027f,0xa61f202af92a492a,0x2a190307c5f6c5f2,0x50d8c5f0e90f907,0xc5f7fd4f070f90da,0xb50d255f12bac5f9,0x50d7050dbc5f7172,0x603050d12b1cc5f,0xf90da050ddc5f06,0x50d355f1e25f0e4f,0xc5f390195fdad55f,0xf787f62f350d1dae,0xa04f2a303ba3f9c5,0x6d135f3737734f69,0x26d0d5ffc5f71932,0x26d3e91d5f373737,0x97370192a19326d3,0x2f1936d2d5f19e91,0x4fca3fac5f72782,0x936d455f1971925b,0xd527536d3d5f7571,0x3f71475b22f11936,0x4f2b113d2ae901da,0xd3e919574fc5f71e,0x113dbbe97e972b13,0x9b913d4d5fe978b7,0xa5d5f0b913d018bf,0x2b19b906d5f2ab92,0xa1bbb7e9192b3b93,0x7252fc22f2bf92b8,0xe9b9ea3fbc5f4c5f,0xf72e4f2b4a4fbbb9,0xbbbb9e9b93d5f0d5,0xbb78a71b7bb7e972,0xbb8d5fe92b7d5fb9,0xad5f80989d5f009,0x6cd5f3093bd5f609,0xf9db5f8a1bbb71b7,0x72f352fd22f9e1f,0xe9097fa3f1b943f7,0xb73e4f8a5a4fbb09,0x8ae55fbb09e90971,0x1b8abb097e97295f,0xed5fe98add5f09bb,0x6c5f64db919319bb,0xb9d9b9ec5fcc5fd9,0xd5f0b90b3f99a43f,0xe9b92ab900e5f2af,0x3b93193195991db9,0xd319319319319319,0x989f9b97097b9391,0x9894d5fe909b999e,0x91ddd5f097d5fb9e,0x7b9f91e5f997b999,0x99939949b9992e5f,0x91de95991de991d2,0x953e5f3e90e92ae9,0xe97e9f9e94e5f19e,0x59e92949e97e9f90,0x14c91f147c5f1531,0x355929491b3fb43f,0x95f593535e919535,0x94929ed5f8d5fe93,0xe949e91314912912,0x5e5f060ba05a3049,0x9230596e5f29023d,0x5923d454f814f01,0xe5f3059395906912,0xae5f9e5f08e5f197,0x19319f959be5f23d,0x4a5923d59f9323d3,0xf9349319319319f9,0x1081053159294929,0x9536136559294918,0x914929f935351911,0x6062305914909592,0x20305929249ce5f0,0x7193195939590691,0xee5f8de5f009799,0x54f09a14fcb09809,0x1931937592949296,0x3493193193193193,0x9497097997997997,0x9490959294929592,0xffe5f0606030592,0x35f4e4f0fb0c90a9,0xc9f55fa90f555f12,0xf1c90f5f390495f,0xf98108105f22f1a9,0x55e4f0a133d1c43f,0x5f0a533d53561316,0x92c10a70933df959,0x5f10911f5f0933df,212271]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := decS stop_W 25 [0x1e91a80326541e98,0x326541d0d803254,0x541aa8037c265418,0x4d8032541aa70326,0x654e3d1803265416,0xd80310d265418032,0x54103d8032654191,0x18032658a4180326,0x26541f9803cc2654,0x101d8032541f9703,0x32541120f7032654,0x18dd703250dd4170,0x60325f2d41703254,0x32541e5d70bc2541,0x25bb16032520d160,3459626833667]
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 1101) (nx := stop_x_8) (decH stop_P_9 1121 [0x9991930f5f99d999,0x5f09998999709998,0x3f99531599946d1f,0x9b4f5f19b3f5f1d4,0x535356e4f5929491,0x9695f59353519119,0xd146d296f5f5f5f9,0x1712c10146d15946,0xf5f108f5f7f5f510,0xf5f1651591291499,0x9149135159141492,0x609af5f3094c0914,0x98cf5f099909bf5f,0x9df5f2909eca74f0,0xd9791fe3fee3f09a,0x90091ef5f09d9a91,0xff5f09791b9a9390,0x910979ec745f006f,0xec091a9b9ec106f0,0x652fd9ec1ca1ec39,0x6a4fd909d9ef5f09,0x2426928a92692692,0x6fa9206f0923d964,0x9094506f09406f30,0x6fd999706f606fd,0x93f5ffd5f2ad1f28,0xd9094ad1f20d94ca,0x949d929424ad1f46,0x61092424623d989d,0x199153f16ab313ab,0x1616131d9906f199,0xfd9189a97b614c09,0xd90091d9752f1032,0x97a4f39091a06f09,0x6fabe05f1ab7e4fa,0x5fe06fd06fc06fb0,0x6f09ab4c39845f63,0xe5f4c1016fa91f0,0xc17b14c394c7b1a9,0x7b04c5906060304,0xf8e4f854f132f089,0x655f945f1735f435,0xc390795f7b065f4c,0x9096093d94c17b14,0x6d7c4f090116f099,0x6f09644f544fd95,0x920928a92792792a,0xb956d316f216f096,0x242456d456d4f5f2,0x6f516f416f6d9624,0x2b06f0920925b961,0x2966b63716f09996,0x916f09825f19816f,0x2b952a16f0950919,0xf31940965b45b219,0xf5fa969a969a9472,0x3b16fa98c06fa98f,0x5f093916f09369d9,0xfd16fa9c16f79383,0x6f379a9f16f79e16,0x93643d6343d9902,0xd343d6343d193593,0x26f699126f6d9643,0x232f192964961932,0x6fa92006fa925a9,0x919619326f09194d,0xb525526fa95426f7,0x3194265b45b21925,0x19726f399626f3d9,0x8094b3f69b93653d,0x3326f09369e06f09,0x3d353d926f826f09,0xd7973d53d6353d65,0x3fb9a26f09d90973,0x206f09b95b3f9925,0x9e4f798a4f3cf06f,0x99979b9379679309,0xca45f426fc16f097,0xcdd5f09996b09793,0xf09993a5f2a5f093,0x979b93c097097b26,0x90a09793ce93c099,0x6fa915532f13c097,0x999c26f216fa9130,0xab5d16fa95a9a1dd,0x3996b45f935f826f,0x999b26f0999aba1d,0x7996ba98b1e5f990,0x18b1a1d699091a1d,0xa9a1d618b89a9a1d,0xd26fa9d9a9d9153f,0xa999096ab3a93ab6,0xa9fa6a96b09a9cb3,0xb999a9ab632fa989,0x6f016f406fa9106f,0xa16fb999b9a96b31,0x5f926f526fe16fab,0x7097b9ab6bc45fa3,0xb96b09a9e26f0999,0x6bfa5f5f99a92e5f,0xcba9facba96bcba9,0xb59707673707876b,0xf732fbe1f897fa76,0x4fcbd04f7572f852,0xf7ae4ffa9a4f6b95,0xa165f6b755fcb535,0x6b6f5f1c5f7895ff,0xf26f09d9096bcbfa,0xd1f5f09709996093,0x91fb5feb5f0979b1,0x91506f09353f9957,0x6f795be4f791b1d0,0x9979b1dd45f095f1,0x1d1b1d0999e26f09,0x8906230b1d18a1b,0x3289059036f2906b,0xf701875312890240,0x57613759294917b3,0x7895929149789353,0xdc0606230498913,0x3a54f0325929249,0x8719319593906912,0x54fe9e04f9b3f707,0x737673759294929b,0x7e97349319319319,0x32c5f759297497bb,0x3f1a319592949297,0x1a5a0ff04fab3f75,0x1931931931931959,0x3c5f5a0f5a5f3493,0x5929492959294929,0xca02904908906030,0x35f89ce4f0890fc4,0x39ca4890995fca4b,0x4fe0d89cb3f953f8,0x33e5fe0d895a83aa,0xfa53fbae0d897f5f,0xa0f896c3fdb3fb63,0xf89bade4f19ba4f6,0xf898f5f194e5f6a0,0x3f701875932f16a0,0x137ee4f0a166d1eb,0xd89a95f0a566d576,0x99f5f7892c10a766,26328]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 374 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[3,2,42,34,202,30,480,408,180,421,432,213,79,13,31,33],[28,7,20,29,1,21,195,4,11,14,15,16,19,22,23,25],[41,26,88,415,5,6,8,9,10,12,101,17,18,55,56,24],[126]]
def stop_d_10 : List (List Nat) := decS stop_W 40 [0x57a41703254152d7,0x1ab70325411c7032,0x4170325417703254,0x3254139703241d5,0x541d9703254170d7,0x3b70361d25417032,0x70325414b7032541,0xd032541703254149,0x159703254168d723,0x17032548c1703254,0x32541ac703204d54,0x41917032541c0d70,0xa70360d254170325,0x325419a70325416,0x325417032542a17,0x41097032541ba73a,0x4170325294170325,0x32541fb70350d25,0x3258417032541997,0x184d7d5d03254170,0x17032541e9703254,0x74d0325417032654,0x25411a7032541da7,3]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 374) (nx := stop_x_9) (decH stop_P_10 1724 [0xe95e1f504e1f5156,0xe929094536e1f525,0xe940947e1f529194,0x199e1fe941948e1f,0xbe1f6ae1f363e909,0xe1f1ee1fde1fce1f,0x32f1f01f1f0f1f3f,0x1f4f1f3823f1f3ba,0x8f1fba7f1f6f1f5f,0xbf1f8af1fba9f1f8,0xdf1f60cf1f6165ba,0xff1f626ef1fb96b9,0x29102f4002f29463,0x302f4202f62984b9,0xf8502fb948402fb9,0xf30702f3153b9602,0xf536902f323ca802,0x2f09c02fb02fa02,0xfcaf02f19e02fcad,0x112f541ca0919012,0xf412f64312f6212f,0x2f712f43612f5512,0xf89a12f912f04081,0xe12fd12f4c12fb12,0x13434022ff12f242,0x343122f489343434,0xf7422f4322f7222f,0x9822f722f622f522,0x22fb22fa22f922f8,0x789e22f474d22f7c,0x32f89032f474f22f,0x313432f332f232f1,0xf632f29532f6151,0x32f1832f29732f54,0xf142a32f1540f109,0xfd32fc32fb32f540,0x2f10151618914e32,0x13434042f121daf3,0x42f13434da343413,0x42f442f342f242f1,0xf842f742f642fda5,0x2fdab42fa42f1942,0x63f42fe42fd42fc4,0x3ea052f303893453,0x2947252f31152f32,0x29552fea452f352f,0xea4747ea4747652f,0xa52f952f852f752f,0x45c52f646b52f540,0xf393d52f4141712f,0x162f062f4f52fe52,0x43434362f262f242,0x2f4462f343439303,0xf862f0762f662f56,0x62fb62fa62f39962,0x2f39404e62fd62fc,0x2f0172f39072f4f6,0x9290930002f33927,0x92909fa60509290,0x72f01472f372f029,0xf872f772f672ffa5,0x4fa02a72f0fa0972,0xf9b72f0105060390,0x2f4ae1f34c72f020,0x93434f903040910,0x2f09f9e72f0d72f4,0x2f4182ff90082ff7,0x382f3135363f9028,0x82f30482f3230b39,0xb290782f682f295,0xf0a82f982f29882f,0x82fd82fc82f0bb82,0xb192f0092ff82fe,0x492f6392f292f542,0x4792f5692f592f64,0x62f892f4141d12f,0x9b92fa92f040992f,0xf434343d92fc92f4,0xf32349343252f122,0x1a2f0a2ff92f4e92,0xf24a2f493a2f2a2f,0x2f497a2f46a2f5a2,0xaa2f29a2f494248a,0x1981981981932349,0xfca2fba2f62581b8,0x2ffa2f21bea2fda2,0x2b2f21b1b2f210b,0x3b2f21252624921b,0x434198420a4b2f20,0x81981984192320a3,0xa20a6b2f45b2f80a,0xf307b2f313536320,0x2f2222f34931a8b2,0xcb2fbb2fab2f299b,0xb2feb2f292db2f1a,0x22c2f1a1c2f0c2ff,0xa5c2f24c2f1a3c2f,0x2f1322f76c2f5351,0xf2a582f09462f714,0x2f505659b2f19e92,0x97518c2f5252a7c,0x9199c2f2a11972a1,0x943ac2f1a02f62a0,0x2f161629842b2942,0x2b182cc2f12b10bc,0x2f5312bec2f8dc2f,0x2f5213b0d2f101fc,0x2f094422f1be1f1d,0xb1515ab2f1943b68,0x2f6363b09192d2f3,0xf6263a4d2f60653d,0xad72f562f29175d2,0xa1717616298f92f3,0xa7d2f86d2f3a1873,0xad2f9d2f8d2f5353,0x352f242f532f522f,0x2fe72f09762f662f,0x15bb2f190a2f9978,0x5cd2f995996bd2f5,0xfed2f59950dd2f52,0x91e2f990e2f09fd2,0x94e2f3e2f992e2f1,0xf622f29995e2f091,0x81a2f4b36e2f0342,0xe2f4b17e2f060629,0x82ae2f04b09e2f88,0xce2f01be2f5304b0,0x32f722fde2f5205b,0x5b862f0452f442f6,0x5b0505cb2f192a2f,0xb0f2f0fe2f19ee2f,0x952f2f611f2f6365,0x2f29822f3f2f626c,0x3a2fc92909962f54,0x5f2f4f2f6c906298,0xf2f87f2fc96f2f09,0xf535c90989f2fc98,0xf642f732f922faf2,0xf4a882f09a62f552,0xbf2f515db2f24a2,0xdf2f682564acf2f5,0x3f8ff2f4aef2f09,0x2f64a098103f4a0,0xfb62f742f29a22fb,0xed2f63203f25af72,0x3f503f403f303f62,0x3f25a1703f25a60,0x3f25aa03f20903f8,0x3f21c03f5325ab0,0xfce1f526be03f20d,0xf652f842f832fb22,0xf2f526b982f09c62,0xb26b013f09f03f24,0x213f61113f63626,0x2fc22f2956a313f6,0x5a2f6a082fd62f94,0x13f513f413f26298,0x913f8813f6a713f6,0xe1f6ab13f8a13f6a,0x2f7c02f202f4f1f7,0x7e13fd13f3c13f71,0xe62f7a42f1d22f73,0xfba2f6a2f59a82f0,0x3f6f13f57eb2f5b2,0xf2f0fd2f71767502,0xff03f303fdf2f595,0x223f123f75910413,0x59101423f323f272,0x9623f0523f591717,0xb3723f04095f1f45,0x605091fb2fca2f47,72428401117301115,0xf0307b042823f07b,0x207a05907506923,0x17302f6f1f09a23f,0x6b2fda2f7a2f7a07,0x97afc0f097170c2f,0x177a010613f503f0,0x1516b23f1317a017,0x7f1f4c23f1218a59,0xab82f041e22fd02f,0xe2f11c2fea2f48,0x3f603fef2f8a6f2f,0xd23f8a101713f01,0x2f8f1f8e1f8ae23f,0x3f23fd12f7e02f40,0x1f22f737133f033f,0x82f672ff62f7b42f,0x2c2f28a2f69c82f1,0x17675333f6233f57,0xf2fee2f8e2f1e2f7,0x23f7813f2ff2f697,0x633f533f070433f1,0x3f69121691717169,0x2f4198469833f273,0xf2cb0f7f0fd82f77,0x819b33f13a33f933,0xf1216158b10f819,0xf232b10f0c33f2b1,0x33f2026927526d33,0x72f7171981919ae,0x729ae82f282f872f,0x71789a8198198198,0xf33f13129a2129a1,0x4691aa043f101516,0x2f41032ff02f9f1f,0xf13c2f24aaf82f97,0xa8f2ffe2f9e2f2e2,0x3faa21913f2003fa,0xf1f9e1faa243f214,0x32f132f012f502fa,0x62f343f752fc42fb,0x3f643f543f3443f0,0xa2f79092f0172f74,0x2fdc2f9c2f4c2f29,0x6943f5843f6d2f2d,0x2f3e2f6b43f5a43f,0x3f799f2f0f2f04e,0x3f123fc43fa13f21,0xf053ff43fe43f1d4,0xf2733f79d23f0523,0x8097902079079143,0x2fd42fc32f232f09,0x8093153f2340f085,0x40f0605809809809,0x32340f0201253f23,0x9453f212526353f2,0x198190553fa92a97,0x952fe42fd32f332f,0x98192a9192f0272f,0x623f8a981981981,0x30a9202a92a9e23f,0x853f50753f6653f0,0x1f09790d9953f010,0x2fe32f432f602fbf,0x2f2aa2fd90a52ff4,0x5e2f7d2fec2f095c,0x33fd90b13f209d90,0xd920d9243f28]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 40 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[484,485,486,487,488,489,490,491,492]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [3298326]
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 40) (nx := stop_x_10) (decH stop_P_11 41 [0xe1fde1f876543210,0xf1f0f1f000ffe1fe,0xf1f4f1f3f1f2f1f1,0xf1f8f1f7f1f6f1f5,0xf1fcf1fbf1faf1f9,0x2f002fff1fef1fd,0x2f402f302f202f1,0x2f802f702f602f5,47294579449]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)
def T_raw : Nat := 2302762868802383008
def wit : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.and, [0,2]⟩, ⟨.and, [0,5]⟩, ⟨.not, [8]⟩, ⟨.and, [9,4]⟩, ⟨.or, [1,5]⟩, ⟨.and, [6,3]⟩, ⟨.or, [10,12]⟩, ⟨.and, [12,2]⟩, ⟨.and, [14,5]⟩, ⟨.and, [13,11]⟩, ⟨.or, [7,16]⟩, ⟨.not, [15]⟩, ⟨.and, [18,17]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 18) (p1 := 51) (p2 := 55) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127829__k14

theorem PEqualNP.Outside.V_meta_127829__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2302762868802383008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2302762868802383008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127829__k14.upper, PEqualNP.Outside.V_meta_127829__k14.lower⟩
