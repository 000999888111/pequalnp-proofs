import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127860__k14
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
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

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

def s3_T : Nat := 9923833204588448184
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (255,3,[0,2,1],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (4369,3,[2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (3840,3,[0,1],true) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(61680,3,[3,1,0],true),(255,3,[0,2,1],false),(4369,3,[2,3],false),(3840,3,[0,1],true)]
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
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5,7,8,11,15],[0,1,2,6,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,32,128,256,2048,32768]
def s3_QM : List Nat := [1,2,4,64,512,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0x3300330033003300,0xfc00fc00fc00fc00,0xf3f0f3f0f3f0f3f0,0xfafafafafafafafa,0x5500550055005500,0x3030303030303030,0xffccffccffccffcc]]
def s3_P_4 : List (List Nat) := []
def s3_d_4 : List (List Nat) := decS s3_W 2 [0x731055246105]
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_4 0 []) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 2 = s3_d_4.length := by decide +kernel
def s3_P_5 : List (List Nat) := [[0,2,4,1,5,3]]
def s3_d_5 : List (List Nat) := decS s3_W 8 [0x1052310095283105,0x421019424104243,0x310542310552931]
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 2) (nx := s3_x_4) (decH s3_P_5 37 [72340172838076673,0x1010101010103021,66880]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 8 = s3_d_5.length := by decide +kernel
def s3_P_6 : List (List Nat) := [[2,0,4,5,6,7,8,9,10,11]]
def s3_d_6 : List (List Nat) := decS s3_W 1 [143620]
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 8) (nx := s3_x_5) (decH s3_P_6 16 [0x9871061054310120,0]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 1072436025342693090
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (255,3,[2,0,1],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (34952,3,[2,3],false) := mkSlice (w := 3) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(3855,3,[3,0,1],false),(255,3,[2,0,1],false),(34952,3,[2,3],false)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,5,6,7,9,10,11],[0,2,3,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,32,64,128,512,1024,2048]
def s4_QM : List Nat := [1,4,8,16,256,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfff0fff0fff0fff0]]
def s4_P_4 : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := decS s4_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_4 1 [0]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 1 = s4_d_4.length := by decide +kernel
def s4_P_5 : List (List Nat) := [[1,0,3,2]]
def s4_d_5 : List (List Nat) := decS s4_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 1) (nx := s4_x_4) (decH s4_P_5 4 [12816]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 10995706271387654296
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (240,3,[0,1],true) := mkSlice (w := 4) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(240,3,[0,1],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,128]
def s5_QM : List Nat := [1,2,4,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_3 : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := decS s5_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_3 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 434041037028460038
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (15,3,[0,1],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(15,3,[0,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4]
def s6_QM : List Nat := [1,8,16,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_3 : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := decS s6_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_3 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 16922533817218558680
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (61680,4,[0,3,1],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (255,3,[1,2,0],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(13107,4,[0,3,2],false),(61680,4,[0,3,1],true),(255,3,[1,2,0],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(3,0,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,64,128,512,2048,8192,16384,32768]
def s7_QM : List Nat := [1,2,4,32,256,1024,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x3322332233223322,0xf050f050f050f050,0x5050505050505050,0xffaaffaaffaaffaa,0xaa00aa00aa00aa]]
def s7_P_3 : List (List Nat) := []
def s7_d_3 : List (List Nat) := decS s7_W 2 [90735456324]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_P_4 : List (List Nat) := [[2,3,4,5]]
def s7_d_4 : List (List Nat) := decS s7_W 3 [0x3208571320512064,1]
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decH s7_P_4 5 [197136]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := by decide +kernel
def s7_P_5 : List (List Nat) := [[0,2,4,1,5,6]]
def s7_d_5 : List (List Nat) := decS s7_W 1 [78340]
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decH s7_P_5 8 [273953296]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 786453085251308266
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64,128,512,2048]
def s8_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P_3 : List (List Nat) := []
def s8_d_3 : List (List Nat) := decS s8_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 49239034101165732
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3435973836,7,[4,3,2,0],true) := mkSlice (w := 2) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (252645135,6,[1,0,3,4],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (65535,6,[0,3,1,2],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (255,4,[0,2,1],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (3855,3,[3,1,0],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (983055,3,[4,1,0],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_7 : SliceProp true s9_R s9_T (1145324612,3,[4,2,3],true) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_8 : SliceProp true s9_R s9_T (33686018,3,[3,4],false) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(3435973836,7,[4,3,2,0],true),(252645135,6,[1,0,3,4],false),(65535,6,[0,3,1,2],false),(4042322160,4,[0,1,3,4],false),(255,4,[0,2,1],false),(3855,3,[3,1,0],false),(983055,3,[4,1,0],false),(1145324612,3,[4,2,3],true),(33686018,3,[3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_8
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[(1,0,3)]),(1,[]),(0,[(1,1,3)]),(2,[]),(0,[(3,0,3)]),(0,[(2,1,2)]),(0,[(3,1,3)]),(7,[]),(2,[(3,0,2)]),(0,[(0,1,3)]),(0,[(0,0,3)]),(0,[(1,1,2)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(1,2,3),(3,1,4)]),(2,[(2,0,3),(2,2,4)]),(2,[(2,0,3)]),(0,[(3,0,3),(1,1,3)]),(0,[(1,1,3),(1,1,2)]),(6,[]),(0,[(3,1,3),(1,2,4)]),(0,[(3,1,3),(1,0,4)]),(0,[(3,1,3),(1,0,3)]),(0,[(3,1,3),(3,1,2)]),(0,[(1,0,2)]),(5,[]),(0,[(3,1,3),(1,0,2)]),(0,[(3,0,3),(1,2,4)]),(0,[(3,0,3),(1,1,4)]),(0,[(3,0,3),(1,1,2)]),(0,[(3,0,3),(3,1,2)]),(0,[(3,0,3),(3,0,1)]),(0,[(1,1,2),(1,0,2)]),(1,[(1,2,3)]),(0,[(1,1,2),(3,0,4)]),(0,[(1,1,2),(1,0,4)]),(0,[(2,1,2),(2,3,4)]),(0,[(3,0,1),(1,0,2)]),(0,[(1,0,2),(3,1,4)]),(0,[(3,0,1),(2,3,4)]),(0,[(3,1,3),(1,1,2)]),(0,[(0,1,3),(1,2,4)]),(0,[(3,1,2)]),(0,[(0,1,3),(1,1,2)]),(0,[(1,1,3),(3,0,4)]),(0,[(0,0,3),(1,1,2)]),(0,[(3,0,1),(0,0,3)]),(0,[(1,1,2),(2,3,4)]),(0,[(1,1,2),(0,3,4)]),(8,[]),(0,[(3,0,1),(1,2,4)]),(0,[(1,1,2),(1,2,3),(3,1,5)]),(3,[]),(2,[(1,0,3),(3,1,4)]),(4,[]),(0,[(3,1,3),(1,0,2),(3,1,5)]),(4,[(3,0,2)]),(0,[(1,1,2),(3,0,3),(1,1,5)]),(0,[(1,1,2),(1,0,2),(3,1,5)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,5,7,9,10,11,13,14,15,17,18,19,21,23],[0,1,3,4,6,8,12,16,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,32,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,8388608]
def s9_QM : List Nat := [1,2,8,16,64,256,4096,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 60 60 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfff0fff0fff0fff0,0x4444444444444444,0xaaaa0000aaaa,0xff000000ff00,0xff00ffaaff00ffaa,0xaa00aa00aa00aa,0xfffff0f0fffff0f0,0xfff00000fff0,0xff00f000ff00f0,0xfafafafafafafafa,0xcccc4444cccc4444],[0xfa00fa00fa00fa,0xffaa0000ffaa,0xffff00aaffff00aa,0xfffffff0fffffff0,0xffffff00ffffff00,0xcc44cc44cc44cc44,0xa000a000a000a,0xf0f0fff0f0f0fff0,0xc4c4c4c4c4c4c4c4,0xf000f000f000f0,0xa0a0a0a0a0a0a0a,0xffff4444ffff4444,0xfaf0faf0faf0faf0,0xaaa0aaa0aaa0aaa0,0xfafa0000fafa,0xf0f0fafaf0f0fafa],[0xaaaaa0a0aaaaa0a0,0xffaaffaaffaaffaa,0xffffaaaaffffaaaa,0xff004400ff0044,0xaaaaaaa0aaaaaaa0,0xff00ff0aff00ff0a,0xff44ff44ff44ff44,0xffff000affff000a,0xa0a00000a0a,730144440490,0xffffaaa0ffffaaa0,0xfffafffafffafffa,0xfffa0000fffa,0x5550555055505550,0xaa00aa00aa00aa00,0xf000f000f000f00],[0xf0faf0faf0faf0fa,0xff440000ff44,0xfbf0fbf0fbf0fbf0,0xfff4fff4fff4fff4,0xbbb0bbb0bbb0bbb0,0xffff00faffff00fa,0xfa000000fa,0xff00fffaff00fffa,0xfafa00fafafa00fa,0xf0fa0000f0fa,0xf000fa00f000fa,0x444c444c444c444c,0xccc4ccc4ccc4ccc4,0xffff5550ffff5550,0xaaaa000aaaaa000a,0xffaaffa0ffaaffa0],[0xbb00bb00bb00bb00,0x44cc44cc44cc44cc,0xf5f0f5f0f5f0f5f0,0xff00aa00ff00aa,0xa0aaa0aaa0aaa0aa,0xaaaa00aaaaaa00aa,0x5500550055005500]]
def s9_P_4 : List (List Nat) := []
def s9_d_4 : List (List Nat) := decS s9_W 11 [0x9525090652506aa5,0x9795251ba6525064,0x30895ca430852304,0x9690599430495509,0x3039509430395250,1289]
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_4 0 []) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 11 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[50,55,53,57,12,62,8,41,61,66,68,26,60,63,54,64],[65,67,58,69,70,44,46,47,48,49,51,52,45,56,20,59]]
def s9_d_5_0 : List (List Nat) := decS s9_W 60 [0x214068b625da1066,0x62a251066219b065,0x521406aa62a14068,0x9699214066213a06,0x7620914066251061,0x1066140687625106,0x6396a92140662925,0xb0662ab510662140,0x6d9625104a66251b,0x6396a92510662510,0x6496291406862510,0x906521e940662140,0x307952513079621e,0x930396251305a625,0x3086292130796215,0x9621593049629159,0x6cb214306213079d,0x62eb1430621430db,0x521fb4306143085a,0x6b9214f906251f90,0x6ea214306214f908,0x514308fa62ca1430,0x6091430896513089,0x9214c9061430890b,0x51c905251c901969,0x9914306214300c62,0x4690624304919629,0x876251690762091,0x301c625169051469,0x9307616a43086214,592]
set_option maxHeartbeats 0 in
theorem s9_l_5_0 : LevelN true s9_T 5 s9_d_5_0 := levelStep_fast (nl := 11) (nx := s9_x_4) (decH s9_P_5 79 [0x8d9087c939039307,0xaf90306350e903,0x101202a0401a5549,0x2020606690106959,0x703a109010979790,0x6031940194a89890,386976536864]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_1 : List (List Nat) := decS s9_W 21 [0x2509430609430876,0x6143039762509305,0x61b2143065130397,0xc52530495251307a,0x3961b25130625102,0xb5251303b622b130,0x13062513c0551303,0x4b64c251306ea25,0x5c625130ba6a9213,0xa8626c1430625130,82695]
set_option maxHeartbeats 0 in
theorem s9_l_5_1 : LevelN true s9_T 5 s9_d_5_1 := levelStep_fast (nl := 11) (nx := s9_x_4) (decH s9_P_5 32 [0x9a90b90910899a90,0x291010256a29104b,1275878216196]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5 : List (List Nat) := (s9_d_5_0 ++ s9_d_5_1)
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := (LevelN_append s9_l_5_0 s9_l_5_1)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 81 = s9_d_5.length := by decide +kernel
def s9_P_6 : List (List Nat) := [[50,55,53,8,20,57,12,26,41,51,35,9,73,103,22,39],[36,68,70,71,72,81,85,86,1,90,94,29,127,60,63,64],[7,66,67,69,74,77,78,79,80,82,13,83,84,87,88,89],[91,96,98,99,100,42,104,105,107,108,109,21,111,24,112,113],[114,115,116,118,119,120,121,122,123,30,124,32,126,49,130,48],[136,37,140,38,40,61,62,65,10,11,75,76,15,92,93,54],[95,97,16,101,102,17,18,19,106,110,23,27,28,117,31,125],[33,34,128,129,131,132,133,134,135,137,138,139]]
def s9_d_6_0 : List (List Nat) := decS s9_W 51 [0x2147c0662da14066,0x21405b662a214066,0x6214067621406196,0x60a5251065251406,0x14066214066b6210,0x40686b9214066292,0x1593062515930621,0x305a621430796292,0x87b921594307214,0xd96214f905215943,0x1a621430fa621430,0x7b9214301a725130,0x621408c5214301a8,0x76213a305213a430,0x96258a130628a143,0x1961430895214308,0x197214c905214c90,0x7217b4306217b430,0x9214306992143019,0x2143196214300b69,0x430197214319769a,0xa19625130196251,0x529214301972130,0xac69a251306219c3,0x9052146907621430,587844396982598]
set_option maxHeartbeats 0 in
theorem s9_l_6_0 : LevelN true s9_T 6 s9_d_6_0 := levelStep_fast (nl := 81) (nx := s9_x_5) (decH s9_P_6 455 [0x3030c0d354a0308,0x56a2905a30305d0d,0x35058a037a30e0d3,0x89303859a303f0d,0x9990305aa30301d3,0x6ba395050b950a92,0x9055a21d11d054a0,0x60faea59905daca8,0xc9295b9050565050,0x953030301b00b395,0x9503b2b530303503,0x9d921020c9a956a0,0x16b0205b24b0121e,0xd031d07b20af9012,0xd6be9d901a51d141,0x8bf94b01a71d1061,0xb10a81d0101a2102,0x2063bbab91d9b08,0x1b1d20630201a1d3,0x2029b06049c1d020,0x1301ab1b02020121,0xcb1010491bb09020,0x1010d1d1cb14238a,0x4101014010e1d010,0xb10101010db10102,0x7a5fb3063db0f1de,0x2c0302c51c00c303,0x13fb5902d2102020,0x3c159139a591359,0x1313130203631202,0x130138313101012d,0xc0c8104802061013,0x1010140189814201,0x91010104c010104c,0x105c122d723c7206,0x6310101012041010,0xc08c297c03056c30,50539865]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_1 : List (List Nat) := decS s9_W 24 [0x9143077216a4306,0x5143077209143062,0x21300a7625130762,0x6214304a61430876,0x6a92143062925130,0x6251304a62143039,0x625130d9622b5130,0x6a9251306251304b,0x621430bc62513039,0x629143086214307a,0x621430cc62143049,9545067976889392]
set_option maxHeartbeats 0 in
theorem s9_l_6_1 : LevelN true s9_T 6 s9_d_6_1 := levelStep_fast (nl := 81) (nx := s9_x_5) (decH s9_P_6 296 [0xaacf9042d2102020,0xaa2a0ccbc13136c2,0xb132020ec1dc2a13,0xdfc1042dc420610e,0xd0424ecbc19c7c00,0x2d1010d101019900,0x20d1010101010105,0x20d10101cc49ac8c,0x430162d4140631a9,0x210620230d0b972d,0x2382d2397901213a,0xba19211930421790,0x440d21419fc145b,0x404ca40d1a2d492d,0xb2d2150d2e9d9020,0xe2d2d2d0260d4c2d,0x1f2d40202da60d1,0x3d70d2ea7970d404,0x3d04213a21217900,0xd1450dfa1914061,0x1080d1080d141941,0x730d30123d713063,0x90d40ac9a0d0490d,0x10721693071a0d49,0x3a12695c177b0b69,0xb0913b0d14203b0d,0x4243b09109424242,4241]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6 : List (List Nat) := (s9_d_6_0 ++ s9_d_6_1)
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := (LevelN_append s9_l_6_0 s9_l_6_1)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 75 = s9_d_6.length := by decide +kernel
def s9_P_7 : List (List Nat) := [[55,50,2,12,8,7,4,53,9,80,81,10,98,5,20,120],[6,14,63,64,65,66,67,68,69,70,71,72,73,74,77,78],[82,83,84,88,89,99,100,101,102,103,104,106,114,115,116,117],[119,43,25,26,130,13,60,61,62,75,76,1,79,17,85,86],[87,3,90,91,92,93,94,95,96,97,105,107,108,109,110,111],[112,113,118,121,122,123,124,125,126,127,128,129,131,34,132,133],[134]]
def s9_d_7 : List (List Nat) := decS s9_W 16 [0xa621594306214065,0x6214305b6214301,0xc62143019628a143,0x769a21430621430d,0x1305251430621430,0x14306b621300a525,0x9214306292143062,558041195]
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 75) (nx := s9_x_6) (decH s9_P_7 301 [0x18a99918fbebdb13,0xa1a80af9e9d9c9b9,0x2c1c100c104a3a12,0x91009103c1316a5a,0xc1029509a8a4c7a1,0x29019929027c6c05,0x601015baaa1018c0,0xecdc1ccbc50ac9c1,0x95039400dfc01094,0xea151da4ca10101a,0x10210d1011b00bfa,0x620d102b10ca1010,0xd50d140d30d4901,0x39480d70d011946,75897819056805009,0xc936b605b4b3b149,0x7190d59ea107a3a2,74223641401819401,0xaba0d930a0d59697,0xb2be0dd0dc0db0df,0x98b23201df0d0234,0x1d0108b5b100b10e,0x207901f979030791,0xdab61b104a20a9b0,0xbb67b29b1197121,0x1d1acb131dab0697,0x1690cb390108a5a4,0x271d61d08951d010,0x896b09a6a592a890,2992]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
theorem s9_n_7 : 16 = s9_d_7.length := by decide +kernel
def s9_P_8 : List (List Nat) := [[0,2,4,60,61,62,63,64,65,66,67,68,69,70,71,72],[73,74,75]]
def s9_d_8 : List (List Nat) := decS s9_W 1 [2179845]
set_option maxHeartbeats 0 in
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 16) (nx := s9_x_7) (decH s9_P_8 22 [0x291920987654130,0x9989279695949391]) s9_cfg s9_l_7 s9_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T : Nat := 7523377975159973992
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (170,3,[1,2],false) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (204,3,[0,2],false) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (240,3,[0,1],false) := mkSlice (w := 4) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(170,3,[1,2],false),(204,3,[0,2],false),(240,3,[0,1],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,64]
def s10_QM : List Nat := [1,2,4,16,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0,0x8080808080808080,0x7070707070707070,0x4c4c4c4c4c4c4c4c,0x2a2a2a2a2a2a2a2a]]
def s10_P_2 : List (List Nat) := [[0,1]]
def s10_d_2 : List (List Nat) := decS s10_W 1 [21555]
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_2 2 [16]) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := by decide +kernel
def s10_P_3 : List (List Nat) := [[3,0,1,2]]
def s10_d_3 : List (List Nat) := decS s10_W 7 [0x4214342107421064,0x9415044210842503,8448]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 1) (nx := s10_x_2) (decH s10_P_3 9 [839061537]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 7 = s10_d_3.length := by decide +kernel
def s10_P_4 : List (List Nat) := [[1,0,2,3,5,6,8,4,7,9]]
def s10_d_4 : List (List Nat) := decS s10_W 3 [0x215042104421034]
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 7) (nx := s10_x_3) (decH s10_P_4 30 [0x4280310542071320,4527810511312417]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[1,2,0,3,4,5]]
def s10_d_5 : List (List Nat) := decS s10_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decH s10_P_5 9 [621953283]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 2936391762828077248
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (43690,6,[1,2,3],false) := mkSlice (w := 1) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(43690,6,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[6,7,11,13],[0,1,2,3,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [64,128,2048,8192]
def s11_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P_6 : List (List Nat) := [[0]]
def s11_d_6 : List (List Nat) := decS s11_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_6 1 [0]) s11_cfg (LevelN_nil true s11_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 4388824805024480488
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (21845,6,[1,2,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
def s12_Z : List SliceD := [(21845,6,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,5,6,7,10,11,12,13],[0,1,2,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,64,128,1024,2048,4096,8192]
def s12_QM : List Nat := [1,2,4,16,256,512,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s12_P_6 : List (List Nat) := [[0]]
def s12_d_6 : List (List Nat) := decS s12_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_6 1 [0]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 16782920098433788136
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,64,128]
def s13_QM : List Nat := [1,2,4,16]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s13_P_3 : List (List Nat) := []
def s13_d_3 : List (List Nat) := decS s13_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 16783483056977275114
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(65280,4,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,11,13,14,15],[0,2,4,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,2048,8192,16384,32768]
def s14_QM : List Nat := [1,4,16,256,512,1024,4096]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P_4 : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := decS s14_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_4 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 9475718203972813696
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(43690,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [128,256,512,32768]
def s15_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P_4 : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := decS s15_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_4 1 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 3182967604875373612
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (170,3,[1,2],false) := mkSlice (w := 1) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(170,3,[1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32]
def s16_QM : List Nat := [1,2,16,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s16_P_3 : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := decS s16_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_3 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 1079191527864536826
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s17_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P_4 : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := decS s17_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_4 1 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 3092331279373970154
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(52428,3,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s18_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_3 : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := decS s18_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_3 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12163282290579646668
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s19_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P_3 : List (List Nat) := []
def s19_d_3 : List (List Nat) := decS s19_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_3 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 1072695235209001634
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3435973836,7,[0,2,3,4],false) := mkSlice (w := 2) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (65535,5,[0,2,3,1],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (2863311530,5,[4,2,3,1],true) := mkSlice (w := 1) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (16711935,4,[2,0,4,1],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (252641280,3,[3,0,1],false) := mkSlice (w := 16) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(1431655765,7,[1,2,3,4],false),(3435973836,7,[0,2,3,4],false),(4294901760,6,[0,1,2,3],false),(65535,5,[0,2,3,1],false),(2863311530,5,[4,2,3,1],true),(4278255360,5,[0,1,2,4],false),(4042322160,5,[0,1,3,4],false),(858993459,4,[0,2,3,4],false),(16711935,4,[2,0,4,1],false),(252641280,3,[3,0,1],false)]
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(5,[]),(6,[]),(0,[(1,1,2)]),(1,[(1,1,2)]),(2,[]),(0,[(2,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)]),(1,[(3,1,2)]),(0,[(0,1,3)]),(1,[(0,1,3)]),(0,[(3,1,3)]),(1,[(3,1,3)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(0,[(3,2,3)]),(1,[(3,2,3)]),(1,[(0,1,2),(1,0,4)]),(0,[(0,1,2)]),(4,[]),(8,[]),(1,[(0,1,2)]),(0,[(0,1,2),(2,0,4)]),(7,[]),(1,[(0,1,2),(1,1,2)]),(1,[(1,1,2),(0,3,4)]),(3,[]),(0,[(0,1,3),(2,2,4)]),(1,[(0,1,3),(2,2,4)]),(1,[(3,1,3),(2,2,4)]),(1,[(3,2,3),(2,1,4)]),(1,[(0,1,2),(1,0,4),(1,1,2)]),(0,[(0,1,2),(1,1,2)]),(5,[(1,0,2)]),(9,[]),(7,[(0,1,2)]),(5,[(2,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,5,7,9,11,12,13,14,15,17,21,22,23,25,26,27],[0,2,3,4,6,8,10,16,18,19,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,32,128,512,2048,4096,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728]
def s20_QM : List Nat := [1,4,8,16,64,256,1024,65536,262144,524288,1048576,16777216,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 39 39 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf000f000f000f000,0xccc0ccc0ccc0ccc,0xfaaafaaafaaafaaa,0xfff0fff0fff0fff0,0xf3330000f3330000,0xff00ff00ff00ff0,0xccc00cc0ccc00cc,0xccc0c0c0ccc0c0c,0xfff00000fff00000,0xf00ff000f00ff00,0xf000ff00f000ff00],[0xf0f0f000f0f0f0,0xf000f0f0f000f0f0,0xf000f000f000f0,0xf000f000f000f00,0xf0f00000f0f00000,0xf0f00000f0f0000,0xff000000ff000000,0xff000000ff0000]]
def s20_P_5 : List (List Nat) := [[36,35,37,38,33,34,26,2]]
def s20_d_5 : List (List Nat) := decS s20_W 7 [0x5365087545027165,0x5431950209136608,9345389309405520]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_5 16 [0x3072302610105040]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 7 = s20_d_5.length := by decide +kernel
def s20_P_6 : List (List Nat) := [[36,22,2,23,28,21,20,24,19,3,39,40,35,41,25,38],[27,29,30,31,32,42,34,26,43,44,45]]
def s20_d_6 : List (List Nat) := decS s20_W 10 [0x3660271450271546,0x854350213650215,0x6021435964921435,0x6021437960216943,2197827]
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 7) (nx := s20_x_5) (decH s20_P_6 111 [0x9058291016081908,0x703130339015013,0x5931307491010719,0x29d9690101697c90,0x942097920f9249e9,0x9489402099892097,0x9a90a1a90650409,0x5010401205930650,0x4202b91a0b906]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 10 = s20_d_6.length := by decide +kernel
def s20_P_7 : List (List Nat) := [[2,3,28,36,6,22,23,43,7,8,9,10,13,14,17,18],[20,39,40,41,42,4,5,44,11,12,45,46,15,16,47,48]]
def s20_d_7 : List (List Nat) := decS s20_W 8 [0x9608214360215436,0x3602143a96021439,0x3602143c96021b94,585208990718228]
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 10) (nx := s20_x_6) (decH s20_P_7 116 [0x32310b9a96998979,0x9c90353170123434,0x98040e9201701d,0x9190301009820406,0x510129192141612,0x13131a20240af905,0x149392a201493942,0x425055a2124a3a2,0x695926a01069592,66]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 8 = s20_d_7.length := by decide +kernel
def s20_P_8 : List (List Nat) := [[0,1,39,40,41,42,43,6,44,45,46]]
def s20_d_8 : List (List Nat) := decS s20_W 1 [136245]
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 8) (nx := s20_x_7) (decH s20_P_8 11 [440459471368720]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 16918030148870662856
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s21_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P_3 : List (List Nat) := []
def s21_d_3 : List (List Nat) := decS s21_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_3 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12172289627275438316
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P_3 : List (List Nat) := []
def s22_d_3 : List (List Nat) := decS s22_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_3 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 9404222468949967490
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (170,3,[1,2],true) := mkSlice (w := 1) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(170,3,[1,2],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,128]
def s23_QM : List Nat := [1,4,8,16,32,64]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 2 6 64 65 4095 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s23_P_3 : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := decS s23_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_3 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 1880844493789993498
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (51,3,[0,2],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(51,3,[0,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16]
def s24_QM : List Nat := [1,4,32,64,128]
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

def s25_T : Nat := 16918028095876294890
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (16711935,4,[1,0,2,4],false) := mkSlice (w := 0) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (168430090,4,[3,4,1],true) := mkSlice (w := 1) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (572662306,4,[4,2,3],true) := mkSlice (w := 1) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(4294901760,4,[0,1,2,3],false),(16711935,4,[1,0,2,4],false),(50529027,4,[0,3,4],false),(168430090,4,[3,4,1],true),(65280,4,[0,1,2],false),(572662306,4,[4,2,3],true)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(3,[]),(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,6,7,11,13,14,15,19,22,23,25,27,29,30,31],[0,2,4,8,9,10,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,64,128,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s25_QM : List Nat := [1,4,16,256,512,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 6 6 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff00ff00ff00ff00,0xaa00aa00aa00aa00,0xaaaa0000aaaa,0x3300330033003300,0xffffccccffffcccc,0xffffaa00ffffaa00,0xff005500ff005500,0xffff3300ffff3300,0xff00cc00ff00cc00,0xaa00aa00aa00aa,0xaaaa0000aaaa0000,0xffccffccffccffcc],[0x3333000033330000,0xf000f000f000f00,0xfffff0f0fffff0f0]]
def s25_P_5 : List (List Nat) := []
def s25_d_5 : List (List Nat) := decS s25_W 4 [0x4192106609321056,0x8439210629321076]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s25_P_5 0 []) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 4 = s25_d_5.length := by decide +kernel
def s25_P_6 : List (List Nat) := [[0,1,5,2,4,3,6,7,8,9]]
def s25_d_6 : List (List Nat) := decS s25_W 14 [0x4953210553421056,0x2106642105953210,0x6369210542106534,0x2106321075342107,0x4210795842105834,0x9934210634210896]
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 4) (nx := s25_x_5) (decH s25_P_6 86 [0x1031064310310310,0x1031010310101010,72621652112928851,72621785375441154,0x402301020105092,33697827]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 14 = s25_d_6.length := by decide +kernel
def s25_P_7 : List (List Nat) := [[0,1,5,2,6,7,8,9,10,11,12,13,14,15,16,17],[18,19]]
def s25_d_7 : List (List Nat) := decS s25_W 1 [3416325]
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 14) (nx := s25_x_6) (decH s25_P_7 28 [0x9020981701605431,0x9026901594939291,10391]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 9260403040878563200
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(2863311530,7,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[7,8,9,10,11,15,16,17,23,31],[0,1,2,3,4,5,6,12,13,14,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [128,256,512,1024,2048,32768,65536,131072,8388608,2147483648]
def s26_QM : List Nat := [1,2,4,8,16,32,64,4096,8192,16384,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s26_P_7 : List (List Nat) := [[0]]
def s26_d_7 : List (List Nat) := decS s26_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 0) (nx := []) (decH s26_P_7 1 [0]) s26_cfg (LevelN_nil true s26_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 3080509149960743616
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s27_B s16_B s16_L (by decide +kernel)
def s27_Z : List SliceD := [(52428,4,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [64,128,512,2048,8192]
def s27_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P_4 : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := decS s27_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s27_P_4 1 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 7668058320836127338
def s28_R : List Nat := [0,1,2]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (204,3,[0,2],false) := mkSlice (w := 2) s28_B s2_B s2_L (by decide +kernel)
def s28_Z : List SliceD := [(204,3,[0,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,32,64]
def s28_QM : List Nat := [1,4,16,128]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 15 4 4 16 4369 65535 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s28_P_3 : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := decS s28_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s28_P_3 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 4534631067787607790
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s29_QM : List Nat := [1,16,256,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s29_P_4 : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := decS s29_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s29_P_4 1 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 4485090715960753726
def s30_R : List Nat := [0,1,2]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (85,3,[1,2],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(85,3,[1,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,16,32]
def s30_QM : List Nat := [1,64,128]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 7 5 3 8 4681 32767 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s30_P_3 : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := decS s30_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s30_P_3 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 786714622989891784
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s31_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (2863311530,5,[1,4,2,3],false) := mkSlice (w := 1) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (65535,4,[1,2,3,0],false) := mkSlice (w := 0) s31_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) s31_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (572662306,4,[4,2,3],false) := mkSlice (w := 1) s31_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (2694881440,4,[1,3,4],false) := mkSlice (w := 5) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s31_B s0_B s0_L (by decide +kernel)
def s31_Z : List SliceD := [(858993459,5,[0,2,3,4],false),(2863311530,5,[1,4,2,3],false),(4294901760,4,[0,1,2,3],false),(65535,4,[1,2,3,0],false),(16711935,4,[0,1,2,4],false),(572662306,4,[4,2,3],false),(855651072,4,[0,2,4],false),(2694881440,4,[1,3,4],false),(808464432,4,[0,3,4],false),(2852170240,4,[1,2,4],false),(1347440720,3,[1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(9,[]),(7,[]),(3,[]),(8,[]),(6,[]),(2,[]),(9,[(1,0,2)]),(6,[(0,0,2)]),(4,[]),(10,[]),(0,[(0,1,2),(2,0,4)]),(1,[(0,2,3),(1,0,4)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,6,7,11,12,13,14,15,17,19,21,22,23,25,27],[0,1,2,4,5,8,9,10,16,18,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,64,128,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728]
def s31_QM : List Nat := [1,2,4,16,32,256,512,1024,65536,262144,1048576,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 13 13 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf000f000f000f000,0xfcccfcccfcccfccc,0xfff00000fff0000,0xaaa0aaa0aaa0aaa,0xf0c0f0c0f0c0f0c0,0xeeeecccceeeecccc,0xaaaa8888aaaa8888,0xfffff000fffff000,0xaaaa0a0aaaaa0a0a,0xffccccccffcccccc,0xf0f0f000f0f0f0],[0xf0f000f0f0f000f0,0xaaaa0000aaaa0000,0xaaaa0000aaaa,0xffffccccffffcccc,0x3333000033330000,0xf000f000f000f0,0xf0f00000f0f00000,0xf0f00000f0f0,0xff000000ff000000,0xff000000ff00]]
def s31_P_4 : List (List Nat) := [[12,5]]
def s31_d_4 : List (List Nat) := decS s31_W 2 [0x609525061275]
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s31_P_4 2 [16]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 2 = s31_d_4.length := by decide +kernel
def s31_P_5 : List (List Nat) := [[9,10,5,2,7,4,13,0,8,11,1,12,14]]
def s31_d_5 : List (List Nat) := decS s31_W 12 [0x8504132950411925,95566270961091603,0x7639015326061525,0x4125041349501532,0x7932604132696059,65]
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 2) (nx := s31_x_4) (decH s31_P_5 33 [86136984334057841,0x3623960229501909,12320]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 12 = s31_d_5.length := by decide +kernel
def s31_P_6 : List (List Nat) := [[5,9,2,6,4,1,10,0,3,13,14,15,16,17,18,19],[20,21,22,23,24]]
def s31_d_6 : List (List Nat) := decS s31_W 11 [0x413299604132896,0x4132b96a9041326,0xc950153250415326,0x2e96041d93260132,0x20a604f913260413,1043]
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 12) (nx := s31_x_5) (decH s31_P_6 108 [0x2656765627560976,0x3043704804719375,0x831039102291204,0x7969105944920101,0x2323210134245202,0x9105234210123489,0x9210510101a92109,16844059]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 11 = s31_d_6.length := by decide +kernel
def s31_P_7 : List (List Nat) := [[2,5,0,1,13,14,4,15,16,17,18,19,20,21,22,23]]
def s31_d_7 : List (List Nat) := decS s31_W 1 [267045]
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 11) (nx := s31_x_6) (decH s31_P_7 18 [0x291909871654302,28208351545]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 790393795055717112
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s32_B s30_B s30_L (by decide +kernel)
def s32_Z : List SliceD := [(43690,4,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,16,32,64,128,512,2048]
def s32_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s32_P_4 : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := decS s32_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s32_P_4 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 49257622719627148
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (252645135,5,[1,0,3,4],false) := mkSlice (w := 0) s33_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (16711935,4,[0,1,4,2],false) := mkSlice (w := 0) s33_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s33_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s33_B s30_B s30_L (by decide +kernel)
def s33_Z : List SliceD := [(4042322160,5,[0,1,3,4],false),(252645135,5,[1,0,3,4],false),(16711935,4,[0,1,4,2],false),(808464432,4,[0,3,4],false),(168430090,4,[1,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(0,[(2,0,2)]),(2,[]),(1,[(1,0,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,7,8,9,10,11,12,13,14,15,17,18,19,21,23],[0,1,4,5,6,16,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,8388608]
def s33_QM : List Nat := [1,2,16,32,64,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 5 5 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xaa00aa00aa00aa,0xffccffccffccffcc,0xffffff00ffffff00,0xff000000ff0000]]
def s33_P_5 : List (List Nat) := [[2,3,0,4,1]]
def s33_d_5 : List (List Nat) := decS s33_W 4 [0x346261045210355,141788997409]
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s33_P_5 9 [9415299136]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 4 = s33_d_5.length := by decide +kernel
def s33_P_6 : List (List Nat) := [[1,5,0,6,3,7,8]]
def s33_d_6 : List (List Nat) := decS s33_W 1 [2163525]
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 4) (nx := s33_x_5) (decH s33_P_6 8 [1698705936]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 182961526633267850
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,128,512]
def s34_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 4095 4 12 4096 68736258049 281474976710655 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s34_P_3 : List (List Nat) := []
def s34_d_3 : List (List Nat) := decS s34_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s34_P_3 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 9867537350239750384
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s35_B s1_B s1_L (by decide +kernel)
def s35_Z : List SliceD := [(43690,3,[1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [16,32,64,128,2048,32768]
def s35_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s35_P_3 : List (List Nat) := [[0]]
def s35_d_3 : List (List Nat) := decS s35_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s35_P_3 1 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 183185827005386378
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s36_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (65535,4,[1,0,3,2],false) := mkSlice (w := 0) s36_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (2863311530,4,[3,4,2,1],true) := mkSlice (w := 1) s36_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s36_B s0_B s0_L (by decide +kernel)
def s36_Z : List SliceD := [(4294901760,4,[0,1,2,3],false),(65535,4,[1,0,3,2],false),(2863311530,4,[3,4,2,1],true),(3233857728,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,7,9,10,11,14,15,17,19,23,25],[0,2,4,5,6,8,12,13,16,18,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,8,128,512,1024,2048,16384,32768,131072,524288,8388608,33554432]
def s36_QM : List Nat := [1,4,16,32,64,256,4096,8192,65536,262144,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 4 4 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s36_P_5 : List (List Nat) := [[0,1,2,3]]
def s36_d_5 : List (List Nat) := decS s36_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s36_P_5 4 [12816]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T : Nat := 4379817468328688840
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (21845,6,[1,2,3],false) := mkSlice (w := 0) s37_B s10_B s10_L (by decide +kernel)
def s37_Z : List SliceD := [(21845,6,[1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,6,7,10,11,12,13],[0,1,2,4,5,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [8,64,128,1024,2048,4096,8192]
def s37_QM : List Nat := [1,2,4,16,32,256,512,16384,32768]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s37_P_6 : List (List Nat) := [[0]]
def s37_d_6 : List (List Nat) := decS s37_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s37_P_6 1 [0]) s37_cfg (LevelN_nil true s37_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 10993454437213706384
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s38_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (240,3,[0,1],true) := mkSlice (w := 4) s38_B s2_B s2_L (by decide +kernel)
def s38_Z : List SliceD := [(65280,4,[0,1,2],false),(240,3,[0,1],true)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [16,128,2048,4096,32768]
def s38_QM : List Nat := [1,2,4,8,32,64,256,512,1024,8192,16384]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xd0d0d0d0d0d0d0d0,0xb0b0b0b0b0b0b0b0,0x2222222222222222,0x4444444444444444]]
def s38_P_3 : List (List Nat) := []
def s38_d_3 : List (List Nat) := decS s38_W 3 [0x27140621403544]
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s38_P_3 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 3 = s38_d_3.length := by decide +kernel
def s38_P_4 : List (List Nat) := [[1,0,2,3,4]]
def s38_d_4 : List (List Nat) := decS s38_W 4 [0x2185035215032145,839947523]
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 3) (nx := s38_x_3) (decH s38_P_4 13 [21995333886480]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 4 = s38_d_4.length := by decide +kernel
def s38_P_5 : List (List Nat) := [[1,0,2,3,4,5]]
def s38_d_5 : List (List Nat) := decS s38_W 1 [12820]
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 4) (nx := s38_x_4) (decH s38_P_5 9 [269505586]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 6 := lowSearch s38_B s38_l_5 (by decide +kernel)

def s39_T : Nat := 16927037485566454504
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (255,4,[0,1,2],false) := mkSlice (w := 0) s39_B s13_B s13_L (by decide +kernel)
def s39_Z : List SliceD := [(255,4,[0,1,2],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s39_QM : List Nat := [1,2,4,16,256,1024,4096]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s39_P_4 : List (List Nat) := [[0]]
def s39_d_4 : List (List Nat) := decS s39_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s39_P_4 1 [0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 623758066183571624
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
def s40_Z : List SliceD := []
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := fun _ h => by cases h
def s40_C : List (Nat × List (Nat × Nat × Nat)) := []
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [8,32,128,2048]
def s40_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 0 0 4095 4 12 4096 68736258049 281474976710655 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s40_P_3 : List (List Nat) := []
def s40_d_3 : List (List Nat) := decS s40_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s40_P_3 0 []) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def s41_T : Nat := 3381691970726276846
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s41_B s0_B s0_L (by decide +kernel)
def s41_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s41_QM : List Nat := [1,16,256,4096,16384,32768]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s41_P_3 : List (List Nat) := [[0]]
def s41_d_3 : List (List Nat) := decS s41_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s41_P_3 1 [0]) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 4 := lowSearch s41_B s41_l_3 (by decide +kernel)

def s42_T : Nat := 7957419012188434030
def s42_R : List Nat := [0,1,2]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (240,3,[0,1],false) := mkSlice (w := 4) s42_B s2_B s2_L (by decide +kernel)
def s42_Z : List SliceD := [(240,3,[0,1],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [2,4,8,32,64]
def s42_QM : List Nat := [1,16,128]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 7 5 3 8 4681 32767 s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s42_P_3 : List (List Nat) := [[0]]
def s42_d_3 : List (List Nat) := decS s42_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s42_l_3 : LevelN true s42_T 3 s42_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s42_P_3 1 [0]) s42_cfg (LevelN_nil true s42_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 4 := lowSearch s42_B s42_l_3 (by decide +kernel)

def stop_T : Nat := 8573295443964884208
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,2,10),(4,4,20),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,9,[5,2,4,3,1],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,9,[2,5,1,3,0],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6148914691236517205,8,[2,3,1,5,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,1,3,4,5],true) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,2,3,1,0],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (14757395258967641292,7,[5,2,4,3,0],false) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294967295,6,[2,3,4,1,0],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (16557098929935,7,[5,1,3,0],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (11574427654092267680,7,[1,3,4,5],true) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (281470681743360,7,[2,1,3,0],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085102592318504960,7,[4,0,1,3],false) := mkSlice (w := 32) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14355442858917939,6,[4,5,2,0],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (187647121205930,6,[2,5,1,3],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (2459565876494606882,6,[5,3,2,4],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (225176545447116,5,[2,5,3,0],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6148914689804861440,5,[2,1,3,4],false) := mkSlice (w := 32) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4294901760,4,[3,2,1,0],false) := mkSlice (w := 16) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689292520605548544,4,[2,5,0,3],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (56294136361779,4,[3,2,0,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (17361376567555522560,4,[5,3,0,1],false) := mkSlice (w := 20) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1095216660735,4,[1,2,0,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1431655765,4,[3,2,1,4],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (57421771435671756,4,[5,2,0,4],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (6148820867675914240,4,[2,3,1,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (16557098926080,6,[0,1,3],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (280375465082880,4,[2,0,1],false) := mkSlice (w := 40) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (11574427651397386240,4,[4,1,3],false) := mkSlice (w := 37) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (723401728212336640,4,[4,1,3],false) := mkSlice (w := 33) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (225176545394688,4,[2,0,3],false) := mkSlice (w := 34) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (264913582817280,4,[1,3,0],false) := mkSlice (w := 36) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (176609055252640,4,[1,3,5],true) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (65280,3,[2,1,0],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3233857728,3,[0,4,3],true) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (52428,3,[2,3,0],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (868068828175663104,3,[0,3],false) := mkSlice (w := 50) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (9007336695791648,3,[4,5],true) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (4503668347895824,3,[4,5],true) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (1080863910568919040,3,[0,1],false) := mkSlice (w := 56) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,9,[5,2,4,3,1],false),(281470681808895,9,[2,5,1,3,0],false),(6148914691236517205,8,[2,3,1,5,4],false),(17361641481138401520,8,[0,1,3,4,5],true),(18446462603027742720,8,[5,2,3,1,0],false),(14757395258967641292,7,[5,2,4,3,0],false),(4294967295,6,[2,3,4,1,0],false),(16557098929935,7,[5,1,3,0],false),(11574427654092267680,7,[1,3,4,5],true),(281470681743360,7,[2,1,3,0],false),(1085102592318504960,7,[4,0,1,3],false),(14355442858917939,6,[4,5,2,0],false),(187647121205930,6,[2,5,1,3],false),(2459565876494606882,6,[5,3,2,4],false),(225176545447116,5,[2,5,3,0],false),(6148914689804861440,5,[2,1,3,4],false),(4294901760,4,[3,2,1,0],false),(3689292520605548544,4,[2,5,0,3],false),(56294136361779,4,[3,2,0,5],false),(17361376567555522560,4,[5,3,0,1],false),(1095216660735,4,[1,2,0,5],false),(1431655765,4,[3,2,1,4],false),(57421771435671756,4,[5,2,0,4],false),(6148820867675914240,4,[2,3,1,5],false),(16557098926080,6,[0,1,3],false),(280375465082880,4,[2,0,1],false),(11574427651397386240,4,[4,1,3],false),(723401728212336640,4,[4,1,3],false),(225176545394688,4,[2,0,3],false),(264913582817280,4,[1,3,0],false),(176609055252640,4,[1,3,5],true),(65280,3,[2,1,0],false),(3233857728,3,[0,4,3],true),(52428,3,[2,3,0],false),(868068828175663104,3,[0,3],false),(9007336695791648,3,[4,5],true),(4503668347895824,3,[4,5],true),(1080863910568919040,3,[0,1],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,3,4)]),(0,[(3,2,3)]),(0,[(2,3,4)]),(0,[(2,0,4)]),(8,[(3,0,3)]),(0,[(1,2,4)]),(8,[(1,0,2)]),(0,[(1,0,4)]),(2,[(2,0,4)]),(0,[(3,0,1)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(8,[(3,1,2)]),(0,[(2,0,3)]),(8,[(3,1,3)]),(0,[(1,0,2)]),(8,[(3,2,3)]),(1,[(3,2,4)]),(1,[(1,2,3)]),(32,[]),(1,[(0,3,4)]),(0,[(1,0,3)]),(0,[(0,0,3)]),(25,[]),(8,[]),(1,[(3,3,4)]),(0,[(3,0,3)]),(4,[(0,0,4)]),(1,[(3,2,3),(2,4,5)]),(0,[(2,3,4),(1,2,4)]),(0,[(1,2,3),(1,0,4)]),(0,[(2,0,3),(1,0,4)]),(0,[(1,0,4),(3,3,5)]),(0,[(2,0,4),(1,2,5)]),(0,[(2,0,4),(1,0,3)]),(0,[(0,1,3),(1,0,5)]),(26,[]),(0,[(0,0,3),(1,2,5)]),(0,[(1,0,3),(3,4,5)]),(0,[(3,0,3),(1,2,5)]),(0,[(2,0,3),(3,2,5)]),(0,[(1,0,2),(3,4,5)]),(0,[(1,0,2),(3,3,5)]),(0,[(1,3,4),(2,0,5)]),(0,[(2,0,3),(1,4,5)]),(0,[(2,0,4),(1,3,5)]),(10,[(0,1,2),(2,3,4)]),(1,[(0,2,4),(2,3,5)]),(2,[(0,0,3)]),(0,[(3,0,1),(2,3,4)]),(0,[(3,0,1),(1,3,4)]),(2,[(2,0,3)]),(0,[(2,0,2)]),(0,[(2,0,2),(2,3,4)]),(2,[(2,3,4)]),(2,[(1,1,3)]),(0,[(2,0,4),(1,2,3)]),(15,[]),(2,[(1,1,4)]),(0,[(2,2,3),(2,0,4)]),(7,[(0,1,3),(2,0,4)]),(0,[(2,0,3),(2,0,4)]),(10,[(0,1,2)]),(0,[(1,2,4),(0,0,5)]),(5,[]),(4,[(0,3,4)]),(7,[(0,1,3)]),(30,[]),(0,[(3,0,1),(1,2,3)]),(9,[(0,1,3),(2,2,4)]),(17,[]),(0,[(1,2,3),(3,4,5)]),(0,[(1,2,3),(0,0,5)]),(1,[(0,2,4)]),(8,[(1,1,2)]),(0,[(1,2,3),(3,0,5)]),(21,[]),(2,[(3,1,3)]),(7,[(3,1,3)]),(1,[(3,2,4),(2,3,5)]),(33,[]),(27,[]),(24,[(3,0,2)]),(24,[(0,1,2)]),(4,[(3,1,4)]),(1,[(3,2,3)]),(2,[(1,2,4)]),(0,[(1,2,4),(3,3,5)]),(24,[(3,0,1)]),(10,[(0,1,3),(2,2,4)]),(1,[(0,3,4),(2,2,5)]),(9,[(0,2,3),(2,1,4)]),(10,[(0,1,3)]),(12,[]),(18,[]),(4,[(0,2,4)]),(7,[(0,2,3)]),(1,[(3,3,4),(2,2,5),(2,1,6)]),(1,[(3,3,4),(2,2,5)]),(0,[(2,0,4),(2,3,4)]),(2,[(3,1,4)]),(0,[(1,0,1),(1,0,3)]),(3,[(1,2,4)]),(0,[(1,2,3),(1,0,3)]),(0,[(2,0,3),(1,2,3)]),(0,[(2,2,3),(2,0,3)]),(0,[(2,0,3),(1,2,5)]),(1,[(0,2,3)]),(37,[]),(29,[]),(13,[]),(13,[(2,0,3)]),(5,[(1,1,3)]),(13,[(3,0,3)]),(31,[]),(23,[]),(1,[(0,2,3),(2,1,5),(2,4,6)]),(1,[(0,2,3),(1,2,3)]),(4,[(0,2,3)]),(7,[(3,1,2)]),(28,[]),(0,[(2,3,4),(1,2,5)]),(0,[(3,0,1),(2,3,4),(1,2,6)]),(4,[(2,2,3)]),(1,[(2,2,3),(2,4,5)]),(9,[(0,2,3)]),(24,[]),(35,[]),(36,[]),(0,[(1,2,3),(2,0,5)]),(10,[(1,0,3),(0,1,4)]),(4,[(2,0,4)]),(0,[(1,2,3),(1,0,5)]),(1,[(2,2,3)]),(0,[(1,2,3),(1,0,3),(3,4,6)]),(9,[(0,1,3)]),(0,[(2,0,3),(3,2,5),(1,4,6)]),(2,[]),(1,[]),(4,[]),(0,[(2,3,4),(2,0,5)]),(4,[(0,3,4),(2,2,5)]),(11,[(0,0,1)]),(11,[(2,0,1)]),(20,[]),(0,[(1,0,2),(3,3,5),(1,4,6)]),(1,[(3,2,4),(2,3,5),(2,1,6)]),(5,[(2,0,3)]),(2,[(1,1,4),(0,3,5)]),(2,[(1,1,4),(3,3,5)]),(2,[(3,2,3)]),(0,[(1,2,3),(2,0,4),(1,3,6)]),(22,[]),(34,[]),(11,[]),(9,[(0,1,2),(1,0,3),(3,4,5)]),(4,[(0,0,4),(1,1,5)]),(6,[]),(3,[(1,2,3),(0,4,5)]),(3,[(3,2,4),(1,3,5)]),(2,[(3,1,3),(1,4,5)]),(1,[(0,2,3),(2,1,5),(1,0,5)]),(1,[(0,2,3),(1,0,5)]),(19,[]),(13,[(0,0,3)]),(4,[(0,2,3),(1,1,5)]),(14,[(1,0,2)]),(13,[(1,0,3)]),(13,[(1,0,3),(3,1,4)]),(1,[(0,2,3),(2,1,5)]),(13,[(3,0,2)]),(4,[(0,2,3),(2,0,5)]),(11,[(1,0,1)]),(11,[(3,0,1)]),(16,[]),(13,[(0,0,3),(1,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,10,12,13,14,26,28,29,30,35,38,39,41,42,44,45,46,49,51,52,53,54,55,57,58,60,61,62],[0,1,2,3,8,9,11,15,16,17,18,19,20,21,22,23,24,25,27,31,32,33,34,36,37,40,43,47,48,50,56,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,128,1024,4096,8192,16384,67108864,268435456,536870912,1073741824,34359738368,274877906944,549755813888,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,562949953421312,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,256,512,2048,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,1099511627776,8796093022208,140737488355328,281474976710656,1125899906842624,72057594037927936,576460752303423488,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 177 177 8589934591 31 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xffffffff00000000,0xffff0000ffff0000,0xffffff00ffffff00,0xcc00cc00cc00cc00,0xff00ff00000000,0x3333333300000000,0x33ff33ff00000000,0xfcf0fcf0fcf0fcf0,0xffffcc00ffffcc00,0x3300330033003300,0xff000000ff0000,0xcc00cc00cc00cc],[0xaa00aa00aa00aa,0xaaaaaaaa00000000,0xfafafafaf0f0f0f0,0xff33ff33ff00ff00,0xa0a0a0a0a0a0a0a,0xffffccccffffcccc,0xffffffffff00ff00,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xaa00aa00aa00aa00,0xccffccffcccccccc,4042322160,0x8888888888888888,0xf0f0f0f000000000,0x3333330033333300,0xcccccccc00000000],[0xff00ff0000000000,0xffff3300ffff3300,0x2222222222222222,0xffffff0000000000,0x3333333333003300,0xf000f000f000f0,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xffffffffcc00cc00,0x30f030f030f030f0,0xff00ff00ff0000,0xf0f00000f0f0,0xffff00000000,0xffffccccffff0000,0xffffffffcccccccc,0xccffccff00000000],[0xffffff00ffff0000,0xfff0fff0ff00ff00,0xcccc0000cccc,0xccccccccfcfcfcfc,0xff00ff00fff0fff0,0x3030303030303030,0xaaaa0000aaaa,2863311530,0xfffffffff0f0f0f0,0xf0f0f0f00000000,0x88888888aaaaaaaa,0xff000000ff00,0xff00cc00ff00cc,4294967040,0xffff33ffffff0000,0xaa00aa00aaaaaaaa],[0xff33ff3300000000,0xf0f0f000f0f0f000,0xffffaa00ffffaa00,0xffff3333ffff0000,0xcc44cc44cc44cc44,0xaaaaaaaaaa00aa00,0xff00fff0ff00fff0,0xaaaaaa00aaaaaa00,0x55ff55ff00000000,0x50505050f0f0f0f0,0xfc00fc00fc00fc,0xffffcccc00000000,0xaaaaaaaa88888888,0xaa0aaa0aaa0aaa0a,0x33003300000000,0xa0a0a0a0a0a0a0a0],[0xffff00ffffff0000,0xf5f5f5f500000000,0xcceecceecceeccee,0xfcf0fcf000000000,0x3330333033303330,0xcc00cc00cccccccc,0xcc00cc00ff00ff00,0xc0c0c0c0c0c0c0c,0xf000f000f000f00,0x7700770077007700,0x22ff22ff00000000,0xdd00dd00dd00dd00,0xff0aff0aff0aff0a,0x3333333333330000,0x55555500ffffff00,0x8a0a8a0a8a0a8a0a],[0xcc00cc00fcf0fcf0,0xaaaaaaaa88008800,0xff33ff33cc00cc00,0x7777777700000000,0xeeeeeeeecccccccc,0xffff333300000000,0x8a8a8a8a8a8a8a8a,0xffff0000f0f0,0x44cc44cc44cc44cc,0xcccccccccc00cc00,0xffaaffaaff00ff00,0x33ff000033ff0000,0xfffff0f0fffff0f0,0x3b3b3b3b0a0a0a0a,0x30f030f000000000,0xc000c000f0f0f0f0],[0xffffcc0000000000,57170309677056,0xfcf0fcf0cc00cc00,0x33ff330033ff3300,0xf3f3f3f3f0f0f0f0,0xcccccc00cccccc00,0xcececececececece,0xff55ff5500000000,0xfff0fff000000000,0xff00ff00f000f0,0x88aa88aa88aa88aa,0xf000f000f000f000,4278255360,0xffffffccff00ff00,0x7777770077777700,0xfcfcfcccfcfcfccc],[0x88ff88ff88888888,0xf5f5f500f5f5f500,0xbb33bb33aa00aa00,0xffff00ff00000000,0xfcf00000fcf0,0x88008800aaaaaaaa,0x33ff33ff33003300,0xccffccffcc00cc00,0xccc0ccc0fff0fff0,0xcccccc00ffffff00,0xfffffffff000f000,0xfff0fff00000000,0xfcfcfcfccccccccc,0xcccccccceeeeeeee,0xfcfcfcfc00000000,0xfc00fc00fc00fc00],[0x3333333330303030,0xccff0000ccff0000,0xc0c0c0c0c0c0c0c0,3435973836,0x33fff3ff0000f0f0,0xaff0aff0a0a0a0a,0x3ff03ff00000000,0xfc00fc00fcfcfcfc,0xf0f0c000f0f0c000,4243651824,4294953984,0x33ff33ff33ff0000,0xcc00fcf0cc00fcf0,0xcc00cc00ffffff00,0xf3fff3fff0f0f0f0,0xf3f30000f0f0],[0xccffcc00ccffcc00,0xccccccccffffffcc,0xaa00aa00aa00aaaa,0xffffff00f0f0f000,0xff22ff22ff22ff22,0xdddddddd00000000,0xfffff000fffff000,0xffff0000ffffff00,0xccccfcfcccccfcfc,0xffff0c0cffff0c0c,0xf3f3f3f300000000,0xf3f3f300f3f3f300,0xffccffccff00ff00,0xccfcccfcccfcccfc,0xf3f0f3f0f3f0f3f0,0xccc0ccc0ccc0ccc0],[0x33333300ffffff00,0xff00ff00cc00cc,0xffff0f00ffff0f00,0xf0fff0ff00000000,0xf0fff0fff0f0f0f0,0xaa00aaaaaaaaaa,0xff00000000,0xcc00cc00000000,0xfcf0fcf0fcf00000,0xffff030f00000000,0xf8f8f8f888888888,0x88888888f8f8f8f8,0x7700770077707770,0x88ff88ff88ff8888,0xfaf0faf0aa00aa00,0xaa00aa00faf0faf0],[0x55ff550055ff5500,0x33bb33bb00000000,0xff000c00ff000c,0xccffccccccffcccc,0xf3ff0000f0f0,0x33ff330000000000,0xff00cc00ff0000,0xaa22aa22aa00aa00,0x3333330000000000,0xf0ff0000f0f0,0x333f333f00000000,0xcc00cc00fc00fc,0x8888888888aa88aa,0xf0faf0faf0f0f0f0,0xccccccffcccccccc,0xffff00ccffff0000],[0xcc33cc33cccccccc,0xccffccffccffcccc,0xc4c4c4c4c4c4c4c4,0xaff0aff00000000,0xf500f500f500f500,0x33bb33bb00aa00aa,0xcccceeeecccceeee,0xff00ffaaff00ffaa,0xffff555500000000,0x44444444cccccccc,0x55005500ff00ff00,0xff00ff00ffaaffaa,0xfcfcfc00fcfcfc00,0xcff0cff0c0c0c0c,0xff30ff30ff30ff30,0x33cc33cc33cc33cc],[0xff00ffccff00ffcc,0xc0f0c0f0c0f0c0f0,0xffffffff33003300,0xff00cc00ff00cc00,0xfcfcfcfcf0f0f0f0,0x33003300ff00ff00,0x3f333f330f000f00,0xcc00cccccccccc,0xfff0f000fff0f00,0xf0f0f000f0f0f00,0x333333ff00000000,0xccccccff00000000,0xffffff0000ff0000,0xff0000ffff0000,0xfff0fff0f0f0f0f0,0xff00ffff00ff00],[0xaa00aa00000000,0xf000f00000000,0xfcf0fcf0000030f0,0xf3fff3fff0f0c000,0xf3fff3fff0f0f000,0x33ff33cc33003300,0x77007700f7f0f7f0,0x88ff88ff88ff0000,0x7777770000000000,0x88888800ffffff00,0x7700777077007770,0x7770777077007700,0x888888ff00000000,0xf8f8f888f8f8f888,0x88888888ffffff88,0xffff88ffffff8888],[0xd000d000f0f0f0f0,0xffff22ffffff0000,0xdd00dd00fdf0fdf0,0x22ff22ff22ff0000,0xf5f5f50000000000,0xa0a0a00ffffff00,0x3bff3bff0a0a0a0a,0xa0a0aff00000000,0x3b3b3b0a3b3b3b0a,0x44cc44ccf4fcf4fc,0xbb33bb33bb330000,0xaa00aa00ffffff00,0xffffbb33ffffaa00,0x44cc54fc44cc54fc,0x54fc54fc44cc44cc,0x44cc44cc54fc54fc],[0xaa00aaff00000000,0xbb33bb33bb00bb00,0xbb33bb33bb33aa00,0xcc44cc44fcf4fcf4,0x33bb33bb33bb0000,0x33bb33bb33aa33aa,0x33ffbbff0000aaaa,0x32fa32fa30f030f0,0xdc50dc50fcf0fcf0,0xbbbbbbaa33333300,0xcc00cc00fcfcfcfc,0xffff03ffffff0000,0x3ff030003ff0300,0xfcf0cc00fcf0cc00,0xccc0ccc0fcf0fcf0,0xcc00cc00ffffcc00],[0xffffcc00f0f0c000,0x33ff00cc00000000,0x33ff030f00000000,0xcc00cc00f0f0f0f0,0xcc00cc00ffff0000,0xf2faf2faf0f0f0f0,0xd050d050f0f0f0f0,0x8a0a8a0aaaaaaaaa,0xcc00cc00ffffcccc,0xcc00cc00fff0fff0,0xcc33cc33cc00cc00,0xcc00ccff00000000,0xffff3300f0f03000,0x555555ff444444cc,0xff00fff3ff00fff0,0x33ff330000ff0000],[0xbbbbbb33aaaaaa00,0xccc0ccf0ccc0ccf0,0x33ff333f00000000,0xfafafaf0aaaaaa00,0xaaaaaa00fafafaf0,0x33ff33ff33333300,0xfafafaf0f0f0f0f0,0x77007700000000,0x88ff88ff00000000,0xff77ff77ff00ff00,0x88f888f888f888f8,0x8888f8f88888f8f8,0x7777777777007700,0x7777777777770000,0xff22ff2200000000,0xffddffddff00ff00],[0xdddddd00dddddd00,0x22ff22ff22222222,0xce00ce00ce00ce,0xcececece00000000,0x3b3b3b3b00000000,0xff0aff0a00000000,0xf500f500000000,0xfff5fff5ff00ff00,0xce0ace0ace0ace0a,0xace0ace0ace0ace,0x3b0a3b0a3b0a3b0a,0xf5f5c4c4f5f5c4c4,0xa0acece0a0acece,0xcececece0a0a0a0a,0xa0aff0a0a0aff0a,0xff0aff0a0a0a0a0a],[0xbb33bb3300000000,0xba30ba30ba30ba30,0x55ff44cc55ff44cc,0x55ff55ff44cc44cc,0xaa00faf0aa00faf0,0xaaffaaffaa00aa00,0x55ff55ff55ff0000,0xcceeccee00000000,0xc0eac0eac0eac0ea,0x30ba30ba30ba30ba,0xff55cc44ff55cc44,0xaaccee00aaccee,0xcceeccee00aa00aa,0xff55ff55cc44cc44,0xaa00aacceeccee,0xaaf0fa00aaf0fa],[0xf0faf0fa00aa00aa,0xaa00aaf0faf0fa,0xff55ff55ff550000,0xcc00ee00cc00ee,0xcccceeee00000000,0x3333bbbb00000000,0xff00ffaa00000000,0xffaaff00000000,0xffffff55ff00ff00,0xee00ee00cc00cc,0xeeaaeeaacc00cc00,0xaaeeaaee00cc00cc,0xbbaabbaa33003300,0x55554444ffffcccc,0xaaaaeeee0000cccc,0xaaaaffaa0000ff00],[0xcc00cc00ee00ee,0xcc00cc00eeaaeeaa,0xcc00ccaaeeaaee,0x33003300bbaabbaa,0xffffff0055555500,0xff00ffaaaaaaaa,0x3c3c3c3c3c3c3c3c,0x3f3f3f003f3f3f00,0x30fc30fc30fc30fc,0xfc30fc30fc30fc30,0xfc00fc00000000,0xff03ff0300000000,0xfffcfffcff00ff00,0xfcfc00fcfcfc00fc,0xfc00fcfcfcfcfc,0xf300f300000000],[0xcff0cff00000000,0xfff3fff3ff00ff00,0xcff0c0c0cff0c0c,0xcfcfcf00cfcfcf00,0x22aa22aa00000000,0x30f030f00000000,0x33ff00cc33ff00cc,0x33ff33ff00cc00cc,0x33f033f033f033f0,0xccf0ccf0ccf0ccf0,0x33ff33ff30f030f0,0xccf0fc00ccf0fc,0xf0fcf0fc00cc00cc,0xff33ff33f030f030,0xcc00ccf0fcf0fc,0xff33ff33ff330000],[0x3300f3f03300f3f0,0xf3f0f3f033003300,0xccffccffc0f0c0f0,0x33003300f3f0f3f0,0xccffccffccff0000,0xfff0ccc0fff0ccc0,0xf0ffc0ccf0ffc0cc,0xff33ff00000000,0xaa00aa22aa00aa22,0xff00cc00000000,0xff00ff3300000000,0xff00ccffffcccc,0xff00cc00ffffcccc,0xff003300000000,0xffccff00000000,0xffffff33ff00ff00],[0xfff03330fff03330,0xffccff0000cccc,0x33333333cccccccc,0x33303330fff0fff0,0xccffcccc00ff0000,0xffffff00cccccc00,0xaa00aa00aa22aa22,0xffffff0033333300,0xff88ff88ffaaffaa,0xffffcc00ffffff00,0x3333ff330000ff00,0xff00ff00ff00ff0,0xcccfcccf00000000,0x3f333f3300000000,0xcc00fc00cc00fc,0xcc00ccc0cc00ccc0],[0x3300333033003330,0xfc00fc00cc00cc,0xccc0ccc0cc00cc00,0x3330333033003300,0xf0f0f00ffffff00,0xff33ff33ff30ff30,0xff00ff00f0f0f0f0,0xff000000f0,0xaa00aa00aaa0aaa0,0xcc00cc00ccc0ccc0,0x3300330033303330,0xffffff000f0f0f00,0xeeeeeecceeeeeecc,0x555555ff00000000,0x888888aa888888aa,0xff33ff00ff33ff00],[0xcfcfcfcccfcfcfcc,0xf0f0f0ff00000000,0xaaaaaa0000000000,0xffffffcccccccccc,0x3333ff3300000000,0xffffccccffffcc00,0xcceecceecccccccc,0xeecceecceeeeeeee,0x88aa88aa88888888,0xcccfcccfcccccccc,0xff33ff33ff33ff00,0xcc00cc00cc00cccc,0xff88ff88ff88ff88,0xeecceecceecceecc,0xcccc4444cccc4444,0xff005500ff005500],[0xcccccccc44444444,0xff00ff0055005500,0xffc0ffc0ffc0ffc0,0x3f003f003f003f00,0xff0cff0cff0cff0c,0xf300f300f300f300,0xcf00cf00cf00cf00,0xcc00cc0000000000,0xffccffcc00000000,0xf0fcf0fcf0fcf0fc,0xf030f030f030f030,0xffff00ccffff00cc,0xffffffff00cc00cc,0x3300330000000000,0xff003300ff003300,0x33330000ffff0000],[0xff00ff00cc00cc00,0xff00ff00ffccffcc,0xff00ff0033003300,0xfcccfcccfcccfccc,0xccc0ccc0ccc0ccc,0xcc0ccc0ccc0ccc0c,0xcfcccfcccfcccfcc,0xc0ccc0ccc0ccc0cc,0xcccc0c0ccccc0c0c,0xff000f00ff000f00,0xc0c0c0ccccccccc,0xf000f00ff00ff00,0xccccccccc0c0c0c0,0xff00ff00f000f000,0xcccccccc0c0c0c0c,0xff00ff000f000f00],[0xccccffccccccffcc,0xcccc00cccccc00cc,0xffccffcccccccccc,0xccccccccffccffcc,0xcccccccc00cc00cc,0xcccccccccccc0000,0xff00ff00ff000000]]
def stop_P_6 : List (List Nat) := [[109,129,143,95,20,71,176,121,154]]
def stop_d_6 : List (List Nat) := decS stop_W 12 [0xa9993065993083c6,0x7512930b4d19746,0xd301974391299ad3,0x443d5297065129f6,0x19707d512970097,0xd5270196391aad23,0x3019768b23019643,0x45270cad661bad2]
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_6 26 [0x1032020625010140,562657559152]) stop_cfg (LevelN_nil true stop_T 5) rfl rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 12 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[129,109,154,84,115,128,20,155,71,145,127,121,173,172,153,58],[81,158,168,166,143,37,110,47,77,175,90,144,165,114,92,174],[186,149,177,178,159,111,112,185,148,70,82,142,68,160,179,181],[162,182,183,147,116,94,83,156,157,161,164,180,167,169,113,170],[184,24,187,176,188,152]]
def stop_d_7_0 : List (List Nat) := decS stop_W 55 [0xb001d7451230dad7,0x7451230ead74512a,0x2300bd7461230fad,0x3074512301bd7461,0x512302bd746117d2,0xb03a746123027d74,0x5bb123037d84612a,0x3bd745123037d74,0x4128c3053d746123,0xd23074123053d4c7,0x46163d203a74614b,0x3073d84612305bd7,0x5123073d8470d512,0x45123047d1b846bd,0x11d2a745123047d7,0xea5123011d751230,0x11d75127bd3011d7,0x3011d2b78bd51230,0xbd745129bd307512,0x221d301b7451230a,0x307531d230098745,0x180d2307439180d2,0xbd7461bbd230748a,0x230dbd197461230c,0x985c5123019b9851,0x3042d845127042d0,0x46123042d745a912,0x2305a746a9230b97,0x7461230ebd74183d,0x30fbd74aa183d230,0xd7461230c4d74612,0x1231cd074512300c,0x2cd749c120ba645,0x76aa1230fc746123,0x2393d0861230fc4c,0xcd512393d084ac51,75944422070083]
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 12) (nx := stop_x_6) (decH stop_P_7 246 [0x9695969e901b00b0,0x942424247939e93,0x190202020250e902,0x2020202020250191,0x2090424042500b0,0x9209209202009202,0x2020202020202500,0xb13919f919391420,0x39e92b39e939692,0x202060429940202,0x202060200a42994,0x27920292ab429299,0x200a00a501f97929,0xf91b410313012424,0x202101025020250,0x910120212421202,0xa6905a0101020202,0xb1414109412a1241,0x3bf9191f9094159b,416]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 33 [0x305cd746157d2307,0xd7468b2300a74512,0x12306cd746123067,0x77d74612307cd745,0x128cd0ba74aa1230,0xd06451239cd0745,0x123087d2a744b129,0xbbc0745123acd075,0x7451230bcd74512a,0xccdba74512bc041d,0x51230dcd19745120,0x919930645130ecd6,0x9970751993019643,0x645199700974c951,0x1996b30648a19930,0x94974c9519904975,0x5199303c74519900,0x99306c9519930874,0x744b199306c1d51,0x1993009745a91993,75976143120198]
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 12) (nx := stop_x_6) (decH stop_P_7 167 [0x1010150191190150,0x416a1505a0691010,0xb918a10910db1cb0,0x691a6975a71a6901,0x69101010395a391a,0x4901015151691691,0x195089089150eb0,0x201030190404101,0x540460192150192,0x109a1fb101010191,0x1915010109a10650,0xaa4020540189aa10,9042522681902112]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 30 [0x99305a7651993087,0x3087d96199306461,0x3076199308646199,0x3d519930646aa199,0x199306199308596a,0x87451991a30747b,0xd5199308751991a3,0xd6451fcd30670,0x6513000d19643913,0x8983c748a13000d,0xd8746a9230897523,0x23051d5a75123051,0xd87d96123051d741,0xa123051d76123051,0x197461230dd074a,0x51230d4d751231dd,0x10d6462303dd62dd,0x461e4d230747b230,4478171387862]
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 12) (nx := stop_x_6) (decH stop_P_7 148 [0x250202051950101,0x1901901901950202,0x5011905119150105,0x1901901ba28a1219,0x7902061650201905,0x14b1079016507920,0x8912014b790c179,0x20141051aa9a041,0x4104012020202024,0x7914030202021202,88682278838870673]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 49 [0xd1d196439123d1d6,0x745129361d65123,0x94a307439129f4d3,0x439129302a743912,0x301974391a0d2307,0x12930192a751294a,0x1975129301952d75,0x71d01975129362d0,0x5c51292301985123,0x71d07512930192b7,0x45129ab707451293,0x3074395129a0d308,0x294dd307472d5129,0x439129a0d3074391,0x93074391293005d7,0x293015d743972d12,0x9645129381d64391,0x129381d6fa512900,0x845c512930198fa5,0x197451293019b3d,0x301905d75129a0d3,0x7ea5129301975129,0x1d0197512930193b,0xc512930197512937,0x3d75129301982d75,0x9a0d70851293019b,0x20d51297074c9512,0x984591d12900974,0x970098451295dd70,0x297009b3d84ac512,0x45129a0d70098451,0x25d7407d51293708,0x1297041d74512930,0xb745129f6d370845,0xd512930745293701,1056]
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 12) (nx := stop_x_6) (decH stop_P_7 290 [0x1010301010303010,0x3030603010101010,0x303030306053030,0x65b3030303030603,0x1060303030830090,0x1010163a31303030,0x9010a90901c1090,0x1093a01010101031,0xd901312c014a1090,0xd90c97d9ca27c90,0x3030606383036313,0xb990983030303038,0x3636a6da30639036,0x9938603830306038,0xa87b86a6da639083,0x3a31303060306836,0x3173010108b13b92,0x999b631319b33c01,0x9359339a987b8393,0x2a96b3a93393a929,0x3a983a914c832121,16867642]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 31 [0x12930745129330d6,0xc746aa1293074aa5,0x51293cc646129304,0x9301b7451290ba64,0x9643912361d64512,0x1361d0b6512361d1,0xb751361d190b6439,0x90b82d75c5130190,0x643912381d651301,0x12381d6fa3912009,0x739124a30197fa39,0x230197391230192a,0x12301915d73972d1,0x973912301952d739,0xdd01973912362d01,0x12f4d30197391236,0xd07439192d230739,0x912ab70743912371,0x40d643912330d643,0x647dd12306439123,1133585356]
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 12) (nx := stop_x_6) (decH stop_P_7 125 [0xa251010161010d90,0x95cc90121d92051b,0xa9139c91d939c97c,0x1993130303030101,72340173359357347,0x8121213a0a490101,0x493101010105314a,0x101037c6c091014a,0x201032590101010,131586]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 36 [0x381d196439120ba6,0x9720d51270197512,0x120196591d120190,0x75192d230197591d,0x1941d7512ab7019,0xd752370191b75127,0xb4d19851270198d,0x12370199dd851237,0xd198512335d01975,0x19b7d7ea51230c3,0x97512330d1964123,0x24a3019758b12301,0x1d65123add019761,0xbb1230197123019e,0xc7d761230192a75,0x64612345d0746123,0xa1230197d9623019,0xc19661230194c76a,0x97512019ba65123c,0x30191b75123bdd01,0x19651cdd30196512,0x230c3d19851ddd30,0xd75123edd1965c51,26074945874]
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 12) (nx := stop_x_6) (decH stop_P_7 211 [0x10ea141b94103012,0x3030301ca7101ca,0x9159010359010303,0x8498498317924493,0x834494b948c0ea41,0x93634934935b0303,0x1410310349030834,0x7a10207a1089030,72340185756664582,0x5050121421050102,0x1449202050122a42,0x2942120508121215,0x4a473043050fa030,0x89149793205462a3,0x1050894131030890,4198522]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 34 [0x7d65c5155d230198,0x2362d0197123019b,0x1975123fdd019761,0x2340d19651230ed0,0x19751230b4d19751,0x2345d01975dc1230,0x1976123019c7d751,0x28c30197612345d0,0xed0642705950d661,0xc8443d5270645121,0x965d74ac512701,0x8746a92700974127,0x46a927065a927009,0x2d09646120a2d097,0x641275d00964120a,0x20d3d09627009859,0x96512e3d0098751,0x6192d2307512e3d0,0x371d07468b237074,0xd074612ab7074612,0xa1230a2d7461232e,77061329192778]
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 12) (nx := stop_x_6) (decH stop_P_7 241 [0xa34a210201049314,0x3230504930304030,0x5050404904349349,0x1b9105012a32a312,0x505042409424b920,0x9249c0942404012,0x1505017101217101,0x931eabc298b1ac10,0x2915941050101012,0x7171710159102171,0x297291510102121,0x717372027272951,0x50fa703105012905,0x292120507303730,0x7a20102010101072,0x5015912925901020,0x21091029b9129280,4338024745]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := decS stop_W 37 [0x1285d70746270ba6,0x645237095d1b846,0x48a12340d646a923,0xa123cc643ed12306,0xd65120d3d098748,0x2a7d0d7d644b120b,0x30d8644b121a0641,0xc74612304ed76123,0x92301c8746a92301,0x87ac512301c885a,0xd12300975a9b2d23,0x87123009865d745e,0x300985976a923009,0xa646a9230e7d7a92,0x6a9230ec746a920b,0x205a646a92c2d064,0xed647ba9230646a9,0x46123f3d07462306,0x4d0875123f3d087,0x8761230f7d875123,0x1237ed07612304d0,0x9876120095a8746,0x21a00985976121a0,1]
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 12) (nx := stop_x_6) (decH stop_P_7 152 [0x1412909172720212,0x5071020201cc1382,0x1012152010101610,0x8952025902710120,0x1201019fa0590590,81101563050857488,0x1251012101010171,0x1202291012121010,0x2010920102121010,0x2421212020202094,94868]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := decS stop_W 22 [0x8ed07123009808d7,0x4f918c305a746123,0x9ed746f9163d307,0x8b123018d75dc123,0x23086461aed23075,0xed74623028d6a5d1,0x6120ecba7461230b,0xa84c7461230ced74,0x4612038dba712305,0xded30761285d3087,0x45148d1a30746aa1,0x1a06451258d306c8,0x5121a78d07468d12,0x3095d8451278d064,72427661]
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 12) (nx := stop_x_6) (decH stop_P_7 84 [0x5910121012020601,0x2012101201049041,0x5121213918501010,0xba28a24101202020,0x501520128282101,0xc9039239215]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 327 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[129,109,154,155,84,128,127,158,111,121,58,115,172,37,173,15],[75,59,71,110,77,24,170,148,166,20,145,82,65,126,174,119],[143,78,5,83,63,25,90,47,136,93,153,163,168,68,94,89],[13,81,112,96,28,151,157,70,66,144,85,7,101,45,92,140],[448,57,72,87,108,56,105,46,120,55,165,67,149,76,73,171],[306,162,309,423,124,152,159,97,319,113,358,395,399,405,428,429],[430,434,445,476,86,132,131,180,186,69,147,207,210,217,116,91],[88,234,252,253,256,257,259,263,265,267,268,269,272,281,282,287],[107,161,297,299,300,302,303,304,308,310,325,326,360,361,376,380],[381,382,383,117,391,392,396,397,424,426,432,433,435,437,439,441],[169,122,456,458,459,460,461,464,465,467,479,480,481,484,494,142],[178,183,185,48,190,191,193,39,195,199,200,203,206,208,209,213],[214,215,216,218,220,222,225,226,227,228,229,232,235,238,241,242],[244,246,175,250,251,254,255,258,260,261,262,264,266,270,271,273],[102,274,275,276,278,279,280,283,284,285,286,106,292,293,295,296],[298,301,305,307,311,312,314,315,316,317,318,320,321,322,323,324],[328,329,330,331,332,333,335,336,337,339,340,342,343,344,345,346],[347,348,349,350,17,351,352,353,354,355,356,357,359,362,363,364],[365,367,368,369,370,114,371,372,374,375,377,378,379,387,388,390],[394,398,400,401,402,403,408,410,411,413,416,418,422,118,425,427],[431,436,438,440,443,444,446,447,449,451,452,453,455,34,463,466],[468,469,470,471,473,474,475,477,482,485,489,490,130,492,134,135],[495,496,498,499,500,502,503,44,177,50,179,54,181,60,61,182],[184,187,188,189,192,194,74,196,197,198,201,202,204,205,211,212],[219,221,223,224,95,230,231,233,236,237,239,240,98,243,245,100],[247,248,249,103,277,288,104,289,290,291,294,313,327,334,338,341],[141,366,373,384,385,386,389,393,404,406,407,409,412,414,415,417],[419,420,421,442,150,29,450,123,125,454,62,457,462,472,478,483],[486,487,488,491,133,493,497,501,137,146]]
def stop_d_8_0 : List (List Nat) := decS stop_W 15 [0x30fed7451230eed7,0x45123001d2b84512,0xd2a845124a3001d8,0x123001d845123001,0x45123001d3b8ea45,0x30a1d8450fd12307,0x651230a1d84c9512,0x1d597461230a1d74,0x951230a1d741230a,0x303a851230a1d87d,69260562]
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 249 [0x3ea0738a18a13e1e,0xaea02938a06717,0x1a05eaa90a90737,0xea0ea50ea6010ea,0x19505ea6010ea049,0x1e0190ea1a66d1a0,0xeb0ea76d0190519f,0x9190ea5002e0eb10,0xea591959eb159ea5,0xb59ea5951901912e,0xa0ea5a05066deb0e,0xa1495a00d1a195ae,0xea99eb00d22eeb15,0x92321613ec19eb5a,0x292fa72328fa70a0,0xc89192192729fa26,0x29320238c29fa328,0x3238c8932e292e1d,0x129342e093fa23fa,0x3ba193fa33c352e0,0x38a3193ba3bacc19,0x2938a7070730737,0x27b9fa7a210d30ba,0x27a27a2b92b927b9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 15 [0x302fd74512301fd7,0x745dc12303a84512,0x12303a845117d230,0x746124a303a8458b,0x2ab03a745123027d,0xa845bb12303a8451,0x23053d74612303a2,0xd74aa512303a8451,0x28c303a846123053,0x46aa12303a8461]
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 246 [0xa920ba50ba20d0ba,0xa9fba904ba91a90,0xfb62e4b04b010a9,0x9ba0fb03a4b50ba6,0x6da91490a902aba4,0x4920d72e4904908,0xd2020d490203a495,0x9fa2020505202086,0x209afa0191199a21,0x6d19102a1996d20d,0x19f1d20d3aba9a27,0xfa92e82e0101069,0xf1d205296d0fa025,0x20202d0202792020,0x799271a320239c20,0xb32fba6d39c899c0,0xb927a27a27a2a6df,0x9c27a25230d2b927,0xa2e992e1d1a32023,0xb32b6dfb39c899c0,0x1020b2e20c6dfb3f,0x2020d6d205b6d20,0xae1d27a27a27a202,0x27a27a25230d27]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 16 [0x3fd74612303a4c8,0x8451203aba745123,0x3073d745123073d8,0x70d512303a894512,0x3a1b84512304fd74,0x46b5d12307451230,0x123074b5d1230597,0x645123011d7455fd,0x21d302b85123011d,0x45124a21d3084512,75944179204776]
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 244 [0x2e20240d02c2e0c2,0xdc6d20c10c20c20d,0xfa3bae6d20cfa240,0x9193fa3baccba319,0xba19bafa3ba3a194,0xf6db9ea0b93b9193,0xa0a361631013b9eb,0xa0ea34c319303b98,0x3eb1b91e2e6b93e,0x3ea0ea0ea34c8a4c,0x106109b999f6d1eb,0x119019ba49198bc9,0xfafbba259219fa19,0x5919119103ef2e19,0xa159ba5919fb59ba,0x10fafb59ba19219f,0x2080927320281010,0x712d17d73007d207,0x812d23e7313e078,0x202a9020327d012d,0x202027d202601020,0xa202027202602049,0x9102020233e0203,32032]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 16 [0x3b8ea451221d308,0x6fd12307451221d3,0x5974612c5d30745,0x5d12309a7412c5d3,0x4d714d512309a74d,0xc12309a8512309a2,0xa8458b12309a845d,0x27fd30745bb12309,0x5984612309a88461,0xb12309a7412309a8,0x4e5d12309a747]
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 118 [0x5925917d2590923b,0x2099b37d25943e2,0x92725a0929b25a2,0x5050920925252585,0x205050202020202,0x5020202549020202,0x2020525250920250,0x205090092025020,0x9020202009505031,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 15 [0x9a1b84512308fd88,0x39123060d7451230,0x60d75123060d1974,0x12d2d6a0748a1230,0xd3074512309fd745,0x4612d2d3074512af,0xd3088412d2d30597,0x451230bfd74512d2,0x30098451298d0097,0x631d123074531d12,4]
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 125 [0xb25258a8b58b258a,0x9212192092195158,0x5402009219237d5,72218131359204356,0x920202089020202,0x20200900903c0090,0x2a0202020e9208a0,0xa1986b36b86b32a3,0x290102a36b38239,0x189022d102030cb,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 15 [0xa2307431d1230597,0x4531d230874531d7,0x30dfd745cfd12307,0xd6451230a8d74512,0x5b8d2308751230a8,0x230845180d237084,0xd23069845e9180d,0x45180d2304984518,0xd230745efd12307,0x4512ffd3074618]
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 156 [0xd12a161010103c01,0x1698a101218a1022,0x9aa3aa32aaa6932a,0xaa3692a72a736936,0x2a32a01192a0a693,0x904ca0ca01902aaa,0x404074047d40701,0x190ca29010ca019,0x90190ca029017019,0x1020202657d20701,0x9897989121049619,0x9010620202079897,0xa0606053e29132d2,180432670818]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 16 [0x19b984391230b97,0x85123019b9745123,0x9b984c951270b9,0x51230b950d845127,0x30b9845123000e74,0x45123010e7457c12,0xb30b9848a1230b97,0xc9512049b9845126,0x307451200949b984,0x1230b93c845120e2,75944420239173]
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 169 [0x2ab901547d0101c0,0xe040405740404070,0xb967d40540390763,0x77d0101065014104,0xa010601054082a02,0x10102a1020120512,0x202a02a20101710,0x2072020257d0101c,0x1062020910102020,0x2cac0202062022a0,0xa016b1c6b0106b02,0xc910101010610512,137590021121]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 16 [0x230b97451240e307,0x45123042d09844b1,0x9b9945123042d7,0xa91230b9845a9123,0x98846123009b9845,0x183d23075123009b,0x3074512305ab9845,0x12305ab9846183d2,0xb98461230b98846,0x5123050e746aa123,4767649771636]
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 213 [0x87d29a2061c00920,0x6b277db920109a20,0x9a6b012a06b9ab9,0x52a103287d097d6b,0x12a1010b92425010,0x2097d2042d16150,0x6250242d0205203,0x30e9b90b900a5b9,0x22a8900a0b96322d,0xaa1caa89aa1c020,0x2052092020202a2,0x1c02020798920202,0x2d132d1a01792a7d,0x3e201cb7d1aa73e5,0x20205a7d2020208,72344688929087525,0x1d0d1d0d21501013,0xdb7d2d0d32d1d0d,72797329159294229]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 15 [0xc4d8847b1230b97,0x8451230c4d745123,0x370e0745121a30b9,0x451230f1d2b84512,0xd2a845124a30f1d8,0x1230f1d8451230f1,0x451230f1d3b8ea45,0xc1230749c1230cb7,0xa749c12300975b49,0xc124a30749c1230c,73]
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 187 [0x9aa0a10a691061c0,0x192a22a02a10a2a6,0x2020c7daa02a69aa,0xda0780202150202a,0x730ada029367173,75893626996697497,0xda0490da0da50da6,0xd99da019505da610,0xa051993e0190da62,0xda5060d05c05c0d,0xe9919595c159da19,0x9da593b019da19a3,0xda0999b1995c05c5,0xa149100d7a99195a,0xda5a9b00d9b195c5,0x920208907919995a,0xcb232cb127919891,0x2792020890791323,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 14 [0xc1230749c12302a7,0xfc849c123087d949,0x51230fc74c951230,0xfc851230fc0975b,0x7461230fc7465123,0x2380e0741230fc59,0xa845123090e7451,0x230a0e7420d51230,0x4512393d0098451]
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 201 [0x7d13791cc1791219,0xa4a10a138a138ad,0xa30691ac1911917,0xb30b89194a193191,0x3707070719cb3130,0x4a131300b0293cb7,0x714a13894a7294a1,0x2915b2931013894a,0xd134a30101389e7d,0x10133c4a34a08df7,0xbe0d5060304a33c3,0xb17b3e31013ac100,0xb62d372dac72d071,0xa17a17a162dab31a,0xa15b90b917b917a4,0x30b04a30b34a1017,0xda0b919cb1931319,88839214891896091,13307876913]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 17 [0xa0994512393d07,0x51230b0e74ac5123,0xa84512f5d300a84,0x157d230745dc1230,0xa845134d2300a845,0x4a300a8458b12300,0xa845123067d74612,0x12300a84512ab300,0x84612300a2a845bb,0x3077d74aa512300a,0x846128c300a84612,303501029386]
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 250 [0x6b93da0da3eccbec,0xda0da35c1b91c3e,0x15bb95918d25c3da,0xaba92a907b709106,0xa9aba9ab07ba96a9,0xb00b6020d3e1b4b0,0xb505c91aa00b04b0,0x90ba90249049101a,0x9602e3e1b49028da,0x5c91aa0e0d00b04,0x7b101028d1082d15,0x192191082d15051,0x38de0d4a0694a00b,0x609af3e1b0202019,0xaa04a00b00b04a20,0x5138d04a15054a1,0x1002d017b1017901,0x17b917b94a11a17a,0x5b10135b1011a1b9,0x5b8938904e5b15b0,0x1aa48d1aa0abaa13,0x51aa101791790ab,0x8d1a5b1a17a17a15,0x17a130df7d11a14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 15 [0xaba74612300a4c8,0x45123c0e08845120,0xa41d8451230d0e7,0x512300a1b8451230,0x9b7451290d06974,0x1290d6a07451290d,0xd3074512e0e30745,0x1290d30597461290,0x87d7451290d30884,0x4c9512bc07451230]
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 172 [0x1b0140d01e7d1a1,0xa08d11a1aa1a10c1,0xa30b19214e311a11,0x3190bd7d4a30b194,0x1318a10134913119,0x490b1921901913aa,0xb14aab590b19ab4a,0x90b19224e1b194aa,0xb4a2590b59194a5,79175115353461017,0x1914a15915910159,0xd2012010101ab159,0x9202020092020558,72640337617158400,0x8c91731018151e92,85991932114144625]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 15 [0xbc02b84512bc0097,0x45124a3bc0845123,0x3bc0845123bc02a8,0x5123bc03b8ea4512,0x3059746e2d123074,0x95e2d123074e2d12,0xf0e075e2d123087d,0x745123001e745123,0x1230797451300b79,0xfa51230797439]
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 107 [0x3131382912931018,0x1016010101a90101,0x4e01910710104910,0x68d1010178d01014,0xc9154e99159c9119,0x1015a1c99b88d159,0x515cc5051515100d,72340172923279521,16843009]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 16 [0x1979745123019798,0x4512700979851230,0xb3079848a1230797,0x5120094979845126,0x21e74511e123074,0x7451231e30745123,0x1e1230744b123079,0x9845123051e7454,0x230c8d7451230c8d,0x9846123009798451,279760115095]
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 110 [0x501029505015050,0x164e02902950505,0x8029521505010101,0x90090152901029,96353507670294674,0x5295356529515101,72394389558441238,72392485608001577,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 16 [0x8798d95123009798,0x5d12307975123009,0x79714d512307974d,0x123061e75123024d,0x74512f5d3079845,0x4d23079845171e23,0x9845123081e74513,0x305a7984512ab307,0x74612305a7984512,0x2d079747b123079,0x451230ba7984512]
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 107 [0x9505150191325050,72340173240750398,0x15050151ca150101,0x1951510154901510,94664658259512578,0x1501010150510c91,0x1312150510101010,65817]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 15 [0x23079745120ba797,0x45121a307984e5d1,0x41d7984591e12307,0x451230a1e7451230,0x8d30884512b1e307,0x8451230c1e74512d,0x1230745e8d123009,0x8451230e1e745d1e,0x5123074f8d512370,0x45123019db84f1e]
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 109 [0x1e6d119119274e1,0x1599151015050101,0x19119188d9912192,72621667936567553,0x2012102325b32812,87170611949212208,0x912071017010424b,0x14390705bb9125b1,25791751]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 14 [0x9db85123019db7,0x51230098db845127,0x2e74512b1d6a07,0x74612b1d30745123,0xb1d307412b1d3059,0x4512b1d3088d9512,0x9d097512b1d3087,0x745199370745120,0x1993069745e91993,69]
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 143 [0x10208039080784e0,0x21921010b901080,0x2089020100920201,0x903c009009202020,0x49020249cc00900,0x20210207208a0202,0x7491908a08b20e90,0xe0ca0ca089023493,0xb8d706060a8ddb94,0xb0ca08904a2d92d0,0xb0890ca01706060d,4412802573]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 13 [0x1993074519930497,0x745199309b74c95,0x199300974519936a,0x9930646519930745,0x59645199302c7461,0x4517a99307419930,0x1993087d95199306,350462445125]
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 212 [0x6060c8ddb0890ca0,0xcac2c2db2d0d8d70,0xb2d92d02cac2cac2,0xd6e8ddb06db2c6db,0x1060f8d60606dbd2,0x6cb9a70606009d60,0xacb9acb06019d79a,0x2d69a676c2da2d09,0x79897989798967e,0xd60679629ddb06db,0x79897989798960f2,0x60679e2d6039ddb0,0x60db49d23d13d03d,0x967b606059d60689,0xd67b607b3c7b3c68,0xdcc70696069d6033,0x3d6a4e60679dcc79,0x669089d78a696690,0x6976060698a698a0,0x799d08a696013d6,0x698a698a67a9d669,0xd623df2d0696d2d0,51]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 14 [0x3000d745137000d7,0x4513000d69745e91,0xd64513000d497,0x4512d12300984613,0x2305974612d12307,0x4512d7a2307412d1,0x19d874512d23087,0x97451212e3074523,0x2308919743912308,81]
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 107 [0xc9d40b9d404b4e0,0x26d9d20201010204,0x9010496208961020,0x901617102030cb02,0x9161010103c01018,0x60aa49749191714,0x49084901060ca49,0x70810808bbb9da8d,4413558995152]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := decS stop_W 15 [0x890984c951270898,0x4512322e07451270,0x2308974512332e07,0x985126b3089748a1,0x9094984c95120894,0x45123042e7451208,0x8988451230893c8,0x4512352e07c95123,0x30897c1d51230897,0x45a9123089844b12]
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 171 [0x91010601814192d0,0x10294a2d03049012,0x492049049104060,0x105bbd9dc8d02049,0xd0620207d8d03020,0x2490621015091b2,0x906b202292c2d029,0x6bbb6b049ac6b014,0x101061072d014901,0xd1bb02905c91e8d0,0x60691d2d0101843,0xbbf8d01009043d1,0x10608bb0609d0107,0x610ec029510119d0,176118119696]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := decS stop_W 14 [0x3089746123089098,0x76124a3089758b12,0x30892a75bb123089,0x5a845123051d7612,0x1230898845123089,0x95a846123051d765,0x9612308974612308,0x89874612308988d,0x46aa12308986123]
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 218 [0xd030253d0208c08c,0xa4902962920296e2,0x60790607901060c,73753066847889670,0x89aa0249aa079079,0xdaabbaabb04989aa,0xd020209c024902e9,0x20200a00a0920229,0x910e9d1f2d0101dc,0x189101020891606,0xf9dbb040d89bb529,0xbb63d1ad0ad1aa12,0x9d020209c02c4e02,0x2020205f9d202023,0x60d4e050ad03d020,0x3d010dc0dc606079,0xc0dc161010293011,0x260dc1ad23d0160d,0x3d29150dbb49d129,5111709304934694]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := decS stop_W 14 [0x2308974512362e07,0x71230898597a3d51,0x1a3089847b123089,0x85121a3089884512,0x4d70770d51230898,0x745123072e745124,0x44d3087461244d30,0xe074629d12307512,0x391230eb74512382,4]
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 115 [0x6070bb59d010c90,0x69d33d0602ad02ad,0x89d052020605bb06,0x20210a0ca208b02,0x99d030090a4c04c2,0x3d173d08b010690a,0x73d18b29a9d17218,0x103a01040406018b,0xe90e90106202020,17729902084358]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := decS stop_W 15 [0x3092e75123019eb7,0xb7451230a2e74512,0x26b30eb748a1230e,0x8eb746b2e1230751,0x851230c2e8761230,0x30d2e65121a308eb,0x2e7461230e2e7451,0x391da2307451230f,0x197451da2301984,5364259]
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 85 [0x92020101040405,0x1010128902020102,0x10102052e9051510,0x2018120125023860,0x7020472024101020,3918093083872]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := decS stop_W 15 [0xe230745154d23708,0x457c1da230845103,0x230745154d230698,0x461da30ca744b1da,0x30d4d6451230d4d7,0x30646564d2307512,0x4564d230874664d2,0xe1230745123013e7,0xd746123010d74523,1179791376]
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 118 [0x3a2047204214ca0,0x1721410201040302,0x2302020207124020,0x6943436904693696,0x93436947f4e43693,0x5e32379232363437,0x3434369042436920,0x1010171691021691,10622473744]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := decS stop_W 14 [75765647110312150,0x7412305910d74523,0x810d7457a23010d,0x74533e123074523,0x139d230746154d23,0x308846139d230745,0x45143e2307461da2,0xda230745123053e7,0x451e4d2308847b1]
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 94 [0x1217910279161610,0x20163ad101017910,0x2791262491e91691,0x9423247927926210,0x2101024247927927,0x2010c90101304ad,0xa69120a69623ad03,1478976]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := decS stop_W 14 [0x3063e7451e4d2307,0x9745123073e74512,0x23097d6406d12300,0x2307406d12308741,0x46116d23074583e1,0x6d23075116d23087,0x646126d23074512,0x4123093e64126d23,4746526367112]
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 107 [0x69409469e9401469,0x2326916912694ad4,0x37b2328232823269,0x91369137b16c115e,0x3623279161349136,0x3607636963693691,0x7923232792323279,0x9637b6367b323793,4833038374]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := decS stop_W 13 [0x37d1d745123049d7,0x645123d1d6974512,0x59d1230746123d1d,0x9cb74391230cb746,0x46f9130cb7512301,0xc127074612a3e307,0xb7457c12307457,0x3951292308451293,4]
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 81 [0x404ca01326923269,0x101010406ad405ad,0x4025ad081062089,0x1010104046ad0804,0x4040493d08138138,0x1410f940f92b1010,20]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := decS stop_W 15 [0x3022d74391292307,0x8fa5129230741292,0x2301974512923019,0x84c9512927085129,0x3702b84512927009,0x451294a370845129,0x23708451293702a8,0x4395129307451a0d,0x93022d6439129306,0xfa45129307412]
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 206 [0x1bcb3da3d0f97ad0,0x9a9404b041018ad0,0x40404010a9404904,0x474040d3d40c3d40,0xd470d049ade3d040,0x904f3d080d040aaa,0x4141f92b01040103,0x2b04040404014040,0xf3d404f920401a04,0x3d40404940404f90,0x90d0404040c3d40a,0x3d402040404d0404,0xad404ca040d3d40b,0x92b0804040407408,0x92bf92b30bad42bf,0xf925e08f914cadf,0xb0bdf9fad3eaddad,0xd481bd493a908432,70947824]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := decS stop_W 16 [0x2930197fa5129306,0x9707512930196451,0x45129700974c9512,0x370845129370b3d8,0x937005d845129a0d,0x8ea4512937084512,0x129307451293703b,0x975b451293074c95,0x6512930745129300,0x2930596461293064,65]
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 276 [0xa04843a90f0d2bd8,0x4f90af93bd4390d0,0x6bd405bd4bd0a408,0x4d480d14d480d430,0x7bd80d335e0e3d82,0x31839bd080d088bd,0x1abdf92b3f932b4,0x4cbd8f9bbd12bf93,0x4f91bf9dbd4345e0,0xfbdebd043f0d4348,0x5e49904042b04304,0xbd4bd0a902bf9205,0x490992b0ebd99f99,0xa0490a94dadbad04,0x99404fbdabd05bd0,0x4d040490d040404,0x6bd40ead4020404,0x5914d4994f923b04,0xcd4594f9590cd994,0xf949b2cd459065e1,0x929b45a40990f95a,0x2c49945a24d4994f,0x3cdf92bf932c01d3,0x3a901d84cd4901d4,0x484f92f92439a484,0x32b37937923a9343,0x9f9145cdf92bf92b,0x7cdf96cd32b37937,251582432043]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := decS stop_W 13 [0x293087d945129307,0x3b7ea45129307451,0x5123761d74512930,0x190b743912300b74,0x4513761d0b751230,0x1300b643951300b7,0xb645130190b7439,0x4c951700b7513019]
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 139 [0x3439cda93ca8cd49,0x904f91f914693694,0x4f9594913436936,0xcdacd404f9a901d4,0xbcd4f940a9f94f9b,0xcd40693d04f9a95a,0x2ccd081040dcd40c,0x40404dcd08040410,0xcd40ecd493d04040,0x41381ecd8182040f,0x840fcd8040438438,0x638131381dd0dd43,17171]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := decS stop_W 15 [0x1300b645170090b7,0x1230745126b30746,0x43951230198fa395,0x2700983951230197,0x472d512370843951,0x912306fa43912307,0x1964391230197fa3,0x4391270097391230,0x370843912f4d3708,70849098]
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 187 [0x5106134384318234,0x181282323275e636,0x47139d939d918414,0x939d939d93201871,0x12130394039d918d,0x4cad210d13438212,0xdd1827a42121711a,0x111d3dd81311d282,0x18bc98d143201813,0x394dd13044d1034d,0x937dd06dd8395dd1,0x830398dd0885e39d,0x1311d13438212321,0x20427ad010bc1013,0x109dd101210bc8dd,285104765314000]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := decS stop_W 14 [0x23708439123702a8,0x1237015d843972d1,0x975b43912307439,0x39f9123074391230,0x4a3074391230ca74,0x7fb4391230743912,0x12300c743912302a,0x87d943912307439,0x12301922d7439123,4]
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 136 [0xd010bdd201add010,0xd210d0244d1042b3,0x2124dd11a1417afa,0x2bc201bc1cdd121,0x25dd11a40bd2cdd1,0x2328128ddd101241,0x5202edd080101328,0x20516c95e1012010,0x1010102010160d01,0x3050ed13815fdd10,0x3483484341310101]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := decS stop_W 17 [0x22d09712301922d6,0x9645123019741270,0x45123781d7512301,0x270097fa51230197,0x1d7451270097fa51,0xc9512707fa512378,0x19098fa612306fa,0x5c51237019945127,0x9845123701982d94,0x70190974c9512701,0x5124a370198512]
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 224 [0x434c9840340483d9,0x4843483434384343,0xbd03408d93404843,0x104054d402dd4061,0x434343854d484348,0x1d43f0d434843218,0x1343843213a23431,0xd403dd402bd48013,0x1013136318104054,0x4129438294816365,0x9d9402917413bd41,0x17410a411a140d99,0x34381c9418d99929,0xed8391ed1d939131,0x9293929434043ed2,0x4103438293404843,0x404c3d04064d4040,67371853]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := decS stop_W 16 [0x70198512370192a8,0x12370193b8ea5123,0x1985123701952d85,0x23701985123762d0,0x5123701982d85c51,0x192b8c951270197,0x51230c3d19851237,0x19845155d2301984,0x5123019845c51230,0x975b512301974c9,0xf912301985123019,69]
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 319 [0x40474d040470d040,73268432513860624,0x395914d43b1a9941,0x84d4593959d94594,0x5a3949b4094d9959,0x4d49b4994145a439,0xd04055a45a4395a2,0x4e3d04041040464,0x470d040410106dd4,0x4049ad040474d040,0x3b499d92910107dd,0x39d9390dd27bdaad,0x40484d99593959d9,0x395a49b494d99590,0xd9994291995a4040,0x9391dd2998bd0a9b,0x931018d999d915ad,0x393d9438a5e39d93,0x990c5eb5e4339d91,0x4f3d0994104044ed,0x52d7080543904390,0x4d5ed70808410a4d,0xd5e404074042707a,0x12947152d3b74047,0xc9418147d918b175,0x871471d939121284,0x843434386ed48434,0x8737074739243404,17897401484099]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := decS stop_W 13 [0x2301975124a30197,0xc751230192a7fb51,0x5123019851230190,0x1959746123019746,0x7d95123019741230,0x5123019751230198,0xb3e751230193b7ea,0x230c3d1975123019,81]
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 277 [0x40e9450507473707,0x5e4040c4d40b4d40,0x4e920507ed4d940e,0x424740504021d40,0x40740d4d4040460d,0x1040941420504040,0x9d91214125105104,85656840374033811,0x5108ed291e4d2932,0x40d4d10c4d135050,0xaed1399ed1331d23,0x3435403405043439,0x845bed4040434050,0x30504331d43ced43,0x7070130747391404,0x42945ed3b7313510,0x4045915943bf5e39,0x4394e9404395945,0x4047404547441d39,0x45a45a1b949b6747,0x8403916e06e07439,0x90a4dded70805070,1027]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := decS stop_W 15 [0x30197512301952d7,0x123019c3e75155d2,0x197512362d01975,0x12301982d75c5123,0x30197c9512301975,0x75123019ca75f912,0x192b732d5123019,0x1966512301975123,0xd612301959661230,72495209]
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 286 [0x4d404e9226e04857,0xeed404074740740b,0xd94047fed404070,0x7070403907036e39,0x40460d5054074050,0x70fd404021d404e9,0x9d9292fed8bded3b,0x95915967d3b13b43,0x3902d93959253903,0xd3901d93903941e9,0x7470140747075741,0x1b910a19b4739074,0x8d939d9125a2395a,0xee9739d93930a3e9,0x3039439d9143846,0x404390402956e07,0x404040404041fd08,0x2fd404e92054766e,0x9439039039424050,0xd939d93201305043,0x5390539076e39729,0x50d930394039d93,0x986e31d30fd0eed3,0x3903fd3505096e3,0x2830340430503d9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := decS stop_W 15 [0x9270ca74512069d6,0x27074e927059645e,0x45127050d7d945e9,0xd3e7420d5123708,0x74512703c745127,0x579d2706420d5127,0xd27064c1d5127074,0x30d744b127064536,0x451230e3e7451237]
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 128 [0xfd10101315105103,0x1a0d3135104fd34,0xd13101f4d313131,0x717a1c943cd210da,0xc91c9101213a2421,0x31014c96ac936a38,0x91412bbd110d16a1,0x813138135fd1ed1c,0x4cd0131381313813,0x810406ed40ddd406,20022324]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := decS stop_W 17 [0x1c0984591d12307,0x591d127009845127,0x27074591d1200974,0x1b2d2700984591d1,0x70745a9127009845,0xac5127009845a912,0x9845f912700984,0x7461270097465127,0x1270097412700959,0x9874512700988d95,0x451230f3e7512700]
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 247 [0xa05d03a051313138,0x1810501908084103,0x33a32ed13c912cbd,82169884410208561,0x3a10506fd2420206,0x1d51d131321b1029,0x5d3b271d13613136,0x94142dbd51021210,0x2101020291091312,0x3109135104102121,0x271d51d321050141,0x615d7fd351051021,0x13425d3413234123,0x4340a0d309341050,0x40292105081d4343,0x1291205034335d43,0x8fd3050341413135,0x61d310105014145d,0x23081d4314351029,4128]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := decS stop_W 14 [0x740d745f2d123708,0x7451204e30745123,0x2335d708462370ca,0x7084512335d07451,0x192d2370845dc123,0x370845192d230745,0x46124a3708458b12,0x7074d745123014e7,0x45237003d74512]
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 175 [0xa010710412101ca0,0x10401fd40edd404c,0x202079020204340,0x404ed4046a04a901,0x943a944b4046a040,0x4121a9046a46a04a,0x4490416a4102fd10,0x40404064d409dd40,0xa94a943494014490,0xb4d1041214909fd,0x2790109fd1055d1,0x1055d10c4d201fc1,0x20404306c104040,0x4040ca01040ca04]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := decS stop_W 15 [0x71d708412370e1d7,0x74512371d0745123,0xbb1237084512ab70,0x370846123702a845,0x461230a2d74aa512,0x28c370841230a2d6,0x3708d94623707461,0x46123704c846aa12,0x370859741275d306,66]
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 322 [0x7ed40404ca0106a4,0x40add40490d01040,0x60d505040404070d,0xd4094390d0140404,0x20190190afd40370,0x174dbdd4204d4145,0xd10412169065d43a,0x201afd0104101021,74634368560268893,0x11ab950db912d4d1,0x711a10945cd21a15,0x2016a05010142121,0xa0a6e991e4d0906a,0xfc127fd36a351056,0x109bfd121093106a,0x93fc00936a30506a,0x30090fc15d350500,0x1fc102790107910,81382694104940498,0xa91d2331d2323202,0xd21a1511a30d50d1,0x1a1bfde4d1a17a6c,0xa105124212129ed1,0xa12120dfd2018ed1,0x1097cd20cb6e40d1,0x2052014212aed11a,0x3432023225d3bc25,0x3401a0d313090504,8508468]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := decS stop_W 13 [0x230d3d7451237cc7,0x3088451270ba7451,0x512e3d3074512e3d,0x25d7451237025d84,0x45127041d7451230,0x3701b745123701b8,0xd745e912340d7452,0x91205a74e91230e1,1134]
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 210 [0xbed40fdd4068cd0,0x3404034343050104,0x43a1213a2335d434,0x439cd43403190493,0x5091d43ced430ed,0x3218fd2105201023,0x5d23232025201091,0x99942413b1323234,0x59d946a590cd43bd,0x410993b02945946a,0x945915943bd96a42,0xb43a1213a46a46a5,0xd46a21cd45915943,0x1914121205046a84,0x159acd1591591949,0x5d146a41241d1594,0x75d16a421212efd7,0x46a94d46a2cd414,1249793]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := decS stop_W 14 [0x5950d746123050d7,0x745e9123cc741230,0x7c12049745a91230,0x30597467c1230745,0x7d957c1230747c12,0x2330d69757c12308,0x9745120b0d697451,0x46d06974512340d6,0x46230ca6974512]
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 72 [0x1010905107c12051,0x7c13a3ec1009a0d3,0x15107c1313151013,0x1013101310131013,0x7910101010101010,32]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := decS stop_W 14 [0x4e230745123024e7,0x974544e123074513,0x69e1d74523003d6,0x9745123054e74123,0x1205a697451205a6,0x9697d94623069746,0x45123cc697423085,0x1a069745120ba697,0x4564e123074512]
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 85 [0x14914914b1a9214b,72626045861299728,0x1205016a133a16a1,85909318875746832,0xa119149141010131,0x1013b13a1f4d3a13,1183765]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := decS stop_W 13 [0x3013d8452301b697,0x8a123013d748a512,0x3d841284d3013d74,0x56d230745126b301,0x4156d284d30748a1,0x1230748a12389d07,0x48a126b30799d48a,0x230ca748af912307,0x48a124a30748a1]
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 99 [0x920c9175d1214161,0x52052020090285d0,0xc6e5052052025050,0x2020202505252020,0x10101012020a924b,0x232320252013a25,0x1052102ffd085d01,288]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := decS stop_W 14 [0x2302a7fb48a12307,0x748a12300c748a1,0x8a123087d948a123,0xb3084126b84d3074,0xb5126b30745f9126,0x6b3075126b300c7f,0xc74126b305974612,0xd512049745120493,0x4c1d5120497420]
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 114 [0xe6e0120516cd6e10,0xe1010101020101,0x10130513a1385d15,0x3232092052021310,0x7203020271204210,0x9209232323202520,0x3009310109050900,0x312121b0d1316a31,65842]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := decS stop_W 16 [0x912049744b120496,0x745f91200949845a,0x949597461200949,0x8d95120094974120,0x949874512009498,0x45f2d12304985120,0x74e74512340d497,0x45dc123049845123,0x23049845184e2307,0x7451294e307458b1,279760379421]
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 152 [0x3f4d132315105103,0x2325d23620292401,0x3609215d09132320,0x45d232309510309,0x2121310503421232,0x5035d10e3210a10,72925181344911649,0x26ffd201072c914,0xa924b26a9124b202,0xa9124920210c9140,0x26c26010c9140a92,35322359502345]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := decS stop_W 14 [0x230498451230a4e7,0x7461275d30745bb1,0x30d3d8845123cc49,0xb84512b4e3074512,0x1266d07451230491,0x745c4e123074c95,0x1230e4e7451d4e23,0xe3c845a9d2308745,0x123005e7451230f4,69]
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 160 [0x1400920202012052,0xb0d25205201210c9,0x600e20242bc2b0d3,0x4105041305009202,0x925202110e0a1303,0x2109262b0d025915,0x1421949209210504,0xc12c1a93812159c9,0x710140513132c142,0xe010513101013131,0x51ab01c9101010f6,0x717a2b9131016101,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := decS stop_W 13 [0x2303c74515e12307,0x5e74523083c7457a,0x9512c0d074512302,0x230745135e23074c,0x45123045e7443d51,0x51230745123055e7,0x7c1d5123087465e,0x20b0d9b74575e123,1105]
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 123 [0x161210151015a2b9,0xd1323121616c1310,0x101313051e91c943,0x1010c20c13c93813,0x18910121e9141415,0x51312625fd12ca15,0x7101095171016090,72446891232657713,316698026668337]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := decS stop_W 14 [0x1a09b745123085e7,0x744b1b9d23074512,0x30c9d874536d2308,0x30744b1230097452,0x41230d7d644bf912,0x123009744b123087,0x95e651230098746,0xd7451230a5e75123,18541355184]
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 110 [81224261150247249,0x2724272161310202,0x20e0302328232823,0x1351016c107e3051,0x8c131710130e3105,0x6073136238c27c32,0x32831317ee907607,0x920e202020203686,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := decS stop_W 16 [0x6a05a745123076d7,0xd646123076d74512,0x6126a05a74123076,0x1a6a07412b5e3064,0xd864612330d64512,0xb461230ec8512330,0x3086d75b61230875,0x8846c5e123074612,0xd5e86d85b512306c,0x46e5e12307451230]
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 152 [0x232320920232052,0x202320520926c132,0x2323520232052325,0x365202326c132020,0x9092330e23202636,0x8a60e908a95d6208,83283612069879136,0x95d1010101279101,0x2510126310130513,0x510101510101016,322226867994881]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := decS stop_W 18 [0x301c845a912301c8,0xf5e12300984ac512,0x5984612301c09845,0x301c098412301c09,0x512301c0988d9512,0x65d745a91b2d2308,0x2d23009884123009,0x9746a9123009851b,0x2300959846a92300,0xd95a912300984a91,0x9875a912300988,0x5a91230e7d85a923,4787028408948]
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 272 [0x1b03129103053010,0xd70a5d20203a0708,0x92591592009209b5,0x905d240e09240e0,0x302901010c5d092,0x20202a5d0205102,0x90090090500902,0x7070202020205009,0x5d7b5d070e90b920,0x1012120200910fac,0x29a37e20d5d121c9,0x20200a050e6fd201,0x3205050e2606d5d0,0x2123251d1b103132,0xb23a5d2c0d23e5d1,0x1050121351d21b11,0x3f5d1093091b1009,0x1317123232151020,0x961d1b1031371020,0x9b5d7f5de5d1613e,0x1b1b910a1e93d5de,0x10150161de909109,0x19133a60e1191010,7148689]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := decS stop_W 16 [0x5a9230746a912307,0x2302c746a9230646,0x74a9123059745a9,0x5a92308745a97a23,0x974ac5123d0d084,0x3d0d0097406e1230,0x7523d0d00987462,0x623d0d0646523d0d,0x9884523d0d0874,0x123f3d0098ac5123,69]
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 183 [0x216171d315103130,0x13231616121c91c9,0x70ec0d160e42dc0d,0x71d32c0d153dc0d1,0x9616190e80e06d21,0x161315107c107c1c,0x713231612a0e1310,0x1421510592959171,0x521095925939294,0x27c3205232320232,0x3520e93737232320,0x2052023236324202,0x2134340437247e35,0x12291292c5d72139,0x29422929a2929a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := decS stop_W 15 [0x6d009745123f3d07,0x46f9123009845126,0x9d0985f912300988,0x51230d9d7451230d,0x97496d12300974,0x512304d0751a6d23,0x9884512c2d00974,0x461230f7d7651230,0xec0984612304d07,0x4612c2d009746123]
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 182 [0xeb0e4049a40419a,0x20102343843418c,0x91010a01230b0e29,0x19a1e9030c0e2972,0x29a19a139a1329a0,0x79a6369a23639a23,0x2421a11a25202363,0x2131328232d0e423,0x510610d0e2729201,0xa23262025261e913,0xa2520a1d20921a11,0xe0e0e24262321a11,0x20270e0208c0257,0x20280e3202020201,144419]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := decS stop_W 16 [0x23009746120095a7,0x874612300988d961,0x5123016e76123009,0x8597a3d512300974,0x512009e9d7123009,0xd009647b12300974,0x4512c0d009751202,0x987512306c0988,0x512c0d009875121a,0x98851b6d2300988,1893012016]
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 215 [0x92313290e123262,0x23632320232016d2,0x9102310501320503,0x5016126d30503212,0xe0ea1d2e5d32010,0x20c920526116d351,0x50362320320202c9,0x30f5d36050636d30,0xe3205218171481d,0x173686368763202a,0x4a0b907313438432,0xe972137061070107,0xe9320910931310a1,0x10717413736d26d1,0x160100a010a03135,0x29283d2121392f0e,74385]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := decS stop_W 16 [0x23024d614d612306,0xf9d74513026e661,0xd741230f9d646123,0x1236e30745123018,0xd597461230b0d745,0x1230b0d8841230b0,0x5a845f912305a845,0xf918c30746f91230,0x230746f2d1230746,0x5f9121a30847bf91,4]
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 116 [0x3ca1063510636510,0x7b627b1251062501,0x2009204348434813,0x1090090090092020,72595393050845216,0x2010209101042fc,0x92b1d46d10167e02,0x1012107946d01e17,1238058934304]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := decS stop_W 15 [0x2340d65f2d123087,0xca7461246d307461,0x123046e7461300ad,0x2307496d12308745,0x45123056e7461a6d,0x76e845dc12366e08,0x123086e745dc1230,0x6e0846134d230745,0x1230a6e8458b1239,0x468b12307458b]
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 120 [0x2062089171696101,0x9138181020162790,0x13a0513791369136,0x77e104121a901210,0x14ba9014b106a410,0x121013a051091212,0x1041214962102520,81426601682733182,0x21055d101510182d,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := decS stop_W 15 [0xb6e746124a30ec8,0x745c6e1230746123,0x3074d8746123074d,0x3d7fb6123087512,0x46a5d12307461230,0x21a30884a5d12306,0xe751d6e23087fb51,0x3028d74123003de6,0x6e84612ab3074512,18718204687]
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 109 [0x1201079251097e10,0x2013a0121212510,0x101060e90e901062,0x620791279106011e,0x1e921e901010a11e,0x510106161e916910,0xd221e13a101013a0,0x221e12365d2520f1,269489414]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := decS stop_W 15 [0x17e845bb12307e08,0x6bb1230745bb1230,0xec2a84627e123074,0x8612300c87461230,0x301ad75121a300c8,0x8845122ad3074512,0xa51230874512305a,0x47e7461237e307a,0x84128c30ec746123,933183500524]
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 186 [0x5010121d0a121690,94858308481978384,0xa7e0125101212101,0x2d0251790107901,72350205881704705,0xa1b9252023284281,0x5021421092621025,0x2301721050091230,0x90171717a2b961e9,72341304847237640,0xd1d12031e89c1d01,0xd0790c1d14a1c1d1,0x10d1d0d1d0e0d0d1,72342496668028944,1105266577]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := decS stop_W 15 [0x301ad7461230ec88,0x46123057e5a84612,0xd3074667e12305a8,0x4128c305a746122a,0x5a4c74612305a88,0x746163d23074123,0x187e2307461277e3,0x123cc64612308746,0x30ba7461202d0646,17938]
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 175 [0x10101010101b7e01,0x2342023620521010,0x9950092992020205,0x2020913211b10102,0x2092321025a15a25,0x6d2b1d2120212320,0x1d12305021c7e214,0x16d2301a1d21050b,0x11a212b1d23256d1,0xd2520d6d56d2121a,0x8906251e12301ecf,0x913dc13051279179,0xc320526365106208,0x6291d32032327]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := decS stop_W 16 [0x6aa1230746120ba6,0x2306463ad12307d9,0x84612306c8843ad1,0x121a30746121a308,0x84c76aa12308746,0x46aa123097e86123,0x85d3074a7e612307,0x98451230b7e74612,0xa308598412306c85,0x4121a305974121]
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 189 [0x91d306d1271e61e2,82861263253869410,0x3651016251051012,0x1010151010105136,82984610690040069,0x7a16123232325201,0xc81e10a1d1017a2,0x29d7e129256d10c2,0x1212292c1d63d295,0x5202121791518910,0x51e123dfd21b11b6,0x105c928c92881e62,0x501010510101010,0x20901336d1310905,0x3090109309509009,79369]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := decS stop_W 18 [0xdc6d747b1230c6d7,0xb5ad12307412304a,0xa308847b12308747,0x6512306ad645121,0x38dba74c7e1202d,0x88512306ad874512,0x48d30874512d7e30,0x945121a307ad8451,0x306c845121a306c8,0x12306c50d845121a,0xd8470d512306c845,0x7e30884512306cd6,282926]
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 181 [0x7101305150101010,0x1017214c10105131,0x1313638313601305,0xfa319119ba3a1949,0x1305171efaba19ba,0x51720104c2010130,0x1698a1091e18a691,0x2015101291e05017,0x305302070690323,0xa0701704c0305091,0x9299101010504a14,0xc91c983d173d4a19,0x910a1eb95bb91c91,0x2052020202019929,32]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := decS stop_W 15 [0xa0e6d7468d123087,0x51b6d21a30845121,0xe8945121a308ad84,0xd050d745121a30f7,0xd5123c0d084512c0,0x45123c0d0d6d8470,0x8e308841230808d7,0x451258d308845120,0x95d1b84518e12307,0x1288d301b8451230,0x4512328e01b845]
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 327) (nx := stop_x_7) (decH stop_P_8 198 [0xe1317101b1e31051,0x12101520b1ec1ee7,0xc531014202091010,0x1c1e31e90a15204,0x141c910998b99131,0x90512c9591391994,0x2171990a99141210,0x120f0e1691021691,0xa1ef7e1721720102,0x17520109125a2121,0x13a151013a172172,0x1010d1e11951913a,0xabc9efd14a159219,0x191091591d1e08e1,0x1205121c94212492,0xb414591949191412,97384481240]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26) ++ stop_d_8_27) ++ stop_d_8_28) ++ stop_d_8_29) ++ stop_d_8_30) ++ stop_d_8_31) ++ stop_d_8_32) ++ stop_d_8_33) ++ stop_d_8_34) ++ stop_d_8_35) ++ stop_d_8_36) ++ stop_d_8_37) ++ stop_d_8_38) ++ stop_d_8_39) ++ stop_d_8_40) ++ stop_d_8_41) ++ stop_d_8_42) ++ stop_d_8_43) ++ stop_d_8_44) ++ stop_d_8_45) ++ stop_d_8_46) ++ stop_d_8_47) ++ stop_d_8_48) ++ stop_d_8_49) ++ stop_d_8_50) ++ stop_d_8_51) ++ stop_d_8_52) ++ stop_d_8_53) ++ stop_d_8_54) ++ stop_d_8_55) ++ stop_d_8_56) ++ stop_d_8_57) ++ stop_d_8_58) ++ stop_d_8_59) ++ stop_d_8_60) ++ stop_d_8_61)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26) stop_l_8_27) stop_l_8_28) stop_l_8_29) stop_l_8_30) stop_l_8_31) stop_l_8_32) stop_l_8_33) stop_l_8_34) stop_l_8_35) stop_l_8_36) stop_l_8_37) stop_l_8_38) stop_l_8_39) stop_l_8_40) stop_l_8_41) stop_l_8_42) stop_l_8_43) stop_l_8_44) stop_l_8_45) stop_l_8_46) stop_l_8_47) stop_l_8_48) stop_l_8_49) stop_l_8_50) stop_l_8_51) stop_l_8_52) stop_l_8_53) stop_l_8_54) stop_l_8_55) stop_l_8_56) stop_l_8_57) stop_l_8_58) stop_l_8_59) stop_l_8_60) stop_l_8_61)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 928 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[155,127,129,109,154,65,25,84,140,59,111,128,75,158,58,15],[78,119,121,94,63,93,151,126,96,5,11,101,138,14,136,66],[108,49,13,124,86,24,87,55,9,85,28,56,134,4,21,26],[7,37,148,74,170,3,12,659,139,79,18,22,19,52,97,174],[1,6,163,62,72,73,173,576,625,654,655,790,894,895,57,105],[1052,67,83,23,683,693,122,46,38,45,17,53,274,577,657,717],[71,168,112,787,788,120,1076,39,177,197,201,77,235,236,89,258],[272,273,280,281,291,292,297,338,342,371,379,382,391,392,393,394],[425,426,460,465,466,471,472,475,480,482,484,487,490,491,492,496],[514,528,534,547,553,573,575,658,663,667,682,692,714,715,716,720],[734,735,737,738,739,740,741,742,743,748,755,764,769,773,776,795],[800,809,810,141,100,844,845,846,847,848,849,88,871,879,888,890],[909,928,939,951,952,959,960,965,966,967,970,973,996,1016,1031,1036],[76,1075,41,43,48,179,180,181,182,183,185,186,187,188,189,190],[191,8,194,196,199,200,10,203,205,206,207,209,212,82,214,215],[216,80,220,221,222,223,224,226,227,228,229,230,231,232,233,237],[238,16,240,241,242,243,244,247,248,249,251,252,253,254,255,256],[261,262,263,264,265,267,269,270,271,276,278,279,283,286,289,290],[294,296,298,301,20,304,91,306,307,308,309,310,311,312,313,314],[315,316,317,318,319,320,321,322,323,324,327,331,333,334,336,337],[340,341,343,345,346,347,348,351,352,353,354,355,357,358,359,361],[362,99,363,364,365,366,367,368,369,370,374,375,376,377,378,380],[381,386,115,395,396,397,399,401,403,404,405,27,406,407,408,409],[410,411,413,416,418,421,423,424,427,429,430,431,432,433,434,435],[436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451],[452,453,454,455,456,457,458,459,461,463,464,469,470,474,477,478],[479,481,483,486,489,493,495,497,498,499,500,501,503,504,505,507],[508,511,512,516,517,519,520,521,522,523,524,525,526,527,531,532],[533,536,537,538,539,540,541,542,544,550,555,557,559,560,567,568],[569,570,571,572,578,579,580,581,582,583,584,585,586,587,588,590],[591,592,593,594,595,596,597,598,602,603,604,605,606,607,608,609],[610,611,612,613,615,616,618,619,620,621,622,623,624,626,627,628],[629,631,632,633,634,635,637,638,641,642,643,644,645,646,647,648],[649,650,651,652,653,661,662,666,668,669,670,671,676,677,681,684],[685,686,687,688,689,690,691,694,695,704,705,706,707,708,709,710],[711,712,713,718,721,722,723,724,725,726,727,728,729,733,736,744],[745,746,747,751,754,757,758,759,762,763,171,765,767,768,770,771],[772,774,775,778,781,782,783,784,785,786,789,44,791,792,793,794],[796,797,798,799,804,805,807,808,811,812,813,815,816,817,818,819],[820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835],[836,837,838,30,839,840,841,842,843,850,851,853,855,857,859,861],[864,865,869,873,874,876,64,882,884,886,887,889,891,893,896,898],[900,903,905,906,907,908,910,912,915,916,918,919,920,921,922,924],[153,925,926,927,929,930,932,933,934,935,936,937,938,940,942,943],[944,945,946,34,947,950,955,956,958,962,963,964,969,60,971,972],[35,974,975,976,977,978,979,36,980,981,982,984,987,988,989,990],[991,992,993,994,995,997,998,999,1001,1002,68,1007,1010,1011,1014,1015],[1017,1020,1024,1028,1030,1032,1035,1039,1040,1041,1046,1047,1048,1053,1054,1055],[1056,1057,1059,1060,1061,1062,1063,1064,106,1069,1070,1071,1072,1073,1074,1077],[40,1083,1084,1085,1086,1087,1088,1091,1092,1093,1095,1096,1097,107,178,184],[192,193,195,198,202,204,208,210,211,213,217,218,219,225,234,239],[245,246,250,257,259,260,266,268,275,277,282,284,285,287,288,293],[295,299,300,302,303,305,325,326,328,329,330,332,335,339,344,349],[350,356,360,372,373,383,384,385,387,388,389,390,398,400,402,412],[414,415,417,419,420,422,428,462,467,468,473,476,485,488,494,502],[506,509,510,513,515,518,529,530,535,543,545,546,548,549,551,552],[554,556,558,561,562,563,564,565,566,574,589,599,600,601,614,617],[630,636,639,640,656,660,664,665,672,673,674,675,678,679,680,696],[697,698,699,700,701,702,703,118,719,730,731,732,749,750,752,753],[756,760,761,766,777,779,780,51,801,802,803,806,814,29,852,854],[856,858,50,860,862,863,54,866,867,868,870,872,875,877,878,880],[881,883,885,892,897,899,901,902,904,31,911,32,33,913,914,917],[923,931,941,948,949,953,954,957,961,968,983,985,986,1000,1003,1004],[1005,1006,1008,1009,1012,1013,1018,1019,1021,1022,1023,1025,1026,1027,1029,69],[1033,1034,1037,1038,1042,1043,1044,1045,1049,1050,1051,104,1058,1065,1066,1067],[1068,1078,1079,1080,1081,1082,1089,1090,1094,1098,1099,1100,1101,42,1102,1103],[1104]]
def stop_d_9_0 : List (List Nat) := decS stop_W 9 [0x3001d74538e12307,0xb8451230a1d74512,0x12303a84512303ac,0x85b4512303a84c95,0x3aca84512303a09,0x4512303a2b845123]
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 249 [0xd01010803012603a,72347869504123889,0x2b8d0cb3acb25d0f,0xf8db8d0e8dd8dc8d,0x590ab94b1594b09d,0x5a0f1d496d0f5901,0xb90a03a159849859,0x90a04905905a19d0,0x29d0b90ab90ab90b,0x4959d59049d5a39d,0x980d20926495969d,0x47b04292b91242b,0xb19da19d1940a96a,0x6a0425b96aab2507,0x95a0b9055979d5ab,0xa0b95190959194b5,0xb942519d989d0505,0x104040a19a956a50,0x5900a19d9194b40,0x9260b97d0f20404,0xb912421262b980d2,0x6fab98d0ffab9292,0xb9299db92b9542fa,0xb6ac8dfa3fa2b964,0xb9ab6a2b96fa6b9a,194688678]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 9 [0x3a2a845124a303a8,0x46512303a8451230,0x303a5974612303a7,0x88d94512303a8412,0x512303a84512303a,0x4512303a3b8ea4]
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 317 [0xab98a9d0f8b8a68a,0x68a6b95a4d8d8a38,0xdb942b925b98a68a,0xb902d80db980d2a9,0x9095964cb9ad0f59,0x5a2c9db9059b9d55,0x65ae8d59359b9659,0xd5ab94264cd9d659,0x6a0ab6a043900912,0x91a29d040bd0f6a0,0x6aab01a091a091a0,0x6aab0ab0426ab942,0x90096a459e9d6aab,0x39d01cd0f06a0123,0xd01a091a091a091a,0xab012d02d26a2f9,0x2a5a0ab1ad6a0ad,0xb2adb49d05a0129a,0x59025a280d0db2ad,0x59b9059d595a0b90,0x6592b592bb90dd0f,0xd0f05a05902adb90,0x92b90f1d793fd0fe,0x5a6a22d6a3ad5ab,0x490101030326904a,0xb904a794a794a69d,0x5a05902592b92b92,0xaf8d59359b94ad59,0x940e0f59b90595a6,0xa6adc46590959b95,0xad5a25a6ab955925,0x26a5a6aea6a5a6a5,0xea5a6a5a25a6a26a,0xa09dea3ea411d4a9,0x6c45aea21dea21d5,0xa6a5a6a5a6c411d4,5]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 10 [0x21d30745b5d12307,0xa84512c5d3074512,0x9aca8451223d309,0x4512309a2b845123,0x9a2a845124a309a8,0x46512309a8451230,18809555367]
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 209 [0xad6ad30936191219,0x319311e0f1981917,0x2e0f010108010619,0xadaad9ad28ad3e0f,0x19619dadcad8ad0b,0x911981904e0f191,0x29fad99ead429429,0x420c092192024494,0x1bd41c0bd4219252,0x260920c1920c22bd,0xfa0c1940c2424209,0x41c9ad4346423bd4,0xc8a1948a641c4648,0xc424bd46aad4340,0xd4194544c0c19414,0x946bad434146425b,0x910983090434099,0x1c41c41a41940983,0x6ad0912390939094,0xead0915e0f098090,894186895327770]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 9 [0x9a5974512309a2c8,0x4517a2309a841230,0xa33d8d94512309a8,0x512309a884512309,0xa3b8ea4512309a84,0x1237060d84512309,69]
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 224 [0x2424094209201920,0x29a2aa92a99091c4,0xbfad2a12a07ad2a1,0x42d9929920c2992d,0x2292292009219202,0x27921c26bd429229,0xb4142b4043459424,0x4642b2c591942b12,0x1920479429945419,0x242591c7bd420920,0x1929329196e0f794,0x6909949942424279,0x9379079320326979,0xb424a79497937917,0xd9932d4242429b49,0x9cad43459424242,0x29948bd591941414,0x4994ea8414ea9bd4,0x99421ddad434ea99,0xbd72762721976272,216673277738]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 10 [0xd69845e9123060d8,0x3060d49845123060,0x746123060d74512,0x12398d074512d2d3,0x23074531d1230745,0x45180d2307451b8d,296658340760]
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 214 [0x1961932402126212,0x4212026214232321,0x1390932424241cbd,0x3913913910139139,0x26dbd563a63a142,0x5418e0f58517e0f5,0xcd42fbd99ebd426,0xcd069e0f01010806,0x520263a63a52d061,0xd362cd32ca325202,0x828316cd5cd4cd3c,0x662d3121ae0f313,0xce0fbe0f01010806,0x904963a63a90d7cd,0xcd9cd8cd54905955,0x49de0f590491bcda,0xf202ccd16105962d,0xcd27272892196ee0,0x2dcd0b2126262098,0x82d72dfcdecd2121,7]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 8 [0xb969845e91230b98,0x5123049b98451230,0x99b84c951230b984,0x1236a0b98451230b,0xb9845123009b9845,73732656]
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 220 [0x2329923202625202,0xd212120b27c099cd,0x262619fe0f219331,0xa230dd212120b209,0x60f0f2023acd232c,0x2cbbcd2429924202,0x2dd212121dd0b209,0x23da194da4a2d92d,0xf0f0b4ad0bda10b0,0xd27bda7bda7bda11,0xdd0b210b10b92d72,0x26192f0f21910b13,0x963f0f2191212121,0x124dd121219dbd21,0x545f0f4f0f0a4212,0x2cd0a1cd190a540a,0xd46dd5dd21d90a10,0x2d20ad90ad921231,0x409c2db2d121a2d8,0x90b0910b10233902,0x3909390916f0f0b0,0x217dd0b210b23909,289]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 11 [0x30b92c8461230b97,0x9841230b95974512,0x230b9884517a230b,0x1d7451248e307451,0x749c12306451230f,0x2300acb8451230fc,0x4c9512300a8451]
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 295 [0xb0903cd390ebd09,0x939ccd0917f0f09,0x2d128dd0b2390939,0xf20b9ddd2d12139b,0x912121091260b8f0,0xa104cd9a0fbd2a10,0x9f0f202129a2a9a2,0x12add12105cd2026,0x93bf0faf0f693212,0x31dcddbdd27962d6,0x26cd36900cd69212,0x79697916917cd069,0x603a12d2dc2d1269,0x1940425010105010,0xacf0f19101080106,0xedfddedd2ddd0193,0x3903a2ed1edddd00,0xed395ed4ed0803ed,0x9ed0188ed397ed86,0xc9054955903a8aed,0x859e94a159015969,0xed0c96903a159849,0x90ded49ced590e9b,0x69c969c969e90c96,0xfde9fedeed06959,0xdf0f204959490590,0x1262c95c209260c9,0x37b03292c93ed5c2,0xef0ff90f905bf90,0xa8cda0da8cbedda3,0x2f9c9f95b0a908cd,0xf93591fdf95bf903]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 9 [0xa0985b4512300a8,0x512300aca8451230,0xa84512300a2b84,0x12300a2a845124a3,0xa746512300a845,0x412300a59746123]
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 279 [0xced594ede90c9059,0x59059c9ff0f59e90,0xf0e90c9059065909,0x92c9d9504101f001,0xe9f922df92fde90c,73725828357819792,0x4bd90d94bded4901,0x6e90c92c92e90590,0xc96ed5c2c95c2092,0x6faf9201ffac9292,0xc924fdc923fdf9fa,0x6c95bf96eddfa4fa,0x95bf96c95bf926fa,0xa301f8bfdd8a48ac,0x8a6c97ed5c8a6c98,0x9e932c925fdc98a6,0x95ce2d3c95c26fdc,0x95964ce9401f59c,0x59e928fdc927fd59,0xede9596c960ed594,0xe9c9e9264c6d9d68,0xa95bf90339009f2d,0x1a090091aeed0930,0x5b032f9c932f95b0,0x93599fdf95bf95b0,0xdb501f01239009f,0x1a090091afed091,0x5b0f2de2d2f92afd,0xb1a05b0cfdf9bfd0,0x2ae90129a02ae905,0x25c0db2a02adb0fd,745]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 9 [0xa88d94512300a8,0xea4512300a845123,0xd3074512300a3b8,0x745123bc0745129,0x394d079845e2d123,0x451230cb7984512]
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 268 [0x59e909ede90c9059,0x592b592b059c924a,0x1f0e90590dfdc906,0x3c92c9304a792c60,0x90790a93f93f93a9,0x794a03010aed3036,0x930590232304a790,0x9e9f9a9c91ed5945,0x9359c9701f59f905,0x92e9f9dcc9659095,0xf9ffde92e9f9efdc,0x2f92f9e9f9eaf9e9,0xea4eae9f9e92e9f9,0x21de9f9a9311d2ed,0xe96c311d3e9ea3ea,0xe53ae9f93f9e93,0x12cb19565120e10e,0xe4242541801f585,0x1061950e4240e993,0xe60e901f0101080,0xe0b0ea0e90e280e7,0x29a0d3ad0ec0e80,0x9329ca3295290353,0x3136313631363134,0x3103d01ef0ee0e36,0x9a01f2030913838,0x1209b01f21323230,215587825202]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 9 [0x2307984512370798,0x4512306979845e91,0x3079845123049798,0x51230799b84c9512,0x798451236a07984,0x23079a4d85b45123,1105]
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 172 [0x6292292292292cb2,0x31e326b221e311e2,0x52313d2351e41e2,0x2620327c0237c192,0x23209263000e2009,0x2922922922921923,0xd2371e2326b261e3,0x3da360e0354da323,0x36b38cdac01f3da8,0x2320920d01f203a9,0x9e01f20323010e,0x92292292292020e2,0x93232d926b281e32,0x1f5913130930345,0x3d932365909593f,0x3232320920011f2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := decS stop_W 9 [0x3079845123009798,0x1230ca798451223d,0x798451230792b845,0x230792a845124a30,0x7974651230798451,0x51230792c8461230,4]
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 193 [0x54d954211f111fd9,0xd919120ad970e0d9,0x323d949d91d91d94,0x3d24bd92ca3ca232,0xd33d323291e323d1,0xa1e3236263d53d43,0x6312626c1eb1e36b,0xfa1311f313232092,0x13690e34fa32d1e3,0x48a36b36fa3836b3,0x8a318a411f3a0e8a,0x4c1511f3132e1e36,0x136b0e345932f1e3,0x9830930342036593,0x321a091a0931a6b0,0x30e0936b02e32ca,0x91091a0939123909,0x3212e321a090e0e0,0x23230932a936b33d,3]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := decS stop_W 10 [0x2307984123059797,0xd94512307984517a,0x87984512307933d8,0xa451230798451230,0xd307451230793b8e,0x4512358e074512d8,300258763527]
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 176 [0xa9129a2a040e2a6b,0xb2a3096bf0e2a12a,0x32e32322e243d32d,0x2b01e3130345936b,0x3253d3632b2c592c,0x2e32a0d62e52e42e,0x94a794a3232596b7,0x3794a03d313050e7,0x45963d34a793282e,0x611f59131309c0e3,0x313ea92e32ca38bd,0xd0e34ea323ca3ea8,0xfa9056514853a3ea,0x848a92541811f711,0x1a9010619a2e42a9,0x5a902a90408911f0,0x9838a96a91b2e328,0xa91a11fa91a93a]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := decS stop_W 9 [0x51230745168e2307,0xb84512370db84f8d,0x3069db845e91230d,0x845123049db84512,0x9db8451236a0db,0x4517a230db845123]
set_option maxHeartbeats 0 in
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 163 [0x90d0108301260a9,0x43c2e4a93a9b11f,0x30c11fa981540353,0x921989a9219891a9,0x7a89212619c2e278,0x2373d23e2ed2e212,0xa920324240282520,0xa920423232321982,0x24242414aa2420aa,0x3242421982a92194,0x954d9a94d9142418,0x4d94234d940b2e4d,0x282a920283d173d,830677795]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_13 : List (List Nat) := decS stop_W 11 [0xb1d3074512308db8,0x645123009d74512,0x74513000d6451993,0x23019d74512d1230,0x8984512370898451,0x2308969845e91230,0x45123089498451]
set_option maxHeartbeats 0 in
theorem stop_l_9_13 : LevelN true stop_T 9 stop_d_9_13 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 286 [0xa2e79a9379a9379,0xa83d34a793243793,0x5651f2e589d3a53,0x24219565851d11f5,0x3e23e4213e9903e4,72347869504947171,0x3a52d052d253e196,0x93e83e73e63e63a6,0xe16d3ec3eb3ea3e1,0x4e24e14e04ef3ee3,0xe74e64e3a54e44e3,0xc3a2c3aa4e194e84,0xe32ca32520252022,0xc4e30936212621b4,0x138283193de4ed4e,0x8010603a363122c,0xf4e090d022e90d01,0xe21909e11f20290d,0x2620919728964e63,0x2121205e1b212627,0x3e27b3da3d215e49,0x92320209252074e7,0x212121b27c092299,0x209219f11f219349,0xe249212121b20926,0x2323219ca2384e83,0x2092cb0920021f20,0x235e492121225e1b,0xd24229992494e93e,5062083]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_14 : List (List Nat) := decS stop_W 9 [0x899b84c951230898,0x51236a0898451230,0x897451230890984,0x51230892a75124a3,0x2308974651230898,0x451230892c8461]
set_option maxHeartbeats 0 in
theorem stop_l_9_14 : LevelN true stop_T 9 stop_d_9_14 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 268 [0x23daa3e1da1024da,0x121f1b8b1bda11b0,0x918cda8cda8cda19,0xb211b11bc3da3d21,0x1f21911be3d145e1,0xe255e12120921922,0x21912121219121b3,0x1c3e20f2e2190926,0x65e1249209261912,0x91d94bd94b421212,0x3e04954d921275e4,0x910b4e49d3e14915,0xb3d21914bd94bd91,0x68a149f3d1491d3d,0x604d85e12168a68a,0x4d1264c64c6295e1,0x309e3e1091024091,0x1f1b091b0911b102,0x1a091a091a091a32,0x121a5e1b211b2091,0xe3909003e091224d,0x90c4e09a4e1092f3,0x91a091a421f091b0,0x2b5e1b2091a091a0,0x14d04d121212f3d1,0x1bc5e54d44d34d12,0x2109120921b521f2,0x2122912104e2d5e1,289]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_15 : List (List Nat) := decS stop_W 10 [0x2308984123089597,0x8d9512308974517a,0x2308987451230898,0x8e07451244d30751,0x4529d12307451237,0x370eb845188e2307,17682]
set_option maxHeartbeats 0 in
theorem stop_l_9_15 : LevelN true stop_T 9 stop_d_9_15 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 214 [0x4e12a1013e2a1091,0xb2adb2adb0d4e2a1,0xd124e264d12a91d,0x22910e4e2a0d092a,0x27912e5e12120926,0xb102b34e123e2b49,0x1261612c2b2c2b12,0x49794a794a17934d,0x1491033e79212f5e,0xf4e049293d34944e,0x124914a794a794a1,0x4a794a1244d14912,0x916e12124906e279,0x907954e6943e7914,0x4d121e3d24a794a7,0x26e513a64d1254d2,0xa46e36e1621f5021,0x252023a10101013,0x18101013a56e152,0x2197721f21970101,0x66e727619272026e,13541797490]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_16 : List (List Nat) := decS stop_W 11 [0x69eb845e91230eb8,0x5123049eb8451230,0x308eb7461230eb74,0x8e74598e12307512,0x1da394d07451230a,0x37084612394d0745,0x51da230698451da2,4]
set_option maxHeartbeats 0 in
theorem stop_l_9_16 : LevelN true stop_T 9 stop_d_9_16 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 181 [0xf213242402125212,0x2142323232191821,0xe42420252021921f,0x932424296e414186,0x21f181056e1036e0,0x79b21f74d142109a,0x27912a6e3790146e,0x10101009260274d1,0x1012181010092190,0x92391050b6e61610,0xc21f180101293200,0xd6e4c6e212621010,0x72525f6ee6e21212,0xe2021942707e2892,0xe23ca27e24212417,271159]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_17 : List (List Nat) := decS stop_W 11 [0x36a08451da2309b8,0x451da30ca7451da2,0x3010d745164d2307,0x845154d23074512,0x61da23074651da23,0x597451da2302c84,0x517ada230841da23,4]
set_option maxHeartbeats 0 in
theorem stop_l_9_17 : LevelN true stop_T 9 stop_d_9_17 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 213 [0x47e1212142424212,0x1601216160142424,0x101080606060684d,0xe67e57ee21fd21f0,0x1283821360506777,0x2526f21f213194d3,0xe97e87e365325325,0x16e7ed7ec7eb7ea7,0x1f404915137e407e,0x9f7e1610494d4903,0x1497e3457e043943,0x98339131f4398339,0xd394213903941413,0x1fa7e87e3967e084,0xd4213921f7e39823,0x391331f2060162a4,0xa19a13914b7e2024,0x621c7e9a019a1219,0x1d7e20431f262021,3440824585746]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_18 : List (List Nat) := decS stop_W 11 [0xe12307451da23088,0x6451c8e230745b8,0x5116d2307406d123,0xe0d845130cbe0d74,0x3009e0d84c951230,0x74651230e0d84512,0xe0d597461230e0d,16675]
set_option maxHeartbeats 0 in
theorem stop_l_9_18 : LevelN true stop_T 9 stop_d_9_18 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 176 [0x531f94d693124269,0x9b1236916921631f,0x7e369377e0692169,0x8060612a4d16910e,0x10806063b4d01010,0x18e108064731f010,0x1016828e10831f86,75238795548078096,0x1950b6e1048e38e1,0x4041918307b1940,0x94041918e100a191,0x3010830439404041,0x39410439a31f408,0x391c31fb31f08039,0xd31f01401401038e,72508465109115137]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_19 : List (List Nat) := decS stop_W 12 [0x3d1d6451230e0d88,0x74559d123074512,0x12370cb84512d8e3,0xcb7451230cb69845,0x461230cb745f9130,0x1230697451270697,0x3707451292370845,282921]
set_option maxHeartbeats 0 in
theorem stop_l_9_19 : LevelN true stop_T 9 stop_d_9_19 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 211 [0xb4d693f31fe31f0,0x8e1028e106906901,0xe558e13a10101694,0x620926209278e168,0x88e162062052521,72480910328465702,0x72762717e58e2197,0x6e327252a8e7298e,0x132368e21930219c,0x911ac4d16063016,0x1f181088e139178e,0xc4d142101293204,0x6193030d4d198901,0x23030ec19103b010,0xd8e7c8eb8e241d70,0xe19e09ef8e2e8e72,0x2759e49e39e29c29,0x141d19727141f289,0x99e089e9c79e69e0,0xce9ed9ec9eb9ea9e,0xc0441f341f241f29,11467241]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_20 : List (List Nat) := decS stop_W 12 [0x123700b845129306,0x300b64513700b745,0x497452370497451,0x7439512370845123,0x4391230643912370,0x3e8e0741237022d7,0xfa451237084512]
set_option maxHeartbeats 0 in
theorem stop_l_9_20 : LevelN true stop_T 9 stop_d_9_20 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 241 [0x63ae2ae09c1ae06,0xe7ae06ae9c5ae4ae,0x41f219aae9ae9c8a,0x2bae7041d2197265,0x641f19727272cae7,0x1eaedae01972641d,0x72be1be0befae010,0x3be10111e190191,0x801060cb45051901,0x4250ba0cbfc010ba,0xa0dae469eb8e1940,0xa896be5be04be307,0x328972897a7be07,0x8937741f897a897a,0xa0eaebae79ec8e19,0x89bbeabe9be8be07,0xedbe2892841fcbe0,0xd19a41f89941f0eb,0x905e821e190dcdab,0xfbe08098ed6e66e1,0x4ce3ce82ce1ce0ce,0xa88ce7ce016ce5ce,0x189ed8e19707a807,0x1907bceace9ce010,0x710d00d01080106,0x7099e719b41f7197,0x7000d7051d708be,484986381527]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_21 : List (List Nat) := decS stop_W 12 [0xa512306fa5123707,0x701974512370198f,0x1964512301975123,0x745e92370751230,0xc9512370845e9127,0x2709b74c95127074,75945397482577]
set_option maxHeartbeats 0 in
theorem stop_l_9_21 : LevelN true stop_T 9 stop_d_9_21 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 350 [0xbe01a9ee8ec41f19,0xdcce10d51d019be4,86097876783400932,0x727ebf4d0719dce1,0xe197e41f89d41f70,0xabe5be0fae7b9ef8,0xf4dece051d709ce7,0xb7020de72fce705d,0x51d192de7bb1de7b,0xb0051f2f41f05d01,0x9e09e19251f151fb,0xbbbbe6be00becaec,0x4904de2bb3de0ace,92728452186052873,92728920677569015,0xd1971978498551f7,0x49d2e19741e190ec,0x7e6e1976e719715e,0xb0d49015d7075de0,0xe9de8de7de706de7,0xd70dde70cdebdead,0xbbede7bbc0d49025,0x5d751f19651ffde7,0xa51f951f851fb0d1,0x51fbbc0d25d0b51f,0x190fcdbbd19d51fc,0xa8ef6ee2e19bb51e,0xebb2ee1ee0bb0ee0,0xeebb06ee5ee4ee3e,0x2932405058ee0197,0x51f0335d9ee02932,0x9361d08955d045de,0x3b07a890101ae7b1,0x89505050ee5de010,0x903257897a354307,0xd19319537aee57a8,0x19e193a3d8903072,0x1f897a8951be3d9e,0x97a3deececce30f5,0x7a89365d897a8938,0xdee89cee010bee89,0xee07011930301019,0x707eb0fee89e]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_22 : List (List Nat) := decS stop_W 8 [0x3700985b45123708,0x7084512700974512,0x512370ca845f9123,0x2b8432d51237084,0x45124a3708451237]
set_option maxHeartbeats 0 in
theorem stop_l_9_22 : LevelN true stop_T 9 stop_d_9_22 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 281 [0xbe702ae7190fe719,0xb50701fe5015d70f,0x707272fe0519707e,0x40103ae0a1975894,0x50b0d49010100ce,0x1954070705050505,0x7261f161f061f3fe,0x61d585d75d0754fe,0x197197895895fe70,0xd73d19713d19082d,0x52be7e9e29e197b3,0xe4d70bce7cbe7be0,0xa5d7095d05df4d71,0xe5dd5d70c5d70b5d,0x21ce36fe21262f5d,0x795d231ee6de2121,0xfe21927277fe2892,0xe722ce7276279fe8,0x276206d72735d22e,0x272723ee72789789,0x570461f361f72297,0xfa262fa272afe727,0x8947639e73789262,0x7897894344ee4de7,0x292292628a2628a2,0x72661f561f73727,0xce3cedbe747649e7,0x72bfe74347257def,365]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_23 : List (List Nat) := decS stop_W 8 [0x3702a8fb45123708,0x845123700c84512,0x7461237074651237,0x4512370841237059,4746533439705]
set_option maxHeartbeats 0 in
theorem stop_l_9_23 : LevelN true stop_T 9 stop_d_9_23 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 327 [0x7028de724ce72762,0x2027cfe2027761f2,0x1f7229efe77a7dfe,0xf707ffe570961f86,0x2625926259272000,0x7659e7372727100f,0x49de0de5ceebe799,0x627276270226d743,0x3272ade726ce727,0x2989229892009239,0xa890104ae3902932,0x895eebde010ba07,0x8972897a34a5d089,0x897a897a0437a032,0x200923908937200f,0xae39029229229229,0x1300fa61f03be105,0xb5d0896eecde0dce,0x6d16d2892400f06d,0xf89500f36d07a02,0xa90707a700f07a60,0x106ae9a0297202a2,0x7c5d45d7eedde010,0x72727205928b46d0,0x707ae7019729800f,0xd0900f7025d707ce,0xd7056d70d5d70755,0xfb61f02292707036,0x9389372761d03a00,0x9232732079269078,0x108ce30108ae6902,0x5de5d030c0d49010,0x307046d7023237f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_24 : List (List Nat) := decS stop_W 9 [0x3703b8ea45123708,0x9745e92306974512,0x9e91230845e91204,0x845e91230ca845f,0x2302b8432d5e9123,0x45e9124a30845e91]
set_option maxHeartbeats 0 in
theorem stop_l_9_24 : LevelN true stop_T 9 stop_d_9_24 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 206 [0xd5981da981d5971d,0x727dc3dc781da971,0xe789999aef9e7329,0x61fc61f7072ede1d,0xf757072789434d,0xd00fc00f7072789b,0x7897078978972972,0xda991dea71d78972,0x36c791da971dea91,0x78999aae0ae7376c,0x9107897434fde2de,0x329322932010401,0x602020252023505,0x620205e00f27c231,0x2132302035d24012,0x1353134229312026,0x1383434263fa2403,0x1343423638a32294,50533203]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_25 : List (List Nat) := decS stop_W 10 [0x302a8fb45e912308,0x5e912300c845e912,0x12307465e9123084,0x84e9123059746e9,0x9123088d945e9123,0xd745f8e1230745e,72426245]
set_option maxHeartbeats 0 in
theorem stop_l_9_25 : LevelN true stop_T 9 stop_d_9_25 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 237 [0xf33c3521212032,0x1f4031353134229f,0x20234342363593e6,0x2932030232412621,0xc08303c353042932,0x2932009239023103,0x301239010f02932,0x3c3a1d01010803c,0xd0293202a2a9023c,0x2b1d01030129a45,0x7c329110f3232303,0x53010303035355d0,0x3053130305432293,0x6023030303230302,0x1260293229320092,0x6509565350108030,0x10f304015820d515,0x93499939903031d2,0xb1da1d361d54]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_26 : List (List Nat) := decS stop_W 10 [0x303b8ea45e912308,0x984512370745e912,0xe3069845109e2306,0x845e912307451219,0xe6d7429e5123069,0x9e45123069845123,76399183423875]
set_option maxHeartbeats 0 in
theorem stop_l_9_26 : LevelN true stop_T 9 stop_d_9_26 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 131 [0x343429323a935934,0x9329353131303138,0xa93ea34138313039,74212641225651252,0x19707eb07a10d00d,0x7c3230206232312,0x38919350103c0305,0x801061930193130,0xec303193030ec191,0x1930313d4d193019,48]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_27 : List (List Nat) := decS stop_W 10 [0x3049697457c12307,0x6984512049697452,0x512306984c951230,0x98451230096985b4,0x30ca69845f912306,0x432d512306984512,4746526495416]
set_option maxHeartbeats 0 in
theorem stop_l_9_27 : LevelN true stop_T 9 stop_d_9_27 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 215 [0x309490300dd19319,0x19349193ca190936,0x9013310fd4d0327e,0x3631349030ca3014,0x10f353120d313631,0x383166d610f510f4,0x9ee04198ee030138,0x329322932310f0aa,0x1937a303b3891930,0x3192fe3030319350,0x191fe5035019710f,0x9490401340400aeb,0x303519ca43503231,0x810f202310601262,0xf21923126210603,0x13276d3230a10f91,0x1f61f31323120262,0x3fa3632353229303,909520296556599]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_28 : List (List Nat) := decS stop_W 9 [0x3069845124a30698,0x51230692a8fb4512,0x6984512300c6984,0x7461230697465123,0x1230698412305969,0x4512308698d945]
set_option maxHeartbeats 0 in
theorem stop_l_9_28 : LevelN true stop_T 9 stop_d_9_28 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 215 [0x30071f313738a363,0x3234325323229231,0x10f303171f212120,0x31271f31c10f33bb,0x7359363235322930,0x1212034323100f23,0x300933932323262,0x32293233b833b083,0x39033bd10f30329,0xf010fb0801039009,0xe10f029322932410,0x903b386d03b0376d,0x510f010109a02a0a,0x8b96d0302932303b,0xd3010610f3130593,0x9329f10f32323220,0x35301086d020f301,0x322966d313079369,0x96d3032323120f0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_29 : List (List Nat) := decS stop_W 10 [0x693b8ea451230698,0x123013d498451230,0x9845156d23049845,0x2304984512389d04,0x648a123049748a51,0x284d3049748a1230,75944421877569]
set_option maxHeartbeats 0 in
theorem stop_l_9_29 : LevelN true stop_T 9 stop_d_9_29 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 242 [0x1303138373593a93,0x32932381d371f313,0x30220f303532ca34,0x323ca32329313831,0x6234391d373ea3a9,0x471f420f320f2020,0x2294620f2592520f,0x2120242525292294,0x2424242820f720f4,0x2424241920f40206,0x9424ba0320f4d0d4,0xd0d040405aa09949,0xba920f720f420f0,0x29422942b20fa20f,0xdcbd05040425050,0xd25e861ed0d01ddd,0x505080505086ed0,0x20fe20f8d20fc20f,0xf230f01130f030ff,0x8ba520f0a908330,0x42ba430f0101820f,0x90604240ba50ba29,0x2942fc0108010600,1077946690]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_30 : List (List Nat) := decS stop_W 10 [0x49899d451230498,0x45126b30745126b3,0x499b74c95120497,0x9745126a04974512,0x9123049845120094,0x9845123049ca845f,288523100932]
set_option maxHeartbeats 0 in
theorem stop_l_9_30 : LevelN true stop_T 9 stop_d_9_30 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 282 [0x401a20f4045948b4,0x54054029424242fc,0xf4041620f4a6d404,0x242942040430fb20,0x4904040404540504,0xdda6d46490946409,0xe499949971ea6d02,0x45405414996e435,0x9140146464145454,0x530f014848414014,0x30f40730f630f404,0x895449040930f998,0x3092da30f4baaa5,0x3aaba3a30f3c3daa,0xaabaaa3b30f5baaa,0x32410d30faa0c30f,0x2942010403293229,0x4250e30faa02942,0x5aaf30f51eb5154,0x9923db6d0a2db6d4,0x40c6d4b6dd3d994,0x7df6d40e6d99d6d4,0x20f39fe2020217d0,0x9c6d23530f23212c,0xcb26fe424040f249,0xd20f4202024140f2,0x12aac1daa2424241,271396]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_31 : List (List Nat) := decS stop_W 9 [0x30498451230492b8,0xb45123049845124a,0x90c8451230492a8f,0x6512304984512304,0x495974612304974,0xd94512304984123]
set_option maxHeartbeats 0 in
theorem stop_l_9_31 : LevelN true stop_T 9 stop_d_9_31 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 258 [0xf42294041571f4aa,0x414aa74fa4642240,0x4148a464ba4aa342,0x1e20f474c1d0671f,0x2340f43424292294,0xf4141f20f424c1d4,0x204771f212120630,0x71f41440f4ba4245,0x40f4045422940418,0x41030f4745946425,0x202994342424971f,0x141130f424212621,0x4094394242730f4,0x2942294247a414aa,0x3904ba04aa4aa04,0x700fa71f01039009,0xa029422942830f01,0xf0ba040ba04d6d0a,0xa02a0a90990ba300,0x292292930f010109,0x948b02992c1de6d0,0xf40401230f4045,0xcb429640f424242a,0x40404540f6d40]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_32 : List (List Nat) := decS stop_W 9 [0x2304984512304988,0x451230493b8ea451,0x123084c951236a08,0x951230f0d84c95f9,0x3c7451a9d23074c,0x4c9517a230845123]
set_option maxHeartbeats 0 in
theorem stop_l_9_32 : LevelN true stop_T 9 stop_d_9_32 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 281 [0x4302292900fb71f0,0x690993499342425,72955839254007929,0x302923229324903,0xa94040232317d07d,0x1f4aa0414aa74594,0xaa3429424dc3dcc7,0x140740f429945404,0x49945409942940aa,0x414aa74ea4d71f99,0x830419994346c36c,0x4840f3037b104041,0x7be71f3831313153,0x3083018307b37b83,0x926023107bf71f,0x707a83076029328,0x7d093940f07a081f,0x31365d03b09181f2,0x13137d303b813636,0x3dd27d3050281f3,0xd0305327d345e803,0x530803bb30f50565,0x40fa40f33b8383b3,0x1032932303023b8b,0xf30381f30830183,164]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_33 : List (List Nat) := decS stop_W 10 [0x5123074c95123088,0x74579d12307420d,0x1d51230745159e23,0x9b8451230099b84c,0x123089b845f91230,0x7451b9d236a0845,1161220387]
set_option maxHeartbeats 0 in
theorem stop_l_9_33 : LevelN true stop_T 9 stop_d_9_33 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 254 [0x3c40f03543da3193,0x40481f383837d318,0x9b131e3d36937930,0x40f479db40f940f3,0x309491d40f31fd1d,0x43beeaee16490936,0x581f30318151c30f,0x8009260281837d30,0x3012603ccee02932,0x92602347d0103c08,0xba83012602932800,0x301193ba681f010,0x55e1190936309491,0xf3018101d30fdee0,0x910e40f147d30781,0x6230419404194041,0xf40f202881f30601,0x936947d30981f303,0xf03229e40f31317,0xf121023013232305,0x9260214242424150,0x1eee02932293200,0x501010857d030126,4]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_34 : List (List Nat) := decS stop_W 12 [0x236a08451230c9d7,0x644b1236a0744b51,0x236a069e744b1230,0x97451236a009841,0x45123009751236a0,0x236a085b51236a07,0x74651236a0845f91,1175598752]
set_option maxHeartbeats 0 in
theorem stop_l_9_34 : LevelN true stop_T 9 stop_d_9_34 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 206 [0x1010801060092190,0xf04029422942fc0,0xf191040410419425,0x94040167d0101150,0x5e881e1904dd1911,0xe30ffee0147e1916,0x1f8180350f67d108,0x91018018450f10a8,0x1194011910101011,0x1019515401067d10,0xb54b191020d514b0,0x50f5011940d30d1e,0x1b81f20601621015,81457383906358543,74362456362795524,0x10750f40c81f4083,0x2912294200923904,0xe81fd81f08010390,0x401401850f30d]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_35 : List (List Nat) := decS stop_W 13 [0x36a08841236a0597,0x3074512330d64512,0x75b51230875b4612,0x23086d745179e230,0x2307451236a07451,0x45199e23074589e1,0xa4d75123009a4d7,0x4512301c09846123]
set_option maxHeartbeats 0 in
theorem stop_l_9_35 : LevelN true stop_T 9 stop_d_9_35 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 264 [0x2a2a90101f81f01,0xc490229210101012,0x926901950f04905f,0x1250f57d01491207,0xa10101040d10450f,0xfa50f1710f50fe13,0xf3c50f0301040b50,0x1a139a50f1091091,0x50f1077d30d10401,0xe50f291f318191fd,0x791030109b0109b0,0x21077d40d10b50f1,72480910326403680,0x9491f391f09301,0x1505010301050105,72340722595517711,0x2101010092602101,0x5101810101009260,0x9139011950550f,0xb1012932591f1801,0xf52f50f5b9425d94,0x91fd940a4525a060,0x94bd94b19994d906,0x60f4242593fe549d,0xf49360f42260f991,17504]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_36 : List (List Nat) := decS stop_W 9 [0x98451b2d230098,0x45a91230745a9123,0xd0745123d0d0098,0xac5123009845123d,0xf0d845f912300984,0x5123009845123009,70]
set_option maxHeartbeats 0 in
theorem stop_l_9_36 : LevelN true stop_T 9 stop_d_9_36 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 367 [0xfe40a42560f4150a,0x60f1791f410a40a4,0x53560ff50f5e0d56,0x5dde0d3040ca4350,0xfd93193d9760f030,0xd549391e39919760,0xa340a313eb75d75,0xa60f3960f4860f34,0xc60f49b60f87d349,0x30187d449313413,0x891f0306dde0d305,0xeca3cae0d0936309,0x50585d03053e0d75,0xd60f501385d0f30f,0x3631363135305301,0xf070ff60fe60f35,0x83197d370f270f17,0x502292301ec31383,0x907470f5072720d0,0x5eb029427420d921,72349591483449504,0x570f407050b0d49,0x2920092604670f49,0x7010801060297272,0x70f770f0710d00d0,0x60f4a70f47970f8,0xa70f32fd41470f53,0xf9949945fe99499,0x1f0a50a423210ab7,0xd95d010a21b91fa9,0xa12150a4c70f0ac6,0x91fc91f0b7da7d10,0xf10d70f10100a54d,0x401010121010ae70,0xf04f60f3409450d,0xf484845418484177,0x4194d94141030e91,0x4c7d14145f70fa5d]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_37 : List (List Nat) := decS stop_W 13 [0x30092c8461230097,0x9841230095974512,0x12300974517a2300,0x9874512300988d95,0x451a9e2307512300,0xd12306451230b9e7,0x24d614d5123064d5,0x45f9123d30751230]
set_option maxHeartbeats 0 in
theorem stop_l_9_37 : LevelN true stop_T 9 stop_d_9_37 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 364 [0x394109160f50d094,0x60f960f860f01394,0xf570f0a1d4070fe,0x40f91f4848d7d487,0xf33d50d0b2d50d10,0x450d1f3d50d4080,0x280f4180fd6db5d,0x7de7d40140a7d101,0x1945400a1f4008df,0x29380f430d104d94,0xd10140424170f042,0x2a260f480f2a9930,0xb1d99270fa60f01,0x5d0143d480f01099,0x4901229218d1e6dc,0x19021370f04905ec,0xf101580f05010d92,0xf2b449040d10680,0x10487d012b360f78,0x5d0153d780f01040,0x40de7d28d101f6dd,0x949ac49000d49543,0xc491880f0495449d,0x49097d34917949a,0x149103010401970f,0xf7d10107de5d0149,0x49010db0dc0d4910,0xf0a80f9b0980fac,0x49d80f149c80f1b8,0xf179460fac79491,0xfb60f0169496966,0x49b70f1670f049c6,0x3dac0c2dac109b01,0xf5d0109b183dac16,0xdc7d10b7d109b17d,0x10105025018d1008,0x1011910119101010,0x1a1e3900bd39010,0x80f011bde80f0181,0xbd690f80f101b1ee,0x6090f101c1e6902,806457590]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_38 : List (List Nat) := decS stop_W 11 [0x366d07461223d307,0x8451230b0d74512,0x6f912307465f9123,0x59745f912302c84,0x5f917a23084f9123,0x1230745f91230884,0x4512340d645f2d]
set_option maxHeartbeats 0 in
theorem stop_l_9_38 : LevelN true stop_T 9 stop_d_9_38 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 172 [0xf010129321092390,0x90ff80f1290f1a1,0x2a1f070108010610,0x206707c70f840f06,0x563a1f5151585051,0xf426650ff40f810f,0x9590f42490f99390,0x91690f3213143033,0x90c4d39318339133,0xa7d12790f32390f3,0x39139fb31890f390,0x233931233921990f,0xa1490f9a019a1391,0xf36931a90f31219,0x590f3036921692b9,0x40f37fe6138db7d,0xd990f15490353049,0xfe00f8fe13a3638,863541399441]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_39 : List (List Nat) := decS stop_W 13 [0x3c9e07451246d307,0x745130f0dca74512,0x12d9e307461230ca,0x230645123e9e0745,0x8451a6d2307496d1,0x30f0d74651230f0d,0x841230f0d5974612,0xf5d307451230f0d8,17682]
set_option maxHeartbeats 0 in
theorem stop_l_9_39 : LevelN true stop_T 9 stop_d_9_39 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 188 [0x6501a10f51265092,72480910743244560,0xa1010301190f6101,0x910d90f1c90f0911,0x284d129321fb1813,0x6e90f101476d06d,0x8063030501010506,0x6303064a1f01010,0xf90f10186d70f108,0xe70f1053058b068,0x910831039100a0f1,0xf391013903931303,0x290f9a13130100a0,0x93069109a109a301,0x953069101f90f306,0x151d1e3fd1a0f650,103442150661]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_40 : List (List Nat) := decS stop_W 13 [0xc1230745123f9e07,0x3074510ae230745d,0x512301ae745134d2,0x302ae7458b123074,0xe0746124a3074512,0x5123074d7451233a,0x123087fb46123074,0x4514ae2307fb5]
set_option maxHeartbeats 0 in
theorem stop_l_9_40 : LevelN true stop_T 9 stop_d_9_40 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 216 [0xd9a99d1010180119,0x63091a0f9a34fd3b,0x240f3afe1819a093,0x1857a1f035306a1f,0x1810100926021818,0x1e8b5fd650951518,0x2a0f18a1f505151e,0xba9d101011910119,0x9363098b36fd4bd8,0x340f3bfe85e168b0,0xf15aa1f035309a1f,0x12181010090603a0,0x9139139402d1010,0xd13934a0f393e2d1,0xf14316d102a0f04,72346465469993018,0xf1cfe5610ca1f564,0xa0f1042396a0f5a0,0x1fda1f7a0f1048d5,0xf128a0f3691818ea,0x1048d6a0f1269fa1,845528761958662]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_41 : List (List Nat) := decS stop_W 12 [0x30e1d645123003d7,0xae074512ab307412,0x745bb12307451235,0x12302a74516ae230,0xc874612300c746,0xa745123c2d075123,0x6517a23084512305,4]
set_option maxHeartbeats 0 in
theorem stop_l_9_41 : LevelN true stop_T 9 stop_d_9_41 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 240 [0x180b1f1025252026,0x687a0f1b10fdfe26,0x1440fc10ff00fefe,0x1f1e7fd0a509b9d5,0xa0f11b1f5051ffe5,0x9c9d101018101199,0x92b1f6938fd5bd6,0x3000f95e16909363,0xb1f035303b1f540f,72218535767634260,0xa0f1091391018101,0xd5b1f1810aa0f109,0x393f2d16b1f39412,0x4326d14d1393ba0f,0x9139139101391391,0xa0f36958d1423913,0xd12691691691692c,0x1f07010801061958,0x9565407f70f07a7b,0xb1f515080ba15650,0x5e802ebc07ddbc48,0x5750f48d10f5bc4a,0xf40ba848ba0690f4,0x9321310302ba8da0,3380416286770]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_42 : List (List Nat) := decS stop_W 13 [0xa512307465123088,0xc2d07461230ec74a,0x74612305a746123,0x612300ad746128c3,0x6123074617a23074,0x8746123033d7d94,0xc746aa1230746123,73474820]
set_option maxHeartbeats 0 in
theorem stop_l_9_42 : LevelN true stop_T 9 stop_d_9_42 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 462 [0x18383104309360d3,0x4d36937931313040,0xd31c7dda0f301312,0xcc39fd1cc4e9d168,0xf16490936309491,0x8d18154035304320,0x2390909b1f098186,0xab1f0910939091a1,0x2821a098091a091a,0xa0fea0f8080fc50f,0xb0ffa0f25bba0f24,0x9422942009239080,0x8bb1f01080103902,0x1fbc0940804180f0,91079391106828747,0x141d7d4014fbdb1f,0xc08ddbc4040eb1f4,0x10f04bc4b5e812eb,0xf280f850f48e10f0,0xf40ba41b0f80790,0x391394f9d3b0f82b,0x1ea0f8393afd1091,0xb0f843400f10fb1f,0x3918890f1391fb11,0xf391391fb3900c1f,0x2318e90f39421c1,0x9029322932009239,0x403010170d013013,0xd12c1f3fa0f03010,79397472777079092,0xb0f10e7d1486d36d,0xf70d107b0f6b0f5,0xf01009139181fb8b,72384364170769345,0xf009ab0f60d0931,0x339310a1d3cb0fbb,0x332d60d0fb383139,0xd30b0f030d2d60d,0xd060d74d354d44d6,0x7d77d302b0f303a4,0x31010158d48d08df,0xc3cc40adeb0fdb0f,0x94c1fcc3bfd9ddc,0x4cc3c5e8cc093393,0x7d405c1f3043500f,0xb30381393139313d,0x83181db0f8b0f31f,0xfb106c1f109178d1,0x3cfd178d41ad8101,0x3b0f843600f1878d,9351409]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_43 : List (List Nat) := decS stop_W 12 [0x38ae0745127ae307,0x1230746123064512,0x745123082c84a3d5,0x2308597417a23059,0x74517a230c6d841,0x1230e9d7459ae123,0x8455ad17a230845,19248806435]
set_option maxHeartbeats 0 in
theorem stop_l_9_43 : LevelN true stop_T 9 stop_d_9_43 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 239 [0x608029422942050,0x1061940425010801,0x1a404087c1f01080,0x8013930d10801391,0x910301040870d101,0xd5e164909363094,0x1018380f15405304,0x22970d30ca3ca310,0x19b0f0130323230,0x101010102a2a9023,0x2a0c0ffb0f2a370d,75185922604384496,0x64d1030142dfb0f,0x23621018d196d46d,0x794c0f3c0f323020,0x502932293205023,0x619350101050305,0x580f0ec191010801,0x69315c0f31012303,72947314012991523,49]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_44 : List (List Nat) := decS stop_W 15 [0xb1230647b17a2307,0x88417a2304ad747,0x517a230874517a23,0x517a230745123087,0x302d0745123cc6d9,0xba7451202d064512,0x745120ba6451230,0x123bae074512aae3,4747987978053]
set_option maxHeartbeats 0 in
theorem stop_l_9_44 : LevelN true stop_T 9 stop_d_9_44 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 236 [0x3229323c0f0f0d02,0x188d013015c0f029,0xaddf0d16bdf0d030,0xf0d1e5e832ef0d0,0xa90f680f1080108e,0x30801888d1018180,0x30101014c0f0a902,0x1029323030210229,0x23130229213188d3,0x4a0106902932790,0xd1014a010535d1d,0x1010122b021070d4,0x10f800f13a106c0f,0x1194b0f640ff10f1,0x91028d1010101810,0xd8c1f10142e19011,0x20d51095655b0f28,0x2ee1d01e1d2ad510,0x56b0f1020f56d515,0x56dd60f519c1fe1d,0x7b0f162ee1ddfd1,72366625794298373,0x1010181010a0d101,48]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_45 : List (List Nat) := decS stop_W 10 [0x30833d74e5d12306,0x8845123087ad8512,0x2308e6d84512306c,0x30745121a3088451,0x51230850d845121a,0xd0745123c0d0884,4526652]
set_option maxHeartbeats 0 in
theorem stop_l_9_45 : LevelN true stop_T 9 stop_d_9_45 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 364 [0x2e7c0f017bd7c0f0,0x796c0fac1f181017,0x4a03012102292010,0x3d31cc1f30bc1f79,0x9328c0f3794a03d9,0xf24a794a34934a7,0x2c932bc0f3ac0f9c,0xe9dc0fcc0f3e93c9,0x234a36930dc1f792,0x9793794a79e93790,0x80f49e50f32e9324,0x920c0fab0f323239,0x7d3079369353e925,0xf0322966d31ec1f5,0xd8c0f30349323ec0,0xec0f03ac0f9c0f01,0x340d0ffc0f340543,0x479fc1f040993499,0x303bdd301d79469,0x49a6e306e4999399,0x499b49b349434304,0x403036946943a80f,0xa0f3019b34941431,0x401c0fbb0fca0f8,0x1d0cdd01d4650954,0x501df5e9949982e0,0x5651950f050f120f,0xb90f0fc585140150,0x2c0f99cb0f40404,0xdd1d37936930d1d4,0x354bc0f3210f3097,0x349349304031d0f0,0x1d0f0305d1d02292,0x69073d0f2d0f3727,0x690492327320792,0x9030c0d490107303,0x61930702323b80f4,0xf10d00d070108010,483058056256]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_46 : List (List Nat) := decS stop_W 8 [0x88ad8451b6d23088,0x70d5123088451230,0xae074512308d6d84,0x45123041d745123c,0x2301b7451dae2307,1105]
set_option maxHeartbeats 0 in
theorem stop_l_9_46 : LevelN true stop_T 9 stop_d_9_46 := levelStep_fast (nl := 928) (nx := stop_x_8) (decH stop_P_9 168 [0x369216912fc0f369,0x10d1f3169c80f369,0x8d31301d1f691303,0x369216920d0f3693,0xf34cc0f34d0f349,0x34d0f43ad318312d,0xfca3ca316eca3ca,0x2d1f379398d313d8,0x34dc0f398d68d310,0x9398d422d3183d0f,0x5401018011934934,0xfd15103d1f510956,0x81b00f5192e4d1fe,0x3181810100926021,0xd1f03095d1fa8d09,0xd5ad18107d1f5356,0xf1a8d3ffd19bda8,0x8740f220f3d00fc0,385]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((((((((((((((((((((((((((((((((((((((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10) ++ stop_d_9_11) ++ stop_d_9_12) ++ stop_d_9_13) ++ stop_d_9_14) ++ stop_d_9_15) ++ stop_d_9_16) ++ stop_d_9_17) ++ stop_d_9_18) ++ stop_d_9_19) ++ stop_d_9_20) ++ stop_d_9_21) ++ stop_d_9_22) ++ stop_d_9_23) ++ stop_d_9_24) ++ stop_d_9_25) ++ stop_d_9_26) ++ stop_d_9_27) ++ stop_d_9_28) ++ stop_d_9_29) ++ stop_d_9_30) ++ stop_d_9_31) ++ stop_d_9_32) ++ stop_d_9_33) ++ stop_d_9_34) ++ stop_d_9_35) ++ stop_d_9_36) ++ stop_d_9_37) ++ stop_d_9_38) ++ stop_d_9_39) ++ stop_d_9_40) ++ stop_d_9_41) ++ stop_d_9_42) ++ stop_d_9_43) ++ stop_d_9_44) ++ stop_d_9_45) ++ stop_d_9_46)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10) stop_l_9_11) stop_l_9_12) stop_l_9_13) stop_l_9_14) stop_l_9_15) stop_l_9_16) stop_l_9_17) stop_l_9_18) stop_l_9_19) stop_l_9_20) stop_l_9_21) stop_l_9_22) stop_l_9_23) stop_l_9_24) stop_l_9_25) stop_l_9_26) stop_l_9_27) stop_l_9_28) stop_l_9_29) stop_l_9_30) stop_l_9_31) stop_l_9_32) stop_l_9_33) stop_l_9_34) stop_l_9_35) stop_l_9_36) stop_l_9_37) stop_l_9_38) stop_l_9_39) stop_l_9_40) stop_l_9_41) stop_l_9_42) stop_l_9_43) stop_l_9_44) stop_l_9_45) stop_l_9_46)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 486 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[127,25,155,140,138,65,111,139,0,108,134,23,86,4,11,14],[74,21,369,377,19,415,416,3,514,515,2,633,634,26,383,1],[431,439,470,6,12,180,181,182,183,184,185,186,187,188,189,190],[191,192,193,194,198,199,18,200,201,202,203,204,205,206,207,208],[209,210,211,212,213,214,215,216,217,223,224,225,226,227,228,229],[230,231,232,233,234,235,236,241,242,243,244,245,246,247,248,249],[250,251,252,253,254,255,259,260,261,262,263,264,265,266,267,268],[269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284],[285,291,292,293,294,295,296,297,298,305,306,307,308,309,310,311],[312,313,314,315,316,317,318,319,320,321,322,327,328,329,330,331],[332,335,336,337,338,339,340,341,345,346,347,348,349,350,355,356],[357,358,359,360,361,365,366,367,368,370,378,391,392,393,394,395],[396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411],[412,413,414,417,418,419,420,421,422,423,424,425,426,427,428,429],[432,433,434,437,443,444,445,446,447,448,449,450,451,452,453,454],[455,456,457,458,459,460,461,462,474,475,476,477,478,479,480,481],[482,483,484,485,486,487,488,489,490,491,492,493,494,495,498,499],[504,505,506,516,517,518,519,520,521,522,8,524,525,528,531,532],[540,541,542,543,544,545,546,547,548,549,555,556,559,560,561,562],[563,564,569,570,575,576,577,578,587,590,591,599,600,601,604,605],[612,613,614,615,620,622,623,624,635,636,22,644,27,646,16,53],[177,178,179,195,196,197,218,219,220,221,222,237,238,239,240,256],[257,258,286,287,288,289,290,299,300,301,302,303,304,323,324,325],[326,333,334,342,343,344,351,352,353,354,362,363,364,371,372,373],[374,375,376,379,380,381,382,384,385,386,387,388,389,390,430,435],[436,438,440,441,442,463,464,465,466,467,468,469,471,472,473,496],[497,500,501,502,503,507,508,509,510,511,512,513,523,526,527,529],[530,533,534,535,536,537,538,539,550,551,552,553,554,557,558,565],[566,567,568,571,572,573,574,579,580,581,582,583,584,585,586,588],[589,592,593,594,595,596,597,598,10,602,603,606,607,608,609,610],[611,616,617,618,619,621,625,626,627,628,629,630,631,632,637,638],[639,640,641,642,643,645,647,648,649,650,651,652,653,654,655,656],[657,658,659,660,661,662]]
def stop_d_10_0 : List (List Nat) := decS stop_W 13 [0x12309a74512303a7,0xb9745123060d745,0x974512300a745123,0x451230db74512307,0x1230eb7451230897,0x23074512394d0745,0x7451230e0d7451da,1158820043]
set_option maxHeartbeats 0 in
theorem stop_l_10_0 : LevelN true stop_T 10 stop_d_10_0 := levelStep_fast (nl := 486) (nx := stop_x_9) (decH stop_P_10 440 [0x4380e70e4041414,0x2ca128484890e404,0xb1790b1faea279da,0xb26b795b4b23b2b1,0x4061414ab9b798b7,0x8c0e404043b0ea0e,0xb565656565656516,0xcdb0cfbeb1dbcb1b,0xc8c7c6c5c4c3c2c1,0xcbc1010101014ac9,0xee0ed0e1fc0ecdcc,0x4111e40101301ef0,0xd030d20d10d00d1,0xd80d0170d60d50d4,0xe4d0dc0db0da0d90,0x441e34104131e21,0xd128484851e4047,0xd111d01d289f0d2e,0xd251d41d31d18921,0x1d91d281d8971d61,0x71e61e4c1db1d89a,0xd881e40404341041,0xd12d02df1de1d1d1,0x62d52d42d32d4a22,0x14aa2d192d82d72d,0x2de2d4ad2dc2db2d,0x43d33d23d13d03df,0xa1e91e373d63d53d,0x8d1e40c1eb1e301,0xd3b3da3d93d83d01,0x3d73037101d3d0c3,0x2e1f1ee1e4f3d0e,0x4332e22e412e040,0xd14d04d010484841,0x4d64d54d44d34d24,0x4da4d94d84d01017,0x5df4de4dd4dc4db,0x2e62e052e42e415d,0xd55d45d35d25d047,0xd1d1206040175d65,0x5d0285d92e82e010,0xd50b5d5a5d085d19,0x2ea2ee5d150d5dc5,0x6df5d010c2e1310b,0x10146d36d26d16d0,0x101701f2e3e2ed2e,0x76d02066d256d03e,0x6d02a6d096d86d21,0x33e23e0113e4081b,0xd56d0e1de0d151ca,0xf6de6d0d6d5c6]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_1 : List (List Nat) := decS stop_W 13 [0x5e91230745123707,0x2304974512306974,0x9b74c9512307451,0x7451236a0745123,0x51230a4d75b45123,0x23d3074512300974,0xca745f9123074512,4526640]
set_option maxHeartbeats 0 in
theorem stop_l_10_1 : LevelN true stop_T 10 stop_d_10_1 := levelStep_fast (nl := 486) (nx := stop_x_9) (decH stop_P_10 691 [0x6200dbc612461642,0x925d04d83d609f1d,0x263e153e43e007d9,0x7da9293e083e73e1,0x932c3e3b3ea3e01,0x4e0f3ee3e5a27d3e,0x244e34e24e14e020,0xa99937d27dc6da5d,0xd77d20967d57d47d,0x9c7db7da7d97d87,0xd18d08df7de7dd7d,0xd258d09248d38d28,0x25298d88d0978d68,0x54202d6a210d6acc,0xd14d93d6ab912451,0x9c937d27d2525235,0x8d25252525d917dd,0xc8db91205150b8da,0x219d09df8de8dd8d,0x49db939d29dc907d,0xe2053235069d59d2,0x9d79db97a5020554,0x99d992461216428,0xa9dc92074e12164e,0x94e8a21932384e0,0x6220ddc6b4ea4e02,0xd45d24da3d61912d,0xc9db9dc9299d6db5,0xd0adf9de9d219d9d,0x5ad4ad3ad2ad191a,0xd1929ad8ad7ad6ad,0xaddad19cadbad2aa,0xa9dd924c4ee942e,0x99da920e4e121d4e,0xe393215e305ef4e0,0xe45e02035e9a2725,0xde9230de9ec25255,0x255d34db3de93922,0xd5c9db9dd9a92525,0xbd5251bd250bd2fa,0x6bd5bd394bd3bd22,0xdbbdabd9bd8bd7bd,0x9fbdebd2dbd392cb,0xdaa0aa5da1cd0cd3,0x44d134332df0d40,0xd9d57d47d66d50aa,0xcd3cd052cd037fad,0x75e65e3730130374,0x13085e3736cd05cd,0x30a5e95e30313043,0xd342d6250d606b5e,0x30bd67d20c5d6054,0xd0273028cd7cd027,0x60d606124616429c,0x6064dc3d6052d62,0xe8ad5e5a20121c5e,0x3216e306ef5e0e5,0xd5d2acd0af9726e,0xf9bcd02cd1bd77d2,0xd02ecddcd02ccd0a,0x1d01dd5ea0dd02fc,0x80136e04062d1dd0,0xdacdbcd0e9d587d0,0xd040156e46e3dd2d,0x72d620676e66e4d,0x486e49456dd5dd02,0x6ea6e9a5015196e0,0x353e6e0d6ec6e7ab,0x490495fa4dd0af90,0xdd3d49082d11d70d,0xa7d97d76d5049074,0xaf97cd502bdf9d,0xdadd9dd8dd7dd5dd,0xedfddedddddcddbd,0x92d1204010bb120,0xe0717e010207ef6e,0xde6d12ed1ed37e27,0x7e47e3bd0ada8db7,0xed7ddccd8cd3cd05,0xd6ed5ed4ed3ed011,0x8101067e1318ed7e,0xb0197e87e077e40,0xc7de5d0a2d21dcb1,0xaed9ed4bd1adb8d]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_2 : List (List Nat) := decS stop_W 14 [0x512307451230f0d7,0x3074512302b7432d,0x7fb451230745124a,0x512300c74512302a,0x4612306465123074,0x12305964512302c7,0x5123074517a23074,0x45123033d7d94]
set_option maxHeartbeats 0 in
theorem stop_l_10_2 : LevelN true stop_T 10 stop_d_10_2 := levelStep_fast (nl := 486) (nx := stop_x_9) (decH stop_P_10 426 [0x701c7e310b7ea7e1,0x8dd0204cd2d7e101,0x2ded0cedbed29ed1,0xbd2adc8dd7d1eed0,0xee7e040101030105,0x31deb11b18e08ef7,0xd3add8de7d030b2d,0x14010fb12b03036b,0x38e28e84d0c2d41d,0xe48e7bd4ade8df7d,0xd5adf8d08d1fed58,0xe1fd0fd78e68e08b,0x8e0401a8e0798e88,0xe0c13be8ed8ec8eb,0x8d94d0d2d151d0f8,0x1012fd9bd6ad09d1,0xd7ad19d28d101010,0x1c594b4fd3fd0ab,0x43737e2d61d80d59,0xd86df5d0590a4d13,0xe3737bbd8ad29d38,0xd3ed9dd0dcd19e09,0x5fd7370130737be,0x95b3029e373736fd,0x9ef2d71d90dfc2c5,0x6d95d65db4d5933,0xd9ad39d48df6d96d,0xd2ddecd59e349ecb,0xedaed4ed2edadd6d,0x2fd0fdfed79e69ec,0xafd9fd8fd7fd73fd,0x9ea9e343199e389e,0x1a2c9e30bfd3031b,0xd303d1a2a0d1a03c,0xdd0232016d21a0c4,0xfd7cfd0273025edb,0x81db0dba04cba6bb,0xa6d26d0ba0d4d13d,0xdfcddbdaad49d58d,0x92efddfdded6edcd,0xd9e2942c0d2905c2,0xde3d29023d292124,0xe9e5a2036d2290e4,0xaeddd0205cd9af9e,0xae1ae027ed012010,0x3a2a74ae0323ae32,0xedfd07fd5fd2ffd,0x91d06c10e7b3a2a0,0x15ae04f4d033d10e,0xdebdbad59d68d080,0xfd9ae8ae7ae6aeed,0xaeaae0401ffd00e8,0x7c30e207cae20eb,0x40e9fd02043d30e2]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_3 : List (List Nat) := decS stop_W 3 [0xa451230745123087,296657894270]
set_option maxHeartbeats 0 in
theorem stop_l_10_3 : LevelN true stop_T 10 stop_d_10_3 := levelStep_fast (nl := 486) (nx := stop_x_9) (decH stop_P_10 115 [0xe8afae4eae694dae,0x4be3be7a2be1be0b,0x8be37be06be15be0,0x908c698b20e3a2a0,0xf3d69053da1dd0d6,0x46d06975d015d05d,0xdfbdcad69d78db6d,0xedfdd3dd0dd9cd6c,0x6fd4fd1fdeed8ed0,0x40e3a2aefdcfdafd,0x3d50eb1d09c50e9b,0xddad79d88d010406,0xebbe03abe9be030c,0xab030303030103cb,0x73d60ec1d0ac60e,876167649941901]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10 : List (List Nat) := (((stop_d_10_0 ++ stop_d_10_1) ++ stop_d_10_2) ++ stop_d_10_3)
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := (LevelN_append (LevelN_append (LevelN_append stop_l_10_0 stop_l_10_1) stop_l_10_2) stop_l_10_3)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 43 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[0,139,177,178,179,180,181,182,183,184,185,186,187,188,189,190],[191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206],[207,208,209,210,211,212,213,214,215,216,217,218,219]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [72426246]
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 43) (nx := stop_x_10) (decH stop_P_11 47 [0x2919098017654302,0x9199897969594939,0xa1a0af9e9d9c9b9a,0xa9a8a7a6a5a4a3a2,0xb1b0bfaeadacabaa,946]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 9873448629744667407
def wit : Circuit := ⟨[⟨.and, [0,5]⟩, ⟨.or, [6,2]⟩, ⟨.and, [1,3]⟩, ⟨.and, [0,8]⟩, ⟨.or, [8,7]⟩, ⟨.not, [10]⟩, ⟨.or, [9,11]⟩, ⟨.or, [1,4]⟩, ⟨.or, [4,5]⟩, ⟨.and, [13,5]⟩, ⟨.or, [3,15]⟩, ⟨.not, [16]⟩, ⟨.and, [17,14]⟩, ⟨.or, [18,12]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 4) (p2 := 20) (p3 := 28) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127860__k14

theorem PEqualNP.Outside.V_meta_127860__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9873448629744667407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9873448629744667407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127860__k14.upper, PEqualNP.Outside.V_meta_127860__k14.lower⟩
