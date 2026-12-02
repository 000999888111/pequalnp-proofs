import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129077__k13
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
def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xc0c0c0c0c0c0c0c,0x3030303030303030,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8],[0x3232323232323232,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 15 [0x1319213092130433,0x5930491323913292,0x2653017930691301,0x302a930299308923,410190521]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_P_3 : List (List Nat) := [[9,14,0,1,2,3,4,5,6]]
def s0_d_3 : List (List Nat) := decS s0_W 12 [0x21c940421402134,0x214021e94021d94,0xa140216402154f9,0x184021741a021402,2]
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decH s0_P_3 17 [0x800f700f8765432,0xfc00fb00fa00f0,285]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s0_d_4 : List (List Nat) := decS s0_W 1 [531]
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decH s0_P_4 12 [0xf900f876543210,721146]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)
def s1_T : Nat := 1781200831592798392
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_s_0 : SliceProp true s1_R s1_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16,32,128,2048,4096]
def s1_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s1_P_5 : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := decS s1_W 1 [205060]
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_5 1 [0]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)
def s2_T : Nat := 1799215504984381688
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16,32,64,128,2048,4096]
def s2_QM : List Nat := [1,2,4,256,512,1024,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s2_P_5 : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := decS s2_W 1 [205060]
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_5 1 [0]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)
def s3_T : Nat := 540440201747498880
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_s_0 : SliceProp true s3_R s3_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(52428,5,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [128,256,512,1024]
def s3_QM : List Nat := [1,2,4,8,16,32,64,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 4095 4 12 4096 68736258049 281474976710655 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s3_P_5 : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := decS s3_W 1 [205060]
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_5 1 [0]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)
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
def s5_T : Nat := 12162156373492672712
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,64,128,2048,8192,32768]
def s5_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s5_P_4 : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := decS s5_W 1 [205060]
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_4 1 [0]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)
def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_2 : List (List Nat) := []
def s6_d_2 : List (List Nat) := decS s6_W 1 [8451]
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)
def s7_T : Nat := 628261734531467448
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
theorem s7_s_1 : SliceProp true s7_R s7_T (255,3,[0,2,1],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(43690,3,[1,2,3],false),(255,3,[0,2,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,128,2048]
def s7_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0x8888888888888888,0xf000f000f000f0]]
def s7_P_3 : List (List Nat) := []
def s7_d_3 : List (List Nat) := decS s7_W 2 [69612998724]
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_P_4 : List (List Nat) := [[2,0,1,3]]
def s7_d_4 : List (List Nat) := decS s7_W 1 [135220]
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decH s7_P_4 4 [12816]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)
def s8_T : Nat := 540642511887056768
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,11,27)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
theorem s8_s_1 : SliceProp true s8_R s8_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
theorem s8_s_2 : SliceProp true s8_R s8_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s8_B s3_B s3_L (by decide +kernel)
theorem s8_s_3 : SliceProp true s8_R s8_T (4278255360,5,[4,2,1,0],true) := mkSlice (w := 8) s8_B s5_B s5_L (by decide +kernel)
theorem s8_s_4 : SliceProp true s8_R s8_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
theorem s8_s_5 : SliceProp true s8_R s8_T (2863267840,5,[1,2,3],false) := mkSlice (w := 17) s8_B s0_B s0_L (by decide +kernel)
theorem s8_s_6 : SliceProp true s8_R s8_T (3435921408,5,[0,2,3],false) := mkSlice (w := 18) s8_B s0_B s0_L (by decide +kernel)
theorem s8_s_7 : SliceProp true s8_R s8_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s8_B s6_B s6_L (by decide +kernel)
theorem s8_s_8 : SliceProp true s8_R s8_T (3422604288,3,[4,2,0],true) := mkSlice (w := 10) s8_B s4_B s4_L (by decide +kernel)
theorem s8_s_9 : SliceProp true s8_R s8_T (61680,3,[0,3,1],false) := mkSlice (w := 4) s8_B s4_B s4_L (by decide +kernel)
theorem s8_s_10 : SliceProp true s8_R s8_T (52428,3,[0,3,2],false) := mkSlice (w := 2) s8_B s4_B s4_L (by decide +kernel)
theorem s8_s_11 : SliceProp true s8_R s8_T (2290649224,3,[2,3,4],false) := mkSlice (w := 3) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(3435973836,6,[0,2,3,4],false),(2863311530,6,[1,2,3,4],false),(4294901760,6,[0,1,2,3],false),(4278255360,5,[4,2,1,0],true),(4042322160,5,[0,1,3,4],false),(2863267840,5,[1,2,3],false),(3435921408,5,[0,2,3],false),(2694881440,3,[1,3,4],false),(3422604288,3,[4,2,0],true),(61680,3,[0,3,1],false),(52428,3,[0,3,2],false),(2290649224,3,[2,3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_11
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 41 [0x2160100160050040,0x3110022020016010,0x2121502101500604,0x30212160211150,0x500801001500b007,0x2001101011602021,72926221680255584,0x1220026031120026,0x3205204311003203,0x203160523431100,0x32021316021016,0x3022102505433211,0x2213250213150090,9307779087024161,0x1001400a04023202,0x2200210322103260,3299089735745]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[7,8,9,10,11,12,13,15,23,24,25,26],[0,1,2,3,4,5,6,14,16,17,18,19,20,21,22,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [128,256,512,1024,2048,4096,8192,32768,8388608,16777216,33554432,67108864]
def s8_QM : List Nat := [1,2,4,8,16,32,64,16384,65536,131072,262144,524288,1048576,2097152,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 41 41 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0x8888888888888888,0xff000000ff000000,0xc0c0c0c0c0c0c0c0,0xf000f000f000f000,0xcc00cc00cc00cc00,0xaa00aa00aa00aa00,0xa0a0a0a0a0a0a0a0,0x3f003f003f003f00,0xf000f000f000f00,0x7070707070707070,0x8080808080808080],[0x8800880088008800,0x44cc44cc44cc44cc,0x4444444444444444,0x70f070f070f070f0,0xc000c000c000c000,0xf000f000f000f0,0x7700770077007700,0xff0f0000ff0f0000,0xccc0ccc0ccc0ccc0,0xa000a000a000a000,0xa0a0a0a0a0a0a0a,0xf8f0f8f0f8f0f8f0,0x4c4c4c4c4c4c4c4c,0x4ccc4ccc4ccc4ccc,0xccc0ccc0ccc0ccc,0xffc0ffc0ffc0ffc0],[0xf0f0f000f0f0f0,0xaaa0aaa0aaa0aaa,0x2a2a2a2a2a2a2a2a,0x50f050f050f050f0,0xc4c4c4c4c4c4c4c4,0xf8f8f8f8f8f8f8f8,0x8880888088808880,0xccc0c0c0ccc0c0c0,0xc0c0c0c0c0c0c0c,0xaa00aa00aa00aa,0xcccccc00cccccc,0xff550000ff550000,0xcc0ccc0ccc0ccc0c,0xc0ccc0ccc0ccc0cc,0xfff0fff0fff0fff0,0xfff00000fff00000],[0xf00ff000f00ff00,0xf0f00000f0f00000,0x7f007f007f007f00,0xaaa0aaa0aaa0aaa0,0xf050f050f050f050,0x30f030f030f030f0,0xaaaaaa00aaaaaa,0x808080808080808,0xf0000000f0000000,0xff770000ff770000,0xff3f0000ff3f0000,0xbb330000bb330000,0xf080f080f080f080,0x88008800880088,0xc000c000c000c0,0xa0aaa0aaa0aaa0aa],[0xfff0f0f0fff0f0f0,0xcc00cc00cc00cc,0xa2a2a2a2a2a2a2a2,0xaaaaaaa0aaaaaaa,0xf000ff00f000ff00,0x700ff000700ff00,0x40c040c040c040c0,0xf8f80000f8f80000,0x8f008f008f008f00,0xff888888ff888888,0x888088808880888,0xaaa0a0a0aaa0a0a0,0x5f005f005f005f00,0xf500f500f500f500,0xcc44cc44cc44cc44,0xaa0aaa0aaa0aaa0a],[0xff88ff88ff88ff88,0xfaf0faf0faf0faf0,0xf030f030f030f030,0xff330000ff330000,0xccccccc0ccccccc,0xff000000ff00,0x8f808f808f808f80,0xb300b300b300b300,0xc400c400c400c400,0x3b003b003b003b00,0xb030b030b030b030,0xc040c040c040c040,0xc0eac0eac0eac0ea,0xc444c444c444c444,0x44c444c444c444c4,0xcc444444cc444444],[0xf800f800f800f800,0xf700f700f700f700,0xff880000ff880000,0xf070f070f070f070,0xffc00000ffc00000,0xffc0c0c0ffc0c0c0,0xc0c0c000c0c0c0,0x8880808088808080,0x8000800080008000,0x80f080f080f080f0,0x8808880888088808,0x8088808880888088,0x88888800888888,0xc000c000c000c00,0xaa22aa22aa22aa22,0xa000a000a000a00],[0x22aa22aa22aa22aa,0xf300f300f300f300,0xfff00000fff0000,0xf0f00000f0f0000,0xf808f808f808f808,0xf8f8f800f8f8f8,0x3f083f083f083f08,0xc080c080c080c080,0x7740774077407740,0x7770707077707070,0xbbb0b0b0bbb0b0b0,0x5af05af05af05af0,0x3fc03fc03fc03fc0,0xaa808080aa808080,0x444c4c4c444c4c4c,0x4440404044404040],[0xf080f080f080f08,0xc8c8c8c8c8c8c8c8,0x7770777077707770,0xbbb0bbb0bbb0bbb0,0xeccceccceccceccc,0xff5f0000ff5f0000,0x80cc80cc80cc80cc,0xa020a020a020a020,0xffa0a0a0ffa0a0a0,0xa0a0a000a0a0a0,0x8cc08cc08cc08cc,0xace0ace0ace0ace,0xfa0afa0afa0afa0a,0xc8c0c8c0c8c0c8c0,0xfaf00000faf00000,0x8c0c8c0c8c0c8c0c],[0xeac0eac0eac0eac0,0x2a002a002a002a00,0xae0cae0cae0cae0c,0xa200a200a200a200,0xc8c0c8c0c8c0c8c,0xcae0cae0cae0cae,0xd500d500d500d500,0x2aaa2aaa2aaa2aaa,0xaa80aa80aa80aa80,0x80aa80aa80aa80aa,0x8aa08aa08aa08aa,0xd050d050d050d050,0x8a0a8a0a8a0a8a0a,0x50d050d050d050d0,0xa8a0a8a0a8a0a8a,0x88aaaa0088aaaa],[0xa222a222a222a222,0x444c444c444c444c,0x4440444044404440,0xaaaaa000aaaaa,0xa0aaaa00a0aaaa,0x2a222a222a222a22,0xf0505050f0505050,0x22aaaaaa22aaaaaa,0xa0aaaaaaa0aaaaaa,0xa000a000a000a0,0xf0ff0000f0ff0000,0xfff0ff00fff0ff00,0xaa000000aa000000,0xcc000000cc000000,0xf0000000f000000,0xf000f0f0f000f0f0],[0xff000000ff0000]]
def s8_P_3 : List (List Nat) := []
def s8_d_3 : List (List Nat) := decS s8_W 6 [0xcc4075cc42b15394,0x153940c153941095,62567715868]
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 6 = s8_d_3.length := by decide +kernel
def s8_P_4 : List (List Nat) := [[41,45,46,38,1,36,37,42,43]]
def s8_d_4 : List (List Nat) := decS s8_W 111 [0x52034d0d561349b5,0x520f94595203ab59,0x550634a95202a489,0x3a520853a5201e0d,0xf0d5520154a50615,0x8ba55201501d5201,0x2015dc5061ba5520,84539890524560725,0x5211953950615895,0x5520bb75520121d5,0xb520131d552b017,0x955614539521539,0x1d5520095a95202a,0x1d55201551d52014,0x59b5210959b50616,0xd55210969d95613,0xc7542071d755203d,0xca5cb506ca7550e,0xca3b550ec109552,87200420550489426,0x81d109550135c2d5,0x20779595207fc552,0x520559cb50675595,0x520f95595203da59,0x5202a5895203b559,0x95062a355205a989,0xa95205a9dc52075a,0xd2d5215793950635,0x1755203c7552015,0xd755203ce2d5591d,0x394c50c0175520a1,0x9539561095d95215,0x17f2d5061b95521b,0x6a6175526a875520,0x51c01755b1d01755,0x952875395215395c,0x9c95218539561753,0x1539406153952153,0x95e9017550687556,0x1d5c1d0615506754,0x51b50614b550615d,0x1d50157a1b500d01,0xa55061303d50613e,0x13d5061995a5061e,0xa895061ea9950613,0x10d52014a8a52013,0x23d506144a52014a,0x33d52b1343952034,0x43951c1343952134,0x20d5061343d5e913,0xda595068ea450683,0xe1d5061353d520f9,0x45061ea63d5061ea,6971882]
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 6) (nx := s8_x_3) (decH s8_P_4 30 [0x387875c00f654003,0x10f720f610f510f6,0x11b10fc20fc20f46,34912473122]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 111 = s8_d_4.length := by decide +kernel
def s8_P_5 : List (List Nat) := [[15,6,12,37,13,1,36,22,29,30,26,27,51,55,60,107],[108,16,48,49,53,54,58,4,8,21,117,121,123,125]]
def s8_d_5_0 : List (List Nat) := decS s8_W 250 [0x134f1d62013699a6,0x319696201349b620,0x4696201094696201,0x6962034694962083,0x59620134fc606134,0x6201094596201319,0x3459c9625b03459,0x2a3456061345962,0x147989620345a962,0x79a96202a3479620,0x4a9520134a962034,0x4796201329796203,0x3456061347962017,0xd962013402d60c01,0x9620174d96201329,0xa5620153a506134d,0x562013530d620130,0x6201092956201729,0x2032954962083295,0x6201ba5506132956,74680642775863605,0x61351a6208351a62,96991356954970464,0x17195620135aa62,0x1319562010919562,0x1bb35620150d5506,0x1750b62b0135520,0x1759a6201756962,91542460529460578,0x2074549620874562,0x2010957960617456,0x610945620145cb6,87127921335210198,88582575218809442,0xb013456201f94562,0x360d562013412d66,0x134562013b456201,0x6c562013422d6e90,0x13462014b4562013,0xb60613432d600d06,0xa6061451b606135d,0x20135f1d62015693,87704289284413878,0x95696201369d962,0x6949620835696201,0xa755061356962035,0x5c9620ca1095620c,0x552071d135620ca3,0x35606ca13560ec13,0x6201095eb62081d1,0x606135eb620835eb,0x2013795962013fc5,0x6207559520175596,0x5b03559620109559,0x135596203559c962,0x3579620157989606,0x79a96202a355202a,0x5a9520135a962035,0x3579620175796203,0x955270d01756061,0x3552013c356270d1,0x1355203573d5203c,0x355201a1d35691d0,0x2d6201754c60c01,0xd9620175d9620135,0x9621095d95201095,0x620183d75606135d,0x56201b9552017b95,0x96201755c626a017,0x7562015395201753,0x175c962087552018,0x6061755207549520,0x109542d620109b95,0x1809562015cb520,0x6109552010954962,0x18b9562013510d60,87215875291305504,0x201393d52013da52,0xd66b01355201f955,0x552013b552013512,0x552013522d6e9013,0x356061354962014b,0x50613532d600d061,0xa67c06135606151b,0x52018995a6061357,0x506183996201995a,0x5201f99952013a3d,0x6e90139956b01399,0xc061399606139949,0x3299a60613997a67,0x93a62013e0d46201,0xa620143a8c620131,0xa6061343a6208343,0x2014294a62013298,0xb3d40a620130a8a6,0x44a620140a4a6201,0xaaa620144a52013,0xd296061340a62034,0xc3d0134296201360,0x13430d620134d3d6,0x1929620132989606,0x2031929aa62080d3,0x1929496208319296,0xe3d6061319296203,0x6201352d29620134,86739793862276137,0x42962083298a6a0d,0x496e901342960683,0x6f3d061346063429,88847780941086797,0x3401d62013f0d462,0xba4620109ba46201,0x14d60613ba462083,0xd60640d134620134,0x90d341a62013424,0x8341a62034d83462,0x19a96202a3419606,0xdc60132c41962034,0x96201311d4620134,0xa60132c450132c48,0x201094896201489f,86017706730670230,0xd340a62014194a62,0x9620144d41962080,86015645133378369,0x464d62034aa62d62,0xa49620834aa62013,0x34606134aa62034a,0x62013484d620174d,88186631310547257,0x3199c620134a4d62,6679107953153]
theorem s8_l_5_0 : LevelN true s8_T 5 s8_d_5_0 := levelStep_fast (nl := 111) (nx := s8_x_4) (decH s8_P_5 525 [0x920fa20f0920f781,0xfb20fa20f13620f7,0xfd20f720f217c20,0x9e20f09e20f709d2,0x929941f20f210918,0x9120992230f200fa,0xfc93b9430f3914a,0xf4989c9b93903930,0x9749e9d94930f830,0x594d9910f0b30f4,0x160e30f5d30f5901,0xf410fd30f359f30f,0x40fb30f43040fe30,0x240f140f509140f0,0xf185720f504340f,0xf7c20fb20f20244,0x5320f640f12f9554,0x840f740f027230f4,0x99940f740f02940f,0xf43840f0a92a40f,0xfc40f110fb40f430,0xf40f0210fe40fd40,0x10fb40f150f050f1,0xf6c40f343216312,0x350f65d40f250ff4,0x50f390310f450f39,0x550f789c9150fb94,0x50f434650f3620f4,0x50f410f4650f3465,0xf950fa40f850f47,0xfe9750f15b50f7a5,0xf327c50f4d50fc50,0xd50f0ae50f30a240,0xf720f060f7f50f49,0xff50f493160f7340,0x60fe50fd9260f650,0xf3460f360fe00f1,0xf0460f4e00f04156,0x810f0230710f660,0x89760f59160560f4,0xf1760f593160860f,0xfa60f042960f860,0xfa60f154940f091,0x19792969056904e0,0xff60fe60f29d60f3,0x693270f170f19070,0x9194470f370f270f,0xf670f1a960f260f6,0x1431a19870f29770,0x70f2a193370fe60f,0xf53a2919304670fa,0x794ac70f6750fd40,0x870f770f470ff60f,0xf19041902913a2a,0x5290190190850fe4,0x1a08440f179a60f0,0xf32950f32322a79,0xc10f0340820f095,0x40f1603201a50f32,72509840946165109,0xf291952160a70ff9,0xf5f70f3ae70fe70,0x6f70f164a5320f64,0x80f280f180f1080f,0x80f1480f8080f4a3,0x9900f02020202024,0x20f1680f580ff90f,0x80fa91998780f08f,0x980f8230f880f788,0x780f09a80f07a80f,0x30f39209080f10f0,0x95d20f0a8c91b94,0x96930fe98830f149,0x80f5b80f0ad9e980,0x8b30f20020f7b]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_1 : List (List Nat) := decS s8_W 105 [0x150d746201321d46,0xb374620134b4d620,0x374620bb34fa620b,0xb6201331d462b01,0x620134c4d6213439,74671846680513844,0x349a496208349a62,0x1745a6061349a620,0x9439626a13b94620,0x5a620134e4d6213b,0xd60613b946201b94,0x26a10974620137f4,0x6a61374626a83746,88792621060798278,0x34395c61c0137462,0x7439621097439621,0x405d661374396283,0x9c96218343962013,0x3950613439621343,0x7462017472d66134,0x4620097449620809,0x46208745a6061097,0x496e901374606837,0xd6c1d06134606374,0x6208349c606134d1,0x2013415d6061349c,0x6834fa60682d1346,0x94a96202a309460,0x45a620125d346203,0xd6201094b4620109,0x610941b62013435,0x13455d62013445d6,0x4a6a0d013465d620,0xa6201341d4620184,0x62013475d6061348,0x620183ac6061345a,0x208347a620184b0d,0x52013ac5218347b6,0x67c0683462014b0d,0x2013abda6068347a,0x1f94da6201385d5,0x1f995d5201f9da52,0x51d66b0134a5d620,0x6e90134b5d620134,0x61346c621347bc9,0x6134b4620134c5d6,0x61347b5061347b60,0x61bc34601bcfb346,0x61361d4661bc3450,0xb34db6061d5d3460,0xe5d601347adb601f,0xc601347a1b606134,0xd50613ac506134a,0xd50613420d60614b,0x450613ea46061320,0x6134f5d6061ea]
theorem s8_l_5_1 : LevelN true s8_T 5 s8_d_5_1 := levelStep_fast (nl := 111) (nx := s8_x_4) (decH s8_P_5 114 [0x80fe30f0d30f8059,0x80f040fc80ff30fc,0xf60fe60f3297969d,0xfe80f0170f070f29,0xf370f270fe80fd80,0x70f670ff80f1a470,0xa0290870f140f297,0x70f293af80fa70f2,0xf4a220f095090fc,0x40f880f817340f24,0x90f196700f6480f4,0xf2020b20f2290f1,0x2020820f0390f3c2,0x929e70f540f0910,0x95640f6120f6f10f,0xf080f6f10f320f50,0x9490f180f196700,0x380f180f900f190f,0x690f590f220f680f,5083218601146639]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5 : List (List Nat) := (s8_d_5_0 ++ s8_d_5_1)
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := (LevelN_append s8_l_5_0 s8_l_5_1)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 355 = s8_d_5.length := by decide +kernel
def s8_P_6 : List (List Nat) := [[15,30,6,1,12,26,13,37,11,27,7,0,36,4,2,8],[14,3,31,16,18,33,42,25,34,10,20,93,100,9,41,44],[45,46,47,48,57,62,63,64,71,95,171,224,229,230,307,309],[310]]
def s8_d_6 : List (List Nat) := decS s8_W 157 [86810162474800791,0x134596201345eb72,0x3479620134579720,0x4d962013454c7201,0x51a6201329562013,0x50b6201319562013,0x945620174562013,0x1345720183457201,0x497201345c9725b0,0x6960613456201345,0xeb620ca135620135,0x7962013559620135,0xc6270d0135620135,0x5520135d96201354,0x1835620109552017,0x135c9625b0135620,0x613552013549620,0x5b01399620183996,0x399496201399c962,0x4296970613995201,0x90a7201343a62013,0xd7201340a6201342,0x13430d6201342906,0x7429720131929620,0xc720130942972013,0x183429720134298,0x3429c97208342962,0x4296203429496201,0x13462013ba460613,0x720130941a72040d,0x8341a6201341a8c,0x3419797061341a62,0x8962013419897201,0x720134190a720134,0x1962d72080d13419,0x62013419aa720134,0x20137419720134aa,0x941972013419fa7,0x4972018341972013,0x6061341962013419,0x201bb346201350d4,0x2013740b72b01345,0x37469720134fa0b7,0x49a62013749a7201,0x94620137b9472013,0xc726a0137472013b,0x2013743972013745,0x2010974620134396,0x7208374620183747,0x20374496201374c9,0x6201349c60613746,0x20834fa62082d134,0x1309479706134fa6,0x9b9472013472d620,0x201309442d720130,0x183094720134cb6,0x3094620130944972,0xd3462013452d6061,0xa7a0d0134520190,0x62018348a7201834,0x20183b947201348a,86793669805557159,0x1fb3462018fb3472,0x92d620183492d720,0x472018b834720134,0xd60618346206183,0xb520134ab601834c,0x9452013f9462013a,0x134526b01346201f,0x3b462013460d66b0,86802051463782419,0xb34c97e9013452e9,0x4b46201346c62018,0x4962016d13462013,0x7013449c0d606134,0xb347b7226d018b34,0xb346201347b62018,0xa2d6201bc3460618,0x6d6201347a606134,0x4606134db6061343,0x6061341b6061346d,0x67c061346061fb34,0x613456d6061347a,0x20166d346061345]
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 355) (nx := s8_x_5) (decH s8_P_6 1842 [0xf0d9645a7964891,0xa8a597a796a759b2,0xf067961a64679aa9,0xf1a6230f761a130,0x90630f530f430f33,0x9ba0b96830f730fa,0x30fb30f29a30fd94,0x9da0b9ca496d30fc,0xe96a96140f2b9ea4,0x6340fe9496240f16,0x2759e9540f6440f0,0xf59459340fca6163,0x40f59840f0fa3640,0x40fc40fb40fa40f9,0x3e40f8978959789d,0x89050f7673f40f07,0x6a30493250f7150f,0x50f350f49606230f,0xf49650f3550f7fa4,0xf02049020850f750,0xb50f303a50f7950,0x6296479203c50f06,0xfe50f2a79440fda,0xb2c50f650f79794,0x360f260f160f060f,0x903a60330f7a60b9,0xb90750f050fa40fb,0xf6d9660f560f0b2,0xf860ffa19298a76,0xf1160f20b150fb4,0xf60a60f46960f43,0xf60d60f602c60fb6,0xf29070f2f60fe60,0x270f67170f616953,0x260f7c40f49a370f,0x70f470f630f1aa32,0xfd40f32540f0ea5,0xf30850f670f33925,0x70f7660f770f2360,0x70f0970f6640f598,0xc70fb70f6767959a,0xf70fe70fd70f2a59,0xf36180f7676080f,0x480f380f7280f11,0x597680f580f110f6,0x89780f076e40f897,0xf7980f89880f7674,0xf065961a3689a80,0x80f1a6c80f761ab8,0x90f090ff80fe80fd,0x450f49390f0290f1,0x90f590f7490f970f,0xfb9496890f790f6,0xa49990f606c80fb7,0x90f0b90f606a90f3,0xf0d90f500f0203c,0x200a0f39f90f07e9,0x201a0f7950f0490,0x93a0f060a92a0f39,0x94964a0f76e9360a,0xa0fe95a0f0c70f6e,0x39a0f2a8a0f7a0f6,0xfd80f180f72a797,0xf3a0fb90f990fe8,0xa0fca0f1baa0f25a,0xb0f0b0ffa0fea0fd,0xa4b0f23b0f2b0f71,0xf280fd70fb90303,0xa0fc90f03af80f88,0xb0f01b5b0f27a0f6,0x29b0f08b0f27b0f6,0xfbb0f6970f19ab0f,0xf1bcb0f5980fe70,0x7075708b0f1b0f0b,0xfeb0f090f745db0f,0xf91c0f00c0f76fb0,0x3c0f602c0ff90707,0xc0f3902054c0f00a,0x2b0f190f380f695,0x97096c0f6707069,0x97f70f4095707c0f,0xf07099b0f3b0f70,0x80f680f080f3098c,0xfac0f9c0f39290fa,0xc0f4b0f28a0f0a90,0xfdc0fcc0f39ab0fb,0xf51951928c0f0db0,0xd0f404540fc0fec0,0x2d0f01d0f44a0450,0x50693d0f4a04042,0x240406904d0f6902,0x5d0f040947995409,0x7d0f6d0f39232309,0x768d0f25d0f00d0f,0x594599d0f0479424,0xf59459ad0f4640f,0xf059dd0f4cd0fbd,0x9192b469fd0f59ed,0xf3e0f2e0f21e0fd,0xe0f4bfa194693b4e,0x991949e0f648e0f7,0x6a18499ae0f4840f,0xfbe0fca4043ad0f,0xffe0fee0f3de0fce,0xd9940f8d0f4590f0,0xf40a40f3ca27a40,0x24f0f33f0f2f0f1f,0x8a29ed0f4019bd0f,0x19b40f404019cd0f,0x9196f0f4ee0f5f0f,0xa41947f0f7e0f196,0x8f0ffe0f99c40f09,0xf9f0f13dd0f2aa1,0x313d40fae0f04baf,0x798f0f6f0f30f0f1,0xcf0f29e40f89bf0f,0xf89ef0f189df0f0,0x19f40f79001f29ff,0x929101f5cf0f1929,0xfef0fcf0f01201f1,0x2913401f1301f050,0x50f0501fff0f2919,0x1f213119601f1191,0x1313250f201f0100,0x6801f701f03601f,0xf49ba0901f30ba49,0x1f4a01fba490350,0xf49a9d01fc01f49b,0xe01f490a9be0f450,0xf49111f1011ff01f,0x69311f3b311f4211,0x511f49411f38ce0f,0x3b690711f1611f19,0x11f2a01fde0f711f,0x610f550f690193b8,0xd9b11f69a11f911f,0xa2daa01fd11fc11f,0xf11f1e11f8650f36,0x3e01f49121f3021f,0x1f29419750ff01f0,0x1f19ee0f111f9991,0xea099fe0fa11f161,0x850f3b11f14b011f,0xb904930221f0f0f,0x21f02101321f950f,0x21f0321f819a50f4,0xf38198721f621f5,0x21f8183901821fb5,0x621f29421f2321f9,0x1fa21f0c50f821f2,0xa5a796412721f1b2,0x21895ae50f5a7912,0x98d0f89c21f0d11f,0xff21fe21f89d21f7,0x231f131f0aa0f031,0x6b1b50b431f3d95b,0x731fca0f7b5095b0,0x929831f090231f79,0x1f5b31fa31f931f0,0x1e31f0da0fd31fc3,0x31fe31f5bea0f292,0x1f4d11f141f041ff,0xf060f095b510924,0x1f341fa21fe11ffa,0xd21f7a641f541f44,0xf831f01829741fda,0x1f941f841f201f31,0x1f5341f8050b0fa4,0xf5160fe21f8a2913,0x5041f931f05291b0,0xac41f529841fb41f,0xf02b0fd41fc31f50,0x21f9a09529091441,0x9941f013b0f260ff,0x360f031f3aae41f0,0x51ff41f3914b0f2,0xf541f141f8a31f7b,0x1f392a41f1212641,9557337637658564,0x1f151f41121f4594,0x29351f3021f55925,0x5151f29451f5295,0x121251f315551f15,0xfe9551f1212451f0,0x493a0751f651ff01,0xf741f0120851f10,0xfa51f5009951f15b,0xf0a050b51f306b0,0x58b0f0720f7b0f56,0x51f509841f951f01,0x30ea09941f09b0fa,0x1f2017bab0f0660f,0x11f0f49020c51fa4,0xf58a92f0f498d51f,0x401f3f0fe51f31f0,0xa918a914f0f28585,0x1f4061f52182f51f,0xb5f0f2b1902b1991,0xf19481161f0760f2,0xf261f111fed0f860,0xc0f506b5341f0cb0,0x361f3760fb41f6be,0xc0f5d10f5095056b,0xf19461f951f131ff,0x861f761f661f5561,0xa61f395961f11939,0x513951519151091,0x61f291215861f812,0x61f4b0d0fdb0f197,0x461f07b601f6f0f2,0xfb61f121551fc41f,0x90c9051958510c61,0x40a60f4a842960fc,0x1f40fb0fd61f84a8,0x20f0291820f418e6,0x303fb0f0960f8188,0x92d0f041c0f0b60f,0x1ff61f0f9029f902,0x291f9418171f407,0x81f94a398180f901,0x183d0f402c0fc60f,0x60f82939029271f4,0x60f6986919371f2d,0xf60f30d60f87e0fe,0x950c31f0a054c0f0,0x8139693981851051,0xf4d0f6905c0f070f,0x1f471f69186917f0,0x571f0158183901d4,0x4270f991942170f4,0x1f170f671f99611f,0x95297c0f09370f77,0x999871f09a51f10,0xf01671f310910921,0xf0f5d0f8c0f81871,0x9910901098e41f18,0x18c90999098c9009,0x109991c912102109,0x1f861f099909c912,0x32a71f09971fc957,0x95a71f971f101812,0x5c71f295b71f2951,0xc71f39018123d71f,0xa810210a691d71f,0x313931691761f0a1,0x1f570f3931393139,0x670f3f71f1af0fe7,0x1f081f320f221f31,0x3912139281f31318,0x391051f393570f21,0xc51f391bc0f770f2,0x39481f313392381f,0x1681f392081f581f,0xd0fcc0f5a71f971f,0x81f313881f1781f6,0xc9b61f1212a81f19,0x12051f13af0f0121,0xf181f7d0fdc0f102,0x9b81f3169c61f381,0x209139d71fc71f13,0x5101851958123]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
theorem s8_n_6 : 157 = s8_d_6.length := by decide +kernel
def s8_P_7 : List (List Nat) := [[11,6,0,1,15,12,30,26,8,27]]
def s8_d_7 : List (List Nat) := decS s8_W 21 [0x9952013552013456,0x41a6201342962013,0x40b6201341962013,0x34fa620137462013,0x348c620130946201,0xb013462018346201,0x13449620134c9625,0x34a2d62018b34620,0x613452061346201,86824954342195413,2]
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 157) (nx := s8_x_6) (decH s8_P_7 507 [0xf2d00fa20f920f31,0xfd20fc20fd00fb20,0x30fd00ff20f0e20,0xf330f230f130f31,0xf730f630f530f143,0x3b30fa30f930f830,0xf30fe30fd30fc30f,0x340f240f140f040f,0x40f640f540f440f1,0x313a40f940f840f7,0x40fd40fc40fb40f1,0xfa20f050f2f40fe,0x350f250f3150f520,0x130f3550f5450f05,0xf200f5750f650f32,0x5b50fa50f950f850,0x232e50f3d50fc50f,0x3060f20f50f2300f,0xf300f160f232230f,0xf0460f3360f2260,0xf660f400fe20f56,0xf2960f350f860f76,0x330f3c60fb60fa60,0xf400fd60f30650f,0x70f400f0f60fe6,0xf01030270f3170f,0xf570f303470f0237,0x3770f4670f30430,0xfe00fa20f870f03,0xf440f530f1a70f97,0x670fd60fe00f2750,0xf0d70fc70fb70f12,0xf121080ff70fe70,0xf480f2380f280f18,0x1780f232680f1580,0x70fe60f51880f202,0xfa80f1980f21217,0x10fc80f434e20fb8,0xf850f540f630f12,0x1210f4f60f160f21,0x4e80f24c70fd80f0,0x4090f10180f1f80f,0xf0010f0290f1190f,0xf101490f0201390,0x10260f010f950f59,0xf7640f730f01010,0xf350f690fb40f70,0xf2b50fa50f890f79,0x700f0070f700f360,0x90fa90f7c70f990f,0xf7980f2380f280fb,0x7d90fc90f2070090,0x70a0f202f90fe90f,0xf03a0f72a0f1a0f2,0xf0c40f54740f830,0xf02900f3035a0f4a,0x2220f1017a0f6a0,0xf08019a0f8a0f02,0x1ca0fba0f0a00faa,0x40f930fea0fda0f0,0xf8082c50fd40f848,0xfa0f020a00f42480,0x90b0f2f10f20282,0x2b0f609ca0f1b0f2,0xe40f5095940fa30f,0xf2f10f0170f2d50f,0xb0f602090190f580,0x90f613164b0f0903,0x7b0f6b0f0605b0fd,0x8b0f321fa0f0a0f2,0xb0f121319b0f2021,0xf2bb0f62d90f613a,0x10ab0f18b0f601a0,0xff40f31a40fb30f0,0xfdb0fcb0f460fe50,0xfa80f1680f30270,0xc0f10290ffb0feb,0x2a0f3c0f2c0f1c0f,0x3a0f134c0f13b0f0,0xf15c0f020134b0f0,4311823552]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
theorem s8_n_7 : 21 = s8_d_7.length := by decide +kernel
def s8_P_8 : List (List Nat) := [[6,41,42,1,43,44,45,46,47]]
def s8_d_8 : List (List Nat) := decS s8_W 1 [2102085]
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 21) (nx := s8_x_7) (decH s8_P_8 24 [0xf0030f876543021,0xf430f330f230f13,0xf830f730f630f53,0xfc30fb30fa30f93,211]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)
def s9_T : Nat := 110339874523447688
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(3855,5,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,128,256]
def s9_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 8191 3 13 8192 67117057 549755813887 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P_5 : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := decS s9_W 1 [205060]
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_5 1 [0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)
def s10_T : Nat := 209983536720642794
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512]
def s10_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s10_P_4 : List (List Nat) := []
def s10_d_4 : List (List Nat) := decS s10_W 1 [205060]
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_4 0 []) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)
def s11_T : Nat := 792082670686178046
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s11_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P_3 : List (List Nat) := []
def s11_d_3 : List (List Nat) := decS s11_W 1 [205060]
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_3 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)
def s12_T : Nat := 110619287915921320
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,5,21)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : SliceProp true s12_R s12_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
theorem s12_s_1 : SliceProp true s12_R s12_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s12_B s9_B s9_L (by decide +kernel)
theorem s12_s_2 : SliceProp true s12_R s12_T (858993459,5,[3,0,2,4],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
theorem s12_s_3 : SliceProp true s12_R s12_T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
theorem s12_s_4 : SliceProp true s12_R s12_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s12_B s6_B s6_L (by decide +kernel)
theorem s12_s_5 : SliceProp true s12_R s12_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(252645135,6,[0,1,3,4],false),(4294901760,6,[0,1,2,3],false),(858993459,5,[3,0,2,4],false),(2863311530,4,[1,2,3,4],false),(202116108,3,[0,3,4],false),(3233857728,3,[0,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 23 [72639240001880112,4787273895903760,0x1103011102011003,0x303110203100302,0x1311031111021111,0x2100400000200103,0x2200200050211102,0x1121043020120041,12562]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,5,7,8,9,10,11,12,13,14,15,19,23,24],[0,1,2,4,6,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,128,256,512,1024,2048,4096,8192,16384,32768,524288,8388608,16777216]
def s12_QM : List Nat := [1,2,4,16,64,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 23 23 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xaa00aa00aa00aa,0x2222222222222222,0xffaaffaaffaaffaa,0xaa00aa00aa00aa00,0xfaf0faf0faf0faf0,0xeecceecceecceecc,0x5500550055005500,0xff220000ff220000,0xfca8fca8fca8fca8,0xff22ff22ff22ff22],[0x44cc44cc44cc44cc,0xffaa0000ffaa0000,0xaa88aa88aa88aa88,0xeeeeeeeeeeeeeeee,0xffccffccffccffcc,0x55aa55aa55aa55aa,0x54fc54fc54fc54fc,0xfeaafeaafeaafeaa,0x2aa02aa02aa02aa,0xee00ee00ee00ee00,0xee00ee00ee00ee,0xdd00dd00dd00dd00,0x3322332233223322,0xf0a0f0a0f0a0f0a,0xa8a8a8a8a8a8a8a8,0x5454545454545454],[0xfc00fc00fc00fc00,0xfc00fc00fc00fc,0x88aa88aa88aa88aa,0x3300330033003300]]
def s12_P_3 : List (List Nat) := []
def s12_d_3 : List (List Nat) := decS s12_W 2 [17976389076276]
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := by decide +kernel
def s12_P_4 : List (List Nat) := [[24,23]]
def s12_d_4 : List (List Nat) := decS s12_W 16 [0x7549042351690535,0x429651057651805,0x5180429510192651,0x9518019251019379,0x92351023d951042c,0x539958905235105,73517286201840209]
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decH s12_P_4 3 [1]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 16 = s12_d_4.length := by decide +kernel
def s12_P_5 : List (List Nat) := [[19,15,17,25,26,27,28,23,11]]
def s12_d_5 : List (List Nat) := decS s12_W 30 [0x1040a236104a9266,0x16904236104231a6,0x618042761042a236,0x966105375104276,0x9351042930961042,0x961043097961042,0x961019235101923,0x2361052309618042,0x234a510433a51805,0x423966890423510,0x1052339610523661,0x105236a6105235a6,0x61057a2361b90535,0x610423996105238a,17048474]
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 16) (nx := s12_x_4) (decH s12_P_5 67 [0xf704318810f07201,0xd10f201565430210,0x2e10f06410fe10f5,0x20ff10fd10f6f10f,0xf220f013120f010,0x20f510f320f0832,0x610f1420f0101401,0x10f01010620f520f,270576]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 30 = s12_d_5.length := by decide +kernel
def s12_P_6 : List (List Nat) := [[15,19,0,11,31,8,5,6,3]]
def s12_d_6 : List (List Nat) := decS s12_W 9 [0x61042376104a9236,0x6618042361042309,0x2351042339610423,0x23aa61b904236105,260]
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 30) (nx := s12_x_5) (decH s12_P_6 133 [0x10f810f101710f20,0x3b10fa10f10100f9,0xf1d10fc10f01200f,0xf1020f0541010e10,0x320f400f0220f120,0x620f4520f262420f,0xf520f27c10f2400f,0xf2120207720f700,0xf700f25920f2782,0xf710f52801064a2,0x28c20f5b20f248d1,0x20f2a00f62900f01,0xfe10f0900fd20fb,0xf720f620ff20f1e2,0x30f0010f3d20fc20,0xf013230f1130f30,0xf01010030f12133,0x10d00f01430f21c0,0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 9 = s12_d_6.length := by decide +kernel
def s12_P_7 : List (List Nat) := [[16,14,15,23,24,25,26,27,28]]
def s12_d_7 : List (List Nat) := decS s12_W 1 [1065525]
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 9) (nx := s12_x_6) (decH s12_P_7 17 [0xf2d10f0187650432,69240684048]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)
def s13_T : Nat := 16918030148870662856
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s13_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P_3 : List (List Nat) := []
def s13_d_3 : List (List Nat) := decS s13_W 1 [205060]
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)
def s14_T : Nat := 12316407014408104684
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s14_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P_3 : List (List Nat) := []
def s14_d_3 : List (List Nat) := decS s14_W 1 [205060]
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)
def s15_T : Nat := 12297336930112694984
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_s_0 : SliceProp true s15_R s15_T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
theorem s15_s_1 : SliceProp true s15_R s15_T (65535,4,[0,1,2,3],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
theorem s15_s_2 : SliceProp true s15_R s15_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(16711935,5,[0,1,2,4],false),(65535,4,[0,1,2,3],false),(4042322160,4,[0,1,3,4],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 5 [0x2100320100020010,50]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,9,11,13,14,15,19,21,23,25,27,29,31],[0,1,2,4,5,8,10,12,16,17,18,20,22,24,26,28,30])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048,8192,16384,32768,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096,65536,131072,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 5 5 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff00ff00ff00ff00,0xffccffccffccffcc,0xf0f00000f0f0,0xf0f00000f0f00000,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xaa00aa00aa00aa,0xe0e0e0e0e0e0e0e0,0xeeee0000eeee,0xf0f0c0c0f0f0c0c0,0xeeeeeeeeeeeeeeee,0x4444444444444444],[0xa0a0a0a0a0a0a0a0,0x5050505050505050,0xffffccccffffcccc,0xcccc0000cccc,0x7070707070707070,0xff88ff88ff88ff88,0xffff8888ffff8888,0xee00ee00ee00ee,9570295239278626,0xff44ff44ff44ff44,0xff50ff50ff50ff50,0xcceecceecceeccee,0xff00aa00ff00aa,0xf0f05050f0f05050,0xffc0ffc0ffc0ffc0,0xaa88aa88aa88aa88],[0xff00ffccff00ffcc,0x8888888888888888,0x2222222222222222,0xffffaaaaffffaaaa,0xaaaa0000aaaa]]
def s15_P_3 : List (List Nat) := []
def s15_d_3 : List (List Nat) := decS s15_W 5 [0x7804520394352904,937403539822149]
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 5 = s15_d_3.length := by decide +kernel
def s15_P_4 : List (List Nat) := [[7,8,5,6,9,4]]
def s15_d_4 : List (List Nat) := decS s15_W 30 [0x53c921053410b95,0x91053525905d9421,0x2103953210e95342,0x530a21053210f954,0x1054107965352069,0x2a105471089531a2,0x2101965271019532,0x5344a10532103a5,0x7180535280535a21,0x5410096535200954,0xa95993520532106a,0x5210655271053520,0x37a21053449105]
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 5) (nx := s15_x_3) (decH s15_P_4 13 [0x4104110032352]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 30 = s15_d_4.length := by decide +kernel
def s15_P_5 : List (List Nat) := [[1,4,0,12,8,14,15,17,19]]
def s15_d_5 : List (List Nat) := decS s15_W 17 [0x34259106342108a6,0x34210696342109a6,0x3421089634210796,0x6aa3421063210195,0x96342180634210ba,0x2106352105342100,0x710534210a969934,0x421065342106642]
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 30) (nx := s15_x_4) (decH s15_P_5 69 [0x42700f1600f500f0,0x1b00f2a00f10900f,0x210f7010f65d00f3,0xf610f0510f410f83,0xa10f910f810f1710,0xf810f3c10f54b10f,0xff10fe10fd10fa10,0x220f0120fd10f020,0x10f28200f70e10f1,0xf06202200ff10f09,0x20fb10f0410f300,12303]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 17 = s15_d_5.length := by decide +kernel
def s15_P_6 : List (List Nat) := [[4,1,0,5,6,7,8,9,10]]
def s15_d_6 : List (List Nat) := decS s15_W 1 [3416325]
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 17) (nx := s15_x_5) (decH s15_P_6 27 [0xf2b00f08176543,0xf0f00f1e00fd00fc,0xf20210f110f2010,5570372366641]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)
def s16_T : Nat := 646839366466537722
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,2048]
def s16_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P_3 : List (List Nat) := []
def s16_d_3 : List (List Nat) := decS s16_W 1 [205060]
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)
def s17_T : Nat := 36239405043728268
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) s17_B s7_B s7_L (by decide +kernel)
theorem s17_s_1 : SliceProp true s17_R s17_T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) s17_B s16_B s16_L (by decide +kernel)
theorem s17_s_2 : SliceProp true s17_R s17_T (21845,3,[3,1,2],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
theorem s17_s_3 : SliceProp true s17_R s17_T (13369548,3,[4,2,0],true) := mkSlice (w := 2) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(4042322160,5,[0,1,3,4],false),(2863311530,4,[1,2,3,4],false),(21845,3,[3,1,2],false),(13369548,3,[4,2,0],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 6 [9025001894182928,268500995]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,7,8,9,10,11,12,13,15,23],[0,1,4,5,6,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,128,256,512,1024,2048,4096,8192,32768,8388608]
def s17_QM : List Nat := [1,2,16,32,64,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 6 6 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c0,0xff00ffccff00ffcc,0xcccc0000cccc,0x8080808080808080,0x4040404040404040,0x8888888888888888,0x4444444444444444,0xffffff00ffffff00]]
def s17_P_3 : List (List Nat) := []
def s17_d_3 : List (List Nat) := decS s17_W 1 [25908]
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_3 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := by decide +kernel
def s17_P_4 : List (List Nat) := [[6,2,5]]
def s17_d_4 : List (List Nat) := decS s17_W 4 [0x3750215095021585,1678987301]
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decH s17_P_4 4 [33]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := by decide +kernel
def s17_P_5 : List (List Nat) := [[4,0,3,8,5,2,6,7,1]]
def s17_d_5 : List (List Nat) := decS s17_W 5 [0x3502412950241195,0x2413602413760215,912]
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decH s17_P_5 15 [0x900f308760152041,50]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 5 = s17_d_5.length := by decide +kernel
def s17_P_6 : List (List Nat) := [[4,3,1,0,6,7,8,9,10]]
def s17_d_6 : List (List Nat) := decS s17_W 1 [147765]
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 5) (nx := s17_x_5) (decH s17_P_6 21 [73782732884619329,98343]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)
def s18_T : Nat := 2111612081635456
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_s_0 : SliceProp true s18_R s18_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s18_B s9_B s9_L (by decide +kernel)
def s18_Z : List SliceD := [(3435973836,6,[0,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[7,15,16,17,18],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [128,32768,65536,131072,262144]
def s18_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,4096,8192,16384,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s18_P_6 : List (List Nat) := [[0]]
def s18_d_6 : List (List Nat) := decS s18_W 1 [4399365]
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_6 1 [0]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)
def s19_T : Nat := 110544383686261640
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,9,25)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_s_0 : SliceProp true s19_R s19_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
def s19_Z : List SliceD := [(252645135,6,[0,1,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,7,8,9,11,12,13,15,19,23,24],[0,1,2,4,5,6,10,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,128,256,512,2048,4096,8192,32768,524288,8388608,16777216]
def s19_QM : List Nat := [1,2,4,16,32,64,1024,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s19_P_6 : List (List Nat) := [[0]]
def s19_d_6 : List (List Nat) := decS s19_W 1 [4399365]
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_6 1 [0]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)
def s20_T : Nat := 2870455493604010
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,3,11),(4,5,21)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_s_0 : SliceProp true s20_R s20_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s20_B s10_B s10_L (by decide +kernel)
theorem s20_s_1 : SliceProp true s20_R s20_T (2863311530,4,[3,4,2,1],true) := mkSlice (w := 1) s20_B s13_B s13_L (by decide +kernel)
theorem s20_s_2 : SliceProp true s20_R s20_T (61680,3,[0,3,1],false) := mkSlice (w := 4) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(858993459,5,[0,2,3,4],false),(2863311530,4,[3,4,2,1],true),(61680,3,[0,3,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [131088]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,7,9,12,13,17,19],[0,2,4,6,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,128,512,4096,8192,131072,524288]
def s20_QM : List Nat := [1,4,16,64,256,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xffffccccffffcccc,0x3300330033003300,0xf0f05050f0f05050,0xf0f0f000f0f0f000,0xaa00aa00aa00aa00,0xaa00aa00aa00aa,0xaaaa0000aaaa,0xffffff00ffffff00,0x50f050f050f050f0,0xcceecceecceeccee,0xffff3300ffff3300],[56075093029632,0xff00cc00ff00cc00,0xaaa0aaa0aaa0aaa,0xccfcccfcccfcccfc,0x3333330033333300,0xa0a0a0a0a0a0a0a0,0xf000f000f000f000,0xf000f000f000f0,0xff000000ff00]]
def s20_P_3 : List (List Nat) := []
def s20_d_3 : List (List Nat) := decS s20_W 2 [350044362500]
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_3 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := by decide +kernel
def s20_P_4 : List (List Nat) := [[4,3,2]]
def s20_d_4 : List (List Nat) := decS s20_W 14 [0x523009652140495,0x7405230619521359,0x6921305513029521,0x539513052130795,0xa905213499521893,0x2184052130b95213]
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decH s20_P_4 4 [513]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 14 = s20_d_4.length := by decide +kernel
def s20_P_5 : List (List Nat) := [[2,1,10,4,6,8,11,3,5]]
def s20_d_5 : List (List Nat) := decS s20_W 10 [0x2134009621340c96,0x2134029621340196,0x9406521305213065,0x340621340e96213d,36507483519265]
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 14) (nx := s20_x_4) (decH s20_P_5 30 [0xf05700f1408371,0xf02c00f6514329,0xff00f60e00fd00f0,2101264]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 10 = s20_d_5.length := by decide +kernel
def s20_P_6 : List (List Nat) := [[1,2,0,3,4,5,6,7,8]]
def s20_d_6 : List (List Nat) := decS s20_W 1 [2176005]
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 10) (nx := s20_x_5) (decH s20_P_6 17 [0x900f871620542031,0xc00fb00fa00f0]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)
def s21_T : Nat := 9845019008500271264
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 100000 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,128,2048,32768]
def s21_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 4095 4 12 4096 68736258049 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P_3 : List (List Nat) := []
def s21_d_3 : List (List Nat) := decS s21_W 1 [205060]
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_3 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)
def s22_T : Nat := 12320910682756000508
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_s_0 : SliceProp true s22_R s22_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(13107,3,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 100000 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s22_QM : List Nat := [1,2,256,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P_3 : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := decS s22_W 1 [205060]
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_3 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)
def s23_T : Nat := 12307489837665811660
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,8,12),(3,4,12),(4,9,25)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_s_0 : SliceProp true s23_R s23_T (858993459,4,[3,0,2,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
theorem s23_s_1 : SliceProp true s23_R s23_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s23_B s22_B s22_L (by decide +kernel)
theorem s23_s_2 : SliceProp true s23_R s23_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) s23_B s4_B s4_L (by decide +kernel)
def s23_Z : List SliceD := [(858993459,4,[3,0,2,4],false),(4278255360,4,[0,1,2,4],false),(252641280,3,[0,1,3],false)]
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
def s23_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [131088]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,6,7,10,11,12,13,14,15,18,19,22,23,25,27,29,31],[0,1,4,5,8,9,16,17,20,21,24,26,28,30])
set_option maxRecDepth 100000 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,64,128,1024,2048,4096,8192,16384,32768,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s23_QM : List Nat := [1,2,16,32,256,512,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s23_P_5 : List (List Nat) := [[0,1,2]]
def s23_d_5 : List (List Nat) := decS s23_W 1 [4399365]
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_5 6 [66064]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)
def s24_T : Nat := 38486995789986744
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_s_0 : SliceProp true s24_R s24_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(252645135,5,[0,1,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,5,7,8,9,11,12,13,15,19,23],[0,1,2,6,10,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16,32,128,256,512,2048,4096,8192,32768,524288,8388608]
def s24_QM : List Nat := [1,2,4,64,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s24_P_5 : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := decS s24_W 1 [4399365]
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_5 1 [0]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)
def stop_T : Nat := 5764872428062943914
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,25,29),(3,21,29),(4,3,19),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[2,3,5,0,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,8,[5,3,1,0,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,7,[4,5,3,1,2],true) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (14757395258967641292,7,[2,5,3,0,4],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,3,5,1,0],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[2,5,1,0,4],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,3,1,5,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (281470681808895,6,[2,0,1,5,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (18446744069414584320,6,[2,3,1,0,4],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (18374686483949813760,6,[2,5,1,0],false) := mkSlice (w := 24) stop_B s9_B s9_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (3674993371882992384,6,[2,5,0,4],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (3689292520605548544,6,[2,3,5,0],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (17361376567555522560,6,[3,5,1,0],false) := mkSlice (w := 20) stop_B s9_B s9_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (3689348813882916864,5,[2,3,0,4],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (14699973487531969536,5,[2,5,0,4],false) := mkSlice (w := 10) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (67555025218437360,5,[0,1,5,4],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (4222189076152335,5,[0,1,5,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (2459565876494606882,5,[4,5,3,2],true) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (17361641477096079360,4,[3,1,0,4],false) := mkSlice (w := 36) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (723401728380766730,4,[4,5,3,1],true) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (12249977906276641280,4,[4,5,1,2],true) := mkSlice (w := 9) stop_B s14_B s14_L (by decide +kernel)
theorem stop_s_21 : SliceProp true stop_R stop_T (3458817291183992832,3,[5,0,4],false) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_22 : SliceProp true stop_R stop_T (13245679143948,3,[0,5,3],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_23 : SliceProp true stop_R stop_T (93823560581120,3,[2,1,3],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_24 : SliceProp true stop_R stop_T (4919131751843889152,3,[4,3,2],true) := mkSlice (w := 34) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_25 : SliceProp true stop_R stop_T (56075093029632,3,[2,0,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_26 : SliceProp true stop_R stop_T (13835269164735971328,3,[5,0,4],false) := mkSlice (w := 14) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_27 : SliceProp true stop_R stop_T (224300372118528,3,[2,0,5],false) := mkSlice (w := 10) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[2,3,5,0,4],false),(17361641481138401520,8,[5,3,1,0,4],false),(12297829382473034410,7,[4,5,3,1,2],true),(14757395258967641292,7,[2,5,3,0,4],false),(18446462603027742720,7,[2,3,5,1,0],false),(18374966859414961920,7,[2,5,1,0,4],false),(1085102592571150095,7,[0,3,1,5,4],false),(281470681808895,6,[2,0,1,5,3],false),(18446744069414584320,6,[2,3,1,0,4],false),(18374686483949813760,6,[2,5,1,0],false),(3674993371882992384,6,[2,5,0,4],false),(3689292520605548544,6,[2,3,5,0],false),(17361376567555522560,6,[3,5,1,0],false),(3689348813882916864,5,[2,3,0,4],false),(14699973487531969536,5,[2,5,0,4],false),(67555025218437360,5,[0,1,5,4],false),(4222189076152335,5,[0,1,5,4],false),(2459565876494606882,5,[4,5,3,2],true),(17361641477096079360,4,[3,1,0,4],false),(723401728380766730,4,[4,5,3,1],true),(12249977906276641280,4,[4,5,1,2],true),(3458817291183992832,3,[5,0,4],false),(13245679143948,3,[0,5,3],false),(93823560581120,3,[2,1,3],false),(4919131751843889152,3,[4,3,2],true),(56075093029632,3,[2,0,5],false),(13835269164735971328,3,[5,0,4],false),(224300372118528,3,[2,0,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 386 [0x2100060300100000,0x31210031010030,0x3231004331004301,0x3100322100321100,9324959188975632,0x4231004201002131,0x1300200512300200,0x2230020041112052,0x2005123022000205,0x522310200532210,0x31111053221220,0x5423122002103132,0x312200522312200,0x3242020020312042,0x4302001004302005,0x3200522433200210,9293291858231363,0x2005413202003201,0x321320200542320,0x32020032040220,0x3204122004101002,0x422200210320200,0x320032110020032,0x2005003212003211,0x321422200510321,0x232320054032120,0x3232005123232005,0x3200200323200541,0x32342220021032,0x2103222001003222,0x313110322422200,0x52210020021111,0x1004232004201002,0x411100200303190,4505880792142102,0x5322022005322002,0x413200210410200,0x1010053121020021,0x2102005422102002,0x3200420210200211,0x53142020021042,0x5124202005024202,0x71303110300110,0x2030016043010320,0x3002504321604221,0x80301300210511,0x1051230025030211,0x3023032103003022,0x210503320200030,0x51130021052130,0x1203101c05223022,72639239985037569,4510412552999472,0x2021005003112102,0x520311200311120,0x1212060052031130,0x1206025203113004,0x1100120323190420,0x2031219010212001,0x6514203123001031,0x312300522100220,0x3020030219061242,0x2005214302005024,0x420203220522430,0x62243010030009,0x4303006325421003,72131274206155008,0x133000c03111c021,0x2104303002104304,0x632210430300651,0x54032020030212,0x1003006214332103,0x300210120622433,0x43330062243321,0x2005122002002101,0x1210433300512202,0x63221043330065,0x1033232001003232,0x3323300320323200,0x50232020032010,0x3112132205123202,0x210200530200200,0x2020042031122053,0x2203114222201003,0x2500320300210311,0x2030051230021061,0x3204123006125023,0x612320210300612,0x254032030021312,0x3006125403203006,72954822691787552,0x104013102c032132,0x4123000312113002,72112582505268000,0xb065132040230021,0x2006322103203000,0x523301210533210,0x2121020042331129,0x3012103012112103,0x12104033112c0513,0x30030111054030,0x3211003003215221,0x321411100300653,0x30032110041230,0x3211003006103211,0x620411321300640,0x1030065332121030,0x5103213006403212,0x23004003112c0600,0x3221129061032142,0x3032103123132904,0x411100323300211,0x2330010041232330,0x3003131c06534113,0x1302210651210323,0x41110032230021,0x3223001003224123,0x322213300210100,0x2230032210320010,0x3003121c06204113,0x2313210632210322,0x1110221021013050,0x1012105324132102,0x1190532102210530,79100181872771088,0x2906205311003003,0x413301290410301,0x1043020129020016,0x5231002005002112,0x190402160322160,0x2110030010019030,0x2104321032906305,0x2100412300542102,9294318087110754,0x1003006204111003,0x300101110622412,0x2010030063221010,0x6324201003006314,0x300612420100300,0x2010330063242310,0x6324201033006314,0x1300632423103300,0x102111c063252041,0x2103006025324133,0x543210200632413,0x1030063254221030,0x2112103006302112,0x612420210300653,0x2030061253242030,0x2001021906125024,0x2532423300502423,0x1061253242330060,0x3022603201032000,0x1310420103200511,0x30131062130030,0x6213003023106214,0x2310632400302310,0x1316004162140030,0x1900705311002203,72092780038001425,0xb100140331129021,0x4301004000810210,72131278504595984,0x1119031319073221,0x7326204114304002,0x420220521433210,0x2243321010040021,0x4006532114333107,0x3400761210433100,0x1022073221010043,0x6123231003005312,0x3300521512300310,0x1342232061232010,0x3102902101a03112,0x210420311320421,0x101902134222200e,0x7633213201034003,0x260653211300310,0x2210032230052230,0x1003003003132606,72112586805686800,0x3321010330073221,0x3012113101001d06,0x1102310302160650,0x221020119030121,0x4124001031903011,0x411260763321100,0x2041132110040053,0x7603214111004007,0x1290653321103300,0x1032110330040031,0x3006125003213006,0x3100400603510321,0x210231076341132,0x4003021022102113,0x2400720411100322,0x1131073221010032,0x1c03011c06524002,0x1310533100200303,0x2210030063110221,0x6421022113105305,0x412200520100200,9026716711346192,0x2012906122021003,0x1260402411260413,0x4053110231043141,0x4132105311022106,0x400543313260502,0x30073262041110,0x1013022106432101,0x712632423103400,0xf072041110043040,0x7204111004305000,0x51503210230832,0x231326020110329,0x7603012111024103,0x4202101003000a1,0x311022114103221e,0x6221002104007406,0x3411533100400630,0x5341152010040075,0x1e05315201003407,256]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,9,11,13,15,17,21,25,33,34,35,37,38,39,44,45,46,47,60,62],[0,2,4,6,8,10,12,14,16,18,19,20,22,23,24,26,27,28,29,30,31,32,36,40,41,42,43,48,49,50,51,52,53,54,55,56,57,58,59,61,63])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,512,2048,8192,32768,131072,2097152,33554432,8589934592,17179869184,34359738368,137438953472,274877906944,549755813888,17592186044416,35184372088832,70368744177664,140737488355328,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,4,16,64,256,1024,4096,16384,65536,262144,524288,1048576,4194304,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,68719476736,1099511627776,2199023255552,4398046511104,8796093022208,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 386 386 2199023255551 23 41 2199023255552 (ofL [2199023255553,4194304,17592186044424,33554432,140737488355392,268435456,1125899906843136,2147483648,9007199254745088,17179869184,72057594037960704,137438953472,576460752303685632,1099511627776,2097152,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xf000f000f000f000,0xff00ff0000000000,0xaaaaaaaa00000000,0xfcccfcccfcccfccc,0xfff0fff00000000,2863311530,0x5555555500000000,0xaaaa0000aaaa0000,0xf000f000f000f00,0xffffffffaaaaaaaa],[0xffff000000000000,0xeeeeeeeecccccccc,0xffffff0000000000,0xff000000ff00,0xffffff00ffffff00,0xffccffcccccccccc,0xffffcccccccccccc,0xff00ff00000000,4294901760,0x55005500ff00ff00,0xffff0000aaaa0000,0xfffffffff000f000,0xaaaaaaaaaaaa,0xf0f0f0f000000000,0x5555ffff00000000,0xfff00000fff0000],[0x55555555aaaaaaaa,0xfff0f000fff0f00,0x5555000055550000,0xff00ff0055005500,0xaaaaffff00000000,0xaa00aaaaaaaaaa,0xff00ff00aa00aa00,0xaaaaaaaa0000aaaa,0xfff0fff0aaa0aaa,0xffff00ff00000000,0xff00ff00ff00,0xffffffffaaaa0000,0xffaaffaaaaaaaaaa,0xff000000ff0000,0xffaaff00aaaa0000,0xaaa0aaa0aaa0aaa],[0xaa00aa00aa00aa00,4278255360,0xa000a000aaaaaaaa,0xf000f000f000f0,0xfcccfccca888a888,0xffff00000000,0xffaaffaaff00ff00,0xfcccfccc00000000,0xafafafaf00000000,0xffff0f0f00000000,0x3333333322222222,4042322160,4241292492,0x5500550055005500,0x55550000ffff0000,0xaaff0000aaff0000],[0x5500ff005500ff00,0xf000f00ff00ff00,0xf0f00000f0f0,0xffffffffff00ff00,0xa0a0a0a0a0a0a0a0,0xffffffff55550000,0xf000f000faaafaaa,0xaaaaaaaaa000a000,0x5f005f005f005f00,0x5f5f5f5f00000000,0xaaaa000000000000,0xddddccccddddcccc,0xff00ff000f000f00,0xff00ff000000ff00,0xfaaafaaafaaafaaa,0xaa00aa00aa00aa],[0xfff0f0000000000,0x54445444fcccfccc,0xf0f0f000f0f0f000,0xa000aaaaa000aaaa,0xff00ff00aa000000,0xffff000055550000,0xf000f0ff00000000,0xff00ff00aaaaaaaa,0xffffffcccccccccc,0xff55ff0055550000,0xff00ffaaaaaaaa,0xaaaa0000ffff0000,0xfaaafaaa00000000,0xaaffaaff00000000,0xf000ffff00000000,0xff0000ffff0000],[0x50505050f0f0f0f0,0x5050505050505050,0xffffff0055555500,0xf0fff0ffa0aaa0aa,0xf0fff0fff000f000,0xf0000000ffff0000,733007751850,0x5444544454445444,0xff00ffff00000000,0xaa00aa0000000000,0x5500ff00ff00ff00,0xf0f0f0f0a0a0a0a0,0xffffaaaaaaaaaaaa,0xaaaa0000aaaa,0xff000000ff000000,0xf000f000a000a000],[0xf555f55500000000,0xa888a888a888a888,0xfccc0000fccc0000,0xffff0000f0000000,0xffaaffaa00000000,0xf000f000f0f0f0f0,0xfaaafaaaf000f000,0xf0f00000f0f00000,0xafff0fffaaaa0000,0xa888fccca888fccc,0xffffff00aaaaaa00,0xfcccfcccfccc,0xffffffaaaaaaaaaa,0xf0a0f0a0f000f000,0x55005500ff005500,0xeeeeeeeecccceeee],[0xffffffffa0a0a0a0,0xaf00af00af00af00,0xffff550055005500,0xff0fff0f00000000,0xccccffccccccffcc,0xff00ff00ffaaffaa,0xaa00aaaaaa00aaaa,0xff00ffff00ff00,0x55ff55ff00000000,0xffffffffffff0000,0xf000f0f0f000f0f0,0xaaaaaaaa00aa00aa,0xfff0fff0aaa0000,0xafff0000aaaa0000,0xfaaaf000faaaf000,0xffffff00f000f000],[0xeeee00eecccc00cc,0xeee0eee0ccc0ccc,0xeeeecccccccccccc,0xffffccccddddcccc,4205509290,0xafffafffaaaaaaaa,0xf000f000fffff000,0x5f005f00ff00ff00,0xaaa0aaa00000000,0xffffffff0fff0000,0xffccffccddccddcc,0xff00ff00f000f000,0xf000ff00f000ff00,0xaaaaaaaaffffaaaa,0xffffffffaa00aa00,0xff55ff5500000000],[0xddccddccddccddcc,0xffffff00aaaa0000,0xffffff000fff0000,0xffffff0000ff0000,0xaa88ffcc8888cccc,0xfaaa0000faaa0000,0xf5550000f5550000,0xffffffff0aaa0aaa,0xffffffff00ff0000,0x5500ffff00000000,0x55005500ffff5500,0x5500ff0000000000,0x55555500ffffff00,0xf555f000f555f000,0xaaaaffaa0000ff00,0xaaaa0000aaaaaaaa],[0xf0f0f0f0f0f00000,0xff00ff00ff000000,0xff00aaaaffaa,0xf555f555f000f000,0xa0a0aaaaaaaa,0xfffff000f000f000,0xaaaaaa0000000000,0x5555550000000000,0xaa00aaaa0000aaaa,0xaaaaaaaaaa00aa00,0xffffffff0000,0xffaaffaaffaaffaa,0xf050f050f050f050,0xa0a0a0aaaaaaaaa,0xaa00aa00aaaaaaaa,0xf0f0f0f0f000f000],[0xf000f0ffa000a0aa,0xfaaaf000f000f000,0xf000f000a0000000,0xf0fff0ffa0aa0000,0x5fff0fff55550000,0xafaa0f000f000f00,0x1111111122222222,0xf000ffffa000aaaa,0x333033302220222,0xf000f005f005f00,0xf000f000a000a00,0xffffffffa888a888,0x5777577700000000,0xfffffffffccc0000,0xa000aaaaaaaaaaaa,0xffff00fff0000000],[0xfff0ccc0ccc0ccc,0xffffffffaaff0000,0xafaf0f0f00000000,0xaf00af000f000f00,0xee00ee00cc00cc00,0xee00ee00cc00cc,0xaaaafafa0000f0f0,0xeecceecccccccccc,0xafffaaaaafffaaaa,0x5555555550005000,0xaa00aaaaaaaa,0xaa88aa8888888888,0xaaaa0a0a00000000,0xff00550055005500,0x55ff000055ff0000,0xffffffff55005500],[0x5050f0f05050f0f0,2863267840,0xcccceeeecccceeee,0xffff555500000000,0xa0a0a0a000000000,0xffffaaaaffff0000,0xaaaa00000000,0xaa00aa00000000,0x3333333333330000,0xff00ff00ff0000,0xaaaa00aaaaaa00aa,0xffff000000ff0000,0xf0f0f0f0f0f0,0xafff0f00aaaa0000,0xf000f0ffaaaaaaaa,0xfcccfccca8880000],[0xfff0f00afffafaa,880414620876,0xffffffffa000a0aa,0x5fff5f5500000000,0xffffff00ffff0000,0x5555ff0000000000,0xfaa0f000aaa0000,0xddd0ccc0ddd0ccc,0xdd00ccddddcccc,0xaaaaffffa000f000,0xffddffccddddcccc,0x55005500aa00aa00,0x55005500aa00aa,0x33003322222222,0xffffffccddddddcc,0xa888a888fcccfccc],[0xaaaffff00000000,0x222aaaa0222aaaa,0xff00ff0003000300,0x333ffff00000000,0xafffafaaafffafaa,0xa000a0aaa000a0aa,0xffffffff0fff0f00,0x5fff555500000000,0xaaaaaaa0000aaaa,0x5577557700000000,0xaaff000000000000,0xaaff00ff00000000,0xf0f0f0f0a0a00000,0xaaa00000aaa0000,0x5555ff005555ff00,0xaa0000aaaa0000],[0x55ff00ff00000000,0xaa00ff0000000000,0x5050f0f0f0f0f0f0,0xaafaaafa00f000f0,0x55aa55aaff00ff00,0xaa00ff000000ff00,0xffff00ffaaaa00aa,0xffffff00ffaaff00,0xff005500ff00,0xffffff00ffffaa00,0xff00aa00ff00,178916010,0xfff000000000000,0xffffaaffaaaaaaaa,0xffaa0000aaaa0000,0xff55000055550000],[0x5544554444444444,0xffcc0000cccc0000,0xffffafafaaaaaaaa,0x5555050500000000,0xff000f000f000f00,0xffffffff00aa00aa,0xffffaaaa00000000,0xffffffff0000aaaa,0xaa00ff00aa00ff00,0xff00ff00aa00aa,0xf0f0f0f050505050,0xf0f0aaaafafa,0xaa00aa00ff00ff00,0xffffffff0000f0f0,4294967040,0xaaaaaaaa0a0a0a0a],[0xaaaaaaaaaaaa0000,0xf0f0f0f00000f0f0,0xfff0fff0aff0000,0xf0fff0ffa0ff0000,0xffaaff000aaa0000,0xf000f000f500ff00,0xf0a0f0a0f050f050,0xfcccfccceccceccc,0xffffff0005550500,0xffffff000aaa0a00,0x54445444fccc5444,0xffff5f00ffff5500,0x5fff5f0055555500,0xfff0faa0aaa0aaa,0xfff0fcc0ccc0ccc,0xafffafaaaaaaaaaa],[0xa000a0aaaaaaaaaa,0x5555a5a5aaaaaaaa,0x555555aaaaaaaaaa,0xffaaffaa5f005f00,0x5f005f00ffaaffaa,0xffff5f005f005f00,0x5f005f00ffff5f00,0xefefcccccccccccc,0xffafff00ff00ff00,0xafffafaf00ff0000,0xaf00afaf00000000,0xafafafaf00af0000,0x5050fafafafafafa,0xf0fff0ffa000a000,0x3333333322330000,0xeeffcccccccccccc],[0xffffddccddccddcc,2868838400,0xaaff88cc88cc88cc,0xf000f005f00ff00,0xf000f000a000000,0xf555ffff00000000,0x5555ffff5000f000,0xafaa0f00ffaaff00,0xffaaff00afaa0f00,0xf0a0f000a0a00000,0xf0a0f000a0a0000,0xeeccffcccccccccc,0x5f550f00ff55ff00,0xff55ff005f550f00,0xf010f010f030f030,0xfeeefeeefcccfccc],[0xaf000f000f000f00,0x5000f000f000f000,0x5000f000f000f00,0x5555aaaaffff0000,0x50505050a0a0a0a0,0xceeeceeecccccccc,0xa888a88800000000,0xafffaaaa0fff0000,0xa000aaaa00000000,0xf333f333f222f222,0xf0ff0000a0aa0000,0xf0f0f005f5f5f00,0xf0fff0f0a0ffa0a0,0xfff0f0f0aaa0a0a,0xff000f00af000f00,0xf0f0f000f0a0f000],[0xccccffccddccffcc,2827528328,0xfcccfccc54445444,0xfff0000afffaaaa,0x5fff55550fff0000,0x555ffff00000000,0xfeeefeeecccccccc,0xfaaafaaafaaa,0xfaaafaaa0000faaa,0xffffffff54445444,0xabbbabbb00000000,0x2220222aaaaaaaa,0xaaaaaaaa02220222,0xeccceeeeeccceeee,0xaaaaaaaa0aaa0000,0xaaaaaaaaa000aaaa],[0xaaa0000aaaaaaaa,0xf000ff0000000000,0xeeeeeeeeeccceccc,0xaaaa0aaaaaaa,0x5f005f0055005500,0xfffff0fff000f000,0xfaa0faa0aaa0aaa,0xa0aaa0aaa000a000,0x5055505550005000,0xeeeecececccccccc,0xf0f0f0a0a0a0a0a0,0xff00ffaaaa00aaaa,0xffaaffaaaa00aa00,0xaaffaaffffaaffaa,0x55005555005500,56294995329024],[0xa0ffa0ff00000000,0xa0a0ffff00000000,0xff00ff00a000a000,0x5f005f00000000,0xa0ffa0a0a0ffa0a0,0x5f5f5f5f5f005f00,0xa0ffa0ffa0a0a0a0,0xffffa0a0a0a0a0a0,0xa0a0a0a0ffffa0a0,0x50ff50ff00000000,0x5050ffff00000000,0xffafffafff00ff00,0xaf00af00000000,0xafaf000000000000,0x50500000ffff0000,0x50ff505050ff5050],[0xafafafafaf00af00,0x50ff50ff50505050,0xffff505050505050,0x50505050ffff5050,0x55ffffff00000000,0xaa00ffff00000000,0xaaffaaffaa00aa00,0xffffaa00aa00aa00,0xaa00aa00ffffaa00,0xf0a0f0affaaffaa,0xffaaffaa0f0a0f0a,0xffeeffeecccccccc,0xf0a0f0a000000000,0x500050f0f0f0f0,0xf050f05000000000,0xf0faf0fa00aa00aa],[0xaa00aaf0faf0fa,0xffaaffaa00aa00aa,0x55000000ffff0000,0xaf000f00af000f00,0xddccffccddccffcc,0x3333333322220000,0x5050f0f000000000,0xfafaf0f0aaaa0000,0xaaaa0000fafaf0f0,0xaaaa0000ffaaff00,0xaaaaffffaaaa0000,0xffffeeeecccccccc,0xffffaaaa0000aaaa,0xa0a0f0f000000000,0xf5f5f0f055550000,0x55550000f5f5f0f0],[0x55550000ff55ff00,0xe0e0e0e0c0c0c0c0,0xeeee0000cccc,0xececececcccccccc,0xffa0ffa0ff00ff00,0xcceecceecccccccc,0xf050f050f0f0f0f0,0xffaaff00ff00ff00,0xcccceeeecccccccc,0xaaaa00aa00000000,0xaaffaaaa00ff0000,0xaa00aaaa00000000,0x55555555ff00ff00,0xaaaaaaaaff00ff00,0x55555555ffff0000,0xaaaaaaaaffff0000],[0xffff0f0faaaa0a0a,0xff00ffffaa00aaaa,0xff000055ff0000,0xffffaaaaaaaa,0xffff0000aaaaaaaa,0xf0f05050f0f0,0xf000f000f0a0f0a0,0xf000f0aafaaafa,0xff0000aaffaaaa,0x5555f5f50000f0f0,0xaaaaaa00ffffff00,0x5555ff550000ff00,0x55ff555500ff0000,268369920,0x55f555f500000000,0xaaaaaaaa00a000a0],[0xa000a0aaaaaaaa,0x5555f5f500000000,0xaaaaaaaa0000a0a0,0xa0aaa0aa00aa00aa,0xa0a0aaaa0000aaaa,0xf0fff0f000ff0000,0xaa00aaa0aaa0aa,0xaaaaa0a0aaaa,0xff0000f0fff0f0,0xaaaaaaaaaaaaaa,0xaaaaaaaa00aaaaaa,0x555555ff00000000,0xaaaaaaaa000000aa,0x5555ff5500000000,0xaaaaaaaa0000aa00,0x55ff555500000000],[0xaaaaaaaa00aa0000,0xaa0000aaaaaaaa,0xf000f0f000000000,0xaaaaaa00aaaa,0xf0f0505050505050,0xaaaa00aa00aa00aa,0x50505050f0f05050,0xffccffccccccffcc,0xaa00aaaaaa00aa,0x5f5f00005f5f0000,0xafaf0000afaf0000,0xffffffff50505050,0xaa000000aa000000,2852170240,0xf0a0f0a0f0a0f0a0,4289396650],[0xffff5500ffff5500,4294945450,0xffff0000aaaa,0xffff0000ffffaaaa,0xaa0aaa0aaa0aaa0a,0xffffffff00f000f0,0xaaaa0a0aaaaa0a0a,0xf0f0000ffff0000,0xffff00000f0f0000,0xff00000000000000,4278190080,0xaaaaaa00aaaaaa00,0xffffffff0000ff00,0xaaaaaaaaffaaffaa,0xffffaaaaffffaaaa]]
def stop_P_3 : List (List Nat) := []
def stop_d_3 : List (List Nat) := decS stop_W 3 [0x1bb070d42094ad04,278244612]
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_3 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 3 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[387,388,386]]
def stop_d_4 : List (List Nat) := decS stop_W 33 [0xad019599304934d5,0xd52b909f2d05146,0x9090491952090497,0xd049515b0901959,0xd1952634ad05209d,0xa517080d19517003,0x109d0d08521080d8,0xbb019e9517bb0195,0x901951a70901951,0xa95b91bb01951e0d,0x69109070d51bb019,0xbb08a513d1090195,0x977d05991bb60521,0x3019515ad6305210,0x295210907ad5177d,0x903970d5109d0d0,0x98ad570944d01951,0xa51701923d599101,0x90aad8a59ad10908,16]
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 3) (nx := stop_x_3) (decH stop_P_4 8 [285212930]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 33 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[377,291,389,329,401,404,413,390,288,399,400,374,311,385]]
def stop_d_5_0 : List (List Nat) := decS stop_W 250 [0xd36c062436c09ed6,0x621307c34d624ae,0x9304934d621787d3,0x4962b996304962b,0x215b97d306285d63,0x30862bad97d30496,0x62b1409019614a7d,0x3049cad62146ad60,0xa19699630495a626,0x291d630496140905,0xed63062170954d06,0x19621409f2d0621b,0x90491962b909049,0x604962090498a517,0xa6215b0960629909,0x49196a6243f2d06,0x496295d63049673,0x264d6304962a9963,0x63f2d062a15b6306,0x8a626304970d62b9,0x9630491962304919,0x63049615b6301969,0x6233d99634962d0d,0x9604962996349d1d,0xd621c95b6062f0d9,0x15b30dad621730da,0xb534962795b63062,0x6215bced3062a5d3,0x1760fad621760ead,0xc97606cc17096062,0xba0617095ba06cc1,0x61763baca617096,0x2175003d61c976ba,0x6003d6214003d196,0x606170909a196217,0x17630bd062101d09,0x901d60617630b7d6,0xd6211bd01d60621c,0x145b5dca621760b5,0xa5929621aa689062,0x6921890a59621890,0x6897a621574d00a6,0x86214897a596214,0x52176084d621674d,0x1db37a59621674d0,0x593a621443d37a62,0x2194d00a5962130a,0xa0a596213c7d00a6,0xd62d9100a5962137,0x7ad7d59621467ad7,0xa62137a2bd596214,0x7a593bd6214ded37,0x37a62140967a6213,0xa621637aa962b916,0x4080d19621490d37,0xda962b916080d621,0x62176080d6216080,0x908196216080de9,0x630862109088a617,0x196214bb01961d0d,0x109019e966917090,0x19621a409019669,0x9614bb01951409bb,0x9019a9669b910901,0xa621090faa966910,0x2b91bb606217090f,0x17bb60621bb60a96,0x908a621bb60e962,0x669991096066921,0x96011d6213d1096,0x960621a70960621,0x614e7d3019621e0d,0x3d163062e7d630a9,0x1966964d163062a1,0x1e0d6301961a7630,0x198a669163070d6,0x9613d16301966913,0xfaf7d6210faf7da,0xfa5299130fa6217,0xfa620b130fa69913,0x6179730fa621c970,0x177d63062130fa1b,0x9916062991a63062,0x621c96011d669f0d,80303751422580576,0x630669d917606216,0x62d91da606285d1a,0x4a1d06214eeda1d0,0x962d914a1d0621c9,0x914008d62d91da05,0x8d62d91da62d062d,0x4d1aa6062d91da01,0xa60621aa09dc062a,0x62109dc0a962d91a,0x901929621709dc0,0xa296291d10960617,0x5bd91d1606210908,0x630296216307ad62,0xd621c9e0d6061d0d,0x906bd19629963021,0xe961709039196140,0x99b3919610903919,0x96b9109039196140,0x90398a610903919a,0x3969910960396210,0x639b39e9664d1630,0x70d61b1d30391961,0x13039198a6163039,0x603969916339d1d6,0x61763393a6f0d991,0x175023d6d9176039,0x308a6299c5d63062,0x60b131d63062131d,0xd163062131db1d30,0x1960b1630b4d62fe,0x176307bd617d5d30,0xd16306e5d9916306,0x19699172d630620f,0xd170960628d14090,0x8d61409038d19628,0xeb082d1961709603,0x1961709082d19614,0x6e1d8bd617090e1d,0x96240944d0196214,0x909b1961709c4d01,0x961709c1d0196170,0x92d019614eb92d01,0x9614eb0193c61709,0xeb019a961709eb01,0x3c617090193c6109,0x19a93c619bd09019,0x1962109070d51090,0x9910901952991090,0x9019620b1090196,0xd61709019f961797,0xd14eb60621401923,0xabd648d170960648,0x109bbd08a6170960,0x8a621090cbd8a62,0x9d0d08a6dbd2109,0x70d62109d0d0521,0x2991608ad6299109,0x9d4d062176023d6,0xebd6214601fd6217,0x61730a0d19617630,0x5d1301962176358d,0x301961730ec19629,0x61a2d730196268d1,0xd6309b676344d019,0xfbd6216303fd622f,0x2996c1d3062b9630,0xaad8a69ad16308a6,0xd62991304fd61630,0x91636fd62991605f,45704416319017]
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 33) (nx := stop_x_4) (decH stop_P_5 164 [0x381f281ff11f281f,0xf72481f481f381f1,0x81f7283881f28781,0xf72981f481f981f7,0xf471f371f881f781,0xfa81fa81fa81f571,0xfb81fb81fc81fb81,0x9e81fd81fc81fd81,0x9771f42919e81f0,0x391f291f09871f19,0x1f0391f591f291f5,0x1f391f791f291f69,0x538691f891f509e8,0x91419591f03791f0,0x591fa91f5991f41,0x1f891f0571f0a11f,0x11fa21f039a21fa9,0xfb91fc91fb91f40f,0x390668366c91f991,0xfb71f2b0f012b0f0,0xe91f0d71fe91fc71,0x2970652924901429,0xf310a1f0a1ff91f0,0x71f492a1f1a1fe71,0x1fd81f081f881f0f,0xf91f3904939490c9,0x1f1e91f0661f0a1f,374185008922]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := decS stop_W 5 [0x6078d61c97600cd6,0x62163d053d596217,0x14539fd6214538fd,2]
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 33) (nx := stop_x_4) (decH stop_P_5 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 255 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[377,291,288,311,287,132,314,325,282,292,178,87,293,329,298,373],[294,286,297,333,374,331,319,312,241,290,451,308,485,521,551,592],[269,182,393,370,398,405,406,411,417,301,442,452,461,472,473,480],[321,484,489,490,508,509,289,526,541,548,550,553,554,343,558,560],[564,565,598,602,603,622,624]]
def stop_d_6_0 : List (List Nat) := decS stop_W 250 [0x890fc721afd45307,0x7214530bfd72145,0x453fc3a72cfd1453,0xdfd72d91450fc721,0x73d1458906214530,0x9000d673dd914506,0xd6145300d3a61458,0x5383d3a7d9145000,0xa72d914583d07214,0x5efdfb0721453fb3,0x721ffd53fb07214,0x45310e072145300e,0xb07f5d1453fb0721,0x9145fb071f1d453f,0xe3a72145320e072d,0x21440e3062145330,0x50e621b2d5308c7,0x88d24636c072456c,0x6d788d2436c0597,0x6c006d59724636c0,0x72145341d3a7243,0x541d07214560e41d,0x2d993d145072d914,0x14507293d4530f97,0xd453080e7270e93d,0xa72d91454c3a7293,0x504c1b721534c1b3,0x6d7214590e062d91,0x1cd016d727945301,0x72b145398d072453,0x4926d7145398d05a,0x72b216307c721630,0x632cd06216305a7c,0x7c2972163087c721,0xd721487d30621630,0x143c7d0621763010,0x497214304934d72,0xb0d6304972b2b963,0x597214a7d3049721,0x49a0e721b0d3049,0x2b943cd304972143,0x4972b9b0d530497,0x5d45304972b99453,0x497215bb0d530728,0x7d30497213bb0d53,0xd3049b0e721b0d9,0x2badb0d53049721b,0x14630872b1458906,0x1972b143085972b,0x2b214096072b1453,0x3034d62b14630197,0x95a7214a7d306214,0x53049cad72b96304,0x6d7994530495a724,0x458905a6216305a2,0x85a5971463085a71,0x97146305a2971430,0x305a19714305a592,0x5a721409605a7145,0x46305a1972a14630,0x90a5972176305a71,0x2b9530490a721304,0x4936d72b96308497,0x721aa63049724530,0x5304972b96304929,0x721453f2d07291d4,0x40954d06215b5630,0x630721754d630721,0x2176304cd7214c0e,0x491972b9630496b7,0x2b90960496214090,0x6304972170960497,0x243049196a72451d,0x30d0e727630496a7,0x72a2b96304972146,0x63f2d072a1763049,0x972b963049197214,0x30495cd617630491,0x304962630498a626,0x7215b6304972996,0x7215b6306215b763,0xb7634972176306cd,0x4972176349ca7213,0x6304961d721c9760,0xe07279763049727,0x21f0e4530721453e,0xd1d7233d99453497,0x9945049729945349,0x72a5d75304972f0d,0x494b723b753494b,0x721c95b45072c975,0x3011e7215b401e30,0x72795b45307215b4,0x4961d721c93b4549,0x2175620d0723b453,0x7620d0621460ead6,0xd07214520d08c721,0x750fad721430d520,0x6307216307cd6214,0x6cc21409607cc175,0xc1c947507cc17630,0x8cd7214521eba07c,0x14095ba072163ba0,0x96ba0717563ba072,0xa0621763ba072140,0x71453ba08c71763b,0x45ba071430d53ba0,0x714753baca721c9,0x746d53071c9475ba,0x509a72145003d621,0x7214530b7d721709,0x46d63072101d5630,0xa1972146003d6217,0x1709609a72140909,0x309a7214630bd072,0x7214630b7d72a176,0x1d76307176309a19,0xaca72101d6306210,0x21c97609a7217639,0xe4530721453031e7,0x721c901d45072141,0x9aca7211bd01d450,0x214750b5d721c945,0xaa5890721450b5d6,0x29721aa63087214,0x1489059297214689,0xd29721300a592972,0x5890a29721458971,0x2972146898297214,0xb385929721489859,0x9721443d3829721d,0x96829721380a592,0x2972b91638297214,0x490d3829721638a9,0x4d72145356d29721,0x5890e4d62145890e,0x1d7214589a8d0721,0x89002d7692145897,0x21489002d5972146,0x8908721db8908597,0x189080a59721443d,0xa7692145890a72,0x900ac8d721589b8d,0x9721468900a72158,0x900a5962148900a5,0x972b9158900a7218,0x58900a72158900aa,0xd62158900ae97217,0x589012d62148909c,0x97a621458966d621,0x7692146898721458,0xb8d0876921489859,0x21451e8908721689,0x884d72168908c8d7,0x721461e608721450,0x168908721460884d,0x872168908a972b9,0x2168908e97217689,0xd8d07214589acd07,0x14589036d7214589,0xd08721490d890872,0x14c2d89087214574,142892092770]
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 255) (nx := stop_x_5) (decH stop_P_6 474 [0x2520252311f29520,0x1f229611f229511f,0x8202911f2811f271,0x1281f2409281b11f,0x28a5151094381f15,0x4514891413c11f13,0xf2014215141481f2,0x60f151581f360581,0xf24681f481f02418,0x51895881f781f681,0xaaa19a881f781f42,0x2909279a81fa81f9,0x81f0c81f109b81f2,0x81f70a01c81f201d,0xfbaf81f4ba39139b,72349142001713025,0x42cd0f5091f1091f,0x79290191f4191f5,0x1f51291f0291f202,0x91fc81f1491f0139,0x1f092092492daca0,0x1291f09891fca279,0xf1eaa91f49da991f,0x10e91fd91f5eac91,0xa91f491f4103f91f,0x2a1fcafa0a1f0a1f,0x4eada14a1f013a1f,0x2825a1ffa5254ba2,0xfba881f52a1f791f,0x87a1f6a1ff81f781,0xe91f8a1f171f891f,0x1fa70f3a1fd91ffa,0xf991faa1f1721f9a,0x1ff91fba1f09a721,0x821f1891ca1f894a,0x7ca1f515919a1f99,0x21f6a1f29525880f,0xa1fda1f8a1f7a1fb,0xaea1f19aaa19a1fd,0xa1f6fa1f206ca1fa,0xb1f202670f00b1ff,0x1f011b1f02791510,0x1f22b1f802b1f71b,0xb514b1f2013b1f3b,0xfe21f4b1f505b1f0,0x91966b1f5b1f26b1,0xb1f6097b1ff21f20,0x2091903603b1f797,0x18b1f0099b1f8b1f,0x1b1f1bb1f9b1f61b,0xcb1f7cb1f01b4b1f,0xf1b169db1fdb1f01,0xb1f0b9936031feb1,0x5b1f150fb1f031fb,0x1f0c1f61eb1f131f,0xb1f3eb1f026b1f2b,0xc1f1c1f231f1c1ff,0x1f372c1f2c1f3090,0x292a22a21a1a1a2c,0xf1a3531f3531f320,0xa1a2b631f2a2b631,0x90922a2935c1f292,0x1f6c1f29e9290922,0x92037c1f2b6c1f7c,0xf63931f8c1f3203d,28332651969]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 250 [0x46084d6217568907,0x68906216890a9621,0x8c720c1458907217,0x430d589072145890,0xd8906214574d0621,0x72186d5890621476,0x3a8d0721db530e4d,0x214537a71d721db5,0x3859ca7214638ca7,0x5972146e8d087214,0x1530bcd6214e8d08,0x3859721db4537a72,0x921443d3876921db,0xcd0a721743d30876,0x214530a3a721530b,0xa597214594d00a7,0x305c0a597213010d,0xa597214537a0a721,0x79300a5976921380,0xa721300a59f9721,0xd914500a72991530,0x8593a72146383a72,0x97214694d0872143,0x371e08721494d085,0x59721630812d7214,0x812d81e72130812d,0x2130812d91e72130,0x87d308724530a1e6,0xcd72143c7d087214,0x2176305c7216308c,0x387a5972146387a7,0x1e721457ad7d6214,0x537a2bd7214537ab,0xa7214537a3bd7214,0x7214637a62145637,0x437a596214537aab,0x37a7214537a9c721,0x214537aa972b9145,0x9163876921409687,0x876921638a97692b,0x45356d76921490d3,0xd6217d2d53076921,0xd2d630a972145080,0x89b7217d2d630721,0x72146c1e08721463,0x30f4d721630f4da9,0x72140960d1e72176,0x96080d721460880d,0x1972146080d62140,0x409eb60872140908,0x9608714096083c71,0x72109608a972b910,0x9608e9721709608,0xf1e721463e1e0721,0x5d1463087214630,0x86aa971451d63087,0x1972a17630872630,0x72163088a7176308,0xb16308729916308,0xb7638721c9460872,0x6087217638ca7213,0x721b1d6308721c97,0x163081b72d914608,0x85972140d630872,0x72d9140859721c94,0x75601c721c93b458,0x1ca9621402e60621,0x1c7217601c62160,0x6214bb50620c145,0x1a453019721a4095,0x3011d7217530fa72,0x30721a7563072156,0x1a5630e9721e0d56,0x196692140901972,0x7214090fa6691409,0x14bb60621409bb60,0xa97692b91096072,0x9217096076921096,0x960669210960e976,0x6921463a0d721a40,0x196a7214e7d6307,0x6926306aa9769143,0x30a972a69b916307,0x69176301972a6916,0x3019769163019e97,0x69b9163019721a46,0xfaa9769163019a97,0xd6217630fa721630,0xb9130fa62140faf7,0x730fa72130faa962,0xfae9621730fa6214,0xa72179430fa72130,0xb91a630669216308,0x1630669299163072,0x307213d163066999,0x2dcd163066920b16,0x1c9460721a630a96,0x760721a476307692,0x21763011d76921c9,0x79763072163011d6,0x6306211a76307691,0xe9621e0d630621a7,0x2179da630721a630,0x6301b7692d914607,0xd62ecd1a63066921,0xa3d4530721a630fc,0x30721a7530ab721a,0xd62d306214a1d62d,0x214a1d12e30721a1,0xa1d3072147a1d307,0x6921c94059721794,0xa3059721a4730597,0x692d91405972179d,0x3008d720c1a45307,0x72143022e621794,0x432e3062991422d3,0xd3062d91422d0621,0x2991da530721a490,0x9145072991a45307,0x21a45b3d0669f0d9,0x45011d72143042e6,0x621ac94750721c9,0x5011d4bd721ac945,0x30769d9147507214,0xa4c2d306285d1a45,0xd3062d914da50721,0x9da62d30720dd162,0x721da62d30cb7217,0xda5062179da3018d,0x621a452e53072d91,0x4572e0621a462e30,0x721c3d096029721a,0xaa63072a4d14aa50,0x115daa6029721c0d,0x92972115d4602972,0xaadc63072115d405,0x30721aa096029721,0xd914aa5072179aa6,0x92972a4d14602972,0x301dd2972a4d1405,0x29721c0d76307216,0x1633929721409639,0x97216339a92972b9,0xdc029721490d3392,0x9721409dc0621409,0x17dc630721dc630a,0x82e721630a92dd72,0x40992e6072140960,0x2972140901929721,0x9603c2971409eb60,0x972b910960297140,0x960297210960a92,0xe7210960e9297217,0x63a0d297214630a2,0x971451d630297214,0x301929726306aa92,0x6291d1630297176,0x16308a297291d163,2]
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 255) (nx := stop_x_5) (decH stop_P_6 724 [0xac1f0969c1f2036,0x639c1f6931f209e9,0x29e92ac1f6202e90,0xc1fbc1f1315aa1e9,0xf3b36cc1fbc1f39c,0x3ec1f3b51fc1fec1,0x3bb31f0d1f2b0d1f,0xec1f03b1d1f31d1f,0x4091424091421409,0x60ffc1f40942c31f,0xc1f76c1fc31f4098,0xd1f0d1fbc1fd31f7,0xf5d1f394d1f3d1f2,0xd1f2d1f7397796d1,0xfd31f73975b4b397,0xd1f4b6d1f4d1f3d1,0x5b4b7d1f5b77939a,0x2079e31fd906ad1f,0x31f0d93632303603,0xfdd1fcd1fbd1fd9e,0x6b19bd1f0fd1fed1,0xd1fdd1f1e1fcd1f6,0xb7042327bfd1f6be,0x10322e1f6b169017,0xf241f24098361e1f,0x860f1030241f6341,0x1f0441f010424242,0xf0097206870f41d,0x79ab0f06767209ab,0x627909279641f19,0x9741f79390793979,0x6e1f013a8b03e1f1,0x1f19741f3a841fb9,0x191191ab9b8e1f7e,0x1f701ce1fbe1f010,0xe1f19641f197197e,0xe1fee1fde1f8e1f3,0xe1f019b1f1f0f1ff,0xab093f1f2f1f492d,0x1f18b49ee1fbe1f2,0x95f1f4f1f6fe1fce,0x9090f1f013a6f1f4,0x95f1f6e1f20924,0xfa41f8f1f517f1f2,0x9f1f1028f1f417f1,0xbf1f0170698baf1f,0xf8393a771fbb39c9,0x1ef1f9bcbbf1f6e1,0xf52301aba41fff1f,0x7ce1f0630c41fbe1,0x2f0a8102f002f020,0x41f402f0a0302f20,72892574351753980,0xa07602f0a7502f0b,0xfcb602f702f69070,0x2520ef1f21f1f802,0x954a202fa96384a4,0xf8a02fe41f2f1f89,0x89989302f80cbaf1,0xf9f1f808f41f3f1f,0x954402f109489ff1,0x9898289404894099,0xf502f14259231020,0x2f6359c02f6dbb02,0xeb4f1f750d02f7b0,0xf75f1f89998602f4,0x89f02fbf1f739c02,0x743985bb7806f1f7,0x12feb0218012f709,0x25702f2451245920,0xf112f720989824a4,0x3919819a41f39051,0xf81051f212f1151f,0x903212f1051f312,0xf0251f412f409759,0x512f04594412f312,0x2f21a972640f351f,0xa02f4a42a9779851,0xb02f2329980f28a0,0xebd02f030924c02f,0x12f028392f02f459,0x612f8a91818412f0,0x612f451f712f8187,0xf1311f042829712f,0x2f10997812f32812,0x997a12f01912f091,0x9361812f42a12f51,0xf01ad1f5b4b7d1f9,0xc12fb12f01019912,0x90101014c12fb12f,0x2fe12f010fb19101,0xf1fc12fb12f109f1,0x215771f104f1ffb6,0x2f899191f8fbbb01,0x122f50022f551fe1,0xf12f222f10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := decS stop_W 250 [0x96d2972991630297,0x972163096d621630,0xc946029720b16302,0x29721e0d7630721,0x2d9146029721c976,0x59297216301b297,0x2d91405929721c94,0xd50725bd91d14507,0xb963021d621c94e0,0x21d721763021d72,0x4539b39197299453,0x630721a6d630a971,0x1409606bd7217a6d,0x9196214090391972,0xb910960397140903,0x39721096039a972,0x1096039e97217096,0x196a7214630b2e72,0x630396aa97143039,0x3972a1430391972,0xa163039e972a1763,0x9a972ab916303972,0x25d6303972a16303,0x197214639b3972a1,0x303919e971763039,0x19714639b3919716,0x3919a97b9163039,0x39721630398a7163,0x9916303962991630,0x339ca720b1630397,0xa721c94603972146,0xc97603972176339c,0x9f97179763039721,0x1b1d630397176303,0x6039721463393a72,0x721630391b72d914,0x959ca72140d63039,0x21c9403959721433,0x39597214339593a7,0x145339b6d72d9140,0x9799145339d1d70c,0x3393a7f0d9914503,0x7d9147503971475,0x145023d621797095,0x5607245344d01972,0x62c6d1753072d917,0x4630c2e72145078d,0x63072b9c5d630621,0x4d2e31d607217c5d,0xa972b9131d630721,0x731d63072131d630,0xe962131d630e9721,0x91630b4d7131d630,0x4d621630a9b4d72b,0x150d308a61630e9b,0x6307299150d63072,0x50db1d30620b150d,0x3ea7214630e2e721,0x14f2e630721450d6,0x7bd7214d5d301972,0x217d5d6307214630,0x30a97e5d2b916307,0xb9172d6307e5d216,0x63072172d630a972,0x172d630e9721772d,0x96b72130196ba972,0x71730196b6217301,0x16306b729916306b,0x60721463ea6b720b,0x96038d728d21409,0x721409082d197214,0x82da97214eb6082d,0x17096082d7210960,0x3e0703e214096072,0x90e1d1972140961,0x721492d60e1d7214,0xe1da9721460e1d3c,0x170960e1d7210960,0x19721409c4d01972,0x9019e962140909b,0x9721409c1d019721,0xeb01972140992d01,0x71409eb019621409,0x193c6214090193c,0x962b910901961409,0x170901962109019a,0x4090197170901952,0x721409019f972179,0x40960721409608bd,0x2140960abd748d21,0x2d607214eb92d607,0x14096023e7217099,0x60a97214eb603c72,0x21709eb6072109eb,0x603c7214096033e7,0x960a93c7219bd09,0x8a521709603c721,0x6062991096062109,0x217970960720b109,0x9603a72170960f97,0xea72146023d62140,0x1409d4d062140960,0xa972135d63f8d072,0x630a0d7263f8d06a,0x630a0d6aa972135d,0xbd7214643e0a0d72,0x430a0d197214630e,0x6307217630a0d721,0xd35d630705d2135d,0xd621463058d72151,0x176303dd72146358,0x3e705d26306aa972,0x1463063e72146305,0x3e7251d6306aa972,0x1d83e63072146307,0x6a721751d6307215,0x1730196a62173019,0x16306295d16306a7,0xc721430ec197295d,0x5d630ec72a17630e,0xec721630ece97212,0x91630ec7214693e0,0xec721630eca972b,0x2a1763009d721763,0x9a972125d63009d7,0x2a17301962a21301,0x1630721a2d430197,0x62a99163062a299,0xa20b16307264d163,0x63062a268d163072,0x72a17976307268d1,0x2d7630721a2d7630,0x21a2d25d63072a1a,0x4d0197214630a3e7,0x1763c4d019724634,0x9b197216309be97,0x721c3d6309b71763,0x6309b7216309bb3e,0xb7216309ba972b91,0x1b1d301962176309,0xfbd7176c1d301972,0x2b96c1d306214630,0x3070d62176c1d307,0x1972130198a6216,0x7991630196299163,0x763019720b163019,0x8a71763019f97179,0x30cbd8a72163bbd0,0xa7dbd216308a7216,0xd0d630621d0d6308,0x3072991630d6d721,0x1630d1d7233d9916,0x62991630e6d7299,0xd99163072f0d9916,0x7299163070d7264,0x63019d724dd0b163,0x62c3e0b1630720b1,0x5dd7630721730d3e,0x29d7216dd7630721,0xc97607dd721c9760,0x60721c98dd760721,0x1c9760f972179c97,0x61d7217630f6d72,0x2176303a7279763]
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 255) (nx := stop_x_5) (decH stop_P_6 763 [0x7322f10894095018,0x22f15a12f322f039,0x70f20951322f0130,0xa1c19522f00c40ca,0x195a651f822f1915,0xb22f2493c2c1522f,0x4c235a1c3cc22f2c,0xc1c1015c4cd22f7b,0x822f5c5a5c1f22f4,0x6c3c14c132f2c6c,0x6980c5132fb22f25,0xfc22f232f858cd0f,0x51f6cd22f332f851,0xf22f8c31f88c7c59,0x7c332f79232f8c7c,0x2fa51f2092632f8c,0x32f4051606290963,0x32f0832f303b51f7,0x8e0f69a32f036329,0x7c32f14b32f6908,0x32f0832f50809e0f,0x32f01c32f932f057,0x2f3e32f61d32f03a,0x3440fe32f7c51fd3,0x380f241042ff32f0,72347006367182674,0xf10142ff32f1d32f,0xf49201342f190242,0xf442f242f542f442,0x42f642f19742f642,0x1fd9010742f542f3,0x96942f49842f19d5,0xf19e51f842fd51fd,0x2f19b9a42f010f51,0x9c42f822f11910b4,72165278971727899,0xf1f42f0e42f1d42f,0x642f19152f6a0161,0x6a102252fe42f6a0,0x1452f06a1920352f,0x2c9bb9ca19c552f0,0x2fb90852f752fb90,0x252f3cab17d0f395,0xfb8b6b101db3552f,0xcacb9352f0152f1c,0x2fb901c42fb42f0b,0xb9da1842f0742fd4,0x52f010b90f42f11b,0x2f49bc10361fac1c,0x2f49d52f02b71f94,0x9e42ff52f20101e5,0x2f461ff42f6d52f4,0x316a161f10f52fe5,0x61fd96152f31252f,0xf17d0f109452f015,0xf062f352f01db552,0x362f262f9c049162,0xf1e1f791f496462f,0x1f496b22ff12f1f1,0x62fa93c22f2f1f89,0x662f6852f752f9c5,0x2f6ac49952f14149,0xf2bc491862f49176,0x9762fc52f2092661,0x1f4862f0910962f0,0x36b62f70a62f4276,0xf90104b62fa62f7,0x36c62f0b0c62f201,0xd62ff901324861f1,0x1f01c9ea01b62f07,0xc105d62f17a17ac9,0x1323270707bcc70c,0xc0170ccf62fcc136,0x9084e0fd91f7adcd,0xf1f4e0fe91f07a56,0x1f62f7a0a90d22fa,0x4e0fdc366905f62f,0x2f8961f01690dc70,0x172f010690172fa4,0xbb05c1a61fb42fc9,0x1272f311f1c42f01,0x818143f0f1372f52,0x2f301d42ff22f391,0x10c9572f0472f247,0x89c06ccbc9faf90,0x32fef1fc92a1f105,0x508a90752f572f1,0x9852f0c93a1f0a95,0x90ac1952f0a90c96,0x132062f51bc01016,0xff9162f0772f672f,0xa1f01362f0103262,0xf181f222f2e1ff95,0xa1f383605462fc61,0x7a1f894a872fa986,0x1f30c536d61f232f,0x2f60332fa02f598a,0xf0a9366906359097,0xf9572f536b72fa72,0x890105094690562f,0x61f593c72fdb9936,0x997ca70f3659e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := decS stop_W 51 [0x9176062d91797607,0xea72c6d1763072d,0x7217d4d630721763,0xf3e721b1d630e3e,0x932d1460721b1d63,0x3a7232d16301b72d,0x16301b3a72d91460,0x6078d62d91601b62,0xd072794630ea7214,0xd630ea72140d6345,0x7214663d0ea72140,0x593a72d932d14059,0x79430ea5972d9140,0x597213053d59f972,0xa53d59721463d0ea,0x20c14504e072130e,0xb6d729dd145339d7,0x914508c721453add,0x6d72d91430d5072d,0x3d14507233d1453d,0x2991414e3072f0d3,0xe6d721453e6dd1d7,0x24e753072f0d1450,0x307213b753d3d721,0x3b4529d72a5d13b5,0x7213b453f6d721c9,0x30e3d7213b75307d,0x72134e75307213b5,0x50e3d61c947500cd,0x215344e0e3d721c9,0x1b721530e3d54e7,0xd91449d5072d9175,0x17d62d914bdd5072,0x45017d64e62d9450,585310576917874]
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 255) (nx := stop_x_5) (decH stop_P_6 76 [0xd72f608ceb59359,0x30862f7603659359,0xd72f4259280f61f1,0xf071fe72fe72f042,0x82f2020f72ff72,0x38a082fa9870f279,0xc72f3139129da1f1,0x20328a4291395296,0xe72fe95975929]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 801 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[291,87,288,377,132,311,282,294,314,325,287,178,297,293,316,292],[104,286,370,122,298,138,89,329,220,301,120,117,327,182,312,283],[101,90,331,241,137,131,211,228,94,373,240,259,21,119,70,284],[269,289,102,112,118,191,343,107,230,180,186,285,337,68,309,121],[149,300,146,306,590,591,167,330,246,96,127,439,154,589,592,185],[31,215,915,374,1075,1076,91,123,432,130,469,470,206,480,483,490],[136,510,515,578,579,580,581,582,583,584,585,586,588,649,650,669],[670,697,698,321,707,708,85,771,797,818,825,826,861,862,868,95],[917,923,935,936,1006,1025,239,1053,1149,1155]]
def stop_d_7_0 : List (List Nat) := decS stop_W 209 [0xfc60d721453074e7,0x21453049fc821530,0xfc2982145308fc8,0x721530fc4b721453,0x4530fc8ac21530fc,0x7214530fcf982179,0x145308721453084e,0x673d14530e9773d,0xd179453072194e53,0x721453000da4e873,0xd29714530800d,0x8ac1453000d71453,0xde9721453000de9,0x79453000d7145300,0xbc71453000df971,0x214530b4e7214589,0x30d4e7214530c4e7,0xa72e4e1453072145,0x91450bc721453bc3,0x5e7214530f4e72d,0x15383d0e97214530,0xf98217945383d082,0x53015e72145383d0,0x82125e453fb08214,0x45e0821453fb035e,0x53fb055e821453fb,0x821453fb04b8214,0x3fb0e98ac21453fb,0x82179453fb082145,0x3065e721453fb0f9,0x5d21453081d82145,0x721f1d453081d8f,0x453085e72145375e,0xd3a7295e14530721,0x9145081d72145381,0xb5e7214530a5e72d,0x214530c5e7214530,0x45308721753059d7,0x9755d214630755d1,0x308f3d755d214305,0xd714530f3d297145,0x30f3d597214630f3,0x7b821458907b7214,0x43087b5982146308,0x2982146307b29821,0xd5e07b7214307b59,0xa72e5e1453072153,0x914507b7214537b3,0x8c7214530f5e72d,0x1453006e72127d53,0x30721b2d454a3082,0x2d45302c82116e45,0x82126eb2d450721b,0x46e821b2d4536e30,0x37d308721b2d4530,0x621437d30297214,0xdd145308721737d3,0x30297165d453087c,0x5d4556e308165d45,0x72165d454a308216,0x3060d7215300a60d,0x721466e530721aa5,0x53060d721453076e,0x72186e753072130d,0x675d0621c975060d,0xd0721475d0596214,0x575d0f9721794575,0xc0721453006d7214,0x36c006d788d24536,0xc059624636c06245,0x9769d21463072436,0x1d1cd0869d214305,0x5341d096e8214534,0x5972146341d07214,0x45341d08214341d0,0x2145341d0f982179,0x5307293d17945308,0x794534c3a8293d14,0x4c8214534c3a721,0x914504c72d917945,0x9821795304c1b82d,0x16df9827945304cf,0x21453016d7214530,0x49821453a6e0498,0x453079d82145398d,0x2145305a79d82b21,0x926d82145b6e0497,0x2145307c82145304,0x7c72145305a7c82b,0x14532cd072163049,0x7c29821453087c82,0xd6216307c6214530,0x1463010d72153012,0x10d82143010d5972,0x45049c6e72147530,0x5982b21463049821,0xcd304972b2143049,0x2b2b945304982143,0x497214b0d530498,0x2b145308721b0d53,0x1463072b21456308,0x3062b214305972b2,0x21463089d721b0d5,0x495a8214305989d7,0x430495a598214630,0xe82b94530495a821,0x5a26d82145305ad6,0x71453085a7214530,0x56305a8145305a29,0xa5972146305a7214,0x1454a305a8214305,0x9049721475305a82,0x214530490a821458,0x8495982146308498,0x2b94530849821430,0x49298214aa530498,0x4304959298214630,0x72b945304929821,0x4095049721454d53,0x4982145304919821,0x1454d63072175630,0x496b82146304cd72,0x2140960497214630,0x63049824630496a7,0x214630491982a214,0x76304972b9630496,0x9597279463049721,0x14e6e53072794304,0xf6e7214530498c82,0x430d530498214530,0x49724530495cd721,0x1d45304972994530,0x49827530494b72f,0x15b475308215b453,0x306cd8215b453072,0x213b475349821475,0x49ca721475349ca8,0x21c9475049821453,0x4961d821c9450497,0x7947530498247530,2]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 801) (nx := stop_x_6) (decH stop_P_7 1858 [0x7014101099525141,0x1b1010701010106a,0x381f51281f020991,0x81f1d901b099110f,0x1027013a39109904,0x81f041076a101010,0x110f781f681f8a15,0x21b09901881f01b2,0xf779d0d140791251,0x7d50fd91c50f0981,0xfa01fa07010c50f0,0x1f21990709710107,0xa10f901c50f1baa8,0xfd9100d0b81f7016,0x260f3a100d07160,0x7016a10f90101021,0xf14106a701010db0,0xd0700df9d81f2c81,0x81f1381f327f9200,73220302370996729,0x1b525141011b071,0xba21a61f06a7601b,0x81f1681f21c91041,0x81f12781f321da2c,0xf92104272b2d81fa,0x606a60141099526,0x81f10614e81f6106,0x25124060609921af,0xb040f9d0d2140f91,0x1f796a0407907909,0xd291f0791a191f09,0x1f391f17914179e0,0x79691f591f07949,0x1f9091f4b6a04079,0x20426f90791a791f,0x1f10591f160491f1,0x56691f14491f1689,0x10d526010d2e0f62,0x40da24b06a6010d0,0xfe81f212991f4120,0x1f12f81f323da091,0x6c120426c2b22b79,82489902221567890,0x9910101075915903,0x8906089eb6009061,0x5089060365a91f60,0xa90526199161991,0x60a9536060a90606,0x5860518131812318,0x1605396050586390,0x3912141416161616,0x6378137b91231391,0xf2999aa099290161,0x9049049aa2925b91,0x2529c9b91faa7c24,0x9237be60f07b025,0x95b95832328abc90,0xfb91f9a270f258b,0x81e60f0470f230e6,0x9101390375159d95,0x8151581407401073,0xc9aa133916751415,0x5729010101071991,73311701420384850,0x8080740801010107,0xa0bb0bb0802a57b9,0x692691a2824bbb88,82497644690305723,0xa11921a9212ca903,0xe91fd91fc91f1211,0x1414101991991010,0xf91f214099101219,0x1fd91f20422a0a1f,0x198a0402192190f9,0x196919040a1fe91f,0x903903900902a069,0x1a1f503935358a03,0x59e0d0509952a1f4,0x5059059052a59141,0x1f4b0595059058a0,0xf41a9053a1f1a91a,0x405a1f192c70f4a1,0x39c70f6a1f854b1,0x1895a1f7a1f39303,0x199a1f39c60f8a1f,0x1f4b2c14b124b391,0x924a16b4a1f1391a,0x3235aa1f88a1f6b1,0xa1f86b82c16bb912,0xd70f14183a1f16bb,0xca1fe70faa1f9a1f,0x14ca1f05a1f19201,0xa9da1f5903052514,0xd1903c9ca1f596c,0xffa1fea1f1da2401,0xd0c92080fc910ea1,0x197192fa1f731210,0x191097f0d14a2897,0x949901b1f6919410,0x2b1f119101d74101,0x1b1f24f0d1942194,0xc91913914242b1f,0x91193b1f07019019,0x194b1f0196915713,0x1f0405b1f391a710,0xfca4b1f40192193b,0x7040219219405b1,0xf2528239210da0f1,0xd192a92025906b1,0x39192798b1f19792,0x8f91901959519819,0x20d19214b0a90995,0xb1f8916916921279,0xfab1f9b1f219a921,0x9f919cb1fc919bb1,0xf2103c2badb1f691,0xab1f69191fb1feb1,0x1c1f890c1fc9fb1f,0xb1fc928908902c1f,0x1f04970c1f1db1fb,0x1f5c1f74c1f1013c,0xc1f18c1f717c1f6c,0xbc1f125097ac1f9,0x99c1f24030304931,0x49809509cc1f6890,0xf093030090dc1f09,0x2098900900989ec1,0xf49ba89492892a09,0x549569689ac1ffc1,0x1949890490849353,0x7891010719898a49,0x9192092024259210,0xd89492491979490,0x490d1f22b1fa942f,0x2d1f0d1f1d1f1946,0x901d71e0d41fa1f3,0x14d1f703d1f1191f,0xf7d1f31d7221d11d,0x1f101d74030308d1,0xd1f030580f46f99d,0xfad1f7d1f11d2a93,0xd1fcd1fbd1ff9580,0x69a953546a9f9a9d,0xe0d1a91f98d1f21d,0x16921f9dd1f01d71,0x51591694d1f8c1f,0x4b1f5392fd1fed1f,0x941d2419211d9c1f,0x1f196921dac1f397,0xd1e1ffd1f19694ed,0x93912e1f4a213941,0x1f095b1f3922e1f5,0xd1f4919793951d7d,0x2b51f251d4e1f48,0x202461f312fb2323,0x5e1f769769272028,0x9019d1fbc1f30423,0xf23432c9176e1f09,0xf2323203423237e1,0xe1f09203431b38e1,0xf03032961d4c3239,0x28207e1f2e92be1,0xf2e92e9ad1fcc1f2,0x2e9ee1fde1f69ce1,0x242024fe1f242620,0xf09030341f1f0f1f,0xf1f3f1f2f1f32bd1,0x24c925f1f3424c94,0xce1fcd1fdc1f0304,0xf4247f1f6f1f0f1f,0x780f0d1fab1f28f1,0x780f51d41dbe1f62,0x1f3f1f29f1f4de1f,0xd8e1f071daf1f46f,0x1ddf1fcf1fbf1f61,0xfdd1f0920d0af0d8,0x1dee1f0a4002fff1,0x4f1f1f1f4c9102f7,0x922a291d202f7f1f,0x91d1942c971d2620,0x61949198a19c94c9,0x2ba2021014850f19,0xa490141402f49204,0x2f099f921042720a,0x1f1a194142410150,0xf2c1f8f1f424191d,0x602f62d1f1c1f1d1,0xf1f4c9802f4a702f,0xfa02f1902f42191a,0xbf1f89014b80fb02,0x1fc80fc02f141c92,0xfc80f010101990cf,0x3d02f0df1f896e1,0x1891893c1fe02f99,0x2f081d1921f02f89,0xf112f891ff1f1a01,0x139002fd80f70a02,0x12f80c02f7391014,0x7b02f2b919102f70,0x21112f0407697692,0x214bfaf02f202f19,19626663193]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 235 [0x7e049721453007e7,0x27eddd1450724531,0xd0297214599d0872,0xedd1453087214599,0x530297a9d1453087,0x214589042d7a9d14,0x42d7245305c42d7,0x7e79453072c0d453,0x72d97945042d723,0x14620d062145620d,0x20d0721420d05962,0x14520d02c721454a,0xd08b72147520d072,0x2145307cd7214520,0x145630821630fdd6,0x597cc2146307cc2,0xcc1454a307cc2143,0xba047e8cc1475307,0x1453ba08cd821453,0x3ba07214563ba082,0x82143ba05972146,0x4a3ba0721454a3ba,0xa081453ba02c7145,0x14753ba07214753b,0x6d53071453ba08b7,0x9821409509a72144,0x56309a82145309a1,0x9a721446d6307217,0x2146309a82140960,0x9a72146309a1982a,0x21457e5307217630,0x67e72145309a8c8,0x1430d5309a821453,0x53072101d4753082,0x147539aca82101d4,0x509a8214539aca72,0x21c94509a721c947,0xa5308821453077e7,0x982145890297214a,0x63082982145300a2,0x9721430859298214,0x3871d29821458982,0x821db45382982145,0x6382982145380a29,0x2982146382972145,0x43859297214538ab,0x2982145389c29821,0x538a92982b914538,0xd82145890b9d7214,0x9071d72145890871,0x214589002d721458,0x80a821db4589088,0x21458900a7214589,0x58907214589010d7,0x145890d9d72c9d14,0x5898721458905c72,0x1458987e08869214,0x8d8214589b8d0882,0x90897e821458908c,0x7214568908821458,0x58908ab821468908,0x9c82148908597214,0x54a8908821458908,0x982b914589088214,0x758908821458908a,0x721458908e98214,0x6214689062145689,0x5e2d890721489059,0x90721458909c7214,0x1458902c721454a8,0xa9721452d589072,0x7214758907214589,0x945890721458908b,0x9704d21458907217,0x45890cb72145890f,0xe08721453847d721,0x21b7e530872145a7,0x8e4d72145308e4d8,0x1db4530b9d821530,0x71d821453a8d0882,0x71de9d821db4530,0x921453871d821453,0xe8d087214538ca76,0x821db53002d72145,0x2d598214630802d,0x921db45388214308,0xd308721db3085976,0x721db75308821443,0x5c7e08721453857d,0x9d7214d7e3087214,0x3010d0a8215300ae,0x82145305c0a82145,0x3080a8692145380a,0x72143080a5982146,0x53080a8213080a59,0x82153080aa982b91,0x80ae9821753080a,0xa721300a5962153,0x15300ae972b91530,0xaf98217945300a82,0x2145383a72145300,0x89cd7214594d087,0xd821e7e530872143,0x30812d7214530812,0x82c9d453010d7215,0x10d598214630810d,0x21453866d7214308,0x5cd9d72145f7e087,0x2145308ccd824530,0x85c59821463085c8,0x972146305c721430,0x475305c8214305c5,0x87a7245305ccb721,0x388214537a621453,0x6921463876921456,0x3859769214538ab8,0x692145389c869214,0x38a98692b9145388,0x14d2d53088692145,0xf4d7214d2d53072,0x9821409508721453,0x1756308821453081,0x630882156308e982,0x214d2d6307214d2d,0xf4d72146308f4d8,0x721463086b821463,0x463086a821409608,0x81982a2146308821,0x72b9163087214630,0x14763088216308a9,0x63088b8217630872,0x3088216308e97214,0x2146308f98217946,0x5308821453acd088,0x2175308ab821a3d4,0x8598b82147308598,0x2179430859821430,0x8d08821430859f98,0x21453d8d0721453d,0x45308821453039d7,0x8821453088c820c1,0xa308e98ac1454a30,0x821430d530881454,0x30d6d7145308e92c,0x7214530836d82145,0x90d308721453036d,0x882991453088214,0x45356d072145356d,0xd08721453008e721,0x20b14530882145b3,0x3028e72145318e07,0x8721414d30872145,4124132656]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 801) (nx := stop_x_6) (decH stop_P_7 2113 [0x141414a1a91a9037,0x9794a1814ab92bb9,0x9139da1392375915,0x4159c9159159c913,0xf718139139c91591,0x596715a15a231f80,0x294ab9141394a171,0xf232328c31231a28,0x2328c312f82a8212,0x88a8cbb8c412fbb3,0x28c232512f3229bb,0xc128c21612f32291,0x12f323281a712f89,0xb123731bb1412f82,0x6812f019019681b,0x219219402a812f04,0x2f30324931209740,0x324909a12f2a4091,0x390090b12f093930,0x63935358a4909492,0x12f129da2fa24927,0xb12f39912f2090fc,0xf413b1370f313961,0x3030e12f161ad12,0xa022f27921af12f4,0xf259e12f030190f2,0x222f59279190f122,0x95358a792a79322f,0x22f2179291795965,0x13b7929522f21794,0x9c1222f1a622f159,0x390f822f1596722f,0x59121322f59022f2,0x1232302528229591,0xf7a22f69829922f3,0x22f461f2692e9f12,0xf0300b323c22f69b,0x22f0990922f8b212,0x9c9b22f022f912fd,0x2323203432352822,0x28f22f28293e22f,0xf2692e9122fa12f2,0xf3200b369132f032,0x23432f6c9332f232,0x32f032f0300b34c9,0xe22f0412f490f0a5,0xa0732f632f0a00a,0xf222f0ab12f090a4,0x490f132f4832f322,0x94532f332fc9932f,0xf6a32f492040da22,0x29422f490497c512,0x690f612f17921042,0x4522ffa07b0b32f1,0x1632f58790fc32f2,0x790fd32f859c3914,0x393030732f39d22f,0x2f890fe32f722f06,0x8080c32f23910183,0x2fac822fc12ff32f,0x28692b9219932fe3,0x31521b9622f7042f,0x1730f142f1591590,0x1231a1db90f71039,0xb1d1ab1ab71142f3,0x1d6a1d5d1d105c1d,0x1d3930dc1d62a09b,0x2d1f1de1d7ab8ad,0x9b42f22d4e1d012d,0x92a4909732df1d04,0xcbc490940d2a02d0,0x2d4909498a09009c,0xbc08a32d22dc90f1,0xcc0971152f04950d,0x52f252f182460f21,0x1f31fe1d7a2b81f3,0x52f17a12452f327a,0x1231517a27a2e1d5,0xf15752f652f1e90f,0x1d57a952f852fe90,0xf25181a52ff90f1f,0x1ab11a15a1232620,0xfc52ff1db52ff90f,0xff52f431fe52fd52,0xf362f262f162f062,0x8562f27a24a21462,0xa16924d1f1662f69,0x2f15a12315a15215,0x15a15a231f80f776,0xb52f552f71691692,0xf23a62f962f862f1,0x62fc52f353123f31,0x52f5c62f7a1620fb,0x1525a4a1521d62fd,0x1d02d7ae62f72323,0xa2e52f3652f2325b,0x62f02d962f2a0f25,0xf7ad62fb62f072ff,0x2472f372f272f172,0x3a0f7a53a0f1572f,0x52f752f5c1d12d7a,0x69062ff52fa52f88,0x212da62f4a0f695a,0xa27a7c27a4a1672f,0x772f31162f51ab27,0x15a6917a872f172f,0x5272f262f85972f7,0x1ab5a0f362f81a81,0x2f7a1ab1ab372f57,0x23231472f462f5a7,0x232327a312b72f38,0xa0f25a282328c72f,0x27ad72f8b1d2a0f3,0x25a2f72fe72f8323,0x7a695a6987a87a5a,0x5a695a698c1d4a0f,0x15a211a17a216921,0xf321211a25a2082f,0x2f3272127a232182,0xa1691692127a2128,0x5a6932382f698691,0x1a11a1e72f692691,0xc72f32328585a0f1,0x75a181695a1f72f8,0x694a282181818123,0xf125a87620f71692,0x218582f5a7a13482,0x25a762f1ab169169,0x91015a25a15a1321,0x3030a0f18149d92,0x351599b5817ad91,0x82f0996a0f252f51,0x7dcd9682fdcd9016,0xf531d9dc6a0f352f,0x7917909b00d99682,0x782f9908a0f452f3,0x9b7940782f4d9615,0x52f079d90f299790,0x2d42d101015882f5,0x82fb82f103031585,0x2f42d51d82f5913c,0x82f52d505652f6b8,0x2fe82f05752f65cc,0x22d9b59b49092ff8,0x659055c58852f539,0x2f539b42f22df82f,0x42f092f659d95895,0x92f1058192f59d9b,0x1592315815158101,0x2f292f5159d95815,0x5492f392f41991d8,0x2f05159592f05099,0xf5892f792fb52f69,0xdc50f52f55c50e52,0x62f5ca52fd1d32d5,0xfb31f692f59592f0,0x41dc1162f532d892,0xa0f362f59a0f262f,0xed1f5c0462f5dc1a,0xcd1db31f5cb31f59,0xd1f12a92f59992f5,0x99915b92f990159f,0xf392fba0f1410505,0xf1405050992f5c92,0x2d62d392f1210a92,0xf1492f3123157187,0x2f71a2fd90a2ff92,0x2315810191ca0f56,0x191196979d959159,0xa2f70193a2f2a2f0,0x991da0f662f5a2f4,0x5f92f62d596a2f12,0x9211d2a2f5d97a2f,0xa2f72d798a2f2591,0x92f196921d3a2f50,0x9159762f70119795,0x2f159159794a1815,0x49a2f0196957596a,0x2f1969591929a2f5,0x2a42024259397969,0x927959aa2f192592,0x1979197941979397,0x2f19216c5910a979,0x91ea0f862f7591aa,0x2f792fe82f1882f4,0x2fda2fea0fca2fba,0xf0b2ffa2f1491ea,0x3b2f492b2f1b2fea,0x6b2f15b2f4914b2f,0xf490971b2ffa7b2f,0x2b2f09ba2f609962,0x2f92d82d09498b2f,0xfa0fa62f4909493b,0x2fca2f8a892ff82f,0xf82d6b2f5b2f494b,0xd7b2f0971cb2fbb2,0x99b572903d90b392,0x9b3d93538329313d,0xb2f0b0f3d91413d9,0x870373130353813d,0xfd972e9203eb2f7,0x2900b3513b13071b,0x970990db2f8bc72f,0xd90b3a2d70303537,0xd93d99b5f62f2903,0x423d939b35383293,0xc2f00c2ffb2f3d92,0x329d90b32952c2f1,0xdb2d32924353833a,0x2340d3a0b3293ac2,0xc2f6c2f8f62f5c2f,0x2f292e920308c2f7,0x2fd91b0fd9540d8b,0x2fcc2fbc2fac2f9c,0xf0d2f2fc2fec2fdc,0x23d2f2d2fd2d51d2,0xd2fd9290934d2f19,0x91c2f2a03035d2d5,0x6d2f9c2f2900b357,0x7923058172f539bc,0xcc2fbc82d67941d6,0x95d2d8d2f797d2f5,0x72f3b0f39cc9d2f7,0xa24b2dfb2f2e72f2,0x793b0fdc2fcc92dc,0x2f42d2a040584d2f,0xf72f0c372f095ad,0xa2f420d04c2d0c2f,0xf0a09cd2fbd2f0aa,0x5d2fd2ddd2f0cec2,0x9ed2f580c6596d2f,0x5903058472f090c5,0x9192a2d5fc2f6096,0xe2f5fd2f62d2a2a,0x85572f1921e2f5a9,0x580c580c09913b65,0x58652e2f52d8a040,0xd8a19f9992f19690,0x92f1969f953e2f72,0x9391295b0f672f0a,0x518159659795b0f2,0x94a082f59159d979,0x82f790613b296d9c,0x90793d90aa0497c1,0x7b1690f282fa2d37,0xa2d790db1d9507b0,0x6772f51591579581,0x6791e1f565979539,0x97958872f53950d5,0xb92f58550dbb2f65,0x90152f8d2f5713b6,0x152fcb2f39157196,0x5181195979519819,0x94a7871910190179,0x3b67901969597597,0x581515903159d2f1,0x5159d95815159031,1381761]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 177 [0x4753881f1d453087,0x882147538ca8213b,0x1c94508721c94750,0xd308721453038e72,0x72145348e0721467,0x9145087214c2d308,0x58e721453081b82d,0x214508f9d7214530,0xd5308721476d3087,0x72153080ad72186,0x40d530882145368e,0x1c62145601c7214,0x1c721401c5962146,0x4501c9c72145e2d0,0x1c721454a01c721,0x14501ca9721452d5,0x4501c72147501c72,0x7214501ccb72179,0x1453019869214095,0xfa76914530197692,0x6921756308214530,0x5630769215630e98,0xa8692140960721a4,0x9146307692146306,0x97692146301982a6,0x14630fa769146301,0xb91630721430fa62,0x3086921630a97692,0x6921763076921476,0xda63066921630e97,0x3076921794630821,0x821a46306211a46,0x530ab86921a3d453,0x621a4530ab769217,0x14730598214a1d30,0x59821da30596692,0x1a43059769217943,0x4530821a43059621,0x690c1453076920c1,0x5309c7278e145307,0x72154a300ed721a4,0x43008d621a454a30,0x4b72b91422d30721,0x22d30e9721422d30,0xb72179422d307214,0x490d30721422d30c,0x72b91da53076921,0x991453082b91a453,0x3076999145307692,0x214531ad7213d145,0x308692145b3d0769,0xcd1453076920b145,0xd3d721a4530a972d,0x21414d3076921453,0x4b72188e4530769,0x921c94750821da53,80368330465366134,0x21453011d7214753,0x7530869179475308,0x721a475307211a4,0xe0d530769214c2d3,0xe9721da530e97214,0x794da530821a4530,0x18d621da62d30621,0xdd1da530721da30,0x530721da53098e72,0x21da530cb72179da,0x5301b8692d914507,0x7214530a8e769214,0x4530cb721b8e4530,0x721a4530c8e721a,0x530fcd72ecd1a453,0x1c3d451ed30821a4,0x29721c3d56302982,0xd8e3029721c3d630,0x821c0d4aa5308214,0x2972115d4aa5029,0xaa56302982115d45,0x297214aa63029821,0xa530ab29821aa630,0x6214aa305929821a,0x1aa5304b721aa630,0x29721794aa53082,0xd46302982a4d145,0x21c0d4305929821c,0x63072145301dd298,0x1c0d43059721c0d4,0x929821c0d4753082,0x1463392972145633,0x2972145339ab2982,0x3399c29821433959,0x2b91453392982145,0xb2972145339a9298,0x45dc30298145339c,0x502972145dc30721,0x2145301929821409,0xe92982175630298,0x214dc63029821563,0x6302dd7214dc6307,0x972146306b298214,0x6306a29821409602,0x9721463019298214,0x630a92972b916302,0x297214763029821,0x821630e929721763,0xe8e2982179463029,0xa3d4530298214530,0x298217530ab29821,0x4305929821473059,0x2145302ed2982179,0x5302982145302ed7,0x454a30e929820c14,0x307291d145302981,0x490d30297291d145,0x2982991453029821,8930920813]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 801) (nx := stop_x_6) (decH stop_P_7 2037 [0xbd2f1a4e2f051581,0x80cd2f7b0f703b01,0xd2f74e2f8b0f8080,0x2b921a787030375d,0x51590302e2fad2f7,0x91616375159d9581,0x5609659d958a72f0,0x11a7181c92f31231,0x19691063e2ffd2f,0x5915979181510e2f,0xf7591592318124a7,0x82f759159794a482,0x17958159159794a5,0x919691a91a903779,0x2981a21e2f570405,0x5e2f2323260d3123,0x8323260d32a6e2f8,0x60d1c0928e2f7e2f,0x921c496988a860d8,0xf11c292160d21692,0x492324932921c9e2,0x81a6916916921212,0xf6926911c693270d,0xf32329c8bb0f87e2,0x181691c18e2f85e2,0x9121692691821a69,0xb0f2971c11c13210,0x78ae2f799290707c,0xe9be2f7287303070,0x300930b293a67e97,0x93a290919ace2f30,0x29ec29ec291c0f2,0x432a383529029029,0x9329db0f32910143,0xde2feb0f30932932,0x49de2f015e2f8b73,0x494fe2fee2f99090,0xf360ec3013570f2f,0x26c0fbe2f22941f2,0xb092cb62ce2f1249,0x8b2f291f2ffe2f2c,0x2f2f2f29cb0f2909,0xf2f5f2f4f2f2903f,0xf2f8f2f7f2f82926,0x28293030290af2f9,0x293ae929e9bf2f29,0x9df2f620c0f6cf2f,0x94240ff2f3ef2f21,0xf092900904929092,0x90090090103f003,0x930b2f2f293a649,0xa403f30e2d203f30,0xf293ae2dec09299,0xef2f29ec3f2f291c,0x90290603f503f290,0x290902422a038352,0x29db0f32c0f4f2f3,0x3f703f3093293293,0xf3903f2c0f29680,0xa290932932932adb,0x3fa03f221f2c0f2,0xe03f309d03fc03fb,0x2f82d6221f09f03f,0x3f6013f863c0f7f,0xa03f6365b60503f0,0x13f213f89113f689,0xc0f896394413f63,0xf92d613fca513f89,0xf897e2fca4c0f8f2,0xa0ca0603f103fff2,0x713fca2b03f703fc,0xf08509813fca3989,0xa913f4040639c03,0x8ba13f099f2f0a09,0x90203f09498e2f09,0x3f89d03f803f0900,0xfe13ff2dc13f09b1,0x989496094094f13,0x9509af2f609023f6,0x3f6366a60e2d0980,0x2a0989123f619e0,0x909223f408905c0f,0xf6f03f21909323f8,0x892394223ff2d423,0x113f19028921922a,0x89092409e13f713f,0xf092cbbf2f6c0f2a,0x13f623f523f19403,0x9092123f609f13f9,0x9009723f39990858,0x2a26823f39990859,0x8a823f192723f119,0xf8a0a23f923f051f,0x649c23f3c49bab23,0xfc23f009ba49d23f,0x3f4063985051fe23,0x49033f0251f8a0f2,0x51f133fd23fc989,0xba241939033f6919,0xacbba4919449198a,0x9f23f6949198acb2,0x9e2f4a2989491964,0x29ba293903d40c90,0xa892525293989290,0x9229189cb89c929b,0x5329aa289203d128,0xfa24962294913aa7,0x3f0351f8a0492492,0x3c05b260963c4933,0x633f261533f433f,0x3c00c0f609261616,0x21a733f21606a060,0x3cd0d1209106333f,0x626565bb2f613c21,0x833f68906ba06068,0x19905b0760963989,0xba113f62196113d0,0x976123d19cb833f,0x413dc9533f213f85,0xa67c0fb33f63923d,0x5639896461313f6b,0x89ba060413f6ba26,0x6189141893b61606,0xa07089874a741010,0x96789c33f789070b,0x391940c90513f691,0x3f19ba819519570d,0x70d018970d19ba61,0x918919ba1ac33f19,0xc1891687713f1921,0xf290296812151512,0x151412c189061d33,0x891606c913101062,0xa13f16160990971,0x33f88b80e33f0999,0x3070e23f813f7b9f,0xbb0f873030799730,0x57b97b9043f72872,0x1b13f8c0fe33f418,0xfa03058143f8c0f5,0x13f39ee2f7fa9c39,0x92396f2d19243f1c,0xc0f9c189189e13f1,0xf492492043ff33f9,0xf823ff13f913ffe2,0x6fa11989343f1f23,0xb290296809565609,0xa60989443f68906e,0xf2fc96360604d0ff,0x76189189fa023f60,0x1606a06089109909,0x6fa19443f26cb196,0xa543f1123f1f2f19,0x1061033f223fc921,0xa643f0ac0f02a106,0x1f8a0843f09743f6,0x96bc0f49943f045,0x6113d0199643f076,0xa43f171616099097,0x49943f743f11a109,0xf16bc0fcc0f10610,0x323f1bc0f843fcc0,0x13733f12611f133f,0x3a43f543f1243f2b,0x161874a14a12c181,0x94990423f6919410,0x91fa39da18151391,0x191fa89ba8915213,0xf62291892189ba12,0x21962cb203d12b43,0xcb649c43f62523f6,0xd43f1970d6123d19,0xf19219189194921a,0x949311f494049623,0x3095094970311f30,0x96093903909311f,0x903095093949e43f,0xff43f19239096093,0x703039139053f730,0xdc0f70303709153f,0x740990353f253f72,0xfa1d09253f390449,0x9053f3909390453,0x9da153f553f090a,0x30d353f093904094,0xa1d0a392e1f0331f,0x3f40390331f00a09,0x9210101017390965,0x391653f730f753f1,0x1f43f31231039189,0x9053f39953f853f7,0x53f49a53f39853f0,0x92a53f13b03930d9,0x239219252823923,0x79da209409b53f19,0x9195195819391939,0x139b53f581924944,0x490971b2ffa04139,0x3f092a092b2f2a09,0xf31d0943d33d49c5,0x9494b2f8a49093b2,0x2f5b2f31d498a490,0x17b2f49f53f33d6b,0x909031d143d0973b,0x2413032933a013a2,0x7873a9970933a31,0x30297fc0f3a72e92,0x2f4970f2f0990929,0x3009771f749030ee,0x3a4909063f29453f,0x933a163f32933a3,0xf263f33a32420343,0x93292420343d9363,0xd29030300953d30,0x63f163f3a063fd94,0x553f8e43f0663f25,0x9c53f40d292e920,0x863f763f3afc0f3a,0xc63fb63fa63f963f,0xa040309e63f2d63f,0x73f09650f39f63f2,0x9492903029173f0,0x230525bc273f763f,0x3951d6473f373f39,0x3f0d0fa63f33d6bc,0x873f773f673f3957,0x53d263f21d0f79cc,0x973f39650f39ca24,0x91d0fb63f43dcacc,0x909a73f0406173f3,0x3f090363f090c093,0x90a09b53f4023fb7,0x73f0949c73fc63f0,0x9509c13f3909392,0x3f09609394963903,0xf0989653f4771fd6,0x609616e73f39d73,0x3f498930df73f094,0x3a52513929030d08,0x1f49ec2939290139,0x394e1f373f097677,0x9da2d0f183f85615,0x52550d639da473f3,0x7639f53f50d6393a,0x773f13b0673f09]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 176 [0x1ad29721453096d7,0x2145b3d029721453,0xf8e720b14530298,0x21453d3d29721453,0x3029721414d30297,0x14e0d753081f1d45,0x29721c947502982,0x14c2d3029721c945,0x1b2982d914502972,0x15303ede97214530,0x1d59721463021d72,0xb9453021d7214302,0xdcb7214753021d82,0x14a6d53072453021,0x3039721409503972,0x214530391982a145,0x6303981453039197,0x721563039e982175,0x960397214a6d630,0x98214630396a8214,0x46303972a2146303,0x97214630391982a1,0x9163039714630391,0x3982163039a972b,0x8217630397214763,0x39e97214630398b,0x8217946303982163,0x53039821463039f9,0x1753039ab821a3d4,0x98b8214730395982,0x4303959821430395,0x214303959f982179,0x53039721453009e7,0x20c145303984ed14,0x3947d70c14530397,0x214530398c821453,0x19e721430d530398,0x1490d30397214530,0x397299145303982,0x4530395ed7991453,0xd039721453029e71,0xb145303982145b3,0x3039721453039e72,0x1475339ca821414d,0x503982145339ca72,0x21c945039721c947,0x39f9817947530398,0x1467d30397147530,0x3972145357d3972,0x1453393a7214c2d3,0x391b82d914503972,0x145039f9d7214530,0x39721476d303972,0x530390ad72186d53,0x9721440d53039821,0x72d53072145366d3,0xbe972175306b7214,0x9621709506215306,0x179409507210950e,0xa0d72140950f972,0x7214551d30721453,0x14530ec72175306a,0x19821453c4d01982,0x145309b72145309b,0x1982145c1d301982,0x53019f9821794530,0xf982179756308214,0x1456303a82175630,0x1453072d91456072,0x72145630ea82c6d,0x4c5d63072145d4d3,0xb4d721431d630721,0xb9150d6307214630,0x63072150d630a972,0x150d630e9721750d,0xf982179450d63082,0xd5d630721450d630,0x307e5d2146307214,0x1430196b721472d6,0x6ba972b916306b72,0x972176306b721630,0x946306b8216306be,0xd72146306bf98217,0x960e1d7214096082,0x6072140901962140,0x409eb6072140992d,0x960621409603c721,0x6210960a962b910,0x7210960e96217096,0x960f97217940960,0x821463f8d06a8214,0xa0d7214630a0d6a,0x2135d6306a721463,0x6306a82146303dd7,0x5d214630705d214,0x6306a821463049e7,0x21451d630721451d,0x6aa9621430196a7,0xec82176306a7263,0x214630ec72a21463,0x1972a21463009d8,0x2a2b9163072a2143,0x1763072a21630a97,0x30e972a1763062a2,0x2a2125d63072a216,0x463082a217946308,0x1a2d463072a21a2d,0x19821463c4d01982,0x146309b72146309b,0x301982163019e972,0x146c1d3072146c1d,0x19a972b916301972,0x9621763019721630,0x1794630198176301,36585338435970]
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 801) (nx := stop_x_6) (decH stop_P_7 2071 [0x3f39da0139da1939,0x3973903739139187,0x9031521973f3b189,0x393a521391473913,0xf283f3913139101,0x283f0fab73f9904d,0x2b970303709c73f8,0x309509f73fa73f7,0x3f31231390960939,0xb089083fd73f7175,0x24242a9076e73f13,0x83f383f19a92a920,0x19f91946f92f9a94,0x583f383f621a19a9,0xf9483f19213b1059,0x722913132a7a9191,0x1075d0f297e92030,0x2903616131f61f29,0x29db683f29010db,0x9901db29db041f29,0x29329db70301f970,0x883f783f30292423,0x292e92030983f229,0xd0f2980dc53f29d9,0xfc83fb83fa83f295,0x2093ff83fe83fd83,0xd9293f193f2463d6,0x663d73d493f90d09,0xd29f61f29d929029,0x3d893f793f693f90,0xf29036f9993f6d97,0x29083da93f90da83,0x983ddb90dc93f290,0xdbb83f29041f2902,0x26e93fd93f193f29,0x656383ff96f92305,0x9f93f6d0fc83f33d,0xa3f0a3fd93f693ff,0x52ca2a3ff9663d1,0xdca79ca242ca783f,0xf293fa980dd83f43,0xf3a3f6040e93f793,0x883f05809680d4a3,0xc0a483f40a0400a,0x8d0fe83f095a3f0a,0x9a93f493f63d6a3f,0x9a3fa90a5a3d93da,0xf09656a90305360a,0x2a983d73d9d0ff83,0xf680dba3faa3f624,0x3dda3fa95993dca3,0xfea3f605a90a161a,0x1979a9056ad0ffa3,0x779ad0f1b3f0b3f6,0x9161a9129a91a929,0x29101f92b3f29f92,0x7296141290496149,0x53f656a929526163,0x3f1a76161583ff9f,0xb3f3b3f646f9560a,0xa971a3fa9f9bd0f4,0xa97a9f97191a9f97,0x5161a90302a3f761,0xf706129161a92912,0x3f3a3f1015a3fdd0,0x71a6a3f7ac780ea,0xfa3f4a3f7b927303,0xd59693d6b3f5b3f4,0x614729161a9297a3,0x2129609656a92952,0xf811f0b3faa3f14b,0xba3f7136b13215b3,0x65916b3f911f1b3f,0x97a91a9f97ca3f40,0x7a971a9f97a91a92,0x147da3f1a71a91f9,74049972742559657,0x22fe970701014731,0x3f80fd0f9909907b,0xf6a87e98030e977b,0x269e927292e980e0,0x7b3f8b3f6982461f,0x92720282029972e9,0x1b171b01b5187276,0x10147aa1aa042151,0x101041d951813199,0x30b2961312e0fd9,0x933a3299a9b3f303,0xa130104037683f02,0x31419a303243e0f3,0xb3f7b3f09aa0300b,0x90990c90bb3f18ba,0x23031c9740990149,0x28b923231da020f7,0xb3f232322b31cb3f,0x32ea3528231ea23a,0x16c030315312bb3f,0x9a2303231795e0f7,0x3f09202421922a23,0x2afbfb3feb3f19db,0x8ad97e0f0c3f85d9,0x2c3f1c3f32420403,0x8e0f5c3f4c3f3c3f,0x624200940903092a,0x97c3f6c3f349093a,0x36369e0f8c3f0930,0xf31c3feb3ffb9c3f,0xbc3f030ac3ffb6c3,0xc3ffb0ca025250ca,0x858500a07c3fca2,0x93c3f0a4fb3f00a,0x6a360fbcc3f3fb0a,0x3f095c3f4c3f3fb3,0x342dc3f3200b38c,0x82290fc3f32ec3f6,0x920240d3f219252,0x9529192d3f21d3f,0x3f2a290929498095,0x94040090094d3f3d,0xd0f2952293424240,0xd3f5d3f32420403e,0x3f3032a8d3f7d3f6,0xf9d3f3290363090d,0x3d3f34c30bd3fad3,0x35b34cbe1f065d3f,0xa525dd3f03cd3f4c,0xd3f53d4d3fb2d4cc,0xd00a5859d3f0ca06,0x7d3f09c2d2d3f461,0xc34cbd3fad3f00a0,0x6a38d3f093194304,0xf29329200b323293,0x2e92829320303ed3,0xe3f563ffd3f5c2f,0xe0f8ae0ff51f2983,0xf82e3fbe0f81e3fa,0x292e928294e3f3e3,0x982982926e3f5e3f,0x3f9e3f88e3f7e3f2,0x5de3fce3f3be3fae,0xd30b3d30e0f08b3,0x7e3f31e3f0fe3fa,0xc2f032fa0dce1f03,0x83f763f3f2f2f2f9,0x3f3a0d0f3f3b83fa,0xd4f3f3f3f2f3f1f,0x3f7f3f06f3f5f3fa,0x3f9f3fb3da0d038f,0xe98e3f2bf3f292af,0xcf3f690280f3f282,0x9ff3f698ef3fdf3f,0x82e3f004f295c2fe,0x61f0161f863fac2f,0x3f1f3f3161fce0f1,0xd8ef3f2e928c3d2f,0x29563f304f204fc3,0x8c3dee0fde0f404f,0x2f9e3f82e920504f,0xe0f8ee0f09963fbc,0x3d661f84f3f3f3fe,0xfe985b704f604f8c,0xfa63f7f2fcc2fde1,0xf3f5b804f85b5c83,0xa04fe90904fe985,0xfdc2fe9ae3f23e3f,0x80d0d83fb63f8f2,0xe9604f204f26f3f,0xe9ee1f0be3f84e3f,0xc63f9f2fec2f132f,0x8f3f7f3f08b0e83f,0x704f304f8e98ff3f,0x6ac04fb04fe90e90,0xaf2ffc2fe98030e9,0x98b3d6a5f83fd63f,0xf2692e92d04f292e,0x690208e04f6989f3,0x4f2f04f292e9b04f,0x3f2692e920282001,0x4f61b2e969c04faf,0x314f1b26214f4211,0xf8514f5414f24192,0x4f091d2f1b01b680,0xbd3df63fcf2f2361,0xf2814f1b714fd3d1,0x14f914f24314f114,0x4fb14f22a303034a,0x39a2aa20343528c1,0x19aa2914f7b3e3d2,0xf092d2f40e14f403,0x49809509361f6f14,0x90097b361f09309,0x920343024f627b0,0x4032a14faa092323,0xe1f224f61d2f124f,0x25d0d073f3d2faaf,0xaa0324f3b61f7b25,0xeb714f343424faa2,0x2f9a0f1f03430930,0xb0624f524f193fef,0x14f24414f214f205,0xf4d2f019219124fe,0x19219293f173fff2,0x4585814f0a61d02,0x24f09e3d824f724f,0x24f524f04041f1f4,0x24f924f092909346,0xf8d24fc24fb24fa,0x9329d9242040d92f,0x24fd92e0fd929092,0x24f034ff24fe24f9,0x6234f134f09d929c,0x9b0d3924f90d0903,0xf1f534f09eb3c0d0,0x3e24f693f003fea3,0x3734f634fea35b36,0xa34f934fea04834f,0xf24f793f103fb34f,0xdb0d02525053dca,0x4f493f095d2f0eab,0x90c0d0900900a03,0x34fea09c34f6a0ea,0xa4f1f0093090409d,0x90134f3a24f332fe,0x3e34f6ac0d030930,0x6c24f73d090ea3ea,0xb24f893f09ea3093,0x34fea03eb303234f,0x4c9c34f00b30c93f,0x4fe34f0534f0b37b,0x282ea2044f62eaf3,0xf1902ea534f2ea25,0x36a61f3a30940d34,0x99a144f303030b29,0x4f3e0f3244fce3f2,0xe3fc93f302903034,0x4544f03a525444fd,0xf0f33a292420644f,0xe0f3a993f291c2f3,0x44f944f844f744f3,0x3344f6309aa44f33,0xb3d83de2d36a0194,0xe3f3194f0f40939a,0x2c44f62b44f3030f,0xfd44f199a2042024,0xf2343744f639ae44,0x1f35b034f44f3d44,0xf3f3d93f503f9a6f,0x154f9a5b054f39a5,0x354f9aeb0eb3254f,0xb0d5f0f844fcab2d,0xe93f603f9d3f09a0,0xdb0d09a6f3f05f0f,0x9a009fc944f0ac2,0xd2fad3f0e44f4e3d,0xfca93f273f203f6,0x9524f0eb0fc7f3f,0xf3554f454f9a0c0d,0x4f9a30c0d444f244,0xf9a7f1fbd3f0fcb4,0x4f0fc8f3f0fc0532,0xb39f3f2409ac962,0xf4c9030aa454f030,89455347]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 154 [0x29916306216308a6,0x14630ca720b16306,0x3b7630721c946062,0x97606217630ca721,0x30721763061d721c,0x7217630f97217976,0xb1d630621463024d,0xa8232d1794630821,0x46303a7217946303,0x46062d9179460721,0xb72c6d1463072d91,0x216301b621796301,0x5d0f982794630f97,0x14630eaf98214634,0x4d6307214630ea72,0x62140d630f97214d,0x453059e72140d630,0x79e721453069e721,0x2143059ca7214530,0x24d59721c940596,0x32d1794305982143,0x3a72179430593a82,0x9179405972143059,0x59f972d91405962d,0x345d059f98279430,0x721430ea59f98214,0x53089e721430ea59,0x9d821453099e7214,0xc14530820c145303,0xc14530b6d829dd0,0xadd8214530b6d72,0x53047de9820c1453,0xe97214530a9e7214,0x7945308c8215308c,0xd3d8214530b9e721,0x4c9e530721454a30,0xd821f1d454a30821,0x3057d821454a3007,0x1454a303a821454a,0x30ea82d91454a072,0x45306ede9821454a,0x4b7214530d9e721,0x9430d53082130d53,0x9e7214530e9e7217,0xd914502c7214530f,0x1ae72145300ae72,0x82145302ae721453,0x4530829914530d6d,0x14530d1d8233d991,0x6d8214530d1d7299,0x991450729914530e,0xe72145303ae72f0d,0x45305ae72145304a,0xd824dd0b14530821,0x3019d720b1453019,0xd72145306ae72145,0x1714d306217530d3,0x8ae72145307ae72,0xf1d459ae30821453,0x4b82a5d17530721,0x1c97504b7213b753,0x61d821c93b45072,0x213b75308213b453,0x308215dd475308ac,0xc9450ca7216dd475,0xd821c9475029d821,0x5061d721c947507d,0x8ac21c9750721c94,0x4750821c98dd4750,0x1c94750f982179c9,0x50f972179c945072,0x721753024d721c94,0x530f6d8212ad7530,0x2794753061d82147,0x3007d7214530f6d7,0x3d721767d3062175,0x21530e3d6217530e,0x94750821475303a8,0xb82d91475072d917,0x7530ea8217975301,0xe72153024de97214,0x914508b7214530aa,0x1b82d932d145072d,0x49d5308232d14530,0x82d914503a721794,0x1b3a82145303ad3a,0x45bae303a8214530,0xd721449d5303a821,0x14501b72d914503a,0x804d2d97945072d9,0xcae721794bdd530,0x72794530ea721453,0x3017d727945307ed,0x82453017d627945,0x30ea821440d5345d,0x40d530ea821458ed,0x98214563d0f97214,0x3d0ea721453053df,0x14530eadae821456,0xcb7214530ea53d82,0xeae450f9724530ea,36581058209569]
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 801) (nx := stop_x_6) (decH stop_P_7 1485 [0xff44f34754f654f3,0x5b525a54f954f854,0x13f7d2f9f1f49c3f,0x4f5b82f93f573f0,0xf4054f5b4252548,0xf4cd3fac3fd41f7f,0xfd54fc54fb54faf1,0xf313f213f8d2fe54,0xf7f0f1a3f0a3f673,0x64fd41f4f54f904,0x634ff44f164f834f,0xf0f4254f154f734f,0x64f194dd3fbc3f08,0x73f513f9d2f364f2,0xf04a04f8f0f2a3f9,0x34f0eb1909f0f464,0x90390af0f04354f9,0x3a3f42d390a03963,0xd2fb980390390390,0xb904a3fa73f813fa,0xbd2fff1f0a0b980,0x890a0564f0a08585,0xaf0f040940a664f,0xa0409764f481d0a,0xa3fcd2f832f002f0,0x4f8864f0390af0f5,0xdd2f932fb9102f96,0x8b06a3fc73fa13f,0xfb98b8b9a64f80b9,0xd64f0a81dc64fb64,0x64f40202f4040585,0x2d491df64f0a20de,0xb64fa71fb04f93df,0xd274f0c9174f074f,0x9e64f4454fc34fe3,0xf09374f0a0940940,0x4fa3d0940940474,0x94554f09c9c64fc,0x5350500906590504,0x4674f3574fcc3f6a,0x35436a9a3f49ed2f,0x4f2406a4a44f6a85,0x64239874f6bf0f77,0x74f39cf0f974f242,0x9239639030cf0f2a,0xcf0fd04faa3f62d3,0x74f774f239f64fda,0xfb74f19b92192b99,0xfd2f8b9232b95074,0x822bba3fd73f323f,0x38174fb93232c74f,0x2ea323528232ea2,0xf874f24c90274fea,0x242df0fb74f24a74,0x423f0e2f40df0f40,0x240df0f0ca3fe73f,0x4f65924092424f3d,0xf192f3df74f592e7,0xf2659030ef0f8084,0xf0ff04f09ed3fec3,0x3232f3d59374f79e,0xf9a2034239a014f2,0x2424f74fe74f2474,0xe2f4019219409219,0x997400940da3f091,0x3599199751995991,0xea3f52d390396395,0xf73fe23f2e2fb980,0x905659050b95fa3f,0x939ff0f184f19504,8770044469286465,0x72d39da6395319da,0x84f184f192b20b3f,0x2bb92b19b9519b92,0xf083f133f3e2f8b9,0xc94c904d198b91b3,0x4f1904d696794919,0xf8584f1979597948,0x9696790684f59101,0x81a91a92977904d4,0x94a784f591597951,0x96884f1884f2960c,0xf984f789103dc912,0x67913910139032b3,0x476a1049129984f,0x70aa290aa1010101,0xca84f19a49049010,0x2104179518104927,0x216161016179d3d1,0x90161c9aa49aa104,0x1216b21049101614,0x7c2122b232a84f32,0x91291291490c9079,72743759211267079,0x1c924690fb84f101,0x21dad3d10404707b,0x2b212b84f3210104,0x7010210701010712,0x84f6b92f5861a9f9,0xc84f602fb54f571c,0x9e84fc54f1ad84f6,0x1702f46123d413dc,0x54f201f73b3ff84f,0x5839139da139037d,0xa094ff84f6583f79,0xd84f74a802fe54f1,0xf82b4b3fb33f094f,0x59795814ab92bf54,0x181a971a9f970151,0x264f691959159795,0x37364f196141941,0x61a9030125139139,0xf71194f08a9401f1,0x4010585501f71294,0x9037515903740815,0x4902f0394f133913,0xf1394f0294f40801,0x87841990a02f194,0xb950b9b02f70808,0x904e2f012f494fac,0x4f63782b92528b79,0x4f41990112f46159,0x21894f794f049069,0x8192189189664f19,0x3904139139764f5,0x8b0f0e32f7072b97,0x864f7494f994f8b0,0xa964f7ac01a0f075,0xb920b92b9207ac21,0x64f0b9a94f805807,0x64fb9082b9192b9a,0xb9601f8082b919b,0x92b927ac219c64f8,0x72b969272b924a2b,0x40a9581080101010,0x4d64f701f71594f6,0x903151810e64f192,0x694f1894f0759175,0x7407401075801f7,0x1fa94f080794f14,0x901fc94fb94f1409,0xa4901f1049740490,0xf75b3f14b140161f,0xb9074f139f64f020,0xb16b1b95d94f8192,0x3f32326b3f243f16,0x8b9585b91174f8ab,0x581a01fd94f48b91,0x374f5e0f716c40a9,0x1231391390371075,0x11916b121b9187b9,0xc16b3123184f774f,0x4fd70f161614a212,0x1b01fe94f1969187,0xe94f31231039144b,0x84f974f78a1f1271,0xf1904039214b0ba2,0x713914213a74f9a1,0xf94f3216b139020f,0x216b1912b22b22b2,0xb74f192aa1fb9193,0x4f0a4f14ab91d94f,0x7b1c91924c01ff9,0x3d12101010190c97,0x944a0a4f171404df,0x4c974c91a4f4a14c,0x4f1a710416fa44a1,0x9490c9079e01f2e7,0xf5e0f71904059196,0x5905916916927f74,0x4f3123157484f140,0xf23584f084f7212a,80829837502324481,0x72b91927597684f1,16]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 951 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[87,291,132,288,94,138,311,285,294,314,21,282,297,178,287,377],[370,182,104,2,316,293,117,89,286,325,122,327,220,85,211,146],[90,241,99,119,86,95,137,107,240,120,121,192,283,269,289,31],[154,149,292,38,163,373,331,127,23,229,112,298,32,130,101,158],[153,68,63,24,25,329,65,259,171,46,17,506,123,150,656,657],[662,663,664,665,666,667,668,228,1204,1222,78,28,523,524,525,538],[539,33,40,191,55,71,67,273,1161,84]]
def stop_d_8_0 : List (List Nat) := decS stop_W 56 [0x5300be7214530fc7,0xd773d2145307214,0x530bc60d82145300,0xc821453049bc8214,0x530bc2982145308b,0xc8214530bc4b8214,0x30bce98ac214530b,0x821794530bc82145,0x383d07214530bcf9,0x7214531be072145,0x1453fb072be21453,0x1d821453081d4b82,0x81de98ac2145308,0x179453081d821453,0xbe721453081df982,0x5307b59d82145303,0x2d721453059d7214,0x2145307b82145300,0xbe755d214530755d,0x5307bf3d82145304,0x7b8214530f3d7214,0x453087b821453049,0x7b72145307b29821,0x214307b597214630,0x307be972175307b7,0x98217945307b8215,0x45be3062145307bf,0xc82127d454a30821,0xd453072127d45302,0x62145306be721b2,0xdd214530721437d3,0x860d82165d45307c,0x453060d298214530,0xc821454a3060d821,0x3060d721453060d2,0x306214575d062175,0x214536c0727be45]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 951) (nx := stop_x_7) (decH stop_P_8 1430 [0x171fa12110d517a1,0x381f17910d281f14,0x681f581f7afa481f,0x881f781f791a910d,0x670975a81ffa981f,0x5930b81f7471fa15,0x5a93059305715905,0x310f0a98059015a9,0x10f1902b4c81f010,0x1f40da04a942ba92,0xf81f4242e81f41d8,0x410f50370f501247,0x703a701091f201a9,0x191f010370f0a981,0x3a0caa9410f291f,0x1f591f491f391f01,0x18fa15819c791f69,0x2350101910381f12,0x301fa1358705481f,0x6e9899e94a050530,0x1f8191fc81f0581f,0xe901fa0e94a10d89,0xa02a5810ba04ae90,0xf840681f392a801f,0xf010ba2a0192a291,0xf1230fa153012991,0x1f1218010fa30781,0x91f0fa1391f04088,0xf1fa1fa15010181a,0xa0b30b01901fab91,0xfa3b16691691fa1e,0xa591f491f1d81f41,0x81f230faea13b81e,0xf81f0701c91f0109,0x1f3d91f01903691f,0x1f0101fa05310de9,0xf2301fa1358104f9,0xf19053791f040a81,0xa1f141712121610,0xb2a1f1a1f1a9610f,0xeb1567097193a1fe,0x59575934a1f7471,0x1a91957590175a93,0xbaa9094685a010a8,0xf192470241405a0,0xf16a1f25a1f1a976,0x60fa978a1f9977a1,0xa1f19a1f9914aa97,0x1da1f99ca1fba1fa,0x1feb1532912ea1f3,0xf0173eb3290b1ffa,0x10216692912959a1,0x911b1f29eb1aa1f0,0x291eb152913290b2,0xeb1ea0b329122b1f,0x5921a1f121669291,0xeb3b129129ba1f41,0x13b1f3aa2a1f2351,0xf3aa5ca1f0373573,0x313530b5b1f354b1,0x31b46b1f31353129,0xa1f033a1f2353129,0x147161091253535d,0x6090218210187b1f,0x7097202902129301,0x9308b1f747217916,0x3059230272902902,0x91fb19b1f279012,0x18ac170b9189619a,0x29ac01018011a0f0,0x2902980201297918,0x291c9119424ab1f0,0x1fbb1f109468f901,0x454a941794c9f9cb,0x1247424194141f95,0x18417039161091bc,0x229184041839010,0x9019020129101018,0x1a7011a1791ac201,0x1fdb1f0290298170,0x1a0c1ffb1f1aceb,0x20291011a7907901,0x2010217987020358,0x90e9998610201020,0xf1c1f8db1fab1f01,0x1f06010201790400,0x79810202013c1f2c,0x401902ac98010201,0x5c1f4c1f039eb1f8,0x6fb1fbb1f1216096,0xc1f292c1f2121609,0x9612121096096214,0x960c1fcb1f12160,0x625c1f293c1f2126,0x1191fd0f12109609,0x8201011918149b1f,0x609612196c1f2021,0x10298404023b13b0,0x9307901282160910,0x7017c1f010203505,0xc1f0098c1f019020,0x20179020400f069,0x1021798104ac1f01,0x2a91902020203580,0x918a492a92096096,0x12134938b181f166,0x9592cc1f498abc1f,0xc1f8a1a10f154916,0xec1f494b1669494d,0x9130a30a49169592,0x490fc1f4ba10f154,0x170f9a0d1f170f19,0xf12d1fe60f11d1f2,0xfc1fe60fdc1f2e60,0x9619214546096192,0xa960962424620960,0x962a94d1fd93d1f2,0xcc985d1f2a920960,0x6096194bc6d1f42f,0x2541420946094209,0x1901026a06a82424,0x68d1f7d1f0190fb0,0x96209609609609,0xed0f105019d1f209,0x6bc062ed0f0ad1f2,0xf0b93d1fe904a810,0x616906097d1f6d1,0xfb02060190bd1fb9,0xd1f3903916982010,0xf04394d1f2a0ba8c,0x38a10390390198d1,0x19c18add1f18a18b,0x491010290ad1f48a,0x8a10101698a86691,0xfd1f121821ed1f01,0x12b10f10104b1580,0xa1798240e1f25d1f,0x211e1fb10f019106,0x1f2e1f19a1927901,0x109791791791793e,0x670f4e1f09109109,0x21d1925289195e1f,0x221d6e1f74721791,43049120962337]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 53 [0xd214530724536c06,0x4c72145341d0769,0x8214304c59721463,0x4cf98217945304c,0x145304979d821453,0x7c7214530497c82,0x821453010d721453,0x1453072b21453049,0x5a821453089d72b2,0x145305a721453049,0x4929821453084982,0x2145630498214530,0x3049597214630497,0xc821454a30498214,0x4530497214530492,0x49824530494b72b9,0x4530498b82147530,0x9cb7279453049721,0x2ddd145307245304,0x599d062145308be7,0x307edd2145307214,0x4530842d82a9d145,0xd721453042d29821,0x4520d06279453042,0x5307214530fdd721,0xa821453ba07cc214,0x146309a721456309,0x309a8214309a5972,0x145309a2c821454a,0x9a8b821475309a82,0x2145308298214530,0x4589087214538297,0x8b9d82145890621,136275]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 951) (nx := stop_x_7) (decH stop_P_8 1551 [0x7e1f712179121d19,0xae1f9e1f121d8e1f,0x391c911921279179,0x1fbe1f1094683901,0x41413954141039ce,0x61791d10f1924702,0xf17ee1fb97de1f1,0x179b90f1ffe1f1d1,0x1f1fb9161b979179,0x15b612e1f0912f1f,0xe1fbe1fd99e1f212,0x12109609621d921f,0x217b613e1f097a12,0xf1fce1f7aae1f21,0xa2120960962127a2,0xfaa03534e1fe10fa,0xaa70aa274f1f3f1,0xf6f1f5f1faa21f1f,0x179128f1f7f1fe10,0xb20d20d219f1f279,0x61b41b0cf1fbf1f1,0x1f31b20d21791609,0xb701b20353891b5e,0xf1f23520d22f1f01,0x31eb15135ef1f03d,0x25350535002fff1f,0x2f72595389102f59,0xf592717959259020,0x2f235920402f302,0x189619a091259075,0x9b59602f14119212,0x21802f6b702f2159,0x2902f19b599b5921,0x7f80f9a0973c7021,0x4c7a02f1727a9175,0xd3f80f0aa5903998,0xd59990341d995931,0xf90ff1fc98059051,0x2f0180f04c07302f,0x112f03012ff02fe0,0x412f312f0212f505,0x960fc9820707202,0x19424512f0960ff9,0x9712f612f9a4180f,0x5454a9414812fdaf,0x9470242912f414f9,0xa4640940c4241941,0x3c9847159394135,0xa5961d3059301b59,0x2f053840459471d5,0xa0002f3a82070220,0xfc12f807070402f1,0xc2030d207e12fd12,0x1a022f103a1f12f4,0xa030d3a873a19010,0xf4c222f122f030d1,0xf522f3a1a422f322,0x1a0722f1a3a0622,0xe999899402070707,0x8122f512f0702f60,0x922f2035089822f,0x22fb22fa22f80702,0x2f2035870202040c,0x2f3902ac987020d2,0x22f8039222f84080,0x2f31320032ff22fe,0x2f31321351313713,0x2f32353019322f61,0x2332f03732381d23,0x381d23432f253535,0x502f21632f532f31,0x2ff02f31d3d9902f,0x81d422fc12f61d71,0x2fa22fd92732fd93,0x3932f25832f81de2,0x32fc32f2b32fa32f,0x97a2850f525e32fd,0xf71d812f012f41d5,0x2f7a2599b522fd12,0x5f32f2850ff22fb2,0x8a1513137042f313,0xf23530190622f431,0x42f0105353535142,0x58705342f2387012,0xf258905353014b13,0x589e12f212f59442,0x589032f29c22f192,0x19219542f25c32f2,0x50293017642f2892,0x2f25032305923029,0x842f101791220f74,0x2f7b42f0a42f942f,0x722f451d6a210120,0xe42fd42f0c42f190,0x2ff42f220f6a2019,0xd32f2432f535305,0x52f20742f27152f2,0x20358701352f0102,0x72020201021c9870,0x7190aa2035874719,0xe32f384c78975930,0x252f720503f32f52,0x589728930d452f20,0x1925289025840402,0x919252899a552f89,0x2f25892528919258,0x825289752fe80f65,0x52891940c852f425,0x3c01907025894242,0x5289a52f952f0190,0xb652f870990c0992,0x2f952f852f8b999a,0x908c52f0b99989b5,0x395a5820403c020b,0x395a7b752f8d52f0,0x3901903919a52f04,0x19025894e52f2720,0xa19252f52f890190,0xfc21f09162f062f9,0x2f362fc21f897262,0x97662f562f670f46,0xf141216109128978,0x19b599b592119762,0xa8c90a19212862f,0xf962f09468390839,0xc62f4b62f5a39a62,0x470241d62f439541,0x991e62f320f19247,0xf7997010b9f62f10,0xf99b9172f072f320,0x572f0472f372f272,0x72f0772f672fb999,0x5b062f3997070b98,0x2135d91d9972f3d9,0x2f349072f962f313,0x52b72f0323420fa7,0xf420fd92c72f5353,0x2f2d921d72fd9162,0x2172fa62fd92d986,0xf72f35e72f420fd9,0x97a525182f2082f,0xf7a27a27b67a262f,0x99b5927a2272fb62,0x3138b362f34929b5,0x4318a1351319282f,0x23472f372f49c62f,92375474595248175,0xd462f30582f23019,0x353572f04014b340,0xa1791562f520f6a0,0x6a16a21782f682f6,0x2f672f6ad62f46a2,0xf520f2982f882f77,0x2c72f5353b82fa82,0x1c82f0102020182f,0x2f090203505930fc,0x4021c90d00f6066,0x2f60e9998202872f,0xac907be82f80b0d8,0x19c98190f82f3902,0x460d50d190190190,0x392fc90b90f292f8,0xdb90f19592f492f0,0xc90a0d90dc980d70,0x292f04d0dc0d0b0d,0x92f5cd92f0abe82f,0x91a2f0a2f0f92fe,0x4a2f03a2f2a2f090,0xc81c7a2f6a2f5a2f,0x8a2f1c01c01c01c5,0x2f85c9a2f1c292f0,0xda2fca2f80ba2faa,0xc00b2ffa2f5cea2f,0xb2f05c02b2f1b2f5,0xf9a6b2f5b2f4b2f3,0xf1c091c1f1c5c891,0xae82f1cabb52f822,0xb2f5c098b2f7b2f9,0xb2fcb2fbb2fab2f9,0xf0c2ffb2f09eb2fd,0xf4c2f3c2f2c2f1c2,0xab7c2f6c2f8505c2,0xac2f9c2f08c2f6e9,0x94a0a0fd92f8191f,82364616945422]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 62 [0x802d8214530871d8,0x21db453088214530,0x80a82145308e9d8,0xd82145300a721453,0x1453088214530810,0x82145308d9d82c9d,0x45305c721453085c,0x6308869214538721,0x8ab8214630872145,0x8214308597214530,0x3089c82145e2d308,0xc821454a30882145,0x52d5308821453082,0xa982b91453088214,0x1453084b82145308,0x4530882147530882,0x9821453088b8ac21,0x794530882145308e,0xf9804d2145308821,0x145308cb82145308,0x1456308214501c62,0xab8692146307692,0x9214305976921453,0x9c8692145e2d3086,0x1454a30869214530,0x530821422d306692,0xb91453086921452d,0xb869214530a98692,0x1475308692145304,0x769214530e98692,0x621da5306214da53,0x17945308215300ed,0x769214530cb8692,0x621a45306211a453,0x1ed30298245309be,0x21c3d45302982145,0xa5307214aa530298,0x2abe14530298214a,0x530721c0d4530298,2212052]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 951) (nx := stop_x_7) (decH stop_P_8 1980 [0xc2f6e90d90f4a099,0x2a392f190190990c,0x4ae9f92fe92fd90f,0x493993ec2fdc2f1,0xe94ae9392ffc2f49,0x90ab1d2f0d2f864a,0xa2f8db1f06c0e99,0x102d2f6017901a0f,0x639492f4d2f3d2f0,0xc2f69bc2f6091a2f,0x29b9166c2d2f60d,0xf6492f5d2f29196,0x997d2f6e96d2f666,0x81060198d2fb94a6,0xe904a0abad2f9d2f,0x906097d1f0b9bd2f,0x60cd2fb906ec2f6,0x990e999e96c0196,0xf6cf82f592f19019,0x9061017913a2f2a2,0xfced2fdd2fcd2fb,0xf0e2f592ffd2ffc,0x2f3e2f2e2f1e2f7a,0xcbc1216e2f5e2f4e,0x1f16c1912171b916,0x2ffc6cfcb9922fbd,0xe2f8e2f7e2f16cf8,0xce2f8be2fb9ae2f9,0xee2fe904a0abde2f,0xf1f2f0f2f0fe2f60,0x3990f80f4a2f8122,0x2f072f2f0dd2f590,0x995a2f720f4f2f3f,0xb909907022f2f0b9,0xb6f2f5f2f870b999,0x896a2f952f8b999a,0x90680b97f2f0b999,0xa2f91d08f2f60e99,0xf070ed2f59039907,0xc01b7af2f9f2f7f2,0x7159b971399791d0,0x1b590399091d1972,0x59bf2f391d0c52f7,0xdf2f599903cf2f99,0x20f8a2f8ef2f7590,0xd2f5d2f0fc2fc909,0x9920f003fff2f19f,0xf303fc9203f103f1,0x3f019503fc90403,0xa2fbb2a70d4703f6,0x903f803fe97b2fd,0x323121e94aa03fe9,0x103fd94ae9019049,0x996bbb03fe98670d,0x4a64ac03f0e90990,0x994ae94ae94ab9e9,0x7c80d50de03fd03f,0xf03fe98b2fea2fbb,0x3d2f213f113f013f,0xb931d3f2f10e2f61,0xd9e9bbd9bf2f9f2f,0x9a22fd962c1f313f,0xfbb80d50d203fd9b,0xfe9513fb9e94a413,0x13f813fb9713f613,0x13fc13fb13fa13f9,0x679023ff13fe13fd,0x23f0b9bb60190790,0xe9609fa2f63990d1,0xb94a690d303f29b9,0xa0d60d4abb4a223f,0x2f9b2f0b2f211f7b,0x2f1e2f626d2f614d,0x9941d4f2f7e2f12e,0x1f211f7acf2faf2f,0x3f7a99b22f7a63c,0x23fb9211fa0d60d4,0xf30623f523f423f3,81321636909353650,0xf99099e90996e999,0xf019923f0823f723,0x39b0da23f0b90a20,0xe999bb2f1b2fa20f,0x499b9b0d503f49b9,0xe94acb2f2b2fb20f,0x1904935318a1e94a,0x944906c2fe9019c9,0x990b23f6e90b20f4,0x23f9904a04ae9990,0xe23f6e98ca0d23fc,93184246341644160,0x2f3f23f04a04ae98,0x910b9101508960eb,0xd0b90b90b90b90b,0xfb9996093b2f639c,0x33f033f608e2f3e2,0x96099c22f29233f1,0x3f6996c0d603f291,0x433fb94a333f9981,0x733f0633f533f990,0x99833fd20f996019,0xd20f39d0d933f0b9,0x4e2fb999fb2f4b2f,0xb999d0d703f6b991,0x6b33f06a33f0913f,0xd33f0b9c33fe904a,0x60b91690609e33f,0x17910c2f5b2f00d4,0x2f28d2f16a621910,0x1906adf2f251d15e,0x190d2f043f0f33f,0x243f143f00d6a46a,0xa13fd03f99e999e9,0x990323f223fb13f,0xb916906090b90606,0x3f0e90c23f6343f8,0x543f8b9064a09944,0xf1c2f8000d0e999,0x3fc13f80121c90d0,0xf061961061960642,0xdb9643fe964a69d2,0x916916096b2f6400,0x94290299e2f6e2fb,0x3fd23fd13fe03f62,0x3508902c2f30b9f2,0x2070202070ae2f20,0x743f08ce2f019070,0x999523fe13f0ab06,0x9893c2f80843f60e,0x9a43f8ab943f8b99,0xfc43fb94ab43f99b,0xf60e9998e43f0d43,0x20350894c2f80f43,0x902623ff13f0be2f,0x20f5f2f019070991,0x995c2ff20f0b999f,0x9a0b999b9ef2f0b9,0x9b0f09153f053f19,0x553f453f353f253f,0xf753f09653f9b0f4,0x9a53f4953f094853,0x30fb53f498103f4,0x94490f90c9053f49,0x3f49d91d53fc53f4,0xa492bf9492b29e5,0xff53fda2bd91492b,0x4932492121491063,0x203fd92a2492163f,0x2b153fd9263f030f,0x463f0a49363ff949,0x9a9d9149663f563f,0xf963ff9863f763fd,0xf290ac63fb63fa63,0x3f2d92e63fd91d63,0x173f073fd9f90af6,0x90a829d97c0a2d92,0x9190f9273f0f9d92,0x96296303f297929f,0x92b1292b29092932,0x473f29f9129373ff,0x3f7a2bd92b2939f9,0x253f7a130f403f57,0x73f7a129c9673ff9,0xf7af9c9873f27a27,0xa7bc927a2a73f973,0x3f4930890590da07,0x495010da10da2935,0x20201012b1010da,0xff94f900a8490207,0x3f49f9190c73fb73,0x3493894989503fd7,0x4912b149da453f49,0x44939f9e73f49f91,0x934938b498b8c949,0xbac9f90c929553f4,0x4914912b1c90c949,0x5083f493f73f498a,0x183fa9230f194549,0x3f483f4383f283f1,0x3089060f90683f58,0x50101f90f9653f0,0x91010f910f910f95,0x290a603f2902070f,0x9da0929692962968,0x2912b783fda963f2,0xf9883f29f9da283f,0xb83fa83ff9983f29,0x22919292c83f2940,0x8f9d83f0f96b2939,0x83f0f9da0bf9e83f,0x3f093f6b596bf9f,0x53f6b09609896b67,0x9da16b1a63ff9da7,0x39f9193f6bf916bf,0x2b00a8293f01906b,0xf919020f9393f490,0x12909030606493f0,0x3f290295069383f0,0xb0f6a46a02070259,0x49853f4793f693fb,0x3fb63ff53fc949c9,0x794141673f373fc6,0x3f4893f290f90794,0x3f24212141294099,0x94242c93fb93f4a9,0xd93f49292b290a82,0x2968294e93f294f9,0xf29063f092969296,0x9483f291a41f4d63,0x92f93f290f9ea296,0x330f194f90a3f295,0xf9773fe63f151a91,0x4593f883f1f94171,0xf19f941a3ff93f1,0x791793a3f2a3f133,0x93f45a3f4a3f7941,0x60961927a3f6a3ff,0xf4f73f2096096209,0xb00a8a3f0802db0,0x63f953f030890590,0x3f03da049c9873ff,0xa93f9a3f29050558,0xa3f02026a3f1a3f0,0x3f0f9da430f0207a,0xdaf9a53f0430fba,0xf97a3f0f9da683f,0x73f3530f1902ca3f,0x1d71357973fda590,0x15927da037e73f3a,0x590b93f193f983f7,0x30f19ca3f0472047,0x473fa1d173f163f5,0x83fda3fa1d7a73f,0x93ffa3fea3f7a1d4,0x1989ca3f470a3f4c,0x2a5a630fe9425289,0xba04935a310b3f4,0xc9392a0630f4494,0x94669640c92ac939,0x293913943940b3f6,0xf8390a8429419390,0xb3f392a2b3f391b3,0xdd82f4390ba39c93,0x3f394394391791b1,0x1d46a4019019044b,0x92ac92a6b3f5b3fb,0xb3f9b3f8b3f7b3fc,0x21b1d040390bb3fa,0x6a39d22fcd1f1fb1,0xb1d9a10916a4d82f,0x3f139417139cb3f1,0x830f0394eb3f14db,0x95a390390704395a,0x4b3f39035a059303,0x7b00afb3f0804040,0x3902ac91c3f0c3f0,0xa59035a059302c3f,0x65930d52f73c027a,0x30597897639a7093,0x13574c3f5a593c3f,0x5c3f39159275a037,17213715856]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 57 [0x6302982145339297,0x2982146302972145,0x43059297214530ab,0x982145e2d3029821,0x4a302982145309c2,0x21452d5302982145,0xa92982b914530298,0x145304b298214530,0xe929821475302982,0x1794530298214530,0x3ed7214530cb2982,0x21453021d7214530,0x6303972145630398,0x9721453039ab8214,0xe2d3039821430395,0x8214530399c82145,0x392c821454a3039,0x1452d53039821453,0x9a982b9145303982,0x4530394b82145303,0x398214753039821,0x4530398b8ac21453,0x39821453039e9821,0x1453039821794530,0x821453039f9804d2,0x5306b721453039cb,0x306a721409506214,0x1972a21453072145,0x9721756307214530,0x179456308215630e,0xd63072145630f982,0x62146306b721450,0x72146306a7214096,0x146301972a214630,0x1630a962b9163062,0x2176306214763072]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 951) (nx := stop_x_7) (decH stop_P_8 1932 [0xc90a4194003f1940,0x6c3f80a8080a80a8,0x909c3f8c3fc97c3f,0xf4cc3fbc3f0ac3fc,0xec3f2a63bb70ddc3,0xf12aba2a4690fc3f,0x904932317b3f21b3,0xa6c3f70dd9ba2a01,0x90c92a7c0d3f2a80,0xaba2aba1d3f02a03,0xd3f5aba0a2aba392,0xa7cbb80d50d3d3f2,0xa6d3f0a5d3f4d3f2,0xb3f3922b3f3910a2,0x961d0acb3f19b3f8,0x92a7cd93c3f0c3f3,0x22fd9394c1f7d3fd,0xc7c3f80d50dd939e,0xa9d3f392aba8d3f7,0xd3fbd3f39ad3f0a2,0xd3f390aed3fdd3fc,0x791e3f390a0e3ff,0x3f392a63690d3979,0xa80a019029391ab,0x2990d2e3f0397c2a,0xdba3e3f392a8c3f,0xb3f391c97b4aa0d6,0xc3f1c3f3971dc91b,0x95c1f7bba7cba7a4,0xd60d7a39f22f7a3,0x9c94e3f397b9c3fa,0xa10593039c95e3f3,0x92a5a01202a5a2a5,0x396e3f105a2a05a3,0x999b0d3943907e3f,0xa019049392a8938,0x49b0d8e3f03900a8,0x9930fe945a39ac3f,0x4935318a1ba2a2bc,0xa0930f449c92ac90,0x90c92ac9390c9392,0x9101506305a9e3fc,0x3903903901039103,0x395a6696c0d0390,0xf29be3fae3f39439,0xf29c0d1939039032,0xbd3f395a8390abc3,0x90de3f39bace3f5a,0xd394590fe3fee3f3,0x906b395a609699d0,0xf3f8390f3f039193,0xd2f3f0395a7b391,0xcd3f395acc3f6bd,0x3916906302043f3f,0x84f3f0190db3f390,0x4395f3f2a0ba00a,0x9160900d40396f3f,0x24142e93f7f3f417,0x46a4019019045c3f,0xc92a9f3f8f3fa30f,0xed3fdd3f2d3fc92a,0x403903904e3f3e3f,0x9166964993f39439,0xa80a01902939416,0x439af3f2a39ba39,0xffd3f393d3f84294,0xf2035059303949e3,0x3f080204ba3f0eb3,0x5e3f0e3f07b00abf,0xaa3f0cf3f3902ac9,0x30f03940395ab30f,0x395a39dc3f0395ab,0x121701a161091190,0x90df3f181a0119ac,0x591a7133a7670971,0x380b7593194c7271,0x3a03ff3f3a59ef3f,0x4f7590104f004f7,0x1d9304f49d963492,0xe94932312149cad9,0x30f404f4986c3f49,0x504f04903a03a29c,0x49ca29704f604f49,0x4f3aca49ca49ca1a,0x4fd9c30fd9904f80,0xd91ad91291ad91a0,0xc30f7c3fd9bbef3f,0x49c04f1a49cab04f,94558343054479439,0x4f314f214f114f1a,0x4f714f614f514f41,0xb82919291a79081,0x96329914f01ad929,0x1aca8c3f296291a4,0xad0f7acad9caa14f,0xf3f7a3a7a1291a7a,0xf1aad0f9c3f7a4af,0xe14fd14fc14fb14,0x93a0249103a10359,0xf493a03a4903a294,0x1a00b84919491f14,0x3224f124f49024f0,0xac3f4999491a4989,0xa10ca10ca8b3493a,0xf491949e94935318,0x4f294980b8494324,0x9ca0ca493a03a042,0x4980524f294984a4,0x10360ca0ca490490,0x1a01a01a101a105,0x91a3a6692901a01a,0xf293a1929004f592,0xa8290bbc3f296624,0xaca724f3a114f293,0x3aa24f0924f824f1,0xc24f83a6b3ab24f0,0x96bd24f01a3a0b3a,0xcc3f6b996b1a3a60,0x902e24f0214f1a3a,0xaf24f490ca00b801,0x290701a169103601,0x16a26a17916096a0,0xd6a104f26a1020,0xfd30f4134f034f6a,0xf3a493a49334f234,0xfa14f414f314f804,0xf2902902903a0b14,0x1a1691069534f434,0xf049f61f029543f8,0x3f81a029ca03a634,0x1c901806a0493a34,0x1a029c14f514f802,0x4f2919291291aac0,0x34f4929ca290b873,0x1a1691669296a1a8,0x9429629592df3f29,0x751f614f29904f82,0xaa02aa053035901a,0x934f0aa070207aa2,0x714f00b00ba34f08,0x4f2903a0493ad14f,0x43f01a3a80434fb3,0x4f3a1ac34f80b84e,0xf0f34fe34f1acad3,0x44f290493a8943,0xe14f814f021b0538,0x30d3a4c020534f3a,0xf01a3ae30f144f0,0xfdc3f204f01a3ae3,0x90096960101ae30,0x8c7018c1a99c669,0x9c244f8404a03f07,0x98cb6906901691a9,0x90344f18c9ca99ca,0x2f10919aa90444f6,0xb53fb03fa72fcc23,0x40fa99a404f0d3f,0x9544f1cc9a040fa9,0x844f744f644fcc10,0x47526709944f7197,0x69027255930a44f7,0x8b44f25a95230592,0xc44f504f40169169,0xa9094680a6906919,0xf0f41e0d4a949f0f,0xfa03f69124742699,0x44fe44f196919d44,0xdb7691db1a9eadcf,0x1691eaa9dc17054f,0x3fc03fb72fdb332f,0x4f604f1d3fd53fc5,0x91dba9eaa9eadc70,0xf15b254f154fdb16,0xfc72f2432f179344,0x1804f2d3ff53fd03,0xf1515b15b544f15b,0x7917917921514b44,0x2ea3b454f354f212,0xf23bea444f3bc1d1,0x9904f3d3f063fe03,0x6912c1d644f3b096,0xaa02ea3bea3b23b4,0x44f323554f493530,0x13235b654f3240f7,0x52154f03731754f3,0x4f21325353513513,0x4f313854f4932335,0x231321351313495,0x323d1d844f35301b,0x2454f535352254f0,0x9669a9d91d91d923,0x9cb69cb69cb6909d,0xa97aa91d9a969cb6,0x54fd92a54fd92d91,0x54fd54f6e0fc54fb,0xf064f69169f54f1e,0x96691264f6e0f164,0x18c1d96690969096,0x69364f498c632f69,0x6d3f69464f49213f,0x1d914969cb564f49,0x13f498c49732f169,0x9cb69cb69a97d3f3,0xfa99ca969cb69cb6,0x4f1864f764f8c664,0xcb64fa64f6916996,0x64f09d64fa9c64f8,0xfe72fcc832f1091e,0xbb04f8d3f263f413,0x9f64fa9040fa915,0x274f174f09cc074f,0x9574f1474f374fcc,0x874f774f674fcc10,0x4fd93d9974f632f3,0x6309309363b74fa7,0x4fd74f31e1dc74f2,0x4f184f084ff74fe7,0x3f932f2a95935928,0xa9c04f9d3f363f51,0x84fa921569593592,0xa690a584f484f23,0x72fe0da32f1691a9,0xfd04f463f0a613ff,0xf69d9784f684fe04,0x90a69a9d9884f6d3,0x9669096960a690a6,0xdf1da99f0fa91096,0x4f1b84fa84fe0df1,0x1e84f69169d84fc8,0x4f2691269e1df84f,0xf194fe0d0a094fe8,0xf691e0d084f69294,0x94fd969d9394f213,0xeaa9f1d69dc594f4,0xdbd74f6912694fdb,0x64fa9dc1894f794f,0xf082fdbb32f16916,0xfad3f663f563f713,0x64fa9dc69014ff04,0xdbf1d384fa9eadcf,0x94fb94f1a94f994f,0x4fd94f694fdb169c,0x4fd54f640f540fe9,0xf963f813fc32f276,0x2374f540f114fbd3,0x994fa84f640ff94f,0x61f1a4f2e1d0a4f2,0xf913f2864fe54f12,0xf261f214fcd3fa63,0x94fb84f1484f2474,0xf2122a4f1d915b2a,0x1314fdd3fb63fa13,0x15b21215b3a4f109,0x5a4f4a4f964ff54f,0x63fb13f182f2d32f,0xf574f5b414fed3fc,0x1584f2151e1d16a4,0xc94fb94fd84fc84f,0x9a4f8a4f7a4f2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 50 [0x1630e962146308b7,0x630f972179463072,0x307214530bbe7214,0x1a3d45307cbe2145,0x730597217530ab72,0x59721430598b7214,0x143059f972179430,0x45307214530dbe72,0xd720c1453074ed21,0x145308c721453047,0x304b8214530ebe72,0xc21454a30821454a,0xa30821454a30e98a,0x454a30f982179454,0x53072145306ed721,0x21fbe4530721430d,0xe92c82145304b2c8,0x17945302c8214530,0x1ce72140ce53072,0x721752d530721453,0x490d3062145302ce,0x5ed729914530721,0x62145301ad721453,0xe21453072145b3d0,0xd3d720b1453073c,0x721414d30621453,0xf1d45307f5d21453,0x753082175304b721,0x72147530ca8213b4,0x1c947507214530ca,9069416546]
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 951) (nx := stop_x_7) (decH stop_P_8 1309 [0x625b1609aa4f1d91,0x1514f0ac13f21609,0xc1d5bba4f21210a2,0xfd13f2a64f064f3b,0x4fc1d614ffd3fd63,0xf2694fe84f3b267,0x31d32b64f164f324,0x93ea4fda4fd9ca4f,0x3ff63fe13fe32f2d,0x4f774f240f714f0e,0x311b4f31350b4ffa,0xb4f2d94f094fd74f,0x3f0df0d8a4f3b4f2,0x6b4fd93d95b4f61d,0x4f8b4f313d1d7b4f,0xdf0dab4f9b4f2108,0xf13f2c64f264f3d1,0xa35874fd1d814f0a,0x96f0d9a4f2e94f0,0x798bb4f794792796,0xcb4f079827982790,0x7927909468279194,0x2db4f79197960962,0x914f2e3f273f123f,0x7909609620960979,0x21609617915b1792,0xa14f3e3f373f223f,0x9615b12109609621,0xf323f2eb4f17a160,0xf1091b14f4e3f673,0x9609621217b16fb4,0x6090c4f17a121210,0xc9423f2126096121,0x525210960962c14f,0x7a1c4f41d592411f,0x32f27a593c4f2c4f,0x14f5e3f873f523ff,0x1d25c4f4c4f411fd,0x7a7c4f71d59501d0,0x96599c4f8c4f7a59,0x2501d26590959095,0x4fc9623f2599b595,0x58901d29bc9592e1,0x25ac4f8404923f02,0x4f024f4258252890,0xc4f25892528919bc,0xfec4f19dc4f923fc,0xfb73fa23f0d4ffc4,0x9224f124f8e3fc73,0x2491a9840f12528,0x8ba19050705a7012,0x324f6c2f010490a9,0x4f0105a0baa9840f,0xa1218b2d4f11911d,0xbc1f7918b5121718,0xc9b23f382f8a142f,0x3d4f1791a98b424f,0x5d4f71978ac94d4f,0x55930518a156709,0x59015a9305930159,0x7d4f3136d4f49357,0x102908d4f48a1512,0x908a1351698a3530,0x1499d4fc23fc9102,0x179c9213438b8669,0xd4f498a18a1541c9,0x918a1ea1ea8b38aa,0xfd23f8a1ea11d4f2,0x1218a1ea166919e3,0xa1ea13b695923d4f,0x3bd4f493030aa018,0x354d4f238bcd4f35,0x4935318a35135357,0x5318a151353dd4f,0x40f43535c92303c9,0x7099701202491a99,0x4010490a981904a,0x9904aa94aa9940f,0xd4f119140ded4f01,0xf582f4b342ffd1ff,0x1a92140d524f4e23,0x40e4f14b41714b79,0x590559304b41e4f1,0x36593052e4f71971,0x15a95a9305976309,0xe4f017575901714b,0xb15300e4f1230213,0x1ed4f29179010104,0x30a0490694b41669,0xb84f23f014b1ea0a,0xf3051e4f2304b413,0x93014b035340d4e4,0x9a109105e4f11915,0x1912130592189161,0x210182161096e4f1,0x1a40f0121a40f218,0x258921212121a40f,0x257e4f8404033f0,0x83f333f258925289,0x8925289724fce3f7,0x4f033f8e4f542f25,0xce4fbe4fae4f199e,0xde3fb83fa83f433f,0x9ade4f89924f824f,0x4f4194250a4f2589,0x89a24f42582589ee,0x8404733f02589252,0x90f3fd83f025fe4f,0xe83f833f25892528,0x25825289c24f1f3f,0x258925289190f4f4,0x2f4f191f4f733f59,0xf83f933f19593f4f,0x1a4f2589d24f2f3f,0x21291e0f10609625,0x6094f4f0404b33f0,0x4f3f293f02290290,0xf06d4f282096096,0x3f2a960965f4f21e,0xa9f24f5f3f393fc3,0x86f4f2a920960962,0x7f4fd33f42fa1fc9,0x946094209609619,0xf060902424254142,0x19b33f020b1fb61,0xe33f0642f2198f4f,0x960960960966f3f,0x5019f4f20900962,0x2b61f08d4f2b61f1,0xf26f4f12b40f5f4f,0xf4f1790b40f24af4,0xf4fb40f0742f210b,0x2f6a16a12790121c,0xdf4f1c40f1f33fc4,0x1fb6a794a4f1c40f,0xfbf4f126a1ef4ff9,0xfb12426a2005fff4,0x105f2b42f12016a1,0x882fd42f1016a124,0xfb205f18034f043f,0xb10103910395a4f1,0x207039701391791f,0x1391791820190190,0x34f0d2f982fe42f0,0x1039eb4f2a4f1fb1,0xfdf4f10390139790,0x5f09305f1e1f205,0xf143fa82f2cf42f4,0x6a4f1234f8f3f693,0xfd0f09505f12c15b,0xc09705f605fcf4f1,0x5f805f2cd40f092,0x2c052f9a10917919,0x9f3f793f243fb82f,0x909fb4f3a4f1334f,0x2c09791791792c17,0x5f2ca05f9a091091,176]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 40 [0x53061d82175308b7,0x721453061d72147,0x179475308ac21753,0x7d72147530f982,0xb821467d30621453,0x24d8b8214534ce08,0x21453024d7214530,0x5307212ad45308b8,0x21530e98b7212ad4,0x57d7217945308b8,0x8214c2d30621453,0x5303a8232d179453,0x72145303a721794,0x2d9145062d917945,0x1b8217945303ad8,0x2145301b72179453,0x9453072794530f97,0x62145307ed704d27,0x1476d30621450f9d,0x300ad62186d53062,0x82145345d0f98215,0x530ea7214530eaf9,0x821458ed30f98214,0xd530721440d530f9,0x724530cbf9721440,8930920045]
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 951) (nx := stop_x_7) (decH stop_P_8 1029 [0xd05f121fd0fc05f1,0x6ab42f4182010182,0x4f021212111de05f,0xd505f131152f21ef,0x2f05f12127a4f111,0x2179111d015f7197,0x11d0272179011d27,0x4f1c982727901272,0x5ff40f2115f010ff,0xf315f215f2142160,0x6a51d0aa0aa01415,0x34fa93f2252f515f,0x15fa05f805f050f4,0x4f2354f5353715f6,0x27f05f207917918a,0xf6a424242021815f,0x242421791150f915,0x150f534f401b01b0,0x454f5353b05f905f,0x60962420209a4f2,0x190419021292e0f1,0x960960402290298,0x15f22e0f09d4f282,0x34f4443f2a960961,0x5f2a920960962a96,0x9010181018bc0121,72480632732127249,0x70b970161791bc41,0x401617981904190,75312994474848700,0xa15f60c05f1b979,0x6090212d05f1593,0x5f71972179059301,0x30597630972302b1,0x7d05f27901715312,0x9a15f4415f24272,0x21609101c98123b4,0x90203505930428,0x902590d00f06c15f,0xe0f106096020201c,0xac01901901021293,0x9d2f022902906090,0xd4f282096096734f,0x3f2a9609623e0f0a,0xa9834faf3fd93f64,0xaa032a920960962,0xfd15f0250f070aa7,0x49da01c4fca4f250,0xc0aa20e15f290350,0x5f20350593020703,0x75f1f030207190f1,0xfda4f3c025f08070,0x25f390125f5a02c4,0x101325f5a103c702,0x207039401425f39,0xaa5ad91f82019019,0xf1faa398c1f04b1f,0x3c934fce2f070706,0x3c4f5a39ea4f554f,0x390515f395a0bd4f,0xd15f77f1f5903ec0,0x4f305930f52f025f,0x5f7ec74c4fec59fa,0x59625f7097ec0352,0xf725f7897590615f,0xc1f5b1fe91fecf00,0x43f9a78978f1f099,0x54fa34fbf3f8a3f7,0xf9a5c4fec090b4f6,0x15f092c4e4feccd4,0x9a8978979ac15f7,0x25f4935825f230aa,0x1053350f525f3531,0x359aa035314b1535,0x5fe15f599f1f2595,0x4f2302d625f59222,0x9259815f2717912b,0x2d2102d925f11915,0xf3f9a3f843f21210,0x2123b4f102db34fc,0x3020d203582a25f7,0x50301d52f0d38759,0x5f89b25f02589459,0x894d25fc25f25272,0x9040258190419025,0xa43f2589b25f2528,0xb43f2589252c34f4,0x3f258925289d34f4,0xf58925289e34f4c4,0x80c04589f34f4d43,0x35830e25f290493a,0x197c4f5b4f01b20,0x35fb90f25f998404,0x35089135f8a25f00,0xc4f6b4f030235f20,0x99100c9a335f0c48,0x701535fb9101435f,0x9900c19041907099,0xc04070701bb901b,0x9c4f99b97b4f854f,0xb90915fb9990dd4f,0xf25f493635fa25f0,0x3c905318a151353,0x35fe25f43535c923,0xb590259242179590,0x93535389735f5901,0x91599b592429b4f5,0x44f4f43f2835f11,0x92121891619a1091,0x5f24212ab4f19b45,0x289025842635f4d2,0x4c01901907025894,0x289144f5f2f02589,37]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 318 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[132,138,21,2,291,273,311,94,182,314,285,370,38,99,106,4],[6,8,13,16,490,491,86,77,664,15,689]]
def stop_d_9 : List (List Nat) := decS stop_W 34 [0x53081d7214530bc7,0x53072145307b7214,0x21453060d72127d4,0x45304972145304c7,0x42d725ce14530721,0x72145309a7214530,0x6921453072145308,0x4530397214530297,0x1463062145630721,0x430596214530ab72,0x9c72145e2d30721,0xc721454a30721453,0x1452d53072145302,0x530a972b91453072,0x53072145304b7214,0x8b7ac21453072147,0x7214530e97214530,0xd214530721794530,0x30cb7214530f9704,8517]
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 318) (nx := stop_x_8) (decH stop_P_9 1230 [0x1f31281f303100f1,0x25100f581f481f38,0x881f21781f681f24,0x1f145353100f981f,0x1d81fc81fb81f4a8,0x1f81f203300fe81f,0xf21291f191f091f2,0x491f4391f1453300,0x690791f1691f591f,0xf0891f4234141434,0xc91fb91f4a91f991,0xa1ff91fe91fd91f,0x1f201a1f20229469,0xa1f4a1f4693a1f2a,0x6a1f402942942905,0x29a1f8a1f7a1f040,0x960490809609620,0x1f0501aa1f030096,0xfda1f0ca1fa10fba,0xf305108049069ea1,0x60961b1f0b1f0fa1,0xb1f0202f30f2681f,0x9600960963b1f22,0x5b1ff30f4b1f0096,0x127b1f500f26b1f0,0xb1f28b1f02692432,0xf20cb1fbb1fab1f9,0x4290eb1fdb1f4500,0x1ffb1f0404029429,0xf1931c1f1319790c,0xf1923c1f2c1f0891,0xf7c1f6c1f5c1f4c1,0xf21781f799c1f8c1,0x9bc1fac1f20201a1,0xfec1f10dc1fcc1f7,0x2d1f1d1f00d1ffc1,0x905d1f194d1f3d1f,0xd1f01082026d1f81,88274426454921719,0xd1f02018bd1fad1f,0xf2ed1f0108dd1f2c,0x1f2023212fd1f700,0xf202e1f1e1f2790e,0xe1f104e1f3e1f700,0x1f8e1f07e1f6e1f5,0x3989c9b90190199e,0x50f3ee1fde1fce1f,0x1fb91f0f1f3fe1f5,0xf4f1f3f1f2f1f01f,0xf7f1f6f1f4c1f5f1,0xf881f3929f1f8f1,0xfac1f2b1f2a1f255,0xf1f39c9b9af1fcd1,0xf1fdf1f550fcf1fb,0x2f102f002fff1fe,0x2f502f402f302f2,0x2f902f802f702f6,0x2fd02fc02fb02fa,0xff02f2900faf1f2e,0xf212f0c0f112f012,0x7612f512f412f312,0x2f521712f2320c0f,0x2fb12fa12f912f81,0xf12fe12f2d12f7c1,0x2222f7122f022f20,0x89522f20422f322f,0x22fd9378939c9b92,0x2f070722fe91f736,0xa22f7c1f7922f82,0x81f892c22fb22f07,0xbc1f3b1f3a1f2d99,0x2f89d22fc9b9dd1f,0x132f032fd9f22fe2,0xfd97432f332f232f,0xf832f732f632f532,0xc32fb32fa32f7932,0xf20232f50f2a00f2,0xd22f239e32f20d32,0xf50f042ff32fa00f,0x442f342f242f142f,0x842f742f642f542f,0xc42fb42fa42f942f,0x52ff42fe42fd42f,0x52f32359252f152f,0xf3e1f0cc1f404353,0x3f32fe22f012fbf1,0x2f3031359452f349,0x350350752f652f55,0x2f040852f4010535,0x52f359b52fa52f95,0x1fdb1f04a1fd52fc,0x2f112fcf1f4e1fdc,0xf035e52f59042ff2,0x62f0162f062f3f52,0x62f562f462f362f2,0xf02962f862f762f6,0xb62f059308049a62,0x2fdf1f036096c62f,0x609603142f032f21,0xf5595d62f05009,0x1fec1feb1f05a1fb,0x2f132f312fef1f5e,0xff62fe62f0b00f24,0x4313c00f172f072,0x2f232f412fff1f14,0x3131313103c00f34,0x2f01272f82104041,0x12f002f018472f37,0x60f0108442f332f5,0x1fba1f45572f323d,0xf102f6e1f1fc1f4b,0x3d60f542f432f612,0x3531772f31672f30,0x72f972f4872f1435,0x72f323c72f1b72fa,0x2f31e72f303f60fd,0xb1fca1f43f60f1f7,0xf7202f7e1f10d1f5,0x82f145353f60f642,0xc20f1282f182f740,0x2f302f020891f414,0x34c20f742f532f81,0x482f382f01414010,0x2682f1d1f018582f,0x842f632f912f402f,0xf015782f1262f018,0x82fa82f82982f882,0x18d82fc82f0139b,0x942f732fa12f502f,0x9e82f0201362f018,0x92f0f82f30510804,0x1f1a81f6096192f0,0xfb12f602f2d1f039,0x609600916a42f832,0x92f0082f1872f009,0x2392fb91f4294e92,0x6a1f424592f492f,0x2f8e1f03d1f46b1f,0xe9b42f932fc12f70,0x14341434792f692f,0x62f562f462f852f4,0xf9294294290e62fd,0xa92f992f0382f499,0xf94b92f292f582f,0xb81f6096d92fc92f,0x2f7802f0491f9f0f,0x600960962e92f0c4,0xf7972f0490809609,0x2f0501f92f0309f0,0x420a2fe91f4099b9,0x41434992a2f1a2f2,0x2f0482f4e9f94341,0x1f404294994a2f3a,0xd42f7902f9e1f04d,0x74290f62f662f499,0x76a2f5a2f0f94029,0x30510e00f7a2f020,0xfc81fe00fe908a2f,0xa02f7a1f0591fb60,0xe00fe42fa32fd12f,0x60fa72f762f952f0,0xd81f0a5a2f0182fb,0x19fb1f08a1f691f1,0xa2faa2f29a2f4c1f,0x9ed1f05d1f19219b,0x42fb32f122fb02f1,0xfa52fda2fca2f0af,0xa2f1319072f10862,0x82f19282fb72f13e,0x2fc92f0b2ffa2f03,0xa192b2f0a91a196a,0x2f0052f7c02f0181,0xb2f104b2f839823b,0x92b2f7b2f6b2f055,0x2f2728b2f7c1f70a,0x3bb2f137a9ab2f9b,0x19db2fcb2f0482f7,0x791f1e81fa900a1a,0x2f190190c1f09a1f,0x62fb52fa9152f7d0,0x2f017c72f172f109,0xf82eb2f01a1907d9,0x2f6d1f0180a01fb2,0x8252fc32f222fe0,15412993]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 34 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[0,273,386,387,388,389,390,391,392]]
def stop_d_10 : List (List Nat) := decS stop_W 1 [34886406]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 34) (nx := stop_x_9) (decH stop_P_10 38 [0x81f981f876543120,0x81fd81fc81fb81fa,0xf1191f091f0f81fe,0xf591f491f391f291,0xf991f891f791f691,0xfd91fc91fb91fa91,0xf1a1f0a1ff91fe91,60945057]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 5764872428062943914
def wit : Circuit := ⟨[⟨.and, [0,4]⟩, ⟨.and, [2,3]⟩, ⟨.or, [1,7]⟩, ⟨.and, [6,8]⟩, ⟨.not, [7]⟩, ⟨.and, [10,5]⟩, ⟨.or, [11,9]⟩, ⟨.and, [8,5]⟩, ⟨.or, [0,13]⟩, ⟨.or, [3,4]⟩, ⟨.and, [12,15]⟩, ⟨.not, [16]⟩, ⟨.and, [17,14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 41) (p2 := 45) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_129077__k13

theorem PEqualNP.Outside.V_meta_129077__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764872428062943914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764872428062943914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129077__k13.upper, PEqualNP.Outside.V_meta_129077__k13.lower⟩
