import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129679__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 17361641481138401520
def w2 : Nat := 18374966859414961920
def w3 : Nat := 18446462603027742720
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18446744069414584320
def w6 : Nat := 1085102592318504960
def w7 : Nat := 1085102596360827120
def w8 : Nat := 12297641735351828480
def w9 : Nat := 17361641477096079360
def w10 : Nat := 17361641481340517628
def w11 : Nat := 18446744073456906480
def w12 : Nat := 17294086456171626240
def w13 : Nat := 17294086455919964160
def w14 : Nat := 868082074056920076
def w15 : Nat := 1080880403494997760
def w16 : Nat := 18374686483949813760
def w17 : Nat := 4042322160
def w18 : Nat := 13889313184910721216
def w19 : Nat := 280375465148160
def w20 : Nat := 12249977906276641280
def w21 : Nat := 18442521884633399280
def w22 : Nat := 18446744069616700428
def w23 : Nat := 17294086456121293824
def w24 : Nat := 11574427654092267680
def w25 : Nat := 71776119077928960
def w26 : Nat := 18229723555195321596
def w27 : Nat := 1085086039514480640
def w28 : Nat := 723401728380766730
def w29 : Nat := 18422818335611355050
def w30 : Nat := 47851476196393130
def w31 : Nat := 57421771435671756
def w32 : Nat := 17361376567555522560
def w33 : Nat := 70932776479359228
def w34 : Nat := 3435973836
def w35 : Nat := 67555025218437360
def w36 : Nat := 6148820867675914240
def w37 : Nat := 1152640029898506240
def w38 : Nat := 18446742978492890880
def w39 : Nat := 6124988953138320640
def w40 : Nat := 5787213827046133840
def w41 : Nat := 18085043209519168250
def w42 : Nat := 18398611856975790080
def w43 : Nat := 187647121205930
def w44 : Nat := 18432388630850633676
def w45 : Nat := 67555025219223804
def w46 : Nat := 1152640029646848000
def w47 : Nat := 1085086035472220160
def w48 : Nat := 18379189048490131200
def w49 : Nat := 17361641481390063600
def w50 : Nat := 18085032170105733120
def w51 : Nat := 18378344610675883788
def w52 : Nat := 18446727516610621680
def w53 : Nat := 11574427654260697770
def w54 : Nat := 4278255360
def w55 : Nat := 12659524727630441130
def w56 : Nat := 18446650250148948650
def w57 : Nat := 17361641477298195468
def w58 : Nat := 202116108
def w59 : Nat := 2459565876494606882
def w60 : Nat := 1152657617521213440
def w61 : Nat := 868082077290777804
def w62 : Nat := 13889313185112837324
def w63 : Nat := 17365019232399323388
def w64 : Nat := 12297829382304604320
def w65 : Nat := 70369817935872250
def w66 : Nat := 11574427654227011752
def w67 : Nat := 12297829379620864170
def w68 : Nat := 1080880407521591040
def w69 : Nat := 1085102528146640640
def w70 : Nat := 17361641477111808240
def w71 : Nat := 3472328296227680304
def w72 : Nat := 14699973487531969536
def w73 : Nat := 16915778314696714944
def w74 : Nat := 18442505391958978800
def w75 : Nat := 18446744072850558156
def w76 : Nat := 264913582878960
def w77 : Nat := 18397485201154441040
def w78 : Nat := 18062524867779689130
def w79 : Nat := 18446744069666246400
def w80 : Nat := 14974415777431342284
def w81 : Nat := 18446462598749552640
def w82 : Nat := 18398892232440938240
def w83 : Nat := 1085102592520621068
def w84 : Nat := 12297829379609722880
def w85 : Nat := 17365863666171248640
def w86 : Nat := 9838263505978427528
def w87 : Nat := 4957412933946328268
def w88 : Nat := 6196671613727866880
def w89 : Nat := 57646071807790284
def w90 : Nat := 1081144286285725440
def w91 : Nat := 3377751260921868
def w92 : Nat := 281406257299440
def w93 : Nat := 1084258154755919628
def w94 : Nat := 18445899635894321148
def w95 : Nat := 1148435428713435120
def w96 : Nat := 12316969972951591662
def w97 : Nat := 4244438268
def w98 : Nat := 14757395255733783564
def w99 : Nat := 18374966855136706560
def w100 : Nat := 17216961135462248174
def w101 : Nat := 4919131752989213764
def w102 : Nat := 17678035916428738560
def w103 : Nat := 768438411859724970
def w104 : Nat := 18378908608601456640
def w105 : Nat := 18422724877122972330
def w106 : Nat := 18394107449893519172
def w107 : Nat := 18229723551152999436
def w108 : Nat := 18446744073441177600
def w109 : Nat := 723390693009653760
def w110 : Nat := 15924971278159633664
def w111 : Nat := 18428941610357145792
def w112 : Nat := 225176545447116
def w113 : Nat := 18374950366740541440
def w114 : Nat := 18014673391583296000
def w115 : Nat := 17723336826295808240
def w116 : Nat := 17361376567808163840
def w117 : Nat := 18446744073659022588
def w118 : Nat := 1152640029697179648
def w119 : Nat := 12297829379778152970
def w120 : Nat := 723401728246022658
def w121 : Nat := 14974415778239806716
def w122 : Nat := 13889313181878979596
def w123 : Nat := 15408433634571829440
def w124 : Nat := 38505773387009228
def w125 : Nat := 6172840429334713770
def w126 : Nat := 48038393173158570
def w127 : Nat := 12250071364765024000
def w128 : Nat := 12610271374108307200
def w129 : Nat := 18442520853841248000
def w130 : Nat := 12249978636421081770
def w131 : Nat := 1083695196212432650
def w132 : Nat := 18446550907555369040
def w133 : Nat := 18446463676769566970
def w134 : Nat := 71776849222369450
def w135 : Nat := 18446479095702163200
def w136 : Nat := 18379188984066604800
def w137 : Nat := 71777149870080240
def w138 : Nat := 6148909172203540560
def w139 : Nat := 11574438689463380650
def w140 : Nat := 14757395259776105724
def w141 : Nat := 922126094231669964
def w142 : Nat := 3038287259199220266
def w143 : Nat := 5497853135693827148
def w144 : Nat := 6845575888801652480
def w145 : Nat := 6872211557990727680
def w146 : Nat := 2497847057451721386
def w147 : Nat := 18229446478265057532
def w148 : Nat := 49258851080274090
def w149 : Nat := 281105609588650
def w150 : Nat := 18446463633819894000
def w151 : Nat := 6148914326164296960
def w152 : Nat := 12297817657212316160
def w153 : Nat := 1085102596562943228
def w154 : Nat := 5787213829741015280
def w155 : Nat := 5787213829943131388
def w156 : Nat := 18446726485818474240
def w157 : Nat := 17294086456134663372
def w158 : Nat := 12659530247926643450
def w159 : Nat := 11574427651565816330
def w160 : Nat := 723401731075648170
def w161 : Nat := 15046755950319947984
def w162 : Nat := 14973571339666640844
def w163 : Nat := 17654379923751630080
def w164 : Nat := 14916149568230969088
def w165 : Nat := 768614333720210090
def w166 : Nat := 17364192047467724970
def w167 : Nat := 17293822573129236480
def w168 : Nat := 12249790989299875840
def w169 : Nat := 67818908009165040
def w170 : Nat := 18376093858833694720
def w171 : Nat := 18374873400926579200
def w172 : Nat := 17294102948594384640
def w173 : Nat := 17361640450346250240
def w174 : Nat := 14757451334060670924
def w175 : Nat := 17361377598347673840
def w176 : Nat := 275951648832250
def w177 : Nat := 17361657973812822000
def w178 : Nat := 1085097073538173450
def w179 : Nat := 18442240478376099840
def w180 : Nat := 12658122850304700330
def w181 : Nat := 18084767257870336000
def w182 : Nat := 18082228416801733360
def w183 : Nat := 17365598692207165440
def w184 : Nat := 11574427655372336364
def w185 : Nat := 11574427654294383788
def w186 : Nat := 12297817657212315648
def w187 : Nat := 11577242446809702570
def w188 : Nat := 18085043209350738160
def w189 : Nat := 12297818344407040000
def w190 : Nat := 17361376567757635584
def w191 : Nat := 1085086035270107136
def w192 : Nat := 18446744069629283532
def w193 : Nat := 17294102944567852800
def w194 : Nat := 12297641732499701760
def w195 : Nat := 17506321826814554866
def w196 : Nat := 17072280789786094828
def w197 : Nat := 3617008641903833650
def w198 : Nat := 18377781652132396810
def w199 : Nat := 18216212550151634124
def w200 : Nat := 3674993371882992384
def w201 : Nat := 8102099357864587376
def w202 : Nat := 11600991167830753280
def w203 : Nat := 11529495424217972480
def w204 : Nat := 18398798773952555520
def w205 : Nat := 18434852584869445824
def w206 : Nat := 17316340571271331840
def w207 : Nat := 17678299799219466240
def w208 : Nat := 17654204001891144960
def w209 : Nat := 18082139425079339520
def w210 : Nat := 12252792698994076170
def w211 : Nat := 723578337436019370
def w212 : Nat := 17294087486712115440
def w213 : Nat := 18420003542893920160
def w214 : Nat := 11574515958619894000
def w215 : Nat := 12297791268933240832
def w216 : Nat := 5836471947981967440
def w217 : Nat := 18446500716567536298
def w218 : Nat := 18446612720724707464
def w219 : Nat := 18446686903399861248
def w220 : Nat := 12297828652328593920
def w221 : Nat := 150117696964744
def w222 : Nat := 18397292786619535440
def w223 : Nat := 5826620925090222300
def w224 : Nat := 12655308057587265440
def w225 : Nat := 71209853409623292
def w226 : Nat := 70931694147600384
def w227 : Nat := 18446463685359501564
def w228 : Nat := 1082331758844
def w229 : Nat := 18375530908880142336
def w230 : Nat := 72056494543077120
def w231 : Nat := 57702146900819916
def w232 : Nat := 18442256971050520320
def w233 : Nat := 2531904945526088226
def w234 : Nat := 12610265876550167040
def w235 : Nat := 18229710361055785212
def w236 : Nat := 70644695842880250
def w237 : Nat := 18446556061516125440
def w238 : Nat := 12295108391841366000
def w239 : Nat := 6869413300897386240
def w240 : Nat := 280427004755724
def w241 : Nat := 868349255382531852
def w242 : Nat := 12297917687000660730
def w243 : Nat := 14757170958595522764
def w244 : Nat := 17721934948970067440
def w245 : Nat := 6147507294877799760
def w246 : Nat := 13892690936171643084
def w247 : Nat := 12297922840961417130
def w248 : Nat := 17365863605790044400
def w249 : Nat := 17312101129311547456
def w250 : Nat := 18393826782370594816
def w251 : Nat := 12249977906360528640
def w252 : Nat := 12659353637523947520
def w253 : Nat := 12297829379744466952
def w254 : Nat := 17654379923885849856
def w255 : Nat := 18229723554386857164
def w256 : Nat := 6148914691152302160
def w257 : Nat := 12659337081772441600
def w258 : Nat := 18014673390324985600
def w259 : Nat := 18084767256607129600
def w260 : Nat := 12297829383820475130
def w261 : Nat := 12659530246579202730
def w262 : Nat := 768426686431232000
def w263 : Nat := 2863311530
def w264 : Nat := 4294901760
def w265 : Nat := 18446462598732840960
def w266 : Nat := 18446727516610560000
def w267 : Nat := 723401730907218080
def w268 : Nat := 361700865453609040
def w269 : Nat := 12297829382305259690
def w270 : Nat := 251662080
def w271 : Nat := 11719107999768421026
def w272 : Nat := 12731870419501494448
def w273 : Nat := 12153149036796881064
def w274 : Nat := 15982393049595305420
def w275 : Nat := 18384537154654240546
def w276 : Nat := 14902075604643794638
def w277 : Nat := 17207390840222969548
def w278 : Nat := 5832250510525092080
def w279 : Nat := 18158790778715962368
def w280 : Nat := 3458817291183992832
def w281 : Nat := 18388477864458649392
def w282 : Nat := 13902824189954408688
def w283 : Nat := 16204198715729174752
def w284 : Nat := 15914838024376868060
def w285 : Nat := 17714276644322394304
def w286 : Nat := 18419722480234004480
def w287 : Nat := 45300909867069680
def w288 : Nat := 6193857894752256240
def w289 : Nat := 6193856863960104960
def w290 : Nat := 47850746051952640
def w291 : Nat := 18446463333172183210
def w292 : Nat := 71776703193481352
def w293 : Nat := 154532923346060
def w294 : Nat := 38113539793578
def w295 : Nat := 14719114078010526788
def w296 : Nat := 12297679264776069666
def w297 : Nat := 71212069612748544
def w298 : Nat := 5790591578307055708
def w299 : Nat := 18378251135007631880
def w300 : Nat := 17364930910691827880
def w301 : Nat := 18423006352099748522
def w302 : Nat := 18443349816889307376
def w303 : Nat := 71213151944507388
def w304 : Nat := 12649672957414386312
def w305 : Nat := 1151813179974356988
def w306 : Nat := 17297464207180886028
def w307 : Nat := 14987082344710328316
def w308 : Nat := 13838646915996893196
def w309 : Nat := 18445634722311442188
def w310 : Nat := 3659157518221308
def w311 : Nat := 3642664843800828
def w312 : Nat := 18446468100585882880
def w313 : Nat := 18374961361856821760
def w314 : Nat := 71777192819753210
def w315 : Nat := 18085042135777344000
def w316 : Nat := 18084768331612160250
def w317 : Nat := 39407098044088460
def w318 : Nat := 12659529495044140800
def w319 : Nat := 5787406241581039440
def w320 : Nat := 18422801799987261600
def w321 : Nat := 17339139675023015850
def w322 : Nat := 1085102571096313610
def w323 : Nat := 6704836252929907980
def w324 : Nat := 6849787018337015040
def w325 : Nat := 17578572591318409890
def w326 : Nat := 18389228770771053090
def w327 : Nat := 18442428082547632800
def w328 : Nat := 18442516387075259120
def w329 : Nat := 6149101243141062400
def w330 : Nat := 6126114870225294596
def w331 : Nat := 18378064183671128064
def w332 : Nat := 1138302174930669516
def w333 : Nat := 17351508227355635916
def w334 : Nat := 1084522862180368332
def w335 : Nat := 18432123923426184972
def w336 : Nat := 5788339744133107796
def w337 : Nat := 264965122486524
def w338 : Nat := 57685860384829692
def w339 : Nat := 18062249259728240640
def w340 : Nat := 67835400683585520
def w341 : Nat := 18442241509168251120
def w342 : Nat := 70369474338488490
def w343 : Nat := 18445899429735890892
def w344 : Nat := 18398892576038322000
def w345 : Nat := 18422812838053214890
def w346 : Nat := 47851819793776890
def w347 : Nat := 1085366410937368320
def w348 : Nat := 6147501797319659600
def w349 : Nat := 18445896337359437052
def w350 : Nat := 868085372591804172
def w351 : Nat := 18445336677350834170
def w352 : Nat := 360293467831665920
def w353 : Nat := 18446738554676574970
def w354 : Nat := 18422537230001766400
def w355 : Nat := 18446743708637331370
def w356 : Nat := 9857404096456984780
def w357 : Nat := 93458488382720
def w358 : Nat := 14757320200119158920
def w359 : Nat := 18446726485818470400
def w360 : Nat := 18446744009285042160
def w361 : Nat := 12320347724212513530
def w362 : Nat := 16492674420480
def w363 : Nat := 18084954904991541930
def w364 : Nat := 18374967890207113200
def w365 : Nat := 18374702976624234240
def w366 : Nat := 12321754755499010730
def w367 : Nat := 17298044697780879360
def w368 : Nat := 1082006320581971716
def w369 : Nat := 280667522924356
def w370 : Nat := 17601461820663854148
def w371 : Nat := 5711777382218878788
def w372 : Nat := 11595820078744772844
def w373 : Nat := 778571665642490574
def w374 : Nat := 18377512271783528970
def w375 : Nat := 12317532931495078640
def w376 : Nat := 17341937932116357290
def w377 : Nat := 1083959766197927850
def w378 : Nat := 17721757996317431040
def w379 : Nat := 17654374426193489920
def w380 : Nat := 68962400102318320
def w381 : Nat := 17723071912712929280
def w382 : Nat := 17364456273855836410
def w383 : Nat := 18085032171453214960
def w384 : Nat := 18422817605466914560
def w385 : Nat := 6125175870115086080
def w386 : Nat := 12297829382439348392
def w387 : Nat := 18446462602977214464
def w388 : Nat := 12297829379643408898
def w389 : Nat := 11574426967032244224
def w390 : Nat := 723390690180071424
def w391 : Nat := 6149102338273505520
def w392 : Nat := 361711902172119040
def w393 : Nat := 868082078099242236
def w394 : Nat := 6149102336926023680
def w395 : Nat := 12252792698993551874
def w396 : Nat := 17294086456137809148
def w397 : Nat := 1152657617735912652
def w398 : Nat := 12659337080509235200
def w399 : Nat := 18084767256522915840
def w400 : Nat := 17361652515162073770
def w401 : Nat := 12297641735436042240
def w402 : Nat := 1152640033673379840
def w403 : Nat := 12321567108377804800
def w404 : Nat := 18085032167253606400
def w405 : Nat := 12297641736699248640
def w406 : Nat := 12659337080425021440
def w407 : Nat := 18446726485818473472
def w408 : Nat := 18446744073642507264
def w409 : Nat := 17361641477112594684
def w410 : Nat := 17361641480535198972
def w411 : Nat := 14987926782471883980
def w412 : Nat := 17361641477347741440
def w413 : Nat := 720586935663331840
def w414 : Nat := 18085043208171727530
def w415 : Nat := 1080880407269928960
def w416 : Nat := 17294086452145032960
def w417 : Nat := 1085086039261839360
def w418 : Nat := 17361376563765903360
def w419 : Nat := 18446462602776084480
def w420 : Nat := 11529402696041802410
def w421 : Nat := 18378344606598958092
def w422 : Nat := 1080880403293668096
def w423 : Nat := 12297829379788638890
def w424 : Nat := 17365019232600653052
def w425 : Nat := 868082077278194700
def w426 : Nat := 17294086451893370880
def w427 : Nat := 4026593280
def w428 : Nat := 1080880403243335680
def w429 : Nat := 18374966859163299840
def w430 : Nat := 18374966855388368640
def w431 : Nat := 57421774858276044
def w432 : Nat := 18442521884381737200
def w433 : Nat := 67555029245030640

def s0_T : Nat := 7957419012188434030
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32,64]
def s0_QM : List Nat := [1,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,3,1]]
def s0_d_1 : List (List Nat) := [[w271,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w24,w0,w4],[w28,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 16782920098433788136
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64,128]
def s1_QM : List Nat := [1,2,4,16]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1736164148113840152
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16]
def s2_QM : List Nat := [1,2,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s2_d_2 : List (List Nat) := [[w86,w100,w1],[w0,w4,w195],[w0,w272,w4],[w0,w196,w1],[w142,w4,w1],[w273,w4,w1],[w197,w0,w1],[w28,w40,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 8 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w86,w0,w4,w1],[w0,w4,w100,w1],[w59,w0,w4,w1],[w24,w0,w4,w1],[w0,w4,w1,w41],[w28,w0,w4,w1],[w71,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 8) (nx := s2_x_2) (decHints s2_P 10 [581519483136]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 7 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 7) (nx := s2_x_3) (decHints s2_P 12 [451118976617130256]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 858511778817641450
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,3,5,6,7,8,9,11],[0,2,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64,128,256,512,2048]
def s3_QM : List Nat := [1,4,16,1024,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [36832]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 2893606913523066920
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,32]
def s4_QM : List Nat := [1,2,4,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,3,2]]
def s4_d_1 : List (List Nat) := [[w86,w24],[w28,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w86,w0,w1],[w28,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [4896]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 2947650933697816808
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,6,7,11,13],[0,1,2,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,128,2048,8192]
def s6_QM : List Nat := [1,2,4,16,256,512,1024,4096,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,5,4]]
def s6_d_3 : List (List Nat) := [[w142,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w0,w18,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 5 [205120]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 1 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 1) (nx := s6_x_4) (decHints s6_P 13 [1310004461993937376]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 641772739575154920
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(71777214294589695,4,[0,1,2],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[0]],[3,5,6,7,11],[0,1,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128,2048]
def s7_QM : List Nat := [1,2,4,16,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,0,4,1,6,3,5,8,7,10,9]]
def s7_d_2 : List (List Nat) := [[w35,w142,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 1 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w142,w4,w1,w2],[w35,w24,w0,w4],[w0,w4,w1,w198],[w35,w28,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 1) (nx := s7_x_2) (decHints s7_P 2 [37]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 4 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w86,w0,w4,w1,w2],[w24,w0,w4,w1,w2],[w28,w0,w4,w1,w2],[w35,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 4) (nx := s7_x_3) (decHints s7_P 13 [2660955645683761]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 4 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 18 [262178410574517013,1118]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 12306273760625339080
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 9838377820828004480
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[7,13,14,19],[3,5,6,9,18,29])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [128,8192,16384,524288]
def s9_QM : List Nat := [8,32,64,512,262144,536870912]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 4 6 64 266305 16777215 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 776882790012029640
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,128,512,2048]
def s10_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1,3]]
def s10_d_3 : List (List Nat) := [[w31,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 4 [12816]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 38545029388103808
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[7,13,14,19],[3,5,6,9,10,17,18,27,29,30])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [128,8192,16384,524288]
def s11_QM : List Nat := [8,32,64,512,1024,131072,262144,134217728,536870912,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 4 10 1024 1074791425 1099511627775 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := [[w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2272]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 13599952493558414524
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,128]
def s12_QM : List Nat := [1,2,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,3,1]]
def s12_d_1 : List (List Nat) := [[w143,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w86,w4,w1],[w101,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 1 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [12321]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 11140386617063807642
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,128]
def s13_QM : List Nat := [1,4,32,64]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4]]
def s13_d_1 : List (List Nat) := [[w71,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w18,w1],[w0,w4,w26],[w71,w0,w4],[w71,w0,w1],[w71,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 2 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 5 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 5) (nx := s13_x_2) (decHints s13_P 5 [274960]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 10995706271387654296
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [8,16,128]
def s14_QM : List Nat := [1,2,4,32,64]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 3 5 32 1057 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,3,2,1]]
def s14_d_1 : List (List Nat) := [[w197,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w0,w4,w41],[w71,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 1 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12816]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 3309070318616456684
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(18374966859414961920,4,[2,1,0],true),(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(6148914691236517205,3,[1,3,2],false),(17361641481138401520,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[]),(2,[]),(2,[(0,0,2)]),(3,[]),(0,[(1,1,2)]),(2,[(0,1,2)]),(4,[]),(0,[]),(1,[(3,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6,7,8,10,11,13],[0,1,4,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,256,1024,2048,8192]
def s15_QM : List Nat := [1,2,16,512,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 10 10 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,1,4,8,0,7,9,10,3,11,12,13,5,6,20,34],[14,15,16,17,18,19,21,24,25,29,32,39,40,42,22,23],[26,27,28,30,31,33,35,36,37,38,41,43,44]]
def s15_d_3 : List (List Nat) := [[w4,w161,w110,w1],[w59,w110,w274,w1],[w59,w1,w199,w2],[w59,w162,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [4]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 4 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w4,w100,w13,w1,w2],[w15,w4,w100,w1,w2],[w0,w4,w161,w1,w2],[w0,w4,w110,w1,w2],[w0,w4,w110,w1],[w59,w4,w1,w195,w2],[w59,w4,w161,w1,w2],[w59,w4,w1,w275],[w59,w4,w110,w1,w2],[w59,w4,w110,w1],[w59,w4,w13,w1,w2],[w15,w59,w4,w1,w2],[w0,w4,w196,w1,w2],[w144,w0,w4,w1,w2],[w24,w0,w4,w13,w2],[w15,w24,w0,w4,w2],[w0,w4,w276,w1,w2],[w0,w4,w1,w163,w2],[w0,w4,w1,w163],[w28,w0,w4,w13,w2],[w0,w4,w277,w1,w2],[w278,w0,w4,w1,w2],[w0,w4,w13,w26,w2],[w0,w4,w1,w279,w2],[w280,w0,w4,w1,w2],[w71,w0,w4,w1,w281],[w71,w0,w4,w164,w1],[w0,w4,w164,w1,w2],[w0,w4,w164,w1],[w71,w0,w4,w13,w2],[w15,w71,w0,w4,w2],[w0,w282,w4,w1,w2],[w200,w0,w4,w13,w1],[w0,w4,w1,w199,w2],[w0,w4,w162,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 4) (nx := s15_x_3) (decHints s15_P 62 [2820528947366986769,8233286297628590619,156218766973475401,1375396025983115819,24762]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 35 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w4,w100,w1,w2],[w59,w0,w4,w1,w2],[w59,w4,w1,w2],[w24,w0,w4,w1,w2],[w28,w0,w4,w1,w2],[w20,w0,w4,w1,w2],[w0,w4,w1,w26,w2],[w71,w0,w4,w1,w2],[w200,w0,w4,w1,w2],[w0,w4,w13,w1,w2],[w15,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 35) (nx := s15_x_4) (decHints s15_P 238 [1809069868408770576,12732295387078270976,90107314897608725,13380910560521400832,196826029201047066,9090981718729665,82684386197832194,9578699451216416,11251435702975684272,144696842611990528,5997323535915241745,14065793091803357186,2432156095005773260,1382077068039238144,4520681778057786049,3657781595790692651,3553851516380111699,3834283287836857171,51]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 11 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 11) (nx := s15_x_5) (decHints s15_P 26 [3488888589986207489,3723240023272815376,59]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 3182967604875373612
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32]
def s16_QM : List Nat := [1,2,16,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_1 : List (List Nat) := [[w4,w283],[w284,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 2 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w4,w100,w1],[w59,w4,w1],[w24,w4,w1],[w40,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 2 [16]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 4 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 4) (nx := s16_x_2) (decHints s16_P 4 [12816]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 198161407307416256
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[6,7,9],[0,1,2,3,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,128,512]
def s17_QM : List Nat := [1,2,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 8191 3 13 8192 67117057 549755813887 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [53216]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 1772193494897006744
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[3,4,7,11,12],[0,1,2,5,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,128,2048,4096]
def s18_QM : List Nat := [1,2,4,32,64,256,512,1024,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [53216]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 786453085251308266
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,64,128,512,2048]
def s19_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 3237011625050123500
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s20_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 16755898088346413192
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,128,2048,8192,16384,32768]
def s21_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [736]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 621506232009623712
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s16_B s16_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [32,128,2048]
def s22_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 8191 3 13 8192 67117057 549755813887 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [2016]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 621752522614302880
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s23_B s4_B s4_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(12297641735351828480,4,[1,2,3],false),(18374966859414961920,6,[0,1,2,4],false),(225176545447116,4,[0,2,3],false),(17361641481138401520,4,[0,1,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(9838263505978427528,4,[2,3,4],false),(281470681808895,5,[0,2,1,3],false),(18446462603027742720,5,[0,1,2,3],false),(280375465148160,4,[0,1,2],false),(14757170082422194176,4,[0,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,1)]),(2,[(0,0,2),(3,4,1)]),(3,[]),(1,[]),(4,[]),(5,[]),(6,[]),(2,[(0,0,2)]),(2,[]),(7,[]),(8,[]),(2,[(2,0,2)]),(9,[]),(2,[(2,2,3)]),(10,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[5,7,11,13,14,21,27],[0,3,6,9,10,12,17,20,25,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [32,128,2048,8192,16384,2097152,134217728]
def s23_QM : List Nat := [1,8,64,512,1024,4096,131072,1048576,33554432,67108864,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 16 16 8191 7 13 8192 (ofL [4504149450301441,262176]) (ofL [1152921504606846975,2147483647]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[4,10,0,11,9,6,3,7,5,13,8,15,16,12,1,2],[18,14,17,19]]
def s23_d_4 : List (List Nat) := [[w143,w0,w32,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 1 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w143,w24,w0,w1,w2,w3],[w143,w0,w1,w2,w3],[w24,w0,w4,w32,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 1) (nx := s23_x_4) (decHints s23_P 12 [7184564881385108402,27]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 3 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w24,w0,w4,w1,w2,w3],[w28,w0,w4,w1,w2,w3],[w0,w4,w32,w1,w2],[w76,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 3) (nx := s23_x_5) (decHints s23_P 126 [5356323060077197144,8600283561973723556,2483032202306890362,1261908400707765591,2164123344171390296,10412422523162484779,3535860701064990864,12890165344167957217,13144612447409913350,36933667680]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 4 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 4) (nx := s23_x_6) (decHints s23_P 27 [6003613062032110050,12913422250134356706,255000]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 646276407923050744
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16,32,64,128,2048]
def s24_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 11158401290455390938
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
def s25_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(17361641481138401520,4,[3,0,1],true),(71777214294589695,4,[1,0,2],false)]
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
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[]),(0,[]),(2,[]),(2,[(0,0,1)]),(2,[(3,0,1)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,6,7,9,11,12,15],[0,2,5,8,10,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,64,128,512,2048,4096,32768]
def s25_QM : List Nat := [1,4,32,256,1024,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[1,3,2,6,0,4,5,7,8,9]]
def s25_d_2 : List (List Nat) := [[w201,w0,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [4]) s25_cfg (LevelN_nil true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 1 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w201,w0,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 1) (nx := s25_x_2) (decHints s25_P 1 [3]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w86,w0,w4,w1,w2],[w0,w4,w100,w1,w2],[w59,w0,w4,w1,w2],[w101,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 1) (nx := s25_x_3) (decHints s25_P 12 [36701067350576]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 4 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 4) (nx := s25_x_4) (decHints s25_P 20 [4467871139059767411,1040261601]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 780788220955060928
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (4919131752989213764,3,[2,4,3],false) := mkSlice (w := 2) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s26_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (3689292520605548544,4,[2,0,3],true) := mkSlice (w := 16) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (3472328296227680304,5,[0,3,4],false) := mkSlice (w := 4) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (12297641735351828480,4,[1,3,2],false) := mkSlice (w := 17) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s26_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,4,3],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (5787213827046133840,3,[1,4,3],false) := mkSlice (w := 4) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_12 : SliceProp true s26_R s26_T (18446462603027742720,6,[3,2,0,1],true) := mkSlice (w := 16) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_13 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_14 : SliceProp true s26_R s26_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_15 : SliceProp true s26_R s26_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_16 : SliceProp true s26_R s26_T (14757170082422194176,4,[3,2,0],true) := mkSlice (w := 18) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_17 : SliceProp true s26_R s26_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s26_B s20_B s20_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,6,[1,0,3,4],false),(4919131752989213764,3,[2,4,3],false),(14757395258967641292,7,[0,2,3,4],false),(3689292520605548544,4,[2,0,3],true),(217020518514230019,4,[0,3,4],false),(9838263505978427528,4,[2,3,4],false),(3472328296227680304,5,[0,3,4],false),(11574427654092267680,3,[1,3,4],false),(12297641735351828480,4,[1,3,2],false),(18374966859414961920,4,[0,1,2,4],false),(6148914691236517205,4,[1,2,4,3],false),(5787213827046133840,3,[1,4,3],false),(18446462603027742720,6,[3,2,0,1],true),(3689348814741910323,6,[0,3,4,2],false),(14699973487531969536,3,[0,2,4],false),(868082074056920076,4,[0,3,4],false),(14757170082422194176,4,[3,2,0],true),(12297829382473034410,5,[1,3,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_17
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(0,0,2),(3,3,1)]),(5,[]),(4,[(3,0,2)]),(3,[(0,0,2)]),(6,[]),(7,[]),(8,[(0,0,2)]),(9,[]),(10,[]),(8,[]),(11,[]),(5,[(0,1,2)]),(12,[]),(13,[(0,0,1)]),(2,[(0,0,2),(1,4,1)]),(8,[(2,0,1)]),(13,[]),(13,[(2,0,1),(3,4,2)]),(14,[]),(6,[(2,0,1),(3,3,2)]),(15,[]),(0,[(1,2,3)]),(4,[(3,1,2)]),(3,[(3,0,2)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(6,[(0,1,2)]),(16,[]),(2,[(0,2,3),(1,4,1)]),(12,[(0,0,1),(3,4,2)]),(12,[(0,0,1)]),(17,[]),(2,[(0,0,2),(3,4,3)]),(2,[(0,2,3),(0,0,2)]),(2,[(3,2,3),(0,0,2)]),(13,[(1,0,1)]),(2,[(2,0,2),(3,4,3)]),(13,[(2,0,1)]),(2,[(2,0,2),(0,2,3)]),(13,[(3,0,1)]),(0,[(0,2,3)]),(12,[(3,0,1)]),(12,[(1,0,1)]),(12,[(2,0,1)]),(2,[(2,0,2)]),(2,[(0,0,2)]),(2,[(0,0,3)]),(2,[(0,2,3)]),(2,[(3,2,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[6,7,11,13,14,15,16,18,20,22,23,25,27],[0,1,2,3,4,5,8,10,12,17,19,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,128,2048,8192,16384,32768,65536,262144,1048576,4194304,8388608,33554432,134217728]
def s26_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,131072,524288,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 54 54 262143 13 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,68719738881]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,14,4,36,17,6,9,3,13,2,21,1,15,12,10,32],[27,58,11,25,7,41,30,59,62,64,56,61,45,57,76,90],[54,55,60,63,65,69,70,22,79,80,85,86,99,50,8,67],[71,73,23,82,87,89,92,93,94,95,98,35,66,68,72,75],[77,78,84,88,91,96,28,128,48,16,74,81,97,31,100,106],[107,108,109,110,114,121,141,49,18,83,42,103,112,113,116,117],[122,123,46,5,20,29,34,38,101,102,104,105,115,118,119,126],[127,129,130,131,133,134,137,145,151,26,37,39,40,111,43,44],[120,124,125,132,135,136,140,142,148,149,150,52,19,24,33,138],[139,143,144,146,147,47,152,51,53]]
def s26_d_3 : List (List Nat) := [[w73,w13,w29,w3],[w20,w123,w1,w16],[w36,w73,w32,w2],[w36,w73,w1,w16],[w25,w0,w73,w32],[w39,w18,w102,w2],[w0,w102,w285,w2],[w165,w2,w111,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 8 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w202,w0,w18,w2,w3],[w203,w0,w18,w2,w3],[w145,w0,w18,w16,w2],[w24,w0,w2,w111,w3],[w20,w4,w1,w16,w42],[w124,w20,w1,w2,w42],[w87,w125,w1,w2,w3],[w87,w36,w20,w1,w16],[w88,w0,w18,w32,w2],[w125,w18,w1,w2,w3],[w73,w1,w2,w29,w3],[w20,w18,w13,w29,w3],[w20,w4,w1,w16,w204],[w20,w123,w1,w2,w3],[w36,w73,w1,w2,w3],[w36,w20,w18,w32,w2],[w36,w20,w18,w1,w16],[w89,w36,w20,w1,w16],[w0,w73,w13,w2,w3],[w0,w73,w32,w2,w3],[w0,w73,w1,w16,w3],[w25,w0,w73,w1,w3],[w25,w20,w0,w18,w32],[w0,w1,w2,w205,w3],[w0,w18,w32,w2,w42],[w39,w18,w1,w2,w42],[w124,w39,w1,w2,w42],[w0,w1,w2,w42,w205],[w0,w18,w13,w2,w42],[w0,w18,w206,w2,w42],[w0,w18,w166,w2,w3],[w30,w25,w0,w18,w32],[w103,w39,w18,w2,w3],[w39,w4,w1,w102,w2],[w0,w18,w32,w2,w82],[w0,w123,w13,w2,w3],[w0,w123,w1,w16,w2],[w0,w18,w207,w2,w3],[w90,w36,w0,w18,w2],[w0,w18,w102,w2,w3],[w0,w18,w102,w2],[w37,w0,w18,w16,w2],[w0,w13,w2,w111,w3],[w0,w18,w208,w2,w3],[w25,w90,w0,w18,w2],[w0,w167,w2,w111,w3],[w165,w18,w16,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 8) (nx := s26_x_3) (decHints s26_P 42 [14325865544883226048,10860064118140158130,17441153264920239627,14630800471455544706,576559695174524]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 47 = s26_d_4.length := rfl
def s26_d_5_0 : List (List Nat) := [[w0,w4,w1,w2,w286,w3],[w202,w0,w4,w1,w2,w3],[w144,w0,w18,w2,w3],[w203,w0,w4,w1,w2,w3],[w145,w0,w18,w2,w3],[w145,w0,w4,w1,w16,w2],[w24,w0,w18,w16,w2,w3],[w25,w24,w0,w18,w2,w3],[w20,w4,w1,w2,w42,w3],[w20,w4,w1,w2,w42],[w30,w20,w4,w1,w16,w3],[w87,w88,w0,w1,w2,w3],[w87,w20,w1,w2,w29,w3],[w87,w36,w20,w1,w2,w3],[w87,w20,w0,w1,w16,w3],[w25,w87,w20,w0,w1,w3],[w88,w20,w0,w4,w1,w16],[w88,w0,w18,w1,w2,w3],[w88,w0,w4,w32,w1,w2],[w88,w0,w4,w1,w16,w2],[w125,w20,w4,w1,w2,w3],[w125,w4,w1,w2,w3],[w20,w18,w1,w2,w29,w3],[w20,w4,w13,w1,w29,w3],[w20,w4,w1,w2,w204,w3],[w36,w20,w18,w1,w2,w3],[w36,w20,w4,w32,w1,w2],[w36,w20,w4,w1,w16,w2],[w36,w20,w4,w1,w16],[w0,w73,w1,w2,w3],[w20,w0,w18,w13,w2,w3],[w20,w0,w18,w32,w2,w3],[w20,w0,w18,w1,w16,w3],[w25,w20,w0,w18,w1,w3],[w0,w4,w1,w209,w2,w3],[w25,w20,w0,w4,w32,w1],[w25,w20,w0,w4,w1,w16],[w126,w20,w4,w1,w16,w3],[w89,w20,w0,w1,w16,w3],[w0,w18,w13,w2,w29,w3],[w30,w0,w4,w1,w16,w42],[w124,w30,w0,w1,w2,w42],[w0,w18,w1,w2,w42,w3],[w124,w0,w1,w2,w42,w3],[w0,w4,w32,w1,w2,w42],[w0,w4,w1,w16,w2,w42],[w39,w4,w1,w2,w42],[w0,w18,w1,w2,w42],[w124,w0,w1,w2,w42],[w0,w4,w13,w1,w2,w42],[w0,w4,w206,w1,w2,w42],[w287,w0,w4,w1,w2,w42],[w30,w39,w18,w1,w2,w3],[w30,w0,w18,w13,w2,w3],[w30,w0,w18,w32,w2,w3],[w30,w0,w18,w1,w16,w3],[w30,w25,w0,w18,w1,w3],[w0,w4,w1,w166,w2,w3],[w30,w25,w0,w4,w32,w1],[w30,w89,w0,w1,w16,w3],[w39,w0,w18,w13,w2,w3],[w103,w39,w4,w1,w2,w3],[w8,w0,w18,w13,w2,w3],[w0,w18,w1,w2,w82,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 47) (nx := s26_x_4) (decHints s26_P 220 [12732280618963042396,16315480567870129856,12948688026781921457,12761093265340195535,899711770966405297,14395085166875775173,5584762178231921496,1229220511117656591,1133856028294736670,12731871572409573630,10428526249913725374,17586539990850056975,8120666163529131568,14127717672548084955,1989568021188514755,6985129549294682475,2071856697247799579,12732165217855200712,10217543787865817520,795771526673473307,14852814445881453771,8140489232847782076,8142443803793821554,801880224572111940,461434917]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w0,w4,w32,w1,w2,w82],[w127,w0,w18,w1,w2,w3],[w0,w123,w1,w2,w3],[w36,w0,w18,w13,w2,w3],[w36,w0,w18,w32,w2],[w36,w0,w18,w1,w16,w2],[w0,w4,w1,w207,w2,w3],[w288,w0,w4,w1,w2,w3],[w36,w210,w4,w1,w2,w3],[w36,w0,w4,w1,w2,w104],[w90,w36,w0,w4,w1,w2],[w126,w36,w4,w1,w16,w2],[w89,w36,w0,w1,w16,w2],[w103,w0,w18,w2,w3],[w37,w0,w18,w2,w3],[w0,w18,w13,w16,w2,w3],[w25,w0,w18,w13,w2,w3],[w211,w0,w18,w2,w3],[w90,w0,w18,w2,w3],[w25,w0,w18,w32,w2],[w0,w1,w16,w2,w111,w3],[w0,w1,w2,w111,w3],[w0,w18,w167,w16,w2,w3],[w25,w0,w18,w1,w16,w2],[w25,w0,w18,w212,w2,w3],[w0,w4,w1,w102,w2,w3],[w0,w4,w1,w102,w2],[w37,w0,w4,w1,w16,w2],[w289,w0,w4,w1,w2,w3],[w0,w4,w1,w208,w2,w3],[w25,w90,w0,w4,w1,w2],[w89,w168,w0,w1,w2,w3],[w126,w89,w0,w1,w2,w3],[w89,w25,w0,w1,w16,w2],[w165,w4,w1,w16,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 47) (nx := s26_x_4) (decHints s26_P 214 [10904707102178181364,15513906155204827477,13220100616059686762,12733773705776922627,13027745713055445171,10027458636574997441,792727140508126162,13271840968364903694,1098294735229034720,13065546968001741418,13236677442131726832,12749723670838489568,1090642627451161135,13219106947271078139,13222502268560670731,17494878311638094053,2276910430745661217,15784837543795750770,11302679528735479230,13677907855549345546,2243053858798022880,2932722609264853233,539]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := (s26_d_5_0 ++ s26_d_5_1)
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append s26_l_5_0 s26_l_5_1)
def s26_x_5 := toC16 s26_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_n_5 : 99 = s26_d_5.length := by decide +kernel
def s26_d_6_0 : List (List Nat) := [[w0,w4,w1,w2,w213,w3],[w144,w0,w4,w1,w2,w3],[w145,w0,w4,w1,w2,w3],[w24,w0,w18,w2,w3],[w24,w0,w4,w1,w16,w2,w3],[w25,w24,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w77,w3],[w0,w128,w4,w1,w2,w3],[w30,w20,w4,w1,w2,w3],[w87,w20,w0,w1,w2,w3],[w168,w0,w4,w1,w2,w3],[w88,w20,w0,w4,w1,w2,w3],[w88,w0,w4,w1,w2,w3],[w20,w4,w1,w2,w29,w3],[w20,w8,w4,w1,w2,w3],[w36,w20,w4,w1,w2,w3],[w20,w0,w18,w1,w2,w3],[w20,w0,w4,w13,w1,w2,w3],[w35,w20,w0,w4,w1,w2,w3],[w20,w0,w4,w32,w1,w2,w3],[w20,w0,w4,w1,w16,w2,w3],[w20,w0,w4,w1,w16,w3],[w25,w20,w0,w4,w1,w2,w3],[w25,w20,w0,w4,w1,w3],[w0,w18,w1,w2,w29,w3],[w0,w4,w13,w1,w2,w29,w3],[w290,w0,w4,w1,w2,w3],[w30,w0,w4,w1,w2,w291],[w30,w0,w4,w1,w2,w42,w3],[w30,w0,w4,w1,w2,w42],[w0,w4,w1,w2,w42,w3],[w0,w4,w1,w2,w42],[w30,w39,w4,w1,w2,w3],[w30,w0,w18,w1,w2,w3],[w30,w0,w4,w13,w1,w2,w3],[w30,w0,w4,w32,w1,w2,w3],[w30,w0,w4,w1,w16,w2,w3],[w30,w0,w4,w1,w16,w3],[w30,w25,w0,w4,w1,w3],[w39,w0,w18,w1,w2,w3],[w39,w0,w4,w13,w1,w2,w3],[w35,w39,w0,w4,w1,w2,w3],[w8,w0,w18,w1,w2,w3],[w8,w0,w4,w13,w1,w2,w3],[w35,w8,w0,w4,w1,w2,w3],[w214,w0,w4,w2,w3],[w0,w4,w1,w2,w82,w3],[w127,w0,w4,w1,w2,w3],[w36,w0,w18,w1,w2,w3],[w36,w0,w4,w13,w1,w2,w3],[w35,w36,w0,w4,w1,w2,w3],[w36,w0,w4,w32,w1,w2],[w36,w0,w4,w1,w16,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_0 : LevelN true s26_T 6 s26_d_6_0 := levelStep_fast (nl := 99) (nx := s26_x_5) (decHints s26_P 1097 [225912918111170696,11097766869159649795,9830307107410281385,11064113123515628322,12876832782618438185,1234591794353742530,3325510947459570865,5815566856457741051,14391173194886198539,2334409194317429536,3473173665781298098,1382640416702702880,11066931086695154705,2675494502868724386,9857738054504231186,1987585789515641656,6469271696852551691,11640329557873361167,1261309162565441944,9930225055155925425,2306592438397025409,3530610301833065539,1098613546103936721,1230470837360219076,1262205485160088595,16384362698900189976,4704066217956291250,1950495214009239004,11651302754859727387,8193545257208651962,12953772045540390359,13817526408242273105,9448604805128376529,7544293034912969999,18224995617131233522,12791187502334954413,14047267427917824510,17382702971095364111,14050156672737743760,5488506182711725245,356113213711133457,17661657929042969772,1511619848676136212,4286024989445077965,9348581188380898587,9993910962424027553,1983636948278882737,12804034502972215736,15212912499441381648,1981786195722011325,800280713019396536,16231326127813946635,11610184918883868913,12763148705397283513,9331883599908258625,1743440069479465345,15758290468815743768,18066947171025072823,17505969707095624674,3652721327710682907,17884672710359069711,12871779352579257665,8582483567342977025,800499428516491703,1968624253789346571,68600864535852575,4599345258601508911,2260439587366068728,1386497649328173759,1347191143004074481,3680202037094728771,6129732783925439275,13052082632440235258,4752112641168332625,232915301521773947,12065628419832094752,12804296737848081015,12803928042608505271,1330562120589604695,2674637042161495832,1577841181530661349,3405639696953584414,3680073123381287508,4833511025060942123,1459503966821390900,6122461539842866995,4824800302795696725,8207208155553543157,17831210473626410837,2242831530917934946,17601179166730045882,1152940283311590227,8209106774247018497,5480769988890799931,3319910564768853524,1108713547159770687,1206961899036926]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_1 : List (List Nat) := [[w0,w18,w13,w2,w3],[w0,w18,w32,w2,w3],[w0,w18,w1,w16,w2,w3],[w25,w0,w18,w1,w2,w3],[w103,w0,w4,w1,w2,w3],[w37,w0,w4,w1,w2,w3],[w0,w4,w13,w1,w16,w2,w3],[w25,w0,w4,w13,w1,w2,w3],[w210,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w104,w3],[w35,w0,w4,w1,w16,w2,w3],[w211,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w129,w3],[w90,w0,w4,w1,w2,w3],[w25,w0,w4,w32,w1,w2],[w168,w0,w4,w1,w16,w2,w3],[w126,w0,w4,w1,w16,w2,w3],[w126,w0,w4,w1,w2,w3],[w89,w0,w1,w16,w2,w3],[w0,w4,w167,w1,w16,w2,w3],[w169,w0,w4,w1,w16,w2,w3],[w25,w0,w4,w1,w16,w2],[w25,w130,w0,w4,w1,w2,w3],[w130,w0,w4,w1,w2,w3],[w25,w0,w4,w212,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_1 : LevelN true s26_T 6 s26_d_6_1 := levelStep_fast (nl := 99) (nx := s26_x_5) (decHints s26_P 541 [18219047483082679270,7646898025355878225,5705532964417922710,16302584520970703864,16680033361598780657,3325880383524197106,8968835038770629199,3420236584077040412,8825460927848139638,10660051112946889262,1995642087327000348,5692562790938188629,15830372007108112940,13527586188947849721,11106571001741685751,9530892258696495785,12894157035221153375,12221224815943741992,16322436902533734402,4622535535046411249,5024398582536224576,3602926579746388514,9811969371902608128,2683990293145068607,144716183564237218,13415979383760618530,9419349009414885992,9300532466576066911,4051006705045217761,6855045998618253858,5375512569392136890,45867558028583936,1089354679244094735,52655409945628925,1367638832631756208,17358478576067017655,16496887843196980180,820773400335958339,3693514827363356495,12889733256739832084,3451157316905169073,8356186098685179129,2107436673917215330,15055578339256613727,2489088404606798911,17488819071940123420,3766616487783923121,2306592438462660888,800252604876665923,100355070176032]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6 : List (List Nat) := (s26_d_6_0 ++ s26_d_6_1)
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := (LevelN_append s26_l_6_0 s26_l_6_1)
def s26_x_6 := toC16 s26_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_n_6 : 78 = s26_d_6.length := by decide +kernel
def s26_d_7 : List (List Nat) := [[w24,w0,w4,w1,w2,w3],[w40,w0,w4,w1,w2,w3],[w20,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w29,w3],[w30,w0,w4,w1,w2,w3],[w39,w0,w4,w1,w2,w3],[w8,w0,w4,w1,w2,w3],[w36,w0,w4,w1,w2,w3],[w0,w18,w1,w2,w3],[w0,w4,w13,w1,w2,w3],[w35,w0,w4,w1,w2,w3],[w0,w4,w32,w1,w2,w3],[w0,w4,w1,w16,w2,w3],[w25,w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 78) (nx := s26_x_6) (decHints s26_P 811 [2450814070076104704,12844619228336235970,3544676195756940911,98522728021278816,7595719207099765099,3678371310245970698,16370025002228204355,15817171160244043269,10091323875177171999,9453937084728027306,9462996369523425771,2373735496520250243,15192078998929326867,1088566338803543378,1445638926258065843,17694138087821603777,2186843111529244000,230531455777450972,3760842007277154785,834737855503500084,14425929123077665418,1144469370085318430,16418861467376508871,5887785544189153489,17660234772541594655,5483996406436539264,4123641651097835791,3662326104530827833,16362436981687596083,1422807344653651281,1304382913631241310,4692400144469004304,1378366679556633923,14264436728968504339,2016797972018517847,4225283794849642724,2248195417856737310,4235322377785783091,16455693645805532190,4629493430370370289,16153290267536138030,17832583050309991361,17501078244783921634,2191035816588992609,14254420801577169442,17298045729375092989,5904325311638971906,2603680781073015520,17451235259898212132,17452066630072798976,2440986897897924115,17428963969265312802,8284142807223577392,3417671391581703983,2527119613363417780,16436680056627204671,17321009809103127538,2451086176470360161,20512853767369714,2024000018626769636,3559240288090936049,3333104580119559951,8097273619696022559,5451413455055590586,2027815131457997689,4823850183039276016,3152789002486408220,5451453375414612460,17305938852965749945,12775330383405138563,2004859745378351900,9034022342205862372,12876557827908613963,13031477013520203]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 14 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 14) (nx := s26_x_7) (decHints s26_P 30 [13164813044569981417,633294351858157516,347974603962433771]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 12442509728149187756
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,128]
def s27_QM : List Nat := [1,2,16,64]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 15 4 4 16 4369 65535 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_2 : List (List Nat) := [[w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 3 := lowSearch s27_B s27_l_2 (by decide +kernel)

def s28_T : Nat := 784764209620847332
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (14757395258967641292,4,[3,2,0],true) := mkSlice (w := 2) s28_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (71777214294589695,3,[2,1,0],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(14757395258967641292,4,[3,2,0],true),(1085102592571150095,4,[0,3,1],false),(3689348814741910323,4,[0,2,3],false),(71777214294589695,3,[2,1,0],false)]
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
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[]),(2,[(2,0,1)]),(0,[]),(2,[]),(2,[(2,0,2)]),(3,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,5,6,7,9,11],[0,1,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,32,64,128,512,2048]
def s28_QM : List Nat := [1,2,8,16,256,1024,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[4,1,0,7,3,2,8,9,6,5]]
def s28_d_2 : List (List Nat) := [[w30,w31,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [2]) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
theorem s28_n_2 : 1 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w28,w4,w2,w29],[w30,w28,w4,w2],[w131,w0,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 1) (nx := s28_x_2) (decHints s28_P 3 [802]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 3 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w28,w0,w4,w2],[w0,w4,w1,w2,w29],[w30,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 3) (nx := s28_x_3) (decHints s28_P 20 [1171870914575487505,614471]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 3 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 3) (nx := s28_x_4) (decHints s28_P 22 [609816850783536128,8069841982]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 198724365850903234
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s29_B s12_B s12_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[1,6,7,9],[0,2,3,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,64,128,512]
def s29_QM : List Nat := [1,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 4095 4 12 4096 68736258049 281474976710655 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [1504]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 48414434739880108
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide)) (by decide +kernel)
def s30_PM : List Nat := [4,8,32,128]
def s30_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 4095 4 12 4096 68736258049 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_3 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 9867537350239750384
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s31_B s27_B s27_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,32,64,128,2048,32768]
def s31_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_3 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 48088584160991312
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14355442858917939,4,[0,4,2],false) := mkSlice (w := 0) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s32_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (3472328296227680304,4,[3,0,4],true) := mkSlice (w := 4) s32_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (3689348814741910323,5,[2,0,4,3],false) := mkSlice (w := 0) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (17361641481138401520,6,[4,3,0,1],true) := mkSlice (w := 4) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s32_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (18374966859414961920,4,[1,2,0,4],false) := mkSlice (w := 8) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (225176545447116,3,[3,2,0],false) := mkSlice (w := 2) s32_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (280375465148160,3,[1,2,0],false) := mkSlice (w := 8) s32_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (11574427654092267680,4,[1,4,3],false) := mkSlice (w := 5) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (281470681808895,4,[1,3,2,0],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(14355442858917939,4,[0,4,2],false),(868082074056920076,4,[0,3,4],false),(723401728380766730,4,[1,4,3],false),(14757395258967641292,6,[0,2,3,4],false),(3472328296227680304,4,[3,0,4],true),(3689348814741910323,5,[2,0,4,3],false),(17361641481138401520,6,[4,3,0,1],true),(1085102592571150095,5,[0,1,4,3],false),(18374966859414961920,4,[1,2,0,4],false),(225176545447116,3,[3,2,0],false),(280375465148160,3,[1,2,0],false),(57421771435671756,4,[0,4,2],false),(11574427654092267680,4,[1,4,3],false),(281470681808895,4,[1,3,2,0],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(2,[(2,0,1)]),(3,[]),(4,[]),(2,[(0,0,2)]),(4,[(3,0,2)]),(5,[]),(2,[]),(6,[]),(7,[]),(0,[(3,0,2)]),(8,[]),(9,[]),(3,[(2,0,2)]),(10,[]),(11,[]),(3,[(2,0,2),(2,0,3)]),(12,[]),(13,[]),(3,[(2,0,3)]),(6,[(1,0,1)]),(6,[(2,0,1)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,6,11,12,14,15,17,23],[1,2,3,5,7,8,9,10,13,16,18,22,25,26,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,64,2048,4096,16384,32768,131072,8388608]
def s32_QM : List Nat := [2,4,8,32,128,256,512,1024,8192,65536,262144,4194304,33554432,67108864,134217728,268435456,536870912,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 24 24 262143 8 18 262144 (ofL [18014467229220865,281476050456576,64]) (ofL [1152921504606846975,1152921504606846975,16777215]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[9,0,8,1,4,11,5,16,10,13,6,14,20,3,17,19],[2,26,15,25,27,12,29,33,24,28,30,32,34,35,36,31],[38,21,7,37,39,40,42,18,41,22,43,44,23]]
def s32_d_3 : List (List Nat) := [[w40,w215,w2,w3],[w216,w0,w72,w3],[w25,w0,w1,w217],[w146,w130,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 4 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w292,w0,w1,w3,w218],[w0,w72,w2,w3,w132],[w112,w0,w2,w3,w132],[w293,w0,w2,w3,w132],[w40,w0,w2,w3,w219],[w25,w40,w0,w72,w3],[w40,w220,w4,w2,w3],[w216,w0,w4,w2,w3],[w221,w43,w30,w1,w3],[w294,w0,w1,w2,w3],[w43,w146,w1,w2,w3],[w0,w1,w2,w3,w217],[w25,w146,w0,w1,w3],[w215,w0,w1,w2,w3],[w130,w0,w72,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 4) (nx := s32_x_3) (decHints s32_P 19 [4806103557335145265,701912264879074214]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 15 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w0,w1,w2,w3,w218],[w0,w4,w2,w3,w132],[w40,w0,w72,w2,w3],[w112,w40,w0,w2,w3],[w40,w0,w4,w2,w3,w38],[w25,w40,w0,w4,w2,w3],[w30,w0,w72,w1,w3],[w30,w0,w295,w1,w3],[w43,w30,w4,w1,w3],[w112,w30,w0,w1,w3],[w221,w43,w0,w1,w2,w3],[w43,w0,w72,w1,w2,w3],[w43,w112,w0,w1,w2,w3],[w146,w0,w1,w2,w3],[w0,w1,w2,w3,w219],[w76,w0,w72,w2,w3],[w25,w0,w72,w1,w3],[w296,w0,w1,w2,w3],[w112,w76,w0,w2,w3],[w220,w0,w4,w1,w2,w3],[w130,w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 15) (nx := s32_x_4) (decHints s32_P 282 [6585870433514100150,3714212117603004897,7172860049689785195,7150514128173640378,12337245274597144107,1277724134995983147,1691007630639208729,12284438356917162359,21334975457990519,8070533003790825328,8264869962467846929,12838368543278937118,8120944686539051884,7832538735612142123,13953871975334091294,12759109835924040547,11989113968509862208,10793170125574088570,12757496511715154321,1348339978440155312,3510005469580823339,1977838586634121907,6669928091305924674]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 21 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w86,w0,w1,w2,w3],[w40,w0,w4,w2,w3],[w20,w0,w4,w1,w3],[w30,w0,w4,w1,w2,w3],[w30,w0,w4,w1,w3],[w8,w0,w4,w1,w2,w3],[w43,w0,w4,w1,w2,w3],[w0,w72,w1,w2,w3],[w112,w0,w1,w2,w3],[w76,w0,w4,w2,w3],[w0,w4,w1,w2,w3,w38],[w25,w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 21) (nx := s32_x_5) (decHints s32_P 399 [16150521456794412100,16539612434886078543,13106437254079142075,4472092828208180025,1166397248234343168,2310346930964730801,5803034033362584635,2162030049859440645,2162074696086958359,13237118347777740875,547064210681515027,13596784243658198238,4907551519286800387,10472285889992204724,122072964970045465,5099238181772984395,115146701106623780,7812667832120952686,7145173985230368828,8271548988974871398,3905221605990875618,3326685548164376118,11184239099287888604,7141367789962179041,5788565979050435427,6789672322267121806,17000027640694944700,4760889407292112017,1806251693255703362,2397115333669327129,15254221444449077586,1951097792048470961,1151259]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 12 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 12) (nx := s32_x_6) (decHints s32_P 32 [12712281529860902324,4954773296101658297,13915024210411129950,2]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 16927037485566454504
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s33_B s1_B s1_L (by decide +kernel)
def s33_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s33_QM : List Nat := [1,2,4,16,256,1024,4096]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [992]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 16915776115673458880
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,5,[3,1,2,4],false) := mkSlice (w := 1) s34_B s33_B s33_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,5,[3,1,2,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[6,11,13,22,25],[2,3,4,5,9,10,12,17,18,20,24])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [64,2048,8192,4194304,33554432]
def s34_QM : List Nat := [4,8,16,32,512,1024,4096,131072,262144,1048576,16777216]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_5 : List (List Nat) := [[w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [2784]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 198372513539998400
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s35_B s18_B s18_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[6,9,14,15,22,25],[1,2,4,8,17,24,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [64,512,16384,32768,4194304,33554432]
def s35_QM : List Nat := [2,4,16,256,131072,16777216,134217728,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_6 : List (List Nat) := [[w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [143328]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 1080317444951510782
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s36_B s5_B s5_L (by decide +kernel)
def s36_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s36_QM : List Nat := [1,256,4096,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 48689295467018920
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s37_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (4919131752989213764,5,[2,3,4],false) := mkSlice (w := 2) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s37_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s37_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SliceProp true s37_R s37_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s37_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_9 : SliceProp true s37_R s37_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_10 : SliceProp true s37_R s37_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_11 : SliceProp true s37_R s37_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_12 : SliceProp true s37_R s37_T (281470681808895,5,[0,2,3,1],false) := mkSlice (w := 0) s37_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_13 : SliceProp true s37_R s37_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s37_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_14 : SliceProp true s37_R s37_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s37_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_15 : SliceProp true s37_R s37_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s37_B s5_B s5_L (by decide +kernel)
def s37_Z : List SliceD := [(56294136361779,4,[0,2,3],false),(4919131752989213764,5,[2,3,4],false),(3472328296227680304,3,[0,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(71776119077928960,3,[0,1,2],false),(1085102592571150095,5,[0,1,4,3],false),(868082074056920076,3,[0,4,3],false),(6148914691236517205,6,[1,2,3,4],false),(2459565876494606882,3,[2,3,4],false),(71777214294589695,4,[0,1,4,2],false),(723401728380766730,3,[1,3,4],false),(281470681808895,5,[0,2,3,1],false),(18446462603027742720,4,[0,1,2,3],false),(12297829382473034410,4,[1,2,3,4],false),(13889313184910721216,3,[0,3,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_15
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2),(1,3,0)]),(1,[]),(2,[]),(3,[]),(4,[(2,2,3),(2,1,2)]),(5,[]),(6,[(2,1,3)]),(7,[]),(6,[]),(8,[]),(4,[]),(9,[]),(6,[(2,0,2)]),(1,[(3,0,1)]),(1,[(2,0,1)]),(10,[]),(11,[]),(1,[(2,0,1),(1,3,2)]),(1,[(2,0,1),(3,3,2)]),(12,[]),(13,[]),(14,[]),(15,[]),(1,[(0,1,2),(3,3,0)]),(1,[(1,1,2),(0,3,0)]),(1,[(0,1,2)]),(1,[(2,1,2)]),(4,[(0,0,1)]),(1,[(1,1,2),(2,3,0)]),(1,[(1,0,1)]),(1,[(2,1,2),(3,1,2)]),(4,[(2,1,2)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(1,[(3,1,2)]),(1,[(1,1,2)]),(4,[(0,1,2)]),(4,[(2,2,3)]),(8,[(0,1,2),(1,1,2)]),(8,[(3,1,3)]),(8,[(1,1,2)]),(8,[(2,1,2)]),(1,[(0,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(8,[(2,1,3)]),(8,[(0,1,2)]),(8,[(2,2,3)]),(8,[(0,2,3)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(8,[(2,1,2),(1,4,3)]),(4,[(2,1,2),(1,4,3)]),(8,[(2,1,2),(3,4,3)]),(8,[(3,1,2),(1,4,3)]),(8,[(0,1,3)]),(8,[(0,1,3),(1,4,2)]),(8,[(0,1,3),(3,4,2)]),(8,[(1,1,3),(0,4,2)]),(8,[(1,1,3),(2,4,2)]),(8,[(0,2,3),(1,4,1)]),(8,[(0,2,3),(3,4,1)]),(8,[(1,2,3)]),(8,[(1,2,3),(2,4,1)]),(8,[(2,2,3),(3,2,3)]),(8,[(3,1,2)]),(8,[(1,1,3)]),(8,[(3,2,3)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,5,7,9,11,12,14,15,18,19,21,23],[0,1,2,4,6,8,10,16,17,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [8,32,128,512,2048,4096,16384,32768,262144,524288,2097152,8388608]
def s37_QM : List Nat := [1,2,4,16,64,256,1024,65536,131072,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 69 69 262143 12 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,262145]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,68719476735]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[9,0,20,16,2,3,10,11,22,4,6,21,12,8,17,23],[7,34,26,27,33,32,15,35,30,36,41,42,69,71,14,70],[98,105,112,73,76,79,85,103,118,72,74,75,81,86,87,94],[110,47,48,49,200,77,83,91,93,96,97,99,100,102,107,108],[111,37,120,127,129,40,135,180,242,78,80,84,88,89,90,92],[95,101,106,113,114,115,119,121,122,123,124,128,133,134,136,43],[140,146,153,154,161,184,185,186,205,211,229,236,251,63,1,82],[104,109,38,116,117,125,126,130,131,132,45,137,138,139,141,143],[147,148,149,150,151,152,155,156,158,159,160,162,167,168,169,170],[171,172,173,174,176,177,179,183,187,188,189,190,192,196,197,203],[204,209,210,218,223,224,235,237,250,52,13,18,39,44,46,144],[145,157,163,164,165,178,191,195,198,199,201,202,206,207,208,212],[213,214,215,216,217,219,221,222,225,226,227,230,232,233,234,239],[240,243,245,246,247,248,249,252,253,53,259,56,274,61,282,283],[66,68,19,142,166,175,181,182,193,194,50,220,51,228,231,238],[241,244,254,256,257,258,54,260,57,264,265,269,273,276,279,280],[281,285,67,5,24,25,28,29,31,255,55]]
def s37_d_3 : List (List Nat) := [[w19,w33,w55,w1],[w33,w297,w0,w1],[w19,w33,w69,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 3 = s37_d_3.length := rfl
def s37_d_4_0 : List (List Nat) := [[w14,w0,w1,w2,w133],[w65,w0,w63,w2,w3],[w31,w65,w0,w1,w133],[w31,w65,w0,w1,w170],[w19,w4,w1,w77,w56],[w0,w63,w2,w77,w3],[w4,w1,w2,w222,w56],[w223,w0,w2,w21,w3],[w91,w0,w224,w2,w3],[w298,w0,w2,w21,w3],[w131,w0,w2,w51,w3],[w0,w1,w171,w51,w3],[w134,w0,w1,w51,w3],[w0,w1,w2,w299,w3],[w19,w134,w14,w0,w1],[w0,w1,w300,w2,w3],[w92,w33,w0,w1,w3],[w33,w0,w1,w3,w135],[w19,w33,w0,w1,w52],[w225,w0,w1,w2,w52],[w0,w1,w147,w2,w52],[w33,w55,w1,w2,w3],[w19,w55,w1,w26,w2],[w33,w0,w1,w136,w3],[w33,w0,w172,w1,w3],[w19,w33,w47,w0,w1],[w47,w0,w1,w147,w2],[w19,w226,w33,w0,w1],[w33,w0,w1,w227,w38],[w228,w19,w33,w0,w1],[w33,w1,w2,w301,w3],[w33,w0,w2,w302,w3],[w33,w0,w1,w229,w38],[w33,w1,w2,w105,w3],[w33,w0,w2,w74,w3],[w33,w69,w0,w2,w3],[w19,w33,w0,w1,w38],[w33,w0,w173,w3,w38],[w33,w69,w0,w3,w38],[w19,w33,w25,w0,w1],[w19,w303,w0,w1,w3],[w69,w0,w26,w16,w2],[w230,w0,w1,w26,w2],[w19,w69,w0,w26,w2],[w0,w1,w113,w51,w3],[w137,w0,w1,w51,w3],[w231,w35,w0,w1,w3],[w93,w1,w2,w105,w3],[w304,w55,w1,w2,w3],[w19,w55,w1,w2,w44],[w78,w2,w21,w94,w3],[w91,w78,w2,w21,w3],[w95,w0,w2,w94,w3],[w305,w0,w2,w21,w3],[w0,w306,w2,w21,w3],[w91,w95,w0,w2,w3],[w95,w0,w307,w2,w3],[w95,w0,w308,w2,w3],[w0,w2,w232,w94,w3],[w0,w2,w21,w309,w3],[w310,w0,w1,w2,w3],[w311,w0,w2,w21,w3],[w19,w148,w0,w4,w1],[w19,w233,w55,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4_0 : LevelN true s37_T 4 s37_d_4_0 := levelStep_fast (nl := 3) (nx := s37_x_3) (decHints s37_P 19 [14957792338247955441,195257159265731784]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_d_4_1 : List (List Nat) := [[w19,w234,w55,w4,w1],[w19,w148,w55,w4,w1],[w19,w55,w174,w1,w2],[w0,w175,w235,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4_1 : LevelN true s37_T 4 s37_d_4_1 := levelStep_fast (nl := 3) (nx := s37_x_3) (decHints s37_P 0 []) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_d_4 : List (List Nat) := (s37_d_4_0 ++ s37_d_4_1)
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := (LevelN_append s37_l_4_0 s37_l_4_1)
def s37_x_4 := toC16 s37_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_4 : 68 = s37_d_4.length := by decide +kernel
def s37_d_5_0 : List (List Nat) := [[w4,w41,w2,w29,w21,w3],[w0,w1,w41,w2,w51,w3],[w14,w0,w1,w114,w2,w3],[w65,w14,w0,w1,w2,w3],[w176,w14,w0,w1,w2,w3],[w0,w63,w41,w2,w3],[w31,w35,w0,w41,w2,w3],[w31,w0,w1,w114,w3],[w31,w65,w0,w1,w2,w3],[w31,w65,w0,w1,w3],[w0,w4,w114,w21,w3],[w0,w4,w1,w41,w2,w133],[w0,w4,w1,w41,w2,w170],[w65,w0,w4,w1,w2,w133],[w0,w4,w1,w2,w133],[w65,w0,w4,w1,w2,w170],[w65,w0,w4,w1,w16,w3],[w65,w25,w0,w4,w1,w3],[w0,w4,w1,w2,w312],[w0,w4,w1,w313,w3],[w314,w0,w4,w1,w3],[w236,w0,w4,w1,w2,w3],[w0,w4,w1,w315,w2,w3],[w0,w4,w1,w316,w2,w3],[w4,w1,w2,w77,w3,w56],[w31,w0,w1,w2,w77,w3],[w317,w0,w1,w2,w77,w3],[w0,w4,w1,w77,w3,w38],[w19,w0,w4,w1,w77,w3],[w40,w4,w2,w21,w3,w56],[w40,w4,w1,w16,w2,w56],[w19,w40,w4,w1,w2,w56],[w223,w0,w1,w2,w3],[w40,w0,w63,w2,w3],[w31,w40,w0,w2,w21,w3],[w0,w224,w4,w2,w21,w3],[w91,w40,w0,w2,w21,w3],[w0,w4,w1,w2,w222,w3],[w40,w0,w4,w2,w74,w3],[w0,w318,w4,w1,w2,w3],[w319,w0,w4,w1,w2,w3],[w40,w0,w4,w177,w2,w3],[w0,w1,w2,w51,w29,w3],[w14,w131,w0,w2,w3],[w149,w14,w0,w1,w2,w3],[w0,w1,w63,w2,w29,w3],[w0,w4,w1,w2,w320,w3],[w0,w4,w321,w1,w2,w3],[w149,w47,w0,w4,w1,w2],[w0,w4,w2,w29,w74,w3],[w322,w0,w4,w2,w3],[w14,w0,w1,w2,w3,w237],[w323,w0,w1,w2,w3],[w39,w0,w1,w2,w51,w3],[w39,w0,w1,w63,w2,w3],[w324,w0,w4,w1,w2,w3],[w0,w1,w2,w51,w3,w56],[w0,w1,w325,w2,w3],[w19,w14,w0,w1,w2,w56],[w14,w0,w1,w171,w2,w3],[w134,w14,w0,w1,w2,w3],[w0,w1,w63,w2,w3,w56],[w0,w1,w2,w326,w3],[w0,w4,w1,w2,w327,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_0 : LevelN true s37_T 5 s37_d_5_0 := levelStep_fast (nl := 68) (nx := s37_x_4) (decHints s37_P 211 [14213390603446826500,8591775292030130961,13059229530874321732,13050192683462439345,17560472960438026673,13448241614739189511,4267307000104141536,1954053936205914907,18000641839622392651,10574389939066899372,8614023550427023552,13820367541011979417,1129640188839047441,12860367320420008638,14527137628430332948,1966730651684168122,1604507825319022778,3106244779104657167,3130091836403334420,1968107490075464148,14924992954]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_1 : List (List Nat) := [[w178,w0,w4,w1,w16,w2],[w19,w178,w0,w4,w1,w2],[w19,w134,w0,w4,w1],[w0,w4,w2,w328,w3],[w19,w0,w4,w1,w115,w2],[w0,w4,w1,w82,w21,w3],[w15,w0,w4,w1,w82,w3],[w19,w0,w4,w1,w2,w82],[w127,w0,w4,w1,w21,w3],[w238,w0,w4,w1,w2,w3],[w92,w36,w0,w4,w1,w2],[w239,w0,w4,w1,w2,w3],[w19,w329,w0,w4,w1,w2],[w33,w0,w1,w2,w21,w3],[w33,w0,w1,w21,w3],[w92,w0,w1,w26,w2,w3],[w0,w1,w26,w2,w3,w135],[w33,w15,w0,w1,w2,w3],[w33,w15,w0,w1,w3],[w33,w0,w1,w2,w3,w52],[w0,w1,w26,w16,w2,w52],[w19,w0,w1,w26,w2,w52],[w0,w1,w26,w113,w2,w3],[w137,w0,w1,w26,w2,w3],[w55,w1,w26,w2,w3],[w0,w1,w26,w2,w136,w3],[w0,w172,w1,w26,w2,w3],[w33,w47,w0,w1,w2,w3],[w19,w47,w0,w1,w26,w2],[w33,w0,w1,w63,w2,w3],[w226,w33,w0,w1,w2,w3],[w33,w0,w1,w2,w3,w227],[w228,w33,w0,w1,w2,w3],[w33,w0,w1,w2,w229,w3],[w33,w0,w1,w16,w2,w3],[w33,w0,w1,w2,w3,w38],[w33,w0,w1,w3,w38],[w19,w33,w0,w1,w2,w3],[w19,w33,w0,w1,w3],[w33,w25,w0,w1,w2,w3],[w1,w26,w2,w105,w3],[w0,w26,w2,w74,w3],[w225,w0,w1,w2,w3],[w0,w1,w26,w16,w2,w38],[w0,w173,w26,w2,w3,w38],[w69,w0,w26,w2,w3,w38],[w69,w0,w26,w2,w3],[w19,w0,w1,w26,w2,w38],[w19,w0,w1,w147,w2,w3],[w0,w1,w147,w2,w3],[w19,w25,w0,w1,w26,w2],[w330,w0,w1,w2,w51,w3],[w0,w1,w2,w51,w21,w3],[w0,w1,w51,w21,w3],[w15,w0,w1,w2,w51,w3],[w15,w0,w1,w51,w3],[w0,w1,w2,w51,w3,w52],[w0,w1,w2,w51,w3,w38],[w19,w0,w1,w2,w51,w3],[w0,w1,w2,w331,w51],[w240,w0,w1,w2,w51,w3],[w240,w0,w1,w2,w51],[w92,w14,w0,w1,w2,w3],[w14,w0,w1,w2,w3,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_1 : LevelN true s37_T 5 s37_d_5_1 := levelStep_fast (nl := 68) (nx := s37_x_4) (decHints s37_P 287 [15923216113417785874,1589789614457086909,13085590614466713489,6611736999899780173,5968769526592252717,12956893447436194773,4259027904542363971,14777189235441733947,17596111153481662965,8841934776346467649,6605491612851746197,7752297012645551307,13165636636240164383,13743180802037666805,13170411038731007054,14219068771586340551,13029988944325826998,12830609219750281465,8174403958279524785,1107059848643312537,8192531245562273621,7817254744778298711,10745344582695302841,3123129049045487865,1085696450855916830,1525360251536323926,1021044924114663455,17429338145507978001,32282837720830323]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_2 : List (List Nat) := [[w19,w14,w0,w1,w2,w52],[w14,w0,w1,w113,w2,w3],[w137,w14,w0,w1,w2,w3],[w19,w14,w0,w1,w2,w38],[w19,w241,w0,w1,w2,w3],[w241,w0,w1,w2,w3],[w1,w78,w2,w44,w3],[w332,w0,w1,w2,w3],[w93,w0,w2,w21,w3],[w0,w1,w2,w44,w150],[w0,w1,w2,w104,w44],[w35,w93,w0,w2,w3],[w35,w0,w1,w16,w44,w3],[w35,w25,w0,w1,w44,w3],[w0,w333,w1,w2,w3],[w93,w0,w1,w16,w2,w3],[w93,w0,w1,w2,w3,w38],[w19,w93,w0,w1,w2,w3],[w25,w93,w0,w1,w2,w3],[w0,w1,w2,w44,w129,w3],[w334,w0,w1,w2,w3],[w0,w1,w113,w44,w3],[w137,w0,w1,w44,w3],[w0,w1,w2,w335,w3],[w55,w1,w2,w44,w3],[w0,w1,w2,w136,w44,w3],[w19,w47,w0,w1,w2,w44],[w1,w2,w105,w44,w3],[w0,w2,w44,w74,w3],[w169,w0,w2,w44,w3],[w231,w0,w1,w2,w3],[w336,w0,w1,w63,w2,w3],[w0,w63,w2,w21,w3],[w35,w0,w63,w2,w3],[w337,w0,w1,w63,w2,w3],[w0,w1,w63,w2,w3,w38],[w19,w0,w1,w63,w2,w3],[w31,w1,w78,w2,w3],[w31,w0,w1,w2,w150],[w31,w35,w0,w1,w3,w38],[w19,w31,w35,w0,w1,w3],[w338,w0,w1,w2,w3],[w0,w4,w78,w2,w21,w3],[w4,w78,w2,w21,w3],[w4,w1,w339,w78,w2,w3],[w0,w13,w2,w21,w94,w3],[w91,w0,w13,w2,w21,w3],[w95,w0,w4,w2,w21,w3],[w95,w0,w4,w2,w3],[w76,w0,w2,w21,w94,w3],[w0,w1,w2,w179,w94,w3],[w92,w0,w1,w2,w94,w3],[w76,w91,w0,w2,w21,w3],[w92,w91,w0,w1,w2,w3],[w0,w180,w4,w2,w21,w3],[w138,w0,w4,w2,w21,w3],[w0,w4,w113,w21,w3],[w0,w242,w4,w2,w21,w3],[w0,w4,w2,w232,w21,w3],[w4,w1,w2,w105,w21,w3],[w340,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w341,w3],[w35,w0,w4,w2,w74,w3],[w35,w69,w0,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_2 : LevelN true s37_T 5 s37_d_5_2 := levelStep_fast (nl := 68) (nx := s37_x_4) (decHints s37_P 301 [17316694301273665579,1237129902467151761,3110759304839476017,3117785252734662553,12876320384875674142,12877246280831275282,3595865617105992210,13047257237459915443,16362336871475935506,13067941388458734929,3132019532112831668,12816137422903000875,1878309180530233620,2166480686462356273,1919082211940193579,6536822374396271379,6563246655915367185,6176013256354107739,1954053927652995419,17409517555578264411,1247966147872123809,1725847306075582847,17707344227892962048,17436846981364263905,6558076751580494399,4111553105554936053,545352823656895774,5425476444449044896,11]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_3 : List (List Nat) := [[w342,w0,w4,w1,w2,w3],[w0,w1,w2,w129,w343,w3],[w0,w4,w1,w2,w344,w3],[w138,w0,w4,w1,w16,w2],[w19,w138,w0,w4,w1,w2],[w4,w1,w2,w345,w3],[w346,w0,w4,w1,w2,w3],[w148,w0,w4,w1,w2,w3],[w19,w0,w55,w4,w1,w2],[w233,w55,w1,w2,w3],[w234,w55,w4,w1,w2,w3],[w148,w55,w4,w1,w2,w3],[w19,w55,w4,w1,w2],[w19,w0,w4,w1,w2,w136],[w19,w347,w0,w4,w1,w2],[w19,w47,w0,w174,w1,w2],[w348,w0,w4,w2,w74,w3],[w0,w2,w74,w349,w3],[w151,w0,w4,w1,w16,w2],[w69,w0,w4,w1,w16,w2],[w230,w0,w4,w1,w2],[w19,w151,w0,w4,w1,w2],[w19,w69,w0,w4,w1,w2],[w19,w350,w0,w1,w2,w3],[w0,w243,w175,w1,w2,w3],[w19,w0,w1,w235,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_3 : LevelN true s37_T 5 s37_d_5_3 := levelStep_fast (nl := 68) (nx := s37_x_4) (decHints s37_P 85 [830947330067165478,1284636211408216502,5858026365812161307,17451213326256254779,15145344955059413424,3742855988651351068,5833803161802191861,3672521855032869169,117745340577035]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5 : List (List Nat) := ((s37_d_5_0 ++ s37_d_5_1) ++ (s37_d_5_2 ++ s37_d_5_3))
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := (LevelN_append (LevelN_append s37_l_5_0 s37_l_5_1) (LevelN_append s37_l_5_2 s37_l_5_3))
def s37_x_5 := toC16 s37_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_5 : 218 = s37_d_5.length := by decide +kernel
def s37_d_6_0 : List (List Nat) := [[w4,w1,w41,w2,w29,w3],[w14,w0,w1,w41,w2,w3],[w31,w0,w1,w41,w2,w3],[w0,w4,w41,w2,w21,w3],[w35,w0,w4,w41,w2,w3],[w0,w4,w1,w114,w41,w2,w3],[w0,w4,w1,w114,w2,w3],[w0,w4,w1,w2,w351,w3],[w65,w0,w4,w1,w41,w2,w3],[w65,w0,w4,w1,w2,w3],[w352,w0,w4,w1,w2,w3],[w0,w4,w1,w181,w41,w2,w3],[w0,w4,w1,w2,w3,w353],[w176,w0,w4,w1,w41,w2,w3],[w176,w0,w4,w1,w2,w3],[w0,w4,w1,w41,w16,w2,w3],[w0,w4,w1,w41,w2,w3,w38],[w19,w0,w4,w1,w41,w2,w3],[w25,w0,w4,w1,w41,w2,w3],[w0,w4,w1,w2,w77,w3],[w0,w128,w4,w1,w2,w3],[w0,w4,w1,w2,w3,w132],[w40,w4,w1,w2,w3,w56],[w31,w40,w0,w1,w2,w3],[w40,w0,w4,w2,w21,w3],[w40,w0,w4,w1,w16,w2,w3],[w40,w0,w4,w1,w2,w3,w38],[w19,w40,w0,w4,w1,w2,w3],[w25,w40,w0,w4,w1,w2,w3],[w39,w4,w1,w2,w29,w3],[w4,w1,w2,w29,w3,w56],[w14,w0,w1,w2,w29,w3],[w31,w0,w1,w2,w29,w3],[w0,w4,w1,w2,w29,w21,w3],[w15,w0,w4,w1,w2,w29,w3],[w131,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w29,w3,w52],[w47,w0,w4,w1,w2,w29,w3],[w0,w4,w1,w16,w2,w29,w3],[w0,w4,w1,w2,w29,w3,w38],[w19,w0,w4,w1,w2,w29,w3],[w25,w0,w4,w1,w2,w29,w3],[w0,w4,w1,w2,w354,w29,w3],[w0,w4,w1,w2,w3,w355],[w149,w0,w4,w1,w2,w29,w3],[w149,w0,w4,w1,w2,w3],[w39,w356,w0,w1,w2,w3],[w0,w4,w1,w244,w2,w3],[w0,w4,w1,w2,w3,w237],[w357,w0,w4,w1,w2,w3],[w14,w39,w0,w1,w2,w3],[w31,w39,w0,w1,w2,w3],[w39,w0,w4,w1,w2,w21,w3],[w47,w39,w0,w4,w1,w2,w3],[w14,w0,w1,w2,w3,w56],[w31,w0,w1,w2,w3,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_0 : LevelN true s37_T 6 s37_d_6_0 := levelStep_fast (nl := 218) (nx := s37_x_5) (decHints s37_P 1169 [266211975929902148,7397303159946971144,2180222472042963995,17013240418453794880,12808172585435115803,12804889526006127473,1953326600629339201,12808239134216687533,14074967456614802799,6944551334987522906,14101298543465612352,4825713256929745840,218011218443612596,10635017711202304054,447555946549581623,3616586798830728547,13364838390088054922,17537023686579063939,6919367762124479984,811759023893281175,13748285156502735805,3295603452097444785,2559091836825733000,3581403500296523960,9847265387932188446,10995423621782641467,9804890751933592501,10322240392358141834,13416335472762159208,4578096998846007344,815356731893393615,2530884474049640074,9275388880481332163,13309297468573332584,9226225109736522272,8421080459908769896,434035064003075513,9693471191250889984,6917588913336432520,13566874563059718,10923386340444112954,11748537628449177610,9809552647460914176,13097736227496674338,13215268779803785347,6564871057044533681,15223364882871202319,1964725303890751924,11907239238410026180,14185015897901876832,9413094000907976774,1851033261522485494,7201514468303112941,810596715539313667,12811447925478199538,3754674578832734284,4289743825951372390,2892017406094584422,12805734240634225766,121669421425696321,2241407537971965979,10923274306413927192,12805339144430674971,1965928721616553041,9828773810055579216,795765381762881910,6104562987915393154,13304179423274316725,10660671795578955904,3061669139826035304,10167800171214189190,7539812350193836218,9735552812758237368,2270852703084648343,7532314804112460715,2765773898675484296,795760178299974120,13275350051701438783,5207359309180703811,8337218113806821508,3713311048254067641,9989559065971286965,10923386823496984680,9395180851944229691,9260439286260008734,12805760257501956995,13627685882109084145,8138360775735525809,4907764652275613979,4846218532770501443,3395469701242967220,1664712574649022088,16436761275013994263,3423000952535258129,4907867257649082800,1967297997814830865,1520839377160365083,1151540026]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_1 : List (List Nat) := [[w0,w358,w1,w2,w3,w56],[w0,w4,w1,w2,w21,w3,w56],[w178,w0,w4,w1,w2,w3],[w0,w4,w1,w16,w2,w56],[w19,w0,w4,w1,w2,w56],[w0,w4,w1,w171,w2,w3],[w134,w0,w4,w1,w2,w3],[w0,w4,w1,w115,w2,w3],[w0,w4,w1,w2,w82,w3],[w127,w0,w4,w1,w2,w3],[w36,w0,w4,w1,w2,w21,w3],[w15,w36,w0,w4,w1,w2,w3],[w19,w36,w0,w4,w1,w2],[w0,w1,w26,w2,w21,w3],[w15,w0,w1,w26,w2,w3],[w0,w1,w26,w2,w3,w52],[w47,w0,w1,w26,w2,w3],[w33,w0,w1,w2,w3],[w0,w1,w26,w16,w2,w3],[w0,w1,w26,w2,w3,w38],[w19,w0,w1,w26,w2,w3],[w25,w0,w1,w26,w2,w3],[w0,w1,w2,w51,w3],[w14,w0,w1,w2,w21,w3],[w14,w15,w0,w1,w2,w3],[w14,w0,w1,w2,w3,w52],[w14,w0,w1,w2,w3,w38],[w19,w14,w0,w1,w2,w3],[w0,w13,w1,w2,w44,w3],[w0,w1,w2,w44,w21,w3],[w35,w0,w1,w2,w44,w3],[w15,w0,w1,w2,w44,w3],[w93,w0,w1,w2,w3],[w0,w32,w1,w2,w44,w3],[w0,w1,w2,w44,w3,w52],[w76,w0,w1,w2,w44,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_1 : LevelN true s37_T 6 s37_d_6_1 := levelStep_fast (nl := 218) (nx := s37_x_5) (decHints s37_P 1127 [4907256395996219524,4947355970846622649,4542760197320640092,8337916777937131662,6932512315385920407,12950680425533553414,3392038111108879539,12838256370549586130,2391308229202813463,795836071256171019,12254567086192375330,1675069795521760034,1084136816076851979,3421472619053068907,3401628638833621360,803437920780485379,6127034771196748387,1138153046529419392,12749895104239745705,10923218197490861704,7150400239870026059,12837625535858157056,17388283361383854366,7359535939914321956,1844566444455645938,10054394084023554167,5693994907645055761,4968055925946594545,2701933616667248626,2328099371400399718,4878529899965130031,17678041754810470459,1155583943449595746,10768199322416801013,22895470196520345,6435508566999696645,1157953217770044224,9437063872303703285,9167943459979746127,2111932698037862678,5764894499869298255,6871118956155182927,9797439811986369392,5720404672646936959,6603673129883858357,17608852383135563599,8498639151035735893,603223969423365140,12616756398419800321,17372267754758831002,1419824991921312149,13501694878673428225,17986138532508725481,13024681362722976149,17985524694275605427,10059846334463044538,6849530362250334494,2044564898971342324,12811501859336623028,1253685908914090265,1133547814650584159,1886774235726216117,3153358869118040639,10570714870463200607,17325085496215074289,16932882773586284983,10892901483661144145,7672065814910869,10888717984944443472,16572506842175330197,8002896899069395637,1294204419533242706,16163898566824786289,16714368393019461649,1963975642772517120,11321514899047514548,12804990555569387511,9181451631617986625,1860289488946663707,3112905728645672769,3687062303602291507,5416470956647559859,5418590302623806683,3122583006383917909,12775387881348110123,8408980490907500964,1799798380796942635,12876683842428152619,3146656746129206066,3761565803476350575,3680463316631892811,11033331680029266731,4806795811551128409,3121996385083534270,8716311741045101237,1376006996604758004,1020929089133975953,6506570013808440289,8019568032700109493,13334678735723050168,3536499934166199188,17488244370538443450,3110598533603601163,45265169]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_2 : List (List Nat) := [[w47,w0,w1,w2,w44,w3],[w0,w1,w16,w2,w44,w3],[w0,w1,w2,w44,w3,w38],[w19,w0,w1,w2,w44,w3],[w25,w0,w1,w2,w44,w3],[w0,w1,w63,w2,w3],[w31,w0,w13,w1,w2,w3],[w31,w0,w1,w2,w21,w3],[w31,w35,w0,w1,w2,w3],[w31,w15,w0,w1,w2,w3],[w31,w0,w1,w2,w3,w52],[w76,w31,w0,w1,w2,w3],[w31,w0,w1,w2,w3,w38],[w19,w31,w0,w1,w2,w3],[w0,w4,w1,w78,w2,w3],[w4,w1,w78,w2,w3],[w15,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w3,w359],[w0,w4,w13,w2,w21,w3],[w245,w0,w4,w1,w2,w21,w3],[w245,w0,w4,w1,w2,w3],[w0,w1,w2,w21,w94,w3],[w91,w0,w1,w2,w21,w3],[w15,w0,w4,w2,w21,w3],[w0,w4,w2,w21,w3,w52],[w76,w0,w4,w2,w21,w3],[w0,w4,w1,w16,w2,w21,w3],[w0,w4,w1,w2,w21,w3,w38],[w19,w0,w4,w1,w2,w21,w3],[w25,w0,w4,w1,w2,w21,w3],[w0,w4,w1,w2,w179,w21,w3],[w0,w4,w1,w2,w3,w360],[w92,w0,w4,w1,w2,w21,w3],[w92,w0,w4,w1,w2,w3],[w0,w361,w4,w1,w2,w3],[w0,w4,w1,w2,w21,w3],[w0,w4,w1,w2,w3,w150],[w0,w4,w1,w2,w150],[w0,w4,w1,w2,w104],[w35,w15,w0,w4,w2,w3],[w35,w0,w4,w2,w3,w52],[w35,w0,w4,w1,w16,w2,w3],[w35,w0,w4,w1,w2,w3,w38],[w19,w35,w0,w4,w1,w2,w3],[w35,w25,w0,w4,w1,w2,w3],[w15,w0,w180,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_2 : LevelN true s37_T 6 s37_d_6_2 := levelStep_fast (nl := 218) (nx := s37_x_5) (decHints s37_P 1097 [1491047794544328468,1248923488053566607,17400577114808377643,17387010180236186790,17849576433281739736,3594427720331762248,3123520939051229665,11173733123098356555,3797453176210815354,12001929779565748523,4730088788642044271,14632610356454429873,1239019282255802282,6141820231518803386,4548107018697949887,17707924305040839628,6887511335237653769,3022371721311491472,3654125034981777649,3760280577867985332,6141277344928707499,10905349499737431855,5995227139339406533,12356007757207395002,12878811352169950103,18040036179463314242,4304233639909374646,6265453138480374613,4184746977045787989,1663817601447580465,4187807869029794228,5147918660076378677,1563122536107219739,1878311042822087345,18022070579156842865,1383134161512258307,3536930252558913423,17517466743500515825,16177413762883590854,8750503595465955379,7135002945939784441,1983865588992934534,3106133126452540083,15579323687929654043,7531887349622751110,3508867074560203063,11531581607458844674,158245239111907706,6741107298814448,11487539365265870643,6365328263793868967,13148128929628298203,9807476641876698755,2007228003361208379,13623155045570006453,17488243297635741266,12246864049271534946,10762529655185666789,16531013404924425925,1437166104226806258,5766106379213210419,11480706793505864863,13763039091561223485,9942440610395004423,13063811722599467935,5771840839586350359,12390252820044644530,14628266635657191787,815241254241280673,6447313307975452197,2523505689907739147,13215960787724991135,2306409603296631184,6533737230980025867,10884217201216523019,2357676240158482553,5404467463014038272,5981624770703743349,795983686402777088,12735792348752414267,11578959555018191536,4263567335292018866,857640778296173024,16857412297820224267,16153016634291960687,13542851974370364325,17371474745190235963,2305882454698823976,3724480190498156574,2305930971003355187,8863140273353636354,8046572490759777265,49575543093393910,770882719645172722,12829078338098894515,1962558124922120732,319]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_3 : List (List Nat) := [[w0,w180,w4,w1,w2,w3],[w15,w0,w162,w1,w2,w3],[w15,w0,w246,w1,w2,w3],[w0,w4,w1,w2,w3,w135],[w362,w0,w4,w1,w2,w3],[w0,w4,w1,w363,w2,w3],[w0,w4,w1,w2,w129,w3],[w90,w0,w4,w1,w2,w3],[w138,w0,w4,w1,w2,w3,w52],[w138,w0,w4,w1,w2,w3],[w0,w4,w1,w16,w2,w52],[w19,w0,w4,w1,w2,w52],[w0,w4,w1,w113,w2,w3],[w137,w0,w4,w1,w2,w3],[w0,w242,w4,w1,w2,w3],[w0,w4,w1,w2,w364,w3],[w0,w4,w1,w365,w2,w3],[w0,w4,w1,w2,w3,w52],[w0,w55,w4,w1,w2,w3],[w55,w4,w1,w2,w3],[w0,w4,w1,w2,w136,w3],[w0,w4,w172,w1,w2,w3],[w19,w47,w0,w4,w1,w2],[w0,w4,w1,w2,w105,w3],[w4,w1,w2,w105,w3],[w0,w4,w1,w2,w74,w3],[w0,w4,w2,w74,w3],[w169,w0,w4,w2,w3],[w19,w0,w4,w1,w2,w3],[w0,w4,w1,w16,w2,w38],[w151,w0,w4,w1,w2,w3,w38],[w151,w0,w4,w1,w2,w3],[w0,w4,w173,w1,w2,w3,w38],[w69,w0,w4,w1,w2,w3,w38],[w69,w0,w4,w1,w2,w3],[w19,w0,w4,w1,w2,w38],[w19,w0,w247,w4,w1,w2,w3],[w0,w247,w4,w1,w2,w3],[w19,w0,w174,w1,w2,w3],[w19,w0,w243,w1,w2,w3],[w19,w0,w4,w1,w177,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_3 : LevelN true s37_T 6 s37_d_6_3 := levelStep_fast (nl := 218) (nx := s37_x_5) (decHints s37_P 1037 [13287757977130088584,13957695432647139427,8445432119124292019,3652950729731289939,4184746999083184563,7521222274379035985,13450415329736881400,7147777771387793488,3689916439337334408,2453045754821039371,9466672049299101440,15852036434996560351,134992645578589830,4476578183698126742,2585197137939097734,2440971891491336990,9665401659139864674,13275351662832583135,17563087589361169328,2410268849609883627,12836008813559615906,2308951331550439968,9439473397958118146,11578950538130793327,17547773059420882443,4004711447552570125,3468651543684926359,3508867205231670098,795732097663199366,14194273862629195938,13426721060001463935,10883937508133964704,9694844682332692601,4253578499852338699,12077132107156457019,7064752675492323479,10896340100198938728,3508935243052810291,8750858016586608818,11748537594527473753,11599086277103788544,8761919587142377720,7352337626633223046,17429226266719884208,17302258277923545117,1621033212094520824,4274956055812476718,2112054660911029797,794139287423666417,1941614535831183952,5735078573149423106,2450556559266230558,84708785782924112,12831355796026499616,12889749572807695088,1419727384922831747,7521920708343591291,1904791845315094114,9816496681358844494,3095629416390320699,1756211544970170197,17670279378970430238,16221968069751088121,2158722508817161265,2158035493337555537,16355371060085985633,3521598519041523205,6782722205971243582,238821732079069318,797721072195281698,2457099787206271778,14961576218273648915,8761621386800685605,17899569252275356592,4391500782096136227,9151326925587329967,8761586526064783546,1004356249411652363,13787008665761699076,2171637372837474492,12759605786581856438,12732160715576724208,8761484279683778592,4278622378761665408,12930138238929832731,17778153802010012468,1355314156530811165,17533517446992572723,3594186898728489324,231173493089153297,548450667]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_4 : List (List Nat) := [[w0,w4,w1,w177,w2,w3],[w19,w0,w4,w175,w1,w2,w3],[w0,w4,w1,w2,w3,w38],[w19,w25,w0,w4,w1,w2],[w0,w366,w4,w1,w2,w3],[w0,w4,w1,w248,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_4 : LevelN true s37_T 6 s37_d_6_4 := levelStep_fast (nl := 218) (nx := s37_x_5) (decHints s37_P 145 [8464895335148840405,144151131346654393,1635657055151852299,10888043328937439755,2536056770183344279,3684684615263532495,9489683862481092831,4287560541539476136,11680670240477718624,5918094499788457606,45634139357643306]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6 : List (List Nat) := ((s37_d_6_0 ++ s37_d_6_1) ++ (s37_d_6_2 ++ (s37_d_6_3 ++ s37_d_6_4)))
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := (LevelN_append (LevelN_append s37_l_6_0 s37_l_6_1) (LevelN_append s37_l_6_2 (LevelN_append s37_l_6_3 s37_l_6_4)))
def s37_x_6 := toC16 s37_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_6 : 185 = s37_d_6.length := by decide +kernel
def s37_d_7_0 : List (List Nat) := [[w0,w4,w1,w41,w2,w3],[w40,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w29,w3],[w39,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w3,w56],[w36,w0,w4,w1,w2,w3],[w0,w1,w26,w2,w3],[w14,w0,w1,w2,w3],[w0,w1,w2,w44,w3],[w31,w0,w1,w2,w3],[w0,w4,w13,w1,w2,w3],[w0,w4,w1,w2,w21,w3],[w35,w0,w4,w1,w2,w3],[w15,w0,w4,w1,w2,w3],[w0,w4,w32,w1,w2,w3],[w0,w4,w1,w2,w3,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_0 : LevelN true s37_T 7 s37_d_7_0 := levelStep_fast (nl := 185) (nx := s37_x_6) (decHints s37_P 911 [16451193993479718886,2182353874491557059,6395371300925400108,16211509261924847696,10075747662318074568,5135799284892697074,17293935163554220436,14056157218865169,16457961558509938208,995298697031181315,2035187084467064142,7350145508849338086,8378418440289852998,4260673192862184596,13060222352569154508,1094645629309925059,9365174011637359604,5301941028845160735,14448659969047404361,15891302727425590202,12822280639466759722,3727888894997361380,15485244292757436987,2180417486854354540,11814980656976252447,4302050046192863559,12718684333054561066,2958595622127698163,16632913673887204346,4548678819359704609,3396313555310486062,16434167643633679970,2535310746421748754,8494948417663946590,17317167558630371447,9170721826105583924,6122495527611226100,12822892679260816615,17326737982716436980,10800786735444856964,5743488307479831582,17653635365426114204,17906162517725903151,8732050521091991959,1100601536381371422,3887273976221605703,17824984979761730655,12611771872551817605,15254604558426005258,651059333722500406,1113218909567780615,3315416971171010038,17294385564136507999,381481444338688181,2304471917103439557,13524240370317488060,17660009466688156671,6103045277395669092,6437831858503481687,11742292384854357323,14046924003276203509,504227124691795973,2732275052399897471,11024935445435248736,17428973382513655952,4255030775030578998,14100981541878381355,12339304086774006704,3146656275488263979,69788244247587755,17743390157424232688,17686591966796746520,11742422887528896824,16353545488613507695,18213407160593069354,2663038257915949914,3773836508393403637,11313221437110310069,10305926865908617296,4254480738184726020,650496406565880290,4468100868462285118,2585101398651700623,382828734624702944,9003270747652421322,5803160315041534134,17430325499016451375,6276060136231553877,9013761708061961,18025779601780306914,863251801991744424,0]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_1 : List (List Nat) := [[w76,w0,w4,w1,w2,w3],[w47,w0,w4,w1,w2,w3],[w0,w4,w1,w16,w2,w3],[w0,w4,w1,w2,w3,w38],[w19,w0,w4,w1,w2,w3],[w25,w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_1 : LevelN true s37_T 7 s37_d_7_1 := levelStep_fast (nl := 185) (nx := s37_x_6) (decHints s37_P 443 [11024935445434265696,17294043518871208080,2162056828961095830,16150102543294788538,1234749767516367635,2355578485164142594,2765741136496501346,17447691465356028199,5773069365258887928,16344119466947907333,1266339496554983681,16285053637314485793,15623021798303658738,2748923926349293092,2459017220573040434,8255822085534011153,1288611205393519218,11466202718144503842,11020909759646609955,1360654374844953314,5904852138725579675,4548829904916922618,1495132361367227234,9194971347893387163,1804660462552833815,12732419897036544439,11457352542514880288,16343827695088589813,13792826075915940018,11059141626201758774,12247995498850021779,15055729413593228019,15551729758016052591,833430579295174462,7756589818342081778,1675096644594955953,802580813415871473,15055729470023448687,2747807784700613618,2462799531686308135,15469616308283699744,2173667374333258483,16289829361200541457,2395754656991047585]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7 : List (List Nat) := (s37_d_7_0 ++ s37_d_7_1)
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := (LevelN_append s37_l_7_0 s37_l_7_1)
def s37_x_7 := toC16 s37_d_7
theorem s37_n_7 : 22 = s37_d_7.length := rfl
def s37_d_8 : List (List Nat) := [[w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8 : LevelN true s37_T 8 s37_d_8 := levelStep_fast (nl := 22) (nx := s37_x_7) (decHints s37_P 44 [17033394772028847766,10923981232362252486,17364412836853381037,4408386326971563805,13407219999]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 9 := lowSearch s37_B s37_l_8 (by decide +kernel)

def s38_T : Nat := 10991202603039758472
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s38_B s14_B s14_L (by decide +kernel)
def s38_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[],[3,7,11,12,15],[0,1,2,4,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [8,128,2048,4096,32768]
def s38_QM : List Nat := [1,2,4,16,32,64,256,512,1024,8192,16384]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [2784]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 785028075231705824
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (4919131752989213764,3,[2,4,3],false) := mkSlice (w := 2) s39_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s39_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s39_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s39_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_5 : SliceProp true s39_R s39_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s39_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_6 : SliceProp true s39_R s39_T (14757170082422194176,4,[3,2,0],true) := mkSlice (w := 18) s39_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_7 : SliceProp true s39_R s39_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s39_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_8 : SliceProp true s39_R s39_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s39_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_9 : SliceProp true s39_R s39_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s39_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_10 : SliceProp true s39_R s39_T (281470681808895,5,[2,0,3,1],false) := mkSlice (w := 0) s39_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_11 : SliceProp true s39_R s39_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s39_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_12 : SliceProp true s39_R s39_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s39_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_13 : SliceProp true s39_R s39_T (71777214294589695,4,[2,1,4,0],false) := mkSlice (w := 0) s39_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_14 : SliceProp true s39_R s39_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_15 : SliceProp true s39_R s39_T (71776119077928960,3,[2,1,0],false) := mkSlice (w := 16) s39_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_16 : SliceProp true s39_R s39_T (1085102592571150095,5,[0,3,1,4],false) := mkSlice (w := 0) s39_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_17 : SliceProp true s39_R s39_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s39_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_18 : SliceProp true s39_R s39_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s39_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_19 : SliceProp true s39_R s39_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s39_B s36_B s36_L (by decide +kernel)
def s39_Z : List SliceD := [(2459565876494606882,4,[2,3,4],false),(4919131752989213764,3,[2,4,3],false),(3472328296227680304,3,[0,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(3689292520605548544,4,[0,2,3],false),(56294136361779,4,[0,2,3],false),(14757170082422194176,4,[3,2,0],true),(14757395258967641292,7,[0,2,3,4],false),(868082074056920076,4,[0,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(281470681808895,5,[2,0,3,1],false),(6148914691236517205,5,[1,2,3,4],false),(3674993371882992384,3,[0,2,4],false),(71777214294589695,4,[2,1,4,0],false),(9838263505978427528,4,[2,3,4],false),(71776119077928960,3,[2,1,0],false),(1085102592571150095,5,[0,3,1,4],false),(1085086035472220160,4,[0,3,1],false),(5787213827046133840,3,[1,3,4],false),(17361641481138401520,4,[0,1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_19
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(1,[]),(2,[]),(3,[(0,1,2)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(3,[]),(9,[]),(10,[]),(11,[(2,0,2)]),(12,[]),(4,[(2,0,1)]),(13,[]),(14,[]),(15,[]),(16,[]),(7,[(3,1,2),(3,4,3)]),(11,[]),(17,[]),(18,[]),(4,[(0,0,1)]),(19,[]),(7,[(1,0,1),(0,2,3)]),(7,[(3,2,3),(1,0,1)]),(7,[(2,0,1),(3,4,3)]),(9,[(2,0,2),(1,0,3)]),(7,[(2,0,1),(0,2,3)]),(9,[(2,0,2)]),(7,[(3,2,3),(2,0,1)]),(7,[(0,0,2),(1,4,1)]),(9,[(1,0,3)]),(9,[(1,0,3),(2,4,2)]),(9,[(2,0,3)]),(7,[(2,0,2),(1,4,1)]),(7,[(2,0,2),(3,4,3)]),(4,[(2,0,2)]),(7,[(2,0,2),(0,2,3)]),(7,[(0,0,3),(1,4,1)]),(7,[(3,1,2)]),(7,[(0,2,3),(1,1,2)]),(7,[(0,2,3),(1,4,1)]),(7,[(1,0,1)]),(7,[(2,0,1)]),(7,[(0,0,2)]),(7,[(2,0,2)]),(7,[(0,0,3)]),(7,[(1,1,2)]),(7,[(3,1,3)]),(7,[(0,2,3)]),(7,[(3,2,3)])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[5,6,9,11,12,13,14,15,18,21,22,23,25,27],[1,2,3,4,8,10,16,17,19,20,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [32,64,512,2048,4096,8192,16384,32768,262144,2097152,4194304,8388608,33554432,134217728]
def s39_QM : List Nat := [2,4,8,16,256,1024,65536,131072,524288,1048576,67108864,268435456,536870912,1073741824,2147483648]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 54 54 32767 14 15 32768 (ofL [35185445863425,35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[1,21,19,12,11,9,6,10,8,22,25,16,17,14,23,5],[3,2,18,13,7,55,31,42,54,71,4,56,66,70,72,73],[34,80,93,20,57,58,61,62,63,65,68,69,36,78,79,82],[89,90,91,92,50,117,59,60,64,67,75,76,77,81,84,85],[86,88,94,0,15,29,74,83,87,46,95,96,97,98,107,108],[110,111,112,113,116,118,121,51,52,53,24,26,27,28,30,32],[33,35,37,38,39,40,41,43,44,45,47,48,99,100,101,49],[102,103,104,105,106,109,114,115,119,120,122,123,124,125,126,127],[128,129]]
def s39_d_4 : List (List Nat) := [[w0,w249,w1,w2,w250],[w0,w96,w13,w21,w3],[w95,w0,w4,w367,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 1 [2063]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 3 = s39_d_4.length := rfl
def s39_d_5 : List (List Nat) := [[w0,w13,w1,w2,w106,w3],[w15,w0,w1,w2,w106,w3],[w0,w249,w1,w2,w106,w3],[w368,w0,w1,w2,w106,w3],[w0,w1,w2,w250,w106],[w369,w0,w1,w2,w106],[w0,w1,w370,w2,w3],[w371,w0,w1,w2,w3],[w372,w0,w1,w2,w3],[w65,w0,w4,w1,w16,w3],[w236,w0,w4,w1,w2,w3],[w373,w0,w1,w2,w3],[w28,w96,w1,w2,w3],[w0,w4,w1,w2,w374,w3],[w4,w1,w182,w2,w29,w3],[w0,w4,w32,w182,w2,w3],[w125,w4,w1,w2,w3],[w31,w35,w20,w0,w1,w3],[w0,w375,w4,w1,w2,w3],[w20,w0,w4,w1,w2,w104],[w0,w4,w1,w209,w2,w3],[w0,w4,w376,w1,w2,w3],[w0,w4,w1,w183,w2,w29],[w377,w0,w4,w1,w2,w3],[w0,w4,w13,w1,w2,w42],[w30,w96,w1,w2,w3],[w30,w31,w0,w13,w1,w3],[w0,w4,w1,w166,w2,w3],[w39,w0,w4,w1,w2,w104],[w0,w4,w1,w378,w2,w3],[w0,w4,w379,w115,w2,w3],[w380,w0,w4,w115,w2,w3],[w238,w0,w4,w1,w2,w3],[w239,w0,w4,w1,w2,w3],[w0,w96,w13,w1,w2,w3],[w0,w96,w1,w2,w21,w3],[w35,w0,w96,w1,w2,w3],[w15,w0,w96,w1,w2,w3],[w31,w103,w1,w2,w3],[w31,w0,w13,w21,w3],[w95,w0,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 3) (nx := s39_x_4) (decHints s39_P 158 [13670307665689294512,7371067877786235366,8670984446217205430,310898038741055159,12875791727826863987,9876212908719561573,13139164067915631431,7716934692654315554,7111946874220380854,1948141208759255126,12730366286962631225,13044870205359721141,6605526640301411172,815913548163179867]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_x_5 := toC16 s39_d_5
theorem s39_n_5 : 41 = s39_d_5.length := rfl
def s39_d_6_0 : List (List Nat) := [[w0,w1,w2,w106,w3],[w101,w0,w13,w1,w2,w3],[w101,w0,w1,w2,w21,w3],[w35,w101,w0,w1,w2,w3],[w15,w101,w0,w1,w2,w3],[w0,w4,w1,w2,w213,w3],[w144,w0,w4,w1,w2,w3],[w31,w24,w0,w1,w2,w3],[w30,w4,w1,w41,w2,w3],[w0,w4,w1,w114,w2,w3],[w65,w0,w4,w1,w2,w3],[w0,w4,w1,w41,w16,w2,w3],[w25,w0,w4,w1,w41,w2,w3],[w0,w4,w1,w2,w198,w3],[w0,w4,w1,w163,w2,w3],[w0,w4,w1,w381,w2],[w28,w4,w1,w2,w29,w3],[w31,w28,w0,w1,w2,w3],[w28,w0,w4,w1,w16,w2,w3],[w25,w28,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w77,w3],[w0,w128,w4,w1,w2,w3],[w0,w4,w1,w182,w2,w3],[w20,w4,w1,w2,w29,w3],[w31,w20,w0,w1,w2,w3],[w35,w20,w0,w4,w1,w2,w3],[w20,w0,w4,w32,w1,w2,w3],[w0,w4,w13,w1,w2,w29,w3],[w15,w0,w4,w1,w2,w29,w3],[w131,w0,w4,w1,w2,w3],[w0,w4,w32,w1,w2,w29,w3],[w47,w0,w4,w1,w2,w29,w3],[w0,w4,w1,w16,w2,w29,w3],[w0,w4,w1,w382,w2,w3],[w0,w4,w1,w2,w42],[w30,w39,w4,w1,w2,w3],[w30,w31,w0,w1,w2,w3],[w30,w0,w4,w13,w1,w2,w3],[w30,w0,w4,w32,w1,w2,w3],[w30,w0,w4,w1,w16,w2,w3],[w0,w4,w1,w244,w2,w3],[w39,w0,w4,w1,w2,w21,w3],[w35,w39,w0,w4,w1,w2,w3],[w39,w0,w4,w32,w1,w2,w3],[w47,w39,w0,w4,w1,w2,w3],[w0,w4,w1,w383,w2,w3],[w0,w4,w1,w2,w384,w3],[w385,w0,w4,w1,w2,w3],[w0,w4,w1,w115,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_6_0 : LevelN true s39_T 6 s39_d_6_0 := levelStep_fast (nl := 41) (nx := s39_x_5) (decHints s39_P 1033 [7710280211598061675,12879644345627601792,5425546478287375026,13458557010016892790,6326808396937548980,6125266050150554455,3107011731974214581,12686661803035768667,13021688892201547011,4275412482091562852,3110673865635482453,4281723039490684245,12949631491432776055,4275528709259374820,9621706772454642357,3766022012748198583,1288723334800175585,8760100187454784561,1437190664473680,17316347528123994805,1157444968754714097,1297617235007832497,540916221621568011,47870614559633543,8684930341414843459,3687115773194543378,3399052966483833568,5602675698268483840,1455427601227788339,9740010747465509726,12817583477125939882,826423206356921872,4832830800746187655,17753720925671383348,1289060462716413474,5764637282880131089,6559230765376152064,5886204833232783340,5430040109228535808,1106631094505462542,1167262723047778745,11180770444367274011,72094980574999366,2455044711898946305,9807558920197325874,1960265551425140488,5978660936294994464,4828457625719607643,122371315146166580,12803781067146988288,363484594275287041,16936631579676724064,12876553624695343995,1167594290164995678,1945884050620160779,8142531993435230160,11754696295620053019,11725686451884762180,3693249800176731695,15463955603956062512,1564771654672716609,1144253243233282977,12885330037857795680,76891053029044915,9418999005661822993,24125162026135688,274726598213939894,3128875844214201088,12754996779533545259,1167594628768427009,2164594255254111899,484302453211393,13057134964804135435,7290013707238683589,16241391561951199474,3537211337588425025,1449617313814519987,11711443167138425620,13204857797125280162,4913729190453741696,4702107669464038931,3466506967486329312,11579804921246685843,161716592785963]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_d_6_1 : List (List Nat) := [[w0,w4,w115,w2,w3],[w214,w0,w4,w2,w3],[w0,w4,w1,w2,w82,w3],[w127,w0,w4,w1,w2,w3],[w36,w0,w4,w1,w2,w21,w3],[w15,w36,w0,w4,w1,w2,w3],[w0,w96,w1,w2,w3],[w31,w0,w13,w1,w2,w3],[w31,w0,w1,w2,w21,w3],[w31,w35,w0,w1,w2,w3],[w31,w15,w0,w1,w2,w3],[w4,w1,w78,w2,w3],[w103,w4,w1,w2,w3],[w0,w4,w13,w2,w21,w3],[w15,w0,w4,w2,w21,w3],[w0,w4,w1,w16,w2,w21,w3],[w0,w4,w1,w2,w179,w21,w3],[w0,w4,w1,w2,w104],[w35,w15,w0,w4,w2,w3],[w15,w0,w246,w1,w2,w3],[w15,w0,w4,w1,w2,w135],[w15,w0,w4,w1,w183,w2],[w0,w4,w1,w183,w2],[w0,w4,w1,w2,w129,w3],[w90,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w74,w3],[w0,w4,w1,w248,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_6_1 : LevelN true s39_T 6 s39_d_6_1 := levelStep_fast (nl := 41) (nx := s39_x_5) (decHints s39_P 615 [121599057714887648,2178124813094216448,16392554958990533563,4692194334282461185,11719078194261897281,4806485613775565267,11706835137041875985,478150458946346,17528855621852670515,16174522632205187792,611933197465158081,5433547689353489928,14698448419795199563,12721922036676779189,816933518970279616,9765867837126956412,1011999026457194635,3129306331672262229,6150603555502941483,13066398183919536971,10016018032507049296,6967320071166581515,123250984824933206,215629526163120718,16815916427958440418,13066387325249006417,3072060841922275264,5917924196225820702,2751228318372867931,2171266415945534494,12834755233338188261,833764843359203568,12287319173898130101,6031364892601853525,11868034208313484555,4155021063911771803,11797911125164243771,11072775516529075771,836139769434192276,801141188549053542,14294956411861577743,7286325682679015016,2604244450014462209,9824338709489857314,3694239369698506600,3716347262684862035,8680357260307371579,4266108569530546840,13306017549147708054,3685143208542221159,154356035]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_d_6 : List (List Nat) := (s39_d_6_0 ++ s39_d_6_1)
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := (LevelN_append s39_l_6_0 s39_l_6_1)
def s39_x_6 := toC16 s39_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_n_6 : 76 = s39_d_6.length := by decide +kernel
def s39_d_7_0 : List (List Nat) := [[w101,w0,w1,w2,w3],[w24,w0,w4,w1,w2,w3],[w0,w4,w1,w41,w2,w3],[w28,w0,w4,w1,w2,w3],[w40,w0,w4,w1,w2,w3],[w20,w0,w4,w1,w2,w3],[w0,w4,w1,w2,w29,w3],[w30,w0,w4,w1,w2,w3],[w39,w0,w4,w1,w2,w3],[w8,w0,w4,w1,w2,w3],[w36,w0,w4,w1,w2,w3],[w31,w0,w1,w2,w3],[w0,w4,w13,w1,w2,w3],[w0,w4,w1,w2,w21,w3],[w35,w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_7_0 : LevelN true s39_T 7 s39_d_7_0 := levelStep_fast (nl := 76) (nx := s39_x_6) (decHints s39_P 917 [1157448090282522760,7694893415108972560,1665793424817015627,15064858613096388737,16226822680119939355,13528903097483125029,16799034906875271937,1301821775389130769,2310365077468950049,121606016231473664,15855249224206717262,14052361148235108352,1736279592640039326,18163332655444203377,5841464696117674465,12848227407382846991,12689994820662002177,11219235860201478913,2893605779553425724,3445854808263758103,2382405302711755810,135672042597982482,8205873625141477808,67854672479750161,1374745849771401489,12689738232050552734,12803763434723275505,12950016851025580976,4504699536455600,85006615745462977,8106620555846438401,5560585585415979120,14250250967267147808,3124419868130099445,9804743075753377840,2382915411654414721,6985946418995138577,1946084305396352481,12689856222872666544,4291151076821637889,8205605925352651549,8138040222140106752,1370224597576785920,15064541922054897920,1084045904549253141,2447626893857063423,9301925839711730443,1229833515889137688,4702671778458046738,1946030144032230369,4292978409416819775,17524129814652860644,17524478058754883411,72079672652018563,16153920656827748368,2275196948208157107,8808890368019809092,3246726703392262222,17734983950100989648,5425542649671589745,1347686804230975062,827854124688262130,2893324339034661353,14640677806945723678,6784988545342915106,12259015569521750505,11574598423385650098,12850215730393318321,12130264546797133141,11684904940577601623,2243400821173435053,2568341050145028506,2821549315072335905,4553741911367785774,17488238017064480350,16533261673409145089,537790758469154]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
def s39_d_7_1 : List (List Nat) := [[w15,w0,w4,w1,w2,w3],[w0,w4,w32,w1,w2,w3],[w47,w0,w4,w1,w2,w3],[w0,w4,w1,w16,w2,w3],[w25,w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_7_1 : LevelN true s39_T 7 s39_d_7_1 := levelStep_fast (nl := 76) (nx := s39_x_6) (decHints s39_P 342 [10139144361080797978,3015963109206898776,5727251907621763618,3082069404892155697,17983912022899733162,9364598485948912193,12822358205444740533,1324873559411757714,2273527223298429442,2173029873615056449,3815149553867645413,2586225226593661474,9471935551106134756,5274622480663999363,4263099490612762178,7085606852443223055,2635329390676197877,10837580409448182756,17344260672987938028,3977213052193569872,7408973789464574008,3684882323362169670,4836376915775955449,4050760485764674382,2180361477950682936,10719070029889889859,2251344497678691195,4848047120670025326,3031854]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
def s39_d_7 : List (List Nat) := (s39_d_7_0 ++ s39_d_7_1)
theorem s39_l_7 : LevelN true s39_T 7 s39_d_7 := (LevelN_append s39_l_7_0 s39_l_7_1)
def s39_x_7 := toC16 s39_d_7
theorem s39_n_7 : 20 = s39_d_7.length := rfl
def s39_d_8 : List (List Nat) := [[w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_8 : LevelN true s39_T 8 s39_d_8 := levelStep_fast (nl := 20) (nx := s39_x_7) (decHints s39_P 32 [15842196469101474536,17032206783739644876,12989156342770025192,79971278]) s39_cfg s39_l_7 s39_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 9 := lowSearch s39_B s39_l_8 (by decide +kernel)

def s40_T : Nat := 6555641199525891072
def s40_R : List Nat := [0,1,2,3,4,5]
def s40_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,10,14),(3,2,10),(4,3,19),(5,4,36)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (3689292519746568192,4,[0,2,3],false) := mkSlice (w := 48) s40_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (9570295239278626,4,[2,4,5],false) := mkSlice (w := 1) s40_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (9838263505978427528,6,[4,5,2,3],false) := mkSlice (w := 3) s40_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_3 : SliceProp true s40_R s40_T (3689292520605548544,6,[5,0,2,3],false) := mkSlice (w := 16) s40_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_4 : SliceProp true s40_R s40_T (2459565876494606882,6,[4,5,2,3],false) := mkSlice (w := 1) s40_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_5 : SliceProp true s40_R s40_T (1085102592571150095,5,[0,4,1,3,5],false) := mkSlice (w := 0) s40_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_6 : SliceProp true s40_R s40_T (4294967295,6,[0,4,1,3,2],false) := mkSlice (w := 0) s40_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_7 : SliceProp true s40_R s40_T (224300372118528,4,[0,2,5],true) := mkSlice (w := 10) s40_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_8 : SliceProp true s40_R s40_T (14757170082422194176,7,[5,0,2,3],false) := mkSlice (w := 18) s40_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_9 : SliceProp true s40_R s40_T (3674937296789962752,4,[5,0,2],false) := mkSlice (w := 24) s40_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_10 : SliceProp true s40_R s40_T (75058848482372,4,[2,5,3],false) := mkSlice (w := 2) s40_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_11 : SliceProp true s40_R s40_T (3674993371027341312,4,[4,2,0],false) := mkSlice (w := 40) s40_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_12 : SliceProp true s40_R s40_T (187647121205930,6,[1,2,5,3],false) := mkSlice (w := 1) s40_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_13 : SliceProp true s40_R s40_T (14757170078986272768,4,[0,2,3],false) := mkSlice (w := 50) s40_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_14 : SliceProp true s40_R s40_T (225176545447116,6,[2,5,3,0],false) := mkSlice (w := 2) s40_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_15 : SliceProp true s40_R s40_T (150117696964744,5,[2,5,3],false) := mkSlice (w := 3) s40_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_16 : SliceProp true s40_R s40_T (14355223815585792,4,[0,2,5],false) := mkSlice (w := 16) s40_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_17 : SliceProp true s40_R s40_T (3689348814741910323,8,[5,4,2,0,3],false) := mkSlice (w := 0) s40_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_18 : SliceProp true s40_R s40_T (14699973484109365248,4,[4,2,0],false) := mkSlice (w := 42) s40_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_19 : SliceProp true s40_R s40_T (14757395258967641292,9,[5,4,0,2,3],false) := mkSlice (w := 2) s40_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_20 : SliceProp true s40_R s40_T (14699973487531969536,6,[2,0,5,4],true) := mkSlice (w := 10) s40_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_21 : SliceProp true s40_R s40_T (93458488382720,4,[2,5,1],false) := mkSlice (w := 8) s40_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_22 : SliceProp true s40_R s40_T (14699749187159851008,4,[2,0,5],true) := mkSlice (w := 26) s40_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_23 : SliceProp true s40_R s40_T (18374966859414961920,8,[5,4,1,0,2],false) := mkSlice (w := 8) s40_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_24 : SliceProp true s40_R s40_T (71777214294589695,6,[0,2,5,4,1],false) := mkSlice (w := 0) s40_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_25 : SliceProp true s40_R s40_T (281470681808895,7,[1,2,5,3,0],false) := mkSlice (w := 0) s40_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_26 : SliceProp true s40_R s40_T (18374686483949813760,6,[5,1,0,2],false) := mkSlice (w := 24) s40_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_27 : SliceProp true s40_R s40_T (12297829382473034410,9,[4,1,5,2,3],false) := mkSlice (w := 1) s40_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_28 : SliceProp true s40_R s40_T (18446462603027742720,9,[5,1,0,2,3],false) := mkSlice (w := 16) s40_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_29 : SliceProp true s40_R s40_T (4919056694140731392,4,[2,5,3],false) := mkSlice (w := 18) s40_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_30 : SliceProp true s40_R s40_T (6124895494649937920,4,[2,5,1],false) := mkSlice (w := 24) s40_B s14_B s14_L (by decide +kernel)
def s40_Z : List SliceD := [(3689292519746568192,4,[0,2,3],false),(9570295239278626,4,[2,4,5],false),(9838263505978427528,6,[4,5,2,3],false),(3689292520605548544,6,[5,0,2,3],false),(2459565876494606882,6,[4,5,2,3],false),(1085102592571150095,5,[0,4,1,3,5],false),(4294967295,6,[0,4,1,3,2],false),(224300372118528,4,[0,2,5],true),(14757170082422194176,7,[5,0,2,3],false),(3674937296789962752,4,[5,0,2],false),(75058848482372,4,[2,5,3],false),(3674993371027341312,4,[4,2,0],false),(187647121205930,6,[1,2,5,3],false),(14757170078986272768,4,[0,2,3],false),(225176545447116,6,[2,5,3,0],false),(150117696964744,5,[2,5,3],false),(14355223815585792,4,[0,2,5],false),(3689348814741910323,8,[5,4,2,0,3],false),(14699973484109365248,4,[4,2,0],false),(14757395258967641292,9,[5,4,0,2,3],false),(14699973487531969536,6,[2,0,5,4],true),(93458488382720,4,[2,5,1],false),(14699749187159851008,4,[2,0,5],true),(18374966859414961920,8,[5,4,1,0,2],false),(71777214294589695,6,[0,2,5,4,1],false),(281470681808895,7,[1,2,5,3,0],false),(18374686483949813760,6,[5,1,0,2],false),(12297829382473034410,9,[4,1,5,2,3],false),(18446462603027742720,9,[5,1,0,2,3],false),(4919056694140731392,4,[2,5,3],false),(6124895494649937920,4,[2,5,1],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_30
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[]),(3,[]),(4,[(2,1,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(4,[(1,0,2),(0,4,1)]),(5,[(0,0,1)]),(0,[]),(6,[(1,2,4)]),(7,[(0,0,1)]),(8,[(2,0,2),(3,4,3)]),(9,[]),(4,[]),(10,[]),(4,[(3,1,2)]),(11,[]),(4,[(2,2,3)]),(11,[(0,0,2)]),(12,[]),(13,[]),(13,[(0,1,2)]),(7,[]),(11,[(2,0,1)]),(14,[]),(14,[(2,0,1)]),(6,[(0,0,1),(2,2,4)]),(8,[]),(15,[(2,0,1)]),(6,[(2,2,4)]),(16,[]),(17,[(2,0,2),(3,5,4)]),(5,[]),(4,[(0,1,2),(1,4,0)]),(15,[]),(18,[]),(19,[(2,0,3),(0,0,3)]),(20,[(0,0,1)]),(20,[(3,0,1)]),(4,[(2,1,2),(1,4,3)]),(21,[(3,0,2)]),(22,[]),(14,[(3,0,1)]),(6,[(0,0,1),(1,2,4)]),(15,[(3,0,1)]),(20,[]),(17,[(0,2,4),(0,0,2)]),(14,[(3,0,1),(3,4,2)]),(2,[(2,1,2),(3,4,3)]),(23,[(3,0,2),(1,5,4)]),(17,[(0,2,4),(2,0,2)]),(15,[(3,0,1),(3,3,2)]),(11,[(3,0,2)]),(2,[(2,1,2),(1,4,3)]),(0,[(2,1,2)]),(17,[]),(19,[]),(14,[(0,0,1)]),(24,[]),(25,[(0,1,2),(1,1,2)]),(12,[(0,1,2),(1,1,2)]),(26,[]),(6,[]),(15,[(0,0,1)]),(4,[(0,1,2),(3,4,0)]),(25,[]),(27,[]),(6,[(0,0,1)]),(6,[(2,1,3)]),(23,[(2,0,4),(0,5,1)]),(21,[]),(17,[(2,0,2)]),(19,[(0,0,3)]),(17,[(0,0,2)]),(19,[(2,0,3)]),(19,[(3,0,3),(2,0,3)]),(17,[(0,0,2),(3,5,1)]),(8,[(0,0,2)]),(28,[(2,1,3),(0,0,3)]),(19,[(2,0,3),(3,5,4)]),(29,[]),(19,[(0,3,4),(2,0,3)]),(19,[(3,3,4),(2,0,3)]),(17,[(0,2,4)]),(19,[(2,0,3),(1,5,4)]),(19,[(0,3,4),(0,0,3)]),(19,[(3,3,4),(0,0,3)]),(19,[(0,0,3),(3,5,1)]),(19,[(0,3,4),(3,5,0)]),(23,[]),(23,[(2,0,4)]),(18,[(2,0,1)]),(25,[(1,1,2)]),(25,[(3,1,2)]),(23,[(2,1,4),(2,0,4)]),(25,[(0,1,2)]),(12,[(0,1,2)]),(12,[(1,1,2)]),(25,[(2,1,2)]),(12,[(2,1,2)]),(12,[(3,1,2)]),(28,[(2,0,3),(3,5,4)]),(23,[(0,0,4)]),(23,[(2,0,4),(0,0,4)]),(28,[(0,0,3),(3,5,1)]),(28,[(0,0,3)]),(23,[(0,0,4),(3,5,1)]),(28,[(1,0,3),(0,0,3)]),(28,[]),(6,[(2,0,3)]),(27,[(2,2,3),(3,5,4)]),(27,[(2,1,3),(1,5,2)]),(28,[(2,1,3),(1,5,0)]),(19,[(3,0,3)]),(23,[(2,2,4)]),(27,[(2,1,3),(0,2,3)]),(27,[(2,1,3),(1,2,3)]),(27,[(2,1,3),(3,2,3)]),(27,[(2,1,3),(2,2,3)]),(28,[(2,1,3),(2,0,3)]),(27,[(2,1,2),(1,5,3)]),(28,[(3,0,1),(1,5,3)]),(23,[(3,0,2)]),(27,[(2,1,2),(0,2,3)]),(28,[(3,0,1),(0,0,3)]),(27,[(2,1,2),(1,2,3)]),(27,[(2,1,2),(3,2,3)]),(27,[(2,1,2),(2,2,3)]),(28,[(3,0,1),(2,0,3)]),(19,[(3,3,4),(0,3,4)]),(19,[(0,3,4),(3,5,1)]),(23,[(2,1,4)]),(19,[(0,0,4),(0,5,3)]),(27,[(0,3,4),(1,5,2)]),(28,[(0,3,4),(3,5,0)]),(27,[(0,3,4),(3,5,2)]),(27,[(0,2,3)]),(27,[(0,2,3),(0,3,4)]),(28,[(0,3,4),(0,0,3)]),(27,[(1,2,3),(0,3,4)]),(27,[(1,2,3)]),(28,[(1,0,3),(0,3,4)]),(27,[(3,2,3)]),(27,[(3,2,3),(0,3,4)]),(27,[(2,2,3),(0,3,4)]),(27,[(2,2,3)]),(28,[(2,0,3),(0,3,4)]),(28,[(2,0,3)]),(19,[(3,0,4),(0,3,4)]),(19,[(0,0,4),(2,5,3)]),(27,[(3,3,4),(1,5,2)]),(19,[(3,3,4),(3,5,0)]),(27,[(3,3,4),(3,5,2)]),(28,[(3,3,4),(3,5,0)]),(27,[(0,2,3),(3,3,4)]),(28,[(3,3,4),(0,0,3)]),(27,[(1,2,3),(3,3,4)]),(27,[(3,2,3),(3,3,4)]),(27,[(2,2,3),(3,3,4)]),(28,[(3,3,4),(2,0,3)]),(27,[(0,2,3),(3,5,1)]),(27,[(0,2,3),(3,2,3)]),(19,[(0,0,3),(1,0,3)]),(27,[(0,2,3),(3,5,4)]),(19,[(0,0,3),(3,5,4)]),(28,[(0,0,3),(3,5,4)]),(27,[(0,2,3),(3,5,0)]),(27,[(2,2,3),(0,2,3)]),(28,[(2,0,3),(0,0,3)]),(27,[(1,2,3),(0,2,3)]),(27,[(0,2,3),(3,2,4)]),(19,[(3,0,4),(0,0,3)]),(27,[(1,2,3),(3,5,1)]),(27,[(3,2,3),(1,2,3)]),(27,[(1,2,3),(2,2,3)]),(27,[(3,2,3),(3,5,1)]),(27,[(2,2,3),(3,2,3)]),(28,[(3,0,3),(2,0,3)]),(27,[(2,2,3),(3,5,1)]),(28,[(2,0,3),(3,5,1)]),(27,[(2,2,3),(1,5,4)]),(28,[(2,0,3),(1,5,4)]),(27,[(2,2,3),(3,2,4)]),(27,[(0,2,4),(1,5,3)]),(28,[(0,0,4),(1,5,3)]),(27,[(0,2,4),(3,5,3)]),(28,[(0,0,4),(3,5,3)]),(28,[(3,0,4),(3,5,2)]),(30,[]),(19,[(3,0,4),(3,5,2)]),(27,[(3,2,4),(1,5,3)]),(28,[(3,0,4),(1,5,3)]),(19,[(3,0,4),(1,5,3)]),(27,[(3,2,4),(3,5,3)]),(28,[(3,0,4),(3,5,3)]),(19,[(3,0,4),(3,5,3)]),(27,[(2,1,3)]),(28,[(2,1,3)]),(27,[(2,1,2)]),(28,[(3,0,1)]),(27,[(0,3,4)]),(19,[(0,3,4)]),(28,[(0,3,4)]),(27,[(3,3,4)]),(19,[(3,3,4)]),(28,[(3,3,4)]),(19,[(1,0,3)]),(28,[(1,0,3)]),(28,[(3,0,3)]),(27,[(0,2,4)]),(19,[(0,0,4)]),(28,[(0,0,4)]),(27,[(3,2,4)]),(28,[(3,0,4)]),(19,[(3,0,4)])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[10,11,19,21,23,26,27,37,38,44,46,49,51,52,54,55,57,59,62],[2,3,5,6,7,8,9,12,13,14,17,18,20,22,24,25,29,30,31,32,33,35,40,41,42,45,47,50,56,63])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [1024,2048,524288,2097152,8388608,67108864,134217728,137438953472,274877906944,17592186044416,70368744177664,562949953421312,2251799813685248,4503599627370496,18014398509481984,36028797018963968,144115188075855872,576460752303423488,4611686018427387904]
def s40_QM : List Nat := [4,8,32,64,128,256,512,4096,8192,16384,131072,262144,1048576,4194304,16777216,33554432,536870912,1073741824,2147483648,4294967296,8589934592,34359738368,1099511627776,2199023255552,4398046511104,35184372088832,140737488355328,1125899906842624,72057594037927936,9223372036854775808]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 216 216 1073741823 19 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[1,17,63,59,9,31,46,25,90,36,33,62,56,66,15,14],[57,13,71,35,20,30,3,28,109,91,67,75,23,80,24,73],[50,0,146,111,137,48,69,21,102,103,141,81,37,170,10,12],[143,8,72,74,106,177,5,4,18,76,116,119,217,94,96,6],[270,291,167,216,218,219,235,43,148,221,234,249,252,267,124,168],[226,227,229,19,82,93,115,121,128,179,181,220,223,224,231,232],[236,238,268,299,58,348,191,204,213,222,225,228,233,237,239,245],[248,250,260,266,271,273,274,278,282,292,298,64,77,83,123,161],[197,199,201,16,240,241,243,244,251,253,261,265,269,272,283,287],[311,317,334,112,114,163,175,230,242,246,26,254,40,255,257,258],[262,264,279,280,281,286,290,296,297,300,336,363,78,79,108,122],[127,155,159,194,210,247,256,275,284,285,288,289,294,295,301,312],[314,60,331,361,365,366,394,414,89,110,117,120,126,145,162,164],[173,2,22,27,276,293,305,306,307,308,313,316,318,319,321,324],[325,326,332,335,338,339,342,346,347,355,356,357,358,359,360,364],[367,368,380,381,403,410,412,421,87,88,95,99,105,107,135,153],[157,158,184,192,198,200,203,32,42,259,263]]
def s40_d_3 : List (List Nat) := [[w184,w50,w2,w11],[w185,w50,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 0 []) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide +kernel)
def s40_x_3 := toC16 s40_d_3
theorem s40_n_3 : 2 = s40_d_3.length := rfl
def s40_d_4 : List (List Nat) := [[w24,w50,w2,w5,w22],[w53,w8,w12,w1,w22],[w53,w8,w57,w1,w2],[w6,w152,w12,w1,w22],[w83,w24,w8,w12,w5],[w0,w10,w50,w2,w11],[w386,w23,w9,w1,w3],[w153,w0,w23,w1,w3],[w0,w23,w9,w1,w387],[w154,w8,w23,w10,w5],[w155,w8,w23,w1,w5],[w97,w8,w84,w23,w1],[w8,w388,w23,w1,w5],[w389,w186,w23,w1,w5],[w390,w186,w23,w1,w5],[w45,w154,w8,w10,w5],[w45,w155,w8,w1,w5],[w184,w8,w9,w2,w11],[w34,w24,w50,w2,w11],[w34,w64,w1,w50,w2],[w187,w4,w50,w2,w11],[w15,w20,w4,w50,w11],[w7,w8,w128,w4,w5],[w24,w8,w57,w2,w11],[w8,w64,w57,w1,w2],[w185,w8,w9,w2,w11],[w58,w24,w50,w2,w11],[w58,w64,w1,w50,w2],[w7,w251,w8,w4,w1],[w7,w152,w4,w12,w1],[w153,w46,w0,w12,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 2) (nx := s40_x_3) (decHints s40_P 5 [4768648517914476]) s40_cfg s40_l_3 s40_n_3 rfl (by decide +kernel)
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 31 = s40_d_4.length := rfl
def s40_d_5_0 : List (List Nat) := [[w6,w37,w0,w1,w2,w22],[w24,w8,w9,w2,w5,w22],[w0,w1,w50,w2,w5,w22],[w24,w8,w1,w2,w22,w11],[w391,w8,w0,w1,w2,w22],[w53,w8,w1,w2,w5,w22],[w6,w24,w8,w2,w5,w22],[w53,w0,w12,w1,w3,w22],[w53,w0,w57,w1,w2,w3],[w6,w53,w8,w1,w2,w22],[w6,w8,w0,w1,w48,w22],[w43,w6,w0,w1,w48,w22],[w6,w46,w0,w1,w2,w22],[w0,w12,w116,w1,w3,w22],[w0,w12,w57,w1,w3,w22],[w6,w8,w0,w12,w1,w22],[w43,w6,w0,w12,w1,w22],[w6,w0,w12,w1,w156,w22],[w6,w46,w0,w12,w1,w22],[w0,w116,w57,w1,w2,w3],[w6,w8,w0,w57,w1,w2],[w43,w6,w0,w57,w1,w2],[w6,w24,w8,w1,w2,w22],[w6,w20,w8,w1,w2,w22],[w0,w252,w1,w2,w3,w22],[w8,w0,w252,w1,w2,w22],[w392,w8,w0,w1,w2,w22],[w6,w8,w253,w1,w2,w22],[w0,w1,w50,w107,w2,w5],[w6,w8,w0,w1,w107,w2],[w14,w6,w0,w1,w50,w2],[w14,w0,w1,w50,w2,w11],[w14,w7,w8,w0,w1,w2],[w7,w153,w0,w1,w2,w3],[w83,w7,w0,w1,w2,w3],[w14,w7,w0,w12,w1,w3],[w17,w83,w0,w12,w1,w3],[w393,w6,w8,w0,w1,w2],[w14,w6,w24,w8,w48,w5],[w14,w53,w8,w12,w1,w5],[w83,w24,w0,w12,w3,w5],[w14,w6,w24,w8,w12,w5],[w28,w83,w0,w12,w3,w5],[w83,w8,w0,w12,w1,w5],[w83,w0,w12,w49,w3,w5],[w14,w6,w152,w12,w1,w5],[w83,w46,w0,w12,w1,w5],[w45,w37,w0,w1,w10,w5],[w27,w0,w13,w10,w2,w5],[w15,w27,w0,w10,w2,w5],[w0,w1,w10,w50,w2,w5],[w8,w0,w9,w10,w2,w11],[w27,w0,w23,w1,w10,w5],[w45,w27,w0,w1,w10,w5],[w7,w0,w1,w10,w2,w3],[w0,w23,w9,w10,w3,w11],[w0,w23,w9,w1,w3,w117],[w24,w8,w10,w2,w5,w11],[w8,w64,w1,w10,w2,w5],[w66,w8,w10,w2,w5,w11],[w0,w10,w254,w3,w5,w11],[w394,w8,w0,w10,w2,w11],[w8,w0,w23,w10,w5,w11],[w118,w0,w23,w10,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_5_0 : LevelN true s40_T 5 s40_d_5_0 := levelStep_fast (nl := 31) (nx := s40_x_4) (decHints s40_P 48 [14829715310568767728,16181698510300712893,1143015251841265,15264621554806751455,13232558278970867,1133507127399469103,13020521231301992702,3]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5_1 : List (List Nat) := [[w8,w119,w1,w10,w2,w5],[w17,w24,w8,w10,w2,w5],[w17,w8,w84,w1,w10,w2],[w17,w0,w10,w188,w2,w3],[w17,w66,w8,w10,w2,w5],[w17,w0,w10,w254,w3,w5],[w17,w8,w0,w23,w10,w5],[w17,w118,w0,w23,w10,w5],[w45,w118,w0,w1,w10,w5],[w24,w8,w23,w1,w10,w5],[w28,w66,w23,w1,w3,w5],[w120,w66,w23,w1,w3,w5],[w66,w8,w23,w1,w10,w5],[w66,w8,w23,w1,w3,w5],[w66,w8,w23,w1,w5],[w66,w84,w23,w1,w3,w5],[w8,w84,w23,w1,w10,w5],[w97,w8,w0,w23,w1,w5],[w0,w23,w10,w188,w3,w5],[w154,w0,w23,w10,w3,w5],[w155,w0,w23,w1,w3,w5],[w97,w84,w0,w23,w1,w3],[w186,w23,w1,w10,w5],[w97,w118,w0,w23,w1,w5],[w97,w60,w0,w23,w1,w3],[w45,w24,w8,w1,w10,w5],[w45,w66,w8,w1,w10,w5],[w45,w395,w8,w1,w10,w5],[w45,w8,w84,w1,w10,w5],[w45,w0,w10,w188,w3,w5],[w45,w154,w0,w10,w3,w5],[w45,w155,w0,w1,w3,w5],[w27,w0,w157,w1,w2,w5],[w184,w0,w9,w2,w3,w11],[w34,w24,w8,w9,w2,w11],[w34,w0,w1,w50,w2,w11],[w34,w8,w64,w9,w1,w2],[w34,w7,w8,w0,w1,w2],[w34,w17,w53,w8,w1,w2],[w37,w0,w396,w1,w2,w5],[w97,w37,w60,w0,w1,w2],[w0,w4,w1,w50,w2,w108],[w0,w4,w13,w50,w2,w11],[w54,w397,w0,w9,w1,w3],[w6,w20,w8,w4,w1,w79],[w187,w8,w4,w9,w2,w11],[w15,w20,w8,w4,w9,w11],[w15,w0,w4,w50,w2,w11],[w15,w189,w4,w9,w2,w11],[w109,w61,w20,w1,w2,w5],[w61,w0,w1,w50,w2,w11],[w61,w7,w8,w0,w1,w2],[w109,w68,w20,w4,w1,w5],[w0,w4,w1,w50,w2,w11],[w109,w7,w0,w4,w1,w2],[w7,w139,w0,w4,w1,w2],[w27,w7,w0,w1,w2,w117],[w27,w153,w0,w1,w2,w11],[w27,w0,w57,w1,w2,w11],[w58,w27,w7,w0,w1,w2],[w27,w7,w0,w121,w1,w2],[w27,w7,w0,w122,w1,w2],[w7,w24,w8,w4,w2,w5],[w7,w0,w4,w181,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_5_1 : LevelN true s40_T 5 s40_d_5_1 := levelStep_fast (nl := 31) (nx := s40_x_4) (decHints s40_P 51 [17505806215871248463,18388023488060454175,7710176166131670865,3401045500598578176,1436999312888267252,13479186819272736527,4562975726268503763,114931410]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5_2 : List (List Nat) := [[w7,w0,w128,w4,w3,w5],[w7,w0,w398,w4,w2,w5],[w7,w40,w8,w4,w2,w5],[w7,w8,w0,w1,w2,w75],[w7,w0,w57,w1,w2,w3],[w24,w0,w57,w2,w3,w11],[w28,w0,w57,w2,w3,w11],[w8,w0,w57,w1,w2,w11],[w64,w0,w57,w1,w2,w3],[w185,w0,w9,w2,w3,w11],[w58,w24,w8,w9,w2,w11],[w58,w28,w64,w9,w2,w3],[w58,w0,w1,w50,w2,w11],[w58,w8,w64,w9,w1,w2],[w58,w7,w8,w0,w1,w2],[w7,w0,w4,w1,w399,w2],[w7,w0,w4,w1,w50,w2],[w7,w8,w0,w1,w255,w2],[w7,w0,w4,w1,w400,w2],[w7,w189,w0,w4,w1,w2],[w7,w189,w4,w1,w2],[w7,w24,w8,w4,w2,w11],[w7,w8,w64,w4,w1,w2],[w7,w256,w8,w4,w1,w2],[w7,w8,w0,w1,w2,w117],[w7,w251,w0,w4,w1,w3],[w7,w401,w0,w4,w1,w2],[w7,w8,w158,w4,w1,w2],[w7,w0,w257,w4,w1,w2],[w7,w0,w4,w1,w258,w3],[w7,w0,w4,w1,w259,w2],[w7,w159,w8,w4,w1,w2],[w7,w8,w0,w121,w1,w2],[w7,w8,w0,w122,w1,w2],[w7,w402,w0,w4,w1,w2],[w7,w0,w4,w1,w181,w2],[w7,w20,w8,w4,w1,w2],[w7,w0,w403,w4,w1,w2],[w7,w39,w8,w4,w1,w2],[w7,w8,w0,w1,w26,w2],[w7,w8,w0,w4,w1,w2],[w7,w8,w158,w4,w2,w5],[w7,w0,w257,w4,w2,w5],[w7,w0,w4,w258,w3,w5],[w7,w0,w4,w259,w2,w5],[w7,w159,w8,w4,w2,w5],[w67,w4,w1,w404,w2,w5],[w83,w0,w9,w49,w2,w3],[w8,w64,w4,w12,w1,w5],[w7,w0,w98,w12,w1,w3],[w7,w8,w0,w98,w1,w2],[w8,w119,w4,w12,w1,w5],[w17,w8,w0,w12,w1,w75],[w17,w46,w0,w12,w1,w75],[w7,w0,w140,w12,w1,w3],[w7,w8,w260,w4,w1,w2],[w7,w405,w0,w4,w1,w2],[w7,w8,w119,w4,w1,w2],[w7,w8,w0,w140,w1,w2],[w7,w8,w261,w4,w1,w2],[w7,w0,w406,w4,w1,w2],[w7,w53,w8,w4,w1,w2],[w7,w8,w0,w80,w1,w2],[w7,w8,w0,w62,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_5_2 : LevelN true s40_T 5 s40_d_5_2 := levelStep_fast (nl := 31) (nx := s40_x_4) (decHints s40_P 25 [17964634558437717551,1141085535284645780,14720947308280665598,65717232684228]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5_3 : List (List Nat) := [[w7,w8,w0,w4,w1,w48],[w43,w7,w0,w4,w1,w48],[w7,w46,w0,w4,w1,w2],[w7,w0,w121,w12,w1,w3],[w7,w0,w122,w12,w1,w3],[w7,w8,w0,w4,w12,w1],[w43,w7,w0,w4,w12,w1],[w7,w0,w12,w1,w26,w3],[w7,w0,w4,w12,w1,w156],[w7,w46,w0,w4,w12,w1],[w17,w53,w8,w62,w1,w2],[w17,w53,w8,w4,w12,w1],[w17,w8,w0,w80,w12,w1],[w17,w46,w0,w80,w12,w1],[w17,w6,w152,w4,w12,w1],[w24,w8,w62,w1,w48,w5],[w8,w0,w1,w10,w48,w5],[w262,w53,w4,w12,w1,w5],[w97,w6,w46,w0,w12,w1],[w97,w46,w0,w12,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_5_3 : LevelN true s40_T 5 s40_d_5_3 := levelStep_fast (nl := 31) (nx := s40_x_4) (decHints s40_P 5 [8134151039611967]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5 : List (List Nat) := ((s40_d_5_0 ++ s40_d_5_1) ++ (s40_d_5_2 ++ s40_d_5_3))
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := (LevelN_append (LevelN_append s40_l_5_0 s40_l_5_1) (LevelN_append s40_l_5_2 s40_l_5_3))
def s40_x_5 := toC16 s40_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_n_5 : 212 = s40_d_5.length := by decide +kernel
def s40_d_6_0 : List (List Nat) := [[w37,w0,w1,w2,w5,w22],[w60,w0,w1,w2,w3,w22],[w6,w0,w13,w1,w2,w3,w22],[w15,w6,w0,w1,w2,w3,w22],[w160,w0,w1,w2,w3,w5,w22],[w24,w0,w9,w2,w3,w5,w22],[w28,w0,w9,w2,w3,w5,w22],[w8,w0,w9,w1,w2,w5,w22],[w27,w0,w1,w2,w5,w22],[w24,w0,w1,w2,w3,w22,w11],[w28,w0,w1,w2,w3,w22,w11],[w8,w0,w1,w2,w22,w11],[w53,w0,w1,w2,w3,w5,w22],[w0,w12,w1,w3,w5,w22],[w6,w24,w0,w2,w3,w5,w22],[w28,w6,w0,w2,w3,w5,w22],[w6,w8,w0,w1,w2,w5,w22],[w6,w53,w0,w1,w2,w3,w22],[w6,w0,w1,w48,w3,w22],[w6,w0,w12,w1,w2,w3,w22],[w6,w0,w12,w1,w3,w22],[w0,w12,w1,w3,w22],[w6,w0,w116,w1,w2,w3,w22],[w6,w0,w57,w1,w2,w3,w22],[w6,w0,w57,w1,w2,w3],[w6,w24,w0,w1,w2,w3,w22],[w28,w6,w0,w1,w2,w3,w22],[w6,w20,w0,w1,w2,w3,w22],[w6,w8,w0,w1,w2,w3,w22],[w6,w8,w0,w1,w2,w22],[w43,w6,w0,w1,w2,w22],[w6,w253,w0,w1,w2,w3,w22],[w6,w0,w32,w1,w2,w3,w22],[w47,w6,w0,w1,w2,w3,w22],[w6,w0,w1,w16,w2,w3,w22],[w0,w1,w49,w2,w3,w22],[w14,w6,w37,w0,w1,w2,w5],[w14,w15,w27,w0,w1,w2,w5],[w160,w0,w1,w107,w2,w3,w5],[w28,w0,w9,w107,w2,w3,w5],[w8,w0,w9,w1,w107,w2,w5],[w27,w0,w1,w107,w2,w5],[w14,w68,w27,w0,w1,w2,w5],[w109,w14,w0,w9,w1,w2,w5],[w14,w139,w0,w9,w1,w2,w5],[w28,w14,w27,w0,w9,w2,w5],[w28,w14,w6,w0,w9,w2,w3],[w14,w6,w8,w0,w9,w1,w2],[w43,w14,w6,w0,w9,w1,w2],[w14,w47,w6,w0,w9,w2,w3],[w28,w14,w0,w9,w2,w3,w11],[w14,w8,w0,w9,w1,w2,w11],[w14,w7,w0,w1,w2,w3],[w14,w6,w7,w0,w1,w2,w3],[w17,w14,w6,w0,w12,w1,w3],[w17,w14,w6,w8,w0,w1,w2],[w14,w6,w24,w0,w48,w3,w5],[w28,w14,w6,w0,w48,w3,w5],[w14,w6,w8,w0,w1,w48,w5],[w43,w14,w6,w0,w1,w48,w5],[w14,w6,w0,w32,w48,w3,w5],[w14,w47,w6,w0,w48,w3,w5],[w14,w6,w46,w0,w1,w2,w5],[w14,w53,w0,w12,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_6_0 : LevelN true s40_T 6 s40_d_6_0 := levelStep_fast (nl := 212) (nx := s40_x_5) (decHints s40_P 299 [16888530681674752,2268567716237329,11486977371659812703,15064342334644654326,8841921826484341948,3405928649927707319,4486728179587719408,16204227113311536333,14988513557915703995,2297104897524248347,1365942579558857992,17414014218410324527,48136567810039633,18065942883023589679,16208720312914882501,2187851193787502831,2520534057971939103,2591029597624250849,13352948526165722127,4968311366665696266,4953206355976475120,5538107909541254703,2589574387291145421,1159923560988261636,128369112404525057,15841587568124579679,8633697351112064182,4320625640530528972,13311717720771751307,14752885137751098355,17947128142890903548,17572288259015570515,7065573045186928596,7718069112070410351,17325076328304014623,534551887460920284,42817317617727]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_1 : List (List Nat) := [[w14,w0,w12,w116,w1,w3,w5],[w14,w6,w24,w0,w12,w3,w5],[w28,w14,w6,w0,w12,w3,w5],[w14,w6,w8,w0,w12,w1,w5],[w43,w14,w6,w0,w12,w1,w5],[w14,w6,w0,w12,w49,w3,w5],[w14,w6,w0,w12,w1,w156,w5],[w14,w6,w46,w0,w12,w1,w5],[w14,w6,w0,w12,w32,w3,w5],[w14,w47,w6,w0,w12,w3,w5],[w37,w0,w1,w10,w2,w5],[w0,w13,w9,w10,w2,w3,w5],[w15,w0,w9,w10,w2,w3,w5],[w160,w0,w1,w10,w2,w3,w5],[w8,w0,w9,w1,w10,w2,w5],[w43,w0,w9,w1,w10,w2,w5],[w263,w0,w9,w1,w10,w2,w3],[w27,w0,w1,w10,w2,w5],[w0,w9,w1,w10,w2,w3,w11],[w0,w9,w10,w2,w3,w11],[w0,w23,w9,w1,w10,w3,w5],[w45,w0,w9,w1,w10,w3,w5],[w264,w0,w9,w1,w10,w2,w3],[w24,w0,w10,w2,w3,w5,w11],[w28,w0,w10,w2,w3,w5,w11],[w8,w0,w1,w10,w2,w5,w11],[w64,w0,w1,w10,w2,w3,w5],[w0,w23,w1,w10,w3,w5,w11],[w66,w0,w10,w2,w3,w5,w11],[w120,w0,w10,w2,w3,w5,w11],[w8,w0,w10,w2,w5,w11],[w0,w23,w10,w3,w5,w11],[w119,w0,w1,w10,w2,w3,w5],[w17,w24,w0,w10,w2,w3,w5],[w17,w28,w0,w10,w2,w3,w5],[w17,w8,w0,w1,w10,w2,w5],[w17,w84,w0,w1,w10,w2,w3],[w17,w0,w23,w1,w10,w3,w5],[w17,w66,w0,w10,w2,w3,w5],[w17,w120,w0,w10,w2,w3,w5],[w17,w8,w0,w10,w2,w5],[w17,w0,w23,w10,w3,w5],[w118,w0,w1,w10,w2,w5],[w24,w0,w23,w1,w10,w3,w5],[w28,w0,w23,w1,w10,w3,w5],[w66,w0,w23,w1,w10,w3,w5],[w66,w0,w23,w1,w3,w5],[w120,w0,w23,w1,w10,w3,w5],[w120,w0,w23,w1,w3,w5],[w8,w0,w23,w1,w10,w3,w5],[w8,w0,w23,w1,w10,w5],[w43,w0,w23,w1,w10,w5],[w84,w0,w23,w1,w10,w3,w5],[w263,w0,w23,w1,w10,w3,w5],[w0,w23,w1,w10,w407,w5],[w118,w0,w23,w1,w10,w5],[w0,w23,w1,w10,w3,w5,w408],[w60,w0,w23,w1,w10,w3,w5],[w0,w23,w32,w1,w10,w3,w5],[w47,w0,w23,w1,w10,w3,w5],[w0,w23,w190,w1,w10,w3,w5],[w0,w23,w190,w1,w3,w5],[w191,w0,w23,w1,w10,w3,w5],[w191,w0,w23,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_6_1 : LevelN true s40_T 6 s40_d_6_1 := levelStep_fast (nl := 212) (nx := s40_x_5) (decHints s40_P 422 [17074394147818305311,347743762940703472,1436733014191551535,5556580955310739307,17310777167341159757,7418843318717216764,13904933925134819153,18209392558562091231,7634950794455867169,429653155833052175,17658351867110305604,1266621165544215585,17777416780805254993,5421518387459854613,4909474153867835967,13492585927063587787,1846225704049546227,9174146850885421885,14119317274475053308,17600072517926647839,10660028493121809603,17419161976727212033,5735048082501647766,1008031392672830456,9159156011565388274,5753333010556339278,585370044696855032,1255561950669102864,14106083639897120620,13182036723619561219,14610486848330359024,1799925872543662362,1108150340311748352,2162038754221546758,1597231138319532,10368394652326866092,14118800026876964865,16164826462597470831,17883780865595541170,4106279182113116941,12889550751826706705,14322949601635599622,69791363642707974,14271662987118245743,6635422291594513909,18071473798650016223,1250522965224473357,1007340415929207493,16549621812235168579,2753]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_2 : List (List Nat) := [[w0,w23,w1,w10,w265,w3,w5],[w264,w0,w23,w1,w10,w3,w5],[w45,w24,w0,w1,w10,w3,w5],[w45,w28,w0,w1,w10,w3,w5],[w45,w66,w0,w1,w10,w3,w5],[w45,w120,w0,w1,w10,w3,w5],[w45,w8,w0,w1,w10,w3,w5],[w45,w8,w0,w1,w10,w5],[w43,w45,w0,w1,w10,w5],[w45,w84,w0,w1,w10,w3,w5],[w45,w0,w32,w1,w10,w3,w5],[w45,w47,w0,w1,w10,w3,w5],[w45,w0,w190,w1,w10,w3,w5],[w45,w191,w0,w1,w10,w3,w5],[w45,w0,w1,w10,w265,w3,w5],[w67,w1,w10,w2,w3,w5],[w0,w1,w10,w49,w2,w3,w5],[w0,w70,w1,w10,w2,w3,w5],[w0,w409,w1,w10,w2,w3,w5],[w0,w1,w10,w2,w81,w5],[w0,w157,w9,w1,w2,w3,w5],[w6,w0,w157,w1,w2,w3,w5],[w34,w37,w0,w9,w1,w2,w5],[w34,w6,w37,w0,w1,w2,w5],[w34,w27,w0,w13,w1,w2,w5],[w34,w15,w27,w0,w1,w2,w5],[w34,w24,w0,w9,w2,w3,w11],[w34,w28,w0,w9,w2,w3,w11],[w34,w8,w0,w9,w1,w2,w11],[w34,w64,w0,w9,w1,w2,w3],[w34,w7,w0,w1,w2,w3],[w34,w17,w53,w0,w1,w2,w3],[w34,w17,w6,w8,w0,w1,w2],[w0,w70,w410,w1,w2,w3,w5],[w37,w0,w1,w2,w5,w192],[w60,w0,w1,w2,w3,w192],[w141,w6,w37,w0,w1,w2,w5],[w6,w0,w4,w13,w1,w3,w79],[w15,w6,w0,w13,w26,w3,w5],[w37,w60,w0,w411,w1,w2,w5],[w37,w60,w0,w1,w26,w2,w5],[w37,w60,w0,w1,w2,w5,w75],[w6,w37,w0,w13,w26,w2,w5],[w37,w0,w4,w9,w2,w11],[w6,w37,w0,w62,w1,w2,w5],[w6,w37,w0,w4,w12,w1,w5],[w28,w0,w4,w9,w2,w3,w108],[w8,w0,w4,w9,w1,w2,w108],[w17,w60,w8,w0,w4,w1,w2],[w17,w43,w60,w0,w4,w1,w2],[w54,w27,w0,w4,w13,w1,w5],[w103,w0,w4,w9,w2,w3,w11],[w8,w0,w4,w13,w9,w2,w11],[w43,w0,w4,w13,w9,w2,w11],[w54,w0,w13,w9,w1,w3,w75],[w0,w80,w13,w12,w1,w3,w5],[w6,w0,w13,w12,w26,w3,w5],[w0,w13,w1,w49,w26,w3,w5],[w0,w13,w1,w49,w3,w5,w75],[w6,w0,w4,w12,w1,w3,w79],[w6,w0,w4,w412,w1,w2,w3],[w6,w20,w0,w4,w1,w3,w79],[w6,w8,w0,w4,w1,w2,w79],[w15,w6,w0,w85,w26,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_6_2 : LevelN true s40_T 6 s40_d_6_2 := levelStep_fast (nl := 212) (nx := s40_x_5) (decHints s40_P 209 [11457628117844893292,15969726255311134475,14555031048479768589,14420387399888445405,3521584040116662721,5989222145447890421,16858485659171959263,14948306943500824145,12948131597132815613,6155865094099443203,10326871985949708305,10589026347081184788,429930379366428700,10354652894000119711,1225525603006876405,17415203457493717233,536456237654892480,10462354636621807676,296657217799590038,5562191181661716480,12395796495457307300,7561739516688134320,3256348190439241359,7038085860286480863,5399898354590559760]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_3 : List (List Nat) := [[w8,w0,w4,w1,w85,w2,w11],[w43,w0,w4,w1,w85,w2,w11],[w61,w15,w27,w0,w1,w2,w5],[w15,w27,w0,w9,w26,w2,w5],[w15,w27,w0,w4,w9,w2,w11],[w15,w6,w0,w9,w26,w2,w3],[w15,w7,w0,w4,w1,w2,w3],[w413,w0,w4,w9,w2,w3,w11],[w187,w0,w4,w9,w2,w3,w11],[w15,w20,w0,w4,w9,w3,w11],[w15,w8,w0,w4,w9,w2,w11],[w43,w15,w0,w4,w9,w2,w11],[w15,w0,w4,w9,w2,w266,w11],[w15,w7,w0,w4,w9,w2,w3],[w15,w0,w80,w12,w1,w3,w5],[w15,w6,w0,w12,w26,w3,w5],[w109,w61,w0,w1,w2,w5],[w61,w139,w0,w1,w2,w5],[w61,w27,w0,w193,w1,w2,w5],[w28,w61,w27,w0,w1,w2,w5],[w61,w27,w20,w0,w1,w2,w5],[w28,w61,w0,w9,w2,w3,w11],[w61,w8,w0,w9,w1,w2,w11],[w61,w7,w0,w1,w2,w3],[w109,w68,w0,w4,w1,w2,w5],[w68,w139,w0,w4,w1,w2,w5],[w68,w27,w0,w4,w193,w1,w5],[w68,w27,w20,w0,w4,w1,w5],[w68,w27,w0,w1,w26,w2,w5],[w68,w7,w0,w4,w1,w2,w3],[w109,w0,w4,w9,w1,w2,w11],[w139,w0,w4,w9,w1,w2,w11],[w28,w27,w0,w4,w9,w2,w11],[w27,w0,w9,w1,w2,w11,w117],[w58,w27,w0,w9,w1,w2,w11],[w27,w7,w0,w4,w1,w2,w11],[w27,w7,w0,w4,w1,w2],[w27,w0,w4,w1,w49,w2,w5],[w7,w24,w0,w4,w2,w3,w5],[w7,w0,w4,w41,w2,w3,w5],[w28,w7,w0,w4,w2,w3,w5],[w7,w40,w0,w4,w2,w3,w5],[w7,w8,w0,w4,w1,w2,w5],[w7,w0,w1,w2,w3,w75],[w0,w9,w57,w1,w2,w3,w11],[w0,w57,w1,w2,w3,w11],[w58,w24,w0,w9,w2,w3,w11],[w58,w28,w0,w9,w2,w3,w11],[w58,w8,w0,w9,w1,w2,w11],[w58,w64,w0,w9,w1,w2,w3],[w58,w7,w0,w9,w1,w2,w3],[w58,w7,w0,w1,w2,w3],[w7,w0,w9,w1,w2,w3,w117],[w7,w0,w121,w9,w1,w2,w3],[w7,w0,w122,w9,w1,w2,w3],[w7,w0,w4,w1,w414,w2,w3],[w160,w7,w0,w4,w1,w2,w3],[w28,w7,w0,w4,w9,w2,w3],[w7,w8,w0,w4,w9,w1,w2],[w43,w7,w0,w4,w9,w1,w2],[w7,w0,w1,w255,w2,w3],[w7,w0,w4,w1,w2,w266],[w27,w7,w0,w4,w1,w2,w3],[w47,w7,w0,w4,w9,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_6_3 : LevelN true s40_T 6 s40_d_6_3 := levelStep_fast (nl := 212) (nx := s40_x_5) (decHints s40_P 189 [12642762994983040431,17955580312583151094,17785250476782014212,358211014086483716,16110534723093328359,10311290549200935489,8861310243816840007,17796166848742244831,18063724366246531551,4980410195423965174,16121463426745979359,16089199687295453009,17635167876961737041,14141548313328791482,12617449057803939660,11743610197426245965,17662552941218045425,4904880628929273332,18253616050793955755,5899692414894810653,17347626199940014591,11741095244331081499,13785783450032862269,12690891618706191425,17599251709159144650,4320207634124854557,2159352364667426655,11297437595254703270,5531621830529338561,30]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_4 : List (List Nat) := [[w7,w24,w0,w4,w2,w3,w11],[w28,w7,w0,w4,w2,w3,w11],[w7,w8,w0,w4,w1,w2,w11],[w7,w64,w0,w4,w1,w2,w3],[w7,w256,w0,w4,w1,w2,w3],[w7,w0,w1,w2,w3,w117],[w267,w7,w0,w4,w1,w2,w3],[w7,w0,w158,w4,w1,w2,w3],[w268,w7,w0,w4,w1,w2,w3],[w7,w159,w0,w4,w1,w2,w3],[w7,w0,w121,w1,w2,w3],[w7,w0,w122,w1,w2,w3],[w415,w7,w0,w4,w1,w2,w3],[w7,w0,w4,w416,w1,w2,w3],[w417,w7,w0,w4,w1,w2,w3],[w7,w0,w4,w418,w1,w2,w3],[w7,w0,w4,w1,w41,w2,w3],[w28,w7,w0,w4,w1,w2,w3],[w7,w20,w0,w4,w1,w2,w3],[w7,w39,w0,w4,w1,w2,w3],[w7,w8,w0,w4,w1,w2,w3],[w7,w8,w0,w4,w1,w2],[w43,w7,w0,w4,w1,w2],[w7,w36,w0,w4,w1,w2,w3],[w7,w0,w1,w26,w2,w3],[w47,w7,w0,w4,w1,w2,w3],[w7,w0,w4,w1,w16,w2,w3],[w267,w7,w0,w4,w2,w3,w5],[w7,w0,w158,w4,w2,w3,w5],[w268,w7,w0,w4,w2,w3,w5],[w7,w159,w0,w4,w2,w3,w5],[w7,w8,w0,w4,w2,w5],[w194,w67,w4,w9,w1,w2,w5],[w0,w9,w1,w49,w2,w3,w75],[w8,w0,w4,w12,w1,w5,w11],[w64,w0,w4,w12,w1,w3,w5],[w46,w0,w4,w12,w1,w5,w11],[w6,w7,w0,w98,w1,w2,w3],[w7,w0,w98,w1,w2,w3],[w17,w6,w0,w98,w12,w1,w3],[w17,w6,w8,w0,w98,w1,w2],[w119,w0,w4,w12,w1,w3,w5],[w17,w8,w0,w4,w12,w1,w5],[w17,w0,w12,w1,w3,w75],[w17,w46,w0,w4,w12,w1,w5],[w6,w7,w0,w140,w1,w2,w3],[w17,w7,w0,w4,w12,w1,w3],[w7,w0,w260,w4,w1,w2,w3],[w7,w119,w0,w4,w1,w2,w3],[w7,w0,w140,w1,w2,w3],[w17,w7,w8,w0,w4,w1,w2],[w7,w0,w261,w4,w1,w2,w3],[w7,w53,w0,w4,w1,w2,w3],[w7,w0,w80,w1,w2,w3],[w7,w0,w62,w1,w2,w3],[w7,w0,w4,w1,w48,w3],[w7,w0,w4,w12,w1,w2,w3],[w7,w0,w4,w12,w1,w3],[w7,w0,w4,w116,w1,w2,w3],[w6,w7,w0,w121,w1,w2,w3],[w6,w7,w0,w122,w1,w2,w3],[w6,w7,w8,w0,w4,w1,w2],[w43,w6,w7,w0,w4,w1,w2],[w6,w7,w0,w1,w26,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_6_4 : LevelN true s40_T 6 s40_d_6_4 := levelStep_fast (nl := 212) (nx := s40_x_5) (decHints s40_P 257 [7779334663814719887,8205296947510219199,13770370882594791233,8205304731824755014,8205295882011614707,16073759515634425669,2157674567070173297,11128921626913076375,16108237305444507121,16102371924111216241,13793801375066224753,17605696232874253815,1189477297414735901,1844525094401866287,16073791445083980255,6349497219554427777,17601417922502296031,12949680573836173185,16079963791005301171,16071451571905169537,10961182160920565889,10347444414062497561,17315698581041585659,4787464784790541,1285810639348728287,2158178657469534495,18339185345657117144,656962053932750877,1820177586795912692,17478996927772066271,6421557238572892088,17408170802470313753,9880318763951487261,13339093370687558111,2160760083904080831,1270541804440997881,16112748890036968953,2159354935074747793,17983400308026498953,48406128149721544]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_5 : List (List Nat) := [[w17,w53,w0,w62,w1,w2,w3],[w17,w6,w8,w0,w62,w1,w2],[w17,w6,w8,w0,w4,w1,w48],[w17,w43,w6,w0,w4,w1,w48],[w17,w6,w46,w0,w4,w1,w2],[w17,w6,w0,w140,w12,w1,w3],[w17,w53,w0,w4,w12,w1,w3],[w17,w0,w80,w12,w1,w3],[w17,w0,w4,w12,w116,w1,w3],[w17,w6,w8,w0,w4,w12,w1],[w17,w43,w6,w0,w4,w12,w1],[w17,w6,w0,w12,w1,w26,w3],[w17,w6,w0,w4,w12,w1,w156],[w17,w6,w46,w0,w4,w12,w1],[w24,w0,w62,w1,w48,w3,w5],[w28,w0,w62,w1,w48,w3,w5],[w8,w0,w62,w1,w48,w5],[w46,w0,w80,w12,w1,w2,w5],[w0,w80,w12,w1,w49,w3,w5],[w6,w269,w4,w12,w1,w3,w5],[w6,w0,w4,w12,w1,w419,w5],[w46,w53,w0,w4,w12,w1,w5],[w46,w0,w80,w12,w1,w5],[w262,w6,w0,w4,w12,w1,w5],[w6,w420,w0,w4,w12,w1,w5],[w6,w46,w0,w12,w1,w26,w5],[w0,w12,w1,w49,w26,w3,w5],[w0,w12,w1,w49,w3,w5,w75],[w46,w0,w12,w1,w26,w5],[w46,w0,w12,w1,w5,w75],[w6,w194,w67,w4,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_6_5 : LevelN true s40_T 6 s40_d_6_5 := levelStep_fast (nl := 212) (nx := s40_x_5) (decHints s40_P 111 [17483500939715453407,9358387639081732381,5340690993515716510,2160812451688290207,18198846111729442777,17339385346329272185,11294775106462670713,8799460511577137003,2157628334827549039,11035859553477225354,16117426619952437168,13815918130274554928,3521668719889735436,17341706233066584836,17640605031893832307,2160536843970460189,12698808445578464728,7]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6 : List (List Nat) := ((s40_d_6_0 ++ (s40_d_6_1 ++ s40_d_6_2)) ++ (s40_d_6_3 ++ (s40_d_6_4 ++ s40_d_6_5)))
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := (LevelN_append (LevelN_append s40_l_6_0 (LevelN_append s40_l_6_1 s40_l_6_2)) (LevelN_append s40_l_6_3 (LevelN_append s40_l_6_4 s40_l_6_5)))
def s40_x_6 := toC16 s40_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_n_6 : 351 = s40_d_6.length := by decide +kernel
def s40_d_7_0 : List (List Nat) := [[w0,w13,w1,w2,w3,w5,w22],[w15,w0,w1,w2,w3,w5,w22],[w0,w9,w1,w2,w3,w5,w22],[w0,w1,w2,w3,w22,w11],[w6,w0,w1,w2,w3,w5,w22],[w6,w0,w1,w2,w3,w22],[w0,w1,w99,w2,w3,w22],[w54,w0,w1,w2,w3,w22],[w14,w37,w0,w1,w2,w5],[w14,w60,w0,w1,w2,w3,w5],[w14,w6,w0,w13,w1,w2,w3,w5],[w14,w0,w1,w85,w2,w3,w5],[w14,w15,w0,w9,w1,w2,w3,w5],[w14,w15,w6,w0,w1,w2,w3,w5],[w0,w9,w1,w107,w2,w3,w5],[w14,w68,w0,w9,w1,w2,w3,w5],[w14,w27,w0,w9,w1,w2,w5],[w14,w27,w0,w1,w2,w5],[w14,w6,w0,w9,w1,w2,w3],[w14,w0,w9,w1,w2,w3,w11],[w17,w14,w6,w0,w1,w2,w3],[w14,w6,w0,w1,w48,w3,w5],[w14,w6,w0,w12,w1,w2,w3,w5],[w14,w6,w0,w12,w1,w3,w5],[w14,w0,w12,w1,w3,w5],[w0,w1,w2,w421,w3,w5],[w14,w67,w1,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_7_0 : LevelN true s40_T 7 s40_d_7_0 := levelStep_fast (nl := 351) (nx := s40_x_6) (decHints s40_P 776 [13483221687382770864,1085368678562615310,1085367605055067649,5425430180896245353,1153022366276676352,1085389363259379712,17631644543195416170,7740281570295951328,1923651988682945600,12330315099556367485,2252080391518470417,16221480007898317045,76699834486169161,5425618268571416545,17342072535323316287,10167634458010432625,12326821964427754591,1449614572140577809,1229834180371353921,17317179559557140651,15658791561838504739,1275922622177977592,18221105889190629325,4584929510604738983,1603137507204133957,16145527673078427156,6188064008229166676,488049296728094,135422793019809819,8606916213666107758,16684480303103800288,80963406798645433,10403790246003481374,1252083481903697680,16176011455773434118,7030393416806629797,124288912785011728,1589775823680835611,8988260194344177670,10403629940214436320,15713176408706910735,16270581805666141947,11874950759899567537,14708221603085512652,17658633281884723660,12367305925836730694,2879149556660883371,14575043650992704315,11838454661600702913,13961656337116475879,10029081053544772675,12560288795194866151,15761105301789190980,13452557412323945902,1918839586477666218,9509932880182140833,4690269328397910559,11633626178074513828,13012013193463665133,17372941686756780902,10524343544224354800,12329847987609119505,17373901873462846961,17306226274482642841,3170846670659323568,14928355977956699307,1688568448291109564,18066955643468321121,17431179605569257366,1088376392350195622,2591574530489573397,16549340682348744672,1289536925397089793,5772209232360759326,575899443089629214,4277858762918530363,867085]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
def s40_d_7_1 : List (List Nat) := [[w14,w0,w1,w49,w2,w3,w5],[w14,w0,w49,w2,w3,w5],[w14,w0,w70,w1,w2,w3,w5],[w14,w0,w70,w2,w3,w5],[w14,w0,w1,w2,w81,w5],[w0,w13,w1,w10,w2,w3,w5],[w0,w13,w10,w2,w3,w5],[w15,w0,w1,w10,w2,w3,w5],[w15,w0,w10,w2,w3,w5],[w0,w9,w1,w10,w2,w3,w5],[w0,w1,w10,w2,w3,w5,w11],[w0,w10,w2,w3,w5,w11],[w17,w0,w1,w10,w2,w3,w5],[w17,w0,w10,w2,w3,w5],[w0,w23,w1,w10,w2,w3,w5],[w0,w23,w1,w10,w3,w5],[w45,w0,w1,w10,w3,w5],[w422,w0,w1,w10,w2,w3,w5],[w0,w1,w10,w99,w2,w3,w5],[w54,w0,w1,w10,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_7_1 : LevelN true s40_T 7 s40_d_7_1 := levelStep_fast (nl := 351) (nx := s40_x_6) (decHints s40_P 732 [5697053919924657040,72460035431288333,14659323852037689829,6557341379321010123,16221490940435503840,12682577012488232449,8988260194448329476,4468099825667151457,2166764718230961673,2163829119041557984,2194916236025922023,2166767011808982923,337852443597341159,1061475151359535950,16166797024363769680,7332020658002402898,16147903214237124038,657263178692232644,339089516197338174,13524309797070026416,2184347790452199515,3316450051532856895,720014562412199963,16151299275867705436,1798267344552533589,7711766619717096079,13903686185375748203,18320468397650992495,15244657189948944883,2440918141330641169,5449145474514632959,4548147308597132447,17427225267433647903,12685544013272703475,18347402902252055302,16087387013051965248,4747170001052386865,1274819629507866910,5257025379780071550,12756083863978842321,17694507694382205883,16451104833897881476,5679568433057701393,12632051670291371233,16087387305067644145,4747140297058566209,1985529640936923422,16983602420069282224,3315722518418814208,13860960079894830172,6630917477546153221,6552819853351055840,17331010213827774127,17327868990711632925,4975897049663664250,10012917452475620352,11164423566948103920,6869675669840375637,6133326900022229750,16343122646578999125,14318514546200092146,16557120941121193653,15981851669858529985,15947773898510949807,17777606937461202429,13677732655366211101,18352005114503229670,13168436615295656248,6128825242598968310,12683461120386052543,6610070581128398518,5790503295483367440,1225311171293937941,28735053509951504,1183045630969251425,17293870878909837792,7052356368416636987,7710302543879544330,72064607737353952]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
def s40_d_7_2 : List (List Nat) := [[w0,w157,w1,w2,w3,w5],[w34,w37,w0,w1,w2,w5],[w34,w0,w13,w9,w1,w2,w3,w5],[w34,w6,w0,w13,w1,w2,w3,w5],[w34,w15,w0,w9,w1,w2,w3,w5],[w34,w15,w6,w0,w1,w2,w3,w5],[w34,w27,w0,w1,w2,w5],[w34,w0,w9,w1,w2,w3,w11],[w34,w17,w6,w0,w1,w2,w3],[w34,w0,w12,w1,w3,w5],[w34,w67,w1,w2,w3,w5],[w34,w0,w1,w49,w2,w3,w5],[w34,w0,w70,w1,w2,w3,w5],[w34,w0,w1,w2,w81,w5],[w0,w13,w1,w2,w3,w5,w192],[w141,w37,w0,w1,w2,w5],[w141,w60,w0,w1,w2,w3,w5],[w141,w6,w0,w13,w1,w2,w3,w5],[w0,w4,w13,w1,w3,w5,w79],[w15,w0,w4,w13,w1,w3,w5,w11],[w15,w6,w0,w4,w13,w1,w3,w5],[w37,w0,w4,w1,w2,w5,w108],[w37,w60,w0,w4,w1,w2,w5],[w37,w0,w4,w13,w1,w2,w5,w11],[w6,w37,w0,w4,w13,w1,w2,w5],[w37,w0,w4,w9,w1,w2,w5],[w37,w0,w4,w1,w2,w5,w11],[w17,w37,w0,w4,w1,w2,w5],[w6,w37,w0,w4,w1,w2,w5],[w0,w4,w9,w1,w2,w3,w108],[w423,w4,w1,w2,w3,w5],[w17,w60,w0,w4,w1,w2,w3],[w27,w0,w4,w13,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_7_2 : LevelN true s40_T 7 s40_d_7_2 := levelStep_fast (nl := 351) (nx := s40_x_6) (decHints s40_P 848 [412888722454900704,11020612574232371291,10024575048935130080,8698112577721270302,4340529897687387038,6987650470808257983,7779130672990675042,439416633285742065,8205367085557046260,441740213102690065,17642553912980976103,13107511331916791572,17420423359946792568,9439332690900948765,2158193849688519649,17375486739428013127,869498340462651165,7430361115576574225,16087458281624039970,144763911879542897,16293550535091544766,5755665942335929861,13105507985567830960,1945559157911564499,1576342353085465008,8988260330532634896,1949098893582739042,337789628120564144,2867609279951659083,571959251590709862,8696986748679255264,2193782014381923979,12682219034182054368,752628147685105158,6563446090640654608,16145406201721610592,752627804347068537,2040625288249154670,4369022831546277381,1976393461244591098,3221427604513200,3690243829524351819,11759426612171094812,13781355818154930481,3544332977929453623,4040348477261187102,16073462240229649158,50296827447086705,270432641456577280,11669031860939734128,12912016992356142859,11212561538436214962,17343362678243057408,3508514937598250913,9358201851412938798,17596685193018588929,3511395868173190413,17852199602941575196,4984101661783828509,699106548662379189,12290203513359304615,16085910157104188218,12876460798217200513,1007033601859039920,8087346987009981637,4332730891380847562,4263595118261121203,12249975118678956955,935094658546928547,4371486449630208223,4295197348055419691,4323534935818748144,6349495897742588447,18162830440104176179,17068588124606225,1808555348490460666,3882140554693456686,4468101894530261022,3594187216876732475,3684526137395788638,10961190304767680802,3101585392013114137,2061306792356031243,2063148997221839303,4790607036125486203,203374117944100]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
def s40_d_7_3 : List (List Nat) := [[w0,w4,w13,w9,w2,w3,w11],[w54,w0,w4,w13,w9,w1,w3,w5],[w6,w0,w62,w13,w1,w2,w3,w5],[w6,w0,w4,w13,w12,w1,w3,w5],[w54,w6,w0,w4,w13,w1,w3,w5],[w0,w4,w13,w1,w49,w3,w5],[w15,w6,w0,w4,w1,w2,w3,w79],[w6,w0,w4,w1,w2,w3,w79],[w269,w4,w1,w2,w3,w5],[w15,w0,w4,w1,w85,w2,w3,w11],[w15,w6,w0,w4,w1,w85,w2,w3],[w0,w4,w1,w85,w2,w3,w11],[w61,w15,w0,w9,w1,w2,w3,w5],[w15,w27,w0,w4,w9,w1,w2,w5],[w15,w27,w0,w4,w1,w2,w5],[w15,w6,w0,w4,w9,w1,w2,w3],[w15,w0,w4,w9,w1,w2,w3,w11],[w15,w0,w4,w9,w2,w3,w11],[w17,w15,w6,w0,w4,w1,w2,w3],[w15,w6,w0,w62,w1,w2,w3,w5],[w15,w6,w0,w4,w12,w1,w3,w5],[w61,w27,w0,w1,w2,w5],[w61,w0,w9,w1,w2,w3,w11],[w17,w27,w0,w4,w1,w2,w5],[w68,w27,w0,w4,w1,w2,w5],[w68,w0,w4,w9,w1,w2,w3,w11],[w27,w0,w4,w193,w9,w1,w2,w5],[w27,w0,w4,w9,w1,w2,w11],[w27,w0,w4,w1,w2,w5,w11],[w54,w27,w0,w4,w1,w2,w5],[w7,w0,w4,w1,w2,w3,w5],[w58,w0,w9,w1,w2,w3,w11],[w7,w0,w4,w9,w1,w2,w3,w11],[w7,w0,w4,w9,w1,w2,w3],[w7,w0,w4,w1,w2,w3,w11],[w7,w0,w4,w1,w2,w3],[w7,w0,w4,w2,w3,w5],[w67,w4,w9,w1,w2,w3,w5],[w0,w4,w9,w1,w49,w2,w3,w5],[w0,w4,w9,w1,w2,w81,w5],[w0,w4,w12,w1,w3,w5,w11],[w17,w6,w0,w98,w1,w2,w3],[w17,w0,w4,w12,w1,w3,w5],[w17,w6,w7,w0,w4,w1,w2,w3],[w17,w7,w0,w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_7_3 : LevelN true s40_T 7 s40_d_7_3 := levelStep_fast (nl := 351) (nx := s40_x_6) (decHints s40_P 1017 [15572880721251409402,16098392476528548121,7976456658665710465,1985818228168974224,9358278948473039638,16126531306798980596,1180765915528937617,17293850185527459897,9300464368475973917,17379691786675155768,1554268625859195803,16150498422745895391,135952429754621493,16221467908675484478,1383470612214406705,10511270817106616120,7147531609297789337,12389895928153896217,3133233393533948383,8871096329155877691,17420459586479438459,9299506213897051364,2160259911137172977,10333775019072675833,16080698340842271270,18140299316530615201,7722705266955850187,2588217725850886432,11664182753170201586,5710932945208987463,2577251177241608001,358214151991095922,2086373486959589679,16332899954689086202,14564072447259201441,13809103113187966012,15716993225935904298,11664061497458205151,4263582641516986655,1509910352647396251,16072487543105893410,3108119407923315808,8593916721187959965,17343889098074192708,12817010472147426077,12259439152426069235,11664170914427113762,2157982744865700650,16114863814309175147,12817133617581009073,18071570896612434986,2613255525254505147,14534164604022600747,2481852025087992396,4806510358426296868,12987021416208244091,4739882218178457833,4502235898654339551,12837425507296486428,12758235475731267507,15842303635927998897,18352695294189183531,16076757689687866141,2441400771859858113,1326061540834664225,2382934245097202718,1567779663314493714,2159126235186396991,1232229137805074300,13969913989110111732,1811037574294421787,12817035272013005279,4477119118138531627,15122984250954990047,16080423328802479601,2389901747401397457,2725204724729110305,12447857775032999410,15122839201111331295,15122888338993651192,15122839169897722139,1307241336270614813,18239014243267580958,16275887136877634015,16275765035792200082,17602004543097139476,16108845877158837789,13699370739291892193,16275803299116802527,3391476461939334654,5388822050562564503,16074493800031919604,2158897537801384945,16221440172281631087,6778447533853237061,17310433672446219234,4251683617308446493,16200638870049730073,10317217396875323632,12817059932975075486,4832251605501551133,12732571258295712112,3110633778749647664,16099435311255445948,198457597215443953,12903885084947452161,1235417226956317230,1846777040896651743,1266637592765521694,4833526147112704,16078251257321692851,3471697045036122626,2387492755030675746,1814372166325367074,3310460330693549841,10389224972880834928,4702568501085073681,7118250611708185]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
def s40_d_7_4 : List (List Nat) := [[w6,w7,w0,w4,w1,w2,w3],[w17,w6,w0,w62,w1,w2,w3],[w17,w6,w0,w4,w1,w48,w3],[w17,w6,w0,w4,w12,w1,w2,w3],[w17,w6,w0,w4,w12,w1,w3],[w0,w62,w1,w48,w3,w5],[w0,w62,w12,w1,w3,w5],[w6,w46,w0,w4,w12,w1,w2,w5],[w6,w46,w0,w4,w1,w2,w5],[w6,w0,w4,w12,w1,w49,w3,w5],[w270,w6,w0,w4,w12,w1,w3,w5],[w6,w46,w0,w4,w12,w1,w5],[w0,w4,w12,w1,w49,w3,w5],[w46,w0,w4,w12,w1,w5],[w6,w67,w4,w1,w2,w3,w5],[w6,w0,w4,w70,w1,w2,w3,w5],[w6,w0,w4,w1,w2,w81,w5],[w0,w1,w424,w99,w2,w3,w5],[w67,w4,w1,w49,w2,w3,w5],[w67,w4,w70,w1,w2,w3,w5],[w67,w4,w1,w2,w81,w5],[w194,w67,w4,w1,w2,w5],[w0,w4,w70,w1,w49,w2,w3,w5],[w0,w4,w1,w49,w2,w81,w5],[w0,w4,w70,w1,w2,w81,w5],[w425,w0,w70,w1,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_7_4 : LevelN true s40_T 7 s40_d_7_4 := levelStep_fast (nl := 351) (nx := s40_x_6) (decHints s40_P 660 [2504051913179132434,1360137601160326649,17299134459834921250,1359842093710840109,16091693460477783539,3310727777689138706,1302245276599325152,17442983729887658530,1359825484800716845,4724296758529699322,1237911967499031263,3310747155185865439,2387226863058522849,17447753175559840479,2512799882248401453,3310549668562331317,7746804830306398066,2947242871233831454,2191878791778951778,3187987656415774178,2442391529533088992,7209686288249839454,13382925347835786428,2250674723236876035,1133838226419334202,17442196120093532403,16085939487938199488,9156117806162627602,18287749055405353774,17680508785262576173,13550525195013088269,18140512269013016397,14685378428190549005,18288484986559540731,5921655079976244013,16090800936160461756,5841699862742238002,424804253956117022,3310147802163700510,6786924995700514883,4313393109375508412,3535326868126317312,940472991327774641,1232093157368172347,2384991456970481295,105686173174313905,12876701459171848464,1232088605720228016,85010598185734588,1154717399564423185,73940351935578214,1288875353030132574,12740916112407802131,268384196395498259,15047568567530686766,6773716417787925424,16149398091355521507,2166763248899064755,16407422936503530979,10233219453965508097,4282364350287577243,446664798614975712,12725768690049485086,16357478955987623993,3508597899193045777,1373792161325845291,8070584054201387440,12901417872010510480,5994584721192956082,12682418064402743573,7716279949843254020,17826155]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
def s40_d_7 : List (List Nat) := ((s40_d_7_0 ++ s40_d_7_1) ++ (s40_d_7_2 ++ (s40_d_7_3 ++ s40_d_7_4)))
theorem s40_l_7 : LevelN true s40_T 7 s40_d_7 := (LevelN_append (LevelN_append s40_l_7_0 s40_l_7_1) (LevelN_append s40_l_7_2 (LevelN_append s40_l_7_3 s40_l_7_4)))
def s40_x_7 := toC16 s40_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_n_7 : 151 = s40_d_7.length := by decide +kernel
def s40_d_8_0 : List (List Nat) := [[w0,w1,w2,w3,w5,w22],[w14,w0,w13,w1,w2,w3,w5],[w14,w15,w0,w1,w2,w3,w5],[w14,w0,w9,w1,w2,w3,w5],[w14,w0,w1,w2,w3,w5,w11],[w17,w14,w0,w1,w2,w3,w5],[w14,w6,w0,w1,w2,w3,w5],[w14,w0,w1,w99,w2,w3,w5],[w54,w14,w0,w1,w2,w3,w5],[w0,w1,w10,w2,w3,w5],[w34,w0,w13,w1,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_8_0 : LevelN true s40_T 8 s40_d_8_0 := levelStep_fast (nl := 151) (nx := s40_x_7) (decHints s40_P 835 [1493048054447913055,13285543358810840907,12775452053959575028,13481259338547953908,17411181764242628539,13357418872190144258,2174976643038645749,13496076126184870641,6918907944086125489,12682219280470597126,8205671121696468484,157467711789320960,7380026976767049984,434040045085779200,6557716176766546422,6944663195967250870,21115793858164192,507975244030281318,16169679708131164416,1226089491221931627,15068575987099109151,14510534199251668248,15100834619113476324,5453823778614139416,4904135297964568538,1589947767094054653,5529490702236398326,1129018084287479755,4911168813520756943,18064239032017613439,16231276720157786096,6562222814193639827,17262116028278314417,10317203471479348753,1289188467553684255,99369329933294351,16270123490809667937,8133242203755582659,1661852546514600214,18067906715681862091,16087387448918632205,17501302912416892528,1562966433652793682,9013903368180694299,3421910263864036876,17298233247512256752,1225243047129467648,3414205663246617265,13027585149363041270,16145207787028679164,67570779377692948,17806984527720681899,18064112970484457225,16231265464103277040,7606860031201602,459367277984261360,5404324744938058078,5793317974982919776,914453955784859934,6223976224241247847,13020434405045415966,13038449605673503492,8205811358262758479,7673975489870678784,1648423430768418918,5770918584058249519,5845214945360339230,13555636699815223070,5458913312165839348,17635005130166369311,6048582465925106625,5187389636544413727,503927146847124411,6649269558139417199,18139290383664729948,17349467502635196231,6266142396321086279,12889508051374341980,3315124430997225473,7367333066454463807,7362827594763010054,14684831499067746528,283701639384240,428375229457452898,14907204520394513,7766]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
def s40_d_8_1 : List (List Nat) := [[w34,w15,w0,w1,w2,w3,w5],[w34,w0,w9,w1,w2,w3,w5],[w34,w0,w1,w2,w3,w5,w11],[w34,w17,w0,w1,w2,w3,w5],[w34,w6,w0,w1,w2,w3,w5],[w34,w0,w1,w99,w2,w3,w5],[w34,w54,w0,w1,w2,w3,w5],[w141,w0,w13,w1,w2,w3,w5],[w15,w0,w4,w13,w1,w3,w5],[w37,w0,w4,w13,w1,w2,w5],[w37,w0,w4,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_8_1 : LevelN true s40_T 8 s40_d_8_1 := levelStep_fast (nl := 151) (nx := s40_x_7) (decHints s40_P 846 [5720687394076754352,12682249125532937741,14629694927366277892,4468133784633937072,17430447125479284838,6198648560082161953,15063450873610424606,2599753551702987256,2254934655095661132,17518795903252632291,7071234303001223729,3220860756840022626,2445754073419439986,5832960922331476191,16095338684933337826,16001412505198996848,12761813422519464219,2180198799922567669,5409127378325676306,3323958138844889569,2742716431347032545,2169804222782444049,12761813422519464219,12686606855488622101,1589790607175404308,1231484573051195414,2442173603929777535,1306576184717415807,1450740867175890721,1716290461117456913,2599753564839545868,2509052871974183436,2733722779004575265,15128191974721237618,2292882245001613614,9286267336480726573,17479581631635125313,17650698059484567565,461106616769339392,459449763418481182,16502983583994274382,7434513670486375969,2172531770138845286,17573146221229048240,16169721327461195862,46144305253102769,505004350339331056,7393211846084050096,6918092140273090054,2477085490207936534,6586059120402637286,17573098961500112486,12899236440939974941,16385898506916929028,3730094518926293940,3920016197788316435,7161677263671008851,244951613761075999,3688642379952535688,216703873613773167,446760384469863230,6944750762293988854,12901467715910402271,18074064954036928048,12745389118348899637,8876789149864079549,12899324401901655989,3688976069520727561,1004310672243177271,17294667752953348152,9168819632956520461,812915060379693885,17344283532779467534,3142155927427434509,17791227275323022302,17334346114006726502,768987238326]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
def s40_d_8_2 : List (List Nat) := [[w0,w4,w426,w1,w2,w3,w5],[w0,w4,w13,w1,w2,w3,w5,w108],[w0,w4,w1,w2,w3,w5,w108],[w427,w0,w4,w1,w2,w3,w5],[w60,w0,w4,w13,w1,w2,w3,w5],[w60,w0,w4,w1,w2,w3,w5],[w0,w4,w13,w9,w1,w2,w3,w5],[w0,w4,w13,w1,w2,w3,w5,w11],[w17,w0,w4,w13,w1,w2,w3,w5],[w6,w0,w4,w13,w1,w2,w3,w5],[w54,w0,w4,w13,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_8_2 : LevelN true s40_T 8 s40_d_8_2 := levelStep_fast (nl := 151) (nx := s40_x_7) (decHints s40_P 929 [2166146775469208032,3869466405904450019,1004308983717147483,3692425990953238616,4446138991647596081,16293550537862984371,216227629705084465,72912125841048414,3770044035440337248,3688766065174478675,4042013862419503130,2162625811569948723,3459616089317998815,4504717667864052,653297939258213297,1225278510750237457,1274829880786882992,16277118758314644315,3545268948180210050,12777083233183544083,13813916488176884562,12912299149108706111,17019977220402918837,3736648200798515683,11385631325855886123,16357075212440895497,3315182993447919185,16940310957801237903,795865219083070264,10317801585253757819,15632048014958719757,16714321928958914864,12946216423217369907,2572394519452595006,12804338138534847003,9404117695900756001,12887945001901933347,1004452310377575218,612735002190295176,15634529926481198325,4477990914936664816,17429560532247982355,4477477581334327832,11563844966468680138,10205522519615242463,7281751694848206345,6873915794150973338,11608072231416508976,3422508093363497708,9838730290030067482,2952032650252497722,17414154082277502650,18214824075055636934,9286360919112974559,1809912211086968764,2107422254922031150,2280778838097918495,1233618971376355578,3535865644047248703,1204625728460634136,1153315546510395313,9311776287294521651,11607940837613449608,1004462007049576285,11647682552958357769,11664652265825387594,8867897804288235762,68669339736242944,8877583294437995233,3024099665818356491,17369418361794109308,10745467735092329862,3886914614708844831,17640868266294513643,1291162080991383365,11647312349719556959,2175298431263112881,806341022282212140,16154445056597067827,6945451551670448307,17727869491746279647,806341732244412685,17374165329817970403,189838822]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
def s40_d_8_3 : List (List Nat) := [[w428,w0,w4,w1,w2,w3,w5],[w15,w0,w4,w1,w2,w3,w5,w79],[w0,w4,w1,w2,w3,w5,w79],[w270,w0,w4,w1,w2,w3,w5],[w15,w0,w4,w1,w85,w2,w3,w5],[w0,w4,w1,w85,w2,w3,w5],[w15,w0,w4,w9,w1,w2,w3,w5],[w15,w0,w4,w1,w2,w3,w5,w11],[w17,w15,w0,w4,w1,w2,w3,w5],[w15,w6,w0,w4,w1,w2,w3,w5],[w61,w0,w9,w1,w2,w3,w5],[w17,w0,w4,w9,w1,w2,w3,w5],[w17,w0,w4,w9,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_8_3 : LevelN true s40_T 8 s40_d_8_3 := levelStep_fast (nl := 151) (nx := s40_x_7) (decHints s40_P 936 [12912298436329452339,3545207135310394805,3115844271240064051,135739116605014579,2440984189548957168,16311529747623568190,10877091608066535473,10727629369915954003,2440690496289767440,827399556080701134,17327896373784415099,4832370718969723149,4255919309928763615,3535485204053041072,1945854179285467904,1232138249457829297,1305799659395241283,3545198450917773592,13054551125205923859,12969235865404779293,3869466398650467135,3687073974576067419,1383364518460251099,3458933701979551200,16515014500052885534,217020635868765713,3689913963682927363,9875813441520808753,1005991594833081856,13399313022318461065,4012901571024665759,2459049991511072798,17640371059089978107,1006838061948948556,6567851461317881993,361132625741160882,1005166074605891109,2511304531868865961,3292741707827258162,3684847422375375579,11031144647906292450,1234847508383572961,9217758376899577778,6983377051367532534,2295702230612827129,849225362256179474,6873370406031580942,10439283522993761973,14253705843419728124,11669341153905147855,15704819299110231876,1571617194943546147,1232024427627869647,10309053180059607392,9476439063459241748,14898207783324973953,1153315546510395326,1259612664720032748,17412008442441619151,17396545616004203532,6409433301602717548,9188050309811286577,6850284620780914631,2440706972020965043,554554766053728030,806671439105034160,8877451353042661648,1042581962423470859,17460214934216867819,2211608227779770737,10310251418722803935,13932770290210230549,7936490631575901380,4968683857680593483,4968667638219752698,153803131614798927,17424183670607688162,14935254262486278757,16290665333635788577,1230820877909728277,6713282790982607245,4872793226105987999,2441400771860861458,2499289041709637922,1306626709941788370,2166814566018847358,9088796460570251746,26495898095592929]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
def s40_d_8_4 : List (List Nat) := [[w68,w0,w4,w9,w1,w2,w3,w5],[w68,w0,w4,w1,w2,w3,w5],[w27,w0,w4,w9,w1,w2,w5],[w27,w0,w4,w1,w2,w5],[w6,w0,w4,w9,w1,w2,w3],[w0,w4,w9,w1,w2,w3,w5,w11],[w0,w4,w9,w1,w2,w3,w11],[w0,w4,w9,w2,w3,w5,w11],[w54,w0,w4,w9,w1,w2,w3,w5],[w58,w0,w1,w2,w3,w5,w11],[w17,w0,w4,w1,w2,w3,w11],[w6,w0,w4,w1,w2,w3,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_8_4 : LevelN true s40_T 8 s40_d_8_4 := levelStep_fast (nl := 151) (nx := s40_x_7) (decHints s40_P 755 [2385097224578778271,3527518140423389464,5331915196646490850,17438506895628903583,2392292257566775821,296664321275090222,4590068718480894498,1960670417046930427,12910446011704640307,159939579316788029,9009664616424286,152561511846748383,16518853664480534751,3526975064550543649,17802572041257285391,12870488592756080432,3527109267454533037,2459500923637088735,12037964550631568027,3368454096064472847,18356650028646737503,2413697341038787138,2157825083712909150,2680169143623361028,3142155929087328735,17791210782648605662,2752226568740337429,13701550384733680815,16293492929586995803,16320554642741403553,2476449482809417123,11916428273068270317,11100803125880660191,2909571212033679583,3251900484420775420,11029633390475385873,1319820885898633697,2387225705467431953,7705977978362143810,1301890079297257953,1842273793291129374,1237823468291150546,10533093856076107309,1088287336903416415,16076266348913811867,9169956602640209729,17888824609826111267,14337905379929723933,9170516292308078353,4819204784804476915,4815506963722802193,6779010482902786590,2168394284191847394,2166814033583411682,13406636758813184290,1684098536286536159,2417012506527601194,13406637447152040706,17442887767219904804,4071961264172222989,8008063107308849954,17645422340716175645,6562054786165796836,1289254298346186143,2167552008504319790,16248211300232925668,12773019343123820807,13322111678276112667,12583303555223002645,10655831516390572513,14028183772810199009,1306345334521945903,11957659698455319073,10455037383270394719,1716171354407050777,1243803979530495022,971044]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
def s40_d_8_5 : List (List Nat) := [[w6,w0,w4,w2,w3,w5,w11],[w0,w4,w1,w429,w2,w3,w5],[w17,w0,w98,w1,w2,w3,w5],[w0,w4,w1,w430,w2,w3,w5],[w17,w6,w0,w4,w1,w2,w3,w5],[w17,w6,w0,w4,w1,w2,w3],[w17,w6,w0,w4,w2,w3,w5],[w6,w0,w62,w1,w2,w3,w5],[w6,w0,w4,w1,w48,w3,w5],[w6,w0,w4,w12,w1,w2,w3,w5],[w6,w0,w4,w12,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_8_5 : LevelN true s40_T 8 s40_d_8_5 := levelStep_fast (nl := 151) (nx := s40_x_7) (decHints s40_P 741 [5431136509829873634,16320503963672764958,6773732827086331409,11385632000955102003,1960670417046929417,89512349238243763,5995155197814604544,15797980065657119006,3548335348934783667,16074667905959191859,12754630725371760816,4736409880418675478,1876608997140702433,1818910970639938590,1248023960719983614,4590016822651510958,12905961936300027934,5594444912073525,16515014535237088048,4446138267924110865,3698268396661736235,1711766921292362545,16222666319990952365,10458111662658502978,11164742408209568034,1301861550178583106,10660617155535313297,1234304203357429266,2158440142504857890,2220585579124854613,2599753540315717105,1277598627827208877,16106312569544634657,11644358862410361169,15294482518369807789,10583904628910922458,3102404318485093009,16247564765152587999,12485632962104205327,2441300805423079908,12736793407451712398,135894099669684773,12744953517125545391,1364061924405355044,16348627532570878449,1454118180079012881,16119260412737699364,13471078247403111600,3395588917541146098,17776312625477614370,802241954772493002,17433883935694856370,2171842365689555742,10583901398935592849,7714101773433299601,16942175064297759262,153906487501024801,2174870434788573472,10123120528976960549,3399251870958283755,2215403929280099014,11742239878545469985,16970392302425862671,13673637782313021419,16324460271457189326,16943345472953828033,3297235613357896232,16339590231099321378,16105703370193122293,16082034225374428753,2158035793633747041,189077]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
def s40_d_8_6 : List (List Nat) := [[w0,w4,w12,w1,w2,w3,w5],[w0,w4,w12,w1,w3,w5],[w54,w6,w0,w4,w1,w2,w3,w5],[w431,w0,w1,w99,w2,w3,w5],[w0,w4,w1,w2,w432,w3,w5],[w433,w0,w4,w1,w2,w3,w5],[w54,w0,w4,w1,w99,w3,w5],[w54,w67,w4,w1,w2,w3,w5],[w67,w4,w1,w2,w3,w5],[w54,w0,w4,w1,w49,w2,w3,w5],[w0,w4,w1,w49,w2,w3,w5],[w54,w0,w4,w70,w1,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_8_6 : LevelN true s40_T 8 s40_d_8_6 := levelStep_fast (nl := 151) (nx := s40_x_7) (decHints s40_P 1029 [2166146775469208032,3602919147731878707,198164650418090779,13844593239212110592,2177546764226338818,12876703602279396139,12964512243100693298,3698355936132223806,168078164586869587,10127479285128102686,13848572327721208912,3180954221332595394,16947434484018835500,2588217806794513491,5920456660326569436,17372573719863628508,18082492562185091853,2381265185352716578,3539831945869898242,2484591761888020610,2457073896690004191,17573083207260315247,16156209957448974363,3797435114781304417,3683420991127767856,2171268517124576019,3906422236600054755,14924368287041267302,18087495348217433863,14938577367776035761,3459627669373649415,1274829880786882992,1239370610942955611,3004146510222717667,3834836214267126034,12815940197305954613,266030491245615138,13092265040346591483,1734698512048741141,2500020463685276472,12325772333229940248,770361462046785584,1193737644520705525,3607402152219312177,1309334589942214931,1522800588632699425,12924073651412028978,3666042283510401840,135670986203738142,6968764290425028758,795821095455433314,804042276189969957,230531527715532978,15340170671475651379,3713485838123470320,43312168706629755,3539319134051376688,16247820933806481275,16103705745630002737,3459612994191625648,914476169026461499,17359984528910954555,12698747629555891157,13236989305079664115,2108211545301138231,8878762257187859185,3725303943844793659,17512233832387128304,13786425347394497543,440799838034854196,9332359001774370838,3686339759980641080,12894002480025821203,3404633613768044603,3409421709818638347,2021545586172047115,412390569654570752,17367293048470747419,3715221416425036813,6885147692124859153,1351948631043415575,6752351100687936280,13265373000212467675,3697829209953227566,17510843332114483184,16092736991786167047,224618378144461760,72067515412813342,8866192915265848035,86466775846430850]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
def s40_d_8_7 : List (List Nat) := [[w0,w4,w70,w1,w2,w3,w5],[w54,w0,w4,w1,w2,w81,w5],[w0,w4,w1,w2,w81,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_8_7 : LevelN true s40_T 8 s40_d_8_7 := levelStep_fast (nl := 151) (nx := s40_x_7) (decHints s40_P 233 [12698893106544353760,9189580746812551343,1945573215066125576,12173705173923657145,17295160535436081435,1175527669893062467,1734698518020669663,13898068170606617400,1383443979018871475,17429392081676510001,16379965760628544506,3713481997205223857,17524434082933732211,63258962164921240,43312168385065822,3674938661784980272,3594289584687614731,13077065599777026827,12878520196782469296,2173882348789985769,16335412416208302567,806675057023748849,31633587]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
def s40_d_8 : List (List Nat) := (((s40_d_8_0 ++ s40_d_8_1) ++ (s40_d_8_2 ++ s40_d_8_3)) ++ ((s40_d_8_4 ++ s40_d_8_5) ++ (s40_d_8_6 ++ s40_d_8_7)))
theorem s40_l_8 : LevelN true s40_T 8 s40_d_8 := (LevelN_append (LevelN_append (LevelN_append s40_l_8_0 s40_l_8_1) (LevelN_append s40_l_8_2 s40_l_8_3)) (LevelN_append (LevelN_append s40_l_8_4 s40_l_8_5) (LevelN_append s40_l_8_6 s40_l_8_7)))
def s40_x_8 := toC16 s40_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_n_8 : 84 = s40_d_8.length := by decide +kernel
def s40_d_9 : List (List Nat) := [[w14,w0,w1,w2,w3,w5],[w34,w0,w1,w2,w3,w5],[w0,w4,w13,w1,w2,w3,w5],[w15,w0,w4,w1,w2,w3,w5],[w0,w4,w9,w1,w2,w3,w5],[w0,w4,w1,w2,w3,w5,w11],[w17,w0,w4,w1,w2,w3,w5],[w6,w0,w4,w1,w2,w3,w5],[w0,w4,w1,w99,w2,w3,w5],[w54,w0,w4,w1,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_9 : LevelN true s40_T 9 s40_d_9 := levelStep_fast (nl := 84) (nx := s40_x_8) (decHints s40_P 876 [13262958082299469339,6121717145674248417,13597861876216450891,5428232510444885244,13389079625438720271,18306854283311381692,17379305186102202338,11312120665742651313,16553228641647860683,5432736114367227120,18211631445291873871,2255007040622512996,13599410044399465717,3673916338994130172,3815726688914684623,14676383164964073791,3985421445796922976,8426771495875203067,17326738051446126415,6605670102419058804,1005997846474846640,2200783434183405740,5904408287444863840,13614578157742923398,4551823064283470811,18036698044979097394,845826872931209173,9216040767208541963,13614588173509156490,14047003488735654667,17431212069085733299,13104080576177715376,17374673298607054642,14046941575527821284,847516959205240704,6920958456737050379,13115019127801364703,17899027912961515616,16071952803675957424,9542906589219323584,859076956564545374,3011166222734728780,13957264141707025659,2012248892241135028,14010219744932971954,10808444990112657636,3445067863800177394,18004743542649232683,14191062599296035686,3396261580574289132,11350182619837830647,11322701468285050348,17276110466524451485,18091223315639157824,17436827220902399937,18162437962354006274,18162443013267223025,4897014901839606107,15050823302555336465,4550308075171422704,15050946326462182394,1233731333595730960,12982502997597884744,2284967480222375709,13094601921151196667,17815988456261770005,2157648090305219828,17378069013422322001,6706192297527213093,6886387633063019534,6850416568243719961,16084308231947312921,17651646658522661328,1006677073546126833,8970084214370287901,868098685845615355,1953320824248359771,4605777187049830975,8063692380638292109,13623348387310938922,3163710434369355554,7929962572378438780,16999865877118640322,18032276508937090159,16992354551690182579,15056136498639191311,684276109556067599,16788075253840517107,2348610372514060273,3896440772646797840,17415520076827047451,2741390482393668599,1598556053866089974,16077428591388725391,2383051875100439760,15783950160066273528,12757334925708788405,18104399846311800624,6584741672870994928,2950297169520428470,4062520466130014707,12735543914159606571,7352276487682080605,2201468023195357936,3390417818969373999,7074882133304541453,563195558453707240,7858202904974876991,6850345529203690251,797335245955214980]) s40_cfg s40_l_8 s40_n_8 rfl (by decide +kernel)
def s40_x_9 := toC16 s40_d_9
theorem s40_n_9 : 10 = s40_d_9.length := rfl
def s40_d_10 : List (List Nat) := [[w0,w4,w1,w2,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_10 : LevelN true s40_T 10 s40_d_10 := levelStep_fast (nl := 10) (nx := s40_x_9) (decHints s40_P 35 [2223647760647396955,18079058654222032635,2223547830349290256,2223391723971735599,33928348926511]) s40_cfg s40_l_9 s40_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 11 := lowSearch s40_B s40_l_10 (by decide +kernel)

def T_raw : Nat := 6555641199525891072
def wit : Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 13]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s40_T) (V := 13) (p0 := 10) (p1 := 14) (p2 := 46) (p3 := 47) (by decide +kernel) (by decide +kernel) s40_B (by change LowN true s40_R s40_T 11; exact s40_L) h hlt

end PEqualNP.Outside.V_meta_129679__k13

theorem PEqualNP.Outside.V_meta_129679__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6555641199525891072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6555641199525891072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129679__k13.upper, PEqualNP.Outside.V_meta_129679__k13.lower⟩
