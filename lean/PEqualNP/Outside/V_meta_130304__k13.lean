import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130304__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 3617008641903833650
def w1 : Nat := 12297829382473034410
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18085043209519168250
def w4 : Nat := 3472328296227680304
def w5 : Nat := 17361641481138401520
def w6 : Nat := 5497853135693827148
def w7 : Nat := 9838263505978427528
def w8 : Nat := 4919131752989213764
def w9 : Nat := 17216961135462248174
def w10 : Nat := 17940362863843014904
def w11 : Nat := 18374966859414961920
def w12 : Nat := 17866052336102733808
def w13 : Nat := 17149969068787297792
def w14 : Nat := 17366145149486297344
def w15 : Nat := 17510262536618963712
def w16 : Nat := 17577817561837401072
def w17 : Nat := 8574984534393648896
def w18 : Nat := 3674993371882992384
def w19 : Nat := 723401728380766730
def w20 : Nat := 1012762419733073422
def w21 : Nat := 17506321826814554866
def w22 : Nat := 13474975696904305408
def w23 : Nat := 2459565876494606882
def w24 : Nat := 14699973487531969536
def w25 : Nat := 12249977906276641280
def w26 : Nat := 18014673391583296000
def w27 : Nat := 6124988953138320640
def w28 : Nat := 18082228416801733360
def w29 : Nat := 1080880403494997760
def w30 : Nat := 11574427654092267680
def w31 : Nat := 70932776479359228
def w32 : Nat := 18229723555195321596
def w33 : Nat := 57421771435671756
def w34 : Nat := 18442521884633399280
def w35 : Nat := 12297828652328593920
def w36 : Nat := 14178673876263027908
def w37 : Nat := 18374686483949813760
def w38 : Nat := 14718964544429114436
def w39 : Nat := 17364467268972116730
def w40 : Nat := 868082074056920076
def w41 : Nat := 13889313184910721216
def w42 : Nat := 18085042135777344000
def w43 : Nat := 18446742978492890880
def w44 : Nat := 18446462603027742720
def w45 : Nat := 18422724877122972330
def w46 : Nat := 18422724146978531840
def w47 : Nat := 48037663028718080
def w48 : Nat := 48038393173158570
def w49 : Nat := 14767002937602273006
def w50 : Nat := 12249791719444316330
def w51 : Nat := 280375465148160
def w52 : Nat := 18084767257870336000
def w53 : Nat := 70644695842880250
def w54 : Nat := 18014674465325120250
def w55 : Nat := 18377512271783528970
def w56 : Nat := 17723341293061797120
def w57 : Nat := 723671108729634570
def w58 : Nat := 187647121205930
def w59 : Nat := 6196671613727866880
def w60 : Nat := 12297641735351828480
def w61 : Nat := 14757245141270676548
def w62 : Nat := 12321754025354570240
def w63 : Nat := 14719114078010526788
def w64 : Nat := 18398611856975790080
def w65 : Nat := 47851476196393130
def w66 : Nat := 18374874131071019690
def w67 : Nat := 17316428875798958160
def w68 : Nat := 72056494543077120
def w69 : Nat := 17654379923751630080
def w70 : Nat := 12249790989299875840
def w71 : Nat := 18446649520004508160
def w72 : Nat := 6125175870115086080
def w73 : Nat := 18374873400926579200
def w74 : Nat := 281105609588650
def w75 : Nat := 17361652519204354810
def w76 : Nat := 18374779942438196480
def w77 : Nat := 12250071364765024000
def w78 : Nat := 18374950366740541440
def w79 : Nat := 17294102948594384640
def w80 : Nat := 12249978636421081770
def w81 : Nat := 18422818335611355050
def w82 : Nat := 264913582878960
def w83 : Nat := 67555025218437360
def w84 : Nat := 67818908009165040
def w85 : Nat := 12320435685142756090
def w86 : Nat := 12252616777133591050
def w87 : Nat := 17361640450346250240
def w88 : Nat := 17361376567555522560
def w89 : Nat := 17294087486712115440
def w90 : Nat := 17294086455919964160
def w91 : Nat := 17361464872083148880
def w92 : Nat := 18446674533894045888
def w93 : Nat := 4557361348983324672
def w94 : Nat := 225176545447116
def w95 : Nat := 11719107999768421026
def w96 : Nat := 12587190073825341102
def w97 : Nat := 9847833801217706154
def w98 : Nat := 18446518678120772352
def w99 : Nat := 18446727516610621680
def w100 : Nat := 12297642465496268970
def w101 : Nat := 14708980824227761184
def w102 : Nat := 14920371753833201664
def w103 : Nat := 18446498474594607264
def w104 : Nat := 18437491137898815616
def w105 : Nat := 14929379090528993312
def w106 : Nat := 16095583596992987136
def w107 : Nat := 17262279294739030144
def w108 : Nat := 3526372316402430192
def w109 : Nat := 17041881028437798016
def w110 : Nat := 18446744069414584320
def w111 : Nat := 2341907540905828480
def w112 : Nat := 17050888365133589664
def w113 : Nat := 2350914877601620128
def w114 : Nat := 9007336695791648
def w115 : Nat := 17271286631434821792
def w116 : Nat := 3526354384092864672
def w117 : Nat := 14757170632178008192
def w118 : Nat := 17271058968103362720
def w119 : Nat := 1175439506491244544
def w120 : Nat := 45036683478958240
def w121 : Nat := 14965408437312159904
def w122 : Nat := 2314885530818453536
def w123 : Nat := 11565420317396476032
def w124 : Nat := 3526318512526000128
def w125 : Nat := 3436017469920125088
def w126 : Nat := 17361412439375028384
def w127 : Nat := 15010497561773408256
def w128 : Nat := 3732415143318664140
def w129 : Nat := 18432388630850633676
def w130 : Nat := 3746713415867891712
def w131 : Nat := 13848780169779658800
def w132 : Nat := 6660925486537923696
def w133 : Nat := 12650522909714980992
def w134 : Nat := 12659530246410772640
def w135 : Nat := 17361376567808163840
def w136 : Nat := 15875430926332779600
def w137 : Nat := 18446744070235631856
def w138 : Nat := 12288259087233755784
def w139 : Nat := 9570295239278626
def w140 : Nat := 14745010171010927776
def w141 : Nat := 3526318512526052352
def w142 : Nat := 18446462599553875968
def w143 : Nat := 15010726603536781392
def w144 : Nat := 18397485201154441040
def w145 : Nat := 18442520853841248000
def w146 : Nat := 14920425561183547632
def w147 : Nat := 15914838024376868060
def w148 : Nat := 17271250759867957248
def w149 : Nat := 18420002855699152640
def w150 : Nat := 66429108131463404
def w151 : Nat := 16095829192634011728
def w152 : Nat := 18379189048490131200
def w153 : Nat := 54044023598140620
def w154 : Nat := 71776806272696480
def w155 : Nat := 14920144090501742592
def w156 : Nat := 14920425561183485952
def w157 : Nat := 18446498470847062176
def w158 : Nat := 2350914881349165216
def w159 : Nat := 3526372319876296944
def w160 : Nat := 14920425561183494304
def w161 : Nat := 14920425561183498480
def w162 : Nat := 18446744070235619328
def w163 : Nat := 17271304567218249888
def w164 : Nat := 18446463290222510240
def w165 : Nat := 16131612394020339712
def w166 : Nat := 17271023096536498176
def w167 : Nat := 14920407625400066208
def w168 : Nat := 3526319337159773388
def w169 : Nat := 1175457442274676816
def w170 : Nat := 14920407625400101546
def w171 : Nat := 14736002834315136128
def w172 : Nat := 14974415773995368448
def w173 : Nat := 14956401100607979520
def w174 : Nat := 17361641477096079360
def w175 : Nat := 17361377250718515360
def w176 : Nat := 18446463285938094240
def w177 : Nat := 4294901760
def w178 : Nat := 11574251045037015040
def w179 : Nat := 6872211557990727680
def w180 : Nat := 18446462598732840960
def w181 : Nat := 67555029497610480
def w182 : Nat := 14757170082422194176
def w183 : Nat := 3526318509052133376
def w184 : Nat := 18226345803934399728
def w185 : Nat := 18226291996584102912
def w186 : Nat := 18446744069961949344
def w187 : Nat := 1085102592318504960
def w188 : Nat := 45212605339443360
def w189 : Nat := 45212609623859360
def w190 : Nat := 2497847057451721386
def w191 : Nat := 18446515582257868848
def w192 : Nat := 3472328299714129968
def w193 : Nat := 3472540227093983472
def w194 : Nat := 67766134672244976
def w195 : Nat := 15019733940232573040
def w196 : Nat := 12150897202622933152
def w197 : Nat := 5787213827046133840
def w198 : Nat := 17361587673788104704
def w199 : Nat := 18446686903399861248
def w200 : Nat := 732409065076558378
def w201 : Nat := 1175457438800810064
def w202 : Nat := 17197820544983690922
def w203 : Nat := 18446686899925942272
def w204 : Nat := 9955921841567205930
def w205 : Nat := 18446479156652802048
def w206 : Nat := 18446516406904172784
def w207 : Nat := 2350879006034755584
def w208 : Nat := 17072280789786094828
def w209 : Nat := 16095829192360329216
def w210 : Nat := 3526372315581382656
def w211 : Nat := 14920144093975609344
def w212 : Nat := 16095583593245442048
def w213 : Nat := 3747545088
def w214 : Nat := 18446462599280197632
def w215 : Nat := 2350879009782300672
def w216 : Nat := 14703352063426612428
def w217 : Nat := 53807350296816
def w218 : Nat := 35871566864544
def w219 : Nat := 18446687779573189836
def w220 : Nat := 71776119077928960
def w221 : Nat := 18446690266359201792
def w222 : Nat := 18446690262885335040
def w223 : Nat := 2351066653155961514
def w224 : Nat := 12297829380157087904
def w225 : Nat := 3526354380618997920
def w226 : Nat := 18446650246675046560
def w227 : Nat := 18446556423114461264
def w228 : Nat := 6148914690078543952
def w229 : Nat := 18398892597512830800
def w230 : Nat := 18446742978491907840
def w231 : Nat := 225179968785612
def w232 : Nat := 9946914504871414282
def w233 : Nat := 17271286633750768298
def w234 : Nat := 2350914879917566634
def w235 : Nat := 8129121367951962320
def w236 : Nat := 14855913004077862442
def w237 : Nat := 17348130476094714048
def w238 : Nat := 18446686902527511552
def w239 : Nat := 281255930036172
def w240 : Nat := 17325471396866846832
def w241 : Nat := 17352598960070512848
def w242 : Nat := 9570883647504554
def w243 : Nat := 2459715994191571626
def w244 : Nat := 67553998705459200
def w245 : Nat := 45036684015837344
def w246 : Nat := 67555026023756016
def w247 : Nat := 18446463290222518432
def w248 : Nat := 18401426606206681088
def w249 : Nat := 11529390970613309440
def w250 : Nat := 9259542123273814144
def w251 : Nat := 17005851681654631424
def w252 : Nat := 1220494122279768304
def w253 : Nat := 18420003542893920160
def w254 : Nat := 16069088665292300032
def w255 : Nat := 18379189044211875840
def w256 : Nat := 14767528512750406896
def w257 : Nat := 17072196900484849824
def w258 : Nat := 14700029562624999168
def w259 : Nat := 18419899089289257120
def w260 : Nat := 9268549459969605792
def w261 : Nat := 13902824189954408688
def w262 : Nat := 18446463474919538892
def w263 : Nat := 13902613083721826544
def w264 : Nat := 3526319539844284656
def w265 : Nat := 3074316605982386858
def w266 : Nat := 768614333720210090
def w267 : Nat := 2353729670319055018
def w268 : Nat := 14916149568230969088
def w269 : Nat := 45223643405396650
def w270 : Nat := 4042322160
def w271 : Nat := 18446463629540720880
def w272 : Nat := 14757170903632576704
def w273 : Nat := 71776325222793264
def w274 : Nat := 18446744072837188608
def w275 : Nat := 2488276762212442760
def w276 : Nat := 15948897012544438272
def w277 : Nat := 904111420840086668
def w278 : Nat := 1085086035472220160
def w279 : Nat := 15948653659115814912
def w280 : Nat := 15010726604084146416
def w281 : Nat := 15948653659697381376
def w282 : Nat := 17361641477643444384
def w283 : Nat := 18446742978476179200
def w284 : Nat := 225179981368524
def w285 : Nat := 3512861311358742720
def w286 : Nat := 3473866752
def w287 : Nat := 18446650250148948650
def w288 : Nat := 6148820867675914240
def w289 : Nat := 281470681755888
def w290 : Nat := 2497996591033133738
def w291 : Nat := 3526583422635012336
def w292 : Nat := 9809552620260591650
def w293 : Nat := 224303794670592
def w294 : Nat := 12297679846609920682
def w295 : Nat := 17361430371684593904
def w296 : Nat := 9757796331596458
def w297 : Nat := 13775712468136176
def w298 : Nat := 1081144286285725440
def w299 : Nat := 18432332555757604044
def w300 : Nat := 57646071807790284
def w301 : Nat := 18442505391958978800
def w302 : Nat := 38430714538526856
def w303 : Nat := 9570879354831018
def w304 : Nat := 18446744069987281578
def w305 : Nat := 15046614663075745872
def w306 : Nat := 47850750335713280
def w307 : Nat := 14757395259826621644
def w308 : Nat := 14757395255531719884
def w309 : Nat := 18378925161421209600
def w310 : Nat := 22518342007918672
def w311 : Nat := 47888860162171562
def w312 : Nat := 67607802581889264
def w313 : Nat := 18446687778714209484
def w314 : Nat := 14757451334916308940
def w315 : Nat := 2497847056881296042
def w316 : Nat := 3526372315597123824
def w317 : Nat := 5832250510525092080
def w318 : Nat := 9223512776490647552
def w319 : Nat := 5533882482476993740
def w320 : Nat := 14721365912184474700
def w321 : Nat := 9280934547926319308
def w322 : Nat := 6845575888801652480
def w323 : Nat := 9259626012575059148
def w324 : Nat := 14974187289516638208
def w325 : Nat := 3689292520605548544
def w326 : Nat := 9259577445084864672
def w327 : Nat := 14699974363705298124
def w328 : Nat := 13835269164735971328
def w329 : Nat := 922126094231669964
def w330 : Nat := 13889101254044418048
def w331 : Nat := 1152640029898506240
def w332 : Nat := 18216198479838769152
def w333 : Nat := 13907046108447621312
def w334 : Nat := 14703351238792891404
def w335 : Nat := 18446744070223048752
def w336 : Nat := 18446462598748569600
def w337 : Nat := 14770681912099602672
def w338 : Nat := 3530593616420352048
def w339 : Nat := 13889366167627297008
def w340 : Nat := 3746770585305219072
def w341 : Nat := 2497808943911927808
def w342 : Nat := 2497847056870146048
def w343 : Nat := 18446744069996159658
def w344 : Nat := 581575338
def w345 : Nat := 821047536
def w346 : Nat := 14699749187159851008
def w347 : Nat := 18374966859431673600
def w348 : Nat := 868294004923223244
def w349 : Nat := 18432107379212156928
def w350 : Nat := 14771525306237779968
def w351 : Nat := 18446462598746210304
def w352 : Nat := 57420899543875584
def w353 : Nat := 18374966855136771840
def w354 : Nat := 57421775717204172
def w355 : Nat := 18446744069425769130
def w356 : Nat := 18398705676252610560
def w357 : Nat := 18229710309516177648
def w358 : Nat := 18446744069430374640
def w359 : Nat := 18432387754677305088
def w360 : Nat := 14757170083281174528
def w361 : Nat := 57421774858276044
def w362 : Nat := 71777217713851596
def w363 : Nat := 47851476766827178
def w364 : Nat := 14757395258954271744
def w365 : Nat := 18446744072850558156
def w366 : Nat := 18446744073692839680
def w367 : Nat := 14757395255545037004
def w368 : Nat := 3435973836
def w369 : Nat := 18374686483966525440
def w370 : Nat := 14699973487545339084
def w371 : Nat := 18374967735601659852
def w372 : Nat := 18374742555620291328
def w373 : Nat := 14757394382780943360
def w374 : Nat := 71776995247915212
def w375 : Nat := 14757170955172970700
def w376 : Nat := 876186697932
def w377 : Nat := 14699973487545338880
def w378 : Nat := 57421774858223820
def w379 : Nat := 18429010879589711808
def w380 : Nat := 18446744069430313200
def w381 : Nat := 18446744069427953868
def w382 : Nat := 14771750698387243008
def w383 : Nat := 47851479048563370
def w384 : Nat := 67555029245030640
def w385 : Nat := 71776123356119040
def w386 : Nat := 14757395255531667456
def w387 : Nat := 18446462602168762368
def w388 : Nat := 18446462598749552640
def w389 : Nat := 71777214277877760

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,2,1]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w2,w3],[w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 13599952493558414524
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,128]
def s1_QM : List Nat := [1,2,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[1,0,2,3]]
def s1_d_1 : List (List Nat) := [[w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w7,w2,w5],[w8,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12801]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 1871274198550714872
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_4 : SliceProp true s3_R s3_T (3689348814741910323,3,[2,3,0],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_5 : SliceProp true s3_R s3_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[2,0,1],true),(6148914691236517205,3,[2,3,1],false),(12297829382473034410,3,[1,2,3],false),(3689348814741910323,3,[2,3,0],false),(14757395258967641292,3,[0,2,3],false)]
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
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(3,1,2)]),(0,[(3,0,2)]),(1,[(3,0,1)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[3,4,5,6,7,8,11,12],[0,1,2,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,32,64,128,256,2048,4096]
def s3_QM : List Nat := [1,2,4,512,1024,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 9 9 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[2,0,1,3,5,4,11,6,13,9,12,10,20,14,15,16],[18,19,21,7,31,32,36,41,42,24,8,25,38,26,27,43],[23,22]]
def s3_d_3 : List (List Nat) := [[w9,w5,w10,w11],[w1,w2,w12,w11],[w7,w13,w5,w11],[w1,w2,w5,w14],[w1,w2,w15,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 5 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w1,w2,w5,w10,w11],[w17,w1,w2,w5,w11],[w7,w9,w5,w11],[w18,w7,w1,w5,w11],[w19,w2,w9,w5,w11],[w20,w1,w2,w5,w11],[w1,w2,w13,w5,w11],[w1,w2,w5,w21,w11],[w1,w22,w2,w5,w11],[w23,w2,w5,w3,w11],[w23,w1,w24,w5,w11],[w25,w2,w5,w3,w11],[w1,w2,w5,w26,w11],[w1,w2,w5,w15,w11],[w1,w2,w5,w15],[w19,w27,w2,w5,w11],[w1,w2,w5,w28,w11],[w1,w2,w5,w16,w11],[w1,w2,w16,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 5) (nx := s3_x_3) (decHints s3_P 25 [5089634059499344057,8269836920711]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 19 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w7,w1,w2,w5,w11],[w1,w2,w9,w5,w11],[w23,w1,w2,w5,w11],[w1,w2,w5,w3,w11],[w19,w1,w2,w5,w11],[w25,w1,w2,w5,w11],[w18,w1,w2,w5,w11],[w29,w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 19) (nx := s3_x_4) (decHints s3_P 158 [7278012848617369824,584958212128223456,16155014057172249408,5827863672537788720,12745469613148909659,77443530292933937,10213231629682410756,288830691968356368,16285493166278183957,4916853551436869632,175889239165773073,4822325480673331]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 8 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 8) (nx := s3_x_5) (decHints s3_P 24 [6638916185484910777,12763547837973115313,4]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,3,2]]
def s4_d_1 : List (List Nat) := [[w7,w30],[w19,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w7,w1,w5],[w19,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [4896]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 7378697629483820646
def s6_R : List Nat := [0,1]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4]
def s6_QM : List Nat := [1,8]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 2 2 4 5 15 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_1 : List (List Nat) := [[w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 2 := lowSearch s6_B s6_l_1 (by decide +kernel)

def s7_T : Nat := 1072436025342693090
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (14757395258967641292,2,[2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,3,1],true),(1085102592571150095,3,[3,0,1],false),(71777214294589695,3,[2,0,1],false),(14757395258967641292,2,[2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(3,1,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[2]],[1,5,6,7,9,10,11],[0,2,3,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,32,64,128,512,1024,2048]
def s7_QM : List Nat := [1,4,8,16,256,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,4,6,1,5,10,9,7,8]]
def s7_d_3 : List (List Nat) := [[w31,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [3]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w1,w2,w5,w32,w11],[w33,w1,w2,w5,w11],[w1,w2,w5,w11,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 1) (nx := s7_x_3) (decHints s7_P 7 [23090211]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 17 [11612956150547219712,33]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 10371948205204082672
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,6,7,8,9,10,11,15],[0,1,2,3,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,64,128,256,512,1024,2048,32768]
def s8_QM : List Nat := [1,2,4,8,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [2784]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9989136395632937632
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,7,9,11,15],[0,1,2,3,4,6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,128,512,2048,32768]
def s9_QM : List Nat := [1,2,4,8,16,64,256,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2016]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 9272490169774014638
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,3,[3,2,0],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,7,15],[0,4,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,128,32768]
def s10_QM : List Nat := [1,16,64,256,512,1024,2048,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 9851774511022115000
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,128,2048,32768]
def s11_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 9272540017164463620
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,7,[3,4,2,0],true) := mkSlice (w := 2) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (868082074056920076,4,[3,4,0],true) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SliceProp true s12_R s12_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SliceProp true s12_R s12_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SliceProp true s12_R s12_T (281470681808895,4,[3,0,1,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SliceProp true s12_R s12_T (71777214294589695,4,[4,0,1,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_13 : SliceProp true s12_R s12_T (57421771435671756,3,[2,0,4],true) := mkSlice (w := 2) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_14 : SliceProp true s12_R s12_T (14699973487531969536,3,[4,2,0],true) := mkSlice (w := 10) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_15 : SliceProp true s12_R s12_T (4222189076152335,3,[4,1,0],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,7,[3,4,2,0],true),(1085102592571150095,6,[1,0,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(9838263505978427528,4,[2,3,4],false),(3472328296227680304,4,[0,3,4],false),(868082074056920076,4,[3,4,0],true),(217020518514230019,4,[0,3,4],false),(11574427654092267680,4,[1,3,4],false),(281470681808895,4,[3,0,1,2],false),(71777214294589695,4,[4,0,1,2],false),(57421771435671756,3,[2,0,4],true),(14699973487531969536,3,[4,2,0],true),(4222189076152335,3,[4,1,0],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_15
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,1),(3,4,3)]),(0,[(3,1,3)]),(0,[(0,0,3)]),(0,[(0,1,3)]),(0,[(0,1,3),(2,0,1)]),(1,[(2,1,2)]),(1,[(2,1,3)]),(0,[(3,1,3),(0,0,1)]),(0,[(0,0,1),(1,0,1)]),(0,[(1,0,1)]),(1,[(1,2,3)]),(0,[(1,0,1),(0,4,3)]),(0,[(3,0,1),(3,4,3)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[3]],[2,9,10,11,13,15,17,18,19,21,23,31],[0,1,3,4,5,6,7,8,12,14,16,20,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,512,1024,2048,8192,32768,131072,262144,524288,2097152,8388608,2147483648]
def s12_QM : List Nat := [1,2,8,16,32,64,128,256,4096,16384,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 31 31 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,4,5,3,1,6,7,10,0,11,12,13,15,33,31,34],[18,32,35,37,38,39,40,41,20,14,46,19,16,27,45,26],[17,36,44,47,48,52,25,29,9,43,22,50,83,24,54,55],[61,62,8,42,63,68,77,81,82,53,57,59,60,30,28,71],[79,23,51,56,58,65,70,73,76,21,85,90,91,92,89,80],[98,49]]
def s12_d_3 : List (List Nat) := [[w35,w36,w5,w37],[w35,w38,w5,w37],[w35,w2,w39,w37],[w40,w7,w35,w37],[w8,w35,w41,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 5 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w35,w2,w5,w3,w37],[w1,w2,w5,w42,w37],[w1,w36,w5,w37,w43],[w35,w36,w5,w11,w44],[w19,w35,w2,w5,w37],[w35,w2,w5,w37,w45],[w1,w2,w5,w37,w46],[w1,w38,w5,w37,w43],[w1,w2,w39,w37,w43],[w47,w1,w2,w5,w37],[w48,w35,w2,w5,w37],[w1,w49,w39,w11,w44],[w7,w35,w2,w5,w37],[w8,w35,w2,w5,w37],[w35,w1,w41,w2,w37],[w40,w35,w1,w2,w37],[w50,w1,w2,w5,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 5) (nx := s12_x_3) (decHints s12_P 10 [8884242429208366651,19323]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 17 = s12_d_4.length := rfl
def s12_d_5_0 : List (List Nat) := [[w51,w1,w2,w5,w52,w11],[w53,w1,w2,w5,w11,w44],[w1,w2,w5,w3,w37,w43],[w35,w2,w5,w3,w11,w44],[w1,w2,w5,w42,w11,w44],[w1,w2,w5,w54,w11,w44],[w1,w36,w5,w37,w11,w44],[w1,w36,w5,w11,w44,w43],[w51,w1,w36,w5,w11,w44],[w1,w2,w5,w11,w55,w44],[w19,w1,w2,w5,w37,w43],[w1,w2,w5,w56,w11,w44],[w19,w35,w2,w5,w11,w44],[w57,w1,w2,w5,w11,w44],[w58,w59,w1,w2,w5,w11],[w25,w60,w1,w2,w5,w37],[w25,w1,w61,w5,w11,w44],[w58,w25,w1,w2,w5,w37],[w25,w1,w62,w2,w5,w44],[w58,w1,w63,w5,w11,w44],[w58,w1,w2,w5,w11,w64],[w58,w65,w1,w2,w5,w37],[w1,w2,w5,w37,w66,w11],[w1,w2,w5,w37,w45,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 17) (nx := s12_x_4) (decHints s12_P 34 [13246048830554878824,13021167847436145842,13915496602347298839,6326]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := [[w1,w38,w5,w37,w11,w44],[w1,w2,w39,w37,w11,w44],[w48,w1,w2,w5,w37,w43],[w48,w1,w38,w5,w11,w44],[w48,w1,w2,w39,w11,w44],[w48,w1,w2,w67,w11,w44],[w35,w1,w2,w5,w37],[w68,w1,w2,w5,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 17) (nx := s12_x_4) (decHints s12_P 38 [12806860389212728219,1242368787330483852,14658226382613298059,13333763291763964732,0]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := (s12_d_5_0 ++ s12_d_5_1)
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append s12_l_5_0 s12_l_5_1)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 32 = s12_d_5.length := rfl
def s12_d_6_0 : List (List Nat) := [[w1,w2,w5,w26,w11,w44],[w1,w2,w5,w3,w37,w11,w44],[w1,w2,w5,w3,w11,w44,w43],[w51,w1,w2,w5,w3,w11,w44],[w1,w36,w5,w11,w44],[w1,w2,w5,w69,w11,w44],[w19,w1,w2,w5,w37,w11,w44],[w19,w1,w2,w5,w11,w44,w43],[w51,w19,w1,w2,w5,w11,w44],[w70,w1,w2,w5,w11,w44],[w25,w1,w2,w5,w11,w44,w71],[w72,w60,w1,w2,w5,w11,w44],[w72,w1,w2,w5,w11,w44],[w25,w60,w1,w2,w5,w11,w44],[w58,w25,w1,w2,w5,w11,w44],[w25,w1,w2,w5,w37,w44],[w51,w60,w1,w2,w5,w11],[w1,w2,w5,w73,w11,w44],[w1,w2,w5,w73,w44],[w74,w1,w2,w5,w11],[w1,w63,w5,w11,w44],[w1,w2,w75,w11,w44],[w1,w2,w5,w76,w11,w44],[w58,w65,w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelN true s12_T 6 s12_d_6_0 := levelStep_fast (nl := 32) (nx := s12_x_5) (decHints s12_P 375 [3771067070159011904,10613254318163234356,12916406380043830960,2574598845131063559,6293595036837959254,13382646280877106019,9671048108962955514,12734247431341081734,1412982166355426104,12732564293385373907,11072455051238071194,1049902834199956235,1196061068414558210,2387205292086254081,1276643333551143449,16330087570951912490,13405821484652994720,2485918828029089648,9287968412896662057,2377934083650086277,2172957137653850642,135492963389022695,6221254864204457374,2167329080545964513,3595594414725927398,2189280908725577502,15710157015766413794,1306962295135449265,1116282557471793408,12425697648895663382]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := [[w58,w1,w2,w5,w37,w11],[w77,w1,w2,w5,w11,w44],[w1,w2,w5,w78,w11,w44],[w1,w2,w79,w5,w11,w44],[w1,w2,w5,w37,w11,w45,w44],[w48,w1,w2,w5,w37,w11,w44],[w48,w1,w2,w5,w11,w44],[w1,w2,w5,w37,w43],[w35,w1,w2,w5,w11,w44],[w80,w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelN true s12_T 6 s12_d_6_1 := levelStep_fast (nl := 32) (nx := s12_x_5) (decHints s12_P 244 [11241003504133923474,9822878700903775404,16509643255022105413,7161302233558652785,8223929242468173928,3693910916885590128,13375706918686901044,1981853013221036325,6586971687207702816,17357718438508818664,6582872877350142992,814126081625430811,15265262971364527115,5479557050978914719,1986616922203556684,5082418700803250459,13604459826641962035,1572350885661580996,648817702146180638,4821298619945360]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := (s12_d_6_0 ++ s12_d_6_1)
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := (LevelN_append s12_l_6_0 s12_l_6_1)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 34 = s12_d_6.length := by decide +kernel
def s12_d_7_0 : List (List Nat) := [[w1,w2,w5,w3,w11,w44],[w19,w1,w2,w5,w11,w44],[w25,w1,w2,w5,w11,w44],[w1,w2,w5,w11,w81,w44],[w58,w1,w2,w5,w11,w44],[w27,w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_0 : LevelN true s12_T 7 s12_d_7_0 := levelStep_fast (nl := 34) (nx := s12_x_6) (decHints s12_P 350 [2181396083779715552,307904491229827139,76002299014820580,12877673707384475406,7149526538961963732,16387488747948868731,64181816691581728,4836373901509423332,13382646285037098582,6969417552445423866,13527139841559967562,8102064085120526892,1946611102763585760,13104087175842723291,1977563409258240861,10232598421884238759,16537464673409045477,137131368856428049,15140541049455370497,2893705572022099968,2464221277480488802,364244915272606276,16150475406599194373,887425783885990945,3325676821007174693,362548832415927591,148070887383237380,1505642643256778510,7347136162639441]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_1 : List (List Nat) := [[w1,w2,w5,w11,w34,w44],[w29,w1,w2,w5,w11,w44],[w1,w2,w5,w37,w11,w44],[w1,w2,w5,w11,w44,w43],[w51,w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_1 : LevelN true s12_T 7 s12_d_7_1 := levelStep_fast (nl := 34) (nx := s12_x_6) (decHints s12_P 298 [3474300481874837990,7142168263569338382,3765922166172869507,16366330712097166564,3775005502261625602,2189346514685276644,2180840706775335748,11881675473499002435,13164498626936947105,10795426274722156984,2468528549772000160,10426327645699553613,2493324759472505014,11101834412951712921,1234669244425054498,17992640339058092844,1013338302102757680,2170368620200379072,16293486950685741538,16243675796820136977,1019255113506496805,13989344976356911144,5412020579720760849,1954044104716983211,16330362359918627676,37251294302625]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7 : List (List Nat) := (s12_d_7_0 ++ s12_d_7_1)
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := (LevelN_append s12_l_7_0 s12_l_7_1)
def s12_x_7 := toC16 s12_d_7
theorem s12_n_7 : 11 = s12_d_7.length := rfl
def s12_d_8 : List (List Nat) := [[w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelN true s12_T 8 s12_d_8 := levelStep_fast (nl := 11) (nx := s12_x_7) (decHints s12_P 28 [14966783949621903848,5239021761214007238,14752590295753933979,10]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_l_8 (by decide +kernel)

def s13_T : Nat := 199002533702860736
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[6,7,8,9,10,11,12,13,14,15,17,22,23,25],[0,1,2,3,4,5,16,18,19,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [64,128,256,512,1024,2048,4096,8192,16384,32768,131072,4194304,8388608,33554432]
def s13_QM : List Nat := [1,2,4,8,16,32,65536,262144,524288,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_7 : List (List Nat) := [[w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [118752]) s13_cfg (LevelN_nil true s13_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 12601826995956002530
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,3,[3,0,1],false),(71777214294589695,3,[2,0,1],false)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,5,6,7,9,10,11,13,15],[0,2,3,4,8,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,32,64,128,512,1024,2048,8192,32768]
def s14_QM : List Nat := [1,4,8,16,256,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,4,3]]
def s14_d_4 : List (List Nat) := [[w1,w2,w5,w11,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [2]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 1) (nx := s14_x_4) (decHints s14_P 8 [284317063648]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 198724365850903234
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,6,7,9],[0,2,3,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,64,128,512]
def s15_QM : List Nat := [1,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1504]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9870352142957185274
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s16_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9870476456490629642
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,1,5),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (12297829382473034410,5,[2,3,4,1],true) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (281470681808895,3,[3,0,2],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (71777214294589695,3,[4,0,2],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (14355442858917939,3,[4,0,2],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (57421771435671756,3,[4,0,2],false) := mkSlice (w := 2) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (56294136361779,3,[3,0,2],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(12297829382473034410,5,[2,3,4,1],true),(17361641481138401520,5,[0,1,3,4],false),(13889313184910721216,4,[0,3,4],false),(11574427654092267680,4,[1,3,4],false),(4919131752989213764,4,[2,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(18374966859414961920,4,[0,1,2,4],false),(281470681808895,3,[3,0,2],false),(71777214294589695,3,[4,0,2],false),(14355442858917939,3,[4,0,2],false),(57421771435671756,3,[4,0,2],false),(56294136361779,3,[3,0,2],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(2,1,3)]),(0,[(1,2,3)]),(1,[(1,2,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[3]],[1,3,9,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,4,5,6,7,8,10,16,18,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728,2147483648]
def s17_QM : List Nat := [1,4,16,32,64,128,256,1024,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 17 17 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[7,0,3,4,11,2,1,5,6,8,9,10,12,17,19,20],[18,22,13,21,23,25,14,27,15,16,32,26]]
def s17_d_4 : List (List Nat) := [[w82,w83,w1,w2,w37],[w84,w85,w2,w11,w44],[w84,w86,w2,w11,w44],[w1,w2,w87,w5,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [3]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w51,w1,w2,w88,w5,w11],[w82,w83,w1,w2,w11,w44],[w82,w1,w2,w5,w37,w11],[w84,w1,w2,w5,w11,w44],[w84,w1,w2,w11,w44],[w1,w2,w5,w37,w43],[w1,w2,w87,w5,w11,w44],[w1,w2,w89,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 38 [7517266647987746627,11578950029724071345,12700233704625806154,4]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 8 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w1,w2,w90,w5,w11,w44],[w82,w1,w2,w5,w11,w44],[w1,w2,w5,w37,w11,w44],[w1,w2,w5,w11,w44,w43],[w51,w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 8) (nx := s17_x_5) (decHints s17_P 167 [16360277142595393335,2964066745782014785,1036699208781363892,16655281346041741584,12745756157980720048,11967781739520177155,10035341867477938358,7710418749265529666,72226198765951888,482045700023017825,1156967811910787216,12732155534736302593,38889762816]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 5 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 5) (nx := s17_x_6) (decHints s17_P 34 [9621242985852264929,12869918525993938453,220678434478886]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 66122610675214890
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,6,14),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,9,11,13,14,15,17,19,21,22,23],[0,2,4,6,7,8,10,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,512,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608]
def s18_QM : List Nat := [1,4,16,64,128,256,1024,4096,65536,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_6 : List (List Nat) := [[w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [114656]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 9847305339851548680
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,5,13),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s19_B s14_B s14_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,11,13,15,19,21,23,27,31],[0,1,2,4,5,6,7,8,9,10,12,14,16,17,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,2048,8192,32768,524288,2097152,8388608,134217728,2147483648]
def s19_QM : List Nat := [1,2,4,16,32,64,128,256,512,1024,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_6 : List (List Nat) := [[w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [143328]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 9262356915991249034
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [2,8,128,32768]
def s20_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 4095 4 12 4096 68736258049 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 12172289627275438316
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s21_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 9259592752348311180
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (71777214294589695,4,[1,0,2,4],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (14757395258967641292,3,[4,2,0],true) := mkSlice (w := 2) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (57421771435671756,3,[4,2,0],true) := mkSlice (w := 2) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (14699973487531969536,3,[4,2,0],true) := mkSlice (w := 10) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false),(12297829382473034410,4,[1,2,3,4],false),(71777214294589695,4,[1,0,2,4],false),(281470681808895,4,[0,1,3,2],false),(14757395258967641292,3,[4,2,0],true),(57421771435671756,3,[4,2,0],true),(14699973487531969536,3,[4,2,0],true)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,7,9,10,11,13,15,23,31],[0,1,4,5,6,8,12,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,128,512,1024,2048,8192,32768,8388608,2147483648]
def s22_QM : List Nat := [1,2,16,32,64,256,4096,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 7 7 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,5,2,1,4,3,6,13,7,8,16,9,10,11,12,14],[15,17,18,19,20,22,21,23]]
def s22_d_4 : List (List Nat) := [[w40,w7,w1,w11,w44],[w30,w25,w2,w5,w44],[w1,w2,w5,w44,w71],[w1,w2,w75,w11,w44],[w1,w2,w91,w11,w44],[w1,w2,w5,w11,w92],[w40,w1,w41,w11,w44],[w1,w41,w2,w11,w92],[w93,w1,w41,w2,w11],[w94,w1,w41,w11,w44],[w95,w2,w5,w11,w44],[w40,w96,w2,w11,w44],[w40,w95,w2,w11,w44],[w97,w1,w2,w5,w44],[w1,w2,w5,w44,w98],[w51,w1,w2,w5,w99],[w100,w1,w2,w5,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [17]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 17 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w7,w1,w2,w5,w11,w44],[w30,w1,w2,w5,w11,w44],[w19,w1,w2,w5,w11,w44],[w25,w1,w2,w5,w44],[w58,w1,w2,w5,w11,w44],[w1,w41,w2,w5,w11,w44],[w1,w41,w2,w11,w44],[w40,w1,w2,w5,w11,w44],[w40,w1,w2,w11,w44],[w18,w1,w2,w5,w44],[w94,w1,w2,w5,w11,w44],[w1,w2,w5,w11,w44,w99],[w82,w1,w2,w5,w11,w44],[w51,w1,w2,w5,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 17) (nx := s22_x_4) (decHints s22_P 86 [4121111083971346720,7022584202615528209,12904679097238230551,6996366311500247558,4912215669249021508,5841171245137861152,23217]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 14 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 14) (nx := s22_x_5) (decHints s22_P 39 [5899745211742499128,3315031178791826099,399548583538766170,39710]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 182961526633267850
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [2,8,128,512]
def s23_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 4095 4 12 4096 68736258049 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 777445748555516618
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,64,128,512,2048]
def s24_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 12451517064844979404
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s25_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 9845019008500271264
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide +kernel)
def s26_PM : List Nat := [32,128,2048,32768]
def s26_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 4095 4 12 4096 68736258049 281474976710655 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 9845107313027897584
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,4,[2,0,4,3],false) := mkSlice (w := 0) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (281470681808895,4,[1,2,0,3],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (187647121205930,3,[1,2,3],false) := mkSlice (w := 1) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceD := [(3689348814741910323,4,[2,0,4,3],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[4,3,0,1],true),(18374966859414961920,4,[1,0,2,4],false),(281470681808895,4,[1,2,0,3],false),(18446462603027742720,4,[0,1,2,3],false),(187647121205930,3,[1,2,3],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,11,12,14,15,21,23,27,31],[0,1,2,3,8,9,10,13,16,17,18,19,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,128,2048,4096,16384,32768,2097152,8388608,134217728,2147483648]
def s27_QM : List Nat := [1,2,4,8,256,512,1024,8192,65536,131072,262144,524288,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 7 7 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,6,3,5,4]]
def s27_d_5 : List (List Nat) := [[w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 10 [146303959824]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 10991202603039758472
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,7,11,12,15],[0,1,2,4,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,128,2048,4096,32768]
def s28_QM : List Nat := [1,2,4,16,32,64,256,512,1024,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2784]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 612498895313832064
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s29_B s4_B s4_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[7,11],[0,1,2,3,4,5,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [128,2048]
def s29_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 16383 2 14 16384 16385 268435455 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2784]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 646276407923050744
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,16,32,64,128,2048]
def s30_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 9262367911107529354
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,17,25),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s31_B s30_B s30_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,4,[3,4,2,1],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,7,9,11,15,17,19,23,31],[0,2,4,5,6,8,10,12,13,14,16,18,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,128,512,2048,32768,131072,524288,8388608,2147483648]
def s31_QM : List Nat := [1,4,16,32,64,256,1024,4096,8192,16384,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def stop_T : Nat := 17352405099256684672
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,0,16),(5,16,48)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,9,[2,4,5,1,3],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,3,5,2],true) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,8,[4,5,0,1,3],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (12297641735351828480,7,[1,3,5,2],true) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,7,[4,0,2,1,3],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,7,[2,4,0,1,3],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14757395258967641292,7,[2,4,5,0,3],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18374966859414961920,7,[2,4,5,0,1],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17361641477096079360,6,[4,0,1,3],false) := mkSlice (w := 36) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4042322160,6,[4,0,1,3],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (2863311530,6,[4,2,1,3],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71777214294589695,6,[2,1,4,0,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3689348814741910323,6,[2,3,4,0,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4294901760,5,[1,3,0,2],true) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (65535,5,[0,2,1,3],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12297829379609722880,5,[2,4,1,3],false) := mkSlice (w := 33) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (281470681743360,5,[0,2,1,3],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (12249977906276641280,5,[2,4,5,1],false) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (11574427654092267680,5,[4,5,1,3],false) := mkSlice (w := 5) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (9838263505978427528,5,[2,4,5,3],false) := mkSlice (w := 3) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,1,3,5],true) := mkSlice (w := 20) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (264913582817280,4,[0,1,3],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (11574251045037015040,4,[5,1,3],false) := mkSlice (w := 21) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (11574427651397386240,4,[4,1,3],false) := mkSlice (w := 37) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (43690,4,[2,1,3],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (2863267840,4,[1,3,2],true) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (187647121162240,4,[2,1,3],false) := mkSlice (w := 33) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (61680,4,[0,1,3],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4042260480,4,[1,3,0],true) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (6148914691236517205,5,[4,2,5,1,3],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (6148820867675914240,4,[1,3,5,2],true) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (2459565876494606882,4,[3,2,4,5],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (4919131752989213764,4,[4,2,5,3],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (47851476196393130,4,[1,2,4,5],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (6124988953138320640,4,[4,2,5,1],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (17294086455919964160,4,[4,5,0,1],false) := mkSlice (w := 12) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (13889313184910721216,4,[4,5,0,3],false) := mkSlice (w := 6) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (71777214277877760,4,[2,1,4,0],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (3689348813882916864,4,[2,3,4,0],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (858993459,4,[3,4,0,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (3689292520605548544,4,[5,0,2,3],true) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (71776119077928960,4,[5,0,2,1],true) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (16711935,4,[1,4,0,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (14355442858917939,4,[4,2,5,0],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (3674993371882992384,4,[2,4,0,5],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (57421771435671756,4,[2,4,0,5],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (47850746051952640,3,[5,2,1],true) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (6124895494649937920,3,[1,5,2],true) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (12249790989299875840,3,[1,5,2],true) := mkSlice (w := 25) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (11141290,3,[1,4,2],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (572662306,3,[3,4,2],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (808464432,3,[3,4,0],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (3472328295419215872,3,[3,4,0],false) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (14355223815585792,3,[0,5,2],true) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (15728880,3,[1,4,0],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (67555025202708480,3,[1,4,0],false) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (9838113388281462784,3,[3,5,2],true) := mkSlice (w := 19) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (4919056694140731392,3,[3,5,2],true) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (2459528347070365696,3,[5,2,3],true) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,9,[2,4,5,1,3],false),(18446462603027742720,8,[0,1,3,5,2],true),(17361641481138401520,8,[4,5,0,1,3],false),(12297641735351828480,7,[1,3,5,2],true),(4294967295,7,[4,0,2,1,3],false),(18446744069414584320,7,[2,4,0,1,3],false),(14757395258967641292,7,[2,4,5,0,3],false),(18374966859414961920,7,[2,4,5,0,1],false),(17361641477096079360,6,[4,0,1,3],false),(4042322160,6,[4,0,1,3],false),(2863311530,6,[4,2,1,3],false),(71777214294589695,6,[2,1,4,0,5],false),(3689348814741910323,6,[2,3,4,0,5],false),(4294901760,5,[1,3,0,2],true),(65535,5,[0,2,1,3],false),(12297829379609722880,5,[2,4,1,3],false),(281470681743360,5,[0,2,1,3],false),(12249977906276641280,5,[2,4,5,1],false),(11574427654092267680,5,[4,5,1,3],false),(9838263505978427528,5,[2,4,5,3],false),(17361376567555522560,5,[0,1,3,5],true),(264913582817280,4,[0,1,3],false),(11574251045037015040,4,[5,1,3],false),(11574427651397386240,4,[4,1,3],false),(43690,4,[2,1,3],false),(2863267840,4,[1,3,2],true),(187647121162240,4,[2,1,3],false),(61680,4,[0,1,3],false),(4042260480,4,[1,3,0],true),(6148914691236517205,5,[4,2,5,1,3],false),(6148820867675914240,4,[1,3,5,2],true),(2459565876494606882,4,[3,2,4,5],false),(4919131752989213764,4,[4,2,5,3],false),(47851476196393130,4,[1,2,4,5],false),(6124988953138320640,4,[4,2,5,1],false),(17294086455919964160,4,[4,5,0,1],false),(13889313184910721216,4,[4,5,0,3],false),(71777214277877760,4,[2,1,4,0],false),(3689348813882916864,4,[2,3,4,0],false),(858993459,4,[3,4,0,2],false),(3689292520605548544,4,[5,0,2,3],true),(71776119077928960,4,[5,0,2,1],true),(16711935,4,[1,4,0,2],false),(14355442858917939,4,[4,2,5,0],false),(3674993371882992384,4,[2,4,0,5],false),(57421771435671756,4,[2,4,0,5],false),(47850746051952640,3,[5,2,1],true),(6124895494649937920,3,[1,5,2],true),(12249790989299875840,3,[1,5,2],true),(11141290,3,[1,4,2],false),(572662306,3,[3,4,2],false),(808464432,3,[3,4,0],false),(3472328295419215872,3,[3,4,0],false),(14355223815585792,3,[0,5,2],true),(15728880,3,[1,4,0],false),(67555025202708480,3,[1,4,0],false),(9838113388281462784,3,[3,5,2],true),(4919056694140731392,3,[3,5,2],true),(2459528347070365696,3,[5,2,3],true)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_55
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_56
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_57
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_58
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(6,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,3,4),(3,5,0)]),(7,[(0,0,3)]),(0,[(0,0,3)]),(2,[(0,2,3)]),(0,[(0,3,4)]),(0,[(0,3,4),(2,0,3)]),(2,[(2,3,4),(0,2,4)]),(0,[(0,1,3),(2,0,3)]),(21,[(0,0,2)]),(7,[(0,0,3),(0,0,2)]),(21,[(0,0,1)]),(0,[(0,1,2),(2,0,3)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,4)]),(2,[(2,2,4)]),(22,[(0,0,1)]),(9,[(1,1,3)]),(6,[(2,0,4),(0,0,3)]),(0,[(0,0,4)]),(0,[(2,0,3),(0,0,4)]),(1,[(0,0,4),(2,5,1)]),(8,[(2,1,2)]),(0,[(2,0,4),(0,0,3)]),(1,[(0,0,4),(2,5,2)]),(8,[(2,1,3)]),(6,[(0,0,3),(1,5,4)]),(0,[(2,0,3),(0,3,4),(0,0,4)]),(3,[(3,0,3),(0,0,1)]),(0,[(2,0,4),(0,3,4)]),(2,[(2,2,4),(0,3,4)]),(7,[(0,0,3),(1,5,4)]),(0,[(2,0,4),(0,3,4),(0,0,3)]),(2,[(2,2,4),(2,2,3),(0,3,4)]),(6,[(2,0,4)]),(7,[(2,0,4)]),(6,[(2,0,4),(0,5,3)]),(6,[(0,0,2)]),(6,[(2,0,2),(3,5,0)]),(25,[(3,0,2),(0,0,1)]),(3,[(3,0,3),(0,2,3)]),(3,[(3,1,3),(0,2,3)]),(2,[(2,2,4),(2,2,3)]),(2,[(0,3,4)]),(0,[(0,3,4),(0,0,4)]),(1,[(0,0,4),(0,1,2)]),(3,[(0,0,1)]),(20,[(0,1,2)]),(22,[(0,1,2)]),(13,[(0,2,3),(0,0,1)]),(4,[(0,1,2),(2,5,4)]),(7,[(2,0,4),(3,5,2)]),(9,[(2,1,3)]),(3,[(3,1,3),(0,0,1)]),(17,[(2,0,3),(1,4,2)]),(7,[(0,0,2)]),(6,[(0,0,3),(0,0,2)]),(21,[(2,0,2)]),(0,[(0,1,4),(0,0,4)]),(0,[(0,1,2),(0,0,4)]),(8,[(2,1,3),(1,4,0)]),(0,[(2,1,2),(0,0,4)]),(1,[(3,2,4)]),(7,[(2,1,4)]),(2,[(0,0,3)]),(0,[(0,3,4),(1,5,0)]),(3,[(0,0,1),(3,4,3)]),(17,[(1,0,3)]),(2,[(0,3,4),(3,5,2)]),(0,[(0,3,4),(0,5,0)]),(16,[(0,2,3)]),(16,[(0,2,3),(3,4,1)]),(7,[(2,0,4),(0,5,3)]),(46,[(1,0,1)]),(4,[(0,1,2),(1,3,4)]),(9,[(1,2,3)]),(10,[(1,2,3)]),(0,[(0,3,4),(1,3,4)]),(2,[(0,3,4),(1,3,4)]),(3,[(0,0,1),(1,0,1)]),(7,[(2,0,4),(0,0,3)]),(44,[(0,0,2)]),(6,[(0,0,1)]),(7,[(0,0,1)]),(20,[(2,1,2)]),(2,[(1,3,4),(0,5,2)]),(8,[(1,2,3)]),(2,[(1,3,4)]),(20,[(1,1,2)]),(2,[(3,3,4),(3,5,2)]),(2,[(2,3,4)]),(3,[(2,0,1),(0,2,3)]),(1,[(2,1,2),(0,0,4)]),(0,[(0,1,4),(3,5,0)]),(0,[(0,0,4),(3,5,3)]),(1,[(0,2,4),(3,5,1)]),(0,[(0,1,3),(3,5,0)]),(1,[(3,1,4)]),(1,[(0,1,4)]),(1,[(0,2,4)]),(0,[(0,3,4),(0,0,3)]),(7,[(0,1,2)]),(7,[(2,1,2)]),(0,[(2,3,4)]),(0,[(2,3,4),(0,0,4)]),(3,[(2,0,1),(0,1,3)]),(0,[(0,1,3),(0,0,3)]),(3,[(0,0,3)]),(0,[(2,1,4),(0,0,4)]),(24,[(0,0,1)]),(6,[(0,1,2)]),(6,[(2,1,2)]),(0,[(2,0,4),(3,5,3)]),(0,[(2,0,4),(1,5,2)]),(3,[(3,1,3)]),(7,[(2,0,4),(1,5,2)]),(26,[(2,0,2)]),(1,[(3,2,4),(1,5,3)]),(0,[(2,0,4),(2,0,3)]),(6,[(1,0,4)]),(7,[(1,0,4)]),(0,[(2,0,4),(2,0,3),(0,3,4)]),(7,[(2,3,4)]),(7,[(2,3,4),(1,0,4)]),(1,[(3,2,4),(3,1,4),(0,1,2)]),(24,[(2,0,2),(2,0,1)]),(7,[(2,0,4),(0,1,4),(2,1,2)]),(7,[(2,0,4),(0,1,2)]),(6,[(2,0,4),(0,1,2)]),(7,[(2,0,4),(2,1,2)]),(6,[(2,0,4),(2,1,2)]),(3,[(3,1,3),(3,0,3)]),(6,[(2,0,4),(2,1,4)]),(0,[(2,0,2),(0,3,4)]),(6,[(2,0,2)]),(7,[(3,1,3)]),(44,[(2,1,3)]),(0,[(2,0,2),(2,0,4)]),(7,[(2,0,2)]),(6,[(2,3,4),(3,5,0)]),(16,[(0,2,3),(3,4,0)]),(6,[(2,3,4)]),(0,[(2,0,2)]),(6,[(2,0,4),(1,5,2)]),(16,[(1,2,3)]),(16,[(0,2,3),(1,2,3)]),(40,[(1,0,2)]),(13,[(0,0,1)]),(6,[(2,0,4),(2,0,3)]),(17,[(2,0,3)]),(21,[(0,1,2)]),(28,[(0,0,1)]),(40,[(2,0,2)]),(25,[(0,0,1)]),(6,[(2,0,4),(3,5,2)]),(40,[(0,1,2),(2,0,2)]),(52,[(2,1,2)]),(26,[(0,1,2)]),(26,[(0,1,2),(1,1,2)]),(3,[(1,0,3)]),(13,[(0,2,3),(1,4,0)]),(25,[(1,0,2),(2,3,1)]),(13,[(0,2,3),(2,4,1)]),(13,[(0,2,3),(2,4,0)]),(58,[(1,0,1)]),(13,[(0,2,3),(1,4,1)]),(26,[(2,0,1)]),(19,[(2,0,3),(3,2,3)]),(1,[(0,1,2),(1,5,3)]),(6,[(1,2,4)]),(6,[(2,2,4)]),(1,[(1,1,2)]),(3,[(1,0,1)]),(6,[(2,1,2),(0,0,1)]),(0,[(2,0,2),(1,3,4)]),(0,[(2,0,2),(0,3,4),(1,3,4)]),(0,[(1,3,4)]),(6,[(2,1,2),(0,1,2)]),(1,[(1,2,3)]),(1,[(2,1,3)]),(3,[(2,0,2)]),(0,[(1,3,4),(0,5,0)]),(3,[(1,0,1),(0,4,3)]),(0,[(3,3,4),(3,5,0)]),(2,[(3,3,4)]),(1,[(3,1,2),(3,5,4)]),(3,[(3,0,1),(3,4,3)]),(0,[(2,3,4),(1,5,2)]),(1,[(2,1,2),(1,5,3)]),(0,[(0,0,1),(2,3,4)]),(16,[(2,2,3)]),(1,[(2,1,2)]),(0,[(2,1,2),(0,0,1),(2,3,4)]),(0,[(2,1,2),(2,3,4)]),(0,[(2,0,2),(2,3,4)]),(1,[(3,3,4),(2,1,2)]),(0,[(0,1,2),(2,3,4)]),(3,[(2,0,1),(1,4,2)]),(3,[(2,0,1),(0,1,2)]),(6,[(3,1,3),(3,5,0)]),(7,[(2,1,2),(3,1,3)]),(0,[(0,1,4),(3,5,3)]),(3,[(2,0,1)]),(7,[(3,2,3)]),(0,[(1,2,3)]),(1,[(1,1,3)]),(0,[(1,2,4),(0,5,3)]),(0,[(3,2,3)]),(0,[(3,2,4),(3,5,3)]),(1,[(2,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[1,2,1]],[7,13,16,17,18,19,20,22,23,24,25,39,45,52,62,63],[0,3,5,6,9,12,15,21,26,27,30,31,37,47,48,53])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [128,8192,65536,131072,262144,524288,1048576,4194304,8388608,16777216,33554432,549755813888,35184372088832,4503599627370496,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,8,32,64,512,4096,32768,2097152,67108864,134217728,1073741824,2147483648,137438953472,140737488355328,281474976710656,9007199254740992]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 270 270 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[21,14,51,39,11,8,37,4,9,47,12,3,5,18,49,13],[17,6,7,22,10,52,1,31,38,24,30,20,2,32,40,16],[23,46,29,53,34,19,35,54,44,42,43,15,0,50,41,57],[135,45,126,25,61,106,55,33,28,62,26,36,59,103,133,161],[162,94,146,56,48,128,139,138,95,27,286,58,150,308,65,251],[279,175,142,170,147,285,347,171,271,277,284,114,326,63,143,231],[280,290,298,299,325,70,144,105,274,283,131,296,297,306,350,270],[272,273,278,281,307,309,318,319,323,329,349,352,354,388,78,167],[287,289,300,311,320,330,336,338,339,381,96,89,198,275,276,282],[301,305,312,327,332,337,344,137,232,317,322,328,331,335,340,342],[343,346,351,359,364,371,386,387,86,107,428,434,136,391,291,294],[302,303,310,314,316,446,334,341,353,357,362,493,374,378,379,380],[382,502,384,130,203,393,405,484,523,182,122,132,288,293,295,304],[313,315,321,324,348,355,356,358,360,363,385,134,148,181,394,395],[398,406,412,432,433,438,478,477,489,520,84,194,174,243,239,163],[292,205,429,345,361,367,370,372,375,495,377,389,111,373,392,402],[403,407,409,410,427,430,452,453,459,460,469]]
def stop_d_2 : List (List Nat) := [[w101,w102,w103],[w24,w102,w104],[w24,w105,w103],[w24,w106,w107]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 4 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w30,w101,w102,w44],[w30,w24,w105,w44],[w108,w106,w109,w110],[w111,w102,w112,w44],[w113,w102,w109,w44],[w108,w101,w103,w110],[w108,w24,w104,w110],[w114,w24,w102,w103],[w113,w101,w102,w44],[w113,w24,w105,w44],[w111,w24,w102,w106],[w111,w24,w115,w44],[w113,w24,w107,w44],[w116,w2,w106,w11],[w113,w116,w117,w11],[w2,w106,w118,w11],[w119,w2,w118,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 4) (nx := stop_x_2) (decHints stop_P 10 [18239389324381647935,28144333957185347]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 17 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w114,w108,w112,w44,w110],[w120,w2,w102,w112,w44],[w114,w30,w24,w102,w44],[w30,w24,w2,w121,w44],[w120,w122,w24,w102,w44],[w108,w123,w112,w44,w110],[w108,w30,w109,w44,w110],[w124,w2,w112,w11,w44],[w108,w109,w112,w44,w110],[w113,w2,w102,w106,w11],[w125,w2,w11,w103,w110],[w113,w2,w126,w11,w110],[w125,w2,w106,w11,w110],[w113,w2,w127,w11,w110],[w113,w2,w115,w11,w44],[w113,w2,w102,w11,w103],[w113,w124,w2,w11,w44],[w123,w30,w24,w102,w44],[w128,w30,w102,w129,w44],[w124,w30,w24,w129,w44],[w130,w30,w131,w44,w110],[w128,w130,w30,w88,w110],[w132,w30,w24,w44,w110],[w30,w133,w24,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 10 [18231401838946677823,2409473707852]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w123,w134,w24,w44,w110],[w123,w30,w24,w135,w110],[w136,w129,w44,w137],[w108,w138,w112,w44,w110],[w139,w108,w112,w44,w110],[w2,w102,w112,w11,w103],[w108,w112,w129,w103,w110],[w2,w102,w106,w112,w11],[w108,w106,w112,w129,w110],[w113,w102,w112,w129,w44],[w111,w108,w112,w44,w110],[w113,w108,w109,w44,w110],[w108,w140,w2,w103,w110],[w113,w140,w2,w102,w44],[w114,w108,w24,w103,w110],[w120,w24,w2,w102,w103],[w114,w113,w24,w102,w44],[w113,w24,w2,w121,w44],[w120,w24,w2,w115,w44],[w113,w24,w102,w129,w103],[w113,w24,w102,w106,w129],[w111,w108,w24,w106,w110],[w113,w24,w115,w129,w44],[w24,w115,w129,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 33 [18243910520478513979,2248970082316533603,16281954610687500798,5979321115274699535,17514362564949439807,3435417415989308685,0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w113,w141,w2,w11,w44],[w113,w130,w102,w129,w44],[w111,w113,w24,w102,w44],[w113,w128,w102,w129,w44],[w113,w124,w24,w129,w44],[w108,w130,w1,w129,w142],[w108,w138,w24,w106,w110],[w2,w143,w106,w11,w137],[w113,w2,w144,w44,w137],[w2,w115,w5,w11,w103],[w113,w2,w145,w44,w137],[w113,w124,w2,w88,w11],[w82,w113,w124,w2,w11],[w113,w2,w146,w11,w44],[w108,w147,w144,w44,w137],[w113,w2,w148,w11,w44],[w113,w2,w102,w149,w44],[w150,w108,w2,w103,w110],[w108,w2,w151,w11,w103],[w108,w2,w115,w11,w103],[w2,w115,w11,w103,w110],[w113,w2,w115,w11,w103],[w2,w102,w115,w11,w103],[w2,w115,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 17 [3423850893349302075,950527516611642101,1084819952832143357,1251]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w2,w102,w106,w11,w103],[w113,w2,w102,w152,w103],[w153,w113,w102,w11,w103],[w113,w117,w102,w11,w103],[w154,w113,w2,w102,w103],[w113,w2,w155,w11,w103],[w113,w116,w2,w11,w103],[w113,w2,w156,w106,w11],[w113,w2,w155,w106,w11],[w119,w113,w2,w11,w44],[w113,w124,w2,w106,w11],[w108,w2,w106,w11,w157],[w158,w108,w2,w106,w11],[w113,w159,w2,w106,w11],[w108,w2,w106,w151,w11],[w108,w2,w106,w115,w11],[w113,w2,w106,w115,w11],[w2,w102,w106,w115,w11],[w113,w2,w102,w106,w152],[w153,w113,w102,w106,w11],[w119,w113,w2,w106,w11],[w113,w2,w160,w11,w44],[w113,w2,w161,w11,w44],[w113,w2,w145,w44,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 21 [2247561062677410575,14222352222272762111,1005164609248666100,18315870364039700270,3376]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w113,w2,w163,w11,w44],[w113,w2,w156,w11,w103],[w113,w2,w118,w11,w44],[w2,w118,w11,w44],[w150,w113,w2,w102,w44],[w113,w2,w121,w11,w44],[w113,w2,w102,w11,w164],[w113,w2,w102,w165,w11],[w113,w2,w115,w152,w44],[w153,w113,w115,w11,w44],[w113,w2,w166,w11,w44],[w154,w113,w2,w102,w44],[w113,w124,w2,w11,w103],[w113,w116,w2,w11,w44],[w113,w2,w167,w11,w44],[w113,w124,w2,w152,w44],[w153,w113,w124,w11,w44],[w113,w168,w2,w11,w44],[w169,w113,w2,w11,w44],[w113,w159,w2,w11,w103],[w108,w2,w115,w144,w44],[w113,w2,w170,w11,w44],[w58,w113,w124,w2,w11],[w159,w1,w2,w106,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 25 [1126448628390740751,15928657678719512819,17343608442772983565,17560329959996329485,210236280290]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ (stop_d_4_3 ++ stop_d_4_4)))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 (LevelN_append stop_l_4_3 stop_l_4_4)))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 120 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w30,w171,w172,w11,w44],[w30,w171,w173,w11,w44],[w120,w122,w24,w174,w44,w110],[w108,w30,w140,w2,w44,w110],[w120,w108,w2,w112,w44,w110],[w120,w30,w24,w2,w102,w44],[w30,w2,w175,w11,w44,w176],[w177,w108,w178,w30,w2,w11],[w108,w179,w30,w2,w11,w180],[w83,w130,w2,w112,w44,w110],[w181,w30,w24,w2,w44],[w181,w30,w182,w2,w11],[w2,w106,w112,w5,w11,w110],[w30,w2,w102,w112,w11,w44],[w108,w30,w112,w129,w44,w110],[w123,w24,w112,w5,w44,w110],[w30,w24,w109,w5,w44,w110],[w183,w2,w112,w11,w44,w110],[w2,w102,w112,w11,w44],[w108,w112,w129,w44,w110],[w130,w2,w112,w88,w11,w110],[w24,w109,w112,w5,w44,w110],[w24,w112,w88,w129,w44,w110],[w108,w30,w2,w106,w11,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 91 [3266618655678147676,3251137330897837133,11483154537120547039,17672074303092245488,16113087620747157347,6134127042361161840,16184441737466072235,9164152532156549330,6864596747871441394,6572426147864710643,16281325958675107387,12845382412652060475,1061371153705333450]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w113,w2,w184,w11,w103,w110],[w113,w2,w106,w184,w11,w110],[w113,w108,w2,w106,w11,w110],[w113,w130,w2,w88,w11,w110],[w113,w2,w185,w11,w44,w110],[w2,w143,w11,w44,w186],[w113,w2,w174,w11,w103,w110],[w187,w113,w2,w11,w103,w110],[w2,w143,w106,w5,w11,w110],[w113,w2,w106,w174,w11,w110],[w187,w113,w2,w106,w11,w110],[w177,w113,w2,w88,w11],[w183,w30,w24,w129,w44,w110],[w113,w30,w2,w102,w11,w44],[w113,w2,w102,w11,w44],[w30,w24,w102,w129,w44],[w124,w30,w24,w2,w11,w44],[w108,w130,w30,w129,w44,w110],[w108,w123,w30,w24,w44,w110],[w108,w30,w2,w11,w142,w44],[w124,w108,w30,w2,w11,w44],[w128,w130,w30,w5,w44,w110],[w130,w30,w24,w88,w129,w110],[w123,w30,w24,w184,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 77 [949148555605635211,3434904339679677755,14150112445736796869,4299807325995983602,13771985176567217147,17362189880525975763,11461163333488418363,15055812965090517937,17536828888237958392,17739407211367303205,394927247927]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w123,w30,w24,w174,w44,w110],[w187,w123,w30,w24,w44,w110],[w30,w131,w24,w44,w110],[w128,w30,w24,w88,w44,w110],[w30,w24,w185,w129,w44,w110],[w177,w30,w24,w88,w129],[w188,w189,w2,w5,w11],[w83,w190,w4,w130,w44,w110],[w83,w1,w24,w44,w191],[w83,w192,w1,w24,w44],[w177,w83,w4,w60,w1,w24],[w48,w192,w2,w5,w11],[w181,w193,w1,w2,w11],[w194,w1,w2,w11,w44,w191],[w190,w2,w106,w184,w11,w110],[w190,w108,w2,w106,w11,w110],[w2,w143,w11,w44,w137],[w190,w2,w5,w11,w142,w44],[w190,w124,w2,w5,w11,w44],[w190,w108,w2,w11,w142,w44],[w190,w124,w108,w2,w11,w44],[w190,w130,w88,w5,w129,w110],[w190,w130,w5,w129,w180],[w190,w24,w195,w5,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 75 [2717273816253854367,12950868958561117743,1062766842691128986,2577124434308173753,2165318964123591372,17450950660814135313,13596621028353576944,11865237052]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w196,w138,w24,w184,w44,w110],[w108,w138,w1,w184,w44,w110],[w65,w23,w24,w5,w44,w137],[w2,w136,w11,w44,w137],[w197,w24,w129,w44,w137],[w108,w1,w2,w11,w142,w44],[w1,w2,w198,w11,w44,w137],[w1,w2,w5,w11,w142,w199],[w138,w1,w24,w5,w44,w137],[w1,w24,w5,w129,w142,w44],[w124,w108,w1,w2,w11,w44],[w124,w1,w24,w5,w129,w44],[w108,w130,w1,w88,w129,w110],[w108,w1,w112,w129,w44,w110],[w108,w30,w138,w24,w44,w110],[w108,w136,w129,w44,w110],[w200,w108,w1,w24,w44,w110],[w108,w1,w185,w129,w44,w110],[w108,w2,w112,w11,w103,w110],[w108,w2,w106,w112,w11,w110],[w113,w2,w102,w112,w11,w44],[w113,w108,w112,w129,w44,w110],[w113,w108,w140,w2,w44,w110],[w120,w108,w24,w2,w103,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 89 [12949481372155605215,12838983237358564051,4268044326573908195,13988232373647683647,17926970838359933684,16290632239061348115,7839583031622103984,14361841741470285676,2259725048389958082,11473878768316023549,17492732296960099316,17495308345642737511,2884208547741587]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w120,w113,w24,w2,w102,w44],[w113,w24,w2,w102,w11,w103],[w113,w108,w24,w129,w103,w110],[w113,w24,w2,w102,w106,w11],[w113,w108,w24,w106,w129,w110],[w113,w183,w24,w129,w44,w110],[w113,w24,w2,w115,w11,w44],[w24,w2,w115,w11,w44],[w113,w2,w102,w11,w44,w199],[w113,w130,w2,w102,w11,w44],[w113,w24,w102,w129,w44],[w113,w124,w24,w2,w11,w44],[w113,w108,w130,w129,w44,w110],[w111,w113,w108,w24,w44,w110],[w201,w24,w129,w44,w137],[w65,w108,w2,w202,w44,w137],[w108,w2,w202,w11,w142,w44],[w65,w23,w108,w24,w44,w137],[w108,w1,w2,w11,w142,w199],[w108,w1,w2,w11,w44,w203],[w108,w130,w1,w129,w44,w137],[w108,w130,w1,w2,w11,w142],[w108,w138,w1,w24,w44,w137],[w108,w1,w24,w129,w142,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 115 [2268985147400911167,8932942242165805821,13988027565930181391,17906203326725183986,13294393609357270871,1005164141107926467,17352602129268309917,15254553943128907021,13717748057088324319,3527359812802048227,4306553674038983483,18329434532236132155,17357920245925773204,2303011645376379769,3188312398707798974,5722373766998249695,16569321625681638329,17711728096029191995,3728697383010259]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w124,w108,w2,w202,w11,w44],[w141,w108,w1,w2,w11,w44],[w108,w130,w1,w102,w129,w44],[w124,w108,w1,w24,w129,w44],[w108,w130,w1,w129,w180],[w108,w1,w24,w106,w129,w110],[w113,w108,w138,w24,w44,w110],[w108,w204,w1,w24,w44,w110],[w108,w2,w143,w106,w11,w110],[w113,w2,w143,w11,w44,w137],[w113,w2,w5,w11,w103,w137],[w113,w2,w102,w5,w11,w103],[w113,w2,w106,w5,w11,w137],[w113,w2,w102,w106,w5,w11],[w113,w2,w151,w5,w11,w44],[w113,w2,w88,w11,w44,w137],[w113,w2,w5,w11,w142,w44],[w113,w2,w115,w5,w11,w44],[w113,w124,w2,w5,w11,w44],[w113,w2,w102,w88,w11,w44],[w82,w113,w2,w102,w11,w44],[w1,w2,w5,w11,w103,w137],[w113,w197,w2,w11,w44,w137],[w108,w197,w2,w144,w44,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 57 [13997010879262228239,9940349029893475878,10589002659539841343,15208395333744915215,18354666429031089656,5756726053485355526,11886621958368130506,17352703237571015439,614162]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w108,w197,w2,w11,w142,w44],[w108,w1,w2,w11,w44,w205],[w124,w108,w197,w2,w11,w44],[w124,w108,w1,w2,w88,w11],[w82,w124,w108,w1,w2,w11],[w108,w1,w2,w146,w11,w44],[w197,w2,w11,w44,w206],[w1,w2,w88,w11,w44,w206],[w207,w113,w2,w102,w11,w44],[w108,w2,w208,w11,w103,w110],[w120,w108,w2,w11,w103,w110],[w113,w108,w2,w11,w103,w186],[w113,w108,w2,w209,w11,w103],[w113,w210,w2,w11,w103,w110],[w113,w108,w2,w11,w103,w137],[w113,w108,w2,w102,w11,w103],[w113,w2,w102,w11,w103,w110],[w113,w2,w102,w11,w103],[w113,w183,w2,w106,w11,w110],[w113,w2,w211,w106,w11,w110],[w113,w2,w102,w106,w11,w44],[w113,w108,w2,w106,w11,w180],[w177,w113,w108,w2,w106,w11],[w113,w108,w2,w106,w11,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 70 [8044820142640533307,15284640788787684273,15050902399813401471,18387969674561136380,13038782534538370977,1007050174459410975,14407982593503977421,5113028054950731999,3251028008307245535,16112185252677285231,14325738537442800081,4573110427939845108,12245655946511975667,335869]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w108,w2,w106,w11,w186],[w113,w108,w2,w106,w209,w11],[w113,w210,w2,w106,w11,w110],[w113,w108,w2,w106,w11,w137],[w113,w108,w2,w102,w106,w11],[w113,w2,w102,w106,w11,w110],[w113,w2,w102,w106,w11],[w113,w108,w2,w212,w106,w11],[w213,w113,w108,w2,w106,w11],[w201,w113,w2,w11,w44,w186],[w113,w183,w2,w11,w44,w186],[w113,w108,w2,w11,w214,w44],[w113,w183,w2,w209,w11,w44],[w215,w113,w108,w2,w11,w44],[w113,w183,w2,w11,w44,w137],[w113,w183,w2,w102,w11,w44],[w113,w183,w2,w145,w44,w110],[w113,w183,w216,w11,w44,w110],[w113,w183,w2,w11,w44,w162],[w113,w183,w2,w156,w11,w44],[w113,w2,w156,w11,w44],[w113,w2,w155,w11,w44],[w201,w113,w2,w11,w44,w137],[w113,w108,w2,w151,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 81 [5904482096630221824,18131489153357918077,11501116970583883601,16275805618432739068,2161059283494476784,3218368731209891614,13735781011469434655,16085729318804595635,17560876019888291169,18068225427860416029,16085458319498492915,17362189872473960817,5763816970400234111,3914235]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w108,w2,w151,w11,w44],[w113,w108,w2,w11,w142,w44],[w113,w108,w2,w115,w11,w44],[w108,w2,w115,w11,w44],[w217,w113,w2,w102,w11,w44],[w113,w124,w108,w2,w11,w44],[w113,w2,w115,w11,w44,w110],[w113,w124,w2,w11,w44,w110],[w113,w2,w102,w208,w11,w44],[w120,w113,w2,w102,w11,w44],[w113,w2,w102,w115,w11,w44],[w113,w2,w115,w11,w44],[w2,w102,w115,w11,w44],[w113,w2,w102,w11,w44,w103],[w218,w113,w2,w102,w11,w44],[w113,w2,w102,w152,w44],[w153,w113,w102,w11,w44],[w113,w2,w102,w11,w129,w44],[w113,w2,w102,w11,w44,w219],[w220,w113,w2,w102,w11,w44],[w113,w2,w102,w11,w44,w221],[w113,w124,w2,w102,w11,w44],[w113,w124,w2,w11,w44],[w113,w108,w2,w11,w44,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 145 [15257772938264456763,4255072555747362242,18244349259914435643,4322827756211599727,16094804296314064141,10361650725497584848,16106828779381192128,6642224448174554849,18247279865667202396,15897479070664949071,13097513830959677407,4268271100892525267,15254553943128870492,2242544068237144319,10375154119105784059,8024353614410523124,17560342328193571317,10308242138220936155,16100895591570801397,6853915541426090239,8014423502329542031,12885594252570994935,1004007651]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w113,w158,w108,w2,w11,w44],[w113,w159,w2,w11,w44],[w108,w1,w2,w145,w44,w162],[w108,w1,w2,w161,w11,w44],[w108,w1,w2,w11,w44,w222],[w223,w108,w2,w106,w11,w110],[w224,w2,w102,w11,w44],[w108,w1,w2,w11,w103,w137],[w108,w1,w2,w106,w11,w137],[w108,w1,w2,w115,w11,w44],[w201,w108,w2,w144,w44,w137],[w201,w108,w2,w115,w11,w44],[w201,w108,w2,w11,w142,w44],[w225,w1,w2,w11,w44,w137],[w108,w1,w2,w11,w44,w226],[w108,w1,w2,w11,w44,w227],[w108,w228,w224,w2,w11,w44],[w108,w224,w2,w11,w142,w44],[w108,w228,w2,w229,w44,w137],[w108,w228,w2,w11,w142,w44],[w108,w1,w2,w142,w44,w230],[w231,w108,w1,w11,w142,w44],[w108,w1,w2,w102,w11,w103],[w108,w1,w2,w102,w106,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 52 [16332866582664388943,10877544820247359729,12741722194012978991,18434094520131108275,13184673919078829553,994370771178356511,958224439664446779,1375346637]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w113,w1,w2,w115,w11,w44],[w113,w1,w2,w102,w11,w103],[w113,w1,w2,w102,w106,w11],[w113,w60,w2,w102,w11,w44],[w58,w113,w2,w102,w11,w44],[w113,w124,w1,w2,w11,w44],[w201,w124,w108,w2,w11,w44],[w124,w232,w1,w2,w11,w44],[w124,w108,w2,w233,w11,w44],[w234,w124,w108,w2,w11,w44],[w124,w108,w60,w1,w2,w11],[w108,w1,w2,w170,w11,w44],[w58,w124,w108,w1,w2,w11],[w124,w108,w1,w2,w152,w44],[w153,w124,w108,w1,w11,w44],[w201,w2,w11,w44,w206],[w183,w1,w2,w11,w44,w206],[w113,w159,w1,w2,w11,w44],[w183,w159,w1,w2,w11,w44],[w130,w1,w131,w5,w44,w110],[w128,w130,w1,w88,w5,w110],[w128,w130,w1,w5,w180],[w1,w24,w195,w5,w44,w110],[w235,w1,w24,w5,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 39 [14335203711519633650,17433169333932985659,2514052646628904902,7129426071261376991,15862360049603625612,189723844835]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w30,w1,w131,w24,w44,w110],[w1,w24,w236,w5,w44,w110],[w177,w60,w1,w24,w237,w5],[w177,w1,w24,w237,w88],[w177,w1,w5,w129,w44,w238],[w177,w239,w1,w24,w5],[w177,w48,w2,w240,w5,w11],[w177,w48,w2,w241,w5,w11],[w242,w243,w2,w5,w11],[w189,w48,w2,w5,w11],[w188,w244,w2,w11],[w245,w246,w2,w11,w247,w110],[w245,w246,w2,w11,w248,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 120) (nx := stop_x_4) (decHints stop_P 50 [2464502174607715116,693800611798561331,16933811585664412667,6814193145442783373,10722857620960]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ (stop_d_5_9 ++ (stop_d_5_10 ++ stop_d_5_11))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append stop_l_5_9 (LevelN_append stop_l_5_10 stop_l_5_11))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 277 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w33,w249,w30,w2,w174,w44,w110],[w177,w250,w30,w2,w88,w11],[w120,w2,w251,w5,w44,w110],[w83,w30,w2,w251,w44,w110],[w252,w30,w2,w251,w44,w110],[w30,w2,w172,w11,w253,w44],[w120,w2,w254,w5,w44,w110],[w120,w122,w24,w5,w44,w110],[w120,w122,w2,w174,w11,w44,w110],[w30,w24,w140,w2,w5,w44,w110],[w120,w24,w2,w112,w5,w44,w110],[w120,w108,w30,w24,w2,w44,w110],[w120,w30,w24,w2,w174,w44,w110],[w177,w120,w30,w2,w88,w11],[w30,w2,w5,w11,w44,w176],[w6,w30,w2,w11,w255,w44],[w108,w178,w30,w2,w11,w44,w110],[w177,w178,w30,w24,w2,w5,w11],[w108,w179,w30,w2,w11,w44,w110],[w179,w30,w24,w2,w88,w11,w110],[w179,w30,w24,w2,w5,w11,w180],[w244,w30,w2,w11,w44],[w30,w24,w2,w256,w44,w110],[w83,w30,w24,w2,w112,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 367 [6668439462990928988,13401305875039030267,3141558209451101087,3110962788989348907,6655418835143437355,3142540069841939339,6668576690784742414,14042983550452276316,14463509558598152889,13308896364168536764,3117104425819555272,6668576897740033070,6641784896065604444,6641785101412621356,6668359672967906367,13861002463669390840,2196856653334972629,18157207875508513836,17954854517187899180,17495166096933422349,17653355033576391949,15352196358280600729,17709777030047611801,17493605203513726477,14832309375505678294,4588090691412996127,18243842340036752630,13060205642755223540,14257828369319447509,18090498506816707669,16192886712912706443,13310599465232502704,1151790440351066303,18157122338151329721,1007113051009053535,13899736212058387719,602406519911593417,14539248802361007245,14271342829039621573,2237387881457786828,13204531020689937630,14967907956328411839,16793511658248827888,635535444314758661,17430542209003851054,14538405413199260672,10744830214841]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w83,w24,w2,w112,w44,w110],[w83,w2,w112,w44,w110],[w83,w113,w24,w2,w44,w110],[w83,w130,w30,w24,w2,w44,w110],[w83,w30,w24,w2,w180,w44],[w177,w83,w30,w24,w2,w44],[w83,w2,w257,w11,w44,w110],[w177,w83,w30,w182,w2,w11],[w83,w30,w258,w2,w44,w110],[w83,w2,w259,w44,w110],[w177,w83,w30,w2,w37],[w181,w30,w2,w11,w44],[w113,w2,w112,w5,w11,w44,w110],[w108,w30,w2,w112,w11,w44,w110],[w30,w24,w112,w5,w129,w44,w110],[w108,w2,w112,w11,w44,w110],[w130,w2,w112,w5,w11,w44,w110],[w24,w112,w5,w129,w44,w110],[w24,w2,w112,w88,w11,w44,w110],[w30,w24,w2,w106,w5,w11,w110],[w113,w30,w2,w174,w11,w44,w110],[w113,w24,w2,w5,w11,w103,w110],[w113,w24,w2,w106,w5,w11,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 408 [12382351173872108236,6639747909822835138,3012004123221172828,5827427416025013803,16335089944445051579,3214493283262916789,2996558149505162284,10561665225812020882,154223598032292654,11048167351158702121,13308956772077769301,10522942158569969850,1089317712383650860,16153052395283933966,795762781017620372,10376505513851534601,10561468943515224976,16208983566107847852,5766214706552553136,7926866105972932613,16167407395098770959,10439558244569157743,6655349421255473547,10955244515868618381,10186022819605104988,1048639355575676816,12879365503505191136,14637475910712575480,3398842350115200044,17434229090619154222,14924884059892690124,3108242596429886907,12876401712800379435,17445242578024944882,3444165632164262445,14711946043454128637,3182961021324894943,13597031203732779490,15488655563477170165,17924250316618540479,13497533669294705492,11253418127531984378,12950871188599475333,11253418485481654728,3182923381532587103,156]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w113,w130,w2,w5,w11,w44,w110],[w113,w24,w5,w129,w44,w110],[w113,w24,w2,w88,w11,w44,w110],[w113,w2,w143,w11,w44,w110],[w113,w2,w5,w11,w103,w110],[w113,w2,w106,w5,w11,w110],[w113,w2,w5,w11,w44,w186],[w113,w2,w209,w5,w11,w44],[w113,w2,w88,w11,w44,w110],[w113,w2,w174,w11,w44,w110],[w113,w2,w5,w11,w180,w44],[w177,w113,w2,w5,w11,w44],[w183,w30,w24,w2,w11,w44,w110],[w30,w24,w2,w102,w11,w44],[w108,w130,w30,w2,w11,w44,w110],[w108,w30,w24,w129,w44,w110],[w183,w108,w30,w2,w11,w44,w110],[w108,w30,w2,w11,w44,w137],[w108,w30,w2,w102,w11,w44],[w108,w30,w2,w11,w180,w44],[w177,w108,w30,w2,w11,w44],[w130,w30,w24,w5,w129,w44,w110],[w130,w30,w24,w2,w88,w11,w110],[w123,w30,w24,w5,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 411 [14036616101271618173,10574700681733327650,11041484440251141673,13387253356357431083,8972001348804196298,14685618033415408508,10055407649493351419,8970321070150872188,18157278520730659884,9005928352365016911,12881077515518985599,14250690389828289007,8956635311337289669,14538396687670201468,2868722296376246201,12881071380555905916,18130538805951316915,12952267439045618782,5749877803754516403,4264112990680999927,18134639158348192924,12948897389835385708,12874572040599936959,18098483385259708351,18131421414832188313,4261522167952005900,2446502703261793839,2733935353812430139,16950207059380940091,4556285180447001997,269478065618478010,2507525313872846876,6567852155273464667,18032196451221782363,17452846443938509553,14764764066002301492,15047103799171207851,2475275724399844944,3259369435640756543,10226332835168529800,13168721607430171533,8356376368571227728,12837742241537241826,2234383679704449210,17995297779739666398,17739409730097815428,6569890894533197587,6886784164382252814,43281155307959806]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w128,w30,w24,w5,w44,w110],[w30,w24,w88,w129,w44,w110],[w30,w24,w174,w129,w44,w110],[w30,w24,w5,w129,w180,w44],[w177,w30,w24,w5,w129,w44],[w30,w24,w2,w185,w11,w44,w110],[w177,w30,w24,w2,w88,w11],[w123,w30,w2,w174,w11,w44,w110],[w177,w30,w2,w88,w11,w129],[w260,w30,w2,w174,w11,w44,w110],[w30,w261,w2,w11,w180,w44],[w177,w30,w261,w2,w11,w44],[w177,w33,w30,w2,w88,w11],[w30,w2,w5,w11,w44,w262],[w177,w188,w30,w2,w5,w11],[w177,w188,w2,w5,w11],[w177,w84,w30,w2,w11],[w30,w263,w2,w11,w44,w110],[w264,w30,w2,w11,w44,w110],[w265,w2,w5,w11,w180,w44],[w177,w265,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 408 [3278865867380304940,17357536360477145423,6627805769094373225,11467289860215518649,4304522444424083863,6573913862707407163,3395216777443753819,16990590137227523002,16293626282395743153,16806091436950364816,14324168736262296096,2205278553542172310,3419068510143510955,13454738689775066891,13814997159612431027,13878209203439101434,13390320633119441088,8141170594109318906,13815002657536692399,13662184013876098264,15764947637314259977,613995419966419131,14756282617727599136,852686200217055420,6401247622436948944,13310599507385101197,2202270173729172383,17992717904232758063,15191742302740670864,13249834173919792786,13312553296690473775,10086809704522627263,16122570599075218640,11509151917742022580,656976655700775648,54254644829882382,2204716026811747216,126599648680680733,12402101648011438208,10236409334288466092,4467605794820853240,1079564167498394875,13816410061969276854,16478138]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w177,w266,w2,w5,w11],[w177,w48,w41,w2,w5,w11],[w177,w84,w1,w41,w2,w11],[w267,w2,w5,w11,w180,w44],[w177,w267,w2,w5,w11,w44],[w83,w1,w2,w268,w180,w44],[w177,w83,w1,w2,w268,w44],[w177,w269,w2,w5,w11],[w83,w190,w4,w24,w44,w110],[w83,w4,w130,w1,w24,w44,w110],[w83,w4,w1,w24,w180,w44],[w177,w83,w4,w1,w24,w44],[w177,w83,w4,w1,w182,w11],[w83,w1,w2,w11,w44,w191],[w83,w192,w1,w2,w11,w44],[w30,w1,w24,w2,w256,w44,w110],[w108,w1,w2,w256,w44,w110],[w83,w190,w130,w2,w5,w44,w110],[w83,w1,w24,w2,w44,w137],[w83,w108,w130,w1,w2,w44,w110],[w270,w65,w4,w1,w24,w44,w110],[w1,w24,w2,w5,w44,w271],[w181,w1,w24,w2,w5,w44],[w177,w48,w4,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 406 [16972812719112502753,16145424318403305707,10131425699513155504,16771651756421071328,11004827233509445648,18126016985376230539,17022830254327855980,18117132458086348349,14770522250607047419,4399713633763642429,7837343884822105190,16279124408870885062,16999834648597098174,3182952076915032544,11285137604745157852,12745147831908418223,16414128136297506519,14182640108554620400,2995953410337680588,12330858117244989214,2173755088166702251,14703756683163581773,17325255043027020697,770360727910386445,14721508363613372942,14717202976821218256,13984517707065493518,15336688702512988172,157025470466872660,13989782335505894352,12331102138462765309,2795648884403325244,1038518560561573058,4326848682652946434,2493061441641056573,4480166981622727321,12747908974610437580,12685156606769976058,5548749938993525226,13816691481803497023,10811104074611614942,53212844147117161]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w177,w83,w193,w1,w2,w11],[w181,w1,w182,w2,w5,w11],[w1,w272,w2,w5,w11,w44,w271],[w273,w1,w2,w5,w11,w44,w191],[w190,w24,w2,w106,w5,w11,w110],[w108,w2,w143,w11,w44,w110],[w24,w143,w5,w129,w44,w110],[w190,w2,w184,w11,w180,w44],[w177,w190,w2,w184,w11,w44],[w190,w183,w2,w5,w11,w44,w110],[w190,w2,w5,w11,w44,w137],[w190,w2,w102,w5,w11,w44],[w190,w108,w2,w88,w11,w44,w110],[w190,w183,w108,w2,w11,w44,w110],[w190,w108,w2,w11,w44,w137],[w190,w108,w2,w102,w11,w44],[w190,w108,w2,w11,w180,w44],[w177,w190,w108,w2,w11,w44],[w190,w130,w5,w129,w44,w110],[w190,w130,w2,w88,w5,w11,w110],[w190,w130,w2,w5,w11,w180],[w190,w5,w129,w44,w110,w274],[w275,w190,w24,w5,w44,w110],[w190,w24,w237,w5,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 362 [36030605011508993,5587712925613559816,689063992352287707,635012721588428896,742845469099558975,10404123876109888286,6911668364609375272,2865076386451955193,14321988546573598523,14662609815226135990,2507321010819906412,14658133507963632443,7364269195753497547,4354043423783046091,13454182672182795116,2572595758361895882,7907680715486751615,4374726927694171638,7148254611175095475,15892092530929758691,12865673574511050155,15837872072342447027,7664954117493581531,14642270268767203899,3223652380934595430,14606130358823314147,6586193239320478662,4886337343044634971,14109711444146177636,5570743003787783987,4380818728295343811,15123992394487522108,13095549284406932259,12990129781662429733,6582903851176870629,14644417630277782316,12331467298716740716,10113778526764330946,43810]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w190,w24,w88,w5,w129,w44,w110],[w190,w24,w5,w129,w180,w44],[w177,w190,w24,w5,w129,w44],[w190,w2,w5,w185,w11,w44,w110],[w190,w2,w106,w5,w11,w110],[w190,w2,w5,w11,w44,w186],[w190,w2,w209,w5,w11,w44],[w113,w2,w276,w5,w11,w44],[w277,w143,w5,w11,w44,w110],[w270,w2,w143,w11,w44,w110],[w2,w143,w5,w11,w180,w44],[w177,w2,w143,w5,w11,w44],[w278,w190,w2,w279,w5,w11,w110],[w177,w190,w2,w279,w5,w11],[w190,w2,w280,w11,w44,w110],[w190,w2,w281,w5,w11,w110],[w190,w2,w282,w11,w44,w110],[w177,w190,w2,w88,w5,w11],[w177,w190,w2,w5,w11,w180],[w190,w2,w5,w180,w44,w283],[w284,w190,w5,w11,w180,w44],[w138,w1,w24,w184,w44,w110],[w1,w24,w184,w129,w180,w44],[w177,w1,w24,w184,w129,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 292 [1039367708959626489,3959722780033010635,7795984717943550866,16614032377908194454,8283185402078737345,5497905962373599156,12325925625670663036,6982766096588789807,18115443609227242540,11255273583322299643,14397084198681690035,13816160610418027703,4281916347373513919,12948894318409790076,14102674472844902335,13170442582603518182,13814445303425722058,18117132320833993535,8951885557214465974,12325523131090095180,7200330343068274123,12370045356687084859,13456674733629860972,4264838162422939069,7365113667794088812,12840674278092751801,15842271776931101875,13600713506991033276,14226813822450747132,4090151431433303750,7830464737320313374,1057051290820295710,3968060]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w183,w1,w24,w5,w129,w44,w110],[w190,w1,w2,w5,w11,w44,w137],[w65,w1,w24,w2,w5,w44,w137],[w197,w24,w2,w11,w44,w137],[w108,w1,w2,w11,w44,w137],[w1,w2,w5,w11,w44,w199,w137],[w1,w24,w5,w129,w44,w137],[w1,w24,w2,w5,w11,w142,w44],[w108,w1,w2,w102,w11,w44],[w1,w24,w102,w5,w129,w44],[w124,w1,w24,w2,w5,w11,w44],[w108,w130,w1,w5,w129,w44,w110],[w108,w130,w1,w2,w88,w11,w110],[w285,w1,w24,w5,w44,w110],[w108,w30,w1,w24,w129,w44,w110],[w108,w197,w24,w129,w44,w110],[w108,w138,w1,w24,w5,w44,w110],[w108,w1,w24,w237,w44,w110],[w108,w1,w24,w88,w129,w44,w110],[w108,w1,w2,w185,w11,w44,w110],[w113,w108,w2,w112,w11,w44,w110],[w120,w113,w108,w24,w2,w44,w110],[w113,w108,w24,w2,w11,w103,w110],[w113,w108,w24,w2,w106,w11,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 291 [4295056611334045494,4302609850257776443,15253930253747948892,17310494658180408240,8015049600177027888,2572596689748865974,3802377174918176978,11094775122487275750,17454609816838337525,16312586396612378470,15453805142163260144,2841524248323106544,5714564779024195387,16365583671240629808,17992493485289512178,14807636633243320244,17926235611586141134,5494742443168304141,14973285423475070196,2938810892845969357,14972954987139386034,13604016288376535549,14644363926686458571,14631366101401763787,3196197204742847340,11465335618506276699,7781301772405374139,14551394007747685340,2940797555905117436,17901645760015545084,14442913102010755860,11516545129353519805,9195447889339063293,18397089015612219183,14690005174068260609,16080153036858990066,2160249648756292961,14034236291990273799,50450603513]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w113,w183,w24,w2,w11,w44,w110],[w113,w24,w2,w102,w11,w44],[w113,w108,w130,w2,w11,w44,w110],[w113,w108,w24,w129,w44,w110],[w183,w108,w1,w24,w129,w44,w110],[w201,w24,w2,w11,w44,w137],[w108,w1,w2,w202,w11,w44,w137],[w108,w2,w202,w11,w44,w137],[w190,w108,w1,w2,w11,w44,w137],[w65,w108,w1,w24,w2,w44,w137],[w108,w1,w2,w11,w44,w199,w137],[w108,w130,w1,w2,w11,w44,w137],[w108,w1,w24,w129,w44,w137],[w108,w1,w24,w2,w11,w142,w44],[w108,w2,w102,w202,w11,w44],[w108,w1,w2,w102,w11,w44,w199],[w108,w130,w1,w2,w102,w11,w44],[w108,w1,w24,w102,w129,w44],[w124,w108,w1,w24,w2,w11,w44],[w108,w130,w1,w129,w44,w110],[w108,w130,w1,w2,w11,w180],[w108,w1,w129,w44,w110,w274],[w113,w108,w1,w24,w129,w44,w110],[w201,w108,w24,w129,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 353 [17868716773364397391,13600651169680695099,16117255387785932019,4258422706473775473,9736205918826380735,9023943777445686843,3225298393176904914,5708583347637177291,3179025372822314495,17560137147283063490,12745794919368656669,4281789419078715130,15254482636613664571,4322676298982077362,4268085283378040077,5823385470028018221,14251319847229251341,16129015072425119013,7414321543284373055,1025637413117715855,8205528790294386207,14337763082879774975,3201895986259623252,211918094245016123,16600816122822076095,6200596760196702704,6976013114389427599,4255395544792251174,3571138916073206499,3369604011274479603,2766093850936205115,17518141509306359346,9358356604035064636,18141571093359740150,8008456497011649576,1039318057282714875,2538969106292210748,3905680544720823148,2585975429939346796,5059290837821437499,12926649506400610804,13785457015372565692,14637240566862826284,16126048016543232226,488302681854357968]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w285,w108,w1,w24,w44,w110],[w108,w138,w1,w24,w44,w110],[w108,w1,w24,w129,w180,w44],[w177,w108,w1,w24,w129,w44],[w113,w108,w2,w143,w11,w44,w110],[w113,w108,w2,w5,w11,w103,w110],[w113,w108,w2,w106,w5,w11,w110],[w113,w183,w2,w5,w11,w44,w110],[w113,w2,w5,w11,w44,w137],[w113,w2,w102,w5,w11,w44],[w113,w108,w2,w88,w11,w44,w110],[w113,w1,w2,w5,w11,w44,w137],[w217,w1,w2,w5,w11,w44,w137],[w108,w30,w1,w2,w11,w44,w137],[w108,w197,w1,w2,w11,w44,w137],[w108,w197,w2,w11,w44,w137],[w108,w1,w2,w88,w11,w44,w137],[w82,w108,w1,w2,w11,w44,w137],[w108,w1,w2,w5,w11,w142,w44],[w113,w1,w2,w102,w5,w11,w44],[w108,w30,w1,w2,w102,w11,w44],[w108,w197,w2,w102,w11,w44],[w124,w108,w1,w2,w5,w11,w44],[w108,w1,w2,w102,w88,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 265 [18433177757543095548,1020293742948318400,2093610647841148668,12848711836379152863,16630875017112764355,7812635056697142304,2766111423857572035,14608189188708446694,2191219179958068771,12950863443497094204,836997986652125132,12676253192545230700,12334335685978557941,17334882421874105842,18212806049047633740,12741366084216611512,2509109513808638899,9880319111477834285,15171767863183458875,13452427446100897719,11491764148010294771,8860284168371900185,940449814342143245,6031117402670346018,3311187720364229557,10511158318517318187,7058480254067380014,2649752181202535618,10511218947584480943,4261453353003831854,4268050949517318971,16108878147807736754,5448098935936954529,16076194739197544433,14923273252099650209,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w82,w108,w1,w2,w102,w11,w44],[w177,w108,w1,w2,w88,w11],[w1,w2,w5,w11,w44,w206],[w207,w113,w108,w2,w11,w44,w110],[w113,w108,w2,w11,w103,w110],[w113,w108,w2,w106,w11,w44,w110],[w113,w108,w2,w106,w11,w110],[w113,w108,w2,w11,w44,w186],[w113,w108,w2,w209,w11,w44],[w113,w183,w108,w2,w11,w44,w110],[w113,w183,w2,w11,w44,w110],[w113,w2,w211,w11,w44,w110],[w113,w210,w2,w11,w44,w110],[w113,w108,w2,w11,w44,w137],[w113,w108,w2,w102,w11,w44],[w113,w2,w102,w11,w44,w110],[w113,w2,w102,w11,w44],[w113,w108,w2,w11,w180,w44],[w177,w113,w108,w2,w11,w44],[w183,w108,w1,w2,w145,w44,w110],[w183,w108,w1,w216,w11,w44,w110],[w183,w108,w1,w2,w11,w44,w162],[w108,w1,w2,w11,w44,w162],[w183,w108,w1,w2,w156,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 404 [12871815006470675953,13141498950533296676,13670632508276567994,16078892673538092909,3613472258610046113,12322970909654391579,2159131627792364274,11664264958303199098,12258228234406921208,18000744214075026476,16708251124619526134,574683438780248820,16705172490151656114,18388103816564907505,14540345824089242397,12330285897165250041,18280638425947943391,15761104299501936551,6565678305418345435,11284943334355435311,2448465244019802591,16080863003992506847,2466613790471223969,16297434110215987003,17449967241691667955,16107959544627122108,13969933137356910785,16085488758718843334,15763125617888721089,14027475853626492887,15921265358326579906,14675870755461055410,3182984644603541967,4268193823030221980,17793954043001025055,17014021994485232095,16078397001313337570,16078081426414317505,15141905354666537425,16081456225168110114,5556865597964165841,12338661341547924795,4263848008370371499,4268021136035097901,17497534288326016975,10168550564185468189,16085465531267273183,17771731051175869410,9209049796812193053,15200457077698534896,12889251415259331314,13182844443870229203,12966671722652300211,4476001554295414003,16275792858319142031,2159425848018912961,15983058620775998011,3078974376497593895,9037717448381948383,12837468521423483359,1006802865899749930,2778190957277994813,3900868979468279283,13970144316097981215,1225]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w108,w1,w2,w156,w11,w44],[w183,w108,w1,w2,w11,w44,w137],[w183,w108,w1,w2,w102,w11,w44],[w223,w108,w2,w11,w44,w110],[w108,w1,w2,w155,w11,w44],[w286,w108,w1,w2,w11,w44],[w1,w2,w102,w11,w44,w137],[w108,w224,w1,w2,w11,w44,w110],[w108,w224,w2,w11,w44,w110],[w108,w1,w2,w11,w142,w44,w110],[w113,w108,w1,w2,w11,w44,w137],[w201,w108,w1,w2,w11,w44,w137],[w201,w108,w2,w11,w44,w137],[w217,w108,w1,w2,w11,w44,w137],[w108,w60,w1,w2,w11,w44,w137],[w108,w1,w2,w11,w44,w287,w137],[w58,w108,w1,w2,w11,w44,w137],[w108,w288,w1,w2,w11,w44,w137],[w108,w224,w1,w2,w11,w44,w137],[w108,w224,w2,w11,w44,w137],[w108,w228,w1,w2,w11,w44,w137],[w108,w228,w2,w11,w44,w137],[w108,w1,w2,w11,w142,w44,w137],[w108,w1,w2,w11,w142,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 236 [14179085604299338674,14977554411277983284,17013749340319789019,13538347686224514255,3076709661400632874,357441487924743995,998632684453422630,7407891380460925139,7155177887030958901,5826726434541604365,7845797639572179998,17334087846219073058,13370971707548626461,14925174149704212989,18212822833787297582,6655243952426458909,3527159889578965805,16090273990915603453,13893836912389585633,7058997681334459892,6853905778666172895,2778504495369035277,7083120007035539981,15456105390319395295,2778551782125138400,4272873839556431117,10333775288769461750,7634128918383676262,11465592844556585997,3395150902243255839,7350224214854410802]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w289,w108,w1,w2,w11,w44,w137],[w234,w108,w2,w11,w44,w110],[w124,w108,w1,w2,w11,w44,w110],[w113,w108,w1,w2,w102,w11,w44],[w113,w1,w2,w102,w11,w44],[w201,w108,w2,w102,w11,w44],[w232,w1,w2,w102,w11,w44],[w217,w108,w1,w2,w102,w11,w44],[w108,w2,w102,w233,w11,w44],[w234,w108,w2,w102,w11,w44],[w108,w60,w1,w2,w102,w11,w44],[w58,w108,w1,w2,w102,w11,w44],[w108,w1,w2,w102,w152,w44],[w153,w108,w1,w102,w11,w44],[w108,w1,w2,w102,w11,w44,w221],[w124,w108,w1,w2,w102,w11,w44],[w124,w108,w1,w2,w11,w44],[w177,w108,w1,w2,w11,w180],[w108,w1,w2,w11,w44,w206],[w108,w1,w2,w180,w44,w283],[w284,w108,w1,w11,w180,w44],[w108,w159,w1,w2,w11,w44],[w177,w290,w2,w5,w11],[w177,w291,w1,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 245 [4308577879238593612,13777865648915559203,2572608658698345982,17428663634013057970,7942992099979308543,4484213235711541983,17429970829666616031,16406846204962139165,13131126469080133106,3251033435437659363,16373745887244062002,2243837162809078704,17799034135544652722,3311148678268260397,12951419297053466400,2539343264593695523,4376862992386207547,16275938881927302323,206967937556303666,13847988466097335798,2158128170698407311,17582861949371342653,3720023864091234349,15797276346338962668,17560162933133917619,3665980660270682157,1005202371467407907,14684886239546692571,18375494785767945196,2311154882446523933,17203154486016626510,16149452929016479233,8556325330017809]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w128,w130,w1,w5,w44,w110],[w130,w1,w24,w88,w5,w129,w110],[w130,w1,w24,w5,w129,w180],[w1,w5,w129,w44,w199,w110,w274],[w275,w1,w24,w5,w44,w110],[w292,w1,w24,w5,w44,w110],[w1,w131,w24,w5,w44,w110],[w128,w30,w1,w24,w5,w44,w110],[w128,w197,w24,w5,w44,w110],[w128,w1,w24,w88,w5,w44,w110],[w128,w1,w24,w5,w180,w44],[w177,w128,w1,w24,w5,w44],[w24,w202,w237,w5,w44,w110],[w190,w1,w24,w237,w5,w44,w110],[w123,w1,w24,w5,w44,w110],[w200,w1,w24,w5,w44,w110],[w60,w1,w24,w237,w5,w44,w110],[w1,w24,w237,w88,w44,w110],[w1,w24,w237,w5,w180,w44],[w177,w1,w24,w237,w5,w44],[w1,w24,w5,w185,w129,w44,w110],[w177,w1,w24,w88,w5,w129],[w1,w5,w129,w44,w238,w110],[w239,w1,w24,w5,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 348 [13912427993108343659,4353974142085688771,14056542800397341407,1359828674313253939,3959627465352267970,17925235753159288514,16551504761815511341,14653354381163754176,1039221880586525484,13047736452319501100,12881898871389867189,18288487803537244396,18188749316337852717,16324459114246626556,4493291903191796400,17055795188615326498,8788993229802682048,13989190648091251423,1359871781674036797,12351522665065727587,4353974423176101035,17277426393117082598,12331572722980468145,14245134960106875948,12881898858692850383,1359905857539657669,14034820363397280455,14554440775141537202,10127611696396213193,10096714584158014617,2995501863193513131,12331606894562154878,13314913050188028331,17927344439216447978,14161286864680227117,15274715601468865208,17359888284594010809,10136349920261348877,2453963901670855391,3720305291238032163,12830262495112539180,16084818150962729203,2834]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w177,w1,w24,w5,w129,w180],[w1,w5,w129,w180,w44,w238],[w293,w1,w5,w129,w180,w44],[w239,w1,w24,w5,w180,w44],[w284,w1,w5,w11,w44,w238],[w294,w2,w5,w11,w180,w44],[w1,w2,w295,w11,w180,w44],[w177,w1,w2,w237,w88,w11],[w177,w296,w2,w5,w11],[w177,w297,w1,w2,w11],[w177,w239,w1,w2,w5,w11],[w177,w33,w298,w1,w2,w5],[w177,w1,w2,w5,w11,w262],[w177,w284,w18,w1,w5,w11],[w284,w1,w5,w11,w44,w262],[w177,w48,w2,w5,w11,w299],[w177,w48,w300,w2,w5,w11],[w177,w48,w2,w11,w301],[w177,w48,w84,w2,w11],[w48,w2,w240,w5,w11,w44,w110],[w177,w302,w48,w2,w5,w11],[w48,w2,w241,w5,w11,w44,w110],[w303,w2,w5,w11,w44,w304],[w177,w303,w243,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 375 [1038414943594361062,14065359726689771743,2531601587824156472,14331475657954703555,1021398683478007352,1024887995215789507,16108306200727188402,4317891183363898130,15785986925223779227,14049931094325423355,6981491132819356854,13313115470271564558,13527560574240422090,16950988172351892241,1233433009890385950,13483379186980670992,6740902137795705787,1360065328454252428,7771173253458357307,15184937121568636220,13022002407283867570,13747723549223603636,3253695921811996090,6779004341377014542,3354661163690987,4473775789768184166,1225238493394570219,16001296488493789664,7197011601429044971,427476793027059742,1360083700817192542,1130666013775489820,13740693264594447856,13878420589485408190,16999818433269726903,16938863621480298433,12749323218512437243,70663393982332607,13816691532783301599,494]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w177,w188,w48,w2,w5,w11],[w177,w2,w305,w5,w11],[w306,w48,w2,w5,w11],[w177,w48,w2,w307,w5,w11],[w177,w48,w308,w2,w5,w11],[w188,w2,w11,w309,w44],[w177,w188,w84,w2,w11],[w244,w84,w1,w2,w11],[w177,w84,w1,w2,w307,w11],[w177,w84,w1,w308,w2,w11],[w245,w246,w1,w2,w11,w44,w110],[w245,w246,w2,w11,w44,w110],[w310,w246,w2,w11,w44,w110],[w246,w1,w2,w11,w255,w44],[w311,w2,w5,w11,w180,w44],[w312,w1,w2,w11,w180,w44],[w311,w5,w11,w180,w44,w313],[w312,w1,w11,w180,w44,w313],[w284,w294,w5,w11,w180,w44],[w284,w1,w295,w11,w180,w44],[w293,w1,w314,w5,w180,w44],[w177,w315,w2,w5,w11,w44],[w177,w316,w1,w2,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 277) (nx := stop_x_5) (decHints stop_P 337 [13177550235332770561,18125593283140760799,1058874691557260043,649873958204312555,12885326898836270046,2162271739739550426,16149603965350100449,10167105824078556369,15460120710818569963,10164643656679628472,15460046085745143473,16181434358740412776,613461719522960,10511505506793750025,18352183742066365152,14528267077071929901,10082220419875409438,15064784217366957035,13742943942688759069,6644221046627881240,3310465543816649820,1007053431975886114,2370522647263560279,14005170349923978844,14966960425240082889,3633331458619195318,12840691685955626542,13597407542932201267,12948468898012775212,13899194609692781756,3232694763076206136,10200085315787568850,10208408956323065083,15955316549257910486,3895423062076587]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7))) ++ (((stop_d_6_8 ++ stop_d_6_9) ++ (stop_d_6_10 ++ stop_d_6_11)) ++ ((stop_d_6_12 ++ stop_d_6_13) ++ (stop_d_6_14 ++ stop_d_6_15))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_8 stop_l_6_9) (LevelN_append stop_l_6_10 stop_l_6_11)) (LevelN_append (LevelN_append stop_l_6_12 stop_l_6_13) (LevelN_append stop_l_6_14 stop_l_6_15))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 379 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w317,w249,w30,w2,w11,w44,w110],[w318,w30,w2,w5,w11,w44,w110],[w319,w30,w2,w5,w11,w44,w110],[w250,w30,w24,w5,w11,w44,w110],[w33,w249,w30,w2,w5,w44,w110],[w250,w30,w182,w5,w11,w44,w110],[w220,w249,w30,w2,w5,w44,w110],[w250,w30,w2,w88,w11,w44,w110],[w250,w30,w2,w174,w11,w44,w110],[w250,w30,w2,w5,w11,w180,w44],[w177,w250,w30,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 438 [3196248602319858523,8960856194088115803,10050956138950458412,1034645236472413067,18112452251994500139,15167046558806736123,14435584965524178889,13816966458003082423,16700106861919056819,12876040652701484464,14435584965523715509,12880891059310999495,12838967748999106495,11253188334739638730,11266859870514843122,14036801614413738539,14252083860967664418,16833379181069769765,16844247394377976256,12419621123218250896,14034823593251986348,13815235238768671122,1006765290909905592,18125629482504784708,12882988798621682475,10028825376902727112,13031661069632320030,12890909369498715573,17922273559975407792,3110733878026523661,13401494278356646064,6160941542601699487,16769930441602413240,14462683244253518528,15129211728397775545,12397941142403636269,868072894875253640,15403076547550469248,17499511395283296946,15052656410991892525,15403070169288394178,17924239555653124818,647155637942977549,18125733961610955659,3283379980252376715,6653441226847096459,1048207914262366990,13401480734177201147,10055131352047595535,10513849703172312059,39292940977146763]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w120,w2,w208,w5,w11,w44,w110],[w30,w171,w2,w5,w11,w44,w110],[w30,w171,w5,w11,w44,w110],[w150,w30,w2,w5,w44,w110],[w83,w30,w2,w208,w11,w44,w110],[w30,w320,w2,w5,w11,w44,w110],[w30,w2,w165,w5,w11,w110],[w120,w122,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 406 [2200868421488021036,3174522599658904620,3124138231722814507,13097233736204107724,14463506697026058690,3326791106900309445,3110680414763101682,14029291303358651227,6341262548190059306,3207371261159025541,3107022079198583643,3124420121470905179,12879031454191553419,18222326834286211301,13972627669002672173,15398564576525201893,16336177502373458622,13098074952089057457,14245648350483572917,3124138231722997178,6655295003441191917,3102517378448972891,12411405297991256862,12419991386412788875,10024497495484893995,3124280621483662398,10028156944774814478,13727780203031977099,13308896359775123906,11253259845139809730,3099239285576283711,6655347780700613388,11325563692079942539,13799837590371466283,12830240827538940389,2906369919455774133,2509299171062390316,16916611515835776171,5477714190465021888,14609867046104640512,12396932771886141690,11348082110557597664,1006501202737507964,12776957933026749189,8961078100448757704,13900293527016581931,14395966969570145785,3110998178611983815,14037191844176866092,13815295183200174002,14253822135681119231,1032117]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w120,w30,w24,w2,w5,w44,w110],[w120,w30,w2,w88,w11,w44,w110],[w120,w30,w2,w174,w11,w44,w110],[w120,w30,w2,w5,w37,w44,w110],[w120,w30,w2,w5,w11,w180,w44],[w177,w120,w30,w2,w5,w11,w44],[w321,w30,w2,w5,w11,w44,w110],[w120,w322,w2,w5,w44,w110],[w83,w322,w30,w2,w44,w110],[w83,w6,w30,w2,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 465 [18070054438204018220,3208267153297845264,3121824337549340493,15399423541722753836,11893432351692935876,11893432420714993727,11893430881111318060,5619170702855458125,194411315368868016,1035748753670015883,10041773021331163387,12649251855124921179,10723854388485601471,16770948573992541019,4315281601861109184,14424364352286960988,3387466375398100565,6181191188390400202,6655040373838720782,6655241814026181723,6653239373694591199,16094918338767772715,16577176012257087072,6675167462845786972,13312558921523641358,1011918533167020223,10028209445890887419,5587835940005215019,13074195508692040013,13533572747653133752,16108244674537306303,17325594037917890416,12745390013810473969,16771326640981061647,5552529300625342385,1006988854109198669,10055138349629213670,14221344938737896284,13814987457431980213,1006765325518430136,1130650590310534039,17647565939945748656,11004744534877637626,1048099257525963659,11244956304212175659,12731848062767246379,11284943686691280896,11284910345679571851,11253241523759491979,6601251395589593899,6655295003441191836,11253979859511958619,16336010857541545515,14245985897064556730,13898871179175969465,14251017291481397962,1021081325205059017,3101902193899023195,2500264981232637312,39278250568682396]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w178,w30,w24,w2,w5,w11,w44,w110],[w177,w178,w30,w2,w5,w11],[w323,w30,w2,w5,w11,w44,w110],[w179,w30,w24,w2,w5,w11,w44,w110],[w179,w30,w2,w88,w11,w110],[w179,w30,w2,w5,w11,w180],[w30,w2,w324,w11,w44,w110],[w30,w2,w172,w11,w44],[w83,w30,w24,w2,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 379 [8947470404801988784,5736508592865873707,54056999687585797,135311067223821118,13843655197016886062,13856900218652462080,3326764892338032640,6583131997222931996,14259162047568349961,193702102355020178,5559053410608591536,5551532748813577164,3102429712947236761,3101603602415422238,3115940285110203710,54254487722478654,54056587317843535,2161974880005521600,12819690198361193995,54056724707455200,3463482457861965,14034588680950120649,3173663350714841802,5620708735820967051,12405941551946800300,13883483617210583744,9223630148736495626,14258409945308864008,16729936571247894016,16048738759350809283,12398674640733386968,7965399733054914831,14249029512636306143,6582956430516143545,6566546964624420044,14903075193262675385,4583602243024660985,3011152572571200288,16551463841420659100,2473129443107377184,3435005369693458329,152]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w83,w30,w182,w2,w11,w44,w110],[w83,w325,w30,w2,w11,w44,w110],[w83,w30,w2,w37,w44,w110],[w83,w30,w2,w11,w180,w44],[w177,w83,w30,w2,w11,w44],[w30,w24,w2,w112,w5,w11,w44,w110],[w24,w2,w112,w5,w11,w44,w110],[w2,w112,w5,w11,w44,w110],[w113,w30,w24,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 414 [409927952518286091,16208983443165195436,13384870118604607152,1009018249959487890,10557941660974952539,13458362482938659017,14609871507501898645,12748298628292985034,64651286947676850,10055299391020881913,13093054886268932943,12745408340649690552,16208555115991642309,7489533461659421596,683985056896823520,360303754966253760,13334113899932028421,5830275917560721592,54254314252724238,13310823605349223312,8284811373167255176,281475804569698793,16529892053358788800,1049541782330245167,56589664698558797,10058992874782505225,16826284975061766283,11459691348530388737,17450080703475663044,17489664487006615853,6566845335241081491,3013540430607232204,10028604479644951218,10583215429422382987,2904764729515777571,14703730720633506590,14700298611832779903,11736147356266183346,2187657104770035490,215657236488985899,3137649030050042079,2187657101850663982,3219171706067959435,13989297283013409839,3214902673523128777,39980]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w113,w30,w2,w5,w11,w44,w110],[w113,w24,w2,w5,w11,w44,w110],[w113,w2,w5,w11,w44,w110],[w108,w30,w24,w2,w11,w44,w110],[w108,w30,w2,w11,w44,w110],[w130,w30,w24,w2,w5,w11,w44,w110],[w30,w24,w5,w129,w44,w110],[w30,w24,w2,w88,w11,w44,w110],[w30,w24,w2,w174,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 510 [1115815371603672188,13879068600936435194,13899652714276642999,15697229189445306503,13245007106388117449,11284943334441400271,4610555312326310907,3183143112010378018,1020568628515829407,13813151577223866895,11736137373839451647,3009016552582922947,14182877231892676508,18018669545966578476,13243335848713916308,18066136441368115711,3180318427670805715,3241460483655647788,11597365649221624514,2391176171870992687,13385433648570437390,18088420654719117770,12405941549636766498,12890426752238297359,11813667442905035299,4597129781323616925,3324060216807132712,15758882354852618188,13898703962801777113,17446043477908528161,13254799600505639965,13994077463454576418,17364979117116100092,5702308829696327037,13970787208931757091,3078969867559028700,4542771239523693810,1653073914408750382,15344115520578445088,12966646519350608588,1106578425008678322,2507012719691088577,17370267157572680642,13555320648814890951,13911437902289943567,3174963639521100027,13356440711292765551,18066671432698125093,4610431982243920267,5570209046564934396,1012297199803235375,16193870057914240575,5597038125621761264,6624051674440353529,14048087143393406575,4263567107838193579,16081557204808269660,4299607182283552146,4289743577790557499,4255430747663417403,12949378603533773960,12950861271476187859,188146341252595]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w30,w24,w2,w5,w11,w180,w44],[w177,w30,w24,w2,w5,w11,w44],[w123,w30,w2,w5,w11,w44,w110],[w30,w2,w88,w11,w129,w44,w110],[w30,w2,w174,w11,w129,w44,w110],[w30,w2,w5,w11,w129,w180,w44],[w177,w30,w2,w5,w11,w129,w44],[w260,w30,w2,w5,w11,w44,w110],[w30,w261,w2,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 466 [11004650348046617595,10822082786526414537,2939772275639865897,16077322912956883074,17953914553984689570,14721438339877780338,12835798492560317106,10017970122477189311,14048221807961205913,11960077029366016921,12685245010438962603,13370054433395569130,3434983149637644842,13676391709866177020,6569534336911760317,49733296163859214,18121392379719877976,12881072768361999532,12794972393873323445,10574366986546298815,17964203720527108809,6560625035228059974,791450188344832091,10976820451703623855,13375509868806868750,12442331926745555698,67804351635077933,9635545640879894543,14038524656731753205,13899723083092855755,13815090473402562699,17953616961130250168,6186140304589756853,15197690446388193625,17968518847153953157,17984519098684870512,17874674272556546960,11149150819708414848,10885007787534257934,49743052802006847,1057267685255785644,6341262547921623932,13654064819796356229,18130537913428782204,3241460716727910395,14610453286592040975,3228004339376374474,1138333996821589069,13839504484426902208,1084664780548066497,18212573990277412048,1220774205687908352,13667524009572191660,17063436261870390444,3589148438787826]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w33,w30,w2,w88,w11,w44,w110],[w33,w30,w2,w174,w11,w44,w110],[w33,w30,w2,w5,w11,w180,w44],[w177,w33,w30,w2,w5,w11,w44],[w2,w257,w5,w11,w44,w110],[w188,w30,w2,w5,w11,w44,w110],[w188,w2,w5,w11,w44,w110],[w84,w30,w2,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 375 [905259783134325755,6449166808427530510,3435154244124576014,13372552452426895611,16802136073432133861,15194911132224060082,15601261741894513593,1032124762366714610,12367716079665645613,3259248427630636077,3439831658790607661,18134638613176585722,17478722599822003083,9842921492769778989,10529954212631064752,1050133462130764073,10185275221235804562,13310599500700167083,15195052306587036575,10446381432908089755,12363114049040986601,10439131307439731177,3072263273760547512,3106687000817641487,12877848525172055342,8997631178662882050,13092173783835126956,580402160990531765,10051061835372753125,10018459443790786699,17717332469816031984,10020139926054272169,1107339802683669643,16153457679689068046,2098127254113356233,13889290412996173056,16144292349199778240,10058993776942309504,137709436705441977,886647004558527500,216527328]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w300,w30,w2,w5,w11,w44,w110],[w177,w30,w182,w2,w5,w11],[w326,w30,w2,w5,w11,w44,w110],[w30,w327,w2,w5,w11,w44,w110],[w177,w30,w2,w88,w11],[w265,w2,w5,w11,w44,w110],[w1,w328,w2,w5,w11,w180,w44],[w177,w1,w328,w2,w5,w11,w44],[w329,w1,w2,w5,w11,w180,w44],[w177,w329,w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 408 [10439838581121559420,6560437728781938160,10992740294612486923,5623186336030199481,16176938924075638937,17360582685517152452,1012056110164671789,864706571199679309,13631834096501915840,13415643482249235456,888880387498650290,1057267338957270188,6341262547921623932,12442320405427825797,11253224620125194688,25714610449111964,795768116960431644,144261801091051692,12707801375614542559,10075097792467832533,12118608119797813983,12821761384949624715,13838449854840831807,1138140544803544736,14662871001025224266,16869993730873720011,3919028601249275461,13815283818579310052,13982509110013931711,3563252466249240118,5412031657074167483,8048132696686611227,15808697674106976703,13526204212784388790,863396164338965275,3986694082656467723,3256590417792284371,12746097561156334290,13668905070919531965,18089565501749310641,15786765504688282470,13452287112713539259,4385211550478893562,439104560091]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w266,w2,w5,w11,w44,w110],[w177,w1,w330,w2,w5,w11],[w331,w1,w2,w90,w5,w11,w180],[w331,w1,w2,w5,w11,w180],[w1,w41,w24,w5,w11,w180,w44],[w177,w1,w41,w24,w5,w11,w44],[w33,w1,w2,w90,w5,w180,w44],[w177,w33,w1,w2,w90,w5,w44],[w300,w1,w2,w90,w5,w44,w110],[w177,w1,w41,w182,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 367 [1496287021321166571,16221479741012697102,1257878651024793157,13740867489509404183,13740483290962902712,10439063632738827960,138960729306181149,4419439484179890188,4435073926683126923,4715531517070397,12686606065647550657,13837519555778386705,2168692921261359296,16230283166059905216,15146612141433293827,3751378794554020066,14358766140056878,15804780201981522722,10136384347098166030,13104170573741813791,1032148626528123581,16911257397506137051,10098147687917994944,16328082392811203925,12333322825208310163,13142113644016654037,12364914989231069386,10532435981311729579,2182762250660887657,5624730198440877084,16160045779179028489,14042306102775646897,16180267479982801088,10035419342067253445,15784465837727726336,868021411938091038,192]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w1,w41,w258,w5,w11,w44,w110],[w48,w41,w2,w5,w11,w44,w110],[w1,w2,w5,w332,w11,w44,w110],[w84,w1,w41,w2,w11,w44,w110],[w177,w1,w41,w2,w5,w37,w11],[w1,w333,w2,w5,w11,w44,w110],[w267,w2,w5,w11,w44,w110],[w83,w1,w2,w268,w44,w110],[w1,w334,w2,w5,w11,w180,w44],[w177,w1,w334,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 429 [913107001188288828,68609591011404556,14690836174917540892,16212002143525654199,1466866434813518064,3174476214548105995,14888669538322283772,8299240400912639,8863291858990361531,13887977325644070940,13527523675804774849,7740358314360420203,10086952687400666800,870598788337682617,6777864393331577100,10378686098918021487,14888623630962440459,2139450620611444928,15784563367940745622,13889111623660521664,13164514299927975872,13527483635011596742,12689868183108827972,14611865081905967537,11600384015027651274,15913416196707828196,5390750272829839308,14316077543204912158,7416355186879184458,17797053776801424620,18216160876866299421,15266574713598303452,14776288855580396739,4453334621372210399,4466478245814856909,6076452026243116349,12956981332259110596,832653507022237887,6016003525722690195,1022805002612339669,2007439050506382834,13668635648268639051,13392310690920644528,6752826425939720890,12762557396968717749,16116992025701367227,4362928844401515490]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w269,w2,w5,w11,w44,w110],[w1,w2,w324,w5,w11,w180],[w177,w1,w2,w324,w5,w11],[w83,w1,w2,w11,w44,w335],[w1,w2,w5,w11,w336,w44],[w244,w1,w2,w5,w11,w44],[w83,w4,w1,w24,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 309 [2212874596818886379,14708194400684348849,1178635808298261339,13740789355631434622,3390894901870264,868075294448913387,1274819617669324320,1662233294576287936,2212078358060854158,16933547844594098911,13842852612154321803,16070217495636738240,211880340362239376,6617712917342936156,17734944778790621198,6630131833745792096,6986805201043584448,5791900495724375405,16048547586934505502,1002910646034030256,16231247471347389921,12819972297785982549,16839213124033610212,9793555575135050625,16479035322682117918,15865550250267344513,15865280836009778285,15869784433202429199,1093755751712476220,6987011300990240477,2797341002586960095,1020907292652393999,3078969137901194175,15855608431127687388,2508412271818059202]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w83,w4,w1,w182,w11,w44,w110],[w83,w4,w1,w2,w11,w180,w44],[w177,w83,w4,w1,w2,w11,w44],[w1,w24,w2,w256,w5,w44,w110],[w83,w190,w24,w2,w5,w44,w110],[w83,w108,w1,w24,w2,w44,w110],[w83,w130,w1,w24,w2,w5,w44,w110],[w270,w83,w1,w24,w2,w44,w110],[w83,w1,w24,w2,w5,w180,w44],[w177,w83,w1,w24,w2,w5,w44],[w1,w2,w337,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 481 [864832900429524138,11088129326674926604,1080877156832906252,1798590281895656974,14754721798330766028,17922934489493987132,4419606886362918701,15850642149432311074,14036590574333641352,12744921207384574092,16135005418274369021,7906028171194947697,16348026780358757709,11078024406336525659,14605298795944785493,18090396413349006480,10307257245168025003,4664919071198612145,71986315498945988,1027356933369165247,7744902093565653007,7729420761855811599,12853290091198791695,12419709905550885578,5025398999902080655,15911951974222568539,2562282424241511244,2766287536893521348,15864198916579542187,11253877284555591454,14041339752169087039,4784106356271309053,2607108429719862724,15263767247734914219,16496707371856760307,7538071692784594756,2480569589879461992,11470090346521424588,10561729253980045350,17806655460707483890,10893962209306360866,2306441204220635538,13452882369617641246,12370074997307800778,12365399874172964130,13455841871301862671,8133408122177523354,7687897089092029937,15758696319090886144,15549201180049791667,13167311470273353665,5606357078126888635,13961189907390063040,8192530870502648641,198893820]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w48,w4,w2,w5,w11,w44,w110],[w83,w193,w1,w2,w11,w44,w110],[w177,w83,w1,w182,w2,w5,w11],[w338,w1,w2,w5,w11,w44,w110],[w83,w1,w339,w2,w11,w44,w110],[w83,w1,w258,w2,w5,w44,w110],[w300,w83,w1,w2,w5,w44,w110],[w177,w83,w1,w2,w5,w37],[w1,w2,w5,w11,w44,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 411 [198173969696484220,5023118883306737422,1030199381143368385,16153405870414306831,4682040333345621714,15899070872493771338,14415755071549655772,13840090455120810240,13854198636121950665,6777299239020003777,128058748643777391,5551543392045401265,12370221667576515777,3310304059025558747,2161939752094206415,2418163276054399855,8943336853453457602,7755693108701699195,8358940065995144123,16158078476153723675,7728423513179091924,1081163805699257358,5891205292942690766,3219137139682363589,1153278005874474048,17297922777064295425,296183987640664151,13890192382695899221,5799365130464265280,16160284203010625294,13393947450797580528,13838556721414713354,14743880937875521024,650974155237277792,54056930846491807,16144279499159237343,16807021559478718656,9876280799980805377,11094369178490167086,14710147118585922575,15986935070426652620,995771456313092096]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w181,w1,w2,w5,w11,w44],[w113,w190,w24,w2,w5,w11,w44,w110],[w24,w2,w143,w5,w11,w44,w110],[w190,w2,w184,w11,w44,w110],[w190,w108,w2,w5,w11,w44,w110],[w190,w108,w2,w11,w44,w110],[w190,w130,w2,w5,w11,w44,w110],[w190,w2,w5,w11,w44,w110,w274],[w190,w340,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 372 [15496406332502007371,16529887994711692744,3337700268267915474,14199736895038288607,16480893279668729020,16085780664507895283,14752870755684542081,11253418624414429890,14636077959142518475,14638936070899692235,14644522281455111117,14644858113112329019,7798892243590099470,18074930962146028749,5580206002033790880,7835335137197517854,6819545640690437067,3619834862495658468,3724308292682269542,11321246509623267964,14684874933715909074,2535455897987989994,16922308530009546230,3919015424484646465,16905891969175771826,13597435161932996161,9358231819160111980,17537177337607734223,14931091234710886685,11941238026624890468,16870144920081293164,3811237446381488881,5268636136969839462,4342538281711610436,2574427065431605476,13242192369319916603,3621996104942658220,8048886146836686390,12948512470191588603,13128525504277556412,3766762615479925615,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w190,w24,w5,w129,w44,w110],[w190,w24,w2,w88,w5,w11,w44,w110],[w190,w24,w2,w5,w11,w180,w44],[w177,w190,w24,w2,w5,w11,w44],[w113,w190,w2,w5,w11,w44,w110],[w190,w2,w143,w5,w11,w44,w110],[w2,w143,w5,w11,w44,w110],[w341,w190,w2,w5,w11,w44,w110],[w190,w2,w279,w5,w11,w44,w110],[w342,w190,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 462 [18208841348003153332,14264507199091846204,14684880261113130187,17502370194671782700,14986869357270026525,14107754517885203895,12923989921440883491,4012538738267872101,17631396355090693899,5604958129651822496,14111680252341349547,17452478738833652918,14122072351142302540,16409179650357684979,14684943418865689553,14607088600281265382,18065747585510698086,13185183348867950138,7384485962368892015,16590244849693154267,5528109910600435648,14396565139266755419,2159049947299577783,3205448158536301817,1115903838385876092,18121531059647321338,17472977730260499324,18157278517244205597,1115835853507869499,13608959786229667066,13599942597854148300,12446434018291936435,18143672170511629403,7798892311673007355,2160797088299600748,13898050367927339818,14628250926725258423,14672046962761255725,14658314555320290253,11600389469424569147,11664087804424645740,15257305812889818035,16117094757061342140,14604237528266884513,12690962864274917063,7811431773652666309,14967650447924624508,14750115302086066407,12659870133464321975,6579685112302385836,13816125288473936987,18116325435321924799,12441132155862465294,2866481854285335212,13242769125958787551,8978521791253695199,13242771466182511563,4031]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w190,w2,w5,w11,w44,w110,w343],[w190,w2,w5,w11,w44,w343],[w344,w190,w2,w5,w11,w44,w110],[w190,w2,w276,w5,w11,w44,w110],[w190,w2,w276,w5,w11,w44],[w190,w2,w88,w5,w11,w44,w110],[w190,w2,w174,w5,w11,w44,w110],[w270,w190,w2,w5,w11,w44,w110],[w190,w2,w5,w11,w180,w44,w110],[w190,w2,w5,w11,w180,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 440 [5497783598015253773,13459671208844314236,14675575307041486435,5022673352942990027,13600790402926603355,14752868518323087311,15546668595654675639,13028834349725240508,13973775658094934508,13816150770498650038,13599955766427303135,14102963601113860047,13245007083094098871,15255874266029930447,18157212871229227216,7476235655592463307,17056744547626564298,14653478830157777698,2557055495965494084,13245006032299543858,14635042889041491916,8992418294389263228,14698618674457836795,7790890272559987630,8993121089830583291,18127826396675538123,13815577649793649167,18096420093249149775,15761148168833659643,4308674681920879290,4236388215813772018,12392775001929631331,14662782726306161203,13093150123847482571,2572595964116186693,7411638273277403615,12853852102252347615,4591085279595247555,16405667492084529866,5660802304679555618,1079568908652075843,13172958264010922710,2159141455323462463,14658367130813922122,4121411799054332923,12914862721465267005,15213779500792008639,16086149778163875770,8047156261642123555,2783]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w177,w190,w2,w5,w11,w44,w110],[w177,w190,w2,w5,w11,w44],[w1,w24,w184,w129,w44,w110],[w1,w24,w2,w184,w11,w180,w44],[w177,w1,w24,w2,w184,w11,w44],[w183,w1,w24,w2,w5,w11,w44,w110],[w1,w24,w2,w5,w11,w44,w137],[w1,w24,w2,w102,w5,w11,w44],[w108,w130,w1,w2,w5,w11,w44,w110],[w108,w1,w24,w5,w129,w44,w110],[w108,w1,w24,w2,w88,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 511 [2786262290508008316,13816959425406782134,15811288848965810874,16621491062939805198,7852993244591778515,12352730406535870155,14968521982258080438,7852989152566820790,18157229153633804767,13456113167528360877,18157348058159475389,13815301675643452635,16446424283416804063,13906196237416120563,4255334079741943804,14658288572663819467,14259587251281071940,13905932642399600891,13617966544292953276,7388986129242111036,12174193562920106415,2369856839990297483,3522029348595159933,2581094247395697408,16635555769701121075,10032602065976997424,7189652410672573659,14270781381102188251,7393493161623617728,16590244849693154267,4560737619141963968,2157459574452354318,2585025563372418619,2159013255546878767,12620790770122679883,1973920768780977770,10024439766607312411,16097598513951941606,4157783093665492672,3725492669283253147,3728632718201660339,12817001609757668211,14060487714721098810,12816996282664689150,13491692461338078924,15081450967758954268,3313079321727083463,4370741579945729935,14246489103187231268,7780845765522246594,3619834205552686770,5454386031320227682,3220860528394771956,14143008361958982111,15789044565826388219,18285419587837084226,3919015424587463776,12645413910762224306,13617336600257941317,701660]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w113,w108,w24,w2,w11,w44,w110],[w183,w108,w1,w24,w2,w11,w44,w110],[w108,w1,w24,w2,w11,w44,w137],[w108,w1,w24,w2,w102,w11,w44],[w108,w130,w1,w2,w11,w44,w110],[w108,w1,w2,w11,w44,w110,w274],[w108,w340,w1,w2,w11,w44,w110],[w108,w1,w24,w129,w44,w110],[w108,w1,w24,w2,w11,w180,w44],[w177,w108,w1,w24,w2,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 432 [16080734855173753803,17924853716083327555,2504741299226909725,286474027183300396,3300922070093447647,14712748499927223310,18064725364066599391,9867576028206259404,2572377950766882685,12888135921865711419,17754078751894152813,7120717801999174941,16099880346633408991,5556862389553357777,7408948524230311158,7481005709119774494,7077462044401529778,3726959448224378566,3728632168326468063,12474394399024081998,2158037572855447779,2577123171384745933,14866181102944833231,14684950500760080163,11774156430674881084,4957043324126413932,4376077427206767786,13418021223983102755,15122888311295916867,7365132395478950991,13597271327586530371,1036688158097533548,2157472571069868612,13903775203605597148,14271868582385024964,2158968305672265215,16139843659953550957,14658314504619471841,5048329347798387516,13899512655066738478,7822527591981761487,15147068361761758710,5544894851268686371,4482155729355893811,10321471544818367804,12924876171836669500,4371705226318231242,15809270107300326498,14044153709584631404,7376366185756757603,61803518939]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w113,w108,w2,w5,w11,w44,w110],[w183,w108,w1,w2,w5,w11,w44,w110],[w108,w1,w2,w5,w11,w44,w137],[w108,w1,w2,w102,w5,w11,w44],[w108,w1,w2,w88,w11,w44,w110],[w108,w1,w2,w174,w11,w44,w110],[w270,w108,w1,w2,w11,w44,w110],[w108,w1,w2,w5,w11,w180,w44],[w177,w108,w1,w2,w5,w11,w44],[w113,w108,w2,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 484 [16080087549312357021,14035963755756386273,18148084402891787810,2157473458965046011,14852294104875918014,5552723642300639186,2157589340637295275,2367452902180683220,6128956768626281741,13795129079560611014,2157803792755293998,17783631006295335455,17466685859283742493,13699376060710407965,1955187324224123547,2455786373094370355,2157852195967411855,16077326353579582079,3022443033073207537,10592392526896493023,5454927580723280765,16072875318916660146,15739426178411780593,5651978847542734662,16117113866969047842,12984919724222262257,14642076616895455665,17023856883418254139,12336463510957704003,15826436114940720246,11179731305661621414,2821066538210671026,18089564563423886118,17448982717576131923,9015005449994555165,2532005020936484082,14398890039776001294,13020552054888604611,12331607204507097889,13812734373020069883,16983661699337663837,14607084953670586656,13456116585532480182,2159435024748473789,11341941265956289727,17338801593976680974,17230200282007194633,18064501252904050557,3180139668593905709,16080609111431717570,206927891855700738,17448918438708961061,17650346008930082794,14708245450181258434,10313994848106957949,3024428382909]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w183,w108,w1,w2,w11,w44,w110],[w108,w1,w2,w211,w11,w44,w110],[w210,w108,w1,w2,w11,w44,w110],[w108,w1,w2,w11,w44,w110,w137],[w108,w1,w2,w11,w44,w137],[w345,w108,w1,w2,w11,w44,w110],[w108,w1,w2,w102,w11,w44,w110],[w108,w1,w2,w102,w11,w44],[w108,w1,w2,w11,w180,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 469 [15481824983285316668,18288291102881346726,17793772650016053309,2390834232314691885,9042454193005331167,17358213349613224898,5777546380406767917,16483803710409686050,5849598112345928224,14132979144039693771,2765542168550591949,3076570753411395062,5346797213633963691,12370037612045616108,13115290510068670259,945987554491376563,16096540326281471245,17767032524072433682,7411690702017110317,7089901795240733403,3311944279828651814,18235883088758628289,13052889337749692717,2648981756518879853,16117008617972896479,2264670214035453970,17375695512802845174,16087471341206184493,7431747947885651234,11024171490385704479,16600820602078193371,3311950174477233649,11730693282259459953,17753862384283592411,14177864946156622506,13331463292106188388,3902389827751273395,4376129804961436619,16403136852034534203,3729899905733280578,12336464302893179615,16297962657622651819,17506105226258154207,1359993569689142061,16078997322579324616,3311187181928915250,4268264776504654627,4274810996028268524,17525532409128542003,15050808750422016796,12961337970121501750,3311134384472645426,14982381940994400147,13597266826708073249,11965839511116332211,3761861334820643747,15552684554626260675,993189735]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w108,w1,w2,w11,w180,w44],[w177,w108,w1,w2,w11,w44,w110],[w177,w108,w1,w2,w11,w44],[w290,w2,w5,w11,w44,w110],[w291,w1,w2,w11,w44,w110],[w177,w1,w346,w2,w5,w11],[w130,w1,w24,w5,w129,w44,w110],[w130,w1,w24,w2,w88,w5,w11,w110],[w130,w1,w24,w2,w5,w11,w180]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 376 [3612775129493114749,3657817840630415933,15475252068353446623,3726380410275118386,3692169681499339884,3729893304607224799,12961146229814641468,3665786323659930937,12095750191955732443,12370093184798467803,7810946536630037282,16098068381535964891,8012712614293170994,15809840778042610399,15554081673512381878,15828883219958214135,4358758601479400363,12690981965687110827,15259259687727295597,12956220296079894215,2207843966360210877,16865440486077121504,6793083133096500801,4749676931101619425,2180281040822853918,17645488469387920865,143577601865225261,4468114749374984683,4818575494399205099,12881385780339040529,14685042662801851829,4856626713866977219,2192343673320982212,10109648619174945852,8133373676751045343,17526950903858605563,18126965735551681581,4342387994077971668,14894507010673593267,14111680252576444214,1428691056171425334,2176438046498631987,209469]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w130,w1,w2,w5,w11,w180],[w1,w24,w5,w129,w44,w110,w274],[w340,w1,w24,w5,w129,w44,w110],[w128,w1,w24,w5,w44,w110],[w1,w24,w237,w5,w44,w110],[w1,w24,w88,w5,w129,w44,w110],[w1,w24,w174,w5,w129,w44,w110],[w270,w1,w24,w5,w129,w44,w110],[w1,w24,w5,w129,w180,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 442 [283358556389912545,4090181064377428798,4878603329082745149,6569726201202157263,17717406467992002788,14079134674624730157,7161685921289714795,14070982856648967222,7137751752231840715,1004553466676372494,18186488997680014446,8371626307950625503,14973852698950766187,7195692537263435261,9193023264909965020,14246796859797087676,4818726556373038515,7143768711707434562,4414336217247511350,14984652430235360252,16121860843884234167,13530427431352381778,2718139744803340533,14685129789310479195,3155914743252459007,3443230376510865887,14686181003033490172,14074557805437635535,17490903168261540043,1091369605318526253,13905245570549452027,16089971346528769135,3313470378436675154,14106191986368651188,7366705708747112387,10142373898101768435,1111258877589732540,14066803081726720699,16408143016557200818,7147600595014399026,13595016816994511670,14606034218832896700,7738138975122339250,2768530431707380843,18149752505673857851,17357548115311601163,13599853190492136973,3174539809761512390,4679771724476787803,2471970645650305844,7725559238729935811,7173270396767958012,3312029168319054646,933]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w1,w24,w5,w129,w180,w44],[w177,w1,w24,w5,w129,w44,w110],[w177,w1,w24,w5,w129,w44],[w1,w24,w2,w5,w185,w11,w44,w110],[w177,w1,w24,w2,w88,w5,w11],[w1,w2,w5,w11,w44,w238,w110],[w177,w1,w24,w2,w5,w11,w180],[w1,w2,w5,w11,w180,w44,w238],[w293,w1,w2,w5,w11,w180,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 499 [17959108327857256131,7832034290447248565,14107177935075848441,17927861599472858819,17560992844574868525,16085796905681143085,2598464032419136578,1122280055977751075,17959296019681114308,6582904418957713328,7740205393468875820,12752710568087321707,4496016357527546142,10137872208859901611,7189615471974480230,7596084567848085190,7812355180719705996,10865144754060315407,14632079513234378604,7407030763531597510,17925982242587914155,14107072586534868013,12752704373454614008,17990667697469739743,10511273553397824592,3310652535667123965,4230205285189792869,14964244452494487211,12371945293419819193,6971878624721747371,12369996584345209868,16914884389999735263,4340532893772020688,2572588564810163958,2530315031732284475,13202156293867830979,2529934212862261047,4411054520569379900,12920279721439902491,13135623228585262011,6968811239063118260,12843099606811556619,6982099889764383587,8135250734937746930,4446858586243314395,4265161967312178907,3512720571773141938,5971560055430966322,2680260719365535550,3730046828212900661,12913193280886527799,4592459627856870321,5900829514697739787,1959977540862812942,7793130726398946227,3311222301743868989,13899020160554230725,943043]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w1,w24,w2,w5,w180,w44,w283],[w284,w1,w24,w5,w11,w180,w44],[w177,w1,w24,w2,w5,w347,w44],[w177,w1,w24,w308,w5,w11,w44],[w1,w2,w237,w88,w11,w44,w110],[w1,w2,w237,w5,w11,w180,w44],[w177,w1,w2,w237,w5,w11,w44],[w348,w1,w5,w11,w129,w44,w110],[w177,w1,w2,w88,w5,w11,w129],[w296,w2,w5,w11,w44,w110],[w297,w1,w2,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 406 [2970607461160663475,16078711045668727867,1238741355366415666,14065885042709774019,4121853329805472558,16375368359185954615,12870070520818383282,2526100737888599747,16514122830149726943,3368994948361844531,12749043773491899442,1038843717489466209,17642477343844230159,1362017210349870349,13176366399133430113,17780140620379873514,14074557580230495345,13527624368908581064,16774725295712590795,13812750825734238448,2938814078809134544,11064321241028681612,1998385991942362005,1985064393209842841,18089828908542925643,6395939263283138315,5971646299341874572,6753527637311277749,17983361201261449612,11835997212991523952,18220715385088355068,10149860444531174108,5428824853653688283,8140806043883967669,12803693109518056799,15760156541919632125,869407535498105067,17660353535294770316,12442578993064494448,12762838186207731947,14609866310969732629,411428859196847551,16146076327182972897,6839575941423890715,7124419724304172513,19]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w177,w1,w2,w5,w11,w349],[w284,w1,w5,w11,w129,w44,w110],[w239,w1,w2,w5,w11,w44,w110],[w177,w1,w2,w5,w11,w129,w180],[w284,w1,w5,w11,w129,w180,w44],[w239,w1,w2,w5,w11,w180,w44],[w270,w1,w261,w2,w11,w44,w110],[w1,w261,w2,w5,w11,w180,w44],[w177,w1,w261,w2,w5,w11,w44],[w177,w1,w2,w350,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 438 [4468114775367225313,1324866563343458027,13479760874832445920,1240229260545826305,12594960966526636475,13599109224025413082,14972962249031585740,18162538994348018463,2097970283827399799,14972054149375982716,13221222392338436545,13957147601779014577,4111664370341886911,6772566031162597356,7124515452599729245,17714303941991510452,16099728274023713559,6763102460848224850,15482209338060559709,16095174976357555557,14110838858636817506,11208436228795453134,15590767897947517311,9063720499795932629,13020319786844577244,10158725530557111572,14255397808271821943,13527601316401223544,16135334303980967377,14467848289584430418,6744356012260971992,13216783712292888460,1081134653570247542,2025535773927389616,17298086956483278609,8055898547310820096,5998017734617386183,13959957180859577301,14716987107124084988,5412127248469540300,863508933300275995,18148328164316482555,16598506078461718285,13527614516891575632,4448824288824327121,1692815137026555325,138237284523041137,16148695621360872254,445311203289107555,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w1,w2,w5,w11,w351,w44],[w352,w1,w2,w5,w11,w44],[w33,w298,w1,w2,w5,w44,w110],[w177,w33,w1,w2,w88,w5,w11],[w1,w2,w5,w11,w44,w262,w110],[w284,w18,w1,w5,w11,w44,w110],[w177,w33,w1,w2,w5,w11,w180],[w1,w2,w5,w11,w180,w44,w262],[w1,w2,w5,w11,w44,w262]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 424 [16050463918357417451,7868322216165686960,16275535032494200531,2198289545914540473,11186521365130190411,1492624103993108606,18167040499216031307,13899462778191593700,5167796753628081231,3311988957690966772,12892314431586088278,14605643820940783792,18066952256273166560,1007321803945732464,12383688403251683279,7723588656606002462,3273322165712544479,2177931268656471420,3633593696809874668,13203494393578548508,12804698481381291830,17938083448518062523,13525213904214134541,12595085130027703099,13384357964282645036,5425459509794360777,4308950799222631537,15820260516914056139,17128510672430654175,6186650856768396080,15809374067312942514,15842371772890642395,3906348359414922678,4148082499020579807,3332312855691856891,3613913796935443167,3950799511489950498,17525537194830447469,13524788202138734349,10444216505463552945,4679775273168638201,15219588194950695277,14082031692157250870,7872558122309729331,3951577873626231007,12912355402391108717,834065345]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w33,w1,w5,w11,w180,w44,w313],[w284,w33,w1,w5,w11,w180,w44],[w284,w18,w1,w5,w11,w180,w44],[w33,w1,w2,w5,w353,w44,w110],[w354,w1,w2,w5,w11,w44],[w177,w33,w1,w2,w5,w353,w44],[w48,w2,w5,w11,w299,w44,w110],[w48,w300,w2,w5,w11,w44,w110],[w48,w2,w11,w301,w44,w110],[w48,w84,w2,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 347 [8651188969752082867,3252497555343765987,13975581374340604430,16374259450438185187,4002629729375599024,1492012502090132979,4450416442079240914,17063167680926505947,17022370310574083308,14901794129539484808,13597419238339581822,4933180988259749068,13456105745249539291,15842374224964299850,13313845252851612340,15197633398957860029,15974810839000934621,17136729560553282998,15113431352813675697,15825013275394686172,12762565489307903628,2223524910607211194,16999747448509701803,4612051107475876608,1027018674881552670,13743124449661595825,5542594198482501296,12731970008425301057,1459168346423738640,11974492934060114974,1496287157653085931,4624710701066347534,16950987929436348766,2161975538712962078,16221474244226060772,499375660957253]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w177,w48,w2,w5,w37,w11],[w302,w48,w2,w5,w11,w44,w110],[w303,w243,w2,w5,w11,w44,w110],[w188,w48,w2,w5,w11,w44,w110],[w2,w305,w5,w11,w44,w110],[w48,w2,w5,w11,w44,w355],[w48,w2,w5,w11,w356,w44],[w177,w48,w2,w5,w11,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 317 [5623656737722634209,7124441047963144672,13127413474934022426,16191531452271030529,15433255414160865216,15064735028000545547,13244733222076605647,12883918661553665998,8999931426757390830,16068979860041370603,16937487876306680547,13092279336844644577,13093567130493695941,14685090404641930942,14035397876178181867,13910312320649573063,16937558815245656247,1058874689426521105,1060000589327076331,16211584310877883919,16144994610360823282,216700320869121201,16074470779268426606,1061692684611814258,1291352127606352670,14784417205531528268,1288062805542748460,5534163165434170444,17200585171717514433,3320491301253734642,3228285770648260111,14834312780904986593,1014923867278145761,1288227268600729099,1289751333280238606,13898422915034074126,4868726656683028]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w177,w48,w2,w5,w11],[w177,w1,w182,w2,w357,w11],[w177,w84,w1,w2,w37,w11],[w177,w84,w1,w2,w5,w11],[w188,w84,w2,w11,w44,w110],[w84,w1,w2,w11,w44,w358],[w84,w1,w2,w11,w309,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 312 [3310523055937887921,13718773024256229735,13398898147440082430,16857501990695987968,4620117081632775936,18309403543188787302,13312272635597548289,13312271065834064062,2130447819415296190,2223370892778454318,9079415045510663168,2211514939950891265,16938537574151688639,6994624659414114590,1225261677453252609,2013355393027215372,868651435577707423,10415586486698118331,13767134628186744816,864912607180065633,55739301433106176,648622322852301968,703370971910639454,17320809113884745678,58775497095546669,5497787958369847598,16050792512628970209,11052929429357207231,5497788919305751574,12683474745464841409,12889667286829837822,12673670972239123950,9907696]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w177,w84,w1,w2,w11,w110],[w177,w84,w1,w2,w11],[w177,w1,w182,w2,w5,w11,w359],[w177,w300,w1,w2,w5,w37,w11],[w1,w263,w2,w5,w11,w44,w110],[w177,w300,w1,w2,w5,w11],[w177,w1,w360,w2,w5,w11],[w177,w1,w182,w307,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 341 [5482218722204590049,1246394015522155281,5489347816248447462,2211807346236986561,10814861735360099039,651053544925328095,16978208768329844998,16938402225823246742,858793257894559217,1783954871314947505,13528175279296480908,1491055475418991629,13889120952010926942,2211549696898046208,7427059826950623,1806102885768990945,5556733981325287680,13899417653707065840,8192530526904598977,288302807635480000,12775545650094914846,6989870137263385374,16130745885156663771,12383492544658281985,15847001311879740342,13396918883773495787,1039695680214404542,5408385451023896747,12818565376132637873,5457037968315156457,16725888618390403854,16213519732098330033,12775338763673003187,8450729069739540]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w177,w1,w182,w308,w5,w11],[w177,w1,w182,w2,w5,w11,w347],[w177,w1,w182,w2,w5,w353,w11],[w264,w1,w2,w5,w11,w44,w110],[w177,w361,w1,w2,w5,w11,w44],[w362,w1,w2,w5,w11,w44],[w363,w2,w5,w11,w44,w110],[w246,w1,w2,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 369 [16225989064865701451,5425464171804353715,208493662903684027,2182859217837235787,858780219407985425,17572765238653815627,5410147725940760085,5408177415697313798,12758217346690124875,1014124316235337956,16936713287553118699,13183125729116375819,27550524246160564,886043486625454923,8898018976250246320,4738279849913445227,1016413956596657003,7858227672774049295,18018925476332484,13382926440464272155,13382289386977824996,15821629643413893296,11174751995272317723,16479065248437602459,2184781412891826304,2205375457607622171,1603217825959883749,8940969834121874251,14250885516675034284,14969914465012546773,4385609783967207383,14968504811910880428,13100920621113347386,954276865488831951,14352408859822248164,3667950955125371615,16502266350431071597,2181368215948963314,3733517359454082496,542539783760]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w1,w364,w2,w5,w11,w180,w44],[w284,w1,w5,w11,w44,w365],[w284,w1,w5,w11,w44,w366],[w1,w367,w2,w5,w11,w180,w44],[w368,w1,w2,w5,w369,w11],[w177,w1,w370,w2,w5,w11,w44],[w177,w348,w1,w2,w5,w11],[w177,w284,w1,w2,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 321 [16127588165022977021,5993817977946887519,16983944236211885939,6146371423935993024,11666608486226796108,2011066807598770014,1491005674535078731,15851785712512382129,16779337215975404012,16651132397794617779,13821758176624947472,5886680599105623376,5497889419227797278,14327290982167198487,1953205771040609476,5425449136246169243,11186523564241996817,16725912848837109854,16479151186859084565,9924157565467998064,1953269579949652408,9564444618568846102,870515826171254376,15931678892728828235,14830878111935765969,1012389676702020320,12961572932805332155,1288242720097223144,5409361619848379211,5410143797012377931,17129119294247354011,4504138061252041568,33566828211931]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w284,w1,w5,w11,w371,w44,w110],[w284,w1,w5,w372,w11,w44,w110],[w284,w1,w5,w11,w44,w313],[w284,w1,w5,w11,w44,w283],[w1,w373,w2,w5,w11,w180,w44],[w1,w373,w2,w5,w180,w44,w283],[w374,w1,w5,w11,w180,w44,w313],[w1,w375,w2,w5,w11,w180,w44],[w293,w284,w1,w5,w11,w180,w44],[w284,w1,w5,w11,w371,w180,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 439 [18184793859088630250,10216693706914520219,1492013076695375197,14823817525000982471,12595139534766452152,14671562773330906142,12802305254050294987,14375139149567431860,2198295094192091374,16650172083154467011,5425460862542102144,5409346763977396017,17135846834881383185,17135846161318268608,2011066807599615680,1246108475622470833,17572834299173665611,5900625822576357563,15208219697303462670,2526854654811648883,4337862276364172995,16085058216263408444,16373940609074445811,1671819472570355329,1022949072894485683,14074016217701814252,2919227129813255118,3680765469703766259,4039589172781048530,863525868426968771,1025902283039312891,3950555067694936661,15218737239656477043,4340359799306593078,16085504274353819355,3855889572642894978,3523137751331320812,3532194213312836369,3372277701179322910,351259045878033458,11208349367562857521,15590767897947517311,9063720499795932629,13020319786844577244,9198868]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w376,w284,w1,w5,w11,w180,w44],[w284,w1,w5,w372,w11,w180,w44],[w177,w1,w377,w2,w5,w11,w44],[w177,w378,w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 379) (nx := stop_x_6) (decHints stop_P 187 [10102286666128011491,1022681376293576499,1021398683411952620,14739220808754478531,14766332224534211724,17062955480803699771,14902067242845637832,14898271828207128269,12805055047590137294,16098346360230171364,13319639821368472068,5619883267220951268,5456978147045127728,5466075675830762427,12746508235076001054,13668676351563185585,13318468724915557556,13678942611354210480,15784759676037225361,15328239779092943179,7259187855245077981,75]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16))))) ++ ((((stop_d_7_17 ++ stop_d_7_18) ++ (stop_d_7_19 ++ stop_d_7_20)) ++ ((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ (stop_d_7_24 ++ stop_d_7_25)))) ++ (((stop_d_7_26 ++ stop_d_7_27) ++ (stop_d_7_28 ++ stop_d_7_29)) ++ ((stop_d_7_30 ++ stop_d_7_31) ++ (stop_d_7_32 ++ (stop_d_7_33 ++ stop_d_7_34))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_17 stop_l_7_18) (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 (LevelN_append stop_l_7_24 stop_l_7_25)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_26 stop_l_7_27) (LevelN_append stop_l_7_28 stop_l_7_29)) (LevelN_append (LevelN_append stop_l_7_30 stop_l_7_31) (LevelN_append stop_l_7_32 (LevelN_append stop_l_7_33 stop_l_7_34))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 319 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w250,w30,w2,w5,w11,w44,w110],[w30,w2,w208,w5,w11,w44,w110],[w120,w30,w2,w5,w11,w44,w110],[w6,w30,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 386 [3310724254201352060,2268902777120939988,17594993985985632717,8939558092639088764,1221234952941360584,13992440985254170492,14031161145414894263,16080995458234041013,14285174762927992896,10026686318189398466,3179079693754117259,17920580385300824287,17708225062073215969,10056609295167662963,13051196174546148491,12758463735384962504,3326905780158069730,13458130836581460828,10064437936433074418,3146992134984076204,3106405242710469405,17965667240034245931,16338813076397335853,13262585279619476224,13411471387557964626,12818007338081890994,18363361409810940392,17703948295805334541,12974306321549437968,10017609426778669279,17360808164773792749,6175946736291013933,17854590178715823597,3124351883584154393,18084415062776999182,1005927042919390251,14029489898715556693,3237344155243827906,14249513324827609933,7131646487074423493,4032352520862665515,13096356944341064747,12746811743915063477,5185271215484767733,12876304472366525323,15119343375581561282,7362805822475264689,9417074147798486571,1221569204576236843,17488251683652199135,6637895922468685357,13308896348672502558,16555769555901072098,256177]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w178,w30,w2,w5,w11,w44,w110],[w179,w30,w2,w5,w11,w44,w110],[w83,w30,w2,w11,w44,w110],[w30,w24,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 376 [831773986669989387,3101725660766330910,10028262378490069003,804889977548573483,12694323558003780414,3214493174965742338,12878535727266143755,135301687596286944,3106933389806930718,795824252244791054,2025506074752916765,16072832417276828939,13054671640287296610,16334802903090342738,13025169553652625585,5591597121395668162,13339146554198503435,3111436933607370930,12817277572101563056,15692145154815099056,6562024850976789937,6601949059451113743,10293081219558485497,14352862756946932447,14527508461475780025,15399418185082296473,10976831672542166750,9808374814926550911,6484373297121548367,4604360519690256171,1085638261221803003,3313735536321375729,3423576595429715205,17087408687753970428,13987085470532694765,1224072685004869409,17721860297287803151,1090450724873381920,1091891952318738977,1138545584419705073,1138317933154471713,17479594756916702498,3396293707948400416,14754635553321193001,12767461589325372463,42334906]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w30,w2,w5,w11,w129,w44,w110],[w33,w30,w2,w5,w11,w44,w110],[w30,w182,w2,w5,w11,w44,w110],[w220,w30,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 423 [6569641741181037612,17704412854530907227,1093410202271296528,12447013324895670983,17707379597314690988,15064277947744496656,12398685481249577668,14247453791633693628,13911437902370424241,2286874020929466827,13339587732077606361,6624051325545021141,410031024513833965,6738991501870334223,14904022595598782831,15188440294043792057,2025755328101691902,15577371805579222107,6560496002995916635,2691839679356668171,1034466448579004653,11081615775394246556,1223785208511842716,1013580116075279036,1295842494490710765,17374813615054196315,13597759333991037990,10439237102038285250,13377364743704749496,17353759331875144954,6855235411161135405,1012055606090324146,12889352760650992461,2021021239379755232,1012976628192375008,5787266305916048095,3310230391734665344,14114349450438955607,49607813070188544,801079848256405696,6569344872488497214,12758416662507417643,13893270991278632965,135301510413530545,10060056773236644619,13092913665551338396,13838486340602740437,13751096868458389248,14904012117559345632,49552793262088368,17463934121422347]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w30,w2,w88,w11,w44,w110],[w30,w2,w174,w11,w44,w110],[w30,w2,w5,w11,w180,w44],[w177,w30,w2,w5,w11,w44],[w1,w328,w2,w5,w11,w44,w110],[w1,w41,w2,w5,w11,w379,w44,w110],[w329,w1,w2,w90,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 422 [795882686537842207,17921039935432493853,600534006115306338,4578455542938275596,6161452874063619838,9286915901115665416,16192786476519949656,7124514788553203539,6137827765679117762,3337322750254743388,16119784185940946520,2186548542595469186,10199809700684727640,17921264507382410832,13137808314409371181,5328568363847985656,1653154658421069912,9358677834843683423,16192789597431068805,71583383176298115,13070254858067555595,13006267584267477176,3310960593274728632,1814383643648876407,6295784141098802955,10583245869294859531,16087372565202460855,2373935890111086976,7790737040998183439,5351625924956339403,4705052952015526356,11665482638507121479,7364014569652610142,13417137426278866499,1093244415525235141,12820289018726884016,11533617494820452279,16914570289467072527,17776207671110402291,17298220680054729472,13889288289843440384,6583062592171104256,12808738402748613741,2052370104646900807,9852765872140107968,16482255770012118524,5458614247633079232,5459695417866599741,14176412565362164924,2248]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w329,w1,w2,w5,w11,w44,w110],[w1,w330,w2,w5,w11,w44,w110],[w331,w1,w2,w90,w5,w11,w44,w110],[w331,w1,w2,w5,w11,w44,w110],[w1,w41,w24,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 421 [16476716079601799402,2037801988544691104,13455364399647401658,12257568595531768235,2238846093770222199,5461938437441178801,14689558071174017055,16116769714575897322,13915924712142056336,5459696300221776843,15842386903414064316,12590408289099591759,13889103355841651423,16887962860108296192,12086108497202175746,16895847333466086052,17316306486955084813,4396586623188009236,2037792802246210572,6162122516185774876,14682927815552961352,4666542870764438603,2179743199102520350,1283773286767920128,1879884968031596829,12762154272735080827,1274924475569453851,864844972236173595,2211796620238127116,16234293324473745454,16230986538441838065,16231326292673487105,11574496365016889841,2376971288845619022,724514170655006716,15837819257509388235,2064823585659988683,16896282834399530603,16865536032918061514,14826430501042366978,12908376195233227005,13669511316429880765,17064265238704957]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w33,w1,w2,w90,w5,w44,w110],[w1,w41,w182,w5,w11,w44,w110],[w220,w1,w2,w90,w5,w44,w110],[w1,w41,w2,w5,w37,w11,w44,w110],[w220,w1,w41,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 396 [8897865981925539451,5829822025054321436,16088466273012410293,1293740416881243296,11592003712989901087,14149091062277785012,7907402838073657019,7925330375209676284,14176271988934577787,13559151880573008971,11734685983955692482,868069165978672926,54254902461594624,2065950169540373038,14333475110209064555,1039076069026176161,13839011902327727530,54254353313169600,7960971025361931342,14391165506113151711,13077181461695678385,17607818960696819943,20443081121434125,12707764358543510619,54254627302169349,12737321568326172864,865219719748172619,10430267192892195008,17313229151241560075,1135119055485414294,723612988795319370,5412125747302609124,11578685101085248588,14042501799198767723,13835566450007350273,54271654863306944,13437488030223613742,554078024663830279,2025505614962819306,13887351195518943424,868222819006152889,12807035662003552476,1070744057165432004,3485517024]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w1,w41,w2,w5,w11,w180,w44],[w177,w1,w41,w2,w5,w11,w44],[w1,w334,w2,w5,w11,w44,w110],[w1,w2,w324,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 368 [13309349853672457459,10126437807081491248,54254432903516043,1120538634594779365,16751395197660958516,9588369270023917682,10104052809803464933,3390894909072095,281572113173207128,5886456618682420236,2237034768350314750,12691016047861122288,5694999982546632280,2242318626368569540,1142595959826406236,13929384818412222661,4490383204434365360,16108491364928175135,15784005053064087458,1004514693924513024,11592161924037386473,1004841604851359660,1106519580137814730,12923989917242091442,11658311596391120309,2052352233866897948,13523096826982112379,17648052348900768282,8889722929990000416,4448908973101420318,4377459099272699515,2211580854371688043,14294159891862172383,1931686687078613194,7762916297250286606,215727601971063580,10439063679725670817,1217858763105178652,13866894530715522929,128086443156376576,16274054060859849185,19636370348278]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w1,w2,w5,w11,w44,w380],[w1,w2,w172,w5,w11,w44],[w83,w4,w1,w2,w11,w44,w110],[w83,w1,w24,w2,w5,w44,w110],[w83,w1,w182,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 393 [16505087962793222367,16262744342450530227,17636632391925575249,12817724758462241549,1954134657559581159,4499631154390875950,6817058426728712632,9922239006952043495,18284978747956626821,5105635696073052000,15865285375805041884,16117556082693438922,14415970720517570994,3311782854053036285,15424719244238542203,18285860294408036598,17788021460857379936,9660046350134677344,6987428860676890869,7916444609418194396,6988962466325770463,18286320778246421775,6987015717951364192,7916408051099770456,6189345024699600860,17849929570954478991,7744919683928422173,16695907835406351211,15872812667360992070,429443261652119647,12708918151021129823,12851872514415986165,2026886192895998645,1661248062332453916,2377269845734504180,4103359119553749234,3297440186321211356,2409671133236240911,12332247952304246542,8884769785437540267,8865255060411369402,868086190235651744,16483257172577992129,704162821663613168,152851485585490655,4391010606275150016,6160929218634428480,13889362679280025608,47565835292441600]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w83,w325,w1,w2,w5,w11,w44,w110],[w270,w83,w1,w2,w11,w44,w110],[w83,w1,w2,w5,w37,w44,w110],[w83,w1,w2,w5,w11,w180,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 360 [8907044675276991355,3173642647821289392,13479485617425790650,1494648680412918203,16267002682081129904,16086873790483197952,11812957870025084033,15856049376159257056,8679941576124558604,6376631246694740197,6655209677577577861,863777845747080347,15929247398854652255,6633229963459104989,13897928567267843932,14336679796440565189,136530610039611743,13776084092612107728,8897719213289105329,6599384575715802043,12971967868831264912,409927674715442693,340916705813381211,3314861257911295758,13889598230536241348,12736426088360578048,2161939890857591015,13308339982374585775,17978929106444730256,9287975008803474496,8583455727778271111,11004845560015031312,10056793421919066251,6365838901145143481,14718037989046150392,2185388761813877736,4505174701484443016,983548300288]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w177,w83,w1,w2,w5,w11,w44],[w190,w24,w2,w5,w11,w44,w110],[w190,w2,w5,w11,w44,w110],[w1,w24,w2,w184,w11,w44,w110],[w108,w1,w24,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 435 [1968233425482895797,13309561419390144949,18146427392217888944,6129219596459243969,13478354199818014750,6393294625391451088,17333115511979335513,6409437074688838683,12173437948264501181,11017301076890029068,15042240111025610639,11754147232865927179,5547505428980666847,4374064748454605284,17430237107321228235,13327437584767766432,14919940333198037988,12889071960094346822,2181407010305559119,3919015424537085839,17756446343689419844,18271631054921900922,2161325260848893891,12468811452976321785,11664087868009209773,7646537817929686515,5314493481797263839,18058323976155082383,10349540894784003085,16114155284575936334,15321521505462974881,11312636881575776074,1029876049480703855,17642585410478404651,2376448208284566620,16077360355359896079,7832827638898773360,14115579896948999371,3362013285699292736,16870008810830971407,2577116782574640709,7543306055737161315,6567861513483426550,12856505332184392349,12860991268431836854,7075784193081784247,11332378134552228319,15697934844460390868,11333821707325099817,17617305770785891492,14041981651700177693,17652408649452811424,4882858786944744221,2738]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w108,w1,w24,w2,w11,w44,w110],[w108,w1,w2,w5,w11,w44,w110],[w108,w1,w2,w11,w44,w110],[w1,w346,w2,w5,w11,w44,w110],[w130,w1,w24,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 430 [17593836122410180509,16474381700468687904,3619834837419227633,1030112512037297654,16880820664041854109,4380714126857775569,9024732362628182987,15789040734081773796,16499814596373639396,13969942723994869409,3178971597098579552,2098006299549384605,5168474453683448274,16099033640645847838,2819582910375531457,8632540784105733071,8787102992582695386,11333829442592909778,12277079396887212574,18041695304607359218,1138514544762169952,17442202495943242829,17472873580062735648,15056695680311357984,13385224905897070836,11375241442057124538,1139679699784497694,16130800915650105165,2157454981448203969,15697926649990471453,6986312951600370857,18041695401670670922,17640868918707942496,15122944599126040528,2108195780362575350,12820091487859461812,4926398042447536302,16070041680905772618,4734439101123414481,4620207139560894119,15122891925366261217,13525501810828864538,12952981483189352119,7152960216565789638,11847550518392960054,11834453133123084140,14636124508327772228,3312982793042248420,8019402732037163548,4327470802062351867,54315763]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w130,w1,w2,w5,w11,w44,w110],[w1,w24,w2,w5,w11,w44,w110,w274],[w340,w1,w24,w2,w5,w11,w44,w110],[w1,w24,w5,w129,w44,w110],[w1,w24,w2,w88,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 413 [12789007642568806625,1279334616003164955,13164386412500446016,13434548926228270662,2167391316476994030,5371738867250684395,1449600640213492138,1446011796311642142,954996415500590612,4270452840908780603,17456204238666032563,4955171311797459741,16089719306205207326,5095742403619606481,8893217573377029682,13092883542082550635,7168441341261334117,7137751772713151331,2158415659559609358,5351318948341783433,1462278217135296132,1017238070176802676,5057793329549584964,18185332778050805595,6875806915329219539,17707132682681575100,2160618713418521541,2159123842053371130,17635284652630764318,16275845286716570909,12753085004271183538,1107355526813514767,17861803261170149052,13464372944107069360,13304160570825554640,2376446751817132752,3673489041805867167,4665952285417882415,2026885978840888332,17780738136523005710,15122822272959061873,2375290825032958236,3404191298648928783,1043681675323404787,1090138730077113967,14107683204403837986,53513208288950995]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w1,w24,w2,w174,w5,w11,w44,w110],[w270,w1,w24,w2,w5,w11,w44,w110],[w1,w24,w2,w5,w11,w180,w44,w110],[w1,w24,w2,w5,w11,w180,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 429 [11212307152806558131,10588590936925352883,8593117932570819387,3522311026506024275,8163701345039949298,2552316933629338035,8897782875047919299,3918746041804078132,6587274487321837791,1973060869038387803,8897779613148358728,16112588300344507492,1008166102831686080,16096358607808082460,2742160451208110528,13146371573141783007,3183466657246306529,2769063849370711771,15050856670602184438,17526614678638300771,12915176095161191324,1032137108979299253,17525605032782847779,1061496525222628893,1953209502685147411,11760835828781299571,3369224047696458603,3781677559182471715,3919044185432508340,12480328847942575043,10511310734869990252,12478749633615755003,15265750017450900179,14067956830992516810,17528278095906456518,873120343316427507,9365269776214639071,1401723341946876787,14624256387811355964,4336388316681452273,1096593383271964556,16086615835539534804,11736166482726564337,14615062821714512932,16086030065539949507,10352998318463594547,2768]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w177,w1,w24,w2,w5,w11,w44,w110],[w177,w1,w24,w2,w5,w11,w44],[w1,w2,w237,w5,w11,w44,w110],[w1,w2,w88,w5,w11,w129,w44,w110],[w1,w2,w174,w5,w11,w129,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 479 [13135622707277575606,12012993858538004916,3910356924776494630,827526179633279206,14294964899974720987,15122994506387348326,8510602314343583334,15814216032427121511,1070562097004731307,4353492521472940902,7810996989141374182,7257017968920062678,2159030404163417819,12468491349095573039,18074846063096154838,2264375868961509242,7830471699809024720,12496480536737011373,5833586327423892540,18065456916140340214,17761385468250758173,12955398034168750017,13591823078496384619,18167393680652680634,15835208592526258000,6498120578612542683,14691269395205832107,14295484899165656003,2237725798137322195,17426029981283917147,8904168125113114513,13102581850137747230,2021671052540342517,13683821200998628971,13527722297773240775,18166320778826267644,17428809559697767451,6754376422724783044,17925999833464601532,10786901429169065840,17347126420268382495,1943984326378654577,2158120812957659615,1475908858804641598,894926696261665276,8139991746768276732,2241753704670240605,10519223025462198727,13527431328504266975,1099712903951963521,9176977435798740471,17992302025301620177,13433012632770254349,17298061101544500278,9207406817512873216,10796813134085928629,6980329136371560697,14682644931040494017,13550798824972962587,118447479]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w270,w1,w2,w5,w11,w129,w44,w110],[w1,w2,w5,w11,w349,w44,w110],[w1,w2,w5,w11,w129,w180,w44,w110],[w1,w2,w5,w11,w129,w180,w44],[w177,w1,w2,w5,w11,w129,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 446 [6748282002385623852,13817523574191251679,10360561089601301377,17714306377575929615,11217919092992204055,17465204947363147967,16634993131411678733,2043813951397888240,13773711859796566239,13599847632188862912,1492012800746969949,8139648828059007943,2196355498272366187,17428682828992860385,13179420239534824729,1290204218907485883,1941578174483733518,1043633876931449116,1274924476271590331,15407305935594549531,14245660439899478005,16135334304116872626,12012743675683288801,10124365494786056029,14257206565556049935,15310934142165837275,18201519499225808373,17428752421661535095,10914686708974319293,17714760816618380059,17713835198993459568,8041475759712890653,6858592316311572721,11029193137787046813,9293397800179898639,1123614981036187532,10106350378200135876,9295414098353321999,16108404558313331084,2188002593070224881,10106345911595144239,10101184959869632761,1835498520577314711,17230196232521751481,7740459354606978319,8897783621717094650,12805623477667086772,17984515796701065654,17344786083396128624,7906367770891399125,10149947040226402783,6273328530050304015,10131065536406349583,1998389938836558073,10498375348427257740,6744684828921442167]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w177,w1,w2,w5,w11,w129,w44],[w1,w261,w2,w5,w11,w44,w110],[w1,w2,w350,w5,w11,w44,w110],[w1,w2,w5,w11,w44,w381],[w1,w2,w382,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 357 [9293194927616790777,13315113956246228876,16087689893282139025,17983147713142783729,17503756692437405589,15418367534118779349,9293397800187604889,14199741526426001292,2273280955706527992,10127638490985396636,17595379872553080463,5834818986308112157,1124018614883554575,13497562667399896853,68075999364651451,13775369858371470015,13763276213165428210,14033020497179704002,7758784807918382074,1100020062182337308,12686391404080775616,12686496943224634827,4625169016002035137,68944736041042164,17721910064332468447,16126351286987639808,5603846062914728194,3313483645898968284,15051344878508952624,4660111534202153745,13164833060695632812,18332747699133146811,12773335663198134528,12787708420568693531,77687398811676945,17717514157623100641,8880634939647803437,16127624194895114463,12022955669357453744,2184782060892068684,13238595945735331355,2191878746304017121,16623322093118718439,4950685816849411705,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w33,w1,w2,w88,w5,w11,w44,w110],[w33,w1,w2,w174,w5,w11,w44,w110],[w270,w33,w1,w2,w5,w11,w44,w110],[w33,w1,w2,w5,w11,w180,w44,w110],[w33,w1,w2,w5,w11,w180,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 468 [17523399557343392559,14389212769703525152,2241697719642412976,3423223603999502833,13386309738274164307,17356611250707046293,12896738899316585209,14064585467495642810,17632420369043243971,2251163968418377773,17374812854321689329,4754310402890575629,8877489436825137067,2033220730370741111,8163701287550923292,6601251881391022515,13433009732293292589,13237446939264159286,13556605346850784071,8722895719402101723,15817125340271328444,6601286924206191032,8882184399181487195,15833737294403974267,14825206135977384859,1575609250203152609,8636512223221599051,17225704460251222738,7907677576123756895,1004688739720682459,16075033427988820655,15037716909704073200,3708568458369502770,13481370982609912543,1953209502685147579,6601251879629170547,7725567734082801907,13559145654432217658,4890685424167825955,15842318551013902265,10365951484085615667,2159769800195240765,6003932668566237952,3977821142606167538,4680313333688229741,4376157106147391187,17983148600495509297,17982875371795767184,4124237963390302528,9365450996304523826,17306757087223821327,1124077985000012851,10602533194864665380,2178778996961494031,347851407865]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w177,w33,w1,w2,w5,w11,w44,w110],[w177,w33,w1,w2,w5,w11,w44],[w48,w2,w5,w37,w11,w44,w110],[w48,w2,w5,w11,w44,w110],[w1,w182,w2,w357,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 409 [15788296323907418907,11266699620442131227,13018706667169560250,4445355057481836477,13145427728117993179,16986928468362704221,12804223811376455088,1007322763921306045,15822306433731727327,12965219957664714715,17565793825752724202,10365951508714589249,15329604135128649149,15788332885085335030,12335037899875539787,16108491108033211355,1142578388242920210,15843397377409616789,6752491580654540047,15803400539670306731,4376333062268580801,13371466240042669327,17356750890462891933,16111998174921547677,13456114954566618608,2273280943651142333,4385339716608413948,17590967033806036876,14199738248531295466,2228037302541676771,13913836628102656992,4905228196487630356,4747108515863401183,1359876282197688334,16190969654527671879,1027117874178624321,3310495418835787953,10754031556069624705,16134990948895743979,14777118845233576787,4791549177053241108,1288227663453077727,16191632590866828364,4327381863834078225,16136729465315214532,13622819510701568034,786791439703977658,1783065631621431488,1084994298459646558,6510668058410815144,13836722801417054858,3310233553921425408,274]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w84,w1,w2,w37,w11,w44,w110],[w84,w1,w2,w5,w11,w44,w110],[w84,w1,w2,w11,w44,w110],[w1,w182,w2,w5,w11,w359,w44,w110],[w300,w1,w2,w5,w37,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 408 [4473202409123891168,17648215241121653068,4487576304005454093,1433433931438232811,4904670755403523166,17294141624856698433,2097833126188259597,12818546820937457888,899343010968486091,1946899843510897851,10058993688502815771,1058346737271763088,1207177221748920543,13838688771259024577,13889463627874693120,5260217851314487568,2183152973637533972,72361386759472145,298046340064997377,5261340199095427051,17387362618703941633,1485823851152106029,1484289348144851947,5494753565170471321,16138915316195979540,13094879615765051170,13740498657874272174,17341815083937873584,11888570388666509952,13526204941087121825,1918815741072286118,5409187553531882270,16936643930054586849,13526197525291253828,14175004767087736759,17648269939079990292,16952764155153829917,4630229480936367104,4702113996122395657,2853091444801857]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w300,w1,w2,w5,w11,w44,w110],[w177,w1,w182,w2,w5,w11,w110],[w177,w1,w182,w2,w5,w11],[w1,w327,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 366 [16451682398860595434,5360373867474587296,13437522704578558651,11651298940220521387,12683666598053521947,15918905397454315006,14177646906305741279,16880804512571370004,15855414248664246802,1496533250679341535,17371593505742504900,13992118567367979329,13164433715391226033,5425547921363087732,13495903460046996657,6776762118512184078,4463153065305694384,5412789577509429606,1495499305693470833,13928526761873722188,1492029909018285236,12786032852690083339,140225106036272637,798032072138420481,4470936701586628414,94312721752832863,7196495184837812959,2512917461212741106,9213157840009813785,13555795142119174159,16864449047667130877,15757284351746613712,13463435037996967674,12775669882790023655,8349570123594375399,13239377546454677425,1992739119079072934,16698154307222479290,16103480993530326691,5497787937110604450,1273695055978293169,429]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w1,w339,w2,w5,w11,w44,w110],[w383,w2,w5,w11,w44,w110],[w384,w1,w2,w11,w44,w110],[w361,w1,w2,w5,w11,w44,w110],[w385,w1,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 325 [7718514452880704752,18070905350003621918,1496533254059174980,2047936526950276203,11619422311567855211,1967071252062190348,54044288252713804,13898403171007220464,1496533253891364036,16840058649816600833,134898978775480181,2193617279343664631,16752952203758433768,11428744389942216023,5425452260574314983,1052573962870201969,1045089769058310941,7757092034535606300,1040801807389860276,8496519982075301498,11838455182059796919,6809978789818180794,9063337314998974583,11177105911018872654,13021794084813773597,13008678867272508598,13035417658415887537,16725977004653628283,4749061722994108851,5509905976929848460,5423475761824563431,537255360100518724]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w1,w386,w2,w5,w11,w44,w366],[w177,w1,w386,w2,w5,w11,w44],[w1,w364,w2,w5,w11,w44,w110],[w1,w2,w5,w11,w180,w44,w365]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 286 [1972184378799404007,4820915277698407214,16516738266778878695,12775387363639545265,5410281222437253857,13381287068627267915,16264382481134481633,12963345562797480786,5902443088713288560,8453792080706050878,8349408130094757150,2185573734977056370,5901036349806054619,15716734363082247038,2135959527747608481,16103533451547636202,12745135082686626305,6508199661048583393,13221292757726098399,8192518015654209207,12820127988311338523,16263031648492696545,3310956855181830065,16840055488721591155,800403899568299633,1096643224825171483,16479084671418379896,2186306197199578897,16102289408679589147,8349422009913014387,1979080760257339830,3290708306931995]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w1,w2,w5,w11,w387,w44,w110],[w1,w367,w2,w5,w11,w44,w110],[w1,w2,w5,w11,w388,w44,w110],[w368,w389,w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 320 [12744821792144354155,12762390665083359454,13179420831217554612,8553667985719129787,1975703009707634283,12962797950282818846,8868739616268491601,13480929210383250609,11880972024643722171,2207285811059760398,2161095447364453349,12889778083838870720,4994990186020528572,13455364423308438439,4748335858018529707,9104675475068045988,13025470310273855003,2169507063233626849,1002969993080147435,2098309214749649899,16506503738539330321,12799629375721737281,16262802531424357142,12962797950282949906,8175242491381175009,1951382745740757937,4475377066856001838,3312146239770926011,1968884137022331715,12891443394091529262,17637476144619269750,6190676959976731437,6796246620523447870,1356977]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w368,w1,w2,w5,w11,w180,w44],[w1,w370,w2,w5,w11,w44,w110],[w1,w360,w2,w5,w11,w44,w110],[w1,w360,w2,w5,w11,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 255 [16688962578663804443,17357353511055057328,13194273071882443584,4511218949580108001,11173001554349896677,8554438798479713566,8583387130365077355,12767280289204735605,11177105909546947764,12819412674397543694,9807856754037256681,7744814199749700475,4505261104257806570,8880659666815303291,17719164773053098014,15053758740295041837,12819389253939226289,10067429415257029558,8884270249160481806,13022082793198025547,9757926543718841275,8155538527564720030,9017015096310189086,2205425170170112439,5410143796965323239,2194914070592614887,4463884725791917931,1959]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w177,w389,w1,w2,w5,w11,w44],[w348,w1,w2,w5,w11,w44,w110],[w177,w1,w2,w88,w5,w11],[w1,w2,w5,w44,w283,w110],[w284,w1,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 330 [13055402380577436087,8770491378009850593,1043765147245223694,13527439379495456373,2205574411928959927,5434039482467333093,11665643872596386993,12371927536800242958,8910295217914104348,8799096590475315786,2208868977279179690,868088519323601547,16116707610912902161,868812968326768625,1496533233760780574,1207269010397249729,16190954329858949388,12823329286208843345,3665661867733380619,17938364798432568605,11736117758528839658,11177472977913254081,2193789244822251550,2193789242164580840,16653883842752917992,1052566548200164849,1045089769058310941,12086108497134077980,13506782072663579556,4505263994771269543,16888077384920030875,16906563513903685104,3665782824147788976,5409077721456721528,16101423505337708875,32306]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w284,w1,w5,w11,w44,w110],[w177,w1,w2,w5,w11,w180],[w1,w2,w5,w11,w180,w44,w313],[w1,w2,w5,w180,w44,w283],[w284,w1,w2,w5,w11,w180,w44],[w284,w1,w5,w11,w180,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 334 [16118157527457734299,8661230736022151234,1043066505772918798,8163701285515130344,826194983983984119,13055384527698795294,10371541385888029664,8638799031518379517,9039814336408613349,12819248516451133879,17536595496350561513,16153835177985962557,3312258926925445135,9288411578281064212,8434825724438898462,5425455568984173870,9292068977671135025,2267494205952571423,11221645476324749592,8207914341206583326,4680439438637314334,8601455168673674255,1490982013874659551,11212568457802324811,14897688238479016167,8467857517864763640,1996426919581677599,11202456250225125809,2242215776732426471,17928551799459012492,1454090392175051053,8583439853665980903,12767280289204932216,11232872420504704180,17889106359949060126,8161331190949712941,13218603340211205297,16683428586377121401,12758260425929727616,16097154228]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w1,w308,w2,w5,w11,w44,w110],[w177,w1,w2,w307,w5,w11,w44],[w177,w1,w308,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 319) (nx := stop_x_7) (decHints stop_P 228 [16509811244037951722,16263031177614514387,5892146535296251058,13521957446498362533,13527435710423346106,5435459807250987803,16480129106514169371,13610358224224182705,3322340279468536244,976451594710883147,16504300974904151371,16481156692379228371,18282380121091400113,16482650028668308352,17358203939342474834,13525643538371332944,17633815155521074356,1966695465563715133,13055402378966813486,12732209078495130337,5825635747636754644,5444090046133931326,5832412987327912734,13219389523703565899,6103709809858886580,5466045641095174942,16090092988201378527,31764595]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ ((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ stop_d_8_12)))) ++ (((stop_d_8_13 ++ (stop_d_8_14 ++ stop_d_8_15)) ++ ((stop_d_8_16 ++ stop_d_8_17) ++ (stop_d_8_18 ++ stop_d_8_19))) ++ ((stop_d_8_20 ++ (stop_d_8_21 ++ stop_d_8_22)) ++ ((stop_d_8_23 ++ stop_d_8_24) ++ (stop_d_8_25 ++ stop_d_8_26)))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 stop_l_8_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_13 (LevelN_append stop_l_8_14 stop_l_8_15)) (LevelN_append (LevelN_append stop_l_8_16 stop_l_8_17) (LevelN_append stop_l_8_18 stop_l_8_19))) (LevelN_append (LevelN_append stop_l_8_20 (LevelN_append stop_l_8_21 stop_l_8_22)) (LevelN_append (LevelN_append stop_l_8_23 stop_l_8_24) (LevelN_append stop_l_8_25 stop_l_8_26)))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 126 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w30,w2,w5,w11,w44,w110],[w1,w41,w2,w5,w11,w44,w110],[w83,w1,w2,w5,w11,w44,w110],[w1,w24,w2,w5,w11,w44,w110],[w1,w2,w5,w11,w129,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 431 [1017078997723509823,2158701793842594271,9608471520682520568,5906259676027104796,6162840786444680079,14150059461711094216,12733557540305171169,17657472813727515632,2518024766568926113,4475635433436193327,14317472940932063791,2159399585217187745,16793349270203916265,9413049999446227643,12012192878118116183,11503497329166955167,16531454886989768371,18343406559169726128,6354447500164720909,12814906775504975093,7744901694141763063,16695373541436383099,13221432674942958512,8897735705639368631,11821374777218542839,2032796657801698395,1005914879571163950,13141272937721519012,10374315791137580023,7934352005946417663,9185967355432390543,6869543009379542967,17425305595278390407,18022640995613744945,16281391863341738801,8877144836005896093,11327109222971416443,17586129510006903583,17421080166938054640,4676632244859592599,17723810485318113615,18048350446103117684,8893320133762247465,13433013617259165999,13237101710108421030,2376442715575690231,15543084430991095903,18320497357067365706,2192036503158238628,17706217887632253151,13610123725079563789,3412556377231897046,13610123659305678260,8921186190832690869,16623286215757490974,17951140277468524992,13237971700533501734,7762916743256074166,12805617988787923899,9166782577833168758,17148]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w33,w1,w2,w5,w11,w44,w110],[w1,w182,w2,w5,w11,w44,w110],[w220,w1,w2,w5,w11,w44,w110],[w1,w386,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 360 [13024264013928533627,2052264903719385015,12747351775218098043,13238185956097111995,17832982507473465783,5905555734140714269,13024264213553553243,5473479656102162919,13237973126206504795,7757092379729979063,17757445370582382266,11462218637498392337,17503156522547089913,2235183372302499827,17343557674898350260,16190951593496018205,2164857835967173364,2025680782327680699,10321720324988535242,2159399586055671724,1705657801250037614,7757084906476386843,12964656864102232543,10660154587098016678,1496534036870523824,9168971589247639227,2092798398007339519,8893337588907838219,17848266364505536879,13221367268547214877,4552588882028769719,16190981279669805240,16983610415021847281,2196353605639621649,13509597205102665403,8201309178054998830,11177227159762220829,6817192361900862315,2025527406091541367,16679941521503908295,17850997547748695536,13433013611685537771,9620506202756246438,5425448762694010245,2153895627061105]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w1,w2,w5,w11,w44,w110,w365],[w368,w1,w2,w5,w11,w44,w110],[w389,w1,w2,w5,w11,w44,w110],[w1,w2,w88,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 333 [16086384970385448811,11190490148669863937,134856688971258877,7734564920753246648,12805822223105515422,1977328405898931825,2158563155581714869,12750217712744128400,12889780360411050209,12794475238019747703,12813833561041910705,16262752998037500369,8867054754027647424,13524557852556856859,2160054482165152689,4492827719996500912,5520199411062997471,17356715603659586971,12014033314178839888,12805834579837697899,14227119400541449073,17802196565356395508,8201590444189612027,4103033707524896541,16653035469314048231,18082479684208802737,9608572645690294045,9608463279595841464,18154545649024048763,8896894553970304951,825723536431834910,2020739768921038158,12820536342872179807,2157442684051984864,18122224255646478839,13282665525417205606,8869752332525441259,6308331191685734156,14117573040195876123,13282665525298905825,50324263915]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w1,w2,w174,w5,w11,w44,w110],[w270,w1,w2,w5,w11,w44,w110],[w1,w2,w5,w11,w180,w44,w110],[w1,w2,w5,w11,w180,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 298 [2025904539083153051,8496518854907731099,17429431340217132887,5411587185955729285,16653310595438178635,8914799658171004848,1492012110861623749,1953733324443645303,9286904777432111901,9286905876943324956,16269284144313994779,14536142813913681392,13898016150979720161,18274284144476158394,2158035422467438491,12474401007216914235,14443292182362053964,3322614308715885025,1978432488963498439,9430738890933110542,2214395587935964683,4595077068598304267,17428779585121361407,8208856490887049087,8468323600442773262,1040872137688554510,3312390892273170552,16653954592109623040,13508422966186024432,16193743259652582327,9813095904222900722,17527962446287543800,2878929218815118621,5731289980471047119,3471702599138838408,8503604581890425311,50236174011]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w177,w1,w2,w5,w11,w44,w110],[w177,w1,w2,w5,w11,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 134 [1948663483136282123,13898595048621828878,1980191971656974769,801283923744317198,12820535084497024302,17829529860362360288,13434081470813551562,13095093726053626337,2160519946976981483,2169361859069524878,3367325792814717175,1966649941339872779,10389225716697485749,838218052703244219,17678685855671892830,13527388656208797610,8499886917321211551,16986925984760003509,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 (LevelN_append stop_l_9_3 stop_l_9_4)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 19 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w1,w2,w5,w11,w44,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 19) (nx := stop_x_9) (decHints stop_P 47 [2076720049564888605,9162007396937334556,2266419194020705780,14213110160386118389,17423915808798230001,4603237077740362993,17364225964945404657,803594391483]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17352405099256684672
def wit : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 21) (p2 := 23) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130304__k13

theorem PEqualNP.Outside.V_meta_130304__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17352405099256684672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17352405099256684672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130304__k13.upper, PEqualNP.Outside.V_meta_130304__k13.lower⟩
