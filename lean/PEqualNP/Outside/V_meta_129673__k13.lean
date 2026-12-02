import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129673__k13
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
def memQ (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ ih => bif Nat.beq x z then true else ih) l
theorem memQ_eq (z : Nat) (l : List Nat) : memQ z l = mem1 z l := by
  induction l with
  | nil => rfl
  | cons x l ih => change (bif Nat.beq x z then true else memQ z l) = (Nat.beq x z || mem1 z l); rw [ih]; cases Nat.beq x z <;> rfl
def avQ (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec false (fun x _ ih => bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else ih) P
theorem avQ_eq (d : Nat) (P : List Nat) (m : Nat) : avQ d P m = avD true d P m := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    change (bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else avQ d P m) = ((Nat.beq x m || (true && Nat.beq x (Nat.xor d m))) || avD true d P m)
    rw [ih]; cases Nat.beq x m <;> cases Nat.beq x (Nat.xor d m) <;> rfl
def csQ (m d : Nat) : Bool := bif Nat.beq m 0 then true else Nat.beq m d
theorem csQ_eq (m d : Nat) : csQ m d = (Nat.beq m 0 || Nat.beq m d) := by unfold csQ; cases Nat.beq m 0 <;> rfl
def cutRestQ (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc)
    (fun v _ ih acc => bif csQ (Nat.land v d) d then ih (Nat.add acc 1) else bif avQ d P (Nat.land v d) then ih acc else none) l
theorem cutRestQ_eq (d : Nat) (P l : List Nat) : ∀ acc, cutRestQ d P l acc = cutRest true d P l acc := by
  induction l with
  | nil => exact fun _ => rfl
  | cons v l ih =>
    intro acc
    change (bif csQ (Nat.land v d) d then cutRestQ d P l (Nat.add acc 1) else bif avQ d P (Nat.land v d) then cutRestQ d P l acc else none) = _
    rw [ih, ih, csQ_eq, avQ_eq]; conv => rhs; unfold cutRest
    dsimp only
    cases h1 : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases h2 : avD true d P (Nat.land v d) <;> simp
def cutBodyQ (d L p : Nat) (P : List Nat) (k a b z : Nat) (ka kb : Bool) (s0 : Nat) : Bool :=
  bif (bif ka then (bif csQ (Nat.land a d) d then false else !(avQ d P (Nat.land a d))) else false) then false else
  bif (bif kb then (bif csQ (Nat.land b d) d then false else !(avQ d P (Nat.land b d))) else false) then false else
  bif (bif csQ (Nat.land z d) d then true else avQ d P (Nat.land z d)) then
    Nat.blt (Nat.add k p) (Nat.add L (Nat.add s0 (Nat.add (bif csQ (Nat.land z d) d then 1 else 0) (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
  else bif (bif csQ (Nat.land a d) d then true else avQ d P (Nat.land a d)) then
    bif (bif csQ (Nat.land b d) d then true else avQ d P (Nat.land b d)) then
      Nat.blt (Nat.add (Nat.add k p) 1) (Nat.add L (Nat.add s0 (Nat.add 0 (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
    else false
  else false
def cutEvalQ (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  Option.rec false (fun s0 => cutBodyQ c.1 c.2.1 c.2.2.1 c.2.2.2 k a b z ka kb s0) (cutRestQ c.1 c.2.2.2 rest 0)
theorem cutEvalQ_eq (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) :
    cutEvalQ k rest a b z ka kb c = cutEval true k rest a b z ka kb c := by
  unfold cutEvalQ cutEval; rw [cutRestQ_eq]
  cases cutRest true c.1 c.2.2.2 rest 0 with
  | none => rfl
  | some s0 =>
    change cutBodyQ _ _ _ _ _ _ _ _ _ _ _ = _
    unfold cutBodyQ
    simp only [csQ_eq, avQ_eq]
    cases ka <;> cases kb <;> cases (Nat.beq (Nat.land a c.1) 0 || Nat.beq (Nat.land a c.1) c.1) <;> cases (Nat.beq (Nat.land b c.1) 0 || Nat.beq (Nat.land b c.1) c.1) <;>
      cases (Nat.beq (Nat.land z c.1) 0 || Nat.beq (Nat.land z c.1) c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land a c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land b c.1) <;>
      cases avD true c.1 c.2.2.2 (Nat.land z c.1) <;> rfl
def nthQ (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ ih n => bif Nat.beq n 0 then some x else ih (Nat.sub n 1)) l
theorem nthQ_eq (l : List α) : ∀ n, nthQ l n = nth l n := by
  induction l with
  | nil => exact fun n => by cases n <;> rfl
  | cons x l ih =>
    intro n
    change (bif Nat.beq n 0 then some x else nthQ l (Nat.sub n 1)) = _
    cases n with
    | zero => rfl
    | succ n => rw [ih]; rfl
def get16Q (cs : List (List α)) (i : Nat) : Option α := Option.rec none (fun blk => nthQ blk (Nat.mod i 16)) (nthQ cs (Nat.div i 16))
theorem get16Q_eq (cs : List (List α)) (i : Nat) : get16Q cs i = get16 cs i := by
  unfold get16Q get16; rw [nthQ_eq]
  cases nth cs (Nat.div i 16) with
  | none => rfl
  | some b => exact nthQ_eq b _
def hintQ (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16Q cuts i)
  else hintOK true k n0 n1 nl cuts kwms perms nx rest a b z ka kb i
theorem hintQ_eq (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintQ k n0 n1 nl cuts kwms perms nx rest a b z ka kb i = hintOK true k n0 n1 nl cuts kwms perms nx rest a b z ka kb i := by
  unfold hintQ
  cases h : Nat.blt i n0
  · rfl
  · unfold hintOK; rw [h, get16Q_eq]
    change (Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16 cuts i) : Bool) = (match get16 cuts i with | some c => cutEval true k rest a b z ka kb c | none => false)
    cases get16 cuts i with
    | none => rfl
    | some c => exact cutEvalQ_eq ..
def appQ (l m : List Nat) : List Nat := List.rec m (fun x _ ih => x :: ih) l
theorem appQ_eq (l m : List Nat) : appQ l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons x l ih => change x :: appQ l m = x :: (l ++ m); rw [ih]
def bindQ (o : Option (List Nat)) (f : List Nat → Option (List Nat)) : Option (List Nat) := Option.rec none f o
def chkBrQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  bif (bif Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) then true else !(Nat.beq m allM)) then some hs
  else List.rec none (fun p hs' _ => bif hintQ k n0 n1 nl cuts kwms perms nx (appQ prefWs bsWs) a b z ka kb p then some (p :: hs') else
    List.rec none (fun h hs2 _ => bif hintQ k n0 n1 nl cuts kwms perms nx (appQ prefWs bsWs) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none) hs') hs
theorem chkBrQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) :
    chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z ka kb m hs = chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z ka kb m hs := by
  unfold chkBrQ chkBr
  simp only [hintQ_eq, appQ_eq]
  cases Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb)))
  · cases Nat.beq m allM
    · rfl
    · cases hs with
      | nil => rfl
      | cons p hs' =>
        change (bif hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p then some (p :: hs') else _) = (if hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p = true then _ else _)
        cases hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p
        · cases hs' with
          | nil => rfl
          | cons h hs2 =>
            change (bif hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then _ else none) = (if hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h = true then _ else none)
            cases hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h <;> rfl
        · rfl
  · rfl
def chkOpQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bindQ (chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor (Nat.lor kRest kz) (Nat.lor kaM kbM)) hs) fun hs1 =>
  bindQ (chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1) fun hs2 =>
  bindQ (chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2) fun hs3 =>
  chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false (Nat.lor kRest kz) hs3
theorem chkOpQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) :
    chkOpQ allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs = chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs := by
  unfold chkOpQ chkOpKill
  simp only [chkBrQ_eq]
  cases chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor (Nat.lor kRest kz) (Nat.lor kaM kbM)) hs with
  | none => rfl
  | some hs1 =>
    change bindQ (chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1) _ = _
    dsimp only
    cases chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1 with
    | none => rfl
    | some hs2 =>
      change bindQ (chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2) _ = _
      dsimp only
      cases chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2 with
      | none => rfl
      | some hs3 => rfl
def skipQ (z : Nat) (s : List Nat) : Bool := bif Nat.beq z 0 then true else bif Nat.beq z full then true else memQ z s
theorem skipQ_eq (z : Nat) (s : List Nat) : skipQ z s = (Nat.beq z 0 || Nat.beq z full || mem1 z s) := by
  unfold skipQ; rw [memQ_eq]; cases Nat.beq z 0 <;> cases Nat.beq z full <;> rfl
def zQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif skipQ z s then some hs else chkOpQ allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs
theorem zQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) :
    zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b z kaM kbM kRest kz prefWs bsWs hs =
    (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs) := by
  unfold zQ; rw [skipQ_eq, chkOpQ_eq]
  cases (Nat.beq z 0 || Nat.beq z full || mem1 z s) <;> rfl
def pairQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bindQ (zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) fun hs1 =>
  bindQ (zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) fun hs2 =>
  bindQ (zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) fun hs3 =>
  zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
theorem pairQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) :
    pairQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs := by
  unfold pairQ pairKill
  simp only [zQ_eq, Bool.cond_true]
  cases (if (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = true then some hs else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
  | none => rfl
  | some hs1 =>
    dsimp only [bindQ]
    cases (if (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = true then some hs1 else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => rfl
    | some hs2 =>
      dsimp only
      cases (if (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = true then some hs2 else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
      | none => rfl
      | some hs3 => rfl
def goBQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x _ ih prefWs bsW sfs prefK hs => List.rec (some hs) (fun _ bsWs _ => List.rec (some hs) (fun _ sf' _ =>
      bindQ (pairQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM x.1 x.2.1 x.2.2.1 x.2.2.2 (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) prefWs bsWs hs)
        fun hs' => ih (x.1 :: prefWs) bsWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) bsW) bs
theorem goBQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : ∀ (prefWs bsW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs prefWs bsW sfs prefK hs = goBK true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs bs bsW sfs prefK hs := by
  induction bs with
  | nil => intro _ _ _ _ _; unfold goBK; rfl
  | cons x bs ih =>
    intro prefWs bsW sfs prefK hs
    obtain ⟨b, ub, vb, kbM⟩ := x
    cases bsW with
    | nil => unfold goBK; rfl
    | cons w bsWs =>
      cases sfs with
      | nil => unfold goBK; rfl
      | cons sf sf' =>
        change bindQ (pairQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) prefWs bsWs hs)
          (fun hs' => goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs (b :: prefWs) bsWs sf' (Nat.lor prefK kbM) hs') = _
        have key : ∀ kR, bindQ (pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs)
            (fun hs' => goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs (b :: prefWs) bsWs sf' (Nat.lor prefK kbM) hs') =
            (match pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs with
              | none => none
              | some hs' => goBK true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sf' (Nat.lor prefK kbM) hs') := by
          intro kR
          cases pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs with
          | none => rfl
          | some hs' => exact ih ..
        rw [pairQ_eq, key]
        conv => rhs; unfold goBK
        cases sf' <;> rfl
def goAQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x xs ih prefWs asW sfs prefK hs => List.rec (some hs) (fun _ asWs _ => List.rec (some hs) (fun _ sf' _ =>
      bindQ (goBQ allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 xs prefWs asWs sf' prefK hs)
        fun hs' => ih (x.1 :: prefWs) asWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) asW) as_
theorem goAQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : ∀ (prefWs asW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goAQ allM k rlen n0 n1 nl cuts kwms perms nx s as_ prefWs asW sfs prefK hs = goAK true allM k rlen n0 n1 nl cuts kwms perms nx s prefWs as_ asW sfs prefK hs := by
  induction as_ with
  | nil => intro _ _ _ _ _; unfold goAK; rfl
  | cons x xs ih =>
    intro prefWs asW sfs prefK hs
    obtain ⟨a, ua, va, kaM⟩ := x
    cases asW with
    | nil => unfold goAK; rfl
    | cons w asWs =>
      cases sfs with
      | nil => unfold goAK; rfl
      | cons sf sf' =>
        change bindQ (goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM xs prefWs asWs sf' prefK hs)
          (fun hs' => goAQ allM k rlen n0 n1 nl cuts kwms perms nx s xs (a :: prefWs) asWs sf' (Nat.lor prefK kaM) hs') = _
        rw [goBQ_eq]; unfold goAK
        cases goBK true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs xs asWs sf' prefK hs with
        | none => rfl
        | some hs' => exact ih ..
def stQ (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else goAQ allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s (s.map (mkWI true blkM pow2N repM allM PM QM)) [] s (suffOr (s.map (mkWI true blkM pow2N repM allM PM QM))) 0 hs
theorem stQ_eq (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) :
    stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs = stOK true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs := by
  unfold stQ stOK; rw [goAQ_eq]
  cases !(asc s && !(mem1 T s)) <;> rfl
def loopQ (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true)
    (fun s _ ih hs => Option.rec false ih (stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs)) ss
theorem loopQ_eq (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : ∀ hs : List Nat,
    loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs = levelLoop true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs := by
  induction ss with
  | nil => intro _; unfold levelLoop; rfl
  | cons s ss ih =>
    intro hs
    change (Option.rec false (fun hs' => loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs') (stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs) : Bool) = _
    rw [stQ_eq]; unfold levelLoop
    cases stOK true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => rfl
    | some hs' => exact ih hs'
theorem stepQ {R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN true T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN true T (k + 1) Wpart := levelStep_fast hs hC hI hnl hnx (loopQ_eq .. ▸ h)
def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [8451]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := stepQ (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 7378697629483820646
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s1_P_2 : List (List Nat) := []
def s1_d_2 : List (List Nat) := decS s1_W 1 [258]
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := stepQ (nl := 0) (nx := []) (decH s1_P_2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)
def s2_T : Nat := 1943332892117048056
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
theorem s2_s_1 : SliceProp true s2_R s2_T (8738,3,[2,3],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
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
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [131088]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,5,6,7,9,11,12],[1,2,8,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32,64,128,512,2048,4096]
def s2_QM : List Nat := [2,4,256,1024,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 127 7 7 128 4432676798593 562949953421311 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xf000f000f000f000,0xeecceecceecceecc,0xaa00aa00aa00aa00,0xecececececececec,0xcfcccfcccfcccfcc,0xa0a0a0a0a0a0a0a0,0xf000f000f000f00,0x50f050f050f050f0,0xfaf0faf0faf0faf0,0xa000a000a000a000,0x5f005f005f005f00],[0xa000a000a000a00,0xf500f500f500f500,0xaaa0aaa0aaa0aaa,0xa0aaa0aaa0aaa0aa,0xfcfcfcfcfcfcfcfc,0x3030303030303030]]
def s2_P_3 : List (List Nat) := []
def s2_d_3 : List (List Nat) := decS s2_W 6 [0x1339441064410844,0x5092449532405624,0]
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := stepQ (nl := 0) (nx := []) (decH s2_P_3 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 6 = s2_d_3.length := by decide +kernel
def s2_P_4 : List (List Nat) := [[1,0,3,8,2,4,5,6,7]]
def s2_d_4 : List (List Nat) := decS s2_W 18 [0x2410821951031945,0x326951032595108,0x5189032510327951,0x1062410627510374,0x7510323951490325,0x3229510329950532,0x922951032a9505,16814657]
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := stepQ (nl := 6) (nx := s2_x_3) (decH s2_P_4 25 [0x1807516504042221,859314016]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 18 = s2_d_4.length := by decide +kernel
def s2_P_5 : List (List Nat) := [[1,0,3,17,6,8,2,10,15]]
def s2_d_5 : List (List Nat) := decS s2_W 7 [0x2751032451032195,0x32c951b90325103,4558752661713489]
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := stepQ (nl := 18) (nx := s2_x_4) (decH s2_P_5 52 [0x700f04500f400f12,0xf0721900f05221,0x1e00f5d00f4c00fb,0xf140606106108107,0x10f210f153308010,859901699]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
theorem s2_n_5 : 7 = s2_d_5.length := by decide +kernel
def s2_P_6 : List (List Nat) := [[0,1,3,4,5,6,7,8,9]]
def s2_d_6 : List (List Nat) := decS s2_W 1 [66340]
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := stepQ (nl := 7) (nx := s2_x_5) (decH s2_P_6 11 [9283118908192]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)
def s3_T : Nat := 10272304543006887566
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,7],[0,5,6])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,128]
def s3_QM : List Nat := [1,32,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_3 : List (List Nat) := []
def s3_d_3 : List (List Nat) := decS s3_W 1 [8451]
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := stepQ (nl := 0) (nx := []) (decH s3_P_3 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)
def s4_T : Nat := 2893606913523066920
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : SliceProp true s4_R s4_T (170,3,[1,2],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(170,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5],[1,2,4,7])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32]
def s4_QM : List Nat := [2,4,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P_3 : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := decS s4_W 1 [8451]
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := stepQ (nl := 0) (nx := []) (decH s4_P_3 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)
def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (85,3,[1,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(85,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 3 5 2 4 341 1023 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_3 : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := decS s5_W 1 [8451]
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := stepQ (nl := 0) (nx := []) (decH s5_P_3 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)
def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,5,7],[1,4,6])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,32,128]
def s6_QM : List Nat := [2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_2 : List (List Nat) := []
def s6_d_2 : List (List Nat) := decS s6_W 1 [8451]
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := stepQ (nl := 0) (nx := []) (decH s6_P_2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)
def s7_T : Nat := 769001370403211948
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s7_B s3_B s3_L (by decide +kernel)
theorem s7_s_1 : SliceProp true s7_R s7_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
theorem s7_s_2 : SliceProp true s7_R s7_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
theorem s7_s_3 : SliceProp true s7_R s7_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
theorem s7_s_4 : SliceProp true s7_R s7_T (255,3,[0,1,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(52428,4,[2,3,0],true),(13107,4,[0,2,3],false),(43690,4,[1,2,3],false),(3855,3,[0,1,3],false),(255,3,[0,1,2],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 5 [0x40030010000020]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7,9,11],[0,1,6,8,10,15])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128,512,2048]
def s7_QM : List Nat := [1,2,64,256,1024,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 5 5 63 6 6 64 1090785345 68719476735 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xaaa0aaa0aaa0aaa0,0xfff0fff0fff0fff0]]
def s7_P_3 : List (List Nat) := []
def s7_d_3 : List (List Nat) := decS s7_W 1 [135236]
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := stepQ (nl := 0) (nx := []) (decH s7_P_3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := by decide +kernel
def s7_P_4 : List (List Nat) := [[5,0,1,2,3]]
def s7_d_4 : List (List Nat) := decS s7_W 1 [5378101]
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := stepQ (nl := 1) (nx := s7_x_3) (decH s7_P_4 5 [274960]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 1 = s7_d_4.length := by decide +kernel
def s7_P_5 : List (List Nat) := [[1,2,0,3,5,4]]
def s7_d_5 : List (List Nat) := decS s7_W 1 [135220]
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := stepQ (nl := 1) (nx := s7_x_4) (decH s7_P_5 8 [1412497666]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)
def s8_T : Nat := 624883983270545580
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s8_B s3_B s3_L (by decide +kernel)
theorem s8_s_1 : SliceProp true s8_R s8_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
theorem s8_s_2 : SliceProp true s8_R s8_T (255,3,[0,1,2],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(52428,4,[2,3,0],true),(43690,3,[1,2,3],false),(255,3,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268566528]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,11],[0,1,4,6,9,10,13,15])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,2048]
def s8_QM : List Nat := [1,2,16,64,512,1024,8192,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 255 4 8 256 16843009 4294967295 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c,0xff0aff0aff0aff0a,0xaaa0aaa0aaa0aaa0,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xfff0fff0fff0fff0,0xf000f000f000f0,0x4c4c4c4c4c4c4c4c,0xcc0ccc0ccc0ccc0c,0xaa00aa00aa00aa]]
def s8_P_2 : List (List Nat) := []
def s8_d_2 : List (List Nat) := decS s8_W 2 [373510211]
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := stepQ (nl := 0) (nx := []) (decH s8_P_2 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := by decide +kernel
def s8_P_3 : List (List Nat) := [[4,3]]
def s8_d_3 : List (List Nat) := decS s8_W 8 [0x5230410744120294,0x419409104410484,20036090738241]
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := stepQ (nl := 2) (nx := s8_x_2) (decH s8_P_3 3 [1]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 8 = s8_d_3.length := by decide +kernel
def s8_P_4 : List (List Nat) := [[0,4,6,7,8,3,5,1,9]]
def s8_d_4 : List (List Nat) := decS s8_W 6 [0x495123085123075,0x5091230512044123,1191961]
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := stepQ (nl := 8) (nx := s8_x_3) (decH s8_P_4 17 [0x200f843210276150,77598467]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 6 = s8_d_4.length := by decide +kernel
def s8_P_5 : List (List Nat) := [[0,2,1,3,4,5,6,7,8]]
def s8_d_5 : List (List Nat) := decS s8_W 1 [74500]
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := stepQ (nl := 6) (nx := s8_x_4) (decH s8_P_5 12 [0x872605124130]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)
def s9_T : Nat := 182583526561458880
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
theorem s9_s_1 : SliceProp true s9_R s9_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s9_B s7_B s7_L (by decide +kernel)
theorem s9_s_2 : SliceProp true s9_R s9_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s9_B s8_B s8_L (by decide +kernel)
theorem s9_s_3 : SliceProp true s9_R s9_T (3233857728,4,[3,4,0],true) := mkSlice (w := 6) s9_B s3_B s3_L (by decide +kernel)
theorem s9_s_4 : SliceProp true s9_R s9_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s9_B s0_B s0_L (by decide +kernel)
theorem s9_s_5 : SliceProp true s9_R s9_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
theorem s9_s_6 : SliceProp true s9_R s9_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
theorem s9_s_7 : SliceProp true s9_R s9_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s9_B s6_B s6_L (by decide +kernel)
theorem s9_s_8 : SliceProp true s9_R s9_T (168427520,3,[1,3],false) := mkSlice (w := 17) s9_B s1_B s1_L (by decide +kernel)
theorem s9_s_9 : SliceProp true s9_R s9_T (134744072,3,[3,4],false) := mkSlice (w := 3) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(2863311530,7,[1,2,3,4],false),(3435973836,6,[0,2,3,4],false),(4042322160,6,[0,1,3,4],false),(3233857728,4,[3,4,0],true),(2694881440,3,[1,3,4],false),(52428,3,[0,2,3],false),(13369548,3,[0,2,4],false),(61680,3,[0,1,3],false),(168427520,3,[1,3],false),(134744072,3,[3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_9
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 56 [0x30070060090080,0x1032310002001005,0x2001002021003211,0x400321210212120,9010635497209872,0x1204302022004213,35189204189698,0x30020220032112,0x2004302002002111,0x200213100402323,9010506681680416,0x2004113232004112,0x402320200422300,0x1130020040032122,0x2022204322002004,0x521300320300212,0x41232222032212,0x4322022003203232,0x202300412200220,9009476158169648,0x3002023003003202,0x2320321212220511,9045683504095521,0x5113233203005112,0x320300431202220,0x2032221222051130,356784415011]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[6,7,9,11,13,15,19,23,25],[0,1,2,3,4,5,8,10,12,14,16,17,18,20,21,22,24,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [64,128,512,2048,8192,32768,524288,8388608,33554432]
def s9_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 56 56 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s9_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xcc00cc00cc00cc,0xcccc0000cccc0000,0xaa00aa00aa00aa00,0xaa00aa00aa00aa,0xcc00cc00cc00cc00,0xffccff00ffccff00,0xff000000ff0000,0xfcfcf0f0fcfcf0f0,0xaaaa0000aaaa0000,0xff000000ff000000,0xaa88aa00aa88aa00],[0xffffff00ffffff00,0x8888888888888888,0xaaaa0000aaaa,0x3300ff003300ff00,0xff000000ff00,0xfcf0fcf0fcf0fcf0,0xaaaaaa00aaaaaa00,0xffccffccffccffcc,0x3030f0f03030f0f0,0xfcfc0000fcfc0000,0xf0fff0f0f0fff0f0,0xcccc00cccccc00cc,0xfff0fff0fff0fff0,0xcc000000cc0000,0xcc00cccccc00cccc,0xcccc0000cccc],[0x2222aaaa2222aaaa,0x88008800880088,0xccccc0c0ccccc0c0,0xcccccc00cccccc00,0xf0f00000f0f0,0x33ff000033ff0000,0xaaaaaa00aaaaaa,0x22aa22aa22aa22aa,0xc0c0c0c0c0c0c0c,0x30f030f030f030f0,0xaa00aaaaaa00aaaa,0xffff0000ffff00,0xf0f00000f0f00000,0xf000f000f000f00,0xff550000ff550000,0xf000f000f000f0],[0x44cc44cc44cc44cc,0xaa22aa22aa22aa22,0xcc44cc44cc44cc44,0x22aaaaaa22aaaaaa,0x8888000088880000,0xffcc0000ffcc0000,0xc0c0c0c0c0c0c0c0,876173328588,0xf000f0f0f000f0f0,0xaa88aa88aa88aa88,0x3300330033003300,0xa0a0a0a0a0a0a0a0,0xcccccc00cccccc,0xfffff0f0fffff0f0,0xffff00aaffff00aa,0xf00ff000f00ff00],[0xcc000000cc000000,0xf000f000f000f000,0x8800880088008800,0xffffcc00ffffcc00,0xaa000000aa0000,0xff00ffccff00ffcc,0xff330000ff330000,0xf0f00000f0f0000,0xfcfcfcfcfcfcfcfc,0xaaaaaa22aaaaaa22,0xcccc4444cccc4444,0xf0f000f0f0f000f0,0xfcfcfcf0fcfcfcf0,0xccff0000ccff00,0xff00ffaaff00ffaa,0xcc00c000cc00c0],[0xf0fcf0f0f0fcf0f0,0xff00f000ff00f0,0xccc0ccc0ccc0ccc0,0x3333000033330000,0xccff0000ccff0000,0xfffcff00fffcff00,0x55ff000055ff0000,0xff005500ff005500,0xff00fff0ff00fff0,0xfff0ff00fff0ff00,0x3030303030303030,0xffffaa00ffffaa00,0xf0c0f0c0f0c0f0c,0xf0ff0000f0ff0000,0xf8f8f0f0f8f8f0f0,0xff88ff00ff88ff00],[0xccccff00ccccff00,0x5555550055555500,0xf0f0fff0f0f0fff0,0xf0faf0f0f0faf0f0,0xffff00ccffff00cc,0xccc0ccc0ccc0ccc,0xcccc00c0cccc00c0,0x33cc33cc33cc33cc,0xffff00f0ffff00f0,0xcc00ff00cc00ff00,0x5544550055445500,0xfff00000fff00000,730144440490,0xaaaa00aaaaaa00aa,0xff770000ff770000,0xfcfc00f0fcfc00f0],[0x2222222222222222,0xf8f0f8f0f8f0f8f0,0xccffcc00ccffcc00,0xfc00fc00fc00fc00,0x2200aa002200aa00,0xc000c000c000c0,0xaaa8aa00aaa8aa00,0xfcf0f0f0fcf0f0f0,0x7700ff007700ff00,0xf030f0f0f030f0f0,0xaa22aaaaaa22aaaa,0xf5fff0f0f5fff0f0,9570879354831018,0xfc00f000fc00f000,0x8888880088888800,0xeeccaa00eeccaa00],[0xeecceecceecceecc,0xccccffccccccffcc,0xaaa0aaa0aaa0aaa0,0xa0a0a0a0a0a0a0a,0xff33ff00ff33ff00,0xfc00f000fc00f0,0xaa000000aa000000,0xc0ccc0ccc0ccc0cc,0xcf00cf00cf00cf00,0xff30ff30ff30ff30,0x300ff000300ff00,0xf00fff00f00fff0,0x88aa88aa88aa88aa,0x88aa00aa88aa00aa,0xc000c000c000c,0xa0aaa0aaa0aaa0aa],[0xffcc0000ffcc,0xaa880000aa880000,0x202aaaa0202aaaa,0xf0fffff0f0fffff0,0x5f005f005f005f00,0xf0faf0faf0faf0fa,0xfcccfcccfcccfccc,0xff00cc00ff00cc,0xdddd0000dddd0000,0x888800008888,0xcceecceecceeccee,0xdd005500dd005500,0x7070f0f07070f0f0,0x77ff000077ff0000,0xccee00aaccee00aa,0xf0c0f0c0f0c0f0c0],[0xffffccccffffcccc,0x88000000880000,0xffaaff00ffaaff00,0xfc00fc00fc00fc,0xff00ff00ff00ff0,0xffddff00ffddff00,0x55ffff0055ffff00,0xffaaaa00ffaaaa,0xaa000000aa00,0xff88ff88ff88ff88,0xfaf0faf0faf0faf0,0xffc0ffc0ffc0ffc0,0xffccff44ffccff44,0xf0fcf0fcf0fcf0fc,0xdd550000dd550000,0xcc444444cc444444],[0xc0c00000c0c0000,0xf0f0c0c0f0f0c0c0,0xaaaa2222aaaa2222,0xff003300ff003300,0xcc0000cccc0000cc,0xff00ff88ff00ff88,0xa8a80000a8a80000,0x33ff30f033ff30f0,0xff3300ccff3300cc,0x88aaaa0088aaaa,0xcc00c000cc00c000,0xcc00cc0ccc00cc0c,0x8800888888008888,0x8888aaaa8888aaaa,0xff22ffaaff22ffaa,0xf030f030f030f030],[0xfc30f030fc30f030,0x303030f0303030f0,0xaa00aa88aa00aa88,0xcc44cccccc44cccc,0x22aa000022aa0000,0xcccc8800cccc8800,0x8800cccc8800cccc,0xffdd0000ffdd0000,0xff0cff0cff0cff0c,0x33ccff0033ccff00,0x30f0f0f030f0f0f0,0x3333cccc3333cccc,0xff00f000ff00f000,0x44cc444444cc4444,0xdd00dd00dd00dd00,0x2200220022002200],[0x8800aaaa8800aaaa,0xfdfdf0f0fdfdf0f0,0xf8f8f8f0f8f8f8f0,0xff0000ccff0000cc,0xffff0088ffff0088,0x2200ff002200ff00,0x33bb000033bb0000,0x88cccc0088cccc,0xcccccc44cccccc44,0xcc88cc00cc88cc,0xf000f0c0f000f0c,0xffcc00ccffcc00cc,0xfff00000fff0,0xf0ff00f0f0ff00f0,0xccffccccccffcccc,0xeecc0000eecc0000],[9570295239278626,0xcc000000cc00,0xcc00cc88cc00cc88,0xcc004400cc0044,0xcc00eeaacc00eeaa,0x33ff330033ff3300,0xcc0ccc0ccc0ccc0c,0xc0c00000c0c00000,0xffccccccffcccccc,0xfff0f0f0fff0f0f0,0xffa0ffa0ffa0ffa0,0x30fc30f030fc30f0,0xcc0ccc00cc0ccc,0x7700770077007700,0x8888808088888080,0xcc440000cc440000],[0xaa88aaaaaa88aaaa,0xfc000000fc0000,9757796331596458,0x88888800888888,0xff22ff22ff22ff22,0x5f5f00005f5f0000,0xf050f0f0f050f0f0,0xa000f0f0a000f0f0,0x4444cccc4444cccc,0xa8a8a8a8a8a8a8a8,0xf050f050f050f050,0x3300bb003300bb00,0xfff00000fff0000,0xa000a000a000a,0xfcfc0000fcfc,0xf0f000c0f0f000c0],[0x2020f0f02020f0f0,0xccaaaa00ccaaaa,0xffff00c0ffff00c0,0xf300f300f300f300,0xfcf0cc00fcf0cc00,0xfcfff0f0fcfff0f0,0x7777000077770000,0x8888008888880088,0x222222aa222222aa,0xaaa0aa00aaa0aa00,0xaa00a000aa00a0,0xaaaaa0a0aaaaa0a0,0xcccc0088cccc0088,0xf0000000f0000,0xcccc0c0ccccc0c0c,0xff0f0000ff0f0000],[0xff000f00ff000f00,0xf0000000f0,0xfcfc3030fcfc3030,0x2288aa002288aa00,0xf03000f0f03000f0,0xf00000f0f00000f0,0xcc88cc00cc88cc00,0x2200aaaa2200aaaa,0xf0f2f0f2f0f2f0f2,0x3ff000003ff0000,0x3300ffcc3300ffcc,0xaaaaaaeeaaaaaaee,0x3000f0f03000f0f0,0xa8a8a0a0a8a8a0a0,0xfcccf000fcccf000,0xccfc00f0ccfc00f0],[0x70f070f070f070f0,0xaa00aa0aaa00aa0a,0xa000a000a000a00,0xcccceeeecccceeee,0xffff22aaffff22aa,0xa2a2a2a2a2a2a2a2,0xffff0f00ffff0f00,0xccc0cc00ccc0cc00,0xcc00ccc0cc00ccc0,0xff00cc00ff00cc00,0xfcfc00c0fcfc00c0,0xfcccf0c0fcccf0c0,0xf0f050f0f0f050f0,0x22aaaa2222aaaa22,0xcc00ee00cc00ee,0xe0c0e0c0e0c0e0c],[0xddff0000ddff0000,0xff5500aaff5500aa,0xfcf030f0fcf030f0,0xcc004400cc004400,0xffcc5544ffcc5544,0xfc00fcfcfc00fcfc,0xfcfc30f0fcfc30f0,0xaa880000aa88,0xf0fc0000f0fc0000,0xffc0ff00ffc0ff00,0x3f00ff003f00ff00,0xc0ccccc0c0ccccc,0xf0c0f000f0c0f000,0x3000f0003000f0,0xff77ff00ff77ff00,0xfcfcfff0fcfcfff0],[0xffff8800ffff8800,0xc8c0c8c0c8c0c8c0,0xcfc0cfc0cfc0cfc0,0xf0f000c0f0f000c,0xff00ccccff00cccc,0xa00aaaa0a00aaaa,0x22ff000022ff0000,0xaaaa8800aaaa8800,0x4c4c4c4c4c4c4c4c,0xffffa0a0ffffa0a0,0x3330fff03330fff0,0xffff00a0ffff00a0,0xccee0000ccee0000,0xfc30fc30fc30fc30,0x5500ff005500ff00,0x22aa00aa22aa00aa],[0x33000000330000,0x30ff30f030ff30f0,0xffff30f0ffff30f0,0xfcf00000fcf00000,0xc00cc000c00cc,0xc0ccc0c0c0ccc0c0,0xa000a000a000a0,0x50f050f050f050f0,0xf0f0c0c0f0f0c0c,0x3333303033333030,0xc000c000c000c00,0xf0f0f000f0f0f0,0xaa88aaccaa88aacc,0xeecc0000eecc,0xc0c0ccc0c0c0ccc,0xf0f8f0f0f0f8f0f0],[0x88aa000088aa0000,0x55ffaa0055ffaa00,0xaaaa0000aaaa00,0xffaa0000ffaa00,0xaaff0000aaff00,0x22aa222222aa2222,0xfcfe00aafcfe00aa,0x2222aa222222aa22,0xcc000c00cc000c,0xfc00fcf0fc00fcf0,0xa8aa00aaa8aa00aa,0xfff30000fff30000,0xf0fc00ccf0fc00cc,0x3300cc003300cc,0xcccc44cccccc44cc,0xccccccc0ccccccc0],[0xcfcc0f00cfcc0f00,0xcccc0000cccc00,0xff007700ff007700,0xaaa2aaa2aaa2aaa2,584115552392,0xaa22aa00aa22aa00,0xaa00eeccaa00eecc,0xccffcc00ccffcc,0xff33f030ff33f030,0xc00cccc0c00cccc,0xdddddd00dddddd00,0xcc80cc80cc80cc80,0xcccc8080cccc8080,0xececa0a0ececa0a0,0xaa002200aa0022,0xfaf0aa00faf0aa00],[0x44cc000044cc0000,0x2222000022220000,0xcc66cc66cc66cc66,0xc0c8c0c8c0c8c0c8,0xfc54fc54fc54fc54,0x33bb00aa33bb00aa,0x33ff00cc33ff00cc,0xa0aaaaa0a0aaaaa,0xa00aa000a00aa,0x55dd000055dd0000,0xcc00ee00cc00ee00,0x2aa02aa02aa02aa,38113539793578,0x2aaaaaa02aaaaaa,0xccc00000ccc0000,0xa8a0a8a0a8a0a8a0],[0xa0a0aaaaa0a0aaaa,0xfcf00000fcf0,0x33ffcc0033ffcc00,0xaa88aa00aa88aa,0x30f000f030f000f0,0x3333330033333300,0xfff000f0fff000f0,0xaaaaa000aaaaa,0xaaaaaaa0aaaaaaa,0xa0aaa0a0a0aaa0a0,0xa000a000a000a000,0xc000c000c000c000,0xfffff000fffff000,0xf0000000f0000000,0xfcfcc0c0fcfcc0c0,0xaaccaa00aaccaa00],[0xaa00aaccaa00aacc,0x22aa2aaa22aa2aaa,0x77ff770077ff7700,0x55cc550055cc5500,0x5544ff005544ff00,0xfefcaa00fefcaa00,563680097992874,0xcc440044cc440044,0xfc00f0f0fc00f0f0,0xfc30f0f0fc30f0f0,0xf0cff000f0cff00,0xfc30fcf0fc30fcf0,0xffa8ff00ffa8ff00,0x5554550055545500,0x22aaaa0022aaaa00,0x33cc000033cc0000],[0x88aa880088aa88,0x88aa880088aa8800,0x444444cc444444cc,0xe0c0e0c0e0c0e0c0,0xff880000ff880000,0xccc4ccc4ccc4ccc4,0x8880888088808880,0xccccc000ccccc,0xeecceeeeeecceeee,0x20f020f020f020f0,0xff00a000ff00a0,0xeca0eca0eca0eca0,0xa0ffa0a0a0ffa0a0,0xff5f0000ff5f0000,0xaaccee00aaccee,0xff55f050ff55f050],[0xaaf0fa00aaf0fa,0xaa000a00aa000a,0xfaf00000faf00000,0xa0aa0000a0aa0000,0xff22ff00ff22ff00,0xeeaacc00eeaacc00,0x4400cc004400cc,0xaa00faf0aa00faf0,0xaa0aaa0aaa0aaa0a,0x30ba30ba30ba30ba,0xf0f0fcf0f0f0fcf0,0xfcf0fff0fcf0fff0,0xf0fa00aaf0fa00aa,0xaa00aaa0aa00aaa0,0xccaaee00ccaaee,0xffffaa22ffffaa22],[0xfcfc5454fcfc5454,0x3300bbaa3300bbaa,0xfff05550fff05550,0xccc00000ccc00000,0xf0f3f0f0f0f3f0f0,0xfc0cfc0cfc0cfc0c,0x20aa20aa20aa20aa,0xcc00fcf0cc00fcf0,0xaaaa22aaaaaa22aa,0xcf0f0000cf0f0000,0x33ccffcc33ccffcc,0x33ffff0033ffff00,0xf0f030f0f0f030f0,0xfff00f00fff00f0,0xf0ff0f00f0ff0f0,0xccccc000ccccc000],[0xaaaa0088aaaa0088,0xff0cff00ff0cff00,0xf300ff00f300ff00,0x3333ff003333ff00,0xfffcfff0fffcfff0,0xf0c0f000f0c0f00,0xa0aa00aaa0aa00aa,0xaaa0aaa0aaa0aaa,0x8a8a8a8a8a8a8a8a,0x3f003f003f003f00,0xa800a800a800a8,0x8a008a008a008a,0xaa008800aa0088,0x8800aa008800aa,0xcfcf0000cfcf0000,0xff0fff00ff0fff00],[0x3300000033000000,0xf0000000f000000,0xf0000000f00000,0x55ccff0055ccff00,0x505050f0505050f0,0xffccff80ffccff80,0x22cc22cc22cc22cc,0xddffdd00ddffdd00,0xa00faf00a00faf0,0xf5fffff0f5fffff0,0xddffcc00ddffcc00,0x8888ff008888ff00,0xfcf000f0fcf000f0,0xaaccaa00aaccaa,0xfcfc5050fcfc5050,0xffcc5500ffcc5500],[0xff005544ff005544,0x33aaaa0033aaaa,0x3300ffc03300ffc0,0xf00ffc00f00ffc0,0x30c030c030c030c0,0x5577550055775500,0xf0fc00c0f0fc00c0,0xf0fc000cf0fc000c,0xf0fcfff0f0fcfff0,0xf3c0ff00f3c0ff00,0x2288aa882288aa88,0x88aa000088aa00,0xf0f0faf0f0f0faf0,0xaa8aaa0aaa8aaa0a,0x3030c0c03030c0c,0xcfcc0fc0cfcc0fc0],[0xff0000f0ff0000f0,0x88ff880088ff88,0x88008000880080,0x88ff000088ff0000,0xeac0eac0eac0eac0,0xff88ff80ff88ff80,0x88ff888888ff8888,0xfdf0fdf0fdf0fdf0,0xffffdd00ffffdd00,0x22ff222222ff2222,0x4c4c00004c4c0000,0x80cc80cc80cc80cc,0x5f00fff05f00fff0,0xfff5ff00fff5ff00,0x44cc40c044cc40c0,0x5f5500005f550000],[0xf5ff0000f5ff0000,0x8800aa008800aa00,0xdd00ff00dd00ff00,0xff44ffccff44ffcc,0xbb33aa00bb33aa00,0xffffcc44ffffcc44,0xcc440000cc44,0x3388338833883388,0xcc44c040cc44c040,0xf05af05af05af05a,0xccaacc00ccaacc00,0xcc00ccaacc00ccaa,0xaa80aa80aa80aa80,0xaa02aa02aa02aa02,0xffccffeeffccffee,0x3300332233003322],[0xf00afaa0f00afaa,0xc0cc0000c0cc0000,0xff00ffc0ff00ffc0,0xfcfc0c0cfcfc0c0c,0xfcfcfc00fcfcfc00,0xaa02aaaaaa02aaaa,0xff02ffaaff02ffaa,0x5d5d00005d5d0000,0xff0c0000ff0c0000,0xcff00000cff0000,0xfcf00000fcf0000,0xcf00fff0cf00fff0,0x30ff303030ff3030,0xcf00cfc0cf00cfc0,0xffffc000ffffc000,0xf3ff0000f3ff0000],[0xeeaaaaaaeeaaaaaa,0x2288228822882288,0xaa880088aa880088,0x330033cc330033cc,0xcc0c0000cc0c0000,0xff3f0000ff3f0000,0x4c444c444c444c44,0xf0fc0000f0fc,0xcccc0c00cccc0c00,0xffff000cffff000c,0xcccc000ccccc000c,0x333300cc333300cc,0xc0cc00ccc0cc00cc,0xf3f0fff0f3f0fff0,0xc0f000f0c0f000f0,0xaa22aa2aaa22aa2a],[0xcc0ccc00cc0ccc00,0x4c4c44444c4c4444,0x2222220022222200,0xf0c0c0c0f0c0c0c0,0xc000ccc0c000ccc,0xf000ff00f000ff0,0xccc000c0ccc000c0,0xccc0c000ccc0c0,0xcc00c0c0cc00c0c0,0xaa888888aa888888,0xf0c0c0c0f0c0c0c,0xaaa0a0a0aaa0a0a0,0xcceeeeeecceeeeee,9607678634631714,0xf0fa0000f0fa0000,0x88aaaaaa88aaaaaa],[0xccc0c0c0ccc0c0c0,0xaa0000aaaa0000aa,0x88aa888888aa8888,0x2200222222002222,0x7070707070707070,0x8800000088000000,0x8088808880888088,0xdd000000dd0000,0xffff2222ffff2222,0x4c004c004c004c,0x4ccc4ccc4ccc4ccc,0xffa00000ffa00000,0xa0ff0000a0ff0000,0xa0a00000a0a00000,0xffa0a0a0ffa0a0a0,0xaaaa8888aaaa8888],[0x55ff50f055ff50f0,0xaaaa0a0aaaaa0a0a,0xff55cc44ff55cc44,0x5050f0f05050f0f0,0x88cc00cc88cc00cc,0xaaa00000aaa00000,0xf0f05050f0f05050,0xc0c00000c0c0,0xfc000000fc000000,0xff00fffcff00fffc,0xff000300ff000300,0xf3f30000f3f30000,0xcf000000cf0000,0x30ff000030ff0000,0xffff3030ffff3030,0xffff3300ffff3300],[0xff30fff0ff30fff0,0xcf000f00cf000f00,0xaa22aa00aa22aa,0xf0f03030f0f03030,0xf000f0c0f000f0c0,0xccccccc0ccccccc,0xf0fff000f0fff000,0xf0f0f000f0f0f000,0xaa0aaa00aa0aaa,0xaaa0aa00aaa0aa,0xccc00cc0ccc00cc,0xc0c000c0c0c000c,0xfc0000c0fc0000c0,0xccaacc00ccaacc,0xeccce0c0eccce0c0,0xfc3000f0fc3000f0],[0x70f870f070f870f0,0x74fc70f074fc70f0,0xff770088ff770088,0xddff0000ddff00,0xf5fffaf0f5fffaf0,0xf0fffaf0f0fffaf0,0xaa44aaccaa44aacc,0xff7700aaff7700aa,0x33bbcc4433bbcc44,0x88ff000088ff00,0x33ccbb4433ccbb44,0x33cc336633cc3366,0xccaa0000ccaa00,0xfdf530f0fdf530f0,0xdd5522aadd5522aa,0x30f30f0030f30f0],[0x3388ff883388ff88,0x33c0ffc033c0ffc0,0x330cff0c330cff0c,0xf03000c0f03000c0,0xf03000c0f03000c,0xf00000c0f00000c,0x20fca0f020fca0f0,0xdd2255aadd2255aa,0xf0fc00f0f0fc00f0,0xdd445500dd445500,0x1144550011445500,0x2200eecc2200eecc,0x707070f0707070f0,0x4c4c4ccc4c4c4ccc,0xc8c8c8c0c8c8c8c0,0xf800f000f800f0],[0xfaf80000faf80000,0xfaf00000faf0,0xf070f0f0f070f0f0,0xf5f7f0f0f5f7f0f0,0xa080f0f0a080f0f0,0xff2200aaff2200aa,0xf3c0ff00f3c0ff0,0xff3000f0ff3000f0,0xaa2200aaaa2200aa,0xaa88aa22aa88aa22,0x3300ff003300ff0,0xcffc0ff0cffc0ff0,0xaa88aa80aa88aa80,0xfcf0c000fcf0c000,0xfcf0cc0cfcf0cc0c,0xcc666666cc666666],[0xf0fafaf0f0fafaf0,0xf0fcfcf0f0fcfcf0,0x66cc666666cc6666,0x77cc77cc77cc77cc,0x77ff70f077ff70f0,0x88ff880088ff8800,0xff880088ff880088,0xff77f070ff77f070,0xff77aa00ff77aa00,0x8888800088888,0x800888808008888,0x88088800880888,0x8800880888008808,0x22ee000022ee0000,0x22ee222222ee2222,0x222222ee222222ee],[0xfdfdfdf0fdfdfdf0,0xff4cff00ff4cff00,0x5ff05ff05ff05ff0,0x3320ffa03320ffa0,0xdfcc5f00dfcc5f00,0x5f50fff05f50fff0,0x33ff20a033ff20a0,0xcc008000cc0080,0xffa0a000ffa0a0,0xcc00cc4ccc00cc4c,0xec00a000ec00a0,0xa0ffa0f0a0ffa0f0,0x5f005f505f005f50,0xcc808080cc808080,0x80cc808080cc8080,0x66cc66cc66cc66cc],[0xddff8800ddff8800,0xf4fcf0f0f4fcf0f0,0x5af05af05af05af0,0xaf00af00af00af0,0xccff8800ccff8800,0xfcfcf8f0fcfcf8f0,0xccccaa00ccccaa00,0xee44eeccee44eecc,0xffccaa00ffccaa00,0x88008c0c88008c0c,0x8800800088008000,0xffdd0088ffdd0088,0xcceecc44cceecc44,0xcc22cc22cc22cc22,0xcceecc00cceecc00,9850670704426786],[0xfcf4f0f0fcf4f0f0,0x33bb30b033bb30b0,0xccffcc44ccffcc44,0xffcc0088ffcc0088,0x333300aa333300aa,0xff0000aaff0000aa,0x330033aa330033aa,0xffdd00ccffdd00cc,0xccaa00aaccaa00aa,0xffee00aaffee00aa,0x33aaffaa33aaffaa,0xcc44cc4ccc44cc4c,0x880c8c00880c8c,0xccee00eeccee00ee,0xfcf8fcf0fcf8fcf0,0xfcf0f4f0fcf0f4f0],[0xff440000ff44,0x3300bb883300bb88,0xccc04440ccc04440,0x3330bbb03330bbb0,0xcfcc4f44cfcc4f44,0xc0cc4044c0cc4044,0xfc00fca8fc00fca8,0xfc005400fc0054,0xf0c0f0e0f0c0f0e,0xfffcff54fffcff54,0xfc00feaafc00feaa,0x33ffaaaa33ffaaaa,0xcc00aaaacc00aaaa,0xc888c000c888c,0xc008c880c008c88,0xfaaaa000faaaa],[0xfc00fc00fc00fc0,0xf00cfc00f00cfc0,0xa8a8a800a8a8a8,0xa800a8a8a800a8a8,0xfc74fc74fc74fc74,0xfc3cfc3cfc3cfc3c,0x28a028a028a028a,0x3cf000003cf0000,0xfc30fcfcfc30fcfc,0xfcfcfc30fcfcfc30,0xa800aaaaa800aaaa,0xaaaaaa02aaaaaa02,0xa8aaaa00a8aaaa,0xfc545454fc545454,0x54fc545454fc5454,0xff5dff00ff5dff00],[0xfffcff30fffcff30,0x3330ff303330ff30,0xfdf5f0f0fdf5f0f0,0x22aa20a022aa20a0,0xdd55d050dd55d050,0x220022aa220022aa,0x3cf03cf03cf03cf0,0xf3ffc000f3ffc000,0x3030fcf03030fcf0,0x20a0a0a020a0a0a0,0xd0505050d0505050,0xccf000f0ccf000f0,0x30c030c030c030c,56951266358220,0x88008a0a88008a0a,0x22aa220022aa2200],[0x880088aa880088aa,0xfcfffcf0fcfffcf0,0x300030f0300030f0,0x33bb008833bb0088,0xf5fdf0f0f5fdf0f0,0x55dd50d055dd50d0,0xf03cf03cf03cf03c,0xfff300c0fff300c0,0xfcf00c00fcf00c0,0xf0fcf030f0fcf030,0xfcfcf030fcfcf030,0x33cc330033cc3300,0xf0ccf000f0ccf000,0x22aa008822aa0088,0x880a8a00880a8a,0x222200aa222200aa],[0xfdf0f5f0fdf0f5f0,0x2220aaa02220aaa0,0xddd05550ddd05550,0x2f22afaa2f22afaa,0x2022a0aa2022a0aa,0x3c3cf0f03c3cf0f0,0x3f0cff003f0cff00,0x30fcf0f030fcf0f0,0xc0cff000c0cff00,0x30fff0f030fff0f0,0xa080a000a080a000,0xfaf8faf0faf8faf0,0xa080a000a080a00,0x507050f0507050f0,0x5577000055770000,0xaaa8aaa0aaa8aaa0],[0xccff00ccccff00cc,0x3300cc003300cc00,0x222aaaaa222aaaaa,0x2a22aaaa2a22aaaa,0x8888aa008888aa00,0x303000f0303000f0,0xff0fff00ff0fff0,0xaa00aa00aa00aa0,0xa00aa00aa00aa00a,0xcc00cc00cc00cc0,0xc00cc00cc00cc00c,0xff000000ff00000,0xf00f0000f00f0000,0xc0ccc000c0ccc000,0xa00aaa00a00aaa0,0xc00ccc00c00ccc0],[0xccc0c000ccc0c,0xccc44444ccc44444,0xffccffc0ffccffc0,0xc4cc4444c4cc4444,0x77007f0077007f00,0xcc44c444cc44c444,0x44cc44c444cc44c4,0x22aa22a222aa22a2,0xff4cff44ff4cff44,0xcc80cc88cc80cc88,0xf0f2f2f2f0f2f2f2,0x33cccccc33cccccc,0xff0f0f00ff0f0f0,0xf0f00000f0f00,0xfff00000fff00,0xe0c0e0e0e0c0e0e],[0xcc33cccccc33cccc,0xf00ff0f0f00ff0f0,0xff80ff80ff80ff80,0x7f007f007f007f00,0xff70ff70ff70ff70,0x8f008f008f008f00,0xf0f8f0f8f0f8f0f8,0x8000800080008,0xff008800ff008800,0xff008800ff0088,0x8800ff008800ff00,0xff888888ff888888,0xff220000ff220000,0xffffff22ffffff22,0xdd000000dd000000,0xff002200ff002200],[0xff002200ff0022,0x22ee22ee22ee22ee,0xff222222ff222222,0x2222ff222222ff22,0x4c004c004c004c00,0x5f0000005f0000,0x5f0000005f000000,0xffa0ff00ffa0ff00,0x5f00ff005f00ff00,0xff00a000ff00a000,0xff00ffa0ff00ffa0,0xff005f00ff005f00,0xa0eca0eca0eca0ec,0x8cc08cc08cc08cc,0xff000a00ff000a00,0xff000a00ff000a],[0xa00ff000a00ff00,0x40c040c040c040c,75642964034764,0xbb330000bb330000,0xeccceccceccceccc,0x44cccccc44cccccc,0xcccceecccccceecc,0xa800a800a800a800,0x54fc54fc54fc54fc,0xba30ba30ba30ba30,0x8a008a008a008a00,0xaa008800aa008800,0x55ff44cc55ff44cc,0xaa002200aa002200,0xa00aa000a00aa00,0xaa00a000aa00a000],[0xaa000a00aa000a00,0xf0d0f0d0f0d0f0d0,0xffff0022ffff0022,0xfcf4fcf4fcf4fcf4,0xc040c040c040c04,0xfff50000fff50000,0xc0eac0eac0eac0ea,0x2a002a002a002a,0xbb003300bb003300,0xff50fff0ff50fff0,0xaf000f00af000f00,0xa0f000f0a0f000f0,0xaa220000aa220000,0xfcfcf4f4fcfcf4f4,0xc0c04040c0c0404,0xfff0ff50fff0ff50],[0xf00af000f00af00,0xfff0fffafff0fffa,0xf000f0a0f000f0a,0xfff0f5f0fff0f5f0,0xff00aaaaff00aaaa,0xffc00000ffc00000,0x80aa80aa80aa80aa,0xc0ff0000c0ff0000,0xff00c000ff00c000,0xff00c000ff00c0,0xff003f00ff003f00,0xcfcfc0c0cfcfc0c0,0xffc0c0c0ffc0c0c0,0xc0ffc0c0c0ffc0c0,0xfffffc00fffffc00,0xfc000000fc],[0xff030000ff030000,0xfcfcfc00fcfcfc,0xfcfc00fcfcfc00fc,0xffa2ffa2ffa2ffa2,0x5d005d005d005d00,0xff000c00ff000c00,0xff000c00ff000c,0xfff3ff00fff3ff00,0xc00ff000c00ff00,0xaa20aa20aa20aa20,0xff300000ff300000,0xcf000000cf000000,0xff003000ff003000,0xff003000ff0030,0xff303030ff303030,0xf2faf2faf2faf2fa],[0x20a020a020a020a,0x3fff00003fff0000,0xa2aaa2aaa2aaa2aa,0xffff0c00ffff0c00,0xc00cc000c00cc00,0xcc000c00cc000c00,0xcf0fcc00cf0fcc00,0xfaf2faf2faf2faf2,0xa0a8a0a8a0a8a0a8,0xfffff030fffff030,0xccf0fc00ccf0fc,0xc000cc00c000cc,0xf2f2fafaf2f2fafa,0x2020a0a02020a0a,0xa2a2aaaaa2a2aaaa,0xffcccc00ffcccc],[0xaa00aa22aa00aa22,0xfff0ff30fff0ff30,0xf00cf000f00cf00,0xfff0f3f0fff0f3f0,0xfff03330fff03330,0xf00cfcc0f00cfcc,0xcccc0ccccccc0ccc,0x444c444c444c444c,0x555f0000555f0000,0xaaaaaa0aaaaaaa0a,0xfff0f000fff0f0,0xff00f0f0ff00f0f0,0xccc0cc00ccc0cc,0xffa0ffaaffa0ffaa,0x5f0055005f005500,0xf0fafafaf0fafafa],[0xa0a0a000a0a0a,0xaa222222aa222222,0xc0c0c000c0c0c0,0xc0c0c000c0c0c,0xfcccccccfccccccc,0xa0aaaaaaa0aaaaaa,0xc0c0c000c0c0c00,0xfcfcf0fcfcfcf0fc,0xfaf0fafafaf0fafa,0xa000a0a0a000a0a,0xf0c0f0f0f0c0f0f0,0xc000c0c0c000c0c0,0xc000c0c0c000c0c,0xaaa0aaaaaaa0aaaa,0x8080808080808080,0xffff8888ffff8888],[0xd0d0d0d0d0d0d0d0,0xa0a00000a0a0,0xc4c4c4c4c4c4c4c4,0xff0aff0aff0aff0a,0xf500f500f500f500,0xffff0a0affff0a0a,0xf5f50000f5f50000,0x2a2a2a2a2a2a2a2a,0xffffc0c0ffffc0c0,0x3f3f00003f3f0000,0xffff0c0cffff0c0c,0xc0f0c0f0c0f0c0f0,0xc0c0f0f0c0c0f0f0,0xf0000000f000,0xc0c0ccccc0c0cccc,0xf000ff00f000ff00]]
def s9_P_2 : List (List Nat) := []
def s9_d_2 : List (List Nat) := decS s9_W 3 [0xa6960d377d69ba3,422842131]
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := stepQ (nl := 0) (nx := []) (decH s9_P_2 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 3 = s9_d_2.length := by decide +kernel
def s9_P_3 : List (List Nat) := [[57,56,58]]
def s9_d_3 : List (List Nat) := decS s9_W 64 [0x288d6954251d6954,0x44369aae45b39754,0x52d3975449f9b2d5,0xe0d369f942396954,0x43ddb694616c60d4,0xd5c2d4c0d1ed1542,0xb54c0d62d1540ad2,0x40ad2d5ba40ad2d6,0x2dbae540ad2d58cd,0x9ba4204d396940ad,0x2ad42c9695409cd6,0x74d4202ed6942369,0x542030d31e403969,0x54298d6954230d69,0x954191ed15424acd,0x6942e2d69546bd66,0xa41977d1ba4277d4,0x42396960d439695b,0xa1a960d4190a160d,0x77d6946114d60d40,0x969541962d154239,0x66954390a6954cb3,0x69544669440f420d,0xeb443d369ba43ed6,0x420540f694593969,0x43d9a6940396941e,0x55e69400a9a6942,0x693ad423969e4d42,0x39140a369c3d4239,0xd419640f31419a8d,0x5936987d4369f940,0x4b6d6945946951e4,0xb6d1459bcd369459,0xed4242aacd419bcd,838964]
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := stepQ (nl := 3) (nx := s9_x_2) (decH s9_P_3 7 [33554433]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 64 = s9_d_3.length := by decide +kernel
def s9_P_4 : List (List Nat) := [[0,62,4,1,64,60,13,56,58,88,90,91,63,2,68,70],[75,82,87,89,92,94,95,100,101]]
def s9_d_4_0 : List (List Nat) := decS s9_W 250 [0x1740f52c6d82d315,0xe3152031840f5203,0x5940f04315b8d061,0xd043d9552d04300d,0x7895524d94ad5552,0x2d5524698955251d,0x5261d425d3524bbb,0x51d3695261d47a5,0xf2d55261d51d1552,0xd5251d7bb55251d1,0x1f2d35d552036935,0x69bb5527bb35d552,0xc93152497d895524,0xd55794384d752c6d,0x55223d7895524753,0x5521a78955239789,0x270d789552465e89,0x78960d52475e8955,0x895ed52475ad5524,0x552c5d88d155241b,0xc8d7bd55288d1c8d,0xd369524f4d695521,0x695203697bd52088,0xd431a40f5c5d5943,0xc85e5cae594315c5,0xd55246ad755209a2,0x555b0a1d375247d8,0x55b023d37524a7d7,0x55b4675524097e8d,0x5b0393755b0463d3,0xb43780d55b049a75,0x23975855b01a3755,0x2456d755247b7d55,0x2d34975282d49755,0x95e5449745d55798,0xd524497dae543497,0x3daa49757934976e,0x71e55194384d7547,0x497547ed49755247,0xb54aa4977b54eae3,0x193917b5c0d0a417,0xba9f9523917ba952,0x81e503497fae5217,0x37d5d91e50b40f31,0x1aae50be317d5d54,0xe5194369d3d51943,0xbe31d5d5043d5d91,0x1a1e54c7d4975500,0x23d3181e50c40f3,0xd0db1e501a31a1e5,0x1e55437d5dbc5437,0x5d54497d7d55247c,0x41be3497523d317d,0x9b2d55023d31d5d5,0xd755251d49755244,0x9755247d6d5524dc,0x755c0d4349750a44,0x5579c9349752c949,0x5492d349754497ca,0xcc9349752370bb7d,0x9731d53497ca0b5a,0x7554b0d497557934,0xf5545a497554aa49,0x54365e4955243d40,0x23949755434975e5,0x49b2d55463d64955,0x97f9553964975546,0x49750349f9b2d564,0x95193497f9519393,0x94349a5e53497a9f,0x9724d519437b5e51,0x15530d3aa4975034,0x50a47d6d55c5e0a4,0x6d370b5c0d437d6d,0xd4675523172ad525,0x466955239758a552,0x1b2d5523963d1552,0xbb5521f9b2d55239,0x369527bbf9552397,0x2be520369f952039,0x5e5471d37bb54367,0x2475ad60d524369a,0x4ecd585e40f04315,0x2a0c85204f8d0c52,0x2a1852fcd2a18524,0xf40f524ab585e7d4,0x858ed0a1d3150431,0x155c3915855c47a5,0x55c0391555ce9039,0x55b3915855b47a58,0x55b0391555b04369,0x431050f5195b4369,0x94d5852d1e415519,0x5d5e5d1e0a415524,0xd850a494d5850a41,0x52c92a185c0d4394,0x2c9314be523be318,0x230bab8529ed3185,0x2312ad85ac43ab85,0xb42a18522a131d85,0x955d1552398b585c,0x533d5255d1f95523,0xa5852397a5852391,0xd85471d37a852f97,0x85242aab85247a09,0x4e5ee1e852e2d2a1,0xa498b501a31d5d52,0xd7d51943498b5045,0xc5d43498b504498b,0x4497a55049f97a55,0x9f95519391495519,0x9f9546496955149a,0x5034969f95025d34,0xe0d4369504369b5e,0x1150f5243aed6952,0x50f52410d6955243,0x152039109d520412,0xe0d31f9519e0d393,0x43695e0d43669519,0x519431350f519e0d,0x43ea99504eae8d99,0xc995bed045a1519,0xd5070d318bd5045a,0x193915995194318b,0x66959951a9f95995,0xe9a6150f5e319954,0x1995039318bd505b,0x9503f9ab995006e3,0x1943ab9950369f99,0xe3119d56be043695,0xbd5070d31e5d507b,0x5045a18be501a318,0xb619be5045a7ad99,0x9db695061abe403,0xa960d52049a69524,0x16c503b6160d5241,0xb152039db69509a6,0x3b6db69521943dd,0xd00a15506db116e5,137955988891]
theorem s9_l_4_0 : LevelN true s9_T 4 s9_d_4_0 := stepQ (nl := 64) (nx := s9_x_3) (decH s9_P_4 54 [0x30f930f930f77773,0x53b30fb30f80889,0x1511d30fd30f3655,0x30f3730f8801f20f,0x4202393939551367,0x2649140f6140f4]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_1 : List (List Nat) := decS s9_W 250 [0xd0a15500a14ac2d5,0x55c0d0a15c2d501e,0x500a400d552026e1,0x2062d155f1d00a15,0xa16b55062d0a155,0xe15500a15f1e5c0d,0xba5f0d00a1552002,0xc0d0a15ba52114d5,0x4d2d550a114d5ba5,0x4d95524112e5520a,0x6d5536e0a415500a,0xc0d4194d55c0d41d,0x41d2d5500a4d2d55,0xd54c0d0a4d2d550a,0xc0d0a446e550a4d2,0x12e55c0d0a158cd5,0x1420a2dd1d150a41,0xf1d0310dd500ad1d,0xced315062d31295,0x15062d0ad1d15f1d,0x2d318ad5c0d062d3,0xdba500a3d2d6b506,0xa3d2d8cd500a3d2,0x12b500a3d2dbae50,0x552abd4d955f7d43,0x21904d39152469fa,0xd46695204d391a95,0x1ba5209cd4695204,0x20396911d51909cd,0x1dba521a911dc3d5,0x1520450f31506691,0x20c9300d504550f3,0x2ccc9155219c9155,0x2409695520ded155,0xc9d95520c900d55,0x391a955219391552,0x930969521a9f9552,0x936952e90c9d952c,0xa0b504d1d1ca520c,0x50ded31ca50d1d1c,0x203690b52309690b,0x43ca56e5204356e5,0x9e1d520166ebbe50,0xad5219312ad5204d,0x5239309695231a92,0xbbd9a15230969f9,0xe6d6c52031650f52,0x9d9529a0916c5231,0x52a1d309d9521a30,0x9430cda520466d0c,0xceed5242a0c8a57,0x9579430c76e5045a,0x95943cbe57959436,0x3969579430c2b57,0x74d521902ed152e9,0x5202ed1a95190391,0xe9039d9529d03961,0x61f95229d039152,0x6695204691dd529d,0x950466974d52065d,0x9594331e5195943d,0x12b579e95930d157,0xd51959436951943,0x2e9030dd95194314,0xaa31e52e9098dd95,0xd52e9030d81d5204,0x8d070d315045a19a,0x39155b8d039155b,0xd315241750f5552d,0xd520dbe3159bd0fe,0x41850f550fed61c2,0x4300d50ebe61552,0xd5241950f5522e,0x55245a69552070d3,0x6d070d315270d369,0xd36955270d1a955f,0x955f6d003d315203,0x519f6d4315203d1a,0x9dc436951943107d,0xa695519dc4312d51,0xd155246953d5524a,0xf6d0a50f31521930,0x6e155f6d031b50f5,0x5a69524108d55200,0x3695045a140d5204,0x5070d3140d52070d,0x3d3140d52003d369,0x40d504b6d140d500,0xbcd3140d50fbe31,0xed6155b1d1939155,0xd6155b1d46695501,0xf50a8d1a315196b,0x30d2dd550a8d31c5,0xd55f6d0432dd520,0xf6d04300d52030d0,0xd00d552061e300d5,0x5520400de1d52098,0x2400da955203900d,0xdc391552cc30d155,0xd940d5dc46695519,0xd5504381d40d5043,0x524d934d5524d9e1,0x1a93dd552cbd1a95,0x2dd95524b0dd9552,0x695524d986e55249,0x69552369f9552393,0xab552042a695242a,0xab5520f9ab552039,0x955219e2d1552194,0x5521951d155247c6,0x2135da955251d1a9,0x91f2d55261d39155,0x97a5521f2df95523,0x91552444d7a55246,0x5523911fd5520fd3,0x521977d41520ce41,0x23946955077d61ba,0x1a95ba5193915ba5,0x9160d539616c5539,0xd52391a960d52193,0x193977d1500a6160,0x6695523977d1a952,0x3915520396955239,0x955193915b951959,0x5421939695523916,0x52193912d5523969,0x9cb3915519390a15,0xa1a955239144d551,0x6155396114d55390,0xe1552039d955062d,0x955246976d5520f5,0x552144df9552669f,0x95594669552469a9,0x51920d615546695b,0x2469b2d55cb46695,0x695f5d5466984d55,0x695ba543b6695546,0xd9a95546116e5546,0xb1a95521a1a95524,0x41ce542411ce552f,0xc616c5506124d552,138293125460]
theorem s9_l_4_1 : LevelN true s9_T 4 s9_d_4_1 := stepQ (nl := 64) (nx := s9_x_3) (decH s9_P_4 119 [0xf49240f240f2492,0xf693540f5959234,0x340f740f540f6913,0x9020740f5969840f,0xf740f310f69540f5,0xfa40f940f940f840,0x17979a40f940fa40,0xf0c40f1c40f7979,0xf500fd40fe40f1d4,0xf40fe40fd40f0e40,0xf820f49d30ff40f,0x350f89050f150f05,0x350f450f450f350f,0x550f89550f89130f,0x9650f9999650f17,0x91902919a9409996,0x9c9500f99d50fb92,0x19109060fd50fa9d,0xf11c9b929d9060f,0xf260fd9c9160f16,4232758]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_2 : List (List Nat) := decS s9_W 214 [0x9a16c552316c60d5,0xa3d9552030dd9552,0x3d9552098dd95521,0x952030d81d552a1d,0x31d50f559492d3d,0x4dd7a52425d36952,0xda500a9a17a5209a,0x519437ada503f97a,0x39696a524e50f31,0x369ba5204692fd52,0xc3d5243d43695039,0x51943d31ba524369,0x616cc3d50f50f361,0x393695203969eb53,0x695cb03936951959,0x396996e5203973d,0x3969520399a6952,0xd523943d369575d2,0x390a3695239369c3,0x9a15195939312d50,0x51900a9a1521943d,0x391eb51959391eb,0x1e4d5219055e15cb,0xd52039142e521939,0xa31c3d52193913a,0x31da50393140d519,0x1519393140d51939,0x62d314a519062d3,0x9a1a95243d9a1a95,0x3d52391a93ad500a,0x9a6194d50a31a9c,0x2d9a61509a6114d5,0x2a1536114dc3d506,0x62d71d31503971d,0xdd1d615062d2a615,0x69f95039312b5062,0x95cb0369f9519593,0x36984df950369f9b,0x69f950369f9f5d50,0x51959312df950593,0x931f9da5031f940d,0x3acd51931f940d51,0xf3521943acd5204,0x520e2d3695219406,0x436908d52036918d,0xdacd524312d08d52,0x24308d160f524308,0x66940d5594669eb5,0x2e695020d3669543,0x9520469260f52045,0x466941e520a6e66,0x46928d503ed36695,0x9e4d52086d669520,0xce519a8d46152466,0x5194369da5194312,0x30d36951952d4369,0xaa6952036987d520,0x1e5594369eb55943,0x5943fd3695204695,0x36939d520462e695,0x40d55943694fd504,0xe52436940d504369,0x436940d51943692c,0x369519436940d559,0x952020d36952091d,0x369360f52098d36,0xf69520469460f52,0x524369660f520456,0x69860f50760f4369,0x3695204a7d695043,0x520960f36952061e,0x3ce369552d04369,0xf3695203ed36952,0x9520369b60f520a6,0x20469c1d525fd436,0xd04369520490d695,0x980d5238d4369522,0x3695201a36952436,0xd519c60f431520fb,0x312d40d504312d40,0xd5194312d40d5594,0x594300d519593187,0x151e519a8d431519,0xe52031d60f519594,0xe60f43151959434c,0xd31519594b6d1519,0x94b6d140d51959bc,0x60f559bcd3140d55,0x9483d140d519431f,0x40d5194b6d140d51,0xbcd3140d519fbe31,0x108d5020d65a1519,0x6e5243a9acd5242a,0x2015ce42e5243a95,0x90d15204070f28d5,0x152031170f5205dd,0x41d6dd31520270f3,0xd3615f1d072e3150,0x2a153616c80d5049,0xa8d3119d506fd71d,0xd3d1d15206ce3150,0xab52043dd1d15041,0x4d1d370f5204d1d,0xd1d14206ced1d152,0x6c507ce1a315041d,0x9a16c60d529a17d1,0xf9a152327d16c52,0x31520dbe9a152047,0x50fb31bda520570f,0xa4d312b5204670f1,0x434ed501a312b50,0x381d50a4d3d92b52,0x59a4d381d505930d,0x12b50a4d381d2b50,0x50770f312b5030d3,0xd3182e50870f312b,0x2b50ccd3b6d150cc,0x52434ed2b50434ed,0x2d3aa155b0a1d3d9,0x12b500a62eaa1506,0xa4d83d12b501a83d,0xa12b5049d2a12950,0xd50a4d2a12b501a2,0x49d312b52042a4e,0xd312b50a1d312b5,0x140d501a3140d507,567457269223347]
theorem s9_l_4_2 : LevelN true s9_T 4 s9_d_4_2 := stepQ (nl := 64) (nx := s9_x_3) (decH s9_P_4 88 [0xf93e9e9140fe9094,0xfa9760f1660fd9f9,0xfb60fa60f960f860,0xfd60fa9e9860fc60,0xf860fd60f060f960,0xf300f2190960f300,0x60fb60fa60ff9e60,0x2c90f60fd60f19c,0x39070f0b9b922929,0x70ff9550f89070f,0x360f760f660f160f,0x620fe60fb60fa60f,0x270f170f170f050f,0x150f470f370f270f,0x470f370f270f170f,0x670f670f570f570f,0x770f770f4402]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4 : List (List Nat) := ((s9_d_4_0 ++ s9_d_4_1) ++ s9_d_4_2)
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := (LevelN_append (LevelN_append s9_l_4_0 s9_l_4_1) s9_l_4_2)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 714 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[0,1,2,4,3,13,5,34,44,40,37,23,16,38,47,19],[9,43,45,48,17,80,190,367,368,741,196,197,366,66,79,100],[113,122,297,298,414,123,150,208,309,316,413,415,721,76,112,136],[52,51,299,396,426,65,77,87,88,102,103,105,106,110,111,153],[156,158,160,165,166,172,175,192,193,53,239,244,312,54,49,337],[360,361,363,410,490,510,511,521,613,742,764,61,62,63,68,69],[73,82,83,101,108,109,114,50,145,152,154,157,159,161,162,163],[164,170,173,174,176,177,178,181,194,195,203,204,205,224,227,231],[232,240,241,248,249,252,253,254,255,260,277,278,284,286,292,296],[305,306,318,319,320,335,354,355,365,372,399,495,502,503,513,514],[515,520,537,539,553,554,556,565,571,573,576,577,596,619,710,739]]
def s9_d_5_0 : List (List Nat) := decS s9_W 250 [0x97bea62082d318a6,0x62082d389ea62048,0x489ea562043ea05d,0x97b620489ea6a620,0x82d3105d62082d18,0x96a62082d1895620,0x204389ab62082d18,0x5d6a6043145d05d6,0x2051d319c6041894,0x96d9c6261d4319c6,0xa62c6d4319c62043,0x82d17b57fd2043e,0x2d316204145d7b62,0x3145d7dd67fd208,0x4145d562043ab52,0x9319c62041a70f52,0x70f62194319c6203,0x62049a19c620431b,0x43d99c62043195e,0x319c620431c70f62,0xce62b6e04376201a,0x906d594316204318,0x4316206d043d967,0x6206d042a1679b6e,0xf04316206d091d31,0x16206d0431b62d70,0x6d01a316206d045a,0xbbb62049b8b89620,0x62048b896a620438,0x43105d6204313d89,0x652d041896a652d0,0x51d318a620437a8a,0xd8a6261d4318a620,0x2c6d4318a62431f2,0xb8b8a6292e4318a6,0xb620438b85d62049,0x49b78a6252d0438,0xe18a62043a2e8a62,0x6204313d8a6204c6,0x1e318a6204a7d18a,0xd6b8d043185d6206,0x4300d8a62043785,0x1b2e6204f8d18a62,0x6252d0437652d043,0x24378a67952d0431,0x318a620c9318a679,0x8a62194318a62039,0x204393d8a62431a9,0x319ce620490d18a6,0x8a62e70f04316204,0x62043d98a62049a1,0x91d318a62042a18a,0xa18a620431b8a620,0xe56201a318a62045,0x792414ad562041ac,0x314ad62043d94ad6,0x62051d3897a6201a,0x51d37896204897a5,0x78962051d1895620,0x6204369896261d43,0x89f2d56261d41895,0xb2d624789bb56241,0x20425d3bb62043bb,0xbb7a56261d0437a6,0xd6261d051d316204,0x1d37bb62051d31f2,0x5d62051d1bb56205,0x1f2d35d6261d0313,0xd562037bb35d6203,0x61d437bb6201bb35,0x41bb56204369bb62,0x696261d04376261d,0x162043695261d043,0x61d43156261d4309,0xf2d562437bbf2d62,0x976241f2d55241bb,0x620473d7bb620436,0x43097bb62047bb7b,0x37bb562e9047bb62,0x47bb552047bb5624,0x6d89562048bbb562,0x962c6d4378962049,0x6d418956204397d8,0x5d6292e4189562c,0x2c6d430916247895,0x93105d62c6d43156,0x3760431ca05d620c,0xe625fd437525fd04,0xf0437625fd043c2,0xd562047dbd7b62f7,0x56247dbd552047db,0xd20430c62048bdbd,0x30c76204384d7621,0x1e520a6e78957924,0x92473d7896047894,0xd789679247897b67,0x6216d4789562048f,0xd24789562043753d,0x7896204789d7d621,0x24789d0d562023d3,0x47896204bce7896,0x6a6204d47895226d,0x2065d78952409789,0x8974d5792e947896,0x956a624678956047,0x95623a4789562478,0x6247892956792478,0x78954a624789554d,0x78956247895eb624,0x89624789ec564c24,0x20393789620463d3,0x86d7895219437896,0xe789624789e4d520,0x962cc047896204d2,0x4375ad620490d78,0x8980d62049a78962,0x895243aa78962437,0x962045a7896242a7,0x209fd1895201a378,0x91895620c9389ea6,0x6a620c91896a620c,0x4189e2e604189ca,0x53d679e959418962,0x2e904d98962e9041,0x418962e9041ebd6,0x962e904137d6229d,0x41896a62e9041b8,0x18956203918956dc,0x95624189a9562194,0x2a6d4189562cc418,0x1d6e562048b89eb6,0xd56204a2e8956204,0x20413d8956204137,0x1ebd562070d18956,0xd5620189afd56204,0x20400d8956204153,0x3d8956dc04189eb6,0x9620418960d62049,0x415ad562f2e0418,0xd18956204d989562,0x9562041b89562091,0x20393897a6201a18,0x97d8961959431896,0x2cc018919d62cc04,0x941896cc05941896,0x620431080f60bfd5,0x31180f6204189e6e,0x3e6204389cfd6204,0x2cce043162041890,0x893ad620431280f6,9080950301794369]
theorem s9_l_5_0 : LevelN true s9_T 5 s9_d_5_0 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 280 [0x930f891212830f12,0x7040a30f892830f0,0x2106b9215204040,0xc30fb30f4b30f104,0x31d1c30f21d21d5,0x41d234031d240404,0x40f040f12141d0,0x391040f2cb0cbcb2,0xd4a51d340f340f4a,0xd740f01640f61d51,0xf740f640f840f61,0xb40f71da40f71d84,0x71d61d0b40fa40f3,0x5b94b2640f51d4b,0x29082a40f740f4a,0x1015029029029529,0x291b40f840f4a4b0,0x2db29b9dbdb2b920,0xa5129101e40fe40f,0x1c90c95101015a25,0x101150f0150f3260,0x181d212910101010,0xf0191d01c9022910,0x2650fc91550f450,72347989932225259,0x60102eb0ebfb3101,0xb902031212091d30,0xf69201db2cb81d10,0xb32eb3020c932550,0x23010191d0241d0f]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_1 : List (List Nat) := decS s9_W 250 [0xd1aad620438dd896,0x605945a189620466,0x4389fbd60431892b,0x3d6204353dfbd620,0x5a189b962098d315,0x37d6201a31dce604,0x20fb3137d6201a31,0x1b896204137d48d6,0x2045a1b89620459d,0x31b896201a31b896,0x9620437ad1b620fb,0xb8948d6204f6e1b8,0x96201a5a18962041,0xad043d9620fb5a18,0xd62bad045a162b,0x2041dfd562bad043,0xd07e6fce20ece316,0x458d3efd62031df,0x4d15620458d3d962,0xf4d17bd562088df,0x8d562c5d4f4d1562,0x6241c8d5524f4d1c,0x31c8d62c5d088d31,0x88df4d31b962088d,0x7bd62c5d0317bd60,0x4f4d36962031c8d,0x943152c5d0436962,0x562041480f56c5d5,0x41680f562041580f,0x15620400d72d5620,0x204d972d5620413e,0x2dda6a520410de56,0xdda62043abda6047,0x13e353d620466d72,0x620780f13e316204,0x411de562880f0431,0x80f52041ffd3c620,0x1620423e15620319,0x431a80f620c9323e,0xf316204612de620,0x52039a1b4d6204b8,0x1b4d80d6209a1b4d,0xe520313deb4d6203,0xf0d031b4d620313d,0x1d80f62031c80f52,0xf600edc043162043,0x433e15620431e80,0x43162039333e162,0xf60594333e162cae,0x43117e6059431f80,0x7e62043090f16059,0x1cadfa56201a311,0xa3c620390d1cad62,0x620427e1562012cf,0x312ce6d620432cab,0x2c56209a0912c620,0x620443e1562090d1,0x312c60d62412ca95,0x190f6209a12c5620,0x6059443e31620431,0x594312c62043692c,0x12c620312c10e619,0x9a17d12c620690d,0x80d6209a12c60d62,0x327d12c62031290f,0x162f0d031390f620,0x943137e62043490f,0xcd620431590f605,0x41a9a3d5624de043,0xb7586204369a3d62,0xd8d620436ad76249,0x9b76249b75520437,0x8620e04378679243,0xc4d376b8647e0437,0xad378620a1d37862,0x7d765b0437bc620d,0x620a1d37bc62043a,0x3097bc620dad37bc,0xb4378624375bc624,0xd621d5b04376795,0x25b4309765b0437d,0x437e8d625b43756,0x4376a65b0436762,0x37ec64c5b043765b,0x296795b043765b04,0x62023d37865b0437,0x247fa5862037ead8,0x8624675862370b85,0x62039378620463d3,0x6219437862037f98,0x43753e62043757e,0x63e4386247c1d852,0x71cd6201d4378620,0x786267e043762043,0xe6243780d862049a,0x2043787e62043777,0x5242a785243aa786,0x6201a3786220d378,0x20437b7d620fb378,0x2043ea620456d376,0x437ea6247ea5521d,0x7621d2082d316792,0x282d17552082d349,0x9745d679282d3176,0xf5241745d560434,0x204790f316204169,0x979c562023d319c6,0x5e679434979c6244,0x473dc7d16243179,0xd31621d20316ed62,0x73d09497621d0469,0x6ed60473d6497624,0x469d34976203497,0x7dae579473d34976,0xed6203973d176241,0x9469d31767923176,0x4d760463d69d3167,0x9469d31760469d38,0x771e62473daa1761,0x34d624734d552043,0x2047ed17b6792437,0xed1756047ed34976,0x56792417b68d6247,0x9768d5621d24168d,0x76794349768d6244,0x4349773e624eae31,0xd97b62048fd17b60,0xb6204c7d17b62043,0x23d317b62041d7d7,0x77b624094977b620,0x679434977b604649,0x4aa177b62039177b,0x17b620890f317b62,0x6204300d7b621943,0xa417b5200a417b,0x417bca620c917b5,0x7b1c6204b0d17b62,0xb62039317b679241,0x6203917b52039617,0x194617b620617bf9,0x17ba9524617ba962,0x17b6204396d7b624,0x6204315de620490d,0x4aa17b62049a17b,0xa317b62045a17b62,0x49762031990f5201,0x97e434976016d3b3,0x7a90f5248fd17560,0xa7e620317fae6231,0xb5204376de620437,37184726]
theorem s9_l_5_1 : LevelN true s9_T 5 s9_d_5_1 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 254 [0xfa50f0701950f041,0xa50fd50fc50f3b50,0xf1e50f8c50fb50f2,0x4f50f1b50f06a50,0xfe50fd50f39c50f,0xf2060f495060ff5,0x9030692304065316,0x260f260f1304106,0x403069369130692,0xd6a143069360f069,0xc1c0c0c0a1d6aa1,0xf2c3c6a12c860f1c,0xf4c0c1d3cb1db60,0x23c6a01860f5c092,97867324557684827,0x5c0101202014cc1d,0x370f7d1d7a1d1d7a,0x470f370fe1d2470f,0x4042570f7a570f0,0xf470f570f370f7a,0x290770f503670f67,0xf970f05a39870f5,0x59059770f1203987,0xf18a28a55a1870f,0xc70f289ca1ca097,0xca770f599c70fca2,0x939d70f0d70fc70f,0x70f591e70f0b9298,0x70f218918921892e,0x389180f080f0289f,0x180f2080f280f089,0x120380f89089280f,2326768]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_2 : List (List Nat) := decS s9_W 250 [0x434976203764dba6,0x5034979ddba607de,0x5043181e579437da,0x19431d3d54317d5d,0x430949760431d5d5,0x97621d434975621d,0x24309d976043c7d4,0x4c7d1756243d9756,0x43d956204309d962,0x7d1621d20c931620,0x1d203131d62e904c,0x11c5621dcb043162,0x16204c7d15621d24,0xf3c7d16204b90f3,0xd0d60431a1e520c9,0x31d0df5d6043181e,0xd6043d90f616023d,0x31a1e296039361f5,0xbc601a3129f5d604,0x37eadbc62023d37,0xc1e6437d0dbcb962,0x6043497d7d620437,0x3497d0d62417d7d5,0x23d317d0db96023d,0x3091762023d34976,0xd6223d31756223d,0x497ead503497eadd,0xd564309497d0d603,0x241be317643497d0,0xd7d564317d5dd0d6,0x23d31d0db962041,0x349760431d5dd0d6,0xd620434969620a1d,0x51d34976204349b2,0xf2d6261d43497620,0x624497bb56243497,0x3498de6204349c2e,0x9762b7e434976204,0x449783e56249de34,0x4376204e90f3762,0x56243097fad62ade,0x95d4309762437fad,0x3dcd76295d437562,0x975620437d6d6204,0x62a2d4349762fc44,0xa434976243497a5d,0x3497624497fa5600,0x756043497ca620c9,0x7943094976240949,0xe309764309497296,0x76243097b7d624c7,0x94970b62c930949,0x7ca6ac4309497623,0x6436094976430949,0x46497643094976a,0x497620349731d6e9,0x6cb043497679e943,0x44971c560434974a,0x4349756046497562,0x585d643497295679,0x4a624375d7e62437,0x6434975eb6434975,0x5246497564364975,0x64349756a6464975,0xd3497624497a0d5,0x49679434971c604b,0x20393497620463d3,0x3497a96219434976,0x64960463d3497624,0x43649b2d60463d3,0x6497f96039364976,0x36497603497f9503,0x4975190434976194,0xe76436497a961943,0xcc043497604349d2,0x4349762043bde496,0x7624302d49762b3d,0xd04349763a03b349,0xbba6041d43497622,0x63e434976034974,0x43497501d0434976,0x97604349e7e7601d,0x43aa4976f0d0434,0x1a3497643aa4975,0x4972960435a49762,0x750fb349729601a3,0x562470bd550fb349,0x3160a4175520a417,0x62c0d4317620c5e4,0x437d6d60c5e0a431,0x8a6c0d0a4317600a,0x1762c91755247fa5,0x762417ca56792c93,0x21a3091762492d31,0x70bea52456d30976,0x93176ac2437ea623,0xd762317ca0b6ac2c,0x463d3091624309ef,0x996d762393091762,0xd6243092cd762430,0x249a0917624317e6,0x31731d62e9039176,0x431679cb43176792,0xb04384d76f90fcb0,0xd175619cb43176c,0xd17562039175624b,0x175624aa17562490,0x58a621a31756245a,0xb6252d43756249b7,0x6246758a624378ae,0x70d3175624365e15,0xd756243175e562,0x17562463d3156243,0xd562463d61562393,0x56241b2d552461b2,0x55239617562467bb,0x7562617f95623917,0xd624747d5524396d,0x2432cd7562431760,0x463d3bb6249a1756,0x63d3162043669620,0x962063d31f962039,0x3931b2d620463d36,0x7bb62031f9b2d620,0xb62037bbf9620393,0x2437bba96219437b,0x93931764367bbb96,0x17b96239317a9621,0xf96219317f963936,0x219431a5e62317a9,0x1d36176219436976,0xa0f62031724d647,0x2049a11a0f620431,0xa75ad62049a15de6,0xd6249a17d1762049,0x780d1cd6249a1760,0x53d624327d176243,0x230d3aa176243aa7,0x1a37bc6242a7ebd5,0xb8b8620fb37bc620,0x8b620438bbc62049,0x6792438b8625b043,0x43185d6204313d8,0x18652d043132d65c,0x20493e1867952d43,0x493e1520493e18a6,0x792415d18a620]
theorem s9_l_5_2 : LevelN true s9_T 5 s9_d_5_2 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 426 [0x80f0480f202380f0,0xb780f249202680f5,0xb80fa80f0980f496,0x80fc90c950b80f39,0x80f030503750799b,0xf0e80f1d80fd80fc,0xf80f0f10f860fe80,0xff1d290ff1d090f,0x490f1150f390f29,0x90f090f490f1290f,0x790fda590f590f03,0x2d2902901790fda,0xd012d16c016c502d,0x8c022d7c71b90f12,0x7a0132d22d8c7c7a,0xc42d52d9c42d7c9c,0x2d529029012952d8,0x39039503962d05a6,0x1c51bcac01572dca,0xf1bc8a0f002d7a0f,0x182d29da010ac9a0,0x29a2d92dccba0f0,0xf3982d32d072d29,0xddc92db2d0ccdcba,0xc2db2d01a2dd2dc2,0x394b0f08a3b0fb9,0xb9ac391e2de2dd2d,0x1bc6b0f0e70f970f,0x9112d6c2199216c2,0x8b0f7b0f21299219,0x7b0f7b90f051991,0xff70f9b0f18b0f5,0xd8c7a22d7ce1d29b,0xf9c2cab0f1d1d032,0x5052d9c42d12ab0,0x162d590590bb0f59,0x972dca218a28a55a,0xf1d99acc925b5919,0xf6acb0f6a191dbc,0x8a0f450f5db0f2cb,0xd1c99a0f650f550f,0xafb0f2ba0fd95981,0x1d90da82fceccc84,0xdecfb0f003df2d4a,0x9959db0f192d59f2,0x590995982d99195b,0xb1290129a2d03dfc,0x1a020f59fb0fb99e,95331716622375210,0xa320ff2d1afcdcec,0xc0f0390020f003d2,0xb2d04080f017c0f6,0xd280fc2d0401180f,0xb8c0f3b0f8c0f2d2,0x90404e2d7c0f8a06,0x4c999c0f09c0f38,0x10f10f5c02026b0f,0xac0f31dac0f7b]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_3 : List (List Nat) := decS s9_W 250 [0x318a62415d18ab96,0x622a0f0431620a1d,0x42a188a6243188ce,0x3cd165c2415d1562,0x5c0430e31620415d,0x1532d62043a0f316,0x6244a0f15862415d,0x43ecd862430e158,0xf3186430e318b962,0x62415d2a186245a0,0x2049b0c52049b0c8,0x30c32d65c20430c6,0x8b96792430c86204,0x65c20fcd3162430c,0xcd318620fcd3132d,0x162fcd318b96792f,0x43132d65ce7d043,0xb9679e7d43186e7d,0xd043133d6e7d4318,0xb16c5de7d43186e7,0x4f8d179d620493e9,0x79d6243186a0f620,0x2049ba3e16242a18,0x39b1b620439b93d6,0x8d620a1d39b16204,0x43cd9b165c0431d,0xb1e8d620439bd962,0x15862043ab862049,0x86241d8d586246ad,0x242a9b186249b8b5,0xf39b1620439bab6,0xd162439b1a96207a,0x46ad156cde0436a,0x8d560431d8ddde62,0x62049b1ede62041d,0x3939b1620439b7a,0xbe3d16219439b162,0xf62043fde162049,0x2049a9b16204318a,0x42a9b162049b13c6,0xf3162091d39b1620,0x6201a39b162049a0,0x4d318620c4d3f7e8,0x620e0c4d31520e0c,0x200ee315200ee318,0x3cfd862409a3e186,0x86201bd393d86204,0x4393d5862430993d,0xd31b8624c6e15862,0x8620dad31b8620a1,0xc0431bbc65b0431b,0x91b865c0431b865,0xa7d162431b586243,0x8624a7d15865c043,0xa1d31bc65b0a1d31,0x3155c0a1d31865c0,0x65b0a1d3155c0a1d,0x1d315862a1d30918,0x31bc68ed0431862a,0x1868ed043158ed04,0x6204a7d1562431ee,0x5c46158620431ee1,0x43133d6243cd1586,0x31865c0437a865c0,0x865c19431865c039,0x5c20c93165c01a31,0xe9046165c0431ca6,0x31d62e9043cd165c,0x65ccb043165c2031,0x4314a62aa0f0431,0x461565c2411c565c,0xd3162043cd1565c0,0x55c03936165c04b0,0x5c19043165c03931,0x435a1604361ba0f6,0x3155c01a312965c0,0xca0f4312965c01a,0xb043d955b043d986,0x3d958624309d9865,0x15865b043f8d1624,0x68ed5b0431624f8d,0x904f8d162432ee18,0x2ee16204f8d1562e,0xd620c93132d62043,0x43132d6203131d32,0xf62411c532d6cb0,0x40918e8d620431da,0x615862ea0f431862,0xa865b043133d65b4,0x65b03931865b0437,0x4311cd6195b4318,0x80d865b049a1865b,0x865b43aa1865b431,0xb01a31865b431b1e,0x46156204091e8d65,0x43165b0393155b0,0x9a16195b4315195b,0xd65b049a155b043,0x5b043aa165b04318,0x1a3155b0431b1e6,0xd318620433ee865b,0x1562b3e41586209f,0x62a2d4158620b3e4,0x240e4158600a4158,0x60a4158520a41586,0x431d5e620d1e431,0xd43186204394d862,0x4316243114d862c0,0xa431d5e60d1e0a,0xa4318600a4394d86,0x860a43114d86c0d0,0x3a03108e6248bfa5,0x9158623af3d31862,0x91862c909158620c,0x5852c9315862e90c,0xb96792c931862c91,0x620910b5862c9318,0x6241ca586247c158,0x9e3d1862041e1d8,0x9186240913c8624,0x86291d309186242a,0x21a3091862492d31,0x31889d6ac2c93186,0xb86237c10b862c9,0x243fa0f0916231ca,0xd30918624309ab86,0x4be6ac437c1862e2,0x218e309186243091,0x9133d62455d30916,0x186243097a862430,0x624317d186239309,0x49a091862431e6d8,0x47a862e90455d162,0x9862e90391862e90,0x7923131d862e941a,0xb4318623131d8b96,0x31862e942a18679c,0x16cb4318b96229d4,0x43133d60b0fcb043,0x318619cb43186cb0,0x86241e1d58679dc4,0x20455d15624b0d15,0x203915862047a586,0x59461586241a9586,0x41c3e5646158b96,0xd15862402d15862,585]
theorem s9_l_5_3 : LevelN true s9_T 5 s9_d_5_3 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 234 [0x13d819157b082408,0x133d623d5113d219,0x3d45fc0f15ec0f15,0xea4fc0fec0f33d02,0x1d0f2a1d19ea086a,0x40204a1d1d0f236a,0xf00c8b2d0f0c1c0,0x84d0f3d0f041c2d,0x105d0f4d0f43d0f2,0xf5d0f7b26d0f87b,0x3c02c5723d05026d,0xac0f9d0f8d0f7d0f,0xc1d048d0fb1d7d0f,0xdad0f3c42c5c4c04,0xf494ad0f6400db1,0x4c1d0cd0f6bd0f9d,0x19219208b5c04c40,0xf21ed0fdd0f1921,0x1191e0f119143dfd,0xf01ed0f257bdd0f,0xf11e0f243d57bfd,0x3d12e1d2102e0f2e,0x53d19ea08194e0f5,0x6e0f6e0f53d5e0f0,0xd01973d63dea863d,0xe0f19029585e0f73,0x19065d0f02902809,0xfae0f33d0ae0f10,0x13d8191451be0fbe,0x9215bad0f6d0f219,1]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_4 : List (List Nat) := decS s9_W 250 [0x242a158624aa1586,0x45a1586291d31586,0x38b8eb621a315862,0xa2e5862468b58624,0xd5862431533d6243,0x86270d3158624313,0x231afd586b1d4615,0x4318eb624300d586,0x5d3156dc461586dc,0x315862437a586245,0x61562455d1586239,0x3d62455d1552455d,0x852467a586246153,0x58523961586247a5,0xe586261f95862391,0x86241d3e586241c3,0x2f2e43186243160d,0xd318b96249a1586,0x5d316242a11c864b,0x62055d31f9620395,0x393133d62043698,0x933d62031f933d62,0x257d43133d620436,0x3f97a86203937a86,0x97a86219437a8620,0x7a64367a8b96243a,0x257d437a862043ab,0x3931862425d37a86,0x8b9623931a986219,0x8621931f98639361,0x195943186231a9f9,0x9436986194318b96,0x98624311b0fa9621,0x6471d36186242a1a,0xe302d186204397d8,0xd8623a0d4d186228,0x23a038e3162031b5,0x316c8623a03e3e86,0xcd86203124d8623a,0x20430cdf3e620430,0x8dd86201d430cd86,0x620438dd1cd62043,0x313b0f620432b0f1,0xe162049a19ce6204,0x49a17d1862049afd,0x3ad86249a160d862,0x62438dd80d862431,0x4348e8624327d18,0x43aa18604312b862,0xaa186594312b8659,0x62042ae5e16230d3,0xb0f2a186242a7c18,0xe85242ae5e186244,0x6201a31b86242ae1,0xd43649620fb31b8,0x8e60e0d43492960e,0x464959962043495,0x5d34961904349996,0x956204497a562042,0x4149f2d562051d14,0x1fad62044947d562,0x620438bfad620c93,0xd0430c6295d0c931,0x1d62e904dcd16295,0x95d04316295d0313,0x1c56295d0438b6cb,0x6204dcd156295d41,0x150e6205b0f3dcd1,0x60431d5d29603936,0xe0431601a3150e29,0x49562041d6d56236,0x62043494ee600a41,0x9c7e316c0d043149,0xb7d62041b7d5620c,0x620c91495620310b,0xc93149604149ca5,0x96a62e90c91496ac,0x790c9314960c9314,0x49e1d603149ca0b6,0x9619430914962041,0x43184d60492d314,0x31d679043490c679,0x904aa14967903149,0x8bd7e6204300d56e,0xb6043498b4a62043,0x46498b56043498be,0x498b6204300d8b60,0x43498b04e668e043,0x98b6a60436498b60,0x9679043498b60434,0x45a14956043498b2,0xa149561943149560,0x4956204171e5604a,0x7941491c5604b0d1,0x149a956203914956,0x14956046497a5624,0x95606149f9560396,0x646149a956194614,0x49f97a50425d3649,0x149619043497a603,0x1903149f96190393,0x64969603149a9f96,0x5e619043184d6043,0x904349696190431b,0x490cd60314924d51,0x30d3aa149601d043,0xd99d160fb3491b50,0x250d4314e16204ad,0xe996250d4315ed6,0x4314e12999620436,0xa1996431295ed996,0x36d50d431604add5,0x9d16250d4312bd62,0x6de0d431620410d9,0x99620410d109d623,0x62043699962043ab,0xd0c9962412bd599,0x60410d5a19962041,0xf310d16204310dab,0x604310d1ca6206b0,0x10d696236d43aed1,0x6236d431a9d62043,0x43696236d410d15,0x56236d430916236d,0x6dcb04316236d431,0x9d636d04317b0f63,0x99d1a9d624312bda,0x552410d12bd56204,0x204310dea62412bd,0x10d0c520c9310d16,0x620410d18b0f6204,0x31ab0f620439b0f1,0x1620410d90d16204,0xbb0f31622d04310d,0xd162043cb0f16204,0xd4310d1620410de3,0xa1620410d13c6041,0x1a310d1620410d5,0x43161950d4319962,0x20431eb0f620db0f,0xc931650d00a4316,0x16250d0430c6250d,0xd03131d62e90499d,0x156cb50d04316250,0x5ee0499d1620499d,0xb0f6250d0437ad62,0x16eea9d6250d031f,0x316250d039316204,0x50d431a9621950d4,0x2d162b3d50d43162,0xd50d04316250d430,0x1996046109d99622,27135299]
theorem s9_l_5_4 : LevelN true s9_T 5 s9_d_5_4 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 249 [0x210135ce0f210219,0xd010dd98ee0fde0f,0x7d0f3d0f2ea93d83,0x183d59010dde0f10,0xce0f8d0f4d0f595b,0x19293d190ee0f19,0xfee0f0de0f119019,0x83d452a10d11a9d0,0xf012f0f0204093d,0xbd0f39490401043f,0x19040401902f0f2,0xf20d285f0f20d02,72343496873348463,0x5b950357da790fda,0x357f0f07f0f1302d,0x7ab90f012d1316c2,0x52d122d42d8c7c9c,0xb90162d2105a32d,0xaf0f290b9b3d1a3d,0x1a3d0b90b3dbf0f1,0xdca23acb3d2bca3d,0xd3dc3dcc0da82d72,0x3da2dc3d0e3d92d3,0x3d2cce3d001fd3df,0xc3d1101fdc101f0f,0xc2d4e3db2d040d3d,0x1f5f3dd2ddc0201f,0xf4b0f218a2001f20,0xe2d14301f6b39301,0x501f04d204d66b0f,0x701f701f501f601f,0x801f2014182601f5,32799]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_5 : List (List Nat) := decS s9_W 250 [0x6109d62041fa09d6,0x31620e0d39316204,0xe0d393616219e0d4,0x436160e0d361f960,0x1619e0d431519e0d,0xd1a3129620e0d1a3,0x560e0dfb312960e0,0xc0f043162078e41,0x15996078e4312962,0x96201c0f431600a4,0x310dd996204324e9,0x199604318ad99604,0xced431996c0d043,0x93b9d16204b9d156,0xd16203b9d10b620c,0x436b9d162e904b9,0x3134e6043b9d16a6,0x996204ea599620c9,0x30bea99620c93ea,0xea996ac043ea9962,0x962043abea6043ca,0xd3ea996bdd043ea9,0x962e904ea9960456,0x43ea6a9960436ea9,0x2999679043ea9960,0x9620c915996043ea,0xc0c931996041ca59,0x919960c931ca996a,0x960c93619962e90c,0xc9319960c9316a9,0xb9960c9312999679,0x4312c0fca6031ca0,0x1d996e9041ca9960,0x619430919962041e,0x1c9d996cc4309199,0x3160492d31996043,0xed043129679bed04,0x29996790430c996b,0x62e903919960430c,0x11dd996e90396199,0x967903131d996046,0x4aa199603131d299,0x996e9045a1996e90,0x6194315996045a15,0xa14a99604318bd4a,0x96070d314a996045,0x314a996003d314a9,0x599604aa15996194,0x96204188e56cc431,0x411c599604b0d159,0x9599620391599679,0x996039615996241a,0x6194615996061f95,0xb0d31996461a9599,0x9603931299960cbd,0x4312999619594319,0xa199604613c99619,0x61601a3619960465,0x9039319960395be3,0x61996039314a9961,0x6037c1f99960399a,0xf94a99619031f999,0xf16031a9f9996031,0x436ab99604363c0,0x7c19960e2d361996,0x3160436699961943,0x904369996196be04,0x361996043618bd61,0x99698e043616070d,0x43110e996043a8e1,0x17ee604690d19960,0x960472e319960436,0x6e3d19960438ee19,0xd996cc07be431604,0xd43129996cc03119,0x9964302d129996b3,0x4314c0f6045a1a0d,0xd99598e043129620,0x60431e6e99603124,0x103e996204315c0f,0x96f0d0314b996043,0xa31e5d6030d3aa19,0xa601a31e5d996201,0x35a1e5d60431e5d4,0x5d601a31e5d29604,0x1a31e5d501a431e,0x5d2960431e5d4cd6,0x431298bd60fb31e,0x4a996070d3129996,0x60fb314a99601a31,0xad299960431298be,0x60b8e31299960437,0x5a1996045a170e99,0xf60fb35a199601a3,0x4619be60431296c0,0x9461626d03b61520,0xe520317c0f526d05,0x29ee0314b62031ab,0x43dbab620318c0f5,0xa956219409db1620,0x162043db69624db1,0x19049a16195943db,0x6160d62049a1a962,0x9db1603b9a615204,0x62043d6db1621903,0x3b6db162046db69,0xd61503b6db1a9619,0x6c5041d6db15209f,0x6209fd3129606db1,0x10bd3c6204319c0f,0xbd620431ac0f6204,0xbc0f415620431b0,0x158a62040e418a62,0x15620cc0f15500a4,0xfc14ac2d69bd20fc,0xc2d5200a15c2d620,0x62040e414a600a15,0xe15ba62041dc0f5,0x1562041ec0f56204,0xa4154a620fc0f4,0xf415620fc400d56,0x15500a415eb6200d,0x6f1d20fc15620c8e,0xa16b55200a16b5,0xaee15520fc15f1e6,0x5ba62f0d0fc15620,0x5200a15ba620a2d1,0x204124e5600a15ba,0x4194d5620410dd56,0x4d562c0d0a415620,0x5624114d5520a411,0xa4129567900a41,0x194d5600a41d6d56,0x55c0d00a415600a4,0xa418ad56c0d0a41,0xc4d9560a4114d550,0x415620bee415620f,0x520c8e3129620ced,0x20a2d31620fcd1d1,0xd315f1d00a315f1d,0x6f1d0fc312962062,0x2d0a31620310dd6b,0x31500a31296b6206,0xd00a316b6062d0a,0x16b600a318ad6b6c,0xf0d0a2d31620ced3,0xd00a3152002e3152,0xba62002ea2d316f0,0xd00a31ba6203114d,0x4e600a3114dba6c0,0xf6204344e5204314,0xa2d43d96204311d0,2217038767648]
theorem s9_l_5_5 : LevelN true s9_T 5 s9_d_5_5 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 390 [0xf1204d901f1901f2,0xfa01fc01fb01fa01,0x10e01f2d01f49b01,0x11f121f01f212052,0x1f2111f1011f2100,0xf2211f111f010121,0x411f0311f411f311,0xd14d711f24d014d2,0x911f149811f00d24,0xfb11fa11f14da01f,0x1fb01f34db11f911,0xf44d44d34d24d0d1,0x1f11f711fd11fc01,0x11fa11ff11fd01f2,0x121f1021f021f014,0x121f221f8b08b049,0x321f54d321f221f1,0x2521f3521f0654d,0x721f621f010621f3,0x9a404064d2721f53,0xf9b0aa3030aa9a30,0x1f034790d21f3c21,0x1fe21fc21f64d2d2,0x4203f21f479030e2,0x7903210303402340,0x31f3121204029b02,0xd1031f74d84d74d0,0x1284d131331f3284,0xd7913fa27932431f,0x263631f13631f284,0x731f30d30d731f31,0x2a31f121931f2021,0x30bd31f0bb31f1fa,0x4d1d31f3b31f194d,0xa9141f1ed0f2b4da,0x41f2b4d94d40da4d,0x21a91341f94d40d2,0xf18b0f2441f13213,0x641f11e0f43d2541,0x431f21a31fa9741f,0xf841f641f541f2a9,0xa9b41f43da41f941,0x41f279132c41fa4d,0x341f50db4d40d79d,0x1fc4d01e41f30313,0xc4d0731f13051fe4,0xd251f60d030d1031,0x260d610f0051f360,0x451f931fc4d351f1,0x1f651f0451f3551f,0x1251f32551f032a3,0xf094d40b14d31f0b,0x26b4d01404a4d751,479268]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_6 : List (List Nat) := decS s9_W 250 [0xd0f620432d0fa5d6,0x2043d9a5d6204313,0x194d2962dee04316,0x2d6200a43d2d6043,0xc0d043d2d620431d,0x4346e62043d2d52,0xda62043112e62c0d,0x9500a413c500a431,0xb600a42a1500a43d,0x6e00a431600a4311,0x4316c0d0431d6d63,0xd043194d6dee00a,0x44e6043194d8ad6c,0x600a4344e500a431,0xa43d2d600a431d2d,0xe600a43d2d5c0d00,0x318cd6c0d00a4346,0xa431cee6c0d00a,0xf431600a43112e6,0x16204315d0f6204d,0x41eee5626d0f043,0xdd3c62043cddda62,0x79f7d5943162041c,0xe043162f7d043d96,0x962f7d042a1679fe,0x410fe56f7d43129b,0x3d96792abd415620,0x2041fae2e620abd4,0xd9fa679e95941fa6,0x6229d041fa62e904,0x41a9fa5621941fa5,0xc1d4a62cc41fa562,0xa56204154e562041,0x400dfa562011fef,0xcfa552013bdfa562,0x9fa6204d9fa56216,0x160431fa2b620436,0x904d4616204d0396,0x4616204d461a9621,0x204618d0f627d0f0,0x3d9a1523a031d8e6,0xe520f3d3180e620f,0xf3d3180d6203180,0xe315202fef3d3162,0x62f0d0f3d316202f,0xcd61ba521909cd41,0x1d6219039111d609,0x111dc3d620391a91,0xba620466911d6206,0xa911dba61906111d,0xd623a0313fe6061,0xd04fe316203180e8,0x2d316204fe3152f0,0x620317ddca6ac208,0x145d0b67fd20c931,0xca6bdd20c9316203,0x20456d156bdd0431,0x56d3162056d310b6,0xa5620c91ea56ac04,0x204364eea62010be,0x91ea620c9364eea6,0x6204e3d1ea62e90c,0xe2d31ea62041ea3c,0xfdea62431a9ea620,0xa62042a1ea62043e,0x4378dea62018e31e,0x1ea62041e1dea620,0xdd0431b7d6204a3e,0xe8d60456d3134e6b,0x9d0f31ea62041ea,0xea7a62431eac8d62,0xea6203931ea62043,0x204393dea6219431,0xd0f31620431ad0f6,0xea62049a1ea6204b,0x2043eada6204374e,0x1d31ea62043d9ea6,0xea620431cd0f6209,0x6201a31ea620431b,0x430900d620310b4a,0x9615620c931eb620,0xb5620c9156a620c,0xa156204aa1562061,0x91560461ca562045,0x5620091f95620390,0x2cc4091562194091,0xd0915620c9158a6,0x4a62003d09156207,0x2040900d5620c915,0xc910b5620c915eb6,0x1ca56ac20c915620,0x9567920c915620c9,0x6201ca0b5620c912,0x55204ab552041ab5,0xd562041ca56241a9,0x620bbd4156204178,0x9160d6201d40915,0xe1562041e6d56204,0x5620409d956204e8,0x20492d1562041c9d,0xfb09156201a09156,0x61f9562039615620,0x61a9562194615620,0xa0b62041cac1d624,0x55fe20c93162031c,0xed0f43162031dd0f,0x10b690e20c931620,0xac0a0e431620a0e3,0x9bbd316209ed4316,0xb6201dc93091620c,0x520c93ab520c931a,0xc931efd620c913c,0x93616ac2e90c9162,0x16ac0c9316a6ac0c,0xc9a0e31620c93aa,0x8e6ac0c93184e6ac,0x620c92a1520c931f,0x9ed31520c99ed31,0x3178d6ac20c93162,0xca620c935a1620c9,0xc931ca6a62e90c91,0x1fd0f620c91e1d50,0x6219c93091620309,0x9309d962ccc93091,0x31620c931c9d620c,0x2e3091620c992d,0x91296792e90c9162,0x1620c9317a62e90c,0xc93196d62190c93,0x931da62cc0c93162,0x3d9620c931d9620c,0xd620c93d957920c9,0x93142d67920c9381,0x311b6203be31520c,0xa6206fe310b620c9,0x4d1d091690e0431c,0x6d0b620430bab620,0x6209a0910b62031e,0x910b690e031ca0b,0x9e31ca0b620d1d,0x10bab6209ed310b6,0x8d0b62030bab5203,0xb62035a10b620317,0x361ca0b62e901ca0,0x1d0b5031ca0b6a60,0xb620ded30916201e,0xc30910b621930910,0xd0b620309d90b62c,0x20309180e62031c9,0xed36162092d310b6,525]
theorem s9_l_5_6 : LevelN true s9_T 5 s9_d_5_6 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 262 [0x41f150751f7141f0,0x707341f504241422,0x9b0f0441f7200920,0x4242641f2e0f541f,0x1f7941f841f04242,0x41f741f575951f85,0x69b41f651f751f7a,0xfc41f0851f4451f0,0x215a51f230402d41,0x1fb51f0b51f3a51f,0xf50db51f010303c5,0xe51fd51f2a51fc51,0x9e51fd51ff51f009,0x4161f061f010300,0x940d4dd51f6161f,0xf061fe4de4de51f0,0x1f161f461fd4df51,0x20561f23d1d20446,0x661f42021920ab0f,0x340011ff01f661f,0xd270d32761f1761f,0xd90dfa323a61f80,0x70dfa3fa032180d7,0xd80dc61fe1dc61f0,0x4d0a98eaea20b3f4,0xad9f93e93a0b035f,0x20a920209f9e923,0x71f4016e0f53d202,0xf0b140f4d80d70d1,0xd270d371f132271,0xe0f27f4d271f1318,0x571f305d009005d4,0x1f63d63d2571f009,0x771f671f03a61f67,7]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_7 : List (List Nat) := decS s9_W 250 [0x190310b620ded315,0x31ab6203180e2962,0xab60431caab6ac04,0xb5ac043ab5ac2043,0xac20e2d316043caa,0x3194e624309144d6,0x4e5ac043194e6204,0x620e2d7fe3504319,0xe2d31ab62041ab3c,0x9ab6203118dab620,0xc52e9041ab62431a,0x520e2d3ab5204ab3,0x243a9ab520318dab,0x66dab62043abaad6,0x62043ab0e0f62043,0x904ab52041e0f3ab,0x43ab62043ab6b62e,0x3c520e2d13c57920,0x316204119e5241a9,0x20437cd962042e0f,0x41e1d62043129e6,0xaa16ac0393616ac2,0x431f8eca62030d3,0x42a1ca52042a1ca6,0x1a4e62039e31ca60,0x6043194eca624309,0x4178d62041cae1d,0xd6a60436178d62e9,0x62043d9ca6043178,0x31ca7a62031cab4e,0xada6f1d0431ca604,0x62020d31ca60431c,0x142dca6043129eca,0xe52041e1d8fe6043,0xe1d3e0f5201e1dbb,0xf62041e1d66e6201,0x41e1d62041e1d4e0,0x962041e1d2967920,0x393aa162e90409d,0x930916203612ad62,0xd62393091a962193,0x20312ad52030912a,0x1a9f962193091f96,0x152026e309162309,0x62436096962026e3,0x4309169620430969,0x969521943096962,0xd6219430912d6243,0x8c31e6d624309197,0x49e6208c9a091620,0x23a0bbd316203091,0x309d9620309124d6,0x1624309d94b623a4,0x230916c64c20bbd3,0x916203b31e6d64c,0x20309159e6203b9a,0x315e0f62043185e6,0x962041e6d60d6204,0x430912b62594309d,0xd92962043d9c9d62,0x2043d96e0f624309,0x1dc9d624309d9bc6,0x6204317e0f620438,0x3091b967921a3091,0x316201a92d31621a,0x2043186e620fb92d,0xe0f6208e0f92d316,0x43176e62092d319,0x4310c620430cda62,0xfe62043d90c67959,0x204342d0c6204319,0x430c1b62042a10c6,0xc8a62045a10c620,0x6b8d20430c62049b,0x430c8a620430cb2e,0xc62430c8ab96792,0x430c84d6261d043,0xc620410d0ceed679,0x430ceed62c6d0430,0xe60430c29eed6790,0x959430c520430c76,0x4369620430c6967,0xfe6792043cbe6792,0x62042a0c520430c9,0x45a0c520430c97d,0xdd7a62e903917a62,0x62e9190391620411,0x2ed6152e90391a9,0x174d5e903961b962,0x3916202ed140396,0x62e90391b96792e9,0x61f9b962e901a9f9,0x1dd62e9046696e90,0x219065d616219041,0xd61a9619046174d6,0xd60461a974d62065,0x611ddb962e904144,0x61da605965d61504,0x6d960461e2e5e904,0xd6229d046162e904,0x29d04615e9046142,0xd931d6203131dda6,0x579203d931d62031,0x381d31d6203d931d,0x5203142d31d67920,0x311b31d6202a131d,0x1da62e90466d1620,0x6cb0431da679e943,0x4381d679e95943d9,0x9e9594aa1679e959,0x9431679e94312b67,0xd961959431579195,0x2e904aad96cb0431,0x43d9679cb043d96,0x962e904d953d6219,0x2cb043d962043d96,0x204331e6cb043d95,0x1d62e904aa81d679,0xe9030d1679cb0438,0xa162e9041fbd6792,0xaa187d62e9030da,0xad6204aa1afe62e9,0x2190436967904319,0x42a16cb043142d6,0x311b6cb042a152cb,0x9ad6cb045a15cb04,0x62cb043696043129,0x7d04316cb61d0431,0xad61904319ad6cb5,0xcb043169604314a9,0x4369519cb043696,0x3d619cb04312d6cb,0x8d04314a6cb04311,0x431eb6b8d046156b,0x8a652d04615652d0,0x31afd8a62070d31,0xe1d8a62041ede562,0x8a62047a58a62041,0x6241a958a6203915,0x1d3e8a62041ae0f5,0x8b620490d18b6204,0x2070d318b62045a1,0x3918b562194318b6,0xd7d62048fd18b620,0xbe0f318b620418b,0x318b62c5d4318b62,0xf6204396d8b62039,0x432cd8b620431ce0,0xd98b62049a18b620,0x156201a318b62043,0x20d9d1ec56204bfe]
theorem s9_l_5_7 : LevelN true s9_T 5 s9_d_5_7 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 291 [0x73d202871fa61f10,0xf02910f971f2873d,0xa71f05d971f07971,0x1fb71f212b71f121,0x1f0c71f271f131c7,0xd71f3af71fe71fd7,0xf49e0fbb0fe71fe9,0xf71fd9fa1faf9081,0x590d871f371f081f,0x3721f771f171f90d,0x381f0281f181f501,0x181f381f281f481f,0x581f0403281f481f,0x4040404581f681f,0x25881f2881f781f3,0x81f623d5211f633d,0x81f1a81f215a2519,0xd81fabb81f2b81f7,0x81f2d81f5ab1e81f,0x91f115d602a81f69,0x6e9291f0191f63a0,0x391f1060291f091f,0x1491f0306191f030,0x691f1f90591f1360,0x1fd9891f791f15d0,0x91f0891f6791f99,0x6291f2191f991f06,0x91f491f060601798,0x2020279691f391f5,0x9881f781fae0f251,0x1fc91fb91fa0dab4,0x2b2ba1ba0dab1be8,0x1a1f5a0d3910a1f0,0xf2a1fb91f2a1f150,0x1f03a1f0a1f503a1,0x1f4be0f25ba103c9,0xba14a1f2514a1f4a,0xf21d6a1f5a1f495,0xf121245a1f7a1fcb,0x28a1fdb0f7a1f6a1,0xf0fce0f659b3da3d,9856039505359098]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_8 : List (List Nat) := decS s9_W 250 [0x314a69bd2046d316,0x569bd0461569bd04,0xcfe046156204d1d1,0xd61c2d620de0f315,0x620fed31c2d62046,0x461c2d62ee0f0431,0xf56241a95c2d6dc0,0x46d4300d62031fe0,0xfe56200f0f431620,0x6046d615ba62041d,0x4615efe60fed4615,0x31562046d5cd1560,0x56204103e5620ebe,0x204a8e156204ffe1,0x46156203b90d156,0xb6204100f156000f,0x2e04615622e0431e,0x54d6204300d54d62,0x3b61554d6241a95,0x69e156201f0f4156,0x562067d3160d6204,0x4300d4a62067d9a1,0xa1562070d31eb620,0x2003d5a1562070d5,0x45a14a621945a156,0x1562041c1e56b1d0,0x70d314a621970d3,0x56b1d2070d316b1d,0x1903d31562070d61,0x156b1d003d314a62,0x1d194314a62003d6,0x4369562436954a6b,0x31695619dc431520,0x3695521943695624,0xa1562194312d5624,0xa62f6d043162194a,0x6bd314a62042a14,0x4315f6d04314a62,0x7d6043179e4a6f6d,0x412f0f5604314a0,0x154a62041e1d4a62,0x4a6241a954a62039,0x45a113d62041d3e,0x13d62070d3113d62,0x1943113d62003d31,0x14ab96219045a162,0x96219070d316045a,0x3d316070d314ab,0xa6003d314ab96219,0x94314ab962043694,0x2d4a621943694a61,0x2043f0f316219431,0x14ada6f1d04314a6,0x40d62043d94a6043,0x62020d314a620431,0x43140d5043140d4a,0x79e56043142d4a60,0x56b1d20391560461,0x6bd61562041200f,0x3961562061afd562,0x56b1d061f956b1d0,0x61200f56b1d19461,0x39361606bd615504,0x6b1d01a31296b1d0,0xa8d43150a8d43129,0x2dd56204aa2dd560,0xdc0432ddeb62cc43,0x300d56204aa00d56,0x6dc04300deb62cc4,0x4300d6204300d85d,0x620400d53d562dc0,0xd1c5624300d553e,0xd56204600d562040,0xcc4aa15620400da0,0x15eb6dc04aa1eb62,0x562041fbd562030d,0xaa187d562030daa1,0x61eb6243197d5620,0xb6f6d0431eb6dc04,0x41afe56043107de,0x15eb62041e1deb62,0x156241a95eb62039,0x60461507d620466d,0xc03961562dc03915,0xc46156dc061f956d,0xd6a60436107d619d,0x79043107d6043107,0x43d9604312907d6,0x1d679dc043d962dc,0x43140d679dc0438,0x66e5620418fe5679,0x5679241e1d562041,0x134d5b967924134d,0xd1562041ecd5624,0xb0d13dd5620cbdb,0x1a9567924b0d1562,0x624b0d15b9624b0d,0x2492d156204d91c5,0x91c56241d91c5679,0xc5624d91c557924d,0x142d1c56792481d1,0x156a6203932a1624,0x156241a956a62039,0x623931a956219393,0x31a9f95621931f95,0x3144d56243669562,0x1f95620392a15624,0x61621942a156202a,0x1620392a1520392a,0x62046ab56219042a,0x6118d5620e2d615,0xc1f95620397c1562,0x615621947c156207,0x56206135d562051d,0x2461f2d56261d461,0x1bbf95620391bb56,0xba95621941bb5620,0xa56203917a56241b,0x6219417a56201f97,0x17ab2d56241a97a5,0xf162417a533d624,0x620461b0e6204630,0x4611fd5620fd4615,0x1a9562039e9d1562,0x562077d461624e9d,0x21939415620391f9,0x93b615623941a956,0x160d6039615ba603,0x6203977d61620396,0x1903915621939615,0x961a956219391552,0x1a95520391a95623,0x61560390a6156239,0x56039615b9605939,0x7920391562059391,0x3912956203915b96,0x46156289e4615620,0x562194176d56299e,0x41a9f956241a976d,0xa9f95621961f9562,0xf955201a9f956261,0xb9605961f95621a9,0x5620466956061f95,0x19594615621941a9,0x4616956194615b96,0x4669552194669562,0xb61562194612d562,0x156194615ba61943,1690438]
theorem s9_l_5_8 : LevelN true s9_T 5 s9_d_5_8 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 462 [0x92300901bb9a1f09,0xba1f9a1fbbba1f0,0xba1f20da1f24ca1f,0xf0ea1f2323da1f23,0x31321da1ffa1fea1,0x1b1f40b1f6900b1f,0x3bb093b1f2b1ff1d,0xf306b1f5b1f44b1f,0xf2b1f1b1f8b1f7b1,0xab1f9b1f2590d5b1,0xb1fab1f5cb2bbb1f,0xf0d9c51fdb1f90dc,0x940eb1fcb1f5bb1,0xf8b1f6b1f3b1fbb0,0x1f1329b1f0c1ffb1,0x7b1f4b1f2c1f3a1c,0x5c1f4c1f3c1f4040,0xc1f407c1f6c1f469,0x92b7c1f5c1f3c1f8,0x4074903bb1fab1f3,0xf6c1f4c1f0720f20,0x1fac1f9c1f22b8c1,0xf2374d20374d2bbc,0xcc1fec1f1dc1fcc1,0xc1fdc1f10210fc1f,0x1d1f00d1f0d1f12f,0x5d1f4d1f3d1f2d1f,0xd1fc97d1f21d6d1f,0xd1fbd1fad1f9d1f8,0xdb3eb1fbd1f4d1f2,0x8d1f12325d1f3d1f,0xd1f2ad1f869d1f59,0xf9b1fcd1fdd1f23c,0x9fd1fed1ffd1fed1,0xfa913d81e1f0e1fa,0x2e1f24e1f3e1f2e1,0xe1fc71f40d793e1f,0xe1f5e1f1e1f5a95,0x1f684e1f550d6e1f,0x158e1f7e1f8e1f7e,0xb0d09309e1f2f9e9,0xf3de1fce1fbe1f20,0xe9be1f590232ee1,0x5dde1ff9ce1f1c1f,0x1f0f1f32c1fee1f2,0xf1fd951d2f1f301f,0xf3f1f05f1f4f1f23,0xf03d5f1f59f2d4f1,0x2f1f1f1f4a4b80f1,0xc3d93dfc83d10dec,0x5d4a45d45dd3d35d,0x1f099f1f28f1f093,0xf1f3f9af1f9f1f8f,0xddf1fbf1f1cf1fb,0x2f3aa2d0d9a79c,0x5d55dd0dc0dcf1f0,0xcf1f502f402f75d6,0x85d59702f1e9602f,0xfcc1f402f55d3e0d,0xdc02fb02fa02fcd1,0xe02f14de3dd02f10,0xd6f93ae0df02fc0d,0x112f012fec502f65,0x12fe02f175d09d0d,0x2f685d3391f212f1,0x659412f591fe0d31,0xf1f3a232512f30d3,0x9f9712f3ae9612fa,0x1f24df3d812ffc6e,0x95d25d702fb0d169,0xa12f2895da5da12f,0xb2e0da5dc12f685d,0xa02f711f001f35d4,0x1fa5dd12f95db02f,0xf4bdd1fec1f25d9e,0xf602f022ff12fe12,0x5712f612fc02fdf1,0xf8d02fd9222f122f,0xc0d222f322f79122,12619600175]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_9 : List (List Nat) := decS s9_W 250 [0xb61a956246144d56,0x44d56461a95ba643,0xb5623a41a9562041,0x679241a956241a96,0x24119e55241a9295,0x44da95624119ea95,0x1a95624144d55241,0x4500f1a9562400f4,0x41a956243b1a9562,0xec56241a95ba64c2,0x56205dd4156241a9,0x3a03b6156204110e,0xd0461563a4615b96,0xdd1560461539d622,0x156f1d0461562046,0x6ddd0461566cd046,0x614b5ba6041d4615,0xd461562032e46160,0xb615624616c56201,0x46164616c554c03,0xd95604615da62f2e,0x15620471d1562046,0x62020d61562091d6,0x471d6156046142d5,0x1a6156020d61550,0x315a4e620fb61562,0xe5620414f0f5624,0x62402d1295620416,0xc3160d6204d9a0d5,0x9e56208c9a156208,0x56203124d5620314,0x5cd14b5623a43d9,0x32e316243d94b562,0xe6204edd1564c20,0xd4edd156204edd1b,0x60d64c2316c56201,0x6203b9a156203b31,0x427d156203159e5,0x160d620431600f62,0x204315f0f620427d,0xcd1ec56204fdd156,0xf56204700f156205,0x25943d9562041800,0x3d043d9624312b56,0xc4e56204aad9562b,0xd6243d92956204d9,0x43d9c2e62043d985,0xf56204d953d5620,0x243d95bc6204d990,0x30d156204aa81d56,0xb967921a31567920,0x6201a5a15621a315,0x4134d3c620fb5a15,0x4d6795943134d620,0x42a134d62043d93,0x1ecd620431b34d62,0x20cbd31a9620cbd3,0x3dd60cbdb0d31b96,0xd313ddb962031a9,0x2a16204b0d3d960b,0x4b0d31da6204b0d,0x1cda604b0d3142d6,0x7959492d31679431,0x1d1c6795943d91c6,0x94311c2b67959438,0x381d620492d3d967,0x2043d986e620492d,0xd31a96219051d316,0xd6051d361b962051,0x3135da9621903135,0x1f96261d03931620,0x203931f2d6261d03,0x612be62031f2df96,0x3160471d31bb6043,0x57d031f96257d039,0x31a9621957d43162,0x6203925d316257d4,0x425d3162025d31f9,0x7a620434dd7a6219,0x399a17a6203934dd,0x97a60390a317a620,0x620417a3c605931f,0x43697a620e2d317a,0x17a619594317a620,0x62070d317a62045a,0x367ada6204344d7a,0xd7a6043616f0f604,0x471d317a6043642,0x133d6257d431b2d6,0x20417a09d62425d3,0xfd7a6207f0f317a6,0x6204318f0f60431d,0x90d17a62049f0f31,0xf622d04317a6204,0x431bf0f620431af,0xd17a6204364d7a62,0x6041d4317a6204e3,0x1a317a620437ada,0x3916a62043696a62,0xfd62046696a62190,0x219031f962190412,0xd0393162031a9f96,0xf52039311fd620f,0x2043e9d6962031cf,0xce431620431df0f6,0x3d62043d31f96200,0x2039436962031f9c,0x3d43161903931ba6,0xa6219431c3d62194,0x31a9c3d603931a9b,0xc1d620395dd31624,0x20396dd316203961,0x3616c6f1d0393616,0xba603b361c3d6039,0x204613ad6043d361,0x931ab6209a614dd6,0x913c520393ab5203,0x1a962031ef0f5203,0x9620393669620393,0x203931696039361b,0x3936952190393696,0xa16219039312d620,0x190391eb62190399,0xd31675d219039162,0x93931c3d62193943,0x9316190390a31621,0x6195939315190593,0xb0393161903931b9,0x31520393113d619c,0x962190393162006e,0x393144d6039314ab,0x1a9620392a1a9620,0x3943d31a9620399a,0x1a9623931a9c3d62,0x2043d9a6160390a3,0x99a61b9600a9a615,0x5e6152039128d503,0xad6203961e4d6205,0xa361c3d62039613,0x114d603936194d60,0x96039361da603936,0x3931a9e6203936d,0xd3616203971d3162,0x9603936142d62062,0x71d361603971d31b,0x9603983d61b96039,0xfd361b960392a61b,0x3616062d361b9606,0xa6062d361503962d,0x905939316203931d,8649955671]
theorem s9_l_5_9 : LevelN true s9_T 5 s9_d_5_9 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 456 [0xd0d2812f012f45d8,0x2f2622f522f8422f,0x21309a2a9822f72,0x5d2023230301b5d2,0xd3aa1c5d40d2a91b,0x231002f279121c5,0x30d02323422f412f,0x3012c12f312f1012,0x353792622f30522f,0xb22f50d1550d0b5d,0xbd22fc5dd5da92bb,0x22f30b22fd5daa3b,0x7f22fe22f525230d,0x2f5c941d032f31d0,0x6232fe22f232f013,0xe1f091201e1ff22f,0x9074e1f13e1f012,0x75e1f332f332f20,0x61d6e1f07069332f,0x471d11f1f060f1f,0x1f02a63f1f1a2f1f,0xf67c0f6c0f5f1f4f,72609567182096641,0xf632f0632f10e5d4,0xde5d832f1732f732,0xf832f045d4932f35,0x2fe5da32f2f0f932,0xd602010213f0f2a3,0x402a4c32ff5d5f5,0x32f9f1f0918f1ff9,0xd4dc21f06af1f2ac,0x2fe32f06ddf1f64d,0x2f16dc0d106d45f3,0x1f32f216dd21fe3,0x9b26d101e4d9ad0d,0x2f326daa242f002f,0x4632f0402316d024,0xaf5de901434be1f6,0x5db02fa02f1602f2,0x42f542f442f342f1,0xf71fd4d842f742f6,0xfc02f702f7e1f15d,0x2fb42fa42ff5d942,0xd42fd02f1a06dc4,0x2f40e42f355d842f,0xf152f052f342f6f4,0x2f36d352f252f942,0x55d16de42f552fa4,0x42f1c42f652fb42f,0xd600d0652f4e02ff,0x2f442f852f752f85,0x52f952f4052f64d4,0x2ff02f1542fe0d0a,0x3a11a1c1fb11f615,0x93012f0b52f752f4,0x2fd52fc52f65d30e,0xf52fe4d65dc52fe5,0xf52f112fd52f109,0xf4732f04c52fe42f,0x303d52ff42f40062,0xd60262f3162f475d,0x352f36d14252f036,0xf652f75de52f552f,0xf162f062f362ff52,0x40852f00d362f212,0x462f1306f0d462f0,0x62f662ff0d13662f,0xf1762fb52fa52f02,0x91f7862f600d4312,266996]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_10 : List (List Nat) := decS s9_W 250 [0x9311b60393129b96,0x31f9620f5e315203,0x62099e31f96289e0,0x61ff0f620436976d,0x9ab6204369f96043,0xf96203f9ab52031f,0x6203169f96203669,0x369f952190369f9,0x1f962190312df962,0x6195931f95190593,0xb031f9619031f9b9,0xb96203113df9619c,0x3144df96031f94a,0xf9da6202a1a9f962,0xf5071d361f960361,0x219431ab62031001,0x1943ab5219043ab6,0x118d62190e2d3162,0xd620437c69621903,0x19437c6962043108,0x8d6219437c12d62,0x96243108d5219431,0x204669eb6204369a,0x4366961959436696,0xb2d6043669b96cb0,0x20473d6696204369,0x6984d620466996e6,0x96043669f5d60436,0x43b3669675d20466,0x436696043669ba60,0xb6195943612d6059,0xb0461eb61959461e,0x6d61621904128d6c,0x6219461e4d621908,0x436116e62046142e,0x361da60436140d60,0x61619436140d6194,0x95943169619020d3,0x84d6219436985d61,0x4369f5d61904369,0x69eb62043aa69619,0x962043fd36962043,0x43694fd62b9e0436,0x3696204369c9e620,0x2195943696190594,0x4369b96195943695,0xb962194369296190,0x20436953d6204369,0x9101f620436996e6,0x20201f4369620436,0x401f6204369301f6,0x20436985d6204369,0x4369620436984d6,0xf6204369f5d621d2,0x48c3696204369501,0x696b623a04369620,0x6962043694b62043,0x64c20436962043b3,0x4369ec6204369ba,0x3692962059436962,0xd6195943133d6204,0x94312d6190594312,0x9619594312d52195,0x312d2961904312db,0xd6219030d3162194,0x5943aa1621903187,0x1eb621904300d619,0x219041c1d6195943,0x9043162190490d16,0x1619043139d622d1,0x6cd04316f1d19043,0x51e619594316b619,0xb9e03fd316219041,0x1f6195943fd3162,0x190462e162190436,0xe4fd62190434ce62,0x9594314fd62031c9,0x180d621938d43161,0xd6190431da621943,0x19431da619043140,0x31da621943140d62,0xd619431da519594,0x943140d519594314,0x91d3161943140d55,0x96219020d3162190,0x43142d61943129b,0xfb31621901a31619,0xa962194311b62190,0x465a1b96243113d,0x361b962070d31a96,0x962003d31a96070d,0x2a1a94a6243108da,0xf616020d3614a624,0x204128da96204701,0xa9e4d62086d61a96,0x4d64361a9da62461,0x42a1a92962042a14,0xa980d62043d9a962,0xa962431a9da62431,0x620fb31a96201a31,0x311ba96243129ea9,0x1f620128d5ce524,0x128d42e6204128d8,0xe623a05dd316204,0x8c690d16208c311,0x1901f620361b5d62,0xb9603b690d152043,0x6036124d504690d1,0x4361e4e6d4e04361,0x614b6206dd314b60,0x62072e316b6f1d03,0x31a01f6041d3616b,0x16c604361cfd6204,0x603b36180d64c036,0x43612b6059436d9,0x461da659471d315,0xf61504613cda6f9d,0x6fd71d316059a00,0x61b96020d3612962,0x160471d2a61601a3,0x71d3616091d71d36,0xb960471d2a15020d,0x61b01f606fd71d31,0xf606fd71d3616043,0xd2a615071d361c01,0x96203197d19d6020,0x431da6cc03119db,0xd6a5cc0a8d4316cc,0x60bfd431da603124,0x31b47d6204147d3c,0xda62045a147d6204,0xb3d045a162b3d431,0x160e62b3d4311b62,0x2d1b4e2962028e3,0x1da6204302dd9623,0x24302d11b624302d,0x4d129620d4d1b5d5,0x520d4d180d523a0d,0x31b00f62f0d0d4d1,0x1d52045a1c1d6204,0x91c1d54e6201b5dc,0x62041c1db00f6203,0x3f4e5201a1c1d29,0x9e162031d01f523a,0x390d13bd6203936,0x5d62031b5de01f62,0x5d011f62031f01fb,0x3111f1b5d62031b,0x5d62031b5d211f62,0x1b5d29620311f31b,0xd6208c9a17d16203,0xc327d16208c9a160,0x52f0d031c00f6208,0x43411f162031c00f,35474615674400]
theorem s9_l_5_10 : LevelN true s9_T 5 s9_d_5_10 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 484 [0x512f811f660d862f,0x1f34d34d60612f1a,0xd11f201f712f1ace,0xc62f46da62f962f1,0xe62f8e1f081fd62f,0x72fe62ff62f2a46d,0x2ff62f962f172f40,0x72f4041a62f46d27,0x172f832f1f9812f0,0xde1f910f372f44d4,0x24644d4572f472f2,0x772f2ee1f69672f,0xd772f672f372f392,0xf472f42c1f372f25,0xf472f972f572f872,0xdb72fa72f972f872,0x72f342fb0d195db0,0x72fc72f962f442fc,0x2f5d12fa62f542fd,0xfe5df72fa5d46de7,0x9182f642f082fe12,0x62f742ff72f282fd,0x62fc01f382ff12fc,0x82f482f942f022fd,0x6d122fe21f682f5,0x2fbae62f222f461f,0xf782f2f62fd42fa1,0x1482f152f052fc72,0x352f682f252f582f,0xf752f322ff21f36d,0xf852f932f492b072,0xf272f952fd72f172,0xf20c12f2a52f0e72,0x82f3949982f6b882,0x1fd01f18a301f6ba,0xfcb1f5c82fb82ff1,0x92ff82f5e82f1d82,0x9292ff32f5192f00,0xab592f492f392f56,0xe82fd82f49692f6b,0x892f792f392f092f,0xa92f992fb0dba5ba,0xd92fdb1fc92fb92f,0x2f0a2ff92f39e92f,0x2f4a2f3a2f2a2f1a,0xd7a2f6a2ff72f55a,0xaa2f9a2f8a2f3904,0x92fda2fca2fba2f5,0xfa2fea2f64dc32f2,0xba1b2f0b2f3c1fab,0x4b2fba493b2f2b2f,0xeb1f0b82f4915b2f,0x4d82f6b2f1c82f43,0xb2f4957b2f396b2f,0xf20ba2fe82f8b2f7,0x2020292fda2f4ca2,0xfab2f0319b2ff82f,0x192f4399b2f2092,0x2f49ab2f1bb2f394,0x2fea2f392fcb2fbb,0x592f43b2f492f2fa,0xf249982f4249882f,0x4b2f792feb2f4db2,0x882f2b0c2f4fb2f2,0x4c2f3c2f2c2f1c2f,0x992f5b2f892f5c2f,0x400b2f1b20a92f20,0x34b1f0956d601b2f,0x8c2f7c2f7b1f026d,0x96b52f26d56d7c2f,0xf522f9a422f08204,0xc2f1ac2f69c2f622,0x2f0dc2fcc2fac2fb,0xdc2fec2f1cc2f3dc,0xf12b5d1014124130,0xf3b10d2f0fc2fec2,88681947602288322,0x3baa2d2f9bc5d3b3,0x1b862f0a0d502d2f,0x60d3b56d14040204,0xf3d2ff0d0462f3b3,0x62ff0d0304f0d3d2,0x3614d2f024d2f126,0x410103030301070,262915]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_11 : List (List Nat) := decS s9_W 250 [0x90dd9620490d13c6,0x16204aa90d162043,0x42a90d162043d00f,0x6c6201d03124d620,0x3a031d9e6203124d,0x1f6203124d511f62,0x4312b6203124d61,0x3aa1622d043d953a,0x2042ad00f1622d04,0x43129620431711f6,0xd622d04311b6d4e0,0x3129e4e60435a139,0x9d162043811f1604,0x4d9d13c62041d3d,0xd14b620393d1d162,0x162039d1d15203d1,0xf04d1d16204d1d7c,0x6204d1d160d62911,0xd1d14b5204d1d1a9,0xd315f1d041d31520,0x6f1d0314b2962049,0x1a31296f1d0435a1,0x1607ce431296f1d0,0x3164d62049d41d3,0x9620431b64d62f0d,0x4aae3d162043e3dd,0x1f162045ae3d1620,0x41d431da62043a1,0xfdd14b6041d42a15,0x6c52f0d0316c6203,0x20c93edd162f0d31,0x9a16c62049d316c6,0xc80d6209a16c5203,0x162316c80d520316,0x9a160d6203b9a17d,0xd6203b327d16203b,0x31e00f62049d3180,0xf162049a13c6204,0x62049a5a162043f0,0xa1b11f62cce049a1,0x620415ad60d62049,0x7d160d62049a185e,0x6209a17d10b62041,0xa160d62049a1600f,0x49a1e00f62067d9,0x1f162049af00f162,0x20431d11f62043c1,0x7d10b620431e11f6,0xc620c93fdd162032,0x11f04316203fdd1e,0x6d162043021f162f,0x466d13c62f9d046,0xfda620e2d31da62,0x31110fda6204301,0xbda62043210fda62,0xa6201a31da620431,0x435a1da60431b29d,0x29da601a3129da60,0xd604312bda60fb31,0x4e1da6204310f1aa,0xa60430e31da62431,0x431da620121f31d,0x620466d1410f6e7d,0xd31da60510f431da,0xab6043aa1da620a1,0x2f9d04ab52f9d041,0x610f3c62041221f5,0x6204710f13c62041,0x43d93c62043182e,0x3f4e5204aa13c62,0x2b62031321f520ad,0x9604312b50ad0431,0x1a3129b9604312b2,0xd9296790591a3160,0x6059fb311b605943,0xa4d312b62043b6d1,0x92b605943aad9620,0xd6043d92b505943d,0x381d2b605943aa81,0x31604381d2b50594,0x43aa12b67905930d,0x87d605930d3aa160,0x59a4d3160593aa1,0x2b6059a4d312b679,0xa4d312b6059ccd31,0x2b604312b91e6790,0x312b82e60431810f,0x12b6043b6d12b604,0x60a4d312b50a4d43,0xd312b504312b421f,0x2b624312b82e60cc,0x2a4d312b5243b6d1,0xd3d952030d3aad96,0x29620435ad962030,0x6201a3d95201a3d9,0xd3d952098d3d953d,0x96261d043d962098,0x43a7dd962b7e043d,0xd9520a1d3d9bc620,0x5b043d9bc620a1d3,0x81d52030d3aa81d6,0x30d3aa1b962030d3,0xa3aa16204aa5a160,0x3d62098d3aa16201,0xd31fbd62030d315,0x62030d62eaa16203,0xa184e6030d0a3aa1,0x203187d4a6030d3a,0x10f2962070d3aa16,0x4342d1b29604318,0x42d2960435a142d6,0x483d12b29601a31,0xd129b960483d12b5,0x6020d2a129501a83,0x42a12b5042a12b29,0x5a1601a2a129b960,0xb6201a32a162042a,0x52042aab52042a1a,0x42ab6d1620e2d2a1,0x2a15201a2a129620,0x5091d312b296201a,0xd3129b96091d312b,0x2962091d35a160a4,0x20d312b5020d312b,0x5a16049d3129b960,0x2049d312962020d3,0x312bb96201a312b6,0xc60a4d312bb9601a,0x4311b2b604312bb,0x35a12b604312b4a6,0x12b601a312b29604,0xcd601a312b501a43,0xfb312b29604312b4,0x12991e60fb312b50,0x960a4d312b296043,0x129b1e60ccd312b2,0xd60a1d3129b96043,0xd3129b9604312940,0xb9601a314ab96070,0x1a35a1b960fb314a,0x521f60fb35a1b960,0xb621a312b5043129,0x59d148d62070d311,0xb620431b910f6204,0x45a148d620b8e311,0x48d620431b05e620,0x1a31b05e6201a31,0xbd3d620fb3148d62,0x4f6e137d60fb311,0x5ed620311b621f62,0x469d311b624311b,0x11b6204148da10f6,0x459d113d6097e43,0x113d6201a3113d62,0xd6204721f1520fb3,0x45a7ad52045a17a,0xc0e162045ac0e162,2103898]
theorem s9_l_5_11 : LevelN true s9_T 5 s9_d_5_11 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 250 [0x6d2f5d2f10124272,0x8d2fc4d0097d2f30,74594842461982729,0xad2f09a0909a3009,0x2f6d2fbd2f009009,0xd2fcd2f3b0610fbd,0x1fd5d3012009204c,0xfdd2f0309bd22f48,0x2d2ffd2fd5d9bed2,0xfaa31e2fdd2f0e2f,0x40360fd2f2e2fed2,0x30360f309c0f3040,0x6d08b2066d404040,0x249244e2f494e2f6,0xd8b01d01d0a02404,0xe2fa0d7e2f66d001,0xbe2f0ae2f499e2f8,0xce2fce2fc91f9e2f,0xe2f0aae2f6b2f41b,0x1bee2f0de2fbe2f8,0x2f0a1f2f0f2ffe2f,0x2f2f02040a0f2ffe,0x2f581f07e22f0a1f,0xf2f057032f1a1ff2,0xa1f3f2f132f681f3,0x4f2f09e2f69232f3,0xf2f035f2f5f2f014,0x8f2f26f2f07f2f26,0xf2f9f2faf2f9f2f0,0xf05f0f20d20d2028,0x1d0a0a00a0902bf2,0xf56d8f2f11d00a21,0x7f2f11d0a9f2f6f2,0xbef2fdf2f11daf2f,0x2f11d0a01d01d0a1,0x2f003fff2f4c1fdf,0x3f66d003fff2fef,0x4d54d4103f950f11,5]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5_12 : List (List Nat) := decS s9_W 3 [0x21f31520435a00d6,580214662980104]
theorem s9_l_5_12 : LevelN true s9_T 5 s9_d_5_12 := stepQ (nl := 714) (nx := s9_x_4) (decH s9_P_5 1 [4]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_d_5 : List (List Nat) := ((((((((((((s9_d_5_0 ++ s9_d_5_1) ++ s9_d_5_2) ++ s9_d_5_3) ++ s9_d_5_4) ++ s9_d_5_5) ++ s9_d_5_6) ++ s9_d_5_7) ++ s9_d_5_8) ++ s9_d_5_9) ++ s9_d_5_10) ++ s9_d_5_11) ++ s9_d_5_12)
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s9_l_5_0 s9_l_5_1) s9_l_5_2) s9_l_5_3) s9_l_5_4) s9_l_5_5) s9_l_5_6) s9_l_5_7) s9_l_5_8) s9_l_5_9) s9_l_5_10) s9_l_5_11) s9_l_5_12)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 3003 = s9_d_5.length := by decide +kernel
set_option maxRecDepth 16384 in
def s9_P_6 : List (List Nat) := [[0,2,1,3,4,5,9,17,16,19,12,23,13,25,18,22],[26,28,20,32,8,31,36,29,33,30,35,39,6,37,10,41],[42,46,40,43,14,34,122,78,1712,45,570,174,1690,1691,1711,1990],[11,571,1727,2115,2504,86,128,139,430,431,1005,1607,2920,113,135,157],[208,216,278,15,454,458,463,761,1197,1472,1608,1716,1724,1725,1726,2921],[115,129,209,273,275,280,426,446,448,469,502,553,567,568,609,615],[634,859,1057,1064,1154,1473,1684,1686,1695,1696,1703,1729,1753,1989,2054,2078],[2137,2142,2143,44,2236,2258,2473,2474,2502,2521,38,2837,2923,59,60,71],[101,106,131,133,134,138,141,142,160,170,180,183,184,185,186,187],[262,322,356,417,419,443,447,450,451,452,455,457,460,461,464,465],[466,467,468,472,649,795,825,850,949,1103,1152,1155,1181,1202,1248,1339],[1378,1381,48,1692,1693,1694,1715,1719,1722,1723,1737,1784,1941,2123,2124,2131],[2264,2296,2357,2489,2491,2695,2922,61,81,82,84,88,102,112,130,132],[137,140,143,149,153,181,182,188,189,191,197,198,207,224,226,228],[229,230,231,232,236,237,246,255,259,260,264,268,270,284,286,295],[307,308,311,315,316,317,361,394,397,416,420,24,423,432,435,436],[438,439,440,441,442,473,503,504,513,515,555,556,559,562,584,586],[608,614,626,627,631,635,636,638,643,644,645,647,650,651,652,653],[654,658,659,660,661,662,664,671,684,687,709,711,734,735,736,749],[750,757,765,766,794,797,799,823,826,827,851,883,884,888,891,892],[922,925,936,937,938,946,947,948,979,996,997,998,1000,1001,1004,1006],[1008,1009,1010,1025,1028,1034,1038,1040,1042,1051,1052,1054,1055,1056,1059,1078],[1086,1094,1095,1096,1097,1112,1123,1126,1129,1151,1157,1160,1176,1182,1183,1184],[1193,1209,1210,1211,1212,1214,1229,1258,1266,1324,1333,1334,1347,1348,1375,1376],[1382,1383,1386,1396,1397,1398,1418,1423,1427,1436,1470,1471,1511,1512,1513,1535],[1545,1570,1601,1604,1606,1624,1631,1632,1650,1651,50,1687,1688,1689,1704,1705],[1706,1707,1708,1720,1721,1746,1755,1793,1837,1840,1844,1846,1847,1871,1906,1911],[1949,1950,1954,1957,1984,1994,2008,2013,2055,2059,2079,2081,2108,2130,2141,2145],[2148,2183,2212,2222,2223,2224,47,2234,2235,2240,2241,2242,2257,2268,2298,2312],[2326,2327,2335,2339,2355,2366,2369,2374,2382,2385,2393,2408,2470,2484,2487,2517],[2573,2701,2745,2760,2771,2812,2821,2872,2892,2924,2968]]
def s9_d_6_0 : List (List Nat) := decS s9_W 250 [0x1a21f62921f04316,0xf62b21f043162043,0x31b10f620431c21,0xea7204319c8a723a,0x4389ea62043899c,0x99c72041899c7b72,0x82d318962082d318,0xd72043189c10f720,0x31bb9c7204318945,0x57204319c05d7204,0x1899c6a72041899c,0xc7b620439cea6204,0x2082d4319c720419,0x9c7dd62082d319c6,0x10f620317dd52031,0xfd204319c720431c,0x45d6204319c45d77,0x562e90419c620431,0x72043619c720419c,0x4319c7204319c6a,0xec74c204319c723a,0x9204319c7204319c,0x4376204319c2977,0x7206d0594317206d,0x431b9779206d0431,0x206d0431297206d0,0x8b898a72b6e04316,0x8a720438b8962043,0x318985d72049b189,0xa7252d0431897204,0x318a05d720431bb8,0x6a720437898a7204,0x438b8a62041898a,0xb18a620439b18a72,0x20d21f4318a72049,0x85d7204318ae21f7,0x2043185d6204318a,0xab2e7b8d204318a7,0x52d04318a7204318,0x4378a6252d043162,0x18a720430918a720,0x7204318a6a720436,0x314b8a723a04318a,0x8a74c204318a7204,0x594318a720431ec,0x8ab9779204318a72,0x620431298a720431,0x414ad5620431ace,0xd29779204314ad72,0x4389bb7a7204314a,0x89bb72043897a620,0x51d318962051d31,0xf2d7261d04318972,0x43789bb72043189,0xbb7a6204189bb572,0xd62051d31bb62043,0x203135d52031bb35,0x4316261d0431bb7,0x620431bbf2d7261d,0x20437bb620431f2d,0x41bb62043091bb7,0xbb5620431bb572e9,0xf620f21f43162041,0x4396d89620431031,0x8972c6d043189720,0x378905d72092e431,0x16204189505d7204,0x2092e43162c6d043,0x505d7204309105d7,0xf625fd0431620431,0x437dbd620431131,0x430c762041dbd562,0x97b620473d789620,0x2016d43789720478,0x9d0d721d20437897,0x6204db7896204378,0x309789620478911d,0x789562e904789624,0x7895520478956243,0x4789620436789724,0x620437896a775d20,0xa04378972047896a,0x9ec74c2043789723,0x7920437897204378,0x3789b96792437896,0x1896204378929724,0x20db1894b6226d04,0x8911d6204d041896,0x20430989ea723a01,0x918972040918957,0x9720c93189620c93,0x43189ca720437c18,0x895204091896a720,0xe9059418972065d1,0x9b97792e90418972,0x9041892972e90418,0x894a70418974d52e,0x72dc043189720431,0x418956a720461895,0x189572048b895620,0x4189554d72046d4,0x1895720418954a72,0x2041895eb7b1d204,0x4189572dc0418957,0x572041894b5723a0,0x4189ec574c204189,0x8957205941895720,0x2041895b97792041,0x6897a72041892957,0x9620393618972043,0x1904318972039318,0x618972043189a972,0x50436189b9705943,0x4189e4d62086d189,0x18972cc043189720,0x9431896a720a6d43,0x896a62cc04189605,0x9620431d6e605941,0x490d1896204393d8,0xf6222d043189720,0x4e3d189620431d1,0x5ad62041d4318972,0x972049a189620431,0x18980d72038d4318,0x2231f05943172043,0x1aad72043189aad7,0x720431aad6205943,0x893c72f9d0594189,0x205941893c720431,0x31892972041893c6,0x7790594318970594,0x3153d6204318953d,0x18972043d9896204,0x43189ebd72043aa,0x2a189720431ebd62,0x8962042a18962043,0x318929b972091d31,0x29720431dce29704,0x318937d72043137d,0x92972043137d6204,0x20431b89620431b8,0x929720459d189297,0x435a18972045a18,0x1892972045a18962,0x97201a31896201a3,0xad0431720fb31892,0x62bad0431297792b,0xad043172331f0431,0xd0431e10f7431f2b,0x15620431e10f62ba,0xece58d31620458d,0x7e52058d3107e62,0x17204531f3162031,0x31dfd7fce20458d3,0x720431dfd620458d,0xd312977920458d31,0xf10f059431620458,139101946646]
theorem s9_l_6_0 : LevelN true s9_T 6 s9_d_6_0 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 1759 [0x401010102020202,0xba30f930f830f202,0x30fe7d53d43d2127,0x30fa30f830fe30f9,0x41f30f23830f214e,0x4240ff9140f040f,0x440f340f37907903,0x640f2540f3032930,0xf43d840f63d10791,0x40f53d2340f0f30,0x40f0140fe7d20791,0xfaa18912940f124,0xf10a121aab40f1a4,0x2141213c40f12a40,0x41ea491021d40f01,0x310c40f940f15103,0x35d91d40f3b40f0,0xf14121f40f5d931,0xf40f119189121505,0x8d2f7d3032930189,0x32350463d210510,0x903030118d350f01,0x28d750f2cb550f06,0x50f1950f215a2103,0xfb50f2c50f6b50fa,0xff50fe50f2080d50,0x60f260f160f21060,0xf30802950f050233,0x273d125a460f2d50,0x60f792460f38d121,0xff90860f3f901047,0xf83d3073d103960,0x30f90d60fc60f2b6,0x2860f0f60fe60f29,0x60f038d20f95a27b,0xd21270f4c2148d29,0x70f2328970d28948,0x770f670f023570f4,0x3970f4cc60f2870f,0x970f7da38303457,0xf0e60fc70fb70f3,0xae70fd70f3270fd7,0x2170d2f70f302357,0x80d121db21e70fda,0x93d58d83d2303032,0x3da3d2350305068d,0x3278d880f5c303b,0xb203f70f0060f303,0x3188deba50fc3dd,0x24398de3dd3d2302,0xf12050f1090f2101,0xf750f01190f2090,0x390f550f1190f229,0x2383d21ba2490f02,0x540f42490f020a8d,0x90f4690f203b60f2,0xf2020c60f640f207,0x21020a90fb8d890,0x90f0b8db90fd60f1,0xa8d0c90f21890f26,0x90fb90fa90f2790f,0x3d50f90f5e90f6cc,0xf2a0f1a0f301a3f,0xf303434a0f531a3a,0x8a0f27a0f6a0f5a0,0x35a0f1a0ff90f020,0xf80ba0f204d9a0f1,0xb0ffa0f2bda0fca0,0xf026c82030320200,0x2b0f1b0f36a0f2a0,0xb0f1a912010301a9,0xf06cda2b14d04d33,0xaca0f9a0f7a0f3a0,0x24d0d8dc8d21b0fd,72731411278517069,0x32924d1fa0f2403,0x52920234d5154525,0xd10b0f2473d01030,0xf3d02e8d29101244,0xa0f18a0f194a0f29,0xd54d2923b0f2b0fb,0xf8d50563d2020264,0xf23279e60f840f0,0xf1f92170c0f09deb,0x109dba1c0ff92f60,0x97f92c0f21eb0fba,0xc0f21c0f0c0ff8d2,0x272794c0f3c0f02,0x9d43d03c0f107901,0xf214c0f297129d1,0x4123039c0f8c0f7c,0xf2b92ac0f3123012,0xfbc0f2ba8c0f7c0,0x120ec0f210dc0fcc,0xd121dc0fcc0f2292,0xc8d2190d27c12539,0x23d0f025a12d0f21,0xfd8d205a1214d0f,0xd0f6d0f1215d0fbc,0xf2da09d0f8c39d27,0x21cd0f520bd0fad0,81098676023185648,0xd2121201020fd0f1,0x134d49d20215a124,0xf0159d5a11e0f25a,0x12144d21201213e0,0x4d25a212079d69d2,0xaa9d99d189dcc0f5,0xf01ae0f09e0f1215,0xf64dc90f25a21be0,0xf1217d0fdc0f2c0,0x2bac9db9d2cd0f9d,0x10f0f2fe0f01ee0f,0xf0f11f0f0120269d,0x9079d49d205ba202,72623082572812043,0xd9d25f0f89d1201,0x208f0f127f0fb9d,0x9d59db928cdb6c9d,0x4d0f2020db90d109,0xf129f0f0b915d0f,0xf202da01010102af,0xf02a9d50cf0fbf0,0x20df0f42040404ed,0x42010fd0f1020410,0xf0f53d120410df0f,0xd0a2e9d153d212e,0xd2142e9d1ef0f28,0x1001fe9d4119d238,0x3790790304240ff9,0x9de7d0792101f29d,0x11e0f02101f001f4,0x59d20adf9d201f0,0xf2474d2f9d02501f,0x24901f1ad201701,73313302778994930,0xa8d2290a01ff90f9,0x90d01f2adb01f69d,0xd0f01f3adf8d292f,0x2011f179d2a01f38,0xa0d2125a1ec0fe8d,0x1fb0d209e0f4211f,0x1ae0f72ad511f41,0x911fc0d711f2129c,0xbe0fa11f011f03ad,0x89d2a0d401a11f01,0xad4d11f4ad01b11f,0x1701f0c9d40b9d25,0xf11f99d2c0d190f0,0xd2010021f9c201f,0x1f03a9d221f121fb,0x7d420321f2023232,0x1f4fe0f20358d2f,0xf0f202093d08d20b,0x202421f02adb8d0,0x1f202d01f68d1021,0x1020121f0f020142,0xad009d5257902f0f,0x1ff921f92142793,0xf521f4f0f025212f,0x6ad821f6ad6ad621,0xd43032409401021,0x40b11f20923a3d2a,0x242045f0f243b3d2,0x10a21f203921f234,0x210431241303209,0x21f2c21f03b21f23,0x9d25ce21f104040d,0x78d218d042405add,0x210404ad47f0f040,0x131f5c031f21f21f,0x1f98f0f044ad231f,0x302030497ad12149,72341403614118224,0x1b50f08ad1313121,0x3904631f531f0f9d,0x90238204831f09ad,0xfcb02c0d0ad08c3,0x1f0202290fc3dc5,0x1049f0f631ff11f5,0x19c74d010121010,0xaf0f1010ebe50f1,0x101088df50f10102,0x79931f531f0021f4,0xad575badaad2a31f,0xb0d1ad30102307c,0x141f041ff31fe31f,0xf5d3d160f0584d23,0x21f901f02441f341,0x1f7932479e31f231,0x798ad641f541f2f3,0x503e3d260f037957,0xf3931f8ad0bf0f79,0x41f4041fc9aada31,0xf98d360f28d40405,0xf4c9cf0f04303390,0x41f141fbad230221,0x2841f43012741f46,0x152941f31317a130,0x6303457162841f43,0xaa41f1191892173,0xf01243b41f121191,0x103410ea14902c41,0xf5031b41f02d41f3,0x31035d91c41f3a41,0x6902e41f1a41f5d9,4526693717001808]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_1 : List (List Nat) := decS s9_W 250 [0xf4d15620431731f6,0xd62088df4d316204,0x317bd520f4d317b,0x3162c5d04f4d3172,0x4f4d31c8d72c5d04,0x4d31620431c8d620,0x604f4d31b960594f,0x72d54a72041831f5,0x7204172d5eb72041,0x2d295779204172d5,0x62cc04172d620417,0xf043160594172d6a,0xc6204372dda62931,0x413e316204172d3,0xa31f62043d972d62,0x62042a172d620431,0x45a172d6204310de,0x20f620431b31f620,0x6204311de6204310,0x9431ffd72041ffd5,0xf520431ffd297205,0x3a03115e62041120,0x315721ad04309172,0xad04323e1721ad04,0x43617204323e1621,0x21ad059431721ad0,0x431721ad0431297,0x20f0431621ad220f,0x431520431c31f622,0x2de647e0431520e0,0x623a031b4d620431,0x20fb4d720431d31f,0x20431320f6204313,0xb4dfa6203db1b4d6,0xb6204361b4d72031,0x2031b4d62031b4d6,0xd2972031b4dba64c,0xe31f0431620431b4,0x420f620431f31f62,0xe2043091723a031,0x33e1600e20431570,0x1600e05943162043,0x43117e620041f43,0xf43162141f043162,0x72031cadfa620241,0x1cad572043091cad,0xd623a031cad62043,0x6d0312c6059431ca,0x2cfa72012cfa5622,0x312cfa297205931,0xe31620427e309172,0x72040912c5720427,0x7c12c720c930912c,0xc7204312cca72043,0x30912c723a030912,0xf720431341f64c20,0x2c554d7204315020,0xc7204312c4a72031,0x4612c572dc04312,0x12c5723a0312c572,0x620443e36174c203,0x393612c720443e31,0xca9721904312c720,0x23a03612c7204312,0xd12c605943612c7,0x723a059312c72039,0x9a12c623a0312c29,0xc80d6209a12c5203,0x72f0d0312c620312,0x43162520f059431,0x7204312c3c72520f,0x2c29720ad059312c,0x43137e297059431,0x5a12c72043137e62,0x5201a312c2972043,0x541f43162041441f,0x431620431641f620,0x720431741f624de0,0x1a3d57204091a3d5,0x72190431a3d72046,0x31a3d620431a9a3d,0x72043a3dda62f0d0,0xa1a3d720431a3d3c,0x872043788a720435,0x720439b7620439b7,0x4d43787204378d0e,0x7872043784bd720c,0x204378bc72041bd3,0xc204378720437bc6,0x4378720437832d75,0x378725b0437625b0,0x20437e0e872016d4,0x7d0d8721d2043787,0xa872043db7872043,0x862430978620437f,0x6a72043678724375,0x87248c3786204378,0x204376b8723a0437,0x43b378724376b86,0x378ba74c20437872,0x378720437ec87204,0xb967924378679204,0xa620437298724378,0x62082d317620437e,0x431745d7203177dd,0x19c720473d19c620,0xd204319c72016d43,0x9c7204319cd0d721,0x724179c562043497,0x473d31779243179c,0x20473d3497721d20,0x3d61772473d09176,0xed620a6e31762047,0x20469d3177203176,0x31741e60469d3176,0x4d6792473d317704,0x2047ed3177204373,0x3168d720417b68d6,0x4349768d721d204,0x1768d7241768d562,0x720431773e779243,0x4317b72016d4317b,0x20431d0d7b721d20,0x77bfa720434977b7,0x7b72409177b62041,0x79243177b7204617,0x73e7204317b841f7,0x2043173e6204317b,0x1f16204317b941f7,0x620fc417b62043a4,0x40917b620417bfa,0x3617b720417b1c62,0x7b6a7204617b6204,0x720417ba0d620431,0x4317b723a04317b,0x7b7204317bec74c2,0x4317b2977920431,0x41f17620437e9e62,0xe620417120f6204b,0xd4349772016d3115,0x7720438fd1772016,0xd431757216d43091,0x177216d8c3176216,0x97e431772016d3b3,0x431772043764d620,0x2031e0e9dd6207de,0xdd6b620434979dd7,0x203179ddba723179,0x437da62031e0e4b6,0xd621d0431d3d620,0x3497d3d70431d3dd,0xda6794317d3d6204,0x431c41f62043d3d,0xd3d6a604361d3d62,0x96790431d3d60431,70374354]
theorem s9_l_6_1 : LevelN true s9_T 6 s9_d_6_1 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 1586 [0x9101210105050450,0x151f1051f19f41f2,0x1f401a12351f251f,0x51f551f451f303f4,0x851f751f051f5046,0x51f0151f6951f020,0x2ba51f80313751f4,0x21631b51f3130306,0x3851f551f251f160,0x51f1a912010301a9,0xb51f13231058a33,0x8910651f10120602,0xf089c51f11941892,0x5f51f2e51f624d51,0x261f02161f061f61,0x1015050505050524,0x4d51031f90361f10,0x61f010313561fea9,0x661f06313f912513,0x105604761f0061f6,0x90e41f741f390390,0x10101010161f3903,0x1f57952023579010,0x21079841f5795126,0x2303209212301241,0x203dad21861f3045,0x1f2030921dad2121,0xb61f9914020923a6,0x209209c61f209020,0x61f230324d61f209,0x9303e61f093009c,0x303045030503030,0xf61f121032120202,0x1030150101091304,72990187214376969,0x1231201212010141,0x1200930f61f5071f,0x90090201010b61f,0xf371f271f171f0c9,0x2020671f2571f471,0x771f310101020090,0xf971f871f0100902,0x104c71f0b71f1a71,0x1f0b71f2a71fd71f,74344540104237031,0xf04281f181f2a71f,0x32320202081f081,0x10303203010381f5,0x3034381f2dad3030,0x30303030303481f0,0x381f212102040120,0x9681f0094581f234,0x930320a681f20a20,0x2092191681f20920,0x90781f090090191,0x81f881f009209040,0x61f2091090320929,0xf30090400901eadc,0xf192dadb81f04971,0xfad009ead1212c81,0xab81f230090e81f4,0x1f20092f81f09101,0x1f09009023009009,0xc81f04009291f219,0x91f0491f391f4209,0x481f21240291f230,0x400903491fead204,0x981f2fad4171f042,0x4591f271f040e81f,0xffad0c9791f0691f,0x1f671f2371f04891,0x9102a91f09302099,0x91f0581fa61f5400,0xc91fc9b91f00903b,0x95b91f00904092,0xd91f032020200904,0x2e91f42404010102,0x23030303f91f0303,0x30303020303e91f,0xd70d23053010303,0x1fa4d270d10bd7b7,0x1f2bd11bd2b4d12a,0xa1f0b93bd06a1f5a,0x1fba1fdad0d9a1f8,0xcfb0acd0dda1fca,0x94bd0b9d0d0b90ac,0xd6bd5bd2b1f1b1fb,0x9bd08bd7bd5b1fa4,0x9d0dc4dbbd0acabd,0xb1fb90b91b1f010b,0x1e0d210db1fcb1f2,0xd0bd15ad4d05bdfb,0xf0de0d106bd0cb4,0xe4d11c1f7bda4dda,0xbc5c1ff0d05df4d,0xbd015d10b10f28bd,72668717348206866,0x1fcc9bd025d18c1f,0xcec1f45d10135dbc,0xbddb01b9bbdabd0d,0x55d0b91b90b94bd1,0xdb910175d065d1ac,0x1d7b17b95d85d0c4,0xbd2a5d7d1f16d1f0,0x1f123a40f1410a1c,0xd1f10abd1f1213ad,0x201202101dd1f2c,0x1f1b40f52001d202,0x15140e1f12fd1fed,0x1fcb50ad1f7d1f23,0xbd1f01d0322e1f1e,0x4e1f3e1fcbed1f02,0xf1cd1f0b1a5d8912,0xdd1fcbd3e1f89fd1,0xf3939d24e1f5e1f0,0x92088e1f7e1f06e1,0xfae1f9e1f07cc8d3,0x21de1f0ce1f5abe1,0x8d129ee1f129e1f1,0x210290fe1fae1fc,0xe1f121202012d0f2,0x810f1f2be1f1237,0x18ce1f27c318e1f3,0x3f1f232f1f121f1f,0x1013d0f21024f1f1,0xf1f2de1f090d4d0f,0x1212081f1f0f1f05,0x1f51ebd2dbd1211d,0x1faf1f011d13109f,0x9f1f120e1f1099bf,0xd0df1f391e1fcf1f,0xfef1f39af1f07b11,0xbf1fdbd2ee1f1ff1,0xfebd2ef1f1df1f21,0xda82ff1f1cf1f002,0x5202f12fbd18099,0xf502f103402f0cd2,0xcd0fbd5a0da2602,0x1902f802f702fd8d,0x2902189702f18912,0x10dba02f802fd8d1,0xf2902f5d0fcf1f07,0x2f502f01202fb02,0x3763034571d02f2c,0x17a1402fe02f2317,0x2f12aa121aa1513,0x12aa2aa2aa2012ff,0xaa189189189aa212,0xf12050f212f1112f,0xf2512f103412f312,0x2f291013a2101d02,0x12f1812f712faa61,0xf231012b12fa12f9,0xf121022912129c12,0xf12faa1e12f03d12,0xd20710aa30aa0132,0x2f2023022f412f0c,72340172840251154,0x401010101204121,0x2f422f0201322f99,0x22f26d0f1202f252,0xf99202622f17d0f6,0x1822f422f010722,0x2f21db10f10522f3,0x2cd991cd10199a2,74763642211520771,0xd22f21d01021322f,0xcd21010722f1e22f,0x2f2cd03822f02101,0xb9ac1010b61f21e2,0x1013cd01013131ac,0x90b906a1501032f0,0x101132f013cd010b,0x301f931513101010,0xd1301238a313f951,0x32f010102015104c,111235091]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_2 : List (List Nat) := decS s9_W 240 [0x43d97621d0434976,0x75721d2430917720,0x43c7d17721d2431,0x204309172043d952,0x5721d2e90431721d,0x204311c721d20431,0x43162043c7d1621d,0x6204342d7621d059,0x452e176204d41f17,0xd3176203ce317620,0x60431d0df5d6203e,0x20452e15204352e1,0x4361f5d6203ed315,0xdbc7043129f5d60,0x204317d7d720437d,0x31762023d317d0d7,0x317eadd0d72023d,0x97d0d720317ead62,0x7043497d0d620434,0x7d0d572430917d0d,0xd64317d0db962431,0x23d31d0d620431d7,0xad52031eadd0d620,0x2043091d0d72031e,0x31d0d620431d0d57,0xc70431d0db960594,0x43497bb72043497b,0xad6204349783e720,0x7295d0437620437f,0x3497fa720fc43497,0x9762043094977204,0x2e90434977243094,0x4349756204349757,0x6497720434971c72,0x76a6043649762043,0x2043497a0d704349,0x4974b723a0434977,0xba6043b349762043,0x2059434977043497,0x9434975790434976,0x9729620434972977,0x77204bce31770434,0x431e41f6226d0431,0xbd620431f41f620,0x1762fc4175620437,0x724317a5d62a2d43,0xa43176200a4317,0x417fa57043175bd6,0x51f162417fa5620,0xe620431151f62043,0x204d4317620437f9,0xc9317624f3d3176,0x4317ca7203170b62,0x3091772409175620,0x97792430917723a4,0x43097ea624309172,0x91762c943091772,0xb52309170b62c93,0xa7ac243091772317,0x436091772430917c,0x917724309176a72,0x72430917ec74c243,0x65d31762e904617,0x9431772031731d62,0x1762cb043177792e,0xa70431774d6cb043,0x724171c562043174,0x23a4317572046175,0x3172957792431757,0x7554d7243758a624,0xeb72431754a72431,0x5624361757243175,0x562431756a724617,0x4c24317572417a0d,0xb0d317724317ec57,0x17779243171c7204,0x463d361720463d3,0x61b2d720463d3162,0xbb720431b2d62043,0x6203936177204367,0x203617f972039317,0x1943617720317f96,0x9431762190431772,0x17a96243617a9721,0x251f643617b96243,0x620431351f620431,0x86d31762043620f7,0x4317620317f0e620,0xe7724317e4d620ed,0x20431d2e620431d2,0x396d7620431451f6,0xde162cc043177204,0xd6204318de62043b,0x2b3d431762043747,0xd4d417624302d176,0x7c1d520417c1d620,0x177204390d177241,0x22d04317723a03b3,0xd4317723174b6b62,0x77203174bba72041,0x63e43162063e431,0x4317720431551f62,0xc6201d43176201d0,0x20431651f6243176,0x720f6204317720f7,0x7720432cd7620431,0x62049a17620439a1,0x38d431762041701e,0x780d620431780d72,0xe620431e7e772431,0x431751f620431e7,0x431772043820f762,0x777959431762f0d0,0x6243aa1762043aa1,0x2042a17620483d17,0x20d31762091d3176,0x42a1752432a17620,0x3729bc7220d31752,0x729720435a177204,0x97201a3176201a31,0x20fb317620fb3172,0x438b8620438b88a7,0x85d72049b188a720,0x252d043187204318,0xd18a620415d188a7,0x20c4d4318a720415,0xbc8a7204318a4bd7,0x75c204318a720431,0x4318a7204318a32d,0xa724309188a725b0,0x3188ab9779243188,0x2d75c20415d31724,0x15d158720415d313,0x31872415d1586204,0x92415d318720430e,0xc862415d318b977,0x18620fcd31862043,0x51f04318620851f3,0x431862e7d0431879,0x62049b1879d7e7d0,0x43179d72049b179d,23584]
theorem s9_l_6_2 : LevelN true s9_T 6 s9_d_6_2 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 1964 [0x632f532f432f0b90,0xb98c00cd39cb0b9,0xf0231d432f41d31d,0xf241d532f9d0fdf1,0x8c1402f6e1f58932,0xb0932f18099632f0,0xc32f1b7d1f08b391,0xf0d32f39039d2502,0xf8b203108f32fe32,0x2f39242f0142f042,0x2f0236204342f004,91249573813825491,0x201202101010101,72340172838076673,0x542f020120210101,72340195419161391,98182067664465666,0xf06cd10442f942f1,0x42fb9c42fb42f2b1,0xf1502f50e42f202d,0xb42f0052ff42fad0,0x2f152f642f3c90c9,0x2f42e1f59cb1f25,0x999c9bd0f3030996,0x52f452f352fcb1fc,0x2f03c42f09909905,0x2f0db1f202db1f65,0x2ffbd0352fb90275,0xb9752f652f152ff4,0xa52f2fb952f852f0,0x52f20c852f0452f,0x52f0952fcd0f552f,0x10252f1d42f132fb,0x52f5795023037910,0xd52f3c93c905c91c,0x3242060203030504,0xa106a524c52f1030,0xd52f10332fe52f16,0x2f51d7cd0acf52f0,0x562f02462f362f26,0x962f862fba61d8cd,0xc62f0bab62fa62f0,0x62fb90b9e62fd62f,0x9cd0b90172f072ff,0x672f572f472f2acd,0x62f01d1b02bcd020,0xcd71d972f872ffbf,0x2f9e1ffb31ddcdc,0xecdd72f852f432f7,0x2f05a71d2d62f24d,0xcd282f182f082ff7,0xd07c34d5a3920ddf,0x882f2dd5a682f1d,0x72f54d8bb5d0da2,0xdd5dd4dd3dd71d0c,0x7b71df82f07dd26,0xe1f0c41d192f092f,0x62f952f532fef1f3,0x2e62fa62f64d44d5,0xdadd9dd8ddbcdacd,0x792f07b11d0cddbd,0x51d992f0ddd3dd39,0xdc92fb92fa92f0ba,0xfbdedde92fd92f9d,0x1a2f0a2f802fae1f,0x5a2f4a2f3a2f2a2f,0x8dd1ddfcd6a2fb5d,0xa2f0ba7a2fadd4dd,0xba61d9a2fbdd0dd8,0xffddcdd0ba2faa2f,0xb2f0edea2f21dda2,0x2b2f1b2f202422f0,0x2f04b2f203b2ffdd,0x90b90b900ed202e2,0xdd5dd2ddccd0b90b,0xde1f4e1f0b95b2fd,0x96b2f0b9902fff1f,0xb2f8b2fb5d07b2fb,0x16dddcdbb2fab2f9,0x24121ed0f010dd0f,0xcd12121032991301,0xb102992cb2f12129,0xf20bacdcb2f21210,0x472f12121eb2fdb2,0x572f210210299212,0xcd303fb2f103f02f,0x299099db2f672f29,0x124012f121010c2f,0xb2f1212c2f231c2f,0x2121013c2f21299e,0xb14c2f2101e0d21,0x20bbcd21e0d20b2,0x2101010101010121,0x1201210201fd0f20,0x123112f1410a1010,0xd10a872f1213c32f,0x4d12021016c2f21e,0x12f52001d202010d,0xd1891892ed972f12,0xed11ed0b18971da5,0xc2f231dccdcbd022,0xcd09c2f8c2f2fb06,0xf2a5dac2fecd17bd,0x10a120b21cc2fbc2,0xc2f21ed10af72f12,0x82fbc2f1212121d,0x2f0201d4dec2f012,0xdc2f2fc2f182fcc,0x2f2ed282f502ecd1,0x90fcd224d10d2fec,0x9d02d2f2521d2f02,0x2f4d2f123d2f0dd4,0xd2f1dd34d129105d,0x2011e0f202102906,0x682f123e32f12120,0x2dd090d59d17d2f2,0xf308088d2f7d2f02,0x2f18882f27c31f32,0x2ad2f1239d2f128d,0xa8013e0f2101bd2f,0xd2fdbd2b5d18099d,0x54d123dd1042f21c,0x9d01dd2f4ddf0d29,0x5dd99d620db3ed18,0x2f5ed20c04ed241d,0xb4d12e2f6dda9d1e,0xc2f4e2f123e2f7dd,0xf019e0f3ed25e2f4,0xf7e2f5ed27dd6e2,0xed9e2f8e2f092fae,0xf0192fbe0f14e2f4,0x8dd2969d44d21ae2,0x10101295e2f2be2f,0xd6edce2f129f0d10,0xdd9dd64dfe2f297e,0x22f2f1f2f0b0f2fa,0xdd79d20293f2f250,0xcdd21294f2f2101b,0x2f0b26f2fb9d18ed,0x10312f5c9d0b017f,0x99cd2f792f011d13,0xd1412f8c2febd010,0x92f814d131c1f2dd,0x2f1e92fec88f2f1d,0xf02ce2f02bf2faf,0x92f1c1f2bcf2f8ee,0x603ae2f0d2f20209,0xa96c1028102f1f23,0x1a916edaed9ededd,0x7ed1a951d1201030,0xfff2f06c8f2f20ec,0xffe2f203f103f003,0xd612f9edaf2f5303,0x3f00a2f1aff2f5c,0xe4d603f0f2f503f4,0x2fa02f4fe1ff7d59,0xfe0f303099712f51,0xf99a92fe4d1a991a,0xfdd2fbe2f6d2f1d2,0x2faedbf2f59901f2,0xf703f1a2f003f081,0xf4d202f4d2f2f803,0x103f912f3022a2f0,0x701703f403f3a2f8,0x5d14a2f014d05d1,0xd31903f7d02f08d8,0x92fa03f80f0f314c,0xf30801bd2f05a2fb,0x3f6a2fa9203fa12,0x12f1a910101803f5,0x12b03f0a9c92f13b,0x21603f010303f10,0xf202102012010202,0x10201202102011f0,0xf20210210201202,0x2f3f0f099bc0102f,0x101050505045057a,0xc0bac12f63dbc050,0xc04f0f13f2f2d2fb,0x3019a2f20998a2fb,0x2121261d30124121,0x2104f2f123212ba1,0xf12312102aa2f123,0x1012024101012ba2,0x2015d2015d101020,0xd013ed05f0f1d12f,75895933497504253,0x1d10302101cd2101,0xd23c03f099ea2f02,0xc1f0b2f8c1f0ed2c,0xf25d010101210208,0x22b2f020225d1b2,0xcc01010202012101,0x9d03f2e12f0990c9,0xfccd9dcc09909909,0x18de12f416f2f3d2,0x997f0f0d9d40f12f,0xd7f2f5d2f0998ed1,0xf0990f03f4e03f35,0x13f113f09935d013,72340172838078866,0x13f09945d04099cc,0x9945d099413f8ed3,0x3b2fdc230998f0f0,0x3020dc2dc0323203,0xcd10101014b2fdc0,0x8c1022f67620103,0xd14ed82995b2f55d,0x3f1b02f5f1f78055,0x1613f6b2f9f0f051,0x5d10101010201202,0x2101010101010106,0xf1010102075d120,0x275d713f0165d0af,0x913f813fc4d02020,0xfe42f21122f5052,0xc9813f5ed08b2fbf,0x8d5985d9b2f6cd30,0xcf0f303099222f42,0xc2f7b2f85dc999c9,0x99913f09901e2f9,0x95d20295dab2f03,0x5a48d12bed02bb2f,0xd21c13fc5d5abed1,0x9e13f870dbed21ce,0x320e70f3dedda805,0x2223f1123f02023f,0x523f423f2323f189,0x303570fa3d23623f,0xf770f2d3d30c5d20,0xf2c3d32050ded723,0x823fc13f023f0c70,0x2123f0ced2101203,0xf1a23f923f523fdb,0xd23f0c23fb23f623,0x20f23fe23f3920a9,0x3fb23f2891289189,0xa90133f2033f1f2,0x59133f233f0d23f3,0x433f5523f333fa90,0x333f623f2a9533f0,0x833f5eed633f2120,0x3f3210fdfed21d5d,0xf33fe33f21d33fc3,0x3803021021021021,0x3f243f08143f043f,0xf21443f043f32134,0x23f633f89343f543,0x289423f643feed22,0x23f043f0c33f833f,8]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_3 : List (List Nat) := decS s9_W 250 [0x79d72043179d32d7,0x31879db977924318,0xbd720c4d439b1724,0x439b1bc720439b14,0x32d75c20439b1720,0x5b0439b1720439b1,0xd8d8720436ad1872,0x72e9049b18720431,0x49b15872439b158,0x439b187249b15862,0xb172439b18b97792,0xb1b51f720a51f439,0x20439b6ad1720439,0x439b1720436ad16,0x720439b1dde7cde2,0x31d8d620439b1d8d,0xb1572e9049b16204,0xb172049b15620439,0x20439b16a7204369,0x9b14b723a0439b17,0xc74c20439b172043,0x59439b1720439b1e,0x1b977920439b1720,0x20439b129720439b,0xe0431862043f7e86,0x8d0e747e04318620,0xc4d31d0e620c4d31,0x18720c4d3db18720,0x4d43091872043a3e,0x6b872c4d4315872c,0xc4d316b8620c4d31,0x318720c4d318ba72,0x204393d8620510f4,0x431872043c6e187,0x1bd3184bd72c51f,0x4bd7201bd314bd62,0x431584bd72430918,0xd31623a01bd31872,0x20431b8bc723a01b,0x43a7d18720431b86,0x18620a1d318bc720,0xdad318bc720a1d3,0x318bc720dad31862,0xc65c04318bc75b04,0x5b0431bc65c0431b,0x158bc72430918bc7,0x7d1620431bbc6243,0x620a1d31bc62043a,0xdad31520dad31bc,0x15bc72043091bc72,0x875c243091872043,0x5c04361875c24315,0x31298720433cd187,0x175c204309175c04,0xc20431575c2e9043,0x436165c204311c75,0x129620433cd165c0,0x1872043d9865c043,0x431832d72043f8d,0x32d75b043132d65b,0x4315832d72430918,0x9132d72043f8d162,0x2e9043132d720430,0x1c32d720431532d7,0x725b430918720431,0x4318e8d725b43158,0x186a75b043618720,0x74c5b0431875b043,0xb0431875b0431ec8,0x2987795b43186795,0x25b04309175b0431,0x431e8d625b043157,0x4316a65b04361620,0x1ec64c5b043165b0,0x96795b043165b043,0x43d51f1875b04312,0x187204318e51f720,0x4310ae87226d043,0x81ae7203db14b872,0x87204311ae620431,0xb3e431620b3e431,0xc4158620fc415872,0x318620a2d431872f,0x620431a5d872a2d4,0xa431872431a5d8,0x3185bd600a431862,0xfa5862041fa58704,0x8e62043108e87241,0x2043182ae7204310,0xd043187204312ae6,0x3187204d43186204,0x724f3d3186204f3d,0x9158723a03111d8,0x18620c9309187204,0x62030910b8720c93,0x20437c18720310b8,0x40918720431ca87,0x15862430915872e9,0x8723a43091872409,0x943091872430914b,0x8b97792430918725,0x2430912987243091,0x3091862c94309187,0x8624309111e872c9,0x872310b85230910b,0x24309187243097c1,0xa87243091889d7ac,0x243609187243091c,0x30918724309186a7,0x87243091ec874c24,0x2065d31862e90461,0xe943187203131d86,0x1872e94318b97792,0xd6cb0431862cb043,0x204314a870431874,0x411c5872dc043187,0x4615872411c58620,0x15872041a0d58720,0x8724314b58723a43,0x7924315872594315,0x3129587243158b97,0x4315872438b58624,0x8724315854d7246d,0x1d2431587243154a,0x431587243158eb7b,0x61586243615872dc,0xd5862431586a724,0x5874c2431587241a,0x204b0d31872431ec,0x1c8b977924311c87,0x1720455d31872431,0x455d31620455d36,0x133d720431833d72,0x872043133d620436,0x720437a86204367a,0x2039318620393618,0x31f98620361f987,0x431872194361872,0x1a98721943186219,0x98620431a9872436,0x970594361872431a,0x743618b96043618b,0x4313ae62043183ae,0x3162920f04318720,0x2086d31862920f04,0xed431872031f0e86,0x4d8720ed43186200,0x72431e4d8620431e,0x43157e62043157e8,35472543049504]
theorem s9_l_6_3 : LevelN true s9_T 6 s9_d_6_3 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 1572 [0xd33fd5d743f39080,0x243fe33ffed143f0,0x3f0fd2943f843f58,0x43fa43f23343f0f3,0x3f0d43fe23fc43fb,0x205053ff43f205e4,0x9e5da9a4d153f230,0xf2a1f30201fda905,0x33f2891453f20e43,0xbd0bed128921896,0x92b4d890bd289289,0xbd453f1fd4a553f8,0x3f23212653f49021,0x53f153f0753f23a4,0xea3493a53f953f28,0x1d51349034549a4d,0xc53f0f43f30a53f8,0xa1f32035d90c53f3,0x3feed212d53f5d92,0x89189212128925e5,0x1d2891489b4d1892,0x3f30303f53fd53f8,0x3050953f163f206,0x3f03263f232b43f5,0x103032563f463f36,0x20053f1bd663f20,0x1863f763f249205,0x1a63f20963fc43f2,0x3f25a1f0210b63f2,0xa1f025a1f0d63fc6,0x3fb63f3026a1f026,0xf63f592c63f09e6,0x73fa43f24d63f009,0xbdb63f2304a073f0,0x73f0303020593bd3,0xf59b43fa3d130591,0x203fd2fd2bd30273,0x73f030573f24570f,0xf63f0592593e63f2,0x73f23573f3fd22fd,0xfd773f673f059012,0x43fd3db93973fb94,0xfd5fdb934fda73fc,0x73f5770f25ba1f06,0xff73f673fe73f02d,0x3f998a1f3083fca1,0x183f3059d43f472,0xa1f383f3f73f283f,0x590583f483fc908,0x9a1f3da1f059773f,0xdf73f4fd029a1f02,0xf3683f183fa73fd0,0xf083fd73fded0973,0x356a3883f783f283,0x3f5fd06ad0d0383f,0x3f26fd0fb2483f98,0x90b93050c0583fe7,0x9a83f502303ba1f7,0x3c9ca1f383f305c,0xb83f020da1f30405,0x2a83f402303fb24,0x83fc83fb23f0cc5d,0x3ff83f3e83fded2d,0xf5a920c83f193f09,0xd83fa9210f43fc23,0xf393f0293fa73f30,0xf593f0833f201493,0x93f893f793f02693,0x93fb93f10207fd29,0x3fa902e93f028fdc,0xd1a3f0a3ff93f0b9,0x12c93f593f2a3f7f,0xf7fd8fd693f01210,0x16a3f5a3f4a3f3a3,0xa3f0053f39c3d010,0xf285bfdafd019fd7,0x3f72ba3f0743fc70,0xfd0683f6a7a3f3ca,0x883fda3f06aba3f9,0xa3f2bfd72ea3fafd,0xffa3f02782f23f0c,0x3f39cfd1b3f1b0b3,0x2efddfd0d5d820fa,0x96b3ff5d0b3f28b7,0xbd07b3f205bdf5d3,0x9b3f21fd028b3f6,0x7b3f153f55b1f202,0xcb3fbb3f0ab3f7bd,0xd8bd0509b3f2db3f,0xc3ffb3feb3f039b,0xa3f4bd03bbdabd03,0x32c3f1c3f054bd7,0x1035bd3c3f4fdc4d,0x21c13f04c3f23020,0x3f95c3f281d6bd03,0x4c3f35b1ff952030,0xf6c3f358a7bd38a5,0x35c3f5328c3f7c3,0x3f59bd028bd05053,0x3050bc3f3ac3f09c,0x9fdbbd03030abd30,0x56a30dc3f30cc3f5,0xfc3f0c4d6a0ec3f3,0x21210d3ffc3f2404,0x92d3f2121d3f1303,0x24a2d3f130325925,0xa211d3f214d3fffd,0xd3f6d3f24a25d3f4,0x59ffd21259ffd217,0x3f30212121202592,0xd3fad3f0309d3f8d,0xcd3fbd3f2590596,0xfd3f2ed3fdd3f321,0x2592597d3f4d3f21,0xa24212101e3f0e3f,0x4a2e0d4a24ae0d24,0x4a24a24a2e3f24a2,0x10210103e3f21021,0xe20100e01021010,0xe120d3f00e3e3f00,0xa80d120e010e1210,0xf0a1cfd393f32590,0x3f5940e10e30e7e3,0x2150e21592be3fae,0x9059e5da902d4d10,0x60e20493f30201ca,0x230e1289fe3f7e3f,0x50e40e4a20e89121,0xe2070e2fd260e1c,0xf3f90e20ae3fafd8,0x3f4f3f5fd20be3f3,0xe30e20e2124a05f,0x4a0a70e7f3f6f3f4,0x3f08f3f50e20a212,0xbf3f2af3f02d4d9f,0xf8f3f1c2cf3f80e0,0xef3fdf3f06f3fdf3,0x60e07f3f2ff3f90e,0x204f2a0e004f9f3f,0x4fb0e052304f0290,0x93f5704f02604f50,0x290c0e904f804f5,0xfd793f3212021021,0xed50c04fb04f212d,0x2d0e08d04fb04f0f,0x3e0ec04f0fd0f04f,0xd04f08efd893f380,0xf21f0e114f321e0e,0x7fd8321210e0e314,0x202028059e13f03,0xf12891fe3f89414f,0x14f212514ff5db93,0x5c3fc93f81d714f6,0x4f1c914ff0d814f0,0x21e2d14f11e01ea1,0x4f04a231e4a3fd21,0x4fced02601e21cf0,0x224f91d41ebfd241,0x4f51e26fd0211e01,0xf524f12553f15a42,0xe724f24a2624f2e3,0xe924f205a1d24a31,0x291db24f01a24f51,0x4f041ed24f25c24f,0xf21ce24f01e24f52,0x134f20a1d034ff24,0xf334f29f0d3a234f,0x83f1fd61e534f434,0xf1c091d624f9b3fc,0x34f734f29f24fb24,0x2b34fa34f4a934f8,0xd34f1c34f2022905,0x4af34f71e0292012,0x93f30a904a02044f,0xfa9059614f233f0e,0x2244f0a94f3f5144,0x8a90334f103144f0,0xa920434f444f344f,0x34f704f004f2020,0x30214903534f714f,0xecab3fe83f27544f,0xa1e61e91e81e20a9,0x83f27b1e030202b8,0xf03a1da0e2443f0e,0xfd44fc44fb44fa44,0x3ea06de5de44f734,0x3ff83f30f53f83d1,0x204f0154f054f1bb,0x834f814f134f804f,0x1af93f81e344f302,0x34f354f254f0a44f,0x3f258d99e4d454f9,0xf0a3f0093f305906,0x591a0e4d6c3f3cb3,0x914f234f904f304f,0x93091e444f30a34f,0x4f654f554fb44f05,0x4f8302f4d02f4db3,0xf830a9554f254fc4,0x4f544f05d7c3f1a3,0x63f93d805d2c1e75,0x8c3fdb3f193f3831,0x83c1e314f08954f,0x49654f354fd44fa9,0xa54f49a14fc0e101,0xc0e0a913953f68d1,0x28a001e754f2b54f,0x2c54f08a011ec1e1,0x102101454fe44f01,0x1021021021021010,0xc1f0210101020102,0x59d54f055c1f055,1468]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_4 : List (List Nat) := decS s9_W 250 [0xc0431872043153e6,0x86a720a6d431872c,0x20431c3e87059431,0x3184ae720431c3e6,0x3187204314ae6204,0x72b3d431862b3d04,0x302d186204302d18,0xc1d8620d4d418624,0x8523a08c31872041,0x204390d187241c1d,0x4318723a03b3187,0x8620314b6b87222d,0x43e3d1872314b6b,0xb8ba72041d431872,0x62038e4318720314,0x4318f3e72038e431,0xe3e8620431f3e620,0x86201d0431872043,0x204316c87201d431,0x43181cd724316c86,0x43187204311cd620,0x87267e04316267e0,0x62049a18620439a1,0x38d43187204101e8,0x80d87238d4318620,0x87243180d8620431,0x43177e62043177e,0x187e620431887e72,0x872f0d0431872043,0x4313c87207cd431,0x4318705943129872,0x8779594318679059,0x6243aa1862043aa1,0x432a18720483d18,0x91d31862042a1862,0x98b972020d318620,0x1852432a18604312,0x2987220d3185242a,0x720435a18720431b,0x1a3186201a31298,0xb318620fb3129872,0x99720e0d4349620f,0x4349599720430949,0x2999604364999620,0x962043497a604349,0xd04314972051d314,0x572043149f2d7261,0x434947d6204149bb,0x4972b7e043149720,0x14983e572049de31,0x1f162ade04316204,0x43091fad72043f5,0x431620431fad572,0x62043161f162061f,0x349da62031a20f4b,0x17295d0430917204,0xd0431572e995d043,0x16295d04311c7295,0x2043491b62043dcd,0x1b20f620a1d31496,0x1f52041b20f52043,0x60436150e6203126,0x431d6d6043150e29,0x149720fc41495720,0x43149a5d720a2d43,0x9fa5700a43149620,0x204c7e3091720414,0x1b7d62043091b7d7,0x9720409149572043,0xc93149620c930914,0x497203091490b720,0x9149ca7ac043091,0x1497043149ca6043,0x4360914972e90409,0x1497043091496a70,0x3091492977904309,0x490c62043184d604,0x1d6e904614962043,0xe904314972031493,0x585d7cb043149679,0x6204315d7e720431,0x3498b5720431361f,0x54a72043498b6204,0x70431494a6043149,0x1491c570431495eb,0x4957043614957204,0x6a70461495620461,0x4149a0d570431495,0x2957790431495720,0x62043171e6043149,0x31491c704b0d3149,0x4972039314967904,0x43149a972190431,0x3614960436497a62,0x9f95036149f96039,0x9619043614970314,0x436149a971904314,0x431497cc04314960,0x204302d14972b3d0,0x4993d620431c20f6,0x6204390d14972043,0x4314963a03b3149,0x149720431a7e622d,0x41d4314962043e3d,0x31496031494bba60,0x6f0d043149601d04,0x1a31496043aa149,0xa1496043491b2962,0x9601a31492960435,0xfb314950fb31492,0x5997250d04add317,0x4314e1997204add1,0x997204315ed99720,0x4310d1704add3129,0xe0d4310d17250d0,0x19972043aed19972,0x431a9d997236d043,0x997204312bd99720,0xd159972e90410d1,0x4310d1299972041,0x1f720461f4310d17,0xdaed17204310d156,0x72043aed16204310,0x4316236d04310d1,0x204310d1a9d7236d,0xd12bd720431a9d6,0x17204312bd620431,0x410d16204310d09,0x156204310d1572e9,0x3a04310d1720410d,0xd17204310d14b72,0x4310d12972059431,0x61f62661f0431620,0x3a0d20f316204317,0x997250d0e0d43172,0x4361997204399d1,0xa7250d0fc431750d,0x430917250d0431f,0x72e950d04317250d,0x4311c7250d04315,0x250d04399d17250d,0xd04317204399d16,0x50d0431a9d725ee5,0x617250d04316ee72,0xd0431a0d7250d043,0xb723a50d04317250,0xd04317250d04314,0xd0431961f72861f5,0x97250d0594317250,0x43619972043109d9,0xe0d431299970e0d,0x109d620e0d431fa7,0x1620e0d436172043,0xe0d4316a60e0d436,0x172a61f0e0d43170,0xd43129723a0e0d43,0xe0d43129620e0]
theorem s9_l_6_4 : LevelN true s9_T 6 s9_d_6_4 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 1738 [0xd54f5050bc504505,0xf21303c34f210590,0x1321213032121d14,0xe232121e25901202,0x54f2102120e54f21,0xf09015d12012020f,0xb3d2015d2064ff54,0x264f164f31e00a24,0x101064f03464fd1e,0x70e263f20202590,0xf21464f059173f03,0x21202e1e564f0164,0xd564f25d0264f210,0xd1e10102764f0225,0x864f020d1e210210,0xcf1eeb3f059cc059,0xfcceb3f059a64f25,0xb64f2363fbc1fbc1,0x563f78d363f45c0,0x4f071eb0e599c3f,0x64f4c64f35d044f6,0x935dac3ffb3f059d,81163707729989381,0x3f04074fb0e01012,0xd059045d59864fbc,0x71e174f0c3f05945,0x2ec1f059059274f,0x2303dc374f02ec1f,0x63f101374f23dc03,0xf01474f01080e206,0xcc3f02823674f574,0xd0574f41e825955d,0x1021774f1c3f0255,0xa92763f1eb491202,0xeb1244f91dd0e90e,0x974f065d1010874f,0x3f88d1b54f91dd0e,0x21224f3f3f01086,0xa910474f6a0275d1,0x3f943f533fa23f49,0xfa74fa23f65d0165,0x275dc74fb74f943,0xe3d25e74fd74f032,0x3f0c9351e023a3f5,0xd9985d0d74fc934a,0x293f3059a63f498,0x85dec3f33c3f5a3f,0x30590424f5f3fc90,0x95d0295d059e74f0,0x3030216d16d02e02,0x2e02b1d0320184f,0x16d030b1d5326d03,0x2e530484f51dba05,0x4f5262f030350301,0x307cd362f103068,0x784f462f3051d202,0x62f784f684f12e20,0x3022e5035261d35,0x31303038cd862f03,0x2e290303962f061d,0x450505c62f0a62f2,0x4fd62f5050501050,0x2f529a84f0505098,0x2771f303203032e6,0x62f3050350102030,0xc84f3950b84f1bf,0x84f028e84f02d84f,0x4f8b072f205094ff,0x194f39b83f294f19,0xf058204394f172f0,0x5030505b9294fd84,72342393137857283,0x1494f01202160201,0x10694f332f594f10,0xe9cd21794f343030,0xfacd32e243020332,0x23472f030124994,0x45572f03a94f0103,0x3994f2672f303012,0x2f2bcd42403b94f0,0xe336decd0c94f3d7,0xd5d901d32035d942,0xf62e52e71d36d136,0xa4f052ef72f13c94,0x1b84f3984f23e931,0x4f52e2a4f3872f0a,0xf082f42e014a4f3a,0x2301a4f182f15a4,0x305a4f362e282f1,0x2e5d9972f15d9305,0xfcd2306a4f2a4f6,0xdd505057a4f23293,0x2504a4fccd23a4f0,0x203802303dcd8a4f,0x4f525205272e357c,0xdd505125aa4f21c8,0xe84f323229202521,0xd072eba4f5682f21,0xba4f0ca4f2aa4f2d,0x5882f21f84f32308,0xc70b0f24a83f0380,0xea4f05294ffc7dd4,0xf4c0151317a1f82f,0xd5afc0b4ffa4fea4,0x3b4f4c046d1b4fe8,0xd094fa84f73d4b4f,0xf7b4f6b4f5b4f2c5,0xa4f7192e82e208b4,0x5d173830503092ff,0x192f0b4f015a2e7b,0x194fdb4fb2e16a4f,0xdd2035b4f0c2e3dd,0x1d9dd12e129092e8,0xb4f29100c4ffb4fb,0x1c4f291229b1d201,0x4f3c4f2c4fadd4dd,0xb4f21529305c4f4c,0x1cdd22e2920bdd6,0xa2ec2e25dd037b4f,0x36dd82e28b4f0103,0x23b2e11d21012432,0x4f03db4f2792f321,0x30350c2e2ddd18a,0x92f0630fb4f5a92f,0x51d2020326d7cdb,0xc4fedd00c4fc92f3,0xa1c4f58c4f7c4f36,0x1a0a2f30494f351,0xf303232c4f539c4f,0xc4fac4f501a2f7c4,0x4f03622a2f03c4fb,0x4f9c4fcc4f3a2f8c,0xcd13826d04c4f5ac,0x4a2f8ec4f0d2e134,0x92e7a4ffc4f5a2f,0xc4f6a2f1028edd03,0x5058a2f01505c4fb,0x38cdaa2f0303050,0x303ba2f061d31303,0x430303030305050,0x323fdd0202303423,0x5da2f0430500d4f,85626676115948803,0x350ea2f303050303,0xed2020320d4f30,0x2f021d4f2b2f1b2f,0x2f5b2f010303234b,0xa2eca4f0382d4f6b,0xf0503057b2f03035,0x8b2f7915795b93d4,0x3c930503c982e503,0xf03030c99b2f694f,0x2bb2fab2f03053d4,0x72d96d4f5d4f4d4f,0x5d4f10d902902902,0x108d4fd90e97d4f0,0xad4f9d4f0716d4f7,0xbd4f9d4f8d4f0d97,0xf1721dd4f271cd4f,0xe956dd90fd4f2ed4,0x4f201ed4fbd4fd90,0xf20cd4f10207101e,0x2e4f02023e4f02e4,0x20304e4f4978a29,0x6e4ffd4f75e4f032,0x9ea14918e4f7e4f0,0xf09e4f1310101414,0x80202be4f1e2e8e4,0x20ee4fde4f2bce4f,0xf02fe4fe2e730320,0x71f4fe2edd4f10f4,0x87178e2e03079f2e,0x1a903f4f1f4f102,0x15f4f04f4f120103,0xe4f7e4f06f4f2970,0x92028f4f17f4f21d,0x101292ee4f107022,0x4f3f4fbe4f142902,0xaf4f39f4f0323a4f,0xdf4f10cf4f2bf4f0,0x12005f0ff4f2ef4f,0x5f249230105f2172,81082454738231072,0xdd4f4d4f1d9010e9,0x5f72405f01d9050,0x323230705f605f25,0x5f905f6b3f0805f,0x720c05f72b05f02a,0xf2ee05f1b3fd05f2,0x5f30102307f2e79,0x2e05f0f05fd05fa,0x4f0c05f76d4f015f,0x15f279115ff2e2bd,0x21415f315f0215f1,0xd927615f515f2123,0x103715f03715f030,0x2e815f07fd4f1710,0x16d815f2915f720,0x1301f901a15f2321,0x2eb15fa15f1f9103,0xf2d15f13210c15f0,0x15fe15f08a010b15,72380782373577007,0x16d225f010120101,0x6a0425f325f101]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_5 : List (List Nat) := decS s9_W 250 [0x8e4316790e0d4316,0x99720fc415997207,0x31a5d99720a2d431,0x999700a431996204,0x41fa59970fc4312,0x19970431fa299972,0x43b9d09172043b9d,0x134e72043b9d1620,0x4309ea997204309,0x9159972043ea9962,0x620c930919972040,0x910b99720c93199,0x99720437c1997203,0x91ca997ac043091,0x99620431ca997043,0xe9040919970431ca,0x6a99704360919972,0x9043091997043091,0x1997043091299977,0x2bed043162bed043,0x46199720430c996,0xd996e904619962e9,0x9e90431997203131,0x1997e90431299977,0x7cb04319962cb043,0x158e997204315b2e,0x9d72043158e62043,0x43154a997204315a,0x4a996204314a9970,0x970431599eb70431,0x411c59972dc04319,0x1599704361599720,0xa997046159962046,0x41a0d5997043156,0x9599779043159972,0x2043188e99704312,0xd319972043188e6,0x9704b0d31996204b,0x1c299977904311c9,0x9620393619970431,0x1904319972039319,0x6199720431a99972,0x7043612999705943,0x9361996039436199,0x9960436176d99703,0x97031f99950361f9,0x436199704367c19,0x4a99719043199619,0x704361a999704361,0x614b9973a0436199,0x1997cc0431996043,0x4302d19972b3d043,0x160431a0d2999720,0x4390d1997298e043,0x99973a03b3199620,0x2d04319963a04312,0x3d1997204317ee62,0x6041d4319962043e,0x4b299970314bba99,0x9601d04319960431,0x1f594317f0d04319,0x97204313c99720b6,0x3aa1996059431299,0x99720431e5d29704,0x1a312999720435a1,0x29997201a3199620,0x431e5d2960431e5d,0x99970431294a9970,0x2970e9970459d312,0x60435a1299970431,0x431299970435a199,0x99701a312999601a,0x31299960431294cd,0x1c1d50fb319950fb,0x313ee620310b5204,0xc316226d04616204,0x226d03b316226d08,0x31297226d0594317,0x2c61f04316226d04,0x1d61f620314bc2d6,0x972043e61f162043,0x2031f95204310ae2,0x4311fd620fd04316,0x71f620f61f431620,0x629ee04316204310,0x4be20f620171f431,0x1720409db1572031,0x43db1ca720437cdb,0x14a7204609db1720,0x2dc043db172043db,0x43db172046db157,0xb172043db1a97219,0x62049a616059436d,0x9046db1720396db1,0x14b62046db1a9721,0xb1603b6db15206db,0x203db164d605946d,0x41d3db16209fd315,0x6c6203db14b29720,0x720271f315203db1,0xb13c72371f059431,0x5943db12972043d,0xdb172043471f1297,0x1a3db129720435a,0x310bd720410bd562,0x204310bd29720594,0x15c2d620fc4158a7,0x4a72040e415620fc,0xfc415eb720fc415,0xc15ba620fc16b562,0x415620a2d415620f,0xc415700a4155200a,0x520fc4129577920f,0x1d20fc31620c8e31,0x316b620a2d316b6f,0x96b700a316b5200a,0x620aee31520fc312,0x2d31ba62f0d0fc31,0x1ba5200a31ba620a,0x20a2d43124e700a3,0x20f43162043124e6,0x571f20a2d431720f,0xdd620a2d4310dd7,0x7920a2d431720431,0xd1ae720a2d431297,0x204314ee620431a5,0x8ad620431a5d8ad7,0x431a5d671f720431,0xa5d72771f0431620,0x43129a5d77920431,0x4d6200a43194d720,0xc0d00a4317204319,0x3114d72c0d043162,0x162043114d6200a4,0x7900a43160590a43,0xa43129600a431b96,0x94d600a431d6d600,0xaf20f431600a431,0x18ad6c0d00a43160,0x600a43114d600a43,0x30f43162030f0431,0xbd60594315bd6201,0xf04315bd60431295,0x70130f4315bd6030,0xfc413c620fc431da,0x3d9620431871f620,0x1620bee431620fc4,0x971f431620fc42a,0xd431620fc4311b72,0xf62a71f0431620ce,0x431eee620431b71,0x31cdd72041cdd562,0x20431cdd29720594,0x43172f7d0594317,0xf7d0431b97792f7d,0x43162f7d04312972,196320]
theorem s9_l_6_5 : LevelN true s9_T 6 s9_d_6_5 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 1841 [0xe9525f201442f010,0x25f02605f625f120,0x1925f0825f525f27,0x5f1b25f02e9a25f0,0x5f21705f02003e60,0xf03ed25f0e90e982,0x301242e25f03e725,0x135f035ff25f0d90,0x35fd9102307079d9,0x13e435f335ff25f2,0x5f835f735f23e010,0x31ea66d56da35f93,0x5fc35f3215f4f43d,0x45ff35f23ee35fd3,0x1f25f245f145f20,0x3e035f143e33e23e,0xf545f033e735f0a1,0xf1e96f4f219d3645,0x3e745f3232cfd805,0xfa45fe9945f845f3,0x835f0e91135f0b45,0x1d90e956dd9c45f,0x5fd901d9545f935f,0x349c45f645f43ea3,0x317e4f29d3d45f49,0x35f43ee45f0797d9,0x5ff45f745fe35f12,0x5f297f35f0335fe4,0xf0790435f055f284,0x45f02945f045f155,0xf02355f255fa45f1,0x25252325b45f245,0x4f252555f455f708,0x32d5d905f17f4f3e,0x50855f5755f655f2,0x22920a55f955f212,0x55f232dfdb05f123,0x655f2455f01c55fb,0xf555f08b55fd55f0,0x32c55f755f072e55,0xfc78232efdc05f12,0x17a184f4c0f0b3f,0xfd05f01184f7a313,0xe97a63e253e01ee4,0x7976d013165f7a30,0xe72886d465f365f0,0xff5d1865f7183e73,0x63e20793e965ff45,0xb1d1c65fb65fb1d0,0xe65fd65f29201229,0x83e29701075ff65f,0x173e93e071290292,0x93865f2101253e07,0x10175f965f21250e,0xa2032255f93e355f,0x855fc15f215f0e91,0x5f275f0e901ab65f,0x26d1e4f202d15f31,0x415f1020a3e375f,0xb3e2375f720c65f2,0x275f775fc3e278a,0x5f5cd875f2302a3e,0xfb75fa75f975f0e1,0x5f0201a02d65f955,0x75fd75fc75f01af1,0x85f20e65f2f75fe,0x75f0285fb3e7185f,0x5f485f2025f385fc,0x65f86d385fd75f97,0xf915f405f1826d0f,0x55f685f8585f2125,0xc3e785f86d7063e0,0x86de75fa75f0885f,0x5f02075ff75f0281,0x5f2c85fb85fd3e98,0x95f2e3ee85f0d8,0x77983e155f195f01,0xf3e1071515f295f0,0x7d4f0615f10d9070,0xe0595f7495fd90e9,0xf695f29f4f495ff3,0xf4f9f4f4795f0985,0x202c85f0d3ee92b,0xcf4f795f0895fe92,0x5f0995fd3e09715f,0x90d85fe90ef4f2a9,0xf0e3eff4fef4f10e,0xe3ee90109005f095,0x2895fe920e90b95f,72143376916545614,0x5f01b3e07105f171,0xe95f73ed55f078d9,0xc3ed90205f549503,0x305f4030e95f595f,0xe9775f225f0c90e9,0xf0a5f6a0f95f3c90,0xf4a5f3a5f2a5f1a5,0xf7a5f16a06a5f5a5,0x5f76da3e08a5f0a5,0xf07ba5f279aa5f9a,0xf2ea5ff3eda5fca5,0x5ffa5fea5f76d1a5,0x14e4fad4f49d950b,0x53ee55f0776d7950,0x4a5f2a5ff95f3a5f,0xa5f9a5f0325f6cd3,0x6a5f0c95a5f1b5ff,0xc90b5f2aa5f425f,0x4020fc3f2040202,0x5f3b5f040402b5f4,0x205b5f41024044b,0x4b5f06b5f4013b5f,0x25b5f10304030401,0x240104021040101,0x204040404020202,0x28b5f4027b5f7b5f,0x4049b5f040207b5f,0x2ab5f30304034040,0x4303030130430404,0xb5f6404cb5f2bb5f,0xfbb5f4040db5f40a,0x424e14e304021db5,0x5f04040c1d30200d,0xe4c5f033a3c5f32c,0x5c5f3032c5f0414,0x5f406c5f324e0304,73187929672057724,0xf5c5f303a3b5fc1d,0x4b5f3039c5f06c5,0x1df0f4041040103,0x4ac5f017c5f40d3f,0xac5f04018c5f5040,0x13049c5f02010141,0x1040450304013140,0x92cb2f1232e12192,0x4cc5fbc5f2121921,0xf0304ec5fdc5f230,0xf241d5f10d5f2fc5,0x124d5f123d5f42d5,0xd5f40d5f6d5f5d5f,0xf191195d3f8d5f17,0xf6bd5f24ad5f19d5,0xdd5f2cd5f7d5f4d5,0xe5f212fd5f5ed5f4,0x3e5f2e5f121e5f10,0x5f46e5f5e5f4e5f2,0xf12154e44e34e29d,0x34e1914119ffdae5,0xd5f21195d5fbe5f1,0xb2fce5f32efd5f1c,0x19825f2994f6d3fd,0x5f154e44e2e5f44e,0x5f0f5ffe5fee5fde,0x5f6d5f19121d5f1f,0x3f5f2f5f2fd5f1cd,0x197d3f4d3f2eb2f1,0x5f5f4f5f13e5f54e,0x96d28f5f7f5f6f5f,0xaf5f249f5f0f5f62,0xf2bf5f010e5f1f5f,0x5f02df5fcf5f01e5,0x5f424006f64e02ef,0x64e206f2106f12df,0x6f012e5f2ef5f03,0x6f13e5f24406f23,0xf006fbf5f69606f5,0x23035e5f2306f706,0xa06f74e3806f6e5f,0xe24806f74eb06f20,0xf344e24034534e34,0x354ea06f24230c06,0x9ae5f212e06fd06f,0xe5fa25f213032125,0x1f06f0101259259a,0x901313134310016f,0x6f3be5f50243126,0x5f510235116f0311,0x216f1106f3be5fb2,0x2120306243126962,0x3162402a94f1301,0x3103e3630345316f,0x3131516f013416f2,0xe93241632616f631,0x29d3f716f1032e90,0xf020e9ce5f20ad3f,0x69069de5f916f816,0xd3f0c2f20313d06f,0xd3fc16fb16fa16fb,0x696d25fb94fd16f9,0x5f2a603021631313,0x16f013e06fc06fee,0xcd3f12a01012a01e,0x16f031c06f2afe5f,0x312343026f12131f,0x90f5f602126f0132,0x4e12031020406906,0xf03102a101602048,0x816f503232345326,0x43231306f31f5f53,0x5f22c2f321426f32,0x26f123526f23232f,0x3f5ffd3f232ed3f6,0x1826f726f2e92e9,0xf1213a26f1926f21,0x26f1313132343026,0x26f0e3f3c2f726f5,0x6fed3f2d26fc26fb,0x695f5f4f5f6696e2,0x3132f26f506fd06f,0x6f5632345036f031,0xf01606f36f5f5382,0xf16121484e121136,0xe06f2a7f5f12a1e3,0x3010303043050131,0x501045030101050,0x236f1bc5f0103043,0x1313cc5f1310f16f,0x1031310bc5f026f3,0x39216f0ca8f5f390,0x699f5f6126f0616f,0xe0109a1016360690,0xdc5f102101010184,0xc5f326f0ec5f336f,0xf303af5fe25f503d,0x1009032130302706,0x436f304301230124,0x536f212103536f21,0x9736f636f2301209,0x2936f836f2a12420,0xf2690a36f836f426,0x2324c36f1324b36,0x3a36f2a020c36f3]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_6 : List (List Nat) := decS s9_W 250 [0x4310fe620abd4156,0x2977920abd431720,0xc71f431620abd431,0x415620431d71f620,0x2e71f0431620230f,0x91fa5720431f71f6,0xfa72065d1fa52040,0xe9041fa72e905941,0x972e9041fab97792,0x461fa572e9041fa2,0x1d562041fa56a720,0x72041fa58a72041c,0x7d1fa5620418bfa5,0xa572041fa54a7206,0x41fa5eb7b1d2041f,0xfa562dc041fa5720,0x57203b1fa56208c1,0x2041fa57205941fa,0x29572041fa5b9779,0x2190431fa72041fa,0x1fab9720431a9fa7,0xa72cc0431fa70436,0x31fa6a720a6d431f,0x9720313bdfa60594,0x316cfa6208c31fa2,0xa3c720431fada720,0x72041fa3c620431f,0x3d9fa679059431fa,0xfa72043aa1fa7204,0x2042a1fa620432a1,0x1bfa70431fa29b97,0x620435a1fa720431,0x31081f623a031f9e,0x6204d04312ae7204,0xd0431297204d0461,0xf72181f04316204,0x1330f6204d043133,0x204f3d31d8e72043,0xf3d31620431d8e6,0x31620f3d310b623a,0x3d31430f7204281f,0xb620431430f6204f,0x20f3d31620f3d316,0x129720f3d31ba64c,0xf0594316204f3d3,0x81f620381f431653,0x23a05ae316204314,0xcd461605945ae316,0x1d720396111d6209,0x61a911d721904611,0xba523a06111d6204,0x5946111d606111d,0x11d523a03111d297,0x203111d80d6209a1,0x43162f0d03111d6,0x16204313fe62581f,0x30917dd62082d309,0x5d77fd2043091720,0xc94319c720430914,0x9c0b620c9319c620,0xa7ac204319c72031,0x20430917204319cc,0x5720456d30917bdd,0x431ea57204091ea,0x3091ea72041ea562,0xa620c9431ea720c9,0x431ea11e720c931e,0xea62030910bea720,0x20437c1ea720310b,0xea89d7ac20431ea7,0x720431caea720431,0x1ea8a72e904091ea,0x20681f431ea72043,0xb7d720431ea781f7,0xd20431ea720431ea,0xea720431ea34e7bd,0x456d31620456d31,0x361ea72e9041ea62,0xea720431ea6a7204,0x431ea4b723a0431,0xeaec74c20431ea72,0x72059431ea720431,0x31eab977920431ea,0x4a720431ea297204,0x43091eb72043091,0x310b5620c931562,0x31ca57ac20431572,0x56a7204609157204,0x20409158a7204091,0x554d72040915c2d7,0x20409154a7204091,0x4091572040915eb7,0x15520c90915620c9,0x562040910b5720c9,0x72047c156200910b,0x91ca57ac2040915,0x91572041ca56204,0x72040916b5723a04,0x4091572043b0915,0xc572040915ba74c2,0x920409157204091e,0x915620409129577,0x14a62043154a7204,0x316204315eb72043,0x315720461562dc04,0xd620431295779204,0x30910b6204091c1,0x81f75fe204309172,0xc9325e1620430918,0x4e7204325e1ca720,0x930910b720430916,0x431720c9310b620c,0xc943189d7ac20c9,0x91720c930916b72,0xc93091ba720c93b3,0x4e720a0e43091720,0x309164e720430918,0x91720c937c1620c9,0xc20c9316ac20c930,0x91ca720c93189d6a,0x620c931ca620c930,0x93609172e90c9091,0x1720c930916a720c,0x9184e720c9a0e309,0x920c93091720c930,0x91620c930912977,0x6162e90c91520c93,0x1620c9316a620c93,0x7920c93162059c93,0xc93129620c931b96,0x162043091981f720,0x2043091720409e3d,0x6206fe430917a81f,0x43111e720310b11e,0x790e20430917ac20,0x7c10b720409e3091,0xb720431ca0b72043,0x30910b723a030910,0x72030910bec74c20,0x910b790e2030910b,0x2037c10b62009e30,0xca0b7ac2030910b7,0x62031ca0b6203091,0x60910b72e900910b,0xb72030910b6a7203,0x910b297792030910,0x4b623a0310b62030,0xb6203610b620310b,0x20310b2962059310,0x309ab62043091ab7,0x9162040913c6204,0x20309118d620e2d3,0x3091ca7243091a96,0xc16ac20437c17204,0x60437c1ca6ac0437,0x37c1ab72047fe37c,2217036440068]
theorem s9_l_6_6 : LevelN true s9_T 6 s9_d_6_6 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 1669 [0x12432e36fd36f124,0x6f02f36f1d36f210,0x20320210692413e3,82210691410370819,0x46f010242123123,0x294e420246f2494e,0x4e42402420346f24,0xc21b4e24232546fa,0x14c2f24210d12102,0x946f12d5f212e3f2,0xf24242402ca4e242,0xe5f24010b4e24a46,0x6f15e5f210b46f10,0xf24e36f0346f14c4,0x1242046f4296dd46,0x3a4ee46f20202420,0x4e25302546f10202,0x6f2123232132324b,0x12125bf5f69421b4,0x6f0323c46f123120,0x31736f3213010363,0x6f94e1836f31581f,0x390f36f936fca0f4,72915957327218416,0x46f0121019ab36f1,0x41505323231c36ff,0x56f0101021020410,0x356f256f156f0190,0x301010401012456f,0x556f103030450104,0x556f10556f210210,0x403010101203000e,0x2030350304501030,0x4e756f0656f40104,0x6fb56fa56f2956fc,0x45010150504020c5,0x1305031031405010,0xe56f0303d56f0303,0x4e30056f4505356f,0xfd56f030166fe4ed,0x3d4e266f356f156,0x23256f456f03366f,0x7c5f430466f3e4e0,0x66f5e56f04031030,0x566f103013466f3,0x666f040656f4ac5f,0xc56f20956f404c4e,0x4505020866f766f,0x1241910a050566f5,0x1a66f0124213966f,0xf230301b66f940f0,0xa1232aa1c66f3f40,0x1213b66f12112f10,0x966f12c66f01210a,0xf1a66f3212f0d910,0x2f121201e66f0d66,0x76f076f302f66fac,0xef4e1892124c3f41,0x41212153d2891205,0x89a5d1f66f36d892,0x76f232f4e10a223e,0xf30a20a320a80d14,0x576f0aef0f13ed66,0xf0f4e676f735f0a1,0xe21205e10a20a776,0x5f2bc2f12076f042,0x6f876f66d2005e83,0x2f203176f0a76f97,0x76f149b76f935fcc,0x3e66f023102d76fc,0xf2676f1a35fe76f2,0x6f086f2328921f76,0x6f3186fe76f02347,0xb76f312c35f3018,0x35f66d2286f3286f,0x349586f486f386fd,0x4f66f505496d1fea,0xe35f215213134903,0xf35f686f20303289,0x5050a76f886f786f,0xf23045fe7d05243d,0xb86fa86f3776f986,0x10d86f203032c86f,0xcbd2050876fe86f2,0x6f212049f86f145f,0x6f196f2010096fc7,0xd36240245f396f29,0x280d0e1d5596f2d1,0xe115ee9de1d1341,0xd1d1235e25e4143,0x54b1633b6545e121,0xda6d45e25e3b1a6d,0x5e202d4bf1dc6db6,0xa6f3b421941a6f13,0xf894a6f3f1d3a6f2,0xd126a6f002d4b5a6,0x2d20e1f4e15e1412,0x9115e1a6f65e55e1,0xed1196a6f14a6f41,0x33e52e40e10e15e1,0x2d212d485e75e119,0x1095e50e05e11911,0xa5b1191cea6fda6f,0x5195e65e3fa55e6f,0x60e2ed141b6f36d1,0x12b6f1942443e62e,0xb6f14120d01d6d19,0x75e89e6d0196b6f5,0x5e07df6db5e0a5e6,0x6244b0fa11918928,0xbfc2317363034571,0x101210131317a153,0x9b50d140d1930d29,0xb1633b628b65125b,0x40c6f01219121244,0x30102c6f122d012,0xf23c6f4219210303,0x22d0c6f4c6f132c6,0xf2412d219476f212,0x32406c6f12d235c6,0xf2329a30207c6f32,0x6f217d11921948c6,0x16c6f190191231ac,0x13031212137c6f02,0xa121219576f09209,0x3dc6fcc6f1bc6f0,0xf3fdc2f31055e131,0x3e2ec6f545f1a4f6,0x1d6f0d6f55efc6f1,0x7d4d6f3d6fe1dc5e,0x15d6f21326913231,0xf32d8d6f7d6f6d6f,0x6f2322d65e32d7f3,0x45f313693d5e23ad,0x6f21dd6f65ecd6f6,0xd6ffc6fed6f12167,0xf430d6f025e3c5ec,0x6fe1dd5e10e6ffd6,0x19dd6f1d6f035e1e,0xc6f3d6f6c6f317d1,0xe6f34d6f0191231a,0x44e6f3e6f075e0a2,0xd121910a085e5e6f,0x2a4f47e3f2141332,0x6f6e6f14194745f2,0x34845f38e6f2347e,0x19d1325e419e6f30,0xfe1dbe6f143ae6f2,0x335e945f3a4f4001,0x13dc6f141ce6f214,0xf4a4fae3f6c2f313,0x2fe6fee6fde6fa45,0x75e6e6f0a0f6fcfd,0xf21313169e1d2c5e,0x6f2a146d6f1411f6,0x3f6f23be3f16912f,0x5f36974e343d5e23,0x219123185e7e6fb4,0x1031413a70e776f1,0xc6f213204f6f1930,0xf4c6f32d24f6f013,0x16f6f4035f6f05c6,0x4047f6f8c6f23030,0x7d013240405f6f30,0xf05c6f304019f6f2,86341827003685622,0x8d6f1df6fcf6f04,0xd8f3fff6f1ef6f01,0xd0195e0322d32d22,0xf242ecf6faf6f427,0xfec2f10e5ed1d007,0xe207fc45f5a4f9f3,0x7f124407f307f95,0xd1d012607f3207f5,0xe5e1707f307f45e,0x7f69407f04807f1,0x23c07fb07fa07f29,0x7fd07f010210201,73287041813610270,0xe2d1dc4e017f0101,0x66d49121201010e5,0xf6fbc6fda6fbf3f1,0xf166d49217f117fe,0xf6f1cc6f3ea6fbf3,0x7f5417f317fff6f7,0x6f380e876f13a151,0xcf3f1976f09131dc,0x24215617f1042419,0x5ba76f12717f1501,0x7f317f0122d3fa03,0xf417f117f1817f61,0x7f103a17f917fdf3,0xb17f3ea49517f21,0xfd17fc17f4910151,0x49f91217ff17fe17,0xf49240f5d91a9030,0xd493e5d491493781,938165305174]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_7 : List (List Nat) := decS s9_W 250 [0x2043ab520437cab6,0x4313c62047c13c6,0x118d620e2d37c162,0xa96203118d52037c,0xa620431a962437c1,0x72e9047c1620431c,0x437c1720437c16b,0xa72043091efd7792,0xe9040917ac20431c,0x6a7ac04360917ac2,0x43aa0917ac043091,0x1297792043091720,0xac20430917204309,0x2043aa16ac043616,0x91f8e7ac0594316,0x91620437c162043,0x62018e309162042a,0xd4309162039e3091,0xd620431ca89d72a6,0x20432a160431ca89,0x62039e3152042a15,0x309178d720a6d431,0xca720435a0917204,0x36091ca72e904091,0xca7043091ca6a704,0x43178d62043178d,0x431ca720435a162,0xa6204302d1ca7792,0x604361ca62e9041c,0x48c31ca70431ca6a,0x1ca620431ca6b720,0x620431cab9705943,0x4091e1d60431cab9,0x409172041e1d520,0x2e904091297792e9,0x3aa61720430917a7,0x91720460916a7204,0x2039309162039360,0x91f962036091f97,0x9172194360917203,0x2194309162190430,0x9196d72436091a97,0x62cc043091720430,0x204309172cc43091,0x1720430913bd735e,0x9193d74c208c309,0x723a03b309172043,0x91b977923a43091,0x222d043091723a43,0x30917204309139d7,0x6cd0430917f1d204,0x64d7203091ec6b72,0xd204309172043091,0xba72041d430917dd,0x430914b72030914b,0x1620bbd430917792,0x431b81f620bbd43,0x916201d04309172,0x72430916c6201d43,0x912cd74c203b3091,0xd7204317d1620430,0x431e6d62043091e6,0x180d72049a091620,0x43e8e0917204309,0xc81f162043e8e162,0x72f0d04309172043,0x9174e7203091ecba,0x4d81f3091720430,0x1da726ae04309172,0x9259430917204309,0x9d972043091d977,0x7204309d96792043,0x1c9d77920430981d,0x920431c9d7204309,0x9129720431c9d67,0x204309142d779243,0xd309162091d30916,0x724309129b972020,0x2d3129720430911b,0x620492d309172049,0xa309129720492d31,0x1297201a30916201,0x20fb3091620fb309,0x4310c720594310c7,0x97204310cb977920,0x430c8a6204310c2,0xceed620430c84d62,0xc62059430c620430,0x20430cb967920430,0x4617a720430c296,0x96162e90417a62e9,0xf962e9039152e903,0x2e919046172e9061,0x41a962e90461a97,0xd615204611dd62e9,0x617e905946162065,0xe90461b97792e904,0x6174d5e90461b962,0x1296205965d31604,0x20593131d62065d3,0x31db9679203131d6,0xa7203131d2962031,0x431e2e62e90431d,0x9431679e95943162,0x9705943174d6cb05,0xe9043d972e90431d,0x81d72e9043d96792,0xe904aa17792e9043,0x43172e904aa16792,0x779cb04316792cb0,0x1904316792190431,0x2a162e9043142d72,0x97229d043162e904,0xb0431b962cb0431b,0x45a162e904311b7c,0x12962cc043162e90,0x704312974d6cb043,0x319ad62cb04319ad,0x4d6219cb04317204,0xb04319ad6cb04318,0x4314a619cb04316c,0x8a7cc043174d6cb0,0x8d20431572049b15,0x318a7252d043157b,0x4318a54d72046d4,0x318a7204314a8a72,0x204318aeb7b1d204,0x1c58a72dc04318a7,0x8a72046158a72041,0x318b54d72041a0d5,0xeb7204318b4a7204,0x8e2043157204318b,0x18b572043104e576,0x20e81f4318b72046,0xb04e768e204318b7,0x72043104e6204318,0x4318b6a72043618b,0x18b723a04318b720,0x204318bec74c2043,0x18b29779204318b7,0x157204d9d1562043,0xcfe0431579bd2043,0xc2d72046d31c2d62,0xc0431c2d7204314a,0xc2d7204615c2d72d,0x46d431eb72031ec5,0x15720431f81f5720,0x46d315ba72046d46,0xefe720fed4315720,0x20431a2e57204315,0x204315720490d156,0xd6222e043157000f,0x43154d72067d3154,0x2043154deb7b1d20,0x1554d720461554d7,132019]
theorem s9_l_6_7 : LevelN true s9_T 6 s9_d_6_7 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 2029 [0x327f227f3127f149,0xf527f1517f5427f1,0xd491827f3727f627,0xf19b5f356d4931e5,0x7fa27f315ea6f927,0xf3127fc17f1051b2,0x951301f93f5e1c27,0xfd17fb17f109313f,90939576950452775,0x10215327f1e17f01,0xa93f5e427ff17f10,0x9035b1a912010301,0x27f1fa5d931035d,0xf27f15e27f14927f,0x4906eb27f04a27f0,0xfb76f0302137f069,0x237ffc6f1ec6ffc2,0xb501d6f1300d6f15,0x6506921b6240c5e3,86552469033517860,73102153174052354,0x537f05d6f1212101,0xc76f0151034ea149,72459395108212961,0xf3f1d76f036e26e1,0xf01242121301024f,0x817f1010937f1837,0x17fa37f1837f326e,0x2010101036e537fa,0xb6fe76fd90d92010,0xed5e4b0007fad6f1,0x6b37f207fcd6f5e5,0xfdd6f01307f3a6d1,0x1023070793d93407,0x7fd37f1b6fc37f30,0xf2014b50230379e3,0x47f3fa5613d9f37,0x51fae45f54c37f51,0xd531147f5252d37f,0x101f2e37f5129da6,0x7f3040c6f5043695,0x137f347f13054024,0x7f547f1447f326e5,0xed6f41f76f236e64,0xfb37f237f1507f21,0x1947f4847f212747,0xffe3f212b47fa47f,0xf14242124f45f6a4,0x6e6f2e47fd47fc47,0x47f7e6f24615c47f,0x4f686f0a0e1070d,0x346e147f08e6f292,0x30d3046e30302030,0x57f157f2337f057f,0x304f1d2f786ff7d2,0x3457f357f4194b6d,0x40d303403b6d430,0x7f757f2657f557f3,0x957fc6d2503c6d85,0x57f1557f157f50d3,0xd1f1d5f07f9e6f2a,0x7fc57fb57f886f08,0x55f7a4fe57fa0ed5,0x5f5707f0e6f6f1d0,0x657f257f9b3616ab,0xae6f2d2f063d5150,0x57f14202d60be6f5,0x7f1e6f02d155f5f,0x4032030501069568,0x86f2267f167f067f,0xf467f1367f242fd9,0x2023020103020567,0x6f401247f02a3031,0x4267f303010326f,0x4032603010304124,0x2b6f667f623467f2,0xf2417d2b6f21217d,82210691496801127,0xac6fd6dd6d269123,0x767f867f23012125,0x67f867fa67f967f0,0xf01043d2fa86f01b,0xd41301014b0e1c67,0xa86f27d45b6f220,0x34027d4e67fd67f,0x6f504f4d2f4881f1,0x6f018d967f067f5b,0xd604f5d2f4981fc8,0xf20d4303209f6f20,0x36b6f020da67f167,0x41236b6f23243212,0x90303b67f23132,0x1204042040d86f09,0x347f0ce6f1e86f02,0xb2502077f303f67f,0xde6fafd31df86f0c,0xfcb56e177f0ee6f2,0xf8be6d477f31d377,0x390907ffe6fca2e6,0x6de47f39f37f006e,0x56ef67f667f567fe,0xfa5e5577f00f6f1b,0x577f177f1a07f3e6,0x255f520235677f05,0x20210356e66e1a5e,0x96f01647f01f6f1,0x421213010243f3f1,0x7f3077f21447f012,0xd296f02196f02087,0x3a77f977f13f6f5f,0x7f24c07f4e6fb5e0,0x4f4f3f8c2f196fb7,0x4c77f0b5e6355f8a,0x66e2977f1602d77f,0xc2f396f028d017f3,0xc4eb07f4f6d5f3f9,0x7f877f66ef6d4303,0x374e5e6f07d203a7,0x7f21e77f2007d250,0x90d20872e0087ff7,0xd187f655faa4ffed,0x7f21287f20087fd5,0x50230fd124487f38,0x5f50324687f587f2,0x887f5eed2787f175,0x25b87fa87f21987f,0x5d87f257c21c87f5,0x7ff87f17f4fe87f2,0xf21197f097f25298,0xd397f5151241297,0x97f097fd87fa87f9,0x6697f987f22b37d4,0x7f2151397f514242,0xf161214897f12179,0xa97f525997f25b87,0x7f5251197f565254,0x804f21250c97f2b9,0xf5b97f2502292025,0xf97f486e76e52955,0xd2f41a7f0a7f530d,0x6e4855f254904f26,0x244a7f3a7f54199,0xa7f06a7f40da6e52,0xd9a7f8a7f176e27,0x6e86e10aa7f12055,0xa7f1ca7f9bba7f5a,0x505155bc0e12014d,0x8a7fa55fc97f53a0,0xf596ef97f0ea7f52,0x7f5fa7f02ba7f9a7,0xb7f1b7ffa7f1020b,0x7f246105013a7f22,0x164b7f10104a7f3b,0x7f6a7f0a7f5b7f12,0x7f51a7f0201010ea,0x5050fa7f50ca7faa,0x316b7f2305010450,0xba4fb04f7d2f6931,0x9b7f8b7f7b7fb55f,0xa2131316ab7fdfd2,0x16cb7f121bb7f212,0x65db7f234323c04f,0xe77feb7f51c55f3,0x7f6b7f0b7f0f77f1,0x5130101e77fb6efb,0x11b7f5046f201f10,0xf397f087ffb7ff9d,0x7f3c7f94e2c7f1c7,0x13131b6e26b42d4c,0x1f02820ad0106b5,0x7c7f7b7f0187f395,0xf8b7f0398c7f237d,0xbc7f39c6e9c7f1c7,0x246f3903902bcc7f,0xca3903902b7fe47f,0xec7fdc7f8b9b7f39,0x20d7f39fc7f0390,0xf2081d7f2c7fab7f,0x3c7f02d7f0d7f8c7,0x55fca4f63d7f0ad1,0x66d7f5d7f44d7fd,0xf132dc7f0613b606,0x7f7d7f72ed04f8d2,0x7fefd2ec7f9c7f7c,0x6e037d130323261d,0x62bd6e816342d8c,0x7f74d16316b31303,0xfbb7f4b7f387f028,0x7f487fd0e174d9d7,0xf19a101021401089,0xf10bd7fad7f15cb7,0x46f10287ff04f701,0x310105b7f3b7f103,0x213623ad7f612141,0x61214bd7f1219d7f,0xf901f7201ad5e0e1,0x51adcd7fdb7f0587,0x4b54e55fa97f687f,0x30505045050e6e51,0x2363234e6e5cd7f2,0x23204505050ed7f3,0xfed7f7d7f2321870,0x210e7f3231603fd7,0xe1e7f12d2e35ad2f,0xd2f3e7f2e7f232f0,0x4e7f2e7fd2e314fb,0x67e7ff0e6e7f5e7f,0xe7f231316b313232,0x13e7f363234e6e58,0x48d8921045050103,0xae7f10209e7f2e2f,0xbe7f320270f7a8fd,0x470fce7f281d3e2f,0xf239e7f02323b3d,0xb17a93dde7fe3d67,0xe7f0b70f70ee7f2e,0xd10f7f2fe7f4e2fb,0xebce7fae7f281d8f,0x3f7f2f7f5e2f1f7f,0x16f7f215f7f4f7f,0x19f7f8f7f7f7f24c,0x4f011f1046d7fa4f,0x5142ffc2030b4f52,0xd12291624c52f102,0xf2af7f1b4f624fe8,0x4c0246d3b4f31bf7,0x4f1ef7fdf7fcf7f2,0x930173763034574b,0x7fff7f5b4f273d12,0xf38d1008f210519f,0xf108f0136f7f26b4,72905322612597256,0x2302408f7b4fced7,0x8b4f1508f7f7fc5d,0xff6e2152d2121010,0xf3d5f1040908f808,0x8f252d030307ea08,0xe08f2808fd08f4c0,0xf04908f30401f08f,0x7e4118f01018f4d5,0x8f0c08fa08f52d0,0x18f42218f19118fe,0x2518f3418f21f6e3,0xe08f1191618f421,0x32918f818f718f14,0x8f718f2b18fa18f,0x818fc18f4191023f,0xf2918fd18f132026,0x3d724f211fa0d470,0xd4a0d3213136f7fb,0x162d411931e3edea,0x28f19102030417e,0xf462d228f320127e,0xa018f320d08f2328,0x228f02428f092329,0xa328f028f262d27e,0x8f17e2628f528f49,103346609]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_8 : List (List Nat) := decS s9_W 250 [0xd615720467d314a7,0x91f204315720467,0x7d3157204311fe57,0x723a067d3164c206,0x3113d57204314aeb,0x1572045a154a7204,0xa72045a15620435a,0x70d31562070d3154,0x1562003d3154a720,0x21943154a72003d3,0x1943156219043157,0x14a6b1d204314a72,0x7dc04314a6b1d043,0x46154a720411c54a,0x4a72041a0d54a720,0x43113d62043113d,0xd314a62045a14a62,0x152003d314a62070,0x21904314a72003d3,0x8c314a72194314a6,0x4a6204316b4a7204,0x79204314a7059431,0x14ab96204314ab97,0x1572043179e57043,0xb1d046156b1d2046,0x6bd31562042a156,0x436162031afd562,0x31296206bd315b1d,0x20432dd5eb7b1d04,0xd57204300d5eb7,0xb7204300d5620431,0x43aa157204aa15e,0x4315eb7204aa1562,0x31562cc0431572cc,0xb62dc0431eb72cc4,0x411c5eb7dc0431e,0xd5eb7204615eb72,0xeb6204300d52041a,0x20431507d7059431,0xc0461562dc046157,0x7d62dc043107d7d,0x6a6dc04361620431,0x2dc04316b7dc0431,0xc04316792dc04317,0x1d56dc043129679d,0x56204134d562041e,0x920411c57204b0d1,0x1c5b96792411c567,0x61720411c2957241,0x7204317a5720432a,0x39361572046156a,0x361f957203931562,0x4361572031f95620,0xa95624361a957219,0x6162042a61572431,0x5720467c1572042a,0x204617a5720461bb,0x46e9d15720417a56,0x9615620394615720,0x176d572039155203,0x95620461f9572046,0x562190461572061f,0x620461a957219461,0x52041a9562461a95,0x72048c6157241a95,0x4616b5723a04615,0x3b6157204614b572,0x46157043b6156204,0xba6204615ba74c20,0x5720461ec5704615,0x7059461562059461,0x4615b9779204615,0x461295704615b962,0x31562043196d5720,0x562041d3e562a6d4,0x20402d156204147d,0xd2957792041a0d57,0x35e20431572041a0,0x8c3157204313bd57,0x572043193d574c20,0x23a4315723a03b31,0x315723a4315b9779,0x20431539d7222d04,0x43157f1d2043157,0x572031ec6b5726cd,0xd20431572043164d,0x5ba72041d43157dd,0x7924314b5720314b,0x315b0e72032e4316,0xfd5620431b0e6204,0x6201d04315720412,0x24316c56201d4315,0x1560d74c203b3157,0x3162043160d62043,0x204312cd572f2e04,0x43180d572049a156,0xf1e720431191f620,0x620431f1e6204315,0xd0431572045cd15,0x91f72031ec5ba72f,0x43174e572043152,0x15da726ae0431572,0x1779259431572043,0x431d957792b3d043,0xd956792043d95720,0x779204381d572043,0x41c4e5779204aa15,0x5779243129577920,0x91d31562043142d,0x295b972020d31562,0x720431e4d2972431,0x59d12957204311b5,0x9572045a12957204,0x7201a3156201a312,0xfb315620fb31295,0x34d7205943134d72,0x43134db977920431,0x3162043134d29720,0xd31ecd7630f0594,0x31620431ecd6204b,0xd313dd620cbdb0d,0xd31720313dd520b,0x4b0d31a9779204b,0x31b970594b0d3162,0x4b0d31b96204b0d,0x11c3c6204311cda7,0x31779594311c6204,0x431d91c77920492d,0x1c6792043d91c720,0x204381d1c72043d9,0x1c62043142d1c779,0x204311b1c72042a1,0x36135d62051d3616,0xf2d7261d04361720,0x6203931bb6204361,0x90431bb72031bbf9,0xbb9720431bba9721,0x257d04361704361b,0x3617a720425d3617,0xa620394317a72039,0x4317a76d72039317,0x97a620361f97a720,0x720437c17a72031f,0x317a4a721904317a,0x7a720431a97a7204,0x43617ab970594361,0x1f720391f4317a70,0x17ab2d7204317a49,0x6257d04317a72043,628950065]
theorem s9_l_6_8 : LevelN true s9_T 6 s9_d_6_8 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 2146 [0x10d728f12c04518f,73045569931649305,0xf928f4946f210d13,0x5b5f4102318fa28,0xf7010c28f1b28f72,0x24f411fa1db0d670,0xf31f28fe28fd28f9,0x527f7fe3d5130038,0x5ed138fb0d315130,0xffa151453e82e51e,0x338f238f2d28fc28,0x42a6f8f7f09de7f3,0x2f4511fc28f438f3,0xf0538f2a6fa24f7e,0x6f23738f638f4e28,0x8f838f3a6f23033a,0x938f51638f238ff2,0xb6f1d2b38f10a38f,0x3656f1d9f7f93d13,0x38fd38f62ad37e31,0xe92e048fa1df38fe,0x38f150d148fa4e63,0x8f3448fab1248f04,0xf938f738f338f103,0x37e15748f648f548,0x8f624948f848f103,0x50d838f538f101a4,0x8f624fa057d47dab,0x58ff48fe48f301d4,0xa8703077937158f0,0xe48f5e13f760f77,0xf48f0967d76d47e3,0x558f365f458f3035,0x65f658f3435058f0,0x8f458f47e02758f4,0x8f5172d37858f165,0xdb58fa58f37e3615,0x42c504c58f72d86,0x6982d6b132557e04,0xe3ab5068f1792d10,0x7e368f268f102a67,0x272d758f558f67d7,0x10568f19c0748f10,0x968f868f768f668f,0x8fa68f568fb24f10,0xe68f12d68fc68fb6,0xd9c10ab19a1010eb,0x448f2123a5b1491,0xe7f42e68f868f121,0xc24f1711f410310e,0x1201061f68f0968f,0x278f178f0078f102,0x78f0478f378ffc71,0xf0778f678f2b28f5,0xd46d0b70f203878,0xf9e2ff51f911f52c,0xf5a6f46d0978fd24,0x28f39428f418f596,0x2ff51fb78fa78f0b,0x6fa46fdd5fc78f9e,0xf78fe78fd78f395a,0x8f0088f1678f378f,0x6010624163288f18,0x41e4ed388fc0d101,0x588f19488f73ea2e,0x78f478f13a6148f1,0x4b502d13650088f7,0x8f3ad5102502d142,0x8fa78f7ab4e83e68,0x8f878f578f87e024,0x11f648f1888f5118,0x8f2a88f988fe24fa,0x51e78f291b88f5d7,0x68fd88fc88f87e01,0xfc39596f05f78f27,0x8f212105278f1010,0xf88f988f848f1e8,0xf118f87e098f87e1,0xf298f198ff88ff24,0xf9848f10123a398,0x498f513570203049,0x498f798f698f598f,0x1f51503130337e1,0x7a898f102a0598fa,0x8f698f414f1068f3,0x8fb98f1313a98f99,0x20f7f798f1031536,0xc98fb88fa48f1421,0xe98f514fd98f1194,0xff98f2dbd1b2e212,0xd2f1a8fb2e1210a8,0xa8f965fdb4f614fc,0xb5a8f97e13a8f192,0x5ec47f6a8f97e125,0x8f616e98f127a8fb,0xc2e8a8f97e696df9,0xdba8faa8f9a8f93e,0xf16da8f5b1ca8ff5,0xd47f6a8f1630f0a8,0x7101a7e01624a5e,0xf29a8da1d129283d,0xc7eb7e3052302134,0xb8f2b7ef68f30a7e,0x6dff7f058d42b8f1,0xe2fd7e4b01f3034b,0x3b7e30db6d4234fb,0x6d24b8f3b8f43030,0x5b8f340dc6d2303c,0xfc7e63613b8f1b8f,0xb8f1368d14b8f2b8,0x46f1bb5fa2dd01f6,0x8f7b8f10abc7e9b5,0x7ee7e019b29b8f8b,0x1010103a2abb2d1f,0x9bfb8feb8fdb8f29,0x8f0128e18e08ea6d,0xd26c8f5c8f4c8f3c,0x8f8c8f7c8ffe2ff3,0x29261e6ed0ac8f9c,0xfbc8f1c4f734ff3d,0x1f7f1ec8fdc8fcc8,0xd1fc8f429f3d0229,0x834f814f290d8f7e,0xf40d40c2d38e212e,0x6d8f5d8f4d8f3d8,0xf77d45d8f7d8f00d,0x3a48ebd8fad8f9d8,0x8ff7ee7e7b8f47d2,0xf4ed8fdd8f08e0c8,0xfd7e7c8f198f0a68,0xf2c4f934f0f2fbc8,0xfd8f08e77d40dd65,0xf2e8f47d1e8f0e8f,0xf48e5e8f44e8f3e8,0x7fd7e2f7f7e8f6e8,0xc88f668f47d419af,0x7e1f2fdd2f19098f,0x65ffb4fa34f914fd,0xfae8f9e8f8e8f19b,0x2de8fce8f30d0be8,0xf77d240fe8fee8f4,0xb68f218e08b8f0f8,0x8f21930d77d298f0,0x4fb34f2f2fcc8f8c,0xf8f1f8f18ee65f3c,0xf8f5f8f4f8f3f8f2,0xe0e8f297f8f0b2d6,0x13a58e9f8f187d28,0x98fc68f3a28e9b8f,0xf8fbf8fdc8f9c8f3,0x4c4fef8f61edf8fc,0x1e8f9d8ffd8ff65f,0x65b87d9b1f8fee8f,0x558e109f009fff8f,0x557d87d3f8f3e8f1,0xd209f6edd88f157d,0xec8fa2dac8f50d87,0x2e8f6d8f075f5c4f,0x2f8ffe8f4e8fad8f,0x9f309f14f8f0f8f,0x2d13a14509fe27f4,0x8e709f609f1a14fa,0xf7fb09fa09f909f6,0x57d528f218f1a2d3,0x9fc09fa2d7edd88f,0x8f68ef09fe09f1d0,0xc4fe91fa2dc81f5a,0x19f119f019fc65f0,0x910d419f040319f2,0x519f62d609f40211,0xf0919f819f88e78e,0x19c19fb19f52da19,0x1e19fd19f402709f,0x19f19c2d029f098e,0x2102a8e229f129f0,0xf8fbd8f2193a628f,0xd0278e429f1309ff,0x4a8e2119f4529f00,0x8f0124212219f190,0x9f009f21948e271,0xb7f0319f424098e4,0x629f5b7f1018e8f3,0xf8f3a5f8f6e8f01e,0xe9e8f29729f01219,0xa29f929f829f5168,0x9fb29f1b7f1ae8f0,0xe8f11e101d29f2c2,0xf13a088e58e6f8f7,0x3909fbe8ff29fe29,0xf2ff8d529008f010,0x5f7f1039ff01f513,0x4ffa1194139fd48f,0xe24f2f12291202d3,0x4fa11921e239f122,82254431218219233,0x3828f1031b8e24fa,0x7d4b46f210d13010,0xa0da3d2739f639f9,0x78e17e1213fdb11f,0x12696d939f30839f,0x819f262d0321088e,0xa919f19030427e21,0xb19f1e5f10457e02,0x1c19f452d030307e,0x2618f4012f6e739f,0xd18fd19f2031191,0x32e19fc18f419103,0x9f6198e2a39f839f,0x2c39f1029f296db3,0xd2303c8e2d39f503,0x39fd6d24212321c2,77300012314515165,0x29f229fc46f21231,0xa8e4d8ec39f049f4,0x449f349f049f249f,0x549f05c19928f20d,0xd44ad103928f4e8e,0xd20d41971e8edfa,0xf34f1d11fd8e97d0,0xc301529f414749f0,0xd6f2f5ad208f2105,0x320a28f414308f78,0x4f7f2fe81f45ad30,0x9f4639f3a4141904,0x49f23219449f4024,0x1232323234e5f238,0xa39f23a2120a18f2,0xf3849f6e5f23949f,0x4a49f190949f349,0xa49f419b49f40091,0x29f1082d1e88f212,0x32f8ed49f16c49f6,0x2c0d408f0c3d2031,0x8fbfd41d161ff11f,0x8f2f8e92d998f09a,0x59f09e059ff49faa,0x390ca1be6d359f02,0x559f459f898f092d,0xdd46f8f5f659f41d,0x729fba8f7a8f39e6,0xc49fb39f939f439f,0xa8f8b207a98f009e,0x9f759ff49f0759fc,0xe6302059f3b61685,0x129c077e10209e19,0x341088db29fda8f,0x2929f14224f021f1,0x29fa29f121067e21,0x1040a59f15d49f2d,0xd121f2b0dd3d0720,0x9fb59f136244b36f,0x2b59f4078f3043c5,0x34f6d508f098d19e,0xd424f1e2f4221f30,0x203a59f19ee29ff6,0x230307d24c59f230,0x9fd59f201f29f07d,0xff59febd2b77f0e5,0x69f4a920e59ff98,0x69f677f200a8f102,0x32269f3215010241,0x31a8f23233f21012,0x22a8f4175f5269f2,0x8f24469f369f3693,0xf02669f3569f033a,0x9e613106997e2769,0xf5569f369f5a8f12,0x2329e61313031969,0x1612a69f102a6a8f,0x49669f469f144f12,0xe27f1b69f969f010,0xfc69fe59f513d59f,0xff69fe69fd69fb69,0xf10698a8f179f079,0xff59f039b77f0c69,0xd69faa8f2079f9a8,0x1b390ca39279f039,0xfba8f7a8f39769f0,0xf0a90e69fca8f179,0x9a1069f01da8fa69,0x677f0244f129e010,0x9f379f30451a169f,0xf504579f33c8f547,0x90f804c8f779f679,0xf1063979f879fecf,0xa79f1021603025c8,0x79f301a6c8f3b79f,0xc8f531aff2fa79f8,0xfb79f979f3031a37,0x9f379f038c8f2003,0x9c8f04d103fa9367,0x779f479f026c8302,0x79fc79fac8f203f5,0xfe79f303f579f02d,0x10301189f089ff79,0xf1306c4f349e90f0,0xb15f4489f389f289,0x32589f03031a230,0x1ee79f9ed1a301a2,0x689f321f1a2289f8,0x8fb97f0789f3a44f,0x2031a21a02889fbc,0x389f91ef79faed23,0x20cc8f27c4f0b44f,0x9fa89f06d070989f,0x81489f089f147fb8,0xdc8f8c4fc89fc44f,0x9fe89f3492d89f02,0x99f21189f81370f8,0x199f2ec8fd44f00,0x9f299f0d89f2989f,0xf2030e44f2499f39,0xc02099f820320589,0x1e599ffc8f1599f6,0x83030779730054fb,3648286]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_9 : List (List Nat) := decS s9_W 237 [0x317a7204317a33d7,0x720425d31620425d,0x317a4b723a04317a,0x29720594317a7204,0x2039316a6204317a,0x1a96a721904316a7,0x16a62cc046162043,0x721904616a720396,0x94616a620461a96a,0x12fd60594316a605,0x361720361f962046,0x2043611fd720fd04,0x3e9d1720393e9d16,0x2043e9d1a9721904,0x931f962043614dd7,0xa972190394317203,0x398c36172039431,0xb361620393616b72,0x617039361ba60393,0x4361c3d72043d43,0x14dd70394361b972,0x7203937c16203936,0x9039316219039361,0x61a972039314a621,0x16203931a9620393,0x5d203961620399a6,0xc3d7203943d36177,0x390a36162039361,0x393617059393616,0xb962039361b97792,0x1620393616039361,0x7920393162059393,0x3931296203931b96,0x617204361591f720,0x99e43617289e043,0x176d72031f976d62,0x431a976d7219043,0x1f970436176db972,0x20431a9f97219043,0x361f972037c1f96,0x94a6219031f96219,0x620361a9f972031f,0x59361f962031a9f9,0xf043160361f9b960,0x96204830f3162730,0x2031f94b623a031f,0x31f962730f031f96,0x6205931f9620830f,0x4361ab72031f929,0x4613c620436ab62,0x6118d620e2d36162,0x7c17204361a97203,0x7219437c16219043,0x9043669720436169,0x3612d72043669621,0x72190431a9721904,0x19046172190461eb,0xa719043b361775d2,0x59436171904361b,0x61b9719594361619,0x619cb04361719043,0x19043169704361b9,0x9043696204316962,0x43133d7204369521,0x1721904312d62190,0x90431eb7219043aa,0x8c31721904361721,0x723a190431721904,0x4314b721904316b,0x17219043fd317219,0x4314fd72b9e19043,0x72190431c9e72190,0x1904317219043b31,0xec72190431ba74c2,0x1905943172190431,0x5943161905943162,0x31b9719594315219,0x97190431b9621904,0x1943129621904312,0x65a1620436113d72,0x36162070d3616204,0x620431a94a72003d,0x3614ab972431a94a,0x1a9720436144d704,0x5d20461a972042a6,0xa9ba7043b361a977,0x97594361a9604361,0x43144d62043144da,0x31a972042a1a9620,0x3500f1a9720400f4,0xa977920431a97204,0x431a96b723a0431,0x31a972043b31a972,0x720431a9ba74c204,0x9431a9620431a9ec,0x929620431a929725,0xd52046128d62431a,0xd62086d615204128,0x5dd4361720461e4,0x3154e6205dd43162,0x361720461c1d6204,0x20436193d723a08c,0x43110e62043a8e16,0xb3616204690d1620,0x163a04361b973a03,0x436139d622d0436,0x6dd3162046dd3617,0x36162043bfe16204,0xb76cd043616f1d04,0x943616b7203614b6,0xe31620436164d705,0x1620438ee1620472,0xddd0436162046e3d,0x614bba6041d43616,0x16c7201d04361703,0xc64c03b361620436,0x2038d43617043616,0xd4361620436180d7,0x3617204361da707c,0x7594361b96790594,0x4361da60594361da,0x613c6f9d05946160,0xa9e720436d960594,0x720431a9e6204361,0x471d31620471d361,0xd36162091d361620,0xd60436129b972020,0x71d361b970436142,0x36160471d31b9604,0x60483d61b960471d,0x1d361b96042a61b9,0x3615020d361b9609,0x11b705943616020d,0x616201a361620436,0x6205986d31620fb3,0x931f0e62086d3129,0x1f62031f0e296205,0x20bfd43162043169,0x930f7200ed431297,0x431930f6200ed431,0xf620431e4d3ae720,0x91f0431620431791,40]
theorem s9_l_6_9 : LevelN true s9_T 6 s9_d_6_9 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 2305 [0x8f699fb1e20c89f1,0x6d0699f17e90f0d,0x999f899f799f154f,0x149484f149ea1491,0x99fa99f303101014,0x99f10d99f2c99f0b,0xf01a9f0a9f2f99fe,0xa89f3a9f212722a9,0x4a9fe89f23234920,0x50b7e5050504030,0x7e10560505a9f615,0x9e0534050505050c,0x50339e7a9f056033,0xd502050305050510,0xdd2d50408a9f30c2,0x8f1363ba9f040de2,0x9f038e4161c2d53d,0xa9fda9f324d8f3ca,0x9fea9f5d8f2ca9fb,0xd00b9f3fa9fd2d8a,0x4204589f036d8fe2,0x1b9f377d20430303,0xe2c5f3b9f0322b9f,0x49e30329d8f14ed4,0x23610306b9f5b9f,0x9ead8f24ee4e0303,0xab9f40a7d38b9f15,0x24523cb9f03b7d20,0xb9fdb9f3bd8fc1d4,0x259e49e30232532e,0x13011b9f4fb9f48e,0xb9f0c9f53c5f5b9f,0xf2b9f41000d5030f,0x2eb9f166f8b9f6b9,0x9f2689f092300930,0x3c9f52c9f1a3031c,0x8e5f2d5c9f34c9f,0x2d5d2d39e1a7c9f3,0x54f403fbb30fd8ff,0x1e0bc9fac9f9c9f2,0xf975f9c4f1acc9f8,0xb8f76e157fd4edc9,0x76e446e1e8f0e8f1,0xd9f39efc9f4ec9f0,0x9e2d9f30a7d1d9f0,0x6d9f69e4d9f3d9f4,0xd9f357d9f0369e04,0xd9f347d5a75f03d8,0xe8fe2dbbe7e503da,0xd9f486ebd9f09ed2,0x3f30b7d30f7ea7ec,0x57fe4edd9f354f50,0x4e8f3e8f2b8f86e2,0x59e0e9ffd9fed9f,0xf30b75f31c9f789f,0xe9f3dd8f4dd9fdc9,0xf5fc9f03e9f2e9f1,0xa7d56e9f5e9f44e9,0x9f5ed9f0d9f1b9f0,0xb7d3fb9f21e9f7e,0xd9f2b9fcb9fdd8f5,0x9f28e9f166ffd9f1,0xe9f2d9f529e9f588,0xfae9f35e8f2e9f40,0xf343be9f5530f8e9,0xfbb36e8f54d9f3d9,0xee9fbbde9f01ace9,0xf9f5cd50fe9fe7e4,0x9f43f9f2f9f1f9f0,0xf7f9f6f9f5f9f24f,0x69e454f603f038f9,0x7e8f0a7f3e9fad9f,0xb330d5f2d03d301a,0xc9f54539f9f530fb,0xf9f0af9f3038e8f4,0x246e9e8f3a7f01ab,0x7ea7e04030af9f69,0x8f4a7f0364e2a04f,0xf9f03cf9f02abbae,0xf5275f30ef9f345d,0xf9f40432cf9f3be8,0xaf40302ce8f1063f,0x9f31de8f05106000,0x3d200afff9f30da,0xa9f5ee8f10af0b9f,0xb0220affe8f0f2df,0x30303030af30303b,0x308d9f30f8f03030,0x2dc75f50af540af0,0xe2d5060af03d18ee,0x703f303030301f8f,0x90af80af70af554f,0xd75fac4fa0af91e0,0xfb0af5023b8f557f,0x379e02e0af79ec0a,0x75fd2d5f0af05c9f,0xf3020d2df2d01afe,0xe11af0aed30302f8,0xf803f303021af2a6,0xe657ff75fbc4f654,0x9f4f8f3f8f4b8fa6,0xafb0af52531af98,0x30241af0205f8fc,0xf8f6a7f01af79ebb,0x232310301030326,0xf303050203023203,0x930303030305051a,0xaf2c9f185f306d4,0xf506d49f17f61af4,0x71af50af3c9f3185,0x3db8f53427f181af,0x9f3b3ea89f53a301,0x5b89f09313f5e14c,0x8f4191af3034285f,0x8f51a1af304313eb,0x89b3e2df2d1060fb,0xaf91af49b1af71af,0xf61af5128ec1afa1,0xf385fe1afd1af81a,0x2180135302aff1a,0x5fcc4fc89f804d02,0x9fbf8f70af9c9f48,0xafa58fd1af80afac,0xaf22af7a7fcf8f12,0xf2f04d52af42af32,0x2af82af72af62afc,0xa9f5a9f7a9fa2af9,0xafbc9f3b9f7c9fe,0x1af90af30af60af1,0x5f3912af858fd6eb,0x8f7a7f957f266f4c,0x9fb2afdf8f7f8f5b,0xafe2afd2afc2af7a,0xe1afa0afcc9fec52,0xf2af02ef8fa9b58f,0x87da912af13b2d02,0xec9f022af5b2d131,0xfc9fb2af13af03af,0x53af43af33af23af,0xf0ff8f5c5f56c2af,0x49e0d2af3030363a,0xe2af302009f366f3,0x8f5136b0af3d9f8a,0x5d89f13d373af09f,0xd9f3f2af32af83af,0x93af03af531c0af4,0x9e69e052af3a3af6,0x9f242af058e72d17,0x3af5109f13e0af6d,0x38101bb012021601,0x1e8954fa03f1d2e0,0xe7fb3af685ffc4fa,0x8d2023803020a1e4,0xf14df91f191f839b,0x8fb57f1e4f7cd544,0xafd3afc3afa03fd3,0x39f3afe38fc57fe3,0x34af24af14af04af,0x54afa58f858f44af,0x94af84af74af64af,0xf37d6e7ffd7f5e7f,0xfc4afb4afa4af84a,0xd05aff4afe4afd4a,0xf25af815afda0f14,0x9cb5f55af45af35a,0x38fd57fa57fe46f3,0xf65af5a9fecf38fb,0xfa5af95af85af75a,0xde5afd5afc5afb5a,0x89fd6ef5afa4af37,0xe06af8a1e61a3f00,0x48fe57f2bd6ef0,0x6afb58f709009202,0x6af46af36af26af1,0xf3af246af027e7f5,0x6148f5676af66af0,0xaf1596af80686af0,0x2d03dec06a6af004,0xf665af030250d13d,0xc6af075af1043b6a,0x3e6afd6af230306,0xf4085af07aff6af4,0xf103095afc58f17a,0xf237af327af6014a,0xaf857af0924af47a,0xf6306b9f337af667,0xaf6f6af377af8e6a,0x944af97af87af234,0x8a9f60a5af387af0,0x614e0b5af302a60,0x303202b7afa7af3,0x303d5af0630c5af3,0xf13142d068f0e5af,0xaf54af754f13dc7a,0x68fd7af117af3116,0x3d26af64afe7af33,0xf142df7af35375f1,0xd113d3291f13d421,0x3af18af08af13d4c,0xb5f36af06af74afb,0x47af3a6af86af13d,0x48af38af28af97af,0x4af368af58afb2d6,0x1e166b88afc7d10a,0x47e672d46af84afc,0xf5af163a8af98af,0xaf6b36b8af50c7d3,0x5030c7da3e56af94,0xc8af158ff0af7d9f,0xe347e5030c3ee89f,0x34885f5f89f0989,0xf3538f5e8af458f3,0x9af658f30430f8a,0xfe8afc1af03838f5,0xaf19af57d51ab09a,0x573af329afc8af02,0xad9f0f8af89e39af,0x9fa9208a972d01af,0x2d209f11afbd9f09,0xb29af21afcd9f12b,0xaf69af59af49af59,0x309f6c5f31031079,0x1409f466f59e3021,0xda7f103589af16b5,0x3020c09f1a999af,0xfda7f717f1202149,0x99af0d09f509f6b8,0x5bb54f129e0109a1,0x103e09f019a4a9af,0x168ea9b9af20f09f,0x9f10609ff27f303,0x2303019f2316907,0x303c9af124e119f2,0x1319f03020219f30,0xaf137ff5ed9af510,0xaaf909f50f9afe9,0x53af503a9af1aaf,0x59af23af304e9f3,0x9f04aaf53aaf2aaf,0x9af0269af33af35e,0x9af43af6e9f53af4,0x419f202023a7d027,0x1236125aaf04a7d0,0x3a0310d213610430,0x2cb6af1019ab9f20,0xf7aaf6aaf45aaf10,0x4303a99f093028aa,72986949155745840,0x1303430a99f62d41,0xf519f4b85f391f30,0xc85f491fc99f36aa,0xaf7aafc6af340434,0xf378e23402baafaa,0xe1daaf2caaf31aaa,0x3eaafd99f5baaf88,0x4030303819f4d6af,0x7d030919f40e6af3,0x4b7da19f202023b,0xd2141043faaf0143,0xf257ef6afcb9f052,0x7af30100baf20b19,0xfaaf8aaf03c19f20,0xf02baf211baf0baf,0xf99f093017af2daa,0x3f99f032040a9f03,0x11baf3236034e85f,0x136034e3e53baf03,0x4343a34095f1a9f3,0x503d19f413401313,0x8c5f41434baf2a9f,0xcaaf322baf3e19f5,0x36306998e2023232,0x38e4161c2d4129f1,0x25baf229f0302a30,0xf5bafc1d0a8e2403,0x32db9f02121626ba,0x321042429f19c5f2,0xd52300c9f5a7af1,0xbafc9afb7af04100,0x33a9f8a323013026,0xbafd9afe7af09f9f,0xf05142d60af9f8a7,0x82db6e30199e58ba,0x1210bbafabaf08af,0xafbe9f0131199f8a,0x2d18afc7af83af31,0xaf5629f0b7f89af8,0x13bbaf10cbaf13ab,0xdc6e06ebf9fce9f0,0x29f2b7f039b9af92,0x1de9f017baf0397,0x829f60303ee9f01,0x499e0163604dbaf,0xe9f03929f4158af3,0x29f267e68af164ef,0xaf58bafebaf0120a,0xdcf9f0fbaf89e1eb,0xf01399f012299fc7,0x9f4b7f77e88af0f9,0x32caf1caf0caf6b2,0x163caf15f9f1f9f0,0xfd79f104caf1099e,0xfb03f299f5caf499,0x606141af2f9f0c54,0x1607caf6caf2c29f,0xcaf01013f9f01204,0xf9f01a9e0213caf0,0x9f012041caf01014,0xa9e122caf01015f,0x8f9f2021016f9f01,0xa1d29f239afa3af1,0xf303210106b13258,0x9f031aafb8af0df9,0xf98af3234775f54a,0x430fbaf3e29f5e9a,0x3f29f5f9afa8af30,73466086960418896,0x5050103030504303,0x2102102101040504,8208]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_10 : List (List Nat) := decS s9_W 230 [0x30f31620431991f6,0x7203119d6a623a0a,0x3197d62cc043197d,0x3172cc041a0d6204,0xcc04314b723acc04,0xf3152cc0b30f3162,0x2cc043119d720b30,0x5943162cc03119d6,0xa4e7cc0431b96cc0,0x431a4e620a6d431,0x172a91f0a6d43172,0x1f0431623a0a6d43,0x6a73a03b316a62b9,0xd04316a63a059431,0x16a620431c91f622,0x314bba6a6041d43,0xd4316a604316c6a6,0x3160bfd4316a607c,0x9431da6a70bfd594,0x316a70431da6a605,0x20d316a50ad0594,0x43147d7201a316a6,0x62043147d2972059,0x4314ae720431c2e,0x972b3d5943162b3d,0xd4312962b3d04312,0xe72b3d04314a72b3,0x3160e6204302d160,0xe62028e302d16204,0x31b4e520302d1b4,0x2d1679204302d172,0x4302d1297259430,0xdda724302d12962,0x2041a0d3c620431a,0x9a0d67959431a0d6,0x72042a1a0d62043d,0xa1a0d6204311ba0d,0xb523a031e9e62045,0xa0d4d8c1620d4d16,0xd4d1523a0d4d1523,0x41620d4d1ba54c20,0xd4d412962059d4d,0xc1d620431c1d2972,0x41c1d54e623a08c1,0xd296205941c1d620,0xf52043f4e52041c1,0x6204316c62041c30,0x4369e1623a045e31,0x1f1535e059431620,0x3162020d315204d9,0xbd620fb315207cd4,0x594313bd623a0313,0x1b5d6208c390d160,0x2972031b5d5208c3,0x8c39a1623a08c31,0x3149e5208c9a152,0x8c316208c3180d62,0x72048c35a172f0d0,0xf431620d30f43129,0x201a8c3129720d30,0x91f62043193dd6e7,0x3193dc20f720431e,0x3d720431f91f6204,0x3193d29720594319,0xd17203b390d16204,0x4390d1720594390,0x97204390d1b97792,0x31e3e6204390d12,0x723a01d03b31723a,0x316c623a03b316c,0x4d5203b3124d623a,0x723a0431da720312,0x59431723a04313c,0xa1723a043d96793a,0xa0e30f31623a043a,0x43167922d0431623,0x623a0432a17201d0,0xa020d31623a042a1,0x29b972d4e0431623,0x23a04311b73a0431,0xfb31623a0435a17,0x12962f0d0431623a,0x4312939d622d043,0xe4e6222d0431e4e7,0x1720431e6e620431,0x100f16201d22d043,0xc6203d9d14b62043,0x943d9d17203d9d1e,0x162043d9d1297205,0x6204d1d152043d1d,0x431296f1d20314b,0x8cd620430a1f5f1d,0x6cd043129620314b,0x64d6b62031b5d6b6,0xb72041d316b62031,0x316c6b620314b296,0x3c72d4e059431720,0x9431296b7204316b,0x6b72043180d29705,0x1a31296b720435a1,0x62043164dd10f720,0x164da7e720431dfe,0xba6204316de62043,0x5943164d7203164d,0xd172043164d29720,0x3e3d1297792043e3,0x43162043ffe16204,0x41d431cfd7ddd059,0x103e620431cfd620,0xc72041d31ba62043,0x41d43162041d4316,0xba6041d431b96059,0x35cd14b6203124d,0x4bda72f0d0314b62,0x620314b21e620431,0x43aa14b72043d94b,0x314b62042a14b620,0x7204311b4b72020d,0xfb314b620435a14b,0xcba62f0d03b31620,0x201d04316c720316,0xcd6201d04310cd7,0x1d0431f3e720431,0xd16201d043edd172,0x1d0431b0e72043ed,0x316201d059431720,0x1d0431297201d594,0xe6c7201d43129620,0x20431d9e620431d9,0xd316c62043300f16,0x6c64c20316c62020,0x204316c297259431,0x3b39a1624316c296,0x3159e5203b9a1520,0x9a17203b3180d620,0x20439a1297205943,0xa17d162049a15ad6,0x162049a160d62049,0x2049a1296205949a,0x1e29620594101e6,0xf64c204313c72041,0x943180d7204311a1,0x3164c20435a17205,0x38d431297202a1f4,0x2038d431f30f720]
theorem s9_l_6_10 : LevelN true s9_T 6 s9_d_6_10 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 1496 [0x408b5f4010201012,0x521f010504505030,0xf09d0727959caf05,0x30505688ff57fd54,0x205050450504050,0x95f509caf5621f05,0xbcaf6ad54acaf502,0xcaf010278fccaf10,0xf937f10492f9101a,0x4012040501010039,0x504502040530dcaf,0xaf42040401450104,0x15020201210202dc,0xf15ecaf821f15020,0x1f1010bcaf8a0eca,0x4050504020201036,0x9230fcaf217a2105,0x1213041daf0daf2d,0x43132daf128cd130,0x34324daf51302b9e,0x121624b9e01f3e32,0x21303215daf239f2,0xf15daf21239f7d4f,0x4313169121914e54,0xaf026daf1047f012,0x18daf513069027d,0xdafb8e5030246351,0xdaf3b8e495f54369,0x8a8daf2daf17a496,0x99e01031fcaf3210,0x3907daff8e390101,0xf0d927101010439f,0x1daf59daf4daf0da,0x59105910595fb9e,0x20adaf410204202,0xdaf010404f54f012,0xf2cdaf096e40404b,0x5015104101020dda,0x50bdaf505050450,0x1242fdaf2cedaf43,0xf10191eaf00eaf19,0x101012010d22cb6a,72501706275860268,0xaf01010204eaf201,0x46eaf05eaf31424e,0x101010828f243610,0xeaf0310202020210,0x2420301305031037,0x700f7eaf7aaf140,0xaf8eaf00eafadaf1,0xceaf0beaf4aeaf9e,0x8aaf1064f012deaf,0xafbdaf069eeaf010,0x2167f04297d404ee,0xfeaf96e04040639f,0x39f2267f0400faf4,0xdaf04041faf97d07,0xaf2faf03ddaf204c,0x69fdaf540edaf53f,0x9edaf24faf690310,0x243eaf5069106906,0x304509e902303209,0x23030435faf03030,0x1412aaaf317e2024,0x26927faf136faf20,0xaf9faf40428faf40,0x13243240baaf12af,0xfaf1020e9264f2e9,0xd1e130dfaf1c9e0b,0xf0c9ebfaf2032030,0x230c9e32ffaf3efa,0x95f0d4f0464fc03f,0xcaaf3839f2467f8,73740890556062895,0x7f0ca00bf06faf12,0xa039ca7faf939f56,0xaf0232310bf0ca0c,0xfaf69012020bf68f,0x202a320bf10bf03,0x1019aafaf129faf1,0xaf101201019a30bf,0xe01010daaf40bf9f,0x360bf03d9e00bfd9,0x50303203270bf502,0x303080bf30360bf,0x1f50303030470bf3,0xf80bfeaaf090bf92,0x995fa21f52045921,0x123027e412103030,0x2040421012a0bf12,0x424b0bf40bf21f6e,0xcf5f214104c0bf0,0xbfd0bf007e26f6f,0x1bf11bf01bff0bfe,0x2a41bf02a0231bf2,0x31bfd0bf0baf23d0,0x1bf71bf57e0461bf,0x2161bf006f91bf8,0x30305020323faf69,0x1cd1010420204210,0xbf0323da1bfa0bf0,0xfeeaf04102baf241,0x101010105eaf161b,0xd9eb0bf40bf1d9e0,0x4571bf450103040,0x230320942381bf69,0x2f305090e9618f21,0x22cd04b1bf2030a2,0xfafd1bf24c1bf040,0x2f1bf4023e1bf204,73132432189431872,0xbfb21f50e9301013,0xbafe9173fc21f002,0x1f50245b21f0e904,0x503451c18fb95fd2,0x1312bf502a103030,0x101690422bf10130,0x32420230323102a,0xe32b1bf3a39f2323,0xaf112bf01032bf04,0xcad1bf39ca03105e,0xaf620b39f667fca0,0x22bf010103e1bf4f,0xbf5052c1bf010101,0xbf42bf20303230f1,0x2700fc9e0700f352,0x4f21025052bf42bf,0x4f20e1e1d4fe1e76,0x8ef39f269e1e2056,0x9f23032462bfc8ec,0x3069305030c8ed3,0x210dfaf103030503,0x121032120dfaf210,0x3d72bf050101238e,0x2bf5baf049f867f2,0x101b2bfa2bf92bf8,0x50305030302a0310,0xf5a67f042d8e4040,0x2bf0482bf0c1d249,0x7f92bfc1d0d2bf4c,0xfe2bfd8e0349f5b6,0xa2bf06baf423df2b,0x3bf23503bf23b2bf,0x33bf4323bf25031,0x64f43bfe03f04045,0x63bf4013f0453bfc,0x4591f73bfe03f040,0x93bfe9ee64f113f,0xc2bffeafe9e43034,0x3bf4e9ea3bf0c64f,0xf691f463bf30340b,0xde9e419f64f213,0x3bf43030d2bf0faf,0xbf4303030304303c,0x50301030303043d3,0xf5003bf503030430,0x3035043203bf013b,0x33bf5023bf504010,0x104030302323bf50,16]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6_11 : List (List Nat) := decS s9_W 226 [0x313ad620431f30f6,0x72043180d1cd7204,0x18dd6204318dd80d,0x2043180d60d72043,0x7d16204327d180d7,0x72035cd1ec620432,0x148e62f0d043148e,0x2f0d043fdd172043,0xd0fb3162043fdd16,0xf72f0d031ec62f0,0x1040f6207cd43104,0xa7204313a1f62043,0x435a1ba7204313cb,0x431620431800f620,0x204315a1f624a1f0,0x1140f62043700f16,0xd172041140f52043,0x437c1da720594366,0xda72f9d0431da720,0x4317aeda7204313c,0xda720ad0431da720,0x43129da7204318ae,0xda62043129da7059,0x9059431da7043129,0x1da720431daaad77,0x1da410f7204310f3,0x6204366d1da72043,0x1f431da7204366d1,0x20431da7a1f7206a,0x431da620431dabc7,0xab62059431ab7790,0x2059e2d316205943,0x47c1620593118d6,0x2059431010f72f9d,0x110f62059a00f316,0x20417ae3c6205931,0x1e3c720ad04313c7,0x4313caad7204312,0x9a1f7204318a1f62,0x313caa1f7204313c,0xf779204313c7204,0x943f4e6205943161,0xf62059ba1f416205,0x45e316205941c30,0x2059431210f720ad,0x4317205943710f17,0x18ae21e6790ad059,0x62059431ca1f7203,0x5942a162059483d1,0xd316205991d31620,0x6790594316205920,0x43129b96043129b9,0xa31620594311b759,0x972059fb31620591,0x9431296790594312,0x160594311b297795,0x591a31296059435a,0x31296059fb312960,0x29620fb31296201a,0x7205943d96059431,0x94312b7205943aa1,0x43d96204312b6205,0x790594381d679059,0x3aa167905943aa17,0x6790594312b70594,0x904312b60594312b,0x594312b604312b57,0x43aad9624312b52,0xd92962043d9c4e62,0xf62043d953d62043,0x43d9bc62043d9900,0xaa172043aa81d620,0x2030d316792030d3,0x1b962043aa129779,0x2043aa153d7043aa,0x1fbd62043aa1fbd7,0x62030d43aa172043,0xa1da1f72030d3aa1,0x5203aa187d62043a,0x43aa14a7203187d,0x312977920435a172,0x679201a31679201a,0x142d2967921a3129,0xd1520483d2a16043,0x20d83d152091d83,0x12960483d129b962,0x2091d32a1620483d,0x1d2a152020d32a16,0x9b962020d2a15209,0x432a1ebd7042a12,0x1240f720431e1e62,0x20432a129720432a,0xa1e1e62042a1ebd6,0x620ea1f42a162042,0x2a7c162042a1240f,0x9b962042a1296204,0x91d31296091d312,0x1296020d3129b962,0x204312b2972020d3,0x129b9720435a1b97,0x97201a31b96201a3,0x312bb9604312b29b,0xbcb9704312b29604,0x4311b29b97043129,0x9b970431294ab970,0x435a1b960435a12,0x29b9601a43129b97,0x431294cdb9701a31,0x2b2960fb3129b960,0x9621a3129b962431,0xdad3129620a1d312,0x31bc6201a31bc620,0xb7204311b4a720fb,0x11b70e720459d311,0x9720435a11b72043,0xa4311b7201a311b2,0x4cd7201a311b6201,0xfb311b297204311b,0x8d29720fb311b620,0x311bd3d297204314,0x1b7204311b37d704,0x11ba10f7204f6e31,0x6204311b48d72043,0x1f4311b72043148d,0x204311b0b1f720fa,0x3d297204311bd3d7,0x2070d31296204311,0x9d14a62003d31296,0x4a6201a314a62045,0x431910f29720fb31,0x296204317ad29720,0xb8e3129620437ad,0x70e6201b1f312962,0x201a435a172045a1,0xfb35a17201a35a16,0x37d720fb35a16204,0x20431c1e620435a1,0xb1f720435a2b1f17,0x435a1eb720435a13,0xb316201a319ae620,0x2043105e297201af,0x5e2972043c0e1297,0xa3c0e1297201a310,0x7201a3180d297201,0x14cd6204314b1f29,135091]
theorem s9_l_6_11 : LevelN true s9_T 6 s9_d_6_11 := stepQ (nl := 3003) (nx := s9_x_5) (decH s9_P_6 1592 [0xf21f010e3bff21f1,0xf14074f031f10341,0xf59f1ebc3f0400c9,0x174f99099f1e0313,0x1f0f3bf2131f0f1e,0x997de8e404864f23,0xbf131f01fafe8e41,0xe274f413f4891f04,0x449f43014214bfe8,0xf5320302e2bf1faf,0x374f202303030949,0x424bf2332bf23230,0xf32bf23849f23012,0x10334bf03030334b,0x3121032120210210,0x44bf103035030310,0x254bf09b49f2109,0xa49f40404010101,0x4bf64bf201010101,0x47fd9af84bf94d07,0x94bf102f964bf23,0xf12f9b6ea4bfabaf,0xf349bbaf1082d74b,75237325988821210,0x30d4bff9e6a312bf,0x4bf82de4bf6a16a0,72392950921845759,0x35bf7ad35bf125bf,0xbff955bf045bf149,0x85bf175bf065bf94,0x49561f94d85bf7ad,0x9030f97ad1ea627f,0x30e88feb7f34914,0xff9e03b4bf95bf03,0x7f03cd1010103a5b,0x10206ab5bfb69ffb,0x491c17fc5bf94d49,0x1313127fd5bf194d,0x13c27f14184bf093,0x4d5bfc5bf3010313,0x94bf2f9215e5bf1,0x1a4bf231050cbaf5,0x2513f5bf1e5bf513,0x74bf03013006bf13,0x506bf01351031f91,0xbf5f926bf1016bf1,0x46bf310f5bf21036,72428147442724880,0x56bf314146bf0103,0x1306bf401b4bf030,0x41010156bf366bf,0x301010101010501,0x376bf0101010101,0x6a315060d176bf3c,0x35d4bf330f30f9e,0x3d0d7d303050d7d3,0xf010ae03053c06a3,0x330f1f4bf58ade4b,0xae60d05bfd7d5435,0xc9305c9015bf3030,0x10503030405060d3,0xf67f26bf3906e06a,0x333d33d07bafc49f,0x3036bf60316bf610,0xd6bf216bf033c010,0xf5077f013c04e6bf,0x7f3c010108bafd49,0xbf07bff6bfd69f1c,0x7bfe69f2c7f33d17,0xf6bf06a47bf37bf2,0x3c7f142d57bf27bf,0xf0574fb5bf167bf0,0x106b86af187bf77b,0xf1337bf07bf097bf,0x125bf0130b7bfa7b,0x1c7bf01066bf674f,0x69f4c7f47bf17bf0,0x7bfd7bf3c0167bff,0xf18bf008bf1f7bfe,0x1f13c48bf38bf28b,0xbff46f1474f01053,0x558bf03503031000,0x8bf88bf78bf068bf,0x8c7f03992dc6e1b9,0x1bf8e39f6bff49f,0xa8bf3992d0059f39,0xe56e33dc8bfb8bf0,0xe8bfd8bf03933d09,0x39290f259ff8bfcb,0x39039459fbc7f8c0,0x9f390390e41f09bf,0x19bf39259f0b9055,0x9fd49bf39bf29bf0,0xf59bf659f477f0b9,0x759f0d7f0278269b,0xbf0459bf88bf27bf,0x9f2d7f69bf98bf79,0x303057bf69416e85,72905388801858278,0xf9ada9bf010179bf,0xadc9bf9adb9bf513,0x8f3d7f631f028729,0x3fc9bfb9bf060338,0xf4d95f2d4f774f61,0x4d7f0d9bf304366a,0x77bff9bfe9bf488f,0xf20416e0316e79bf,0x588f5d7f00abf76a,0x101abf1ae20287bf,0xae56079a8bf0abf3,0xd03c9b8bfd7d011,0x9bf19e66ec9c8bf6,0x4035030d7d69409,0xf4abf77e3abf2abf,0x2040101021015ab,0x4508abf17abf6abf,0x9e01021010105050,0xbf9abfa9e010101a,0xabf19abf01babfaa,0xf13101010101010c,0x30eabfdabfabd6b,0x3f1010ebe50f1015,0xf10101019c74d071,0x184e0109a1010c74,0x10101401019ab36f,0x9a974f0bbf1fabf0,0xab036e26e1011bbf,93378480619830257,0xbbf5bbf0101a9af5,0x438bbf1307bbf16,0xabf1abbf9bbf0303,0xcbbf267e0bbbf109,0x1ebaf0123d0dbbf,0xbfd6bf503031ebbf,0xbf89e1cbbf8bbfda,0x4030dbbf33bbf5eb,0x23d2a044bbfeabf0,0x2afbafa59f877f03,0x5bbfaabf6abf60d0,0x3c7bbf0fbbf39bbf,0xbf6bbf0babf7abf1,0x2cbf1cbf00cbf1ab,0xbf5cbf04cbf13cbf,0xbf9cbf8cbf7cbf6c,0xbfccbf2abfbcbfac,0xfcbf1cbfecbf3dc,0xdbf3abf2abf2cbf,0xbf67dc7d1dbf3cbf,0xdbf67d4cbf3dbf2d,0x7d931f4abf15dbf4,0xbf5cbffbbf06cbf6,0xabf8abf5abf6cd7c,0xf2dbf03bbbf7bbfc,0xbf60d8cbf6dbf4db,0x5dbf3dbf03acbf9c,0xbf503037dbf0560d,0xf3c93045c903507d,0x5c93030304050fcb,0x503c9813fec3f30,0xdbf32030913f30c9,0x2799dbf571b8af08,0xbf84d07adbfe31f0,0xbf5279cd7f4dafbd,0x3c93030f31f579cd,0xedbfaad5ddbf030,0x4ffdbf041fc930c9,0xe0c9360bf0c903d7,0xebf00ebfbad5030a,0xae3d4fe74f141f1,0xfedbfcdbf9dbf203,0xf5e4bf1ebf0100eb,0xd341f72ebfcad2eb,0x95ebf4ebf3ebf084,0xbfcad06ebf5adbf7,0x803079cad7441f6e,0x3ddbf7ebf030717,0x48f8ebf303201f9e,0xdbf0930aebf9ebfe,0xdbf8a5f369303458,0xf8ebf50303040501,0xaf32359ebf036beb,0x5aebf02dbf9a5f98,0x23dbfaa5fa8af343,0x4d2302324adbf279,0xd2ca5f30324cebf8,0xf363234debf52584,0x630345bdbf231ca5,0x50303045031da5f3,0xeb9ebebfdebfcebf,0xdeebf53030ea5fe6,0x4530fa5f5541f0aa,0x4dbfb59ffebf505,0xf5641f05bad35303,0xbfc59f53502300b5,0x520235795cdbf05d,0xbf053138f579e42f,0x3501ae10fbf795ee,0x532fbf530691fbf,0x404304ddbf030303,0xbf0900932fbfeebf,0x32fbffebf40430fd,0x503030430381bf0,204735]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_d_6 : List (List Nat) := (((((((((((s9_d_6_0 ++ s9_d_6_1) ++ s9_d_6_2) ++ s9_d_6_3) ++ s9_d_6_4) ++ s9_d_6_5) ++ s9_d_6_6) ++ s9_d_6_7) ++ s9_d_6_8) ++ s9_d_6_9) ++ s9_d_6_10) ++ s9_d_6_11)
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s9_l_6_0 s9_l_6_1) s9_l_6_2) s9_l_6_3) s9_l_6_4) s9_l_6_5) s9_l_6_6) s9_l_6_7) s9_l_6_8) s9_l_6_9) s9_l_6_10) s9_l_6_11)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 2933 = s9_d_6.length := by decide +kernel
set_option maxRecDepth 16384 in
def s9_P_7 : List (List Nat) := [[0,1,2,3,4,5,6,8,7,10,15,9,11,18,14,20],[12,22,1710,1822,27,29,24,19,39,1709,1711,1815,1816,2311,2397,25],[79,84,113,118,119,445,555,1678,1679,1696,30,17,2080,2081,35,2841],[2845,2846,31,561,1412,1413,1425,1708,1712,1713,1714,1715,1799,1804,1805,1819],[1829,1830,1832,1840,1975,1983,42,46,2517,2606,2611,2612,2613,2653,2662,2839],[2840,41,2853,170,199,263,387,419,429,454,455,456,457,458,459,460],[461,462,463,464,465,466,467,468,469,470,471,548,557,645,947,955],[956,1097,1118,1119,1120,1121,1160,1311,1394,1433,1443,1458,1555,1563,1684,1685],[1700,1701,1702,1703,1704,1705,1706,1707,1814,1834,36,1856,1857,1916,1964,1974],[2068,2087,2128,2130,2139,2222,2229,2234,2310,2495,2688,2689,33,61,73,74],[83,85,86,87,88,89,90,91,107,108,109,120,121,122,123,124],[125,126,127,128,129,142,150,151,152,153,154,164,165,202,211,340],[367,389,396,547,550,552,553,554,577,578,667,766,863,866,869,874],[875,895,896,897,898,952,984,1184,1263,1315,1340,1341,1421,1432,1434,1437],[28,1717,1723,1724,1746,1789,1792,1798,1803,1806,1807,1808,1810,1817,2052,2066],[2072,2076,2077,2078,2079,2082,2083,2109,2313,2320,2346,2381,2388,2406,32,2607],[2679,2724,2851,2852,2893,26,2981]]
def s9_d_7_0 : List (List Nat) := decS s9_W 67 [0x1b10f6204315b1f6,0xc620431899c72043,0x7206d04316204319,0x4318a620431898a,0x189bb7204314ad62,0x431620431bb62043,0x4318905d76b1f20,0x31dbd62043105d62,0xb189620437896204,0x9720418911d6204d,0xe904189620430918,0x4189562043189572,0x4189620436189720,0x620431896a775d20,0xa04318972041896a,0x189720431894b723,0x2043189ec74c2043,0x4318972059431897,0x972043189b977920,0x47b1f31620431892,0x8d3162bad0431620,0x16f10f2043162045,0x4db172d6204f4d3,0x72d6a6204172d562,0x7205943172d72041,0x72db97792043172d,0x2043172d29720431,0x43115e620431ffd6,0x31621ad04312c720,0x720431d0e621ad04,0x31b4d6204312cb4d,0x31620431420f6204,0x204318b1f600e204,0x3db12c620431cad6,0x912c720312cfa620,0xc7204312c5720430,0x23a0312c62043612,0x20312c620312c6b6,0x312c720312cba64c,0x204312c29720594]
theorem s9_l_7_0 : LevelN true s9_T 7 s9_d_7_0 := stepQ (nl := 2933) (nx := s9_x_6) (decH s9_P_7 1339 [0x30f1010930f830f1,0x145d0c30f10b30fa,0x9040ff30f1e30f09,0xf0340f240f140f10,0x2640f540f45d1440,0xd255d39840f740f1,0x284c40fb40f10965,0x50f7a2e40fd40f14,0x2139250f150f0200,0x21a5d95d85d8a75d,0xf1e5dd5d2c5db5d1,0xe50fd50f10916c50,0x5d10160f060ff50f,0x460f360f1260f394,0x45d1660f0560f139,0xf109960f860f760f,0x3916d06df5d09a60,0xa070f1f60f4e60f1,0xf470f370f0270f9,0xd26d109ba1aa0957,0x6d76d66d56d46d36,88127741826537176,0xf480f2380f280f1,0x80f0780f1680f058,0xfa80f340f980f18,0x10760f540fb80f56,0xc6d5910d80fc80f,0xf090f04384f80f3,0xf9a390f290f7a319,75836998116504720,0x31017d07df6d5e6d,0xfb90f0130310130,0xf0591d90f0591c9,0x860f640f1f90fe9,0xa0f05901a0f0a0f1,0x171037d127d3a0f2,0xf8a0f1597a0f6a0f,0xf6a0d12303109a0,0x60fc50f12171aa96,0xf0a0fd6dc80faa9,0xa0fca0f21ba0f28a,0xb0f1fa0fea0f21d,0xb0f3b0f2b0f21b0f,0xb0f7b0f6b0f5b0f4,0x12bb0f1ab0f9b0f8,0xb0feb0f2db0fcb0f,0xb0f01711c0f0c0ff,0x104c0f13c0f2c0f0,0xba093915c0f1b0f0,0xf6c0f27de6dba121,0xf109b0d12b0f2f30,0x1bc0f047d9c0f8c0,0xb0ff6d75dcc0fb0d,0xfec0f109dc0f173,0x12d0f01d0f0d0ffc,0xb0d360f121391209,0x7d1091214d0f057d,0xfb0d14b0f21637d0,0xf8a740f096d0f5d0,0xad0f9d0f8d0f17d0,0x916dd0fcd0f0bd0f,0xf1098a740f17917,0xa0f1a0f17dd80f38,0xed0f16b0f5b0f099,0x2e0f1e0f0e0ffd0f,0x10595e0f4e0f3e0f,0xf6e0f101326d85d,0x8e0f17e0f07b0f78,0xfae0f57d9e0f47d,0xf10ce0fbe0f105d,0x59101ee0f0de0f8b,0xf0ffe0f01d90f01,0xf9b0f161036d95d1,0x701f0f106d0fcc0,0x10a60f840f162f0f,0xc30f1413f0fab0f0,0xf10314f0f446da5d,0xd0f5c0f15f0f4bb0,0xf0f04141016f0f4e,0x409f0f48f0f14147,0x1210356d121af0f0,0xd0414140fd0f3c0f,0xf1bf0f01066d1b5,0x41cf0f400e0f10cb,0x401014ef0fdf0f0,0xdb0f1076dc5d104,0x340f03020401e0f1,0x101f001fff0f17a2,0x386dd50f212201f,0xf301f147d0219203,0xfec0f601f501f401,0x3f0f1f0f0be0f2e0,0xc0d0801f7c0d0404,0x80f96de50fd5d029,0x290101a01f901f4,0xf01b01ffb0feb0f,0x801f01c01f3e0ffc,0x1f01e01fd01f0107,0x201901111f011ff0,0xc0f2020a6df50f20,0x1fce0f4e0f0d0f00,0x131311f9a560f321,0x11f7611f511f411f,0x11f1911f57d811f7,0x1f4d11fc11fb11fa,0x30519c0d01f11fe1,0x3580fb6d060fe5d0,0xf1d0f01c0f75730,0x404041211fc0d5e,0x2414141402141609,0x321f221f121f021f,0xf6396521f421f020,0x148721f41621f621,0x21fa21f2921f821f,0x2141d21fc21f020b,0x60f21fe21f24141,0x6059231f131f031f,0x1f048431f410331f,0xf731fa21f3631f53,0x1a31f931f521f831,0xc31f0b31f3101303,0x4109d31f60404013,0x10962f31f02e31f1,0x14109331f621f679,0x60141f041f241412,0x192341f0606241f0,0xa21f21441f212030,0x541f219b31f031f5,0x204341f0641f2120,0xe21f021f29029525,0x1f029741f0290290,72778891368399236,0x1f21010941f20502,0x31f02020202104a4,0x21fb41f51520202c,0x750154c41f515715,0xf507f21f121f5030,0x1fe41fd41f102141,0x51f0151f051f10f4,0x1067d10b9351f162,0xf1d90d90e910b9e9,0x9851f751f651f551,0x90e910951f1e41fe,0xfb51fa51f04e9d9e,0xd91e51fe9d51fc51,0x1d9e901061ff51f0,0x1f2b90e90e9108e9,0x4261fe90161f21d4,0x61f461f0361f20b9,0x61f2761f661f1b95,0x2961f0261fe9108,0xf1c61f02b61fa61f,0x71f077d10e61fd61,0x71f01271f0171f10,0x1f671f1571f471f3,0x61f0701f41f01077,0x1f5971f871fe51f3,0x61f16c71fb71f0a7,0x1f1081010d71f106,0xf0f71fe71f871f76,0x41f2281f181f1081,0x971f071f12551f1d,0x81f087d18481fd0d,0xf12881f781fd0d16,0x1fd0de41fa81f981,0xf161d81f097d18b8,0x71f171f12651f051,0xf81fe81fd0de71fa,0x41f3291f191f091f,0x91f010861f951f1f,0x91f97d491f87d183,0xf10691f10e81f105,0xe90e967d14140791,0x9b71f77d08b9261f,0xf8891ff81f4781fd,0x8a91f0991f10691,0x4010961f1081704,0x1f0091f1881fa61f,0xe91f17d91fc91fb9,0xf0151f2010b61f10,0xa51f361f20a1ff91,0xdf71fc71f371f020,0x2a1f0791f1a1f187,0x4a1fe0de0d991f08,0x1f197de51f035a1f,0x251f5e0d087a1f6a,0x91f081fc61fb51f0,57562]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7_1 : List (List Nat) := decS s9_W 66 [0xf0431620439b1f16,0x1620bb1f43162ab1,0xdb1f4316cb1f2043,0xa3d7203db1a3d620,0x431a3d572043091,0x3d6b6204361a3d72,0x72031a3dba62031a,0xa3d2972059431a3d,0x79c7204378620431,0x720473d317720431,0x43177b720431768d,0x1715e7204317b620,0xd72016d431772043,0x4317e0e72043179d,0x7d3d720431e0e620,0x7720431d3d620431,0x1d20431621d20431,0x1f5d6204317f5d72,0xd6204317d0d72043,0x72043497620431d0,0xfc431772043db17,0x1711d7204317fa72,0x1762043091772043,0x572e904317724309,0x1c72431756204317,0x7720436177204317,0x43176a775d20431,0xc3177204317a0d72,0x3177248c31762048,0xb62043176b723a04,0x72043174b7243176,0xc20431772043b317,0x317ec7204317ba74,0x3177205943177204,0xb977924317679204,0x9724317b96204317,0x2043188a72043172,0x1879d720415d3187,8259]
theorem s9_l_7_1 : LevelN true s9_T 7 s9_d_7_1 := stepQ (nl := 2933) (nx := s9_x_6) (decH s9_P_7 1710 [0xa1f1610410104041,0xa1f9a1f010408088,0x4ca1fba1f08081a,0x4141412141410104,0x141f0d430314f0d1,0x617913034f0d1414,0x1f4f0d7914141414,0x10303061404141ea,0x100b1ffa1f304010,74313861439941151,0x42023010801b1f1,0xf1302b1f30302043,0x30430303043033b1,0x53030434b1f1304,0x2aa5b1f703030303,0x9b1f8b1f7b1f6b1f,0xfcacb1f7bb1fab1f,0x21c1f0c1ffb1feb1,0x1f4c1f273c1f2c1f,0x1d31d21d11d01d5c,0x91d81d71d61d51d4,0xde1dd1dc1db1da1d,0x8d1f392112d02df1,0xf02ad1f129d1f692,0x1f65dcd1f2392bd1,0x1f21fd1fed1f21dd,0x122e1f11e1f2390e,0x53e1f210921cd1f2,0x14e1f217a0dba0f1,0x1f7e1f16e1f5e1f2,0xae1f9e1f109278e,0xe1f1392ce1f1be1f,0xe1f212ee1f01392d,0x211f1f2150f1f21f,0xaa092123f1f12f1f,0x9204f1f09169202,0x1f215f1ffe1f65d2,0xf21ca0f2097f1f6f,0x1faf1f9f1f2098f1,0x3965d2092cf1f1bf,0x1fef1f091df1f421,0x109102f2002f02ff,0x2f402f2302f202f,0x2f802f702f602f5,0xc02fb02f121a02f9,0xff02f14e02fd02f2,0xf02120b92112f012,0x1f492c1f02021212,0x30212f6925f1f1dd,0x312f2c1fd9da0f30,0x612f512f269412f2,0x697812f69712f20,0x92a12fb92069912f,0xf0242492b12f0206,0x2b9d12f202302c12,0x1690f12f69e12f20,0xc12f0213c1f02069,0xf10704102103c1f1,0x20692122f1920022,0xd32222f020321927,0x2f02021922d202a7,0xf21217a2b7d19252,0x197a7d3042430722,0xd03030d7dc7d5230,0x1fed1f04c1fda3e7,0x222f026f1f0f1f3e,0xc22f4c1f0ea0f707,0x32ff22fe22f732d,0xf232fab070202010,0x1632f532f432f332,0x32f01920707732f0,0xfb32f0a32f932f28,0x32f0202020192c32,0xfe32f0602020202d,0x7d02019042f08f32,0x14f1fca7342f08df,0x2f642f69542f442f,0x1f75c1f27842f074,0xa7d320307f1f5fd,0xf5c1f7fa0fd32f02,0xc42fb42fa42f942,0x31ff1f57d42f0202,0x4384f42f30e42f51,0x19a7d37152f052f0,0x3030352f252f5307,0x2d022d3552f0452f,0xe1f0e1fca652fab3,0x12f312f8f1f1f1f4,0xa42f942fc22f22dd,0xd952f852fd6d752f,0x2f07ca652fa52f22,0x2fe52fd52fc52fb5,0x2f262f162f062ff5,0x2f662f562f462f36,0x2fa62f962f862f76,0x2fe62fd62fc62fb6,0x421424072f01df6,0x2172f1001d0b0f1,0x2f214202f2120201,0x7472f130372f2127,0x9169572f21b52f21,0xf872f772f672f216,0x16916901a72f0972,0x9f1f11d106916912,0x2f11d1303069302f,0x206912c72fb72fc5,0xf72f17e72f20d72f,0x1042120182f082f2,0x6213920201021b0f,0x252f232f214402f2,0x52f21d2398d1f239,0x382f12282f69239d,0x21682f42d2482f02,0xf2121d39882f782f,0xf21512faf1f215e1,0xb0f982f39b42fe22,0xa82f10942d2e52f2,0xf2d82fc82f12b82f,0xf092f1f82f020e82,0x5d212392f292f192,0x3b0f15332f209217,0x492f21f52f7a0d12,0x792f092692f592f1,0x21a92f0992f892f2,0x92018d269202aa09,0x52f432f214268a20,0x2f31d2095b0f2093,0xc92f42db72f20906,0x2ff92f21e92fd92f,0x13942d21a2f0910a,0x4a2f023a2f02a2f2,0x2f1f11e1f231d092,0x9c42ff22f21612f2,0x2f1162f6b0f4b0f0,0x2f6a2f5a2fc72f57,0x17aa2f9a2f8a2f7a,0xf01392de1f171392,0x532f21502f212ba2,0x2f1c92f21262f215,0xda2f7a325941d2ca,0xb2f0b2f2fa2fea2f,0xe1f85dff1f54f1f1,0x30702f602fbf1f66,0xf593f7d020c7d320,0x62f41d7b0fd6d2b2,0x4b2f693b2f0462f3,0x2f7b2f26b2f05b2f,0xb2fab2f18d9b2f8b,0x2f5a2f492f092f0b,0xb2f02021016a2fd9,0x1eb2f20db2f2012c,0x2f1017fb2f028b0f,0x3c2f2c2f201c2f0c,0x706c2f25c2f4c2f0,0x51d28c2f0597c2f0,0xfd7d020802f195d0,0x2f562f51dab0f9b0,0x9c2f2102017a2f19,0xc2f2bc2f17ac2f21,0x21902f21259dc2fc,0x208a2f21662f2130,0xf02f071082042721,0x2fc2fec2f1061d2,0x1712f0707161d02,0xf1a5d4971d00d2f1,0xb0f303067d692a02,0xf682f2762f71dd9b,0xd2f6921691d2fe92,0xd0691d90693d2f02,0x1091d81d10802181,0x2f191d01d904d2f2,0xfb92b90b901010e1,0x4925d2f020692a12,0x2f202302022f0242,0xd2f694d2f202b986,0x28d2f7d2f1a1d06,0xf0a1d108812f9d2f,0xd2f2bd2fad2f1962,0x2f1b5db1d2d2f0c,0xfed2fdd2f020690b,0x970e2fb1dcb0ffd2,0x2f1e2f9a2f292f06,0xe2f020693e2f012e,0xe2f7e2f6e2f5e2f4,0xe2fae2f1709e2f28,0x1d108f12f1c1d02b,0x906906d2f1a62f0c,0x5dd1d06902016906,0xd1ddb0f069c02f1c,0x321920aa2f392f69,0x452f32732f020190,0x19b62f20122f2192,0xd2ce2f0272020692,0xd020d02f29d5d0e1,0xf1de1d0eb0f707e7,0x792f782f732dc62f,0x2010de2fca2ff92f,0x1f2e1ff1d07ce2f0,0x7522fcf1f3f1fce,0x7ee2f07d62ffb0f,0xffe2f2832f070192,0x2022f2f1f2f00f2,0x2002d202552f0202,0xf2f4f2f3f2f07020,0x2f0c0fd42f0202d5,0xf2f118dca76f2fcb,0xaf2f9f2f698f2f7,0x2f5e5d712d2bf2f,0xf708d020da32030e,0x2ff62fe62f12d1c0,0xcf2f1020200a2f88,0xf14903928ddf2f09,0xaa095b1f003f0ff2,0xd06d28d203f1103f,0x3f503f403f303f16,0x95b1f803f703f60,0x3f2b03fa03f1903f,0x3f5139139203f110,0x3fe03f121d03fc0,0x113f10013f17139f,0xf413f313f109213f,0x713f1613f0109513,0xf5a13f913f12813f,0x13fd13f12c13fb13,14]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7_2 : List (List Nat) := decS s9_W 70 [0x439b1620439b187,0x43187204318d0e72,0x72043184bd720c4d,0x41bd3162041bd318,0x31bc6204318bc720,0x43165c2043187204,0xd620431832d75c20,0x25b0431872043132,0x43db18725b04316,0x31fa8720fc431872,0x1872043111d87204,0x8724309186204309,0x6204315872e90431,0x7204311c87243158,0x5d20431872043618,0x1a0d872043186a77,0x1862048c31872043,0x8723a043187248c3,0x724316b86204316b,0x43b3187204314b8,0x318ba74c20431872,0x318720431ec87204,0x8679204318720594,0x6204318b97792431,0x20431298724318b9,0x3149bb7204349996,0xd6204314983e7204,0x431a20f620431fa,0x43162043149d3d72,0x62043149bc7295d0,0xfc4314972043150e,0x14972043149fa720,0x2e90431497204309,0x31491c7204314957,0x1496204361497204,0xd70431496a60436,0xa04314972043149a,0x149620431494b723,0x97043149ba6043b3,0x9043149620594314,7]
theorem s9_l_7_2 : LevelN true s9_T 7 s9_d_7_2 := stepQ (nl := 2933) (nx := s9_x_6) (decH s9_P_7 1671 [0x6d28d17b1f396b1f,0xf13fa13f913f16d0,0x323f223f123f023f,0x928d6b1f39423f,0x9623f0523f139049,0x23f923f823f723f3,0x7b1f39c23fb23f1a,0x3f4d23f10916d06d,0x3f033ff23f1391e2,0x1433f333f233f013,0xf733f633f533f139,0xfb33fa33f933f833,0xff33fe33fd33fc33,0xd9243f149143f043,0x3f18b1f443f343f0,0xb1f018b1f0643f54,0x543ff13f1303f699,0x9b1fb9303049643f,0xf943f1843f49743f,0x43fc43fb43f49a43,0xd9490490e43fb90d,0x49049053f149f43f,0x1403f69ab1f153f0,0x30353f253f49023f,0x53f453fd90ab1f30,0x3f253f0491bb1f05,0x653f049071bb1f35,0x3f7853f753f04071,0x9b53fa53f1ff2f95,0x8de53f0d53fc53f4,0xf5503fca7cb1f193,0x8d163f063f030123,0x3f363f7cb1f48d33,0x3f51319a558d7046,0x63f04384763f3066,0x30ca71948d3963f8,0xb1f30303078d68d5,0x3fb13fc03f603f0e,0xf19019163f063f22,0xe63fd63fc63f0eb1,0xf07019073f01f63f,0xf473f373f273f173,0x19773f01673f573,0x70973f1873f0707,0xc13fd03f703ffb1f,0xfb1fb73fa73f323f,0xe73f01abd73fc73f,0x1fb8da8d98d88d07,0x23f5803f1c1f190c,0xa73f048d338d0304,0x3f383f190c1fb73f,0xf683f583f1523f48,0x83f883f490490783,0xc83fb83fa83f0199,0x83f5301c1f19738d,0x1f83f51033fe83fd,0x4303030193f093f5,0x3019393f293f3430,0x1d748d593f3493f0,0x743f1793f4693f00,0x10993f893f101d04,0xfc93fb93f12a93f0,0x93f121303e93fd93,0xf1a3f1491490a3ff,0xf5a3f4a3f3a3f2a3,0xd49149017a3f06a3,0x1491491303149111,0x99a3f8a3f11d1049,0xa3fba3faa3f04914,0xa3fea3f1012da3fc,0xb3f01201b3f0b3ff,0x73f68d14139ba122,0x2121d239d83f88d1,0x5b3f494b3f00952d,0xb3f0c8d7b3f16b3f,0xf72d52d62dab3f19,0xf0c3ffb3feb3fdb3,0x3f121d392c3f1c3,0x363f453f943f1399,0x2d39383fc73fc63f,0xf4c3f3c3f10972d6,0xf8c3f7c3f6c3f5c3,0xc3f1bc3fac3f09c3,0xf12fc3fec3fdc3fc,0x717109109533f723,0x7313f12198d273f5,0xd3f1d3f0d3fab3f1,0xf14d3f3d3f091092,0x10917d3f06d3f5d3,0x633f923f6e03f092,0x8d373f78d141733f,0x2ddf2f09209e83fa,0x99d3f0d8d1490395,0xd8a3ff93f2131d20,0xd3fad3f172d52d62,0xd3fed3fdd3fcd3fb,0xe3f2e3f1e3f0e3ff,0x3ff03f131d091093,0x3f553fa43fa23f82,0x9483fd73fd63f46,0xe3f13972d62d4e3f,0x3f08e3f7e3f6e3f5,0xa3f0a3f109ae3f9e,0xe3fde3fce3fbe3f9,0x12391390f3ffe3fe,0xf3f01391b8d473f5,0xf2f3fbd3fad3f121,0xf9a5ff2f5941d3f3,0xf7f3f6f3f5f3f4f3,0xd033f523f9f3f8f3,0xf0e63f3030833f26,0x3f59093f3683f573,0x49cf3f041dbf3faf,0xc8dff3f1ef3fdf3f,0xfd8d204f104f004f,0xcc3f0504f404f304,0xce3fcd3fbe3f0d3f,0x804f704f0604f101,0xfb04fa04f904f012,0xe04fd04f1012c04,0x214f114f014ff04f,0x614f514f414f314f,0x6d51d814f714f059,0xd193f783f0933f13,0x914f01de3fdc3f51,0x14fc14fb14fa14f1,0xff14fe14f130312d,0xfdd3f1259124f024,0x61d20b90b9120ee3,0x424f049324f224f1,0x71d0524f10b9161d,0x653f49a33f146d69,0x971dd9303d90753f,0xb3f2b3f49d9f43f4,0x49424f1624fed3fd,0x9707049824f0724f,0x43f1708b43f81d14,0xf924f191d81d0492,0xc43f91d17070a24,0x3049b33f56d20101,0x49049b24f149b930,0x3f49a93f202c24f0,0x4fa24f924ffd3feb,0xff24fe24f1a1d0d2,0x1d234f170134f034,0x34f534f434f334fa,0x33f166db1d724f06,0x734f293f883f049c,0x9b1da34f934f834f,0x4fb34ffe3fec3f04,0xfe34f049d34f01c3,0xf244f144f044ff34,0x644f1544f444f344,0xd08d43f1c1d0744f,0xd1d490490d24f1c1,0x3f983f0d33f176d0,0x9d1d049049014939,0x3f86d200f3ffc3f4,0x1c8d2021903030e3,0x604f0e3ffb3f844f,0x4f782d049049914f,0x96de1d82db44f0a4,0x7493fa83f0f33f29,0x73ff1de1d0707070,0x3f1e3f3d3f0c3f78,0x44fa44f010c44f2f,0x3f113fa03ff1d07b,0x4f0707b83fb23fd1,0xff44f0e44f1019d4,0xd2019254f154f054,0x1c3f002d20043fa6,0x704f3f3f2e3f4d3f,0xf554f454f019354f,0x3f213fb03f02d654,0x712d07804fc23fe1,0x73f3030143f5b6d,0xf7593f3c83f773f0,0xf854f1d8d953f754,0x4f0b54fa54f49954,0xf2c3f712d1982dc5,0x54f06354f82d03e3,0x1c2d0b2da2d592dd,0x64f30364f3264f03,0x52f03030501564f4,0xf764f15930664f57,0x302010590964f864,0x59030a64f5852f0,0xd64f952fc64fb64f,0x74ff64f10e64f5,0x5274f03730174f1,0x2f030522d0305073,0x574f474f374faba5,0x31930701774f674f,0x50193974f05874f0,0xa74f060305652f03,0x207019c74f08b74f,0x74f3145e74fd74f0,0x84f1b52f030201f,0x384f0284f184f103,0x340101013131043,0xd3013484f1c52f03,0x4f3584f07a233992,0x64f1e6d020784f68,0x52f3968d374f214d,0x4f009d2d92de52fd,0x84f50b84fa84f398,0xdf84fe84f5d84f0c,0xf294f1194f094fd2,0x2474f51f6d515394,0x94ff52f1051494f5,0x1694f5f84f15105,0x994f894f509794f1,0x32b94f029aa94f30,0x2de94fd94f09c94f,0xf0e8d3f94f13039d,0x7d664f09a2d31a4,0x2141e64fa64f617d,0x62f062f0978d574f,0x1d2d484f084fa2d1,0x5a4f4a4f3a4f2a4f,0x9a4f8a4f7a4f6a4f,0xa4f505391aa4f510,0x4f5262f12674f51b,0x30651595ca4f12a,0x3b2d0362f264f303,0xf5fa4fea4f30da4f,0x1051b2d5930304a4,0x9d74f030c7d31010,0xf1b4f30462f0b4f5,0xb4f4b4f33b4f02b4,0x1094f0106b4fe8d5,0x3035a4f3a4f694f,0x562fd7d017b4f059,0x5930106a4f1194f,0x5909b4f8b4f764f1,0x7a4f5662f0302010,0xf30303477d013030,0xbb4f3762f040ab4,0xdb4f30313cb4f03,0x30fb4f30430eb4f3,85599519356536049,0x303862f030174f34,0x1962f0701032c4f0,0x104c4f10db4f3c4f,0x3193502c4f1a62f0,0xb62f274f3030307,0x2fc62fe7d0307305,0x8a4f894f294f07d6,31613504079]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7_3 : List (List Nat) := decS s9_W 66 [0x1492962043149297,0x97204add31997043,0x4310d16204310d19,0x1997204d20f31620,0x250d04316250d043,0xd431620e0d431997,0x9720fc43199720e0,0x4309199720431fa9,0x59972e9043199720,0x7204311c99720431,0x436199620436199,0x1a0d99704316a996,0x9723a04319972043,0x43b31996204314b9,0x4319970431ba9960,0x9977904319962059,0x431299962043129,0x325e1620431eb1f6,0xc2d6226d04316204,0x16204310ae620431,0xb1f2043162043e9d,0xc1f620431e20f6f,0x7204309db1720431,0x436db172043db15,0xdb1a0d62046db162,0x14b6208c3db16204,0xc6203b3db16203db,0x5943db17203db1e,0x10bd62043db12972,0x16b620fc41562043,0x1620fc31ba620fc3,0x20431a5d620a2d43,0x600a4315200a4316,0x4315bd5204315bd,0xfc43172059fc4317,0x9720fc431b977920,0x431cdd620fc4312,0x7d043162043db162,2245148218927]
theorem s9_l_7_3 : LevelN true s9_T 7 s9_d_7_3 := stepQ (nl := 2933) (nx := s9_x_6) (decH s9_P_7 1279 [0xc4f05874f0301937,0x5c2de62f03035036,0xfe8d57c4f7da3703,0x4f0ac4f9c4f308c4,0x74f030da357c2dbc,0xa4f394f530f62f7e,0xcc4f059101030309,0xc4f1ec4f0dc4f102,0x1d4f01010d4f059f,0x5d4f4d4f3d4f2d4f,0x98d4f7d4f0596d4f,0x4f4ad4f0599d4f05,0xfed4fdd4fcd4f0bd,0xf2e4f1e4f0e4ffd4,0x4f14e4f0101593e4,0x4f10597e4f6e4f5e,0xe4fae4f0109e4f8e,0xfee4f0de4fce4f1b,0x19f8df8d1d4fcc4,0x701f4f5d4f10f4f,0x4f4f4f3f4f2f4f07,0x4f8f4f7f4f6f4f5f,0xf1e4fbf4f1af4f9f,0xff4fef4f0df4fcf4,0x4205f04105f005f,0x54f0719305f7305f,0xff8d07f8d02d4f2d,0x5f0505f405f13d4,0xf20d54f19605f076,0xf21805f21dd4f705,0x5f02b05f0a05f905,0xf1902d05f04204c0,0x5f015f027f05fe05,78233555178643424,0xf10c9215f1022f4f,0x615f515f0415f315,0x5f3f4f01c910c91,0x715f10101c91c917,0x203992d815f01c9,0xc15fb15fa15f915f,0x4e4f27ddd4f23d4f,0x15f3988d4f4f2141,0x5f009e2d92de15fd,0x9d10225f125fc902,0x5f625f525f0425f0,0x5f925fe2d825f172,0x7d4f15c25fb25fa2,0x101098d5f4f25e4f,0xf150f25fe25fd25f,0x35f10135f035f825,0x535f435f335f1092,0x2835f735f010635f,0xfa35f5d4f020935f,0x6dc4f37d09a2d1e4,0x21417e4f6e4f8d4f,0x9039e2d09a8d6f4f,0x35f029d19db35f1c,0x5f215fa2d09f35fe,0x5f145f045f1e2d71,0x5f545f445f345f24,0x10945f845f745f64,0x1391b8d7f4f21510,0x45f15b45fa45f10,0xf0591010d45fc45f,0x5fe45fb2d905fdf4,0x155f19d055f09df4,0x255f01245f035f01,97126551948965215,0x5f505f1f4ff7d01,0x655f555f455f059a,0xa55f955f855f755f,0x1d55f29dc55fb55f,0x5f145f135f1925f0,0xf01060f55fe55f34,0xf1a25f065f059b05,0x12ef4f0105910445,0x45f10590265f165f,0x4f0c98e4f1365f05,0xfc90c9d05fff4fee,0xf1c91565f0c90465,0x9765f665f0c90e55,0x1040965fc9865f0c,0x5f1c902005f09e4f,0x5fc9b65f0c90c9a6,0x1d65fc65f0c90f5,0x1701070665fe65f1,0xf0ae4f20c65ff65f,0x109d019305f07075,0x2d07f2d0255f175f,0xf335fb25f07015ff,0x75f07375fc45f645,0xe05f070be4f50194,0x75f0675f575f119d,0xd365f355fc2df2d7,0xc2d7975f19875ff2,0x5f0708d9d4f0d4f0,0x5f29da75f7f05f60,0xf0e75fd75fc75fb7,0xf285f185f085ff75,0x25f815f615f07385,0x65fd45f745f435fc,0xcbbb1010404d65f7,0x72fd71f2c0f40104,0x85f40685f4893f01,0xa85f0985f46885f7,73205537964341343,0x5f4040e85f40439d,0x1095f024993f02f8,0x404010395f295fdb,0x1595f495f0604048,0x449d010795f695f,0x4141414141410404,0x3d1b95f059d103d,0xd1403d141412c95f,0x414141791e95f069,0x40412f95f03d1641,0x59d1404040404040,0x95f061a5f69d0a5f,0xd2a5f01410f95f1c,0xa5f34a5f785f0813,0xf8a5f7a5f016a5f5,0x885f0610404019a5,0xba5faa5f4040161,0x4a93f023c0fca5f4,0xda5f027a5f49d39d,0xa5f8a5f01985f061,0xb5f03040404fa5fe,0x9d0202a85f042040,0x29a5f02a5f1b5f15,0x4343b5f23d23d024,0xd045b5f4b5f169d0,0x5f05095fb85f0323,0x4fc93f272f123dda,0x18186b5f472f10f7,0x9219b5f8b5f07b5f,0xf2cb5f1bb5fab5f7,0xf1572f26b5f79db5,0x9215f084f0a3ff93,0xc5f0c5ffb5feb5f7,0xf14c5f3c5f22c5f1,0xc5feb5f6c5f145c5,0x1ac5f029c5f8c5f7,0x5ffb5f14cc5fbc5f,0xf21303fc5fec5fdc,0x72f21d5f0d5f1272,0x5f184f2a3f1a3f16,0x7c5f80c5f0c5f631,0xd5f2d5f2dc5f7c5f,0xd5f25d5f4d5f0203,0xf21c93f8d5f7d5f6,0xf02bd5fad5f869d5,0xf1772f21dd5f2cd5,0x6415f284f4a3f3a3,0xf74f31fd5fed5f28,0xa3f872f1e5f0e5f0,0xf6861515f01384f5,0xec5f8c5fec5f81c5,0xe5f2e5f2d5f3fc5f,0xf315e5f4e5fbd5f3,0xe5f38e5f7e5f06e5,0x3f972fbe5fae5f19,0x5ffc5f82c5f6866a,0x5fee5fde5fce5f9c,0xf061f5f0f5f060fe,0xf5f4f5f063f5f2f5,0x7b5f867a3fa72f15,0xf5f212326f5f0202,0xf5f212d5f3213437,0x32322f5f6e5f3218,0x893c5f29019f5f0,0x5f0ed5f6d5f89104,0x1030229af5f0297e,0xcf5f2f90104bf5f2,0x5f0328e5f020f920,0xf3131bd5f31345df,0x3615f508b5f30ef5,0x5f7d5fac5f34c5f5,0xf5f1023f5f9e5ffd,0xf206f106f10006ff,0x40104041406f0306,0xf606f506f8161810,0xbb10906f1806f706,0x6f2b06f1014a06f,853756]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7_4 : List (List Nat) := decS s9_W 70 [0xf43161c1f204316,0xa62043091fa72023,0x20431fa572e9041f,0x4361fa72041fa56,0x31fa620431fa6a72,0xfa7203b31fa6208c,0x920431fa72059431,0xfa29720431fab977,0x1620431f9e620431,0x204f3d316204d043,0x5ae316530f204316,0x11d62046111d6204,0x203111d6b623a031,0x11dba64c203111d6,0x7205943111d72031,0x919c72043111d29,0xa62043091ea72043,0x620430915720431e,0x1720431562040915,0x943091720430925e,0x931520c93091620c,0xb7204309111e720c,0x30910b620430910,0x20310b5204310b62,0x437c162043097c17,0x4316ac2043091720,0x6204309189d7ac20,0x43091ca72043189d,0x4091620431ca620,0x16a72043609172e9,0x2048c30917204309,0x916b723a0430917,0x1720430914b72043,0x204309172043b309,0x1ec72043091ba74c,0x2059430917204309,0x91b977920430917,0xc620430912972043,0x61620430c5204310,0x1520465d3162e904,9061289353569747]
theorem s9_l_7_4 : LevelN true s9_T 7 s9_d_7_4 := stepQ (nl := 2933) (nx := s9_x_6) (decH s9_P_7 1858 [0x6f1f06fe06f06081,0x413034216f116f01,0x7933d14141414141,0x414141233d130314,0xf516f47941416f41,0x3d141816f716f616,0x6141414141303143,0xd7912a16f916f33d,0xf79d16f1c16fbb43,0x126f026ff16f1e16,0x6fa06f206f79226f,0xf1c72fb72fe71f01,0xf715f484f9a3f8a3,0x26f526f426f79326,0x3130141826f726f6,0x26f926f314013131,0xb26f31313916f1a,0x14d26fc26f014041,0x26f01410a16f1014,0x4326f161085c5f1e,0xbc5f1036f02f26f1,0x3034136f426f1018,0x6f313431343306f0,0x132236f0f71f3250,0xf516f436f3336f13,0x6f3032431e26f526,0x890c06f606f89053,0x6f02901636f01010,0x108901736f626f61,0xf010401030536f40,0x6f203104936f836,0xf726f716f0202f97,0x3131343a36f02b26,0x343c36f13b36f034,0x6f806f3406f0301,0xf816f35815f081fd,0xe72f1a36f036f826,0xd36f10f72f10da3f,0xa3f0082f204c0f60,0xff36f0e36f2fa3fe,0x2040046f6796da3,0x246f2146f020404,0xf0e72f21446f346f,0xb3f0182f2646f546,0x46f0746f4061b3f0,0x46fa46f0946f2cb8,0x46f02c46f0746f4b,0x60606f46f02e46fd,0xb06256f156f056f0,0x56f356f446f946fd,0x308656f046f556f4,0x6f956f01856f756f,0xf746fd36f4b56fa5,0xb3f025c0f356fba5,0x4c56f020956f4042,0x4010c46f104cb140,0xd56f404fa5f0d46f,0x6f10f56f1dbe56f0,0x66f202a56f010e4,0x2456f056f0946f20,0x505020420b56f50,0x5050450446f166f5,0x5c56f05f46f146f0,0x12266f4402f23920,0x239566f466f2366f,0x766f666f8a23955d,0xa1a66f966f2866f1,0xb66f684f3914139b,0xf3955d2c66fc15f,0x66fd15f39982f26c,0x6f076f1f66fe66fd,0x6f476f376f276f17,0x6f876f776f676f57,0xf55d39d66fa76f97,0x76f4c76f13909b76,0xf76f784fe76f391d,0xf39286f186f086f0,0xf1391e15f8d1ff30,0xf486ff66fe66f386,0xf886f786f686f586,0xfc86fb86fa86f986,0xf1fa2ea1412bad86,0xf462d279d2b0de66,0x6f296f2196f12096,0xf63d53d633d03d39,0x6f2796f6279d2696,0x9d8aa96f2996f689,0x2f0dd0df66fd66f7,0xdd2d72d52d79d42d,0x96f79c96fb96f2e2,0xb26f96fe96f792d,0xd73d3a6f2a6f1a6f,0x3dc3db3da3d93d83,0x990a141eb609e3dd,0xceb679609fb21a02,0x412c1c2414121410,0x6f6b6f2489d4b6f1,0x6f29b6f028b6f17b,0x6f1b4481f176f166,0xb96f3c3fa82f14ab,0x1a9d99d8b6f42794,0x42b96f4eb6fdb6f3,0xf1421c6f0c6ffb6f,0xf1b766f23c6f42c6,0x6f1b28c0f276f076,0x4b3f1bb82f21b44c,0x96f2025f984f4c3f,0xd89d99dd96f096fc,0x6f6c6f5c6f24cba9,0xf4ac6f9c6f8c6f7c,0xc6fcc6f4c96f2bc6,0x2fc6fec6ffb6f42d,0x81b49c0f1d6f0d6f,0x5fa84f5b3f1b282f,0x6f096f3d6fb9d412,0xf6d6f85d6f4d6fd9,0xd6f129d6f8d6f7d6,0xfcd6f21b9dbd6f4a,0x4795c3f2376f1dd6,0x14123fd6f2ed6f12,0xe96f1e6f0e6f1214,0x2e6fed6f12a9d99d,0x124e6fe96f13e6f0,0x9da9d99d6e6f5e6f,0xe6f7e6f124e6f18b,0x2576f476f1866f28,0x84f6c3f6b3f1c82f,0x21196ff96f2225fb,0xfbe6f020ae6f9e6f,0x6f1f96f2de6f1ce6,0x11f6f0f6f2fe6fee,0xf103f6f2f6f10604,0x82f382f10846f2f6,0x6f189d07c3f7b3fd,0xf6f05f6f104f6f19,0xa8f6f27f6f392126,0x9f6f208c3f2676f6,0xcf6f2bf6f12af6f4,0xf2e6f25c6f30bc9d,0x2d9d5ff6fef6f9e6,0x7f207f7107f6a7a,0xa247d6a507f407f3,0x6a3c8d6a26a387d6,0x4807f303ce9d209d,0x9d2a07f0907f3428,0xad259d5cd9d34cf,0x66f322ad1ad3250b,0x4f9c3fe82f776f09,0xfc15f1117f425fc8,0xdb6f6c6f0296f1a6,0xf229ae6ffd6f7c6f,0xadc9d3ad0ff6fef6,0x17f1a6f317f295c3,0xa24141faf3d517f4,0x7f0296f294ad03a2,0x120706c17f016ca1,0x27f4f17fa92d17f,0xf04ad227f2127f12,0x8c6feb6fac3f2876,0xc7c0427f327f2020,0x1684f029c727f088,0x4d1ea04ad3ad927f,0xf14da66f23a2a140,0xfd84fbc3ff82f976,0xf3a6f396f2a6f525,0xbe6fac6f39c6f9b6,0xadd9d325ce6f3e6f,0xfb27f5427f327f23,0x84f32d27fc27f2a6,0x995f27fe27f14d7,0x7f130343430ac513,0xa9d9d56237f73013,0xf14d3681f14dbc0f,0xf14de84f39b3f482,0xc9d53b95f725f625,0x437f3a6f396f337f,0x37f737f3637f537f,0x5d2a37f937f137f8,0xab3f12386fa76f17,0xfbc6f4825f1f84f6,0x37fb37f6de6f13d6,0x37fb27f317f0ad2c,0x37f2eb6414164143,0x6d486f185d6e37fd,0x94fcc3f092ff37fe,0xc24df3da932925f0,0xf00c653d993ea026,0xf6f1ee6f4d6f3cc6,0x3c27fa17f0417f34,0x7f4247f1634d437f,0x647f2547f1447f34,0x6f947fea847f747f,0xd2134d53d6c95fcf,0xac04d5020a47f127,0x52141634da925fa0,0xd227f2fac47fb47f,0x192f6cc0f586f095,0x63da25f194fdc3f,0xf50fe6f5d6f4dc6f,0x3d6537f5d27f0517,0x21824620212134d6,0x7f214b6f261637f0,0xa5d1f47f21e47fd4,0xb3f682f4781f686f,0x6f4e6f473d1057fd,0x157f4273d430312f,0x7f4457f357f257f1,0xd757f657f1414155,0x737f01ad18fb6f83,0x957f12857f1283d1,0xfa57f2bd6f462164,0x124eb3f2786f0b57,0xfc57f42123023f6f,0xf57fe57f93d12d57,0x1303180c6f067f12,0x367f2267f167f93d,0x86fb5d467f1157f4,0x7fec3f292f4881f8,0x303105e6f4a3d156,0x3d867f767f667f42,0x2467f4f47f6967fa,0xf2c67fb67f1a67f4,0x6fb3d142e67f1d67,0xfc57fb3d1303181c,0x40177f4077f14f67,0x986fc5d12277f402,0x6e6f4c3dfc3f392f,0xf67f857fc3d43050,0xb3f2377f12a86f02,0x6a925f6f026d6f3f,0x837f32c17f021202,0x477f3a2149f6f262,0xc3f782fb86f0d5d,0x677f577fb25f294f,0x3d39877f88d1777f,0x6f7d6f890d6f01cd,0x77f137f02ad2900f,0xdd37f29b77fa77f9,0x1d57f257ffaf3dd3,0x44d3a44d477f2414,0x26a92026202d77f1,0x2f77f12e77f4f17f,0x6ff91c3f2c86f02a,0xfa37f937f202028d,0xf187f168d087f357,0x4dea487f387f287,0x7f1787f687f4587f,0xd86f0e5d22a44d88,0xc25f394f2c3f882f,0x6f9d6f31d6f2ce3d,0x3de37f5056f6f01f,0xf109171087f44d2e,0x594f313fa0d10494,0xb87fa87f987ff25f,0xfe87fd87fa0dc87f,0x97f414141416f87,0xf6d5397f297f197f,0xd3f492f597f497f1,0x135f035f1694f560,0xd5897f1797f697f4,0x7fb97fa97f997f0a,0x141d97f6041416c9,0xa7ff97fe97f50c64,0x6f1612a7f061a7f0,0xdc0f604040404041,0x7f416f61d3f592f0,0x84a7f3a7f04040d9,0x35f794f2d3f692f1,0x7f7a7f6a7f5a7f62,138]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7_5 : List (List Nat) := decS s9_W 69 [0x9043172e90594317,0x972e90431b97792e,0x2cb043162e904312,0x2043174d6cb04315,0x43158a7043174d5,0x4318b6204318b572,0x15c2d72043091620,0xd72046d431572043,0x467d315720431554,0x154a720467d31620,0x3157204314a62043,0x7b1d204316b1d204,0x20431eb6204315eb,0xdc043162dc043157,0x43615720411c562,0x43156a720461562,0x8c31572041a0d562,0x6b5723a043157204,0x57204314b5720431,0x4c20431572043b31,0x431ec57204315ba7,0x4315720594315720,0x957204315b977920,0x62043134d6204312,0xf20431620432c1f1,0x11c7204b0d316630,0x79204311c7205943,0x11c297204311cb97,0x7a7204361bb72043,0xa7204317a6204361,0x6204616a62043616,0x436e9d17204316a,0x3936162039436172,0x36176d7203931520,0x1f96204361f97204,0x1f9520431f962036,0x3617204367c17203,0x4a72190431621904,2114401]
theorem s9_l_7_5 : LevelN true s9_T 7 s9_d_7_5 := stepQ (nl := 2933) (nx := s9_x_6) (decH s9_P_7 2228 [0xf2987f9a7f12ec0f,0x10ad516f21920097,0x33a7f20214e97f52,0xba7f525aa7f5a7f2,0x92f29fc0fda7f54d,0x290197fa87f3d3f7,0xa7fea7f335f894f0,0xf291b7f98d10b7ff,0xf2b7ff97fd37f616,0xa7f29892902903b7,0x2ba7f52291c41416,0x4d2905b7f4b7f295,0xf2128b7f12290bc6,0xd0f29ab7f21249b7,0x20297fb87f4d3f20,0x201a7f0a7f716f20,0xfbb7f257a7f2f920,0x7f515db7f1520cb7,0xc5150995295154eb,0x750397fc87f1d0fc,0xf50e37f816f435f5,0xc7f522c8a7f534a7,0xf35d3f892f11c7f0,0x94f33c7f2c7f1494,0x31316635f535f19,0xbc4c7f1934141414,0xf4b7f54d9930bb7f,0x10c7fcb7fbb7f5b7,0x6c7f5c7f6d3f992f,0x7c7f54d414141416,0x9cc060608c7fcb7f,0x7fda7f062a7f0601,0xda7f9c7f02a7f61c,0x67d3fa92f12d0f6,0x33f633fac7f21404,0x735fbc7fa94f1417,0x696ff5d09209cc7f,0xffc7fec7fdc7f1ba,0x2f2092d7f1d7f0d7,0x696fc16f9b5f091a,0x925d7f4d7f3d7f1,0x7f7d7f6d7f212f5d,0xf210914268a2098d,0x97d0f209ad7f9d7,0xd16f209d94f4e3f2,0xf109392f5d09bd7f,0xfc94f21091424cd7,0x9fd7fed7f020dd7,0x7f21e94fdf2f360f,0xe7f1212e7f1e7f0e,0x396e7f5e7f24e7f3,0xcb89d148b9d41eb6,0xb65cc9d0204ada92,0x143a2a241412141e,0x6f9e7f8e7f147e7f,0xe7f0be7fae7f1279,0x12de7f796fab5f1c,0x31ae7f42dc7fee7f,0xf210f7f8d0ffe7f2,0x241f7f27927945e3,0x414f7f3f7f22f7f4,0x7f7f416f7f45f7f1,0x96f6d7f1ec7f8f7f,0xf7faf7f39f7f1248,0x3f2a2fb81f49d0fb,0x7f2cf7f896f4796e,0xf7f9f7f1214214df,0x7f2e16f43d16120e,0x208f108f008f21ff,0x1a5ad308f0460bb1,0x8f608f508f1a94f,0x8fa08f4908f808f7,0xfe08fd08fc08f1b0,0x6f7d7f2bfc7f2f08,0xf25ef7f3be7fea99,0xf6ad55ad118f018,0x4f7e3f3a2fe31fad,0x6ff16fcb5fb35ff9,0xa32518f74d318f99,0xc7ad5718f618f2b9,0xa18f34384918f30a,0xad5bc9ad8adb18f0,0x8d2b397d2b57dfb6,0x29d19d2be8d3d8d1,0xbad3aad0aea5369d,0x200d7fdadcad4b3b,0x20118f018faf7f20,0x21428f8e3fbd0ffb,0x684d628f528f026f,0x201a928f24828f21,0x8b28f018c7ca28f0,0x90a5ad06019c28f0,0xfe28f09d28f735f9,0xf238f138f038ff28,0x8f538f438f141338,0xa96f8d7f01d7f263,0x25ad29bf7ffe7ffa,0x1fcd0f838f738f20,0x5f1a4f9e3f4a2ff3,0x29a96f126fdb5fe3,0x702b38fa38f938f,0xd01a29facc6cc38f,0x23ce7f2dc22d7fea,0xf838f738f26ad320,0x26f2e38f1ae3fdd0,0x214048ff38f260b2,0x2dc3d81fdc4d0f0a,0x48fdcc94f29d3fdc,0xe95ff35fdc3248f1,0x8f348f513c20a923,0x34203430548f3244,0x48f648f212026219,0x948f6996ad848f37,0x18f141213d7fc37f,0xeb679a48f6938f23,0xfad3f1c92f21b48f,0x41214045f2a4fbd3,0xfe48fd48fc48f241,0x9930a0e7f026df48,0x53da93201a7c94d2,0x48f32a28f0231306,0xf65d0f158f107d3,0x5f3a4fbe3f5a2f71,0x458f4358f16a4d14,0x8f758f2658f1558f,0x958f858f0af08fe0,0x1a4d53d916f6f95f,0x74dbd7f710f4d7f2,0xa38f8cb4d84da58f,0xf1f7fde7f0bc58f0,0xf528f74d6ff7fcf7,0x48ff38fa38f0628,0xfe58f710f17dd58f,0xfd92fea1fe81ff58,0xf4a4fce3fcd3f6a2,0xf068f345f245f5a4,0x68f368f79268f168,0xf0bc58f668f568f4,0x8f968f74d868f768,0xfd68f6c68fb68fa6,0xf178f078ff68fe68,0xf578f478f378f278,0xf978f878f778f678,0x251a0c78fb78fa78,0x8f137d990a50203c,0x38f521410c6a4dd7,0x36de78f21a638f5,0x52025140663d1e7f,0xe3f7a2f66d0f448f,0x63da16f445f6a4fd,0x215d7f6f78f21a4d,0xf62b38f02518f141,0x2f210c188f679088,0xf7a4fee3fdd3f18a,0xf288f24141214545,0x20aad28121421388,0x1d68f2326f43d161,0x1688f21588f488f2,0x8f12473d2e7f46d,0x81f4ed0f30364243,0x791788fed3fe92ff,0x424e68f66f7f73d4,0x88fa88f988f1888f,0x283d146121c88f4b,0xe7f161548f0bad18,0xdeb5fe88fd88f147,0x256df88f12f68f83,0x2792098f120339d4,0xffd0f298f198f246,0x8f421078f2794fd3,0x98f1293d12498f39,0x318df7f798f698f5,0x93d426f898f16130,0xa98f998f278f178f,0xdc98f1888f4b98f2,0x10208f4a3d3e7f66,0x8f42e98f4d98f303,0x3f9a2f091f0e0ff9,0x78fa3d47910a8ffe,0x2c98f4688f61a8f3,0x4a8f13a8f212a8f4,0x427a8f6a8f165a8f,0x5f1303182f7fb3d1,0x98f578f478fb3dfb,0x76d49a8f0248a8f3,0x340ee7f4c3d4e7f0,0x8f464794aa8f1430,0xf3faa2f41e0f12ba,0xff88f678f4c3d790,0x3ab7f2302086d8a8,0xa8f12e0f2ead023b,0x8f260b526f0e3f2c,0xdda8f2c214878f77,0x90892ad3d5e7f096,0xa748f648f2024b2,0xf3e0fc4d61a0994b,0xf8a4f1e3ff92f041,0x11b8f0b8ffa8f645,0x26f3c5f092b8fa8d,0x8fd48fc48f29d3d6,0x8f3b8f238f288f97,0x98f988f64b8f1a33,0xd2cd4dda8f241414,0x4d2626b8f1aa7fd4,0xd1c28b8f127b8f48,0xdadcad2f92020a6,0x48f726f2e3f4e0f2,0xb8fa88fb78fa78fe,0x13101ae4d69930a9,0x5033ae3d6e7f0b6d,0x178d848f32c28f02,0xfdb8f6cb8f0abb8f,0xb8f4eb8f1808f708,0x21cd4d1c8f10c8ff,0x3e3f0a2f141f5e0f,0x826f4c5f745f9a4f,0x388fc78ff48f5e3d,0x4f1713919b8fd4d2,0x2c8fa48fde1f10aa,0x4045c8f4c8f3c8f,0x4f3179c6c8f06041,0xfba2f8c8f7c8f1aa,0x45fa45f1ba4f31f3,0xf1489c8f41b48f6b,0x30cc8fa93bc8fac8,0xf513131314cdc8f7,0xd8ffc8fcc8fec8,0xa9209c2120322c8f,0x121d8f1ec8f6c8f5,0x93d8f5252142d8f2,0x2a29089293c8f02,0x2f487f4d8f29cc8f,0x8fc45fca4f2f3fca,0x8fb8d17d8f6d8f5d,0x4141d48fc48f298d,0x1204c202523d8f52,0x124ad8f2129d8f12,0x2020f924c8f02292,0xe48f3f3f0d8ffc8f,0x951545bd8f1b77f5,0x45f3a50355c8f052,0xfcd8f305952f48fd,0xd3591fd8fed8fdd8,0x8f0e8f30592b2fc6,0x3d58f53e8f2e8f1e,0xf0b2f13059104e8f,0x6d3596e8f8f3f5e8,0xb4f3af3f6e0f59c,0xf9e8f8e8f7e8f059,0xfde8fce8fbe8fae8,0x97f010f8ffe8fee8,0x2f8f1f8f101e58f4,0x8f43f8f0590c6d59,0xf6f8f1b2f5f8f14f,0xf9f8f9f3f8f8f7f8,0x64fbf3f780f59af8,0x58f597f1f37f0102,0xf8fbf8f1059f58f1,0x1505ef8fdf8f010c,0x109f009f5ff8f050,0x9f06050a4d634d01,0x6509f409f3309f20,0x4a06069ccc06f4d0,0x9fa09ffad809f14,0x9fd09f3c09f054b,0x1f8e8f0303068f5e,0x455f303f09f5b339,0x19f300bd34c09f30,0x3d656f4a5f4219f1,0x419f319f3168f401,0x819f719f619f519f,0x8f5b0e8f919f3136,0x19f5b47e0f9e8f7e,0xb4f3cf3f3b2f5b3a,0x309f5555fe45f5b1,0x19fdb0bdfad3ff8f,0x19fe19fd19fc19fb,0x7f656f129f4029ff,0x9f268f358f697f24,0x429f329f4309f522,0x29f629f619f529f3,0x5b48e0f929f829f7,0xfda4fdf3f5b4b2f8,0x58f797f4347f8f45,0x29f8ff8f1bd368f4,0xf03e29fd29fc29fb,0x1139f039f1bd3f29,0x39f34655f5ae8f03,0xf3468f5439f339f2,0x3014303101040539,0x739f639f239f0bd,0x310130303568f101,0x303101081bd0bd30,0xe8fbe8f11e8f3101,0x5f2b4f0ef3f5b2fc,0xfa39f939f839f375,0x447f1d39fc39fb39,0xf310668f558f897f,0x9f049f13f39f0e39,0x9f10349f249f1014,0xff3f6b2f10549f44,0x8f1547f855f3b4f0,0x749f0649f10fad65,0x6a949f3849f59303,0x3a49f99955f5de8f,0x5437f2bdc49fb49f,0x49fe49f839fb19f3,0xe8f23c58f53f9d2f,0x4f7b2fee8f010f2,0xf3f259f159f059f0,0xfa55f4b4f59359f8,0xfc19fd09f009f409,0xf939f339fd19f119,0xf49fe49f3a39f639,0xc3bd2bd3bd9ad8ad,0xf647f756f5a5f294,0xd868f768f758f997,0x9f29559f06997f24,0x9f759f3030409f65,0x9fb59fa59f959f85,0x9e0f295ab59f06c5,0x8b2ffa1f491f010f,0xe59f204f104f9b2f,0x269f169f069ff59f,0xb4fea4f7369f9f3f,0xa5fb55f055f010f5,0xf847f747f926f290,0x69f6c469ff08fe08,0xf769f009f4bd2905,0xb69fa69f969f869,0xf4e69f0d69f4c69f,0xd279f179f079ff69,0xf479f379f9ad998a,0x9f779f64d679f579,0x7f4c7fa79f979f87,0x9879f779f064d67c,0xf3c79fa95b79f032,0x2b348f4bde79fd79,0x9fe19f3c55f5fe8f,0x89ff79f9ad8adb3,6609401045]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7_6 : List (List Nat) := decS s9_W 66 [0x431a96204361a97,0x8c361775d2046162,0x16b723a043617204,0x172043614b720436,0x7043b36162043b36,0x4361ba74c204361,0x4361ec704361ba62,0x4361620594361720,0x1b97792043617059,0x29704361b9620436,0x20431620f6204361,0x86d31520486d316,0x5943172031f0e52,0x675d2043129775d2,0x431e4d6200ed431,0x436162043196d62,0x316a7204a30f3162,0x6a72cc043162cc04,0xa6d431620a6d431,0x316a72041a0d6a62,0x6204314b6a723a04,0x431ba6a6043b316a,0x316a620594316a70,0x6a70431b96a60594,0x2043147d62043129,0xd0431620433c1f16,0xa0d7204302d162b3,0x20431a0d72059431,0x29720431a0db9779,0x431e9e620431a0d,0x4d41520d4d48c162,0xc1d620431c1d620d,0xb62041c1d52048c1,0x6204316b6208c316,0x5e20431620445e31,0x13bd6204314c1f63,0x31623a08c3162043,0x208c31ba64c208c]
theorem s9_l_7_6 : LevelN true s9_T 7 s9_d_7_6 := stepQ (nl := 2933) (nx := s9_x_6) (decH s9_P_7 1452 [0xc4bd3bd289f00b2f,0xb4d94d389f6a97fb,0x3e8f35a020123030,0xf304fab2f0f8f5bd,0xf109f509fd55f6b4,0xf029f219ff19fe09,0x3d39f739fc39f439,0x89ff79f33bdf9d2,0x97f947f856f6a5f2,0x89fa68f968f858fa,0x9f3689f589f509f4,0x889f5bd1b2f23278,0xf2121b97f202989f,0xf424b89f08c7ca89,0xd89f1a9f9d20c89,0xf5bd2ae0f6dc8f02,0xf5bdbb2f20b1f591,0xf155ffa4f504f404,0xb97fcf6fa26f21a5,0xf2bdc68fb68f958f,0xf099ff89fe89f109,0xf499f399f299f199,0x229f0699f599fd89,0x9f799f6489f659f3,0xfb99fa99f999f089,0x208319fd99f03c99,0x10e99f161aad769f,0x1f99f0101310d68f,0xa9f3691fbf8f032,0x869f249f34e55f30,0xf42a9f341a9fe89f,0x9f3463a9fe68f956,0x6a9f5a9f304a9ff9,0x9f39a9f8a9f07a9f,0xca9fba9f031010aa,0xbad969f1ad18419f,0xda9f10f68f10f89f,0xb9f34fa9f03ea9f0,0xf302b9f461b9f340,0x55f3cf8f04b9f3b9,0xa5f42a69f349f34f,0x25b9fda9f3078f7,0x6099ff69f5083463,0xb9f30178f10809f1,85622868658338294,0x9f759f5519f16161,0xf9b9f278f8a5f158,0x1199f079f30404a9,0xf30613d43378f404,0x1041bb9fab9f08b9,0x9f179f3083030310,0x13031310478f1029,0xf318619f10cb9f14,0x578fa56f1689f859,0x1030306410405b9f,0x8f50399f279f5040,0x9f03df8f03030367,0xfb29f35255fec3db,0xf379f319936a9649,0xa49f5653499f2579,0x32eb9f303f4d778f,0xec2be0f1f8fec05d,0xc9fecc7d2ec3791f,0xf4d5604fec21c9f0,0x354d6e39f629f34a,0x479fa59f959f313b,0xf2a5f789f23b679f,0xf22c9f1b56f239a5,0x131878fe97f213c9,0xc9f05a05d2ea9f32,0xd2adc29f729f0594,0xf05c9f29d89f4b64,0x24d29978ff97f6c9,0xf7c9f5a03eb9f010,0xf9c9fb4d94d068c9,0x9f2d29f829f03ac9,0x2a78f0a7f0cad77,0xcc9ff7dbc9f05d02,0xd9f2fc9fec9fdc9f,0xf2d9f011d9f21060,0x8ffc05d24d9f13d9,0x2f202ce0f2f8f04e,0xf919f804f704f0cb,0xb59f2f39f539f929,0x26f20dad189f879f,0x5a9fb78f1a7f20b,0xa951369936d9f032,0x8d9f7d9f3c79f56,0x9f3355f5ef8f0fc3,0x9fa79f979f749fe2,0xbc9f3c78f5699f59,0xfb2f10a04fdb2f1,0xe0f6040404040101,0x999f6d04f0c2f0d,0x2f18ad9f9d9f0404,0xd9f0bd9f60e04f1c,0xdd9f5bd9f9d9f05c,0x50ed9f50454a020,0x4dfd9f05cd9fad9f,0x1e9f0e9f0db2f21e,0x6014ff04f02c2f2,0xfd9f019202040404,0x2a04f2e9ffd9f027,0x19207e4d04063e9f,0x114f03c2f20ee0f6,0x202040a99f6214f,0xf614f6c2f0159e4d,0xd78f5a47f7c2fd90,0xdbfad0481bd40590,0x14c2bd99bc4bda93,0xfc3101303100c60,0xe9f5e9f4e9f0135a,0x9f50509c50209f56,0xf0ffe0f04a50507e,0xf714f8c2f0241f52,0xb4f0614f59e9f8e9,0x7fb47fc26f5065f7,0x9951ac638f538fc4,0xfbe9f0ae9f209f51,0x9f045ee9fde9fce9,0xf01f9f5080f9f4fe,0x69c7f0191f9f52f9,0x4a505050cc505075,0xf06c2f2020f0f050,0x6f2814f024f9f3f9,0x8f227f213c21a9d2,0xf9f042045f9f05e7,0x9f60502750192026,0xf6e9f0406ae9f089,0x407f9f4046f9fbe9,0xf049f9f8f9f04040,0x49d03040bf9f4af9,0xcf9f040402ce9f04,0xf9f10102df9f0404,0xfff9f1010608f9fe,0x2050ed9f5030df9,0xfcf4d505050f4d5,0x1f9f5010af00af5,0x341f3f0f1f0f2ead,0x230af20af0d7d20,0xaf02121e26f2914f,0x9f5a060209f9f240,0xd9f5024a50af012f,0xa560af050505030d,0x9d14fac2f1050504,0x88f764fbc2f105,0x10404180af070af1,0x14fe14f1cc2f2104,0xfd14fa0af190af2f,0x414141416165f8b4,0xc0afc4db0af24141,0xe0af020c4dfbd0af,0x1aff0af1ac2f299,0x4f124f024f1dc2f2,0x1af41188f6265f9b,0xfa9231af21af1481,0x88f65c237f02041a,0xaf51af2414141411,0x370af071af61af41,0x51afb0afa921fb21,0x391af21281af0fc3,0xafc4d290a1af3232,0x1b1af8c9f029041,0xaf02010290288f29,0x4c1af2106c9f23a1,0x5c3132025a020210,0xe1af515d1af03199,0xfc0af380af030134,0x5365f71af61afd0a,0x1f02f0704102388f,0xf104bb102af0f1af,0x224fec2f101012a,0xaf0402af022af406,0x62af052af642af32,0xd4b6f10d99f16141,0x6172af0210e99f43,0xf43d179182af0791,0x24f0d2ffc2f1092a,0xa2af0790790524f3,0x410802af1081b2af,0xd2af16c2af170810,0x488f1d47f6bd000d,0x6170813af0103af0,0x9f01020d10d23af1,0xff26f070430d01d9,0x3af63af0588f5e47,0x8424f02f1af67d17,0x482af122af12af40,0x3af840f99f83af82,0xf0263af6bd0a3af9,0x47f32af040408b3a,0x4d3afc3af0688f1f,0x4af30d1f3afe3af0,2217406720]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7_7 : List (List Nat) := decS s9_W 65 [0xc31297205948c317,0xd162043193d62048,0x723a03b316204390,0x3a0431723a059431,0x29723a0431b97792,0x222d0431623a0431,0x431f7e62043139d6,0x8c3162043d9d1620,0x4316204319ae6204,0x16204318cd6f1d20,0x20314b6b626cd043,0x31ec6b6203b316b6,0x96b720594316b720,0x62043164d6204312,0xdd2043162043e3d1,0x14bba62041d4316d,0x4b720594314b7203,0x4314bb977920431,0x1e3e6204314b2972,0xba6204312fd62043,0x1720431ba6203b31,0x1d04316201d043b3,0x16c62043b316c720,0x3174c203b3162043,0x43b31297205943b,0x439a16204312cd62,0x4101e52049a1520,0x312974c205943172,0xd62038d43164c204,0x431820f62043180,0x43b31620435cd162,0x3162f0d0431ba720,0x7cd431ba72f0d04,0x1ecba6207cd43162,0xba72059431ba7203,0x2043174e62043129,0xe0431620435c1f16,567812379730538]
theorem s9_l_7_7 : LevelN true s9_T 7 s9_d_7_7 := stepQ (nl := 2933) (nx := s9_x_6) (decH s9_P_7 1327 [0x420820a2af52af20,0x20208273af13af02,0x24af14af1aad020,0xaf05020844af34af,0x3036fb2af72af62,0x94f0f54af402b3af,0xb4f74af0d9864afe,0xd945f0fd984afe9a,0x88f057f1bb4ff43f,0x4af094af8100a9f7,0x891f46f0f14f0f4a,0x65fcb4f624f11d2f,0xf7f401a9f4146485,0x4afb4af83af3a9f6,0x7d1f4afe4afd4afc,0xf08724f2d2f05af7,0x8f157f414665fdb4,0xf9f04a9f38b4af88,0x5af25af15af6bd38,0x30303055af845af3,0x20394af65af0991f,0xf9f323c4af75af13,0x385af03032046bd9,0x8f257f089d995af0,0xa5af298929d4af98,0x85af04b5af089010,0x8940d089c5af0893,0x6af04f5afe5af040,0xf357f2016aff9030,0x205a9f2f9e4afa88,0x6af1336af0326af0,0xf50d343056af3434,0x56f765f30a4afa91,0x6af30b3af35f4afc,0xf047f0f86af76af2,0x6af0ab4f3824f3d2,0x7f4865feb4fa6af9,0x6af511a9f5b88f45,0xf1938af9f6a9f51b,0xaf3c5af03040dc6a,0x950d08d6af040476,0x9f0c88f4557f0801,0x3f10407186af087a,0xaa9f1416cb101024,0xaff6afe6af7e7f10,0x804bb16117af007,0x7f6c5f01040d30d1,0x27afba9f0d88f165,0xf10d47af060137af,0xd67af170801957a,0xe88f5757f07bd105,0x4019ca9f010aa9f,0x9d1a3af97af887af,0xf87bd47af04e6af3,0xd2f21b7af8021a7a,0xda9f2a24f924f04,0x7af10810d1c7af02,0x7f0804f6afe3af0d,0xaf007af20f88f185,0x7af11ad20316afe7,0x5d15d020820ea9ff,0x3017af50430825d1,0x8af1bad87af57af0,0xafac5f15d0838af2,0xe98f0f48af415dc7,0xfb4f68afb90858af,0xa12fb94b978afe90,0x9f098f1957faa5f8,0x8af88afa7af810fa,0x9f0f18f0f4a8af09,0x4a65f0c4fb24f124,0x9fbd6f401b9f4621,0xa57f0c8afb8af22b,0x1d8af3b9f0198f4,0xf30af0f4720de8af,0x5d2f09aff8af0fb4,0xca5fb65f1c4fc24f,0x57f419af511b9f58,0xf8cf9f4b9f5298fb,0xaf73029afb7af29a,0x59af049af3400d39,0xaf49d155af869af3,0x8af837bd089af379,0x4f6d2f129af80818,0x1c57fc65f2c4f0d2,0x3df9f05b9f3398f,0xf3020d243298af03,0x343299af049afe8a,0xf29890323232a9af,0x9af34af089089b8a,0xaf498fd57f890b9b,0x3027bd0408910c9,0xf04d9af2404000d2,0x20259af020202e9a,0x3430aaf13f9af030,0x8af53a8af0301aaf,0xc7afda5fd65f303c,0x34f10134f9d2f102,0x98f067f1005af102,0x1505809f898f1047,0x50d103aaf12aaf06,0xd8bd8bd1081020d,0xd2f10815af15af00,0xaaf434f334fbd2fa,0x4f0134f7aaf6aaf5,0xf267f167f1e65f3c,0xf9aaf8aafa98f998,0x89106b9f798faaa,0xaafbaaf089089089,0x908c6afeaafdaafc,0xf10825af40d8bd18,0x9d2f225af08bd3aa,0x21067f20baffaaf0,0x2baf035aff901baf,0xd2f21839af04210d,0xf1ea5f634f534f0c,0x7b9fb98f367f2136,0x35aff91ef9f09b9f,0x23aaf3baf02d7af0,0xf046baf5baf04baf,0xbaf08b9fc98f5467,0xbaf9baf3baf8baf7,0xaafbaaf04208305a,0x50303030834baf2c,0xaaf3503083043830,0x306baf5bafeaafd,0x2f834fdd2f01bf0f,0xf0f400a8f1567f0e,0xe2f4b91f04cf0f1b,0xe98f667f48b34f01,0xa8f967fd56f48406,0xaf7bafc3af4013d1,0x91f04dbafcbaf0bb,0xd56f8c34f02e2f8c,0xf84013dfbaf4ebaf,0x1caf00caf8bafd3a,0x2caf8d34f3e2f06,0xbaf034caf1353caf,0x30432caf020cafb,0xf136caf02305caf3,0xbaf508caf30437ca,0xaf033caf051caf0c,0xdd2f202df0f25d9c,0xf04e2f2bcafacaf0,0xf21667f24f34fe34,0x192820ab9f21cca,0xfdcaf9caf0279caf,0xf0daffcafecaf834,0x3af82daf1daf4e98,0xef0f196caf0725df,0x6e2f5e2f8d91f04,0x67fe56f8144f044f,0x3af840bb9f2a8f4a,0x2f125d06cafabaff,0xdb101ae2f0544f9e,0x6a8f1065a8fd67f,0x40d13033daf79af1,0x3120d32aaf10800d,0xe2f1b1fe91f10830,0x4f35daf4daf644fb,0xcc5f1f65f4c4f054,0x6daf7a8fe67ff56f,0x4af10315a8f37daf,0x30d8daf089af3030,0xaf2aaf089af43043,0x50d31730193039d,0xf09e2f2103083103,0xf21744f02bdafada,0xcb9f321cdaf21d67,0x3030420431ff9f0,0xaf9baf0302730192,0xa8f5f67f089daf3d,0x135030308caf3208,0xaf3030308303ddaf,0xedaf13030303505c,0xfdaf010303503083,0x8f1077f81eaf0eaf,0x77f04040404080aa,0x104012eaf0ba8f42,0x80284eaf3eaf060,2052]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7_8 : List (List Nat) := decS s9_W 70 [0x1ec2972059431ec7,0x72059431d3d72043,0x431da62059431da,0x943172059437c172,0x20594313c72f9d05,0x94317ae7204313c6,0x172059445e317205,0x43121e720ad05943,0xae72043121e62059,0x59431b9720594318,0x31b96259431b9620,0x2962059431297204,0x1720431296059431,0x9059431679205943,0x431d967925943167,0x43d95792043d9620,0xaa1779204381d620,0xe72043aa16792043,0xe30f3167920431c4,0x1297790431b96204,0x6792431296792043,0x83d31b972043142d,0xd1520483d1b96204,0x620432a1b9720483,0x20432a162042a1b9,0x91d31b962042a15,0xd31b962091d3152,0xd31520420d316202,0x4316205943162020,0x962043129b977920,0x243129b96043129b,0x11b2972043129bc7,0x94a7204311b62043,0x459d31297204312,0x1297204312970e72,0xe720435a1620435a,0xa43129720431299a,0xa315201a31296201,0x9720431294cd7201,0xfb31296204fb312,0x20fb315204fb3162]
theorem s9_l_7_8 : LevelN true s9_T 7 s9_d_7_8 := stepQ (nl := 2933) (nx := s9_x_6) (decH s9_P_7 1565 [0x435030304304350,0x5030450430430303,0xf303219203030303,0x52da303b7d219452,0x193190305eaf101f,0x6eaf3219b7d21932,0xc9f9eaf8eaf7eaf,0xeafbeafaeaf020af,0xeaffeafeeafdeafc,0xaf201f0fafb7d19c,0x4faf3faf2faf11f,0x7faf1906faf45faf,0xf122f2b1f541f197,0x377f236f6f5f0274,0xdb9f1d8fca8f9a7f,0x65af81af30af1c9f,0xfdeaf8faf01999af,0xfaf29faf19202eea,0xfafbfaf326eaf6aa,0xdfaf837f5499f21c,0xaf1301f523232e9d,0x21dfaf2302efaf7e,0x23ffaf202142c9f5,0x1f4a54d5253c00bf,0x1f4a3b5212302010,0xbfe9d238eaf35d50,0x230bf20bf3c9f510,0xf235d201f40bf525,0xf42060bfa9e9d50b,0x999c56212020270b,0x1f601f401ffb2050,0x5d23b1f1a1f35d64,0xb5f175f35d5844f3,0x6f436f336f7f5f21,0x291afa49f52d8f9f,0xdaf4caf5f7af75af,0xa93290bf05280bfd,0x29eaf1ec8f351af2,0xf01903232310bf21,0xf243c0bfb0bf2a0b,0x3020d0bf73af34ba,0x3e0bfaeaf02a1f30,0xf323f0bf20bf4320,0xf03230324d0bf40a,0x132030304320301b,0x1303011bf20330bf,0x1bf020a9af120d04,0x32beaf049af30322,0xbf2032323211bf34,0xd61bf51bf041bf31,0x196b0270d020260,0xd088c7c066b005d5,0xbf0370d5a0201910,0xf030c1bfb1bf35a1,0xb7b035f2d80d3dea,0xf3b5f1bf80d6b328,0xb19722bf12bf302b,0xe0d80d2c0d60d8b7,0xafceaf80dda280d3,0x232323d82d80d2ee,0x31995770d6b215d3,0xbd043849bd30ac51,0x3a53071990d330da,0x2bf70d090d30302c,0x477f80bf292ad196,0x72bf20eb9fda8f5,0x8b7b92bf82bf7b02,0xfeaf0e7d20801f23,0x4fa44f0ce2f28faf,0xf536f2b2bfa2bfb4,0xd2bfc2bf3d8fba7,0x2085af2001bf2ead,0x3bf03bff2bfe2bf0,0x8ba1af058b90d7b1,0x701a01f33bf23bf,0x73f32d841fb01f07,0xd8ffa8fea7f577f8,0xf0b8ffa7f677f075,0xfa2bf53bf43bf6d8,0xbf32d83bf73bf63b,0x7f777f636f9f5f93,0xaf4c9f7d8f1b8f0b,0xbf62bfb9af95afb1,0x2b8f1b7f877fab63,0x7b2bf01a3bf8d8f,0xc3bfb3bfa3bf43bf,0xb7f0290294b64d2a,0xd3bfc2bf0293b8f2,0x4bfa01ff3bfe3bf,0xfde2f029c01f14bf,0xf5c4fd44fc44fee2,0x44bf834bf24bf375,0x69f6f3d64bf54bf0,0x624d299974bfbc4,0xf29f3d0736f29029,0x9024d338f238f3b7,0xbf72bfc9afa5af02,0xac4d29d3bfe3bfd2,0xf290153bf6c02902,0x440d1050202904b8,0xe3bf020660db5af0,0x94bf084bf294b70d,0x4d763bf60d7ba4bf,0x8b7b050d3bfd4d54,0xf06078bb4bf0570d,0x7f832f0701901e01,0x9f9d8f6b8f8b7fd7,0x21047cbbd2c4bfcc,0xbbd025a020d9f020,0x231bff4bfe4bf8c,0x44ffe2f105bf0d9f,0x15bf31bf0404060e,0x35bf25bf0bbd2012,0xbd021d9f025a0202,0x241bf55bf45bf06b,0x1f75bf65bf1d9f0,0x2011ff01f085bf2e,0xff44f03f2f20a41f,0x621a92095bf42454,0xbf5f20120694d4c2,0x7ff17f20936f836f,0xb4d94dad8f84d9b,0xbf02020e5afc1af2,0x2f0f2fc5bfb5bfa5,0xbfd5bf554f054f4f,0x89f84d9b7ff5bfe5,0xd9aff5afc1afb4da,0xbf0e4bf406bf41bf,0xf0251bf10d45bf25,0xf2f04111f16bf2d9,0x9f7b8fe77f4154f1,0xf126bf051bf8409c,0xbf0855bf35bf0f4b,0xd04136bf3d9f0261,0xf2f2f1e9af06af00,0x77f10654f254f5f2,0xaf04d9fac9f8b8ff,0x61bf02baf06af150,0x13c21a92301946bf,0x30304204304afc52,0xb090d360d0790d30,0xd016c01c292a07a,0x15bf592bf56bf076,0x6bf26bf06bfa5bf0,0x76bf066bf2cad034,0xf9b8f5087f0286bf,0xbf96bf6b02020bc9,0x4bf08d13bfb6bfa6,0xf16bf065bf05bf2c,0xbf0c6bf90d6b236b,0xbff6bf2dade6bfd6,0xf37bf27bf17bf007,0x2354f0202211f47b,0xf57bf02026afa36f,0xf35736b67bf0533b,0x737593f3087bf77b,0xf30a7bf97bf3558d,0xf58d730c6bf376f2,0xe7bfd7bfc7bfb7b,0x28bf18bf08bff7bf,0xa1bff1bf48bf38bf,0xbf0703058bf411f5,0xf3754f711f7da368,0x8d7d6bf0f1bf77c4,0xbf188bf611f78bf5,0x4c8bf0b8bfa8bf98,0x1f719e8bf070d8bf,0xfdf5f0874f953f81,0xfbb8fdb7f187fb36,0xf36afd1af6d9fbd8,0xf8bf03137a1bff9a,0x9f979f19bf09bf35,0x9bf5b7bf2b848fa7,0xb4b49bf39bf37ad2,0x5c7bf15e6bfa75f3,0xf5295154ac5129bf,0xb8fb75f5059bf911,0xf579952e4d3a530c,0x99bf89bf379bf69b,0x7bf10c7fd0afc0af,0xf3293134a9bf515d,0xd515e7bfcbd52c75,0xbfc9bfb9bfa9bf7a,0x1f02bf84bfe9bfd9,0xa530d75f5a11f041,0xff9bff6bfdb8f503,0xb11fcbd0abf50611,0x6a1fcbdc41f5c11f,0xc4f5854f7f2f4b1f,0x7ad5e75f575fcbd8,0xd052abf4501abf99,0xa951503abfcc5604,0x4dc36f4b5f5c5050,0x79f808f708feb7f0,0x8af46af14afe1afc,0x2bfedaf7caf0aaf2,0x50407bf66bf84bf0,0x87afeaafdaafabd0,0x8bf0303034abf05,0xdbd344abf3b9bf43,0xf3036abf9b7a1f30,0xaf537abf55b5ff75,0x17bf325d038af344,0xf518bff7bf9b97bf,0xdabd3c9bf543439b,0x4bfb4bf94bf30ddb,0x9b5d11fb1bf12bfa,0x3954f8f2f9b38abf,0xbf085f675f9b9c4f,0x44afeb8f587f539a,0x4bf94bf12bfaabf3,0x11f67bf27bf76bfb,0xfa54f9b9f2f89b4e,0xfb8f687f4775f6c4,0x4bfb1bf860af7d9f,0x5babf0309bd86bfa,0x528bf076af309bd3,0x37bf185f30cabf34,0xbfdbd3043d9bf130,0x30303030303030ca,0x548bf38bf0a7bf30,0x9bd3e9bf513149bf,0x1fc1bf22bf508dbd,0xfac4fb54faf2f0f1,0x300c8f787f53285,0x450d147bf022bf3,0x54fbf2f11aaf56af,0xf887f1385fbc4f0c,0xaaf8daf108d9f1c8,46133264129]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_d_7 : List (List Nat) := ((((((((s9_d_7_0 ++ s9_d_7_1) ++ s9_d_7_2) ++ s9_d_7_3) ++ s9_d_7_4) ++ s9_d_7_5) ++ s9_d_7_6) ++ s9_d_7_7) ++ s9_d_7_8)
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s9_l_7_0 s9_l_7_1) s9_l_7_2) s9_l_7_3) s9_l_7_4) s9_l_7_5) s9_l_7_6) s9_l_7_7) s9_l_7_8)
def s9_x_7 := toC16 s9_d_7
theorem s9_n_7 : 609 = s9_d_7.length := by decide +kernel
def s9_P_8 : List (List Nat) := [[0,7,6,1,4,8,21,136,234,354,355,448,449,521,564,610],[611,613,614,627,628,629]]
def s9_d_8 : List (List Nat) := decS s9_W 32 [0x43172d620431896,0x431a3d6204312c62,0x2043186204317620,0x2043199620431496,0x20fc43162043db16,0x43111d620431fa6,0xe904316204309162,0x204311c620431562,0x75d2043162043616,0x431a0d6204316a6,0x3a043162048c3162,0x4314b6204316b62,0xc2043162043b3162,0x431ec620431ba64,0x9204316205943162,0x43129620431b967,2]
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := stepQ (nl := 609) (nx := s9_x_7) (decH s9_P_8 1394 [0xf930f3131830f352,0xfd30fc30fb30fa30,0xf140f040ff30fe30,0x6540f440f340f240,0xf840f740f3640f62,0xfc40fb40fa40f940,0xf050ff40fe40fd40,0xf450f350f250f150,0x2850f750f650f550,0xb50fa50f950f2126,0xfe50f26d50fc50f,0xf43434343060ff5,0x31460f360f260f16,0xf05560f3202830f,0xf960f860f760f66,0xfd60fc60fb60fa6,0xf070f3616f60fe6,0x30470f370f270f17,0x770f01670f0570f1,0x2161a70f970f870f,0x70fd70fc70fb70f1,0x80f080f1613f70fe,0x80f130380f280f31,0x76780f0680f580f4,0x80f2a80fb30f980f,0x60fe80fd80fc80fb,0xf190f090f1f80f6,0xf590f490f390f629,0xf990f890f790f690,0xc90fb90f7640fa90,0xa0ff90fe90fd90f,0x4a0f3a0f2a0f1a0f,0x8a0f7a0f6a0f5a0f,0xca0fba0faa0f9a0f,0xb0ffa0fea0fda0f,0x4b0f3b0f2b0f1b0f,0x8b0f7b0f6b0f5b0f,0xb0fe30fab0f79b0f,0xfeb0fdb0fcb0f2b,0xf1c0f10c0f960ffb,0x5c0f4c0f63c0f2c0,0x9c0f8c0f7c0f6c0f,0xc0fcc0f7bc0fac0f,0xd0f0d0ffc0fec0fd,0xd0f4d0f3d0f2d0f1,0xd0f8d0f7d0f6d0f5,0xd0fcd0fbd0fad0f9,0xe0f0e0ffd0fed0fd,0xe0f4e0f3e0f2e0f1,0xe0f8e0f7e0f6e0f5,0xce0f20140fbe0f89,0xe0f0101c60fde0f0,0xf0f0f0f490ffe0fe,0x8b90f62f0f5c0f1,0x6f0f5f0f4f0f3f0f,0xaf0f9f0f8f0f7f0f,0xef0fdf0fcf0fbf0f,0x201f101f001fff0f,0xf440f068401f301f,0xf0701f601f202501,0xf890f801f0101e60,0xfb01f9c0fa01f901,0x1fe01fd01f086c01,0x1f211f111f011ff0,0x1f611f511f411f31,0x1fa11f911f811f71,0xfe11fd11fc11fb1,0xf740f35f11f0583,0xfc90f080f070fe5,81614558216720588,0x1f421f0321f4221f,0x21f212721f621f52,0xf30b21fa21f921f8,0xf0e21f404d21fc21,0x3231f131f031ff21,0xfdc0f3d90f52331f,0xf1431f212d01f3f0,0xf831f731f631f531,0xfc31fb31fa31f931,0x5041ff31fe31fd31,0x41f341f241f141f1,0xf1170f3641f541f4,0xe01f4f0fec0f3e90,0x941f841f3741f121,0xd41fc41fb41fa41f,0x51f051ff41fe41f1,0x241f351f252251f1,0x751f651f551f451f,0x212fc0ff90f0840f,0x4a51f0951f40851f,0x51fd51fc51fb51f0,0x61fb00fb30ff51fe,0xfb00f2940f161f0,0xf1a0f0a0f180f27,0x9f01f5f0f1d0f0d,0x1f021f561f461f19,0xf961f861f1761f66,0x2d61fc61fb61fa61,0x171f071ff61fe61f,0x571f471f371f271f,0x1909671f741f821f,0xa71f971f871f771f,0xe71fd71fc71fb71f,0x281f181f081ff71f,0xa0f3a40f481f381f,0x25681f2581f2d0f2,0xf841f2011f36f0f6,0x2881f4343781f671,0xf24343a81f21981f,0xfd81fc81fb81f461,0xf191f091ff81fe81,0xfa00fe30f391f291,0xf691f1909591f491,0x991f1891f221f791,0x91fc91f2b91fa91f,0xa1f0a1ff91fe91fd,0x40fb40f3a1f2a1f1,0x80f370fa00ff50fc,0xd0f3d0f4a0f3a0f2,0x1f2921f111f7f0f4,0x1f1909a41f941f43,0x1f7a1f6a1f5a1f4a,0x1fba1faa1f9a1f8a,0x1ffa1fea1fda1fca,0x1f3b1f2b1f1b1f0b,0x1f6b1f215b1f254b,0xf5a0f38b1f7b1f69,0x4a1f2211f8f0f5d0,0xab1f9b1f43434343,0x140fdb1fcb1fbb1f,0xd40ffb1feb1fe00f,0xa0f380f470fe00f2,0x11faf0f9f0f6d0f6,0xc1f2c1f3929411f3,0x1f15c1f4c1f421f3,0x1f9c1f8c1f7c1f6c,0x1ff61fcc1fbc1fac,0x1fd91ffc1fec1fdc,0xfb21fa21f21d1f0d,0xf781f771f851fb41,0xf39292d1f6a1f5a1,0xf6d1f5d1f4d1f3d1,0xfad1f9d1f8d1f7d1,0xfed1fdd1fcd1fbd1,0xf2e1f1e1f0e1ffd1,0x3e1f7d0f7a0f0e40,0x4e1f040402d1f252,0x7e1f6e1f215e1f2,0xc1fae1f9e1f28e1f,0x29be1f0505440f02,0x1f0101621fce1f39,0x1ffe1fee1f371fde,0xff40f21f1f0f1f1a,0x8d0f8a0f0060f050,0x71fc41f2511fbf0f,0x1f02f1f39297a1f8,0x1f6f1f5f1f4f1f3f,0x52af1f9f1f8f1f7f,0xfdf1fcf1f21bf1f2,0x9d0f9a0f3ce1fef1,0xa1f2c21f611fcf0f,0xf1f434343432f1f8,0xf3202f102f002ff,0xfaa0f05302f0566,0x23021fbd0fad0fba,0x2f602f3502f402f,0xfd41fd21f32802f7,0xf49303d1f9a1f971,0x2fc02fb02f01a02,0xf01490f02f1e02fd,0xf312f212f112f012,0xa0f570f1810f4150,0xf412f1cd0f810fc,0xf951f1711fdf0f81,0x1f21512faa1f4a71,0x612ff02f13f1f44d,0x912f812f712fa02f,0x60f0c12fb12fa12f,0x202221fd12f35059,0x22f01f12f49e12f3,0xf3322f222f122f0,0xfea0fda0f480f67,0xa51f531f30ed0fdd,0x49305d1fba1fb71f,0x2f622f522f0422f1,0x922f1b10f1822f72,0x2fb22ff12fa22f12,0xfa0f1b10f4250fc2,0x811fef0ffd0fb10f,0x1fca1f4c71fe21f1,0xfd22f422f14f1f6d,0x3132f032ff22fe22,0xb0f05232f05c60f,0x421f911fff0f0e0f,0x41ff21f32332f323,0xd1f7d1fda1fd71fe,0x2f532f5935f1f08,0x32f022f732f632fb,0x22f0612f101932f8,0xf0b32f1590a32f15,0xf1770f04350fc32,0x1f151d32f1e0f01b,0x9d1fea1f4e71fb5,0x42f12f32f1e32f4,0x42f0142fa32f012f,0xf0532f442f342f12,0x2621f542f3505e60,0x2f742f59642f320,0x42f222f942f842fd,0xf580f870f31b42fa,0xa11f001f02e0f2b0,0xa1ff71fc51f631f3,0xf36f1f0bd1fad1ff,0x2f1590d22f101112,0x2f151e42f0d42fc4,0x252f152f052f12f4,0xf3b0f04450f742f,0xb1f4081f1031f3e,0xfc42f622f140cd1f,0xf00f550f452f0352,0x552f680f970f160f,0x4b0f752f652f490f,0x131fb11f101f4e0f,0x852fd51ff41fd31f,0x52fa52f2952ff61f,0xb1fb81f181fc52fb,0xe1fed1fdd1f9b1f1,0x52fff1f8f1f7f1f7,0x2ff52f1e52fb02fd,0x2f712f212f162f06,0x2f142fb32fe22f72,0x89462f7969352fd4,0x2f962f862f762f99,0xf0650f99897969a6,0xf5e0f6b0f5b0f260,0xfb62fc11f201f6e0,0x2f59c0f05d62fc62,0x281f051fe31f06e6,0xfd1fab1f2b1fc81f,0x1f02072ff62f002f,0xf22f812f02172f1a,0xf862f1222f01272f,0xb9c9b9a90a62f962,0x890fa9462fc9762f,0x772f371f672f0505,0xfa72f20972f2872f,0xd02f0d72fc72fb72,0x82f010f72f1e72f,0x382f7969282f182f,0xf360f750f482fa9,0x1f8e0f7e0f8b0f7b,0x1fd81f381f151ff3,0x1f1e1f0e1fbb1f3b,0x69032f912f102f9f,0x782f682f582fa979,0x82f982f55c0f882f,0x2f2c82fd91fb82fa,0x2f092ff82fe82fd8,0xf392f1292f192f02,0xf792f692f592f492,0xf9989482fc9b9892,0xa70f460f5850f382,0x301f9e0f9b0f780f,0x231fe11fd11f401f,0x481fe51f251f041f,0x2e1fcb1f4b1fe81f,0x312f202faf1f8e1f,0xc32f132f822fa12f,0x9989452fe42f242f,0x782f682f582fc9b9]) s9_cfg s9_l_7 s9_n_7 rfl (by decide +kernel)
def s9_x_8 := toC16 s9_d_8
theorem s9_n_8 : 32 = s9_d_8.length := by decide +kernel
def s9_P_9 : List (List Nat) := [[56,21,57,58,59,60,61,62,63]]
def s9_d_9 : List (List Nat) := decS s9_W 1 [2114325]
theorem s9_l_9 : LevelN true s9_T 9 s9_d_9 := stepQ (nl := 32) (nx := s9_x_8) (decH s9_P_9 33 [0x40f040f876543210,0x40f440f340f240f1,0x40f840f740f640f5,0x40fc40fb40fa40f9,0x50f050ff40fe40fd,0x50f450f350f250f1,31423090933]) s9_cfg s9_l_8 s9_n_8 rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 10 := lowSearch s9_B s9_l_9 (by decide +kernel)
def stop_T : Nat := 3468049581288770696
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,2,10),(4,5,21),(5,4,36)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,10,[3,2,5,1,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,10,[3,2,5,1,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,10,19,21,27,28,37,42,43,44,53,60],[2,5,12,23,40,52,59])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,1024,524288,2097152,134217728,268435456,137438953472,4398046511104,8796093022208,17592186044416,9007199254740992,1152921504606846976]
def stop_QM : List Nat := [4,32,4096,8388608,1099511627776,4503599627370496,576460752303423488]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 127 12 7 128 (ofL [72624976668147841,132104]) (ofL [1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]]
def stop_P_10 : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := decS stop_W 1 [88285446]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := stepQ (nl := 0) (nx := []) (decH stop_P_10 1 [0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 3468049581288770696
def wit : Circuit := ⟨[⟨.or, [0,3]⟩, ⟨.or, [1,2]⟩, ⟨.and, [1,4]⟩, ⟨.or, [1,4]⟩, ⟨.not, [9]⟩, ⟨.or, [8,10]⟩, ⟨.or, [2,5]⟩, ⟨.and, [11,12]⟩, ⟨.not, [13]⟩, ⟨.and, [14,6]⟩, ⟨.and, [10,5]⟩, ⟨.or, [16,15]⟩, ⟨.and, [17,7]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 36) (p1 := 38) (p2 := 39) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_129673__k13

theorem PEqualNP.Outside.V_meta_129673__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3468049581288770696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3468049581288770696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129673__k13.upper, PEqualNP.Outside.V_meta_129673__k13.lower⟩
