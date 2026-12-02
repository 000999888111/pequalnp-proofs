import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130071__k13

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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 &&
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

def s1_T : Nat := 0xe8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64,128]
def s1_QM : List Nat := [1,2,4,16]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P3 : List (List Nat) := []
def s1_D3 : List (List Nat) := decS s1_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 0) (nx := []) (decH s1_P3 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0xacacacacacacacac
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P2 : List (List Nat) := []
def s2_D2 : List (List Nat) := decS s2_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 0) (nx := []) (decH s2_P2 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_I2 (by decide +kernel)
def s3_T : Nat := 0xa8c0a8c0a8c0a8c0
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xcccccccccccccccc,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s3_y0 : SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_y1 : SliceProp true s3_R s3_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_y2 : SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_y0,s3_y1,s3_y2,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[6,7,11,13,15],[0,1,2,3,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [64,128,2048,8192,32768]
def s3_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xaa00aa00aa00aa00,0xf000f000f000f000,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xf000f000f000f0,0xccc0ccc0ccc0ccc,0x30f030f030f030f0,0xc0c0c0c0c0c0c0c0,0xaa22aa22aa22aa22,0xaa0aaa0aaa0aaa0a]]
def s3_P2 : List (List Nat) := []
def s3_D2 : List (List Nat) := decS s3_W 2 [0x1409304193]
set_option maxHeartbeats 0 in
theorem s3_I2 : LevelN true s3_T 2 s3_D2 := levelStep_fast (nl := 0) (nx := []) (decH s3_P2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_X2 := toC16 s3_D2
set_option maxHeartbeats 0 in
theorem s3_N2 : 2 = s3_D2.length := by decide +kernel
def s3_P3 : List (List Nat) := [[3,4]]
def s3_D3 : List (List Nat) := decS s3_W 8 [0x474213094210394,0x484203194150441,0x210494106441]
set_option maxHeartbeats 0 in
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := levelStep_fast (nl := 2) (nx := s3_X2) (decH s3_P3 3 [1]) s3_cfg s3_I2 s3_N2 rfl (by decide +kernel)
def s3_X3 := toC16 s3_D3
set_option maxHeartbeats 0 in
theorem s3_N3 : 8 = s3_D3.length := by decide +kernel
def s3_P4 : List (List Nat) := [[6,9,5,8,0,4,2,7,1,3,10]]
def s3_D4 : List (List Nat) := decS s3_W 6 [0x6352150352102935,0x8521044210375210,8451]
set_option maxHeartbeats 0 in
theorem s3_I4 : LevelN true s3_T 4 s3_D4 := levelStep_fast (nl := 8) (nx := s3_X3) (decH s3_P4 15 [0x1930212098761504,3]) s3_cfg s3_I3 s3_N3 rfl (by decide +kernel)
def s3_X4 := toC16 s3_D4
set_option maxHeartbeats 0 in
theorem s3_N4 : 6 = s3_D4.length := by decide +kernel
def s3_P5 : List (List Nat) := [[0,2,1,7,3,5,6,4,8]]
def s3_D5 : List (List Nat) := decS s3_W 1 [135220]
set_option maxHeartbeats 0 in
theorem s3_I5 : LevelN true s3_T 5 s3_D5 := levelStep_fast (nl := 6) (nx := s3_X4) (decH s3_P5 11 [0x81765010432]) s3_cfg s3_I4 s3_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_I5 (by decide +kernel)
def s4_T : Nat := 0x2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P2 : List (List Nat) := []
def s4_D2 : List (List Nat) := decS s4_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s4_I2 : LevelN true s4_T 2 s4_D2 := levelStep_fast (nl := 0) (nx := []) (decH s4_P2 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_I2 (by decide +kernel)
def s5_T : Nat := 0x8e808e808e808e8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xcccccccccccccccc,3,[0,2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s5_y0 : SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false) := mkSlice (w := 1) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y1 : SliceProp true s5_R s5_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y2 : SliceProp true s5_R s5_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_y0,s5_y1,s5_y2,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,6,7,11],[0,1,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64,128,2048]
def s5_QM : List Nat := [1,2,4,16,256,512,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xf000f000f000f0,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0c0c0c0c,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0x4c4c4c4c4c4c4c4c,0x2a2a2a2a2a2a2a2a,0x8888888888888888,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c]]
def s5_P2 : List (List Nat) := []
def s5_D2 : List (List Nat) := decS s5_W 2 [0x1194300943]
set_option maxHeartbeats 0 in
theorem s5_I2 : LevelN true s5_T 2 s5_D2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_X2 := toC16 s5_D2
set_option maxHeartbeats 0 in
theorem s5_N2 : 2 = s5_D2.length := by decide +kernel
def s5_P3 : List (List Nat) := [[4,3]]
def s5_D3 : List (List Nat) := decS s5_W 8 [0x744492104392104,0x1194320094108441,0x106441504432]
set_option maxHeartbeats 0 in
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := levelStep_fast (nl := 2) (nx := s5_X2) (decH s5_P3 3 [1]) s5_cfg s5_I2 s5_N2 rfl (by decide +kernel)
def s5_X3 := toC16 s5_D3
set_option maxHeartbeats 0 in
theorem s5_N3 : 8 = s5_D3.length := by decide +kernel
def s5_P4 : List (List Nat) := [[9,2,10,5,6,0,8,4,1,7,3]]
def s5_D4 : List (List Nat) := decS s5_W 6 [0x653210295321505,0x8532107521044321,12816]
set_option maxHeartbeats 0 in
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := levelStep_fast (nl := 8) (nx := s5_X3) (decH s5_P4 16 [0x1930982043217065,65]) s5_cfg s5_I3 s5_N3 rfl (by decide +kernel)
def s5_X4 := toC16 s5_D4
set_option maxHeartbeats 0 in
theorem s5_N4 : 6 = s5_D4.length := by decide +kernel
def s5_P5 : List (List Nat) := [[0,1,2,4,7,8,3,5,6]]
def s5_D5 : List (List Nat) := decS s5_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s5_I5 : LevelN true s5_T 5 s5_D5 := levelStep_fast (nl := 6) (nx := s5_X4) (decH s5_P5 12 [0x827162540103]) s5_cfg s5_I4 s5_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_I5 (by decide +kernel)
def s6_T : Nat := 0x1818181818181818
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16]
def s6_QM : List Nat := [1,2,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a,0x5050505050505050,0x3030303030303030,0xc0c0c0c0c0c0c0c,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c0,0x2222222222222222,0x4444444444444444,0xecececececececec],[0xa8a8a8a8a8a8a8a8,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xb0b0b0b0b0b0b0b0,0xc8c8c8c8c8c8c8c8,0xeaeaeaeaeaeaeaea,0x4c4c4c4c4c4c4c4c,0x2a2a2a2a2a2a2a2a,0xf4f4f4f4f4f4f4f4,0x3232323232323232,0x5454545454545454]]
def s6_P2 : List (List Nat) := []
def s6_D2 : List (List Nat) := decS s6_W 15 [0x3891032179326903,0x9031a90305639910,0x1e9320d932c9132b,0x211a3200a3f91032,0x14332873]
set_option maxHeartbeats 0 in
theorem s6_I2 : LevelN true s6_T 2 s6_D2 := levelStep_fast (nl := 0) (nx := []) (decH s6_P2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_X2 := toC16 s6_D2
set_option maxHeartbeats 0 in
theorem s6_N2 : 15 = s6_D2.length := by decide +kernel
def s6_P3 : List (List Nat) := [[14,4,13,0,8,6,11,1,12,7,9,2,3,10,5]]
def s6_D3 : List (List Nat) := decS s6_W 12 [0x2104421034210094,0x9210421054192104,0x1074210642139042,0x594210494281042,33]
set_option maxHeartbeats 0 in
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := levelStep_fast (nl := 15) (nx := s6_X2) (decH s6_P3 18 [0x2211909871650043,0x59493929]) s6_cfg s6_I2 s6_N2 rfl (by decide +kernel)
def s6_X3 := toC16 s6_D3
set_option maxHeartbeats 0 in
theorem s6_N3 : 12 = s6_D3.length := by decide +kernel
def s6_P4 : List (List Nat) := [[8,9,10,11,0,3,1,2,6,5,7,4]]
def s6_D4 : List (List Nat) := decS s6_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s6_I4 : LevelN true s6_T 4 s6_D4 := levelStep_fast (nl := 12) (nx := s6_X3) (decH s6_P4 12 [0x291909876543210]) s6_cfg s6_I3 s6_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_I4 (by decide +kernel)
def s7_T : Nat := 0x2ca02ca02ca02ca
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s7_y0 : SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_y1 : SliceProp true s7_R s7_T (0xff00ff00ff00ff,3,[1,0,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_y0,s7_y1,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,64,128,512]
def s7_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcc00cc00cc00cc,0xa0a0a0a0a0a0a0a]]
def s7_P3 : List (List Nat) := []
def s7_D3 : List (List Nat) := decS s7_W 2 [0x3105410244]
set_option maxHeartbeats 0 in
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_X3 := toC16 s7_D3
set_option maxHeartbeats 0 in
theorem s7_N3 : 2 = s7_D3.length := by decide +kernel
def s7_P4 : List (List Nat) := [[0,3,1,2]]
def s7_D4 : List (List Nat) := decS s7_W 1 [200740]
set_option maxHeartbeats 0 in
theorem s7_I4 : LevelN true s7_T 4 s7_D4 := levelStep_fast (nl := 2) (nx := s7_X3) (decH s7_P4 4 [12816]) s7_cfg s7_I3 s7_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_I4 (by decide +kernel)
def s8_T : Nat := 0x18b818b818b818b8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s8_y0 : SliceProp true s8_R s8_T (0xff00ff00ff00ff00,5,[0,1,2],false) := mkSlice (w := 8) s8_B s6_B s6_L (by decide +kernel)
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_y0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,128,2048,4096]
def s8_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P5 : List (List Nat) := [[0]]
def s8_D5 : List (List Nat) := decS s8_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s8_I5 : LevelN true s8_T 5 s8_D5 := levelStep_fast (nl := 0) (nx := []) (decH s8_P5 1 [0]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_I5 (by decide +kernel)
def s9_T : Nat := 0x280028002800280
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s9_y0 : SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3],false) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_y0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[7,9],[0,1,2,3,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [128,512]
def s9_QM : List Nat := [1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 16383 2 14 16384 16385 0xfffffff s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P5 : List (List Nat) := [[0]]
def s9_D5 : List (List Nat) := decS s9_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s9_I5 : LevelN true s9_T 5 s9_D5 := levelStep_fast (nl := 0) (nx := []) (decH s9_P5 1 [0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_I5 (by decide +kernel)
def s10_T : Nat := 0x280ca800280ca80
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,11,27)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xffff0000ffff,6,[1,0,3,2],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xaaaa0000aaaa0000,5,[1,2,3],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false),(0x8888888888888888,3,[2,3,4],false),(0xaa00aa00aa00aa00,3,[4,2,1],true),(0xcccc0000cccc,4,[0,2,3],false),(0xff000000ff00,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s10_y0 : SliceProp true s10_R s10_T (0xffff0000ffff,6,[1,0,3,2],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y1 : SliceProp true s10_R s10_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y2 : SliceProp true s10_R s10_T (0xaaaa0000aaaa0000,5,[1,2,3],false) := mkSlice (w := 17) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y3 : SliceProp true s10_R s10_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y4 : SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y5 : SliceProp true s10_R s10_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y6 : SliceProp true s10_R s10_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false) := mkSlice (w := 6) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y7 : SliceProp true s10_R s10_T (0x8888888888888888,3,[2,3,4],false) := mkSlice (w := 3) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y8 : SliceProp true s10_R s10_T (0xaa00aa00aa00aa00,3,[4,2,1],true) := mkSlice (w := 9) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y9 : SliceProp true s10_R s10_T (0xcccc0000cccc,4,[0,2,3],false) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y10 : SliceProp true s10_R s10_T (0xff000000ff00,3,[1,0,2],false) := mkSlice (w := 8) s10_B s2_B s2_L (by decide +kernel)
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_y0,s10_y1,s10_y2,s10_y3,s10_y4,s10_y5,s10_y6,s10_y7,s10_y8,s10_y9,s10_y10,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(8,[]),(3,[]),(9,[]),(7,[]),(10,[]),(2,[]),(0,[]),(2,[(0,1,2)]),(5,[]),(1,[(0,1,2),(3,4,0)]),(1,[]),(3,[(2,0,2)]),(1,[(0,1,2)]),(2,[(3,1,2)]),(2,[(0,0,2)]),(2,[(0,0,1)]),(4,[]),(3,[(2,1,3)]),(2,[(0,1,2),(3,3,0)]),(2,[(2,0,1)]),(1,[(2,2,3),(0,1,2),(3,5,0)]),(1,[(0,0,1)]),(2,[(0,0,2),(3,3,1)]),(2,[(2,0,1),(3,3,2)]),(1,[(2,2,3),(0,1,2)]),(1,[(2,1,2)]),(1,[(0,0,2)]),(1,[(0,0,2),(3,4,1)]),(1,[(2,2,3)]),(2,[(2,1,2)]),(0,[(0,1,3)]),(2,[(1,1,2)]),(2,[(1,1,2),(0,3,0)]),(2,[(0,0,2),(1,3,1)]),(2,[(3,0,2)]),(2,[(2,0,2)]),(1,[(2,2,3),(2,1,2)]),(0,[(2,1,3)]),(0,[(0,1,3),(3,4,2)]),(1,[(2,0,2)]),(0,[(0,0,3),(0,2,3)]),(3,[(0,1,3)]),(0,[(0,2,3)]),(0,[(0,0,3),(2,2,3)]),(0,[(2,2,3),(3,4,0)]),(0,[(0,2,3),(3,4,1)]),(0,[(2,2,3)]),(0,[(0,0,3)]),(0,[(0,0,3),(0,2,3),(3,5,1)]),(1,[(2,0,2),(2,2,3)]),(0,[(0,0,1)]),(0,[(0,1,2)]),(2,[(3,0,1),(3,3,2)]),(0,[(2,1,3),(0,0,3)]),(0,[(2,1,3),(3,4,0)]),(0,[(0,1,3),(0,0,3)]),(0,[(0,1,3),(3,4,2),(0,0,3)]),(1,[(0,2,3)]),(1,[(2,2,3),(0,0,2)]),(4,[(2,0,1)]),(1,[(0,0,2),(3,4,1),(2,2,3)]),(3,[(1,0,2)]),(2,[(3,0,1)]),(0,[(3,0,3)]),(2,[(1,0,1)]),(1,[(2,0,2),(1,4,3)]),(0,[(3,1,2)]),(1,[(2,1,2),(1,4,3)]),(5,[(2,2,3),(3,2,3)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[7,9,11,14,15,23,25],[0,1,2,3,4,5,6,8,10,12,13,16,17,18,19,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [128,512,2048,16384,32768,8388608,33554432]
def s10_QM : List Nat := [1,2,4,8,16,32,64,256,1024,4096,8192,65536,131072,262144,524288,1048576,2097152,4194304,16777216,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 70 70 33554431 7 25 33554432 0x40000020000010000008000004000002000001 0x7fffffffffffffffffffffffffffffffffffffffffff s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xc0c0c0c0c0c0c0c0,0xf000f000f000f000,0xcc00cc00cc00cc00,0xaa00aa00aa00aa00,0xa0a0a0a0a0a0a0a0,0xaaa0aaa0aaa0aaa,0xff000000ff000000,0xf000f000f000f00,0xcccc0000cccc0000,0xa0a0a0a0a0a0a0a,0x8888888888888888],[0x3300ff003300ff00,0xc0c0c0c0c0c0c0c,0xaa00aa00aa00aa,0xff000000ff00,0xcccccc00cccccc,0xc000c000c000c000,0x30f030f030f030f0,0xccc0ccc0ccc0ccc,0x5f005f005f005f00,0xcccc00cccccc00cc,0xf000f000f000f0,0xcc000000cc000000,0xaaa0aaa0aaa0aaa0,0xfff0fff0fff0fff0,0xf300f300f300f300,0x22aa22aa22aa22aa],[0xcccc0000cccc,0xa000a000a000a000,0x8080808080808080,0xfaaafaaafaaafaaa,0xf500f500f500f500,0xa0aaa0aaa0aaa0aa,0xcc000000cc00,0x7070707070707070,0x2aaa2aaa2aaa2aaa,0x8800880088008800,0x4c4c4c4c4c4c4c4c,0xfcf0fcf0fcf0fcf0,0xc0ccc0ccc0ccc0cc,0xccc0ccc0ccc0ccc0,0xcc00cc00cc00cc,0xc000c000c000c00],[0xa2a2a2a2a2a2a2a2,0xf050f050f050f050,0xf8f0f8f0f8f0f8f0,0xc4c4c4c4c4c4c4c4,0x70f070f070f070f0,0x2a2a2a2a2a2a2a2a,0xcc0ccc0ccc0ccc0c,0xf030f030f030f030,0xa000a000a000a00,0x3f003f003f003f00,0xff00ff00ff00ff0,0xcc44cc44cc44cc44,0xffa0ffa0ffa0ffa0,0x808080808080808,0xff003300ff003300,0xaa0aaa0aaa0aaa0a],[0x8880888088808880,0x7700770077007700,0xf8f8f8f8f8f8f8f8,0x888088808880888,0xccee00aaccee00aa,0xc000c000c000c0,0x50f050f050f050f0,0xa8a0a8a0a8a0a8a,0xf0aaf0aaf0aaf0aa,0xccfc00f0ccfc00f0,0xaa22aa22aa22aa22,0xff0cff0cff0cff0c,0xa000a000a000a0,0xf0fcf0fcf0fcf0fc,0xc444c444c444c444,0x7f007f007f007f00],[0xfcfcf0fcfcfcf0fc,0x3030f0303030f030,0xfc0cfc0cfc0cfc0c,0x3000f0003000f00,0x3000f0003000f000,0xcc80cc80cc80cc80,0x8a8a0a8a8a8a0a8a,0xaa00aa00aa00aa0,0xfcf030f0fcf030f0,0x8aaa0aaa8aaa0aaa,0x8f808f808f808f80,0xcf000f00cf000f00,0x88008800880088,0x44cc44cc44cc44cc,0xff0aff0aff0aff0a,0xf0faf0faf0faf0fa],[0xfaf0faf0faf0faf0,0xa200a200a200a200,0x80aa80aa80aa80aa,0x8aa08aa08aa08aa,0xcf0f0000cf0f0000,0x4c004c004c004c00,0x80cc80cc80cc80cc,0xc400c400c400c400,0x8cc08cc08cc08cc,0x8000800080008000,0x8088808880888088,0x4ccc4ccc4ccc4ccc,0xeaaaeaaaeaaaeaaa,0xa2aaa2aaa2aaa2aa,0xa222a222a222a222,0x4c444c444c444c44],[0x8f008f008f008f00,0xb300b300b300b300,0xd500d500d500d500,0x5d005d005d005d00,0x3330fff03330fff0,0x8808880888088808,0x22a222a222a222a2,0xc8c0c8c0c8c0c8c0,0xc040c040c040c040,0xf800f800f800f800,0x8c0c8c0c8c0c8c0c,0xf700f700f700f700,0xcae0cae0cae0cae,0xc8c0c8c0c8c0c8c,0xd050d050d050d050,0xccc00000ccc00000],[0xb030b030b030b030,0xffff30f0ffff30f0,0xcc0c0000cc0c,0x2200aa002200aa00,0x80f080f080f080f0,0xcc440000cc440000,0xcc0c0000cc0c0000,0xa020a020a020a020,0xa0a8a0a8a0a8a0a8,0xa0eca0eca0eca0ec,0xace0ace0ace0ace,0xfabafabafabafaba,0xdd550000dd550000,0x30b030b030b030b0,0xeca0eca0eca0eca0,0xce0ace0ace0ace0a],[0x20a020a020a020a0,0xa8a0a8a0a8a0a8a0,0x8a0a8a0a8a0a8a0a,0xccc00000ccc0,0x3cf03cf03cf03cf0,0x33f0fff033f0fff0,0xcccc00c0cccc00c0,0xf8f8f800f8f8f8,0xfff033f0fff033f0,0x30f0fcf030f0fcf0,0x550055005500550,0x88cccc0088cccc,0xf808f808f808f808,0xfaa0faa0faa0faa0,0xccaa00aaccaa00aa,0x5fa05fa05fa05fa0]]
def s10_P3 : List (List Nat) := [[21]]
def s10_D3 : List (List Nat) := decS s10_W 24 [0x7948b517946bc514,0x91940501d7946ab1,0xa65794ba51794657,0x518a79408919b94a,0x51400a5194579193,0x9b94057919421d0a,0x5999451791941f98,0x111d400a5d0d4579,0x9b1b94473aea447,0x943579fa45809794,0xf0d51435791]
set_option maxHeartbeats 0 in
theorem s10_I3 : LevelN true s10_T 3 s10_D3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P3 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_X3 := toC16 s10_D3
set_option maxHeartbeats 0 in
theorem s10_N3 : 24 = s10_D3.length := by decide +kernel
def s10_P4 : List (List Nat) := [[21,6,78,90,85,3,88,10,75,49,82,79,84,76,57,70],[74,72,77,71,25,80,83,93,92,87,89,19,23,86,73,61],[37,91,81,5,53,44,64,18,41,1,62,0,15]]
def s10_D4x0 : List (List Nat) := decS s10_W 32 [0x5a25999532809795,0xd5153279599954,0x16c795409b26a503,0x21b4d543db869532,0x809e953271c4d540,0x5999542c95999542,0x18a53273ada542e9,0xa5950ba495150495,0x5119504951944056,0xad0d50aa64955049,0x1ca5402c55950320,0x518504951f950495,0x9519564951995649,0x4d1d954758095064,0x9ab1545a2809503d,0x9b9505179b0d5064,5016]
set_option maxHeartbeats 0 in
theorem s10_I4x0 : LevelN true s10_T 4 s10_D4x0 := levelStep_fast (nl := 24) (nx := s10_X3) (decH s10_P4 24 [0x9827aa2a3a2a1403,0x969594a493929190,0xca5a89ba7]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_D4x1 : List (List Nat) := decS s10_W 32 [0x3fc219540c969595,0x21dc79543c986954,0x2925195300d21853,0xc31b950292891950,0xc6259542c9809509,0x4b1ea50321e4d54f,0x79a0d53272a3a540,0x3271506189b95051,0x95154321ce0d5f4d,0x9a9575139da508b4,0x1793956517947513,0x43789a5060a51505,0x5065179529751395,0x29251f95033a7c7a,0xa513952921f9895,0x30a1d95032105d50,0]
set_option maxHeartbeats 0 in
theorem s10_I4x1 : LevelN true s10_T 4 s10_D4x1 := levelStep_fast (nl := 24) (nx := s10_X3) (decH s10_P4 22 [0x99faea1da99096a1,0xc9b9297939492a97,98130201]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_D4x2 : List (List Nat) := decS s10_W 32 [0x72a5139547559995,0x37cb995036959b95,0x2519a950f0d32154,0x1791a5028919a950,0xa51d9502b31b9535,0x56919543869d9502,0x519ac54623a09540,0xdaa25405e919540,0x1097954751f95409,0x5179562495999505,0x49519503495fa536,0x11bb950314cb9503,0xb217950317bb9503,0x6586954373a69538,0x8959b9503ab17954,0xeb280954751ca501,4]
set_option maxHeartbeats 0 in
theorem s10_I4x2 : LevelN true s10_T 4 s10_D4x2 := levelStep_fast (nl := 24) (nx := s10_X3) (decH s10_P4 19 [0x5917ae95b90c9e95,0x896a90f98af932]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_D4x3 : List (List Nat) := decS s10_W 32 [0x9503bc5153518795,0x95030ac915032faa,0x95032fada50316bb,0x9544a71ea50320a1,0x9509b22a150310bb,0x950322afa50316ab,0x9503219b95aa3627,0x95030a3b15031e9b,0x9535179995293786,0xc5070d0a51540751,0x9503869b954373a7,0x950318cb9535c917,0x9529628095049580,0xa503279195ba3217,0x6954378ea5428ea1,0x6217959540ba5]
set_option maxHeartbeats 0 in
theorem s10_I4x3 : LevelN true s10_T 4 s10_D4x3 := levelStep_fast (nl := 24) (nx := s10_X3) (decH s10_P4 29 [0x3a1a1a60ac906932,0xa8a16094a9199490,0x892b1b19800b37]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_D4x4 : List (List Nat) := decS s10_W 32 [0x21c15d503201d795,0xbc2152932160d543,0x3b1795030a10c536,0x9809502956959503,0xa25d5462cb995624,0xd215051795950316,0x19543c0d80954035,0x81b546289a540589,0x3b109546287b5462,0x9a39535179cc5049,0x3aea5402111d5471,0x80d5010989b95402,0x95323919a9500a51,0x9430a713953218a7,0x62537139b9532791,0xa154362e0d5445d3,3284256]
set_option maxHeartbeats 0 in
theorem s10_I4x4 : LevelN true s10_T 4 s10_D4x4 := levelStep_fast (nl := 24) (nx := s10_X3) (decH s10_P4 18 [0xad960a0ab948695a,0x9a29f905209a4]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_D4x5 : List (List Nat) := decS s10_W 25 [0x321f9b950299b215,0x5a31b9502932fa5,0x36279195022a1bb5,0x5c3219532179195,0x372a869505c31e95,0x4955999562109795,0x1d939a953718b950,0x9ac7a521d939da52,0xba9503e9197a5031,0x71502921bb53219f,0xa95432165d53255d,0x1c502b51da55a351,0x4321c1954aa32]
set_option maxHeartbeats 0 in
theorem s10_I4x5 : LevelN true s10_T 4 s10_D4x5 := levelStep_fast (nl := 24) (nx := s10_X3) (decH s10_P4 9 [0xe9473b39796ad91a]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_D4 : List (List Nat) := ((s10_D4x0 ++ (s10_D4x1 ++ s10_D4x2)) ++ (s10_D4x3 ++ (s10_D4x4 ++ s10_D4x5)))
theorem s10_I4 : LevelN true s10_T 4 s10_D4 := (LevelN_append (LevelN_append s10_I4x0 (LevelN_append s10_I4x1 s10_I4x2)) (LevelN_append s10_I4x3 (LevelN_append s10_I4x4 s10_I4x5)))
def s10_X4 := toC16 s10_D4
set_option maxHeartbeats 0 in
theorem s10_N4 : 185 = s10_D4.length := by decide +kernel
def s10_P5 : List (List Nat) := [[0,10,3,5,1,6,8,12,16,19,23,18,2,4,15,24],[28,33,25,7,14,35,11,9,34,146,39,36,50,102,104,17],[45,110,80,37,125,83,212,217,211,56,169,170,174,182,156,20],[46,251,32,191,223,204,152,222,134,241,96,55,190,205,93,94],[44,161,126,121,54,242,226,224,220,136,163,243,98,71,74,184],[145,148,246,215,70,151,240,81,143,244,141,13,196,90,137,206],[76,88,87,95,86,41,127,122,91,123,213,214,113,108,116,85],[142,30,195,144,239,79,164,72,150,101,124,139,107,252,155,131],[133,208,197,140,84,173,99,166,119,183,160,194,135,120,228,165],[219,129,153,29,176,187,59,92,130,157,231,247,210,175,177,171],[77,230,232,168,147,245,200,53,128,248,42,138,58,111,75,73],[185,106,103,105,234,82,114,221,109,154,132,162,192,167,149,254],[188,186,209,159,250,172,189,179,180,181,115,203,201,193,100,178],[202,233,225,236,158,218,235,253,227,216,237,238,117,78,89,229],[112,68,62,63,26,118,199,21,97,43,49,67,198,47,66,207],[249]]
def s10_D5x0 : List (List Nat) := decS s10_W 32 [0x32109b9640378696,0x9b2186032159b960,0x191d64032181d640,0xd9640321a1d64032,0x4021d939603b1d21,0x2809896403219fb6,0x21596405a2109640,0x8196403286a6405a,0x199645a321864032,0x964037696a645a32,0x40321c1d64033b16,0x321d1d643c328096,0x1f1d64032e1d1640,0x271640328ca64032,0x1e9640327fa6409b,0x216402b2c9164037,0x2d640327196402b6,4207120]
set_option maxHeartbeats 0 in
theorem s10_I5x0 : LevelN true s10_T 5 s10_D5x0 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 51 [0xfc15d2905d24b594,0xd269f910d00d25b,0xd6930d6b30d25d42,0x4940d6930d645940,0xdf9b9091535d059,0x5df90965d55d45d5,0x79160d67b37]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x1 : List (List Nat) := decS s10_W 32 [0x409b21540320b6a6,0x9b21696409b210b6,0x21ac6403c9169640,0x12d6403269196403,0xa196403219540321,0xb64032122d640328,0x405a351642109395,0x32fa540332d2c96,0x321fa64032c9fa64,0x142d6403c91e9640,0x2ec640373b164032,0x39640362196403eb,0x6403219ac64aa362,0x32c9196403250d19,0x50d164032e919640,0x52d640362fa64032,0xd64032162d640321,67314016]
set_option maxHeartbeats 0 in
theorem s10_I5x1 : LevelN true s10_T 5 s10_D5x1 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 39 [0x7950df985d050d49,0x71670dd9095a4af9,0xaa5d95d11918b009,0xd149c5db5d4147a6,0xd5d0916a90d80]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x2 : List (List Nat) := decS s10_W 32 [0x31690c64032172d6,0x10962932109f9640,0xa54021d96b64023b,0x540319a1b60323a7,0x64062695964021bb,0x2c9109602932809,0xc915960321097964,0x9596406219596402,0x960322a1d964021e,0x3282d1602932695,0x6259995406280964,0x1791a54271d93964,0x2d2164051091b632,0x2d60349511a64039,0x540323919640321a,0x4025599964056959,0x3751864028959996,0x4032cb9964]
set_option maxHeartbeats 0 in
theorem s10_I5x2 : LevelN true s10_T 5 s10_D5x2 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 95 [0x9b75da0d40e5d79,0x906d79290f5d299b,0x6dbb8a5ab464a491,0x9a4a19d0dc0db0d1,0xf0daa226d09e0d64,0xd76ab46900dcb36d,0x1d396dbe0d9a446,0xaa11d3993aa56d3,0x49eb011d21d266d1,0xa41d1cb804a831d0,0xcba06b40d180cfb9,0x861d51d11]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x3 : List (List Nat) := decS s10_W 32 [0xd320a1643751996,0x9181a64037ab1607,0x1b2d5432db186324,0x9515032498096032,0x289a604951395064,0x287b6403281b6403,0x913a6403db516403,0x1cb6403719a60324,0x7c60324916c64037,0x9640321c2d640321,0x640321d2d640751d,0x296218964034b169,0x3db1696403510b60,0x2f2d16403e2d1540,0x516a640351e96403,0x32160292b3216403,0x403586964003d]
set_option maxHeartbeats 0 in
theorem s10_I5x3 : LevelN true s10_T 5 s10_D5x3 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 86 [0x2c02e976dfb51d0,0x3cb0d0303571d86d,0xb1da1d91d81dca4c,0x1d0e1dd1dc1d6c5c,0xa3902d7c021d07cf,0x6b22d396b12d8dab,0x956d051deaba3902,0x32d0a9e9f0dd9798,0x140471d5052d42d5,0x9082d272d3962d20,0x88c5a0e9a]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x4 : List (List Nat) := decS s10_W 32 [0x6436286964378695,0x620919642710939,0x2113d6402109e964,0x18e9643628196403,0x71ca643fc6216432,0x32c96032493a5432,0xf9640aa32e9640aa,0x64021096b6462109,0x2495999646210939,0x2786a6432c918603,0x19996432c9199643,0x5b64321e99964362,0x6436219fb64321ca,0x43716939643621ca,0x3271f9640323a096,0x280939646280954,0xa32696032491dc64,1035]
set_option maxHeartbeats 0 in
theorem s10_I5x4 : LevelN true s10_T 5 s10_D5x4 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 84 [0x2dba593959493949,0xda59b2da2d5a0499,0x7909c2d60ea68c5a,0xd2d46d96d09c2d64,0xd10f900911930303,0xa5948a5a6adb0ce2,0xa4907609e0d696d9,0xdda040af2d1a0a0e,0x944cc2d8a6064612,0x631d79a6db]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x5 : List (List Nat) := decS s10_W 32 [0x3621f9643218af96,0x218bb640ba321964,0x6c0964023d321640,0x3964321f95b64032,0x292139896029251,0x29321d9640271bb6,0x10bbb64a3271da60,0x18c6402169bb6402,0xc64328091a64035,0x6402c91d96402109,0x640621d9606251a9,0x362391964a3272a1,0xc32160320a180d64,0x1b6029321ea60299,0xd640510989640351,0x6403517b64032133,0x29625164034b17c,0x34951096]
set_option maxHeartbeats 0 in
theorem s10_I5x5 : LevelN true s10_T 5 s10_D5x5 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 49 [0x3d399c7c1a69194,0xac6d39d329b19b6d,0x9923d13d1946190a,0x59d51249d29d6d19,0x79da9f6d5e6d69d2,0x433d8932d069036d,3101]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x6 : List (List Nat) := decS s10_W 32 [0x32143d64032c516,0x2b751640325fa64,0x5139a96403251964,0x89a9640328919602,0xa60321d9a9602139,0x6402580960321d9d,0x353d2164038b219,0x321a960321795964,0xd21502b321da602b,0x1596407510960300,0xa16062189a964075,0x164327809602b322,0x4321d99960ba3249,0x40371ea6436213a6,0x6249109643628096,0x4951860624915960,0xd621603495199603,16528]
set_option maxHeartbeats 0 in
theorem s10_I5x6 : LevelN true s10_T 5 s10_D5x6 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 92 [0xa1043d07d092041d,0xd23faac3963d53df,0xa001d73d17d20d73,0x7d16d27d2183c1c8,0xd26d3293d83de2d3,0xd366d89d386d8943,0xd3bcfb62d00b1cf2,0xc58aba0217d72da3,0xd900a190b3d37d11,0xdd0d4c50c3d92d39,0xce3d3c0ca93ddbd3,0x6c04d0cf3d0247d5,1405]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x7 : List (List Nat) := decS s10_W 32 [0x64032ec5432713a6,0x16475139540328ea,0x9640625196029375,0x4021891964062891,0x4a36219603494b15,0x1ea1a6034b63d154,0xc91644a371696402,0x9396406751603495,0x64040d2109640516,0x621899964034b109,0x209620d32189a964,0x9640eb2109640ba3,0xeb2159602921895,0xc211a640323a7c64,0x1096029251096409,0x1602925159644a62,0x38b24916403273d,56923414]
set_option maxHeartbeats 0 in
theorem s10_I5x7 : LevelN true s10_T 5 s10_D5x7 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 73 [0xd92d099d717114d0,0xd40ead9d2d0a9d24,0xa1d80d19c244d34,0xd79303067d54d303,0x9d07d814d49c3d24,0x7690c1d460d077db,0x87d74d0710d64d40,0xcb0a0b84d597df5d,0x94d53d8f3da7d1bc,0]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x8 : List (List Nat) := decS s10_W 32 [0xba25164321f930d6,0x72a169643211c540,0x8a89640326c69603,0x9964032091964021,0x32c91a964ba3259,0xaa6289640aa6256,0x2a16b6032c91da64,0x219a950371b95032,0xe9a96036219a9603,0x169603620a160321,0x9a603169b9502935,0x9640251ca6034951,0x65a321a9503216ba,0x322a16a60322a10b,0x16bda60322ac9160,0x71583d0321d96032,0x1a9603621b96030a,12859]
set_option maxHeartbeats 0 in
theorem s10_I5x8 : LevelN true s10_T 5 s10_D5x8 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 102 [0xdc9db3d131d1ab7d,0x7982da4db2d590d9,0x57d181d4a5d51b71,0x4d3b22b7a65d091b,0x6dc2922b72d29ccb,0xe9da3d23d25d7c7d,0x99c7d59909eb4eb7,0x6d22a22acb513d1b,0xc4d00d2ad7d3b5bf,0xb699969f1dd2d049,0xd5d4d3bb6d45d998,0xa9e5d9955d593ab4,0x2aec3273d1b59f9d,0x8d52df7d2e7d]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x9 : List (List Nat) := decS s10_W 32 [0x932718640323a696,0xb17a5032179a0d62,0x1696029aa3626034,0x2186402518a64065,0x9a9603218b962936,0x1196402519503518,0x919540651e964025,0x3964021ca8964028,0x32db193d6032179,0x6251863c29321096,0x6251996362491864,0x2713963624919964,0x2189603621796293,0x3d6029ba321640ba,0x293621396032179a,0x321bb60320a1396,0x169d9640321b3d64,1027]
set_option maxHeartbeats 0 in
theorem s10_I5x9 : LevelN true s10_T 5 s10_D5x9 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 85 [0xc92cc4b9b14d74d0,0x892989089318d0ad,0xab4ca18c70db9729,0x5d8bcc2ac4d23b2a,0x3d1b1d1ad60dfa1b,0xfa080d91d70d23d3,0x302d28d99a3d42d1,0x61d5c4c5c8cdab97,0xc9dc9c26cdb38d6c,0x2b932ad713d1d48d,0xa2d5493ec63d08d]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x10 : List (List Nat) := decS s10_W 32 [0x251f960293209596,0x510954021f989640,0x1879604951595049,0x496032179b0d6032,0x6032139b960aa362,0x29321f9540620959,0x8b25960292109396,0xca9646218896403,0x3216407513960321,0x160324918a60295a,0x602932ab164062ab,0x3bc2150322cc3d1,0x603249195030a515,0x4910939603249119,0x751a9603751da602,0xbd3d1603189b9503,0xd6403c0d1096032d,67314147]
set_option maxHeartbeats 0 in
theorem s10_I5x10 : LevelN true s10_T 5 s10_D5x10 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 109 [0xb0f4d84de4df2d75,0xb83c0b808e4dca0,0xc0c8b3d0bc080c0d,0x58d4ad3adc9383db,0xdc03d22b181d68d3,0x9415df4d84d1a6a0,0x8dac9c7c78d22d4b,0xa292cd3dcabb1698,0x1b2838d347d5ad33,0xd13da4de6d76d78d,0x3d198d48d7b17b63,0x892a0d91da8db1d5,0xb8d5b2ac3244d43d,0x3d52d10dfc88d2b,0x35d7aa29]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x11 : List (List Nat) := decS s10_W 32 [0x321ec640321f3d6,0x1e97a60362197a64,0x4d644a021ea6036,0x864032114d640321,0x4024d3eb2643eb21,0x6219a6032491ca6,0x6211b6406214c64,0x6217b640621cb64,0x11b39640219a3964,0xb396032491f96402,0x9a6408b251640217,0x60293214c6029321,0x349ab150293211b,0x93217b6029321cb6,0x1fb60334d216a602,0x954032144d602932,0x6362139a96321799,43196874]
set_option maxHeartbeats 0 in
theorem s10_I5x11 : LevelN true s10_T 5 s10_D5x11 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 62 [0x4dc8d090d0990d15,0x1d4164d4132dc3d7,0xd22d61d12d97ddaf,0xd39f3d1e4d1aeac8,0x27d2c02c005d5bd5,0x973a6ade9b8d0d3d,0x33a3c9319a919d91,0xb3a04de2dc93aa7d,758686]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x12 : List (List Nat) := decS s10_W 32 [0xc621096029328696,0x3518964065189643,0x9a96327139da6029,0x11c6362179532713,0x1a60293716964362,0x64328095b64321f9,0x2759996029210989,0x21a960293216b643,0x3a53272a139605a3,0xb6029323b164362,0x60293218a6029321,0x3625999640354d21,0x13959640364d2164,0x2c91632187950292,0x216a603517950293,0x3621643273a50293,0x621960293219505c,659]
set_option maxHeartbeats 0 in
theorem s10_I5x12 : LevelN true s10_T 5 s10_D5x12 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 110 [0x1d2ecfa0a54bc4d4,0x8dbb3ac20dec44d0,0x93dd0d98dd8da8d6,0xde8d54d3e1d94d99,0xcf4d4564d1a54b67,0x8d34ddc22bfb59af,0x6d85d7a300a54df,0x904e9a96a39b973b,0xbbd4d3c93c974e9a,0xd5d4de3dc9b0da6d,0xd83dc0d218d58d95,0x1d94d09d77d04de3,0xb4da9502d11de1dd,0x19d5c6dd6d04087d,0x7d7b42d33d2929d2,110]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x13 : List (List Nat) := decS s10_W 32 [0x9321e96029321196,0x218a60293218c602,0x186029321f9643c3,0xc63272a19963272a,0x60372a5160293210,0x5c32139603624919,0x31e97a5032197a50,0x6215960296210960,0x9a96034951cc6029,0x644aaa36265a3218,0x32809f964328691a,0x10d0964032174d64,0x5964032195964032,0x640326a59640322c,0x32194d64032184d,0x769596034b1a4d54,0x2189643218d96403,0x3493b15408b]
set_option maxHeartbeats 0 in
theorem s10_I5x13 : LevelN true s10_T 5 s10_D5x13 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 71 [0xcb2d59b7d7d7df7d,0x34df0da4d3297adc,0xc5d19d616a1dd8d5,0x21d287ab4029d091,0x1df8de8d398b009d,0x1d4a9e9d924d82d7,0x9298908979062d14,0xa2d01904a50d9298,0x28d7a07a0a0d119]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x14 : List (List Nat) := decS s10_W 1 [0x4321ca1a6]
set_option maxHeartbeats 0 in
theorem s10_I5x14 : LevelN true s10_T 5 s10_D5x14 := levelStep_fast (nl := 185) (nx := s10_X4) (decH s10_P5 0 []) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5 : List (List Nat) := (((s10_D5x0 ++ (s10_D5x1 ++ s10_D5x2)) ++ ((s10_D5x3 ++ s10_D5x4) ++ (s10_D5x5 ++ s10_D5x6))) ++ (((s10_D5x7 ++ s10_D5x8) ++ (s10_D5x9 ++ s10_D5x10)) ++ ((s10_D5x11 ++ s10_D5x12) ++ (s10_D5x13 ++ s10_D5x14))))
theorem s10_I5 : LevelN true s10_T 5 s10_D5 := (LevelN_append (LevelN_append (LevelN_append s10_I5x0 (LevelN_append s10_I5x1 s10_I5x2)) (LevelN_append (LevelN_append s10_I5x3 s10_I5x4) (LevelN_append s10_I5x5 s10_I5x6))) (LevelN_append (LevelN_append (LevelN_append s10_I5x7 s10_I5x8) (LevelN_append s10_I5x9 s10_I5x10)) (LevelN_append (LevelN_append s10_I5x11 s10_I5x12) (LevelN_append s10_I5x13 s10_I5x14))))
def s10_X5 := toC16 s10_D5
set_option maxHeartbeats 0 in
theorem s10_N5 : 449 = s10_D5.length := by decide +kernel
def s10_P6 : List (List Nat) := [[0,2,1,8,6,3,15,5,14,13,16,4,20,12,22,7],[27,26,18,29,32,11,9,30,31,40,46,38,33,17,47,52],[43,101,110,256,456,457,367,51,10,508,35,399,213,224,390,385],[452,48,449,175,180,106,212,331,467,348,102,247,189,472,36,432],[433,111,230,364,407,473,144,146,215,217,119,479,334,123,442,443],[437,42,140,65,34,23,58,83,84,70,359,178,109,94,222,197],[198,199,504,454,152,365,258,114,514,306,223,462,80,465,97,249],[308,121,107,142,363,477,192,506,421,231,160,147,218,251,332,19],[193,89,227,226,289,499,153,290,500,143,320,401,150,322,316,405],[380,459,309,235,245,92,172,261,393,415,214,394,255,74,163,312],[283,164,466,166,325,124,161,344,464,288,376,403,377,475,378,379],[321,200,297,169,158,314,113,279,280,298,417,183,272,291,162,292],[184,173,260,248,174,237,188,281,339,355,238,267,269,501,347,372],[207,220,431,518,453,296,502,287,87,389,329,81,392,350,216,351],[98,352,337,100,99,88,137,45,517,471,357,108,509,262,510,194],[481,138,338,353,507,273,232,266,368,268,371,413,497,484,340,127],[128,299,300,495,424,303,485,341,369,301,414,486,201,204,209,202],[148,205,219,498,487,342,210,370,425,244,488,391,225,236,439,463],[490,400,135,246,493,404,434,455,211,408,489,90,375,444,136,71],[409,383,72,78,168,445,145,284,275,60,176,438,165,181,435,446],[177,436,440,447,516,86,346,311,515,491,285,492,335,336,397,503],[362,429,154,469,458,182,155,229,327,382,139,361,82,85,24,406],[468,349,313,265,185,494,416,187,302,441,307,190,170,402,324,179],[208,326,156,319,253,63,426,305,254,286,470,328,480,294,482,250],[241,282,277,149,343,412,386,195,276,271,270,345,366,418,356,398],[333,28,228,240,395,478,451,381,460,373,315,317,483,310,496,358],[330,505,73,233,132,120,95,239,96,104,103,242,387,141,105,243],[112,323,450,410,115,118,117,116,274,448,125,126,79,221,129,130],[131,388,91,75,420,133,234,151,157,159,257,259,304,513,206,278],[93,76,264,186,419,374,263,171,196,134,41,461,293,25,167,252],[511,191,318,203,44,512,354,77,384,396,360,474,476,430,423,122],[295,422,411,69,427,428]]
def s10_D6x0 : List (List Nat) := decS s10_W 32 [0x32180b740321fb6,0x3271874032188a74,0x21ca6403251cc740,0x6218740328696403,0x2189740351896403,0x89640371696405a3,0x6403218fb7402109,0x4032710b7403216b,0x327c9174032716a7,0x323b164036271740,0x1690b7403210b640,0x7403216931d74032,0x403218a640362169,0x32141d6402139596,0x32c91640322c1640,0x2716b7403216a640,0x18a74032110d6403,263010]
set_option maxHeartbeats 0 in
theorem s10_I6x0 : LevelN true s10_T 6 s10_D6x0 := levelStep_fast (nl := 449) (nx := s10_X5) (decH s10_P6 374 [0x2989b04980803080,0x2f0d862a5e95ee0d,0x1601de0d27967963,0x51921d09611d166a,0x83808b5e31d48d0,0x88d78d68d58d841d,0x9179b8da8d51d98d,0x27929129c8dab47,0x81d471d01d7961d4,0x3b1df0d203a1d91d,0xa5e1d05d1d03c1d1,0x901e1ddacaba0a,0x129e8dbb616c9d8d,0xb71d01df1df8d629,0x12d02d619dc909dc,0x3929ddb59aa2922d,0x42d593932d39deb0,0xc5e4a0824941d339,0x60cfb0db69d90090,0x249d1c629e5ed5e2,0x69d59df8d61c5656,0xd89d2c79d52d0f5e,0xa62db9d009a9d699,0x4a31d072d52d0937,0xd90e9d009d9d0c9d,0xad0ad0f9de9d82d0,0x6e16e006e8a261c1,0x4c793c62946e36e2,0x67962966e56e20a6,0xc6c92d298a5c29ea,0x3b2dcb81da2d2ad7,0x389c276ec98a9a8c,0x80108080ccbcebac,0x27928c2d0498030,0x3ad6279269d9286e,0x696a6e1696e0d2d1,0x6e4a8a10a10a4ad6,0xdc09cbe6ed6ec6eb,0x90892c10d00dfcec,0x1c30d20d00969d96,0x6907e6f6e0e2d0a6,0xad0a6ade0d5ad60a,0xad9ad8ad082d0967,0x2d9269202f2d792a,0x303d40d2792bad79,140]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6x1 : List (List Nat) := decS s10_W 32 [0x6403621964032195,0x4036211974032119,0x321e9640362c917,0x36216403621e974,0x321f96403218c64,0x3210c64032183974,0x1ca3974032139640,0x1597406210964032,0x740621596451d032,0x932109643c032109,0x7139702932159602,0x39703211a7a64032,0x321091a74032169,0xd321640321591a74,0xb164036213974061,0x960324910964032a,0x321699a70324915,0x40321694c74]
set_option maxHeartbeats 0 in
theorem s10_I6x1 : LevelN true s10_T 6 s10_D6x1 := levelStep_fast (nl := 449) (nx := s10_X5) (decH s10_P6 427 [0xcad0b34927efa17e,0xead1a31adad4937e,0x49a9d1bd0bdfafad,0x40d1a3bd32bd1afa,0xbd34bd1a31a13d49,0xd33d47e23d4931a5,0xabd9bd8bd7bdfa6b,0x1a31a13d43d49bbd,0x8cebddbd43d49cbd,0x2ad3034957e092d3,0xbd349f0d0b53d3fa,0x8c30322cd1cd0cdf,0xd67e33d4cd23d3cd,0xd010d0962d06bd5c,0x910910d77e63d92,0x7cd6cd6963d69090,0x3d52d0973d9cd8cd,0xcd091ccdbcd0acd6,0xd30fcdecd10d7bdd,0xe029101301099a40,0xd290dd1b29792987,0xc80897e083d81b1d,0xd4dd3dd39d2dd839,0xd38dd7dd6dd03d5d,0x90a7e4a0893d241,0xdbddadd09dd69d90,0x851d081080108cd,0xdd1edd31ddd6c32b,0x6cddca3db1d3cd3f,0x3049303c3d83bb3d,0xd202020ed7c2b32a,0x7cdecd3d4923d3a2,0xd81ed49f3d303e3d,0x3ed8edd59b7e4b2e,0xf944ed550d45b8f9,0x48dd7dd5ed13edcc,0x6edf942d14d04d5b,0x7ed560d5b424dc3d,0x5b434d8ed499b2a4,0x9ed2a54d44d4942a,0xed082d0904c2df3d,0xe984d74d164d85aa,0x999e999e989e9599,0x29099099e9993998,0x94d070dc9d29031d,0xd6dd2f9a4d32812d,0x101084902a3493b4,0x4d0197b6b113d818,0xedced19bed01901c,0xdbc459f90197ed00,0xf9d4d404f945dd80,0x5db3df4de4d59ded,0x80dced0c902a0400,0xd0fed2a015d40eed,0x195919290fde3d25,14633]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6x2 : List (List Nat) := decS s10_W 32 [0x403214c6403219a6,0x40321cb6403211b6,0x32189997403217b6,0x34b154032519a740,0x3271996432718640,0xaa3626403625174,0x217b897403516964,0x62186432185b6403,0x3210974362199643,0x11a64327139644a0,0xb640320959603249,0x640ba32164321395,0x436213964a03217a,0x5a3216402109396,0x1897420d03218974,0x4b16403751640362,0x403251874032]
set_option maxHeartbeats 0 in
theorem s10_I6x2 : LevelN true s10_T 6 s10_D6x2 := levelStep_fast (nl := 449) (nx := s10_X5) (decH s10_P6 469 [0x19c7e18a295990d0,0xd70d6c59bb19ab0,0xc0390d7e10390195,0xd59395990d3960d7,0x5d391fd039e7e183,0x90394ed2fdddd593,0xd3fd190190f7e101,0x39590196fd5fd04f,0xfd039593908e145d,0xfd9fd8fd59d1d397,0xd7539bfd018e739a,0x2935d3965d55dcf,0xa13a0efd3a28edfd,0xa71048e3a38e7103,0x959d602796796103,0xeffdfc1675d71d7,0x1291291617985d60,0xe10e00d195d6160,0x109ead190aa5d62,0x295cd0b5dba0973d,0xd250e340e30edcd,0xc5d260e38c5d9a34,0xc2902919019070e3,0x61dd5d0190190dd3,0x4db2d199ddcb2919,0xe2792059d1d0e5d9,0x792f5d7902792480,0x6d4cd381d2023031,0xd26d16d8cdfca3d0,0x33d31058e1313136,0xd56d9cd00dd3d46d,0xd59efd4b83166d65,0xd12d0578d08f9876,0x96db0ea0e90e0186,0x978976968e7c0e47,0x89b6dd0e789a6d70,0x42b0494c6d040707,0xd6d88d010101015b,0xe499adadc6d3e0e,0x93eed78e0c4d01ef,0xb999b90b98ed3034,0x521e0b911e0b950,0x43dc5d151d099099,0x33bd9ddb802103b,0x6d86d893d22fd70d,0x45d31e29d24d05dd,0x9109e1dcfd41e88e,0xe51e61e6951e6900,0x9591e09009081e71,0xfdbb0ba0bd0fd893,0xd85df6de6d6ad3c4,0xeb1ea1e010c901a5,0x6d64d072dd1e8bc1,0xe1e3a27d17d07d9,0x7010d93a0690103a,0xc208a1021e3a0f1e,0xfc37d61d19abac03,0x1916d47d85d2]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6x3 : List (List Nat) := decS s10_W 32 [0x3218897403251997,0x2db1640325c91740,0x249164038b216403,0x6403210930d74a03,0x6402515964025109,0x409c321640218959,0x6406251640321ea6,0x4032511a744a3621,0x34951540321891a7,0x4a32716029325160,0x2b32717406218964,0x621a9603272a1640,0x21098970320a1503,0x71da6402b3216403,0x21b9503271a96032,0x218964071d321603,0x40323a50293]
set_option maxHeartbeats 0 in
theorem s10_I6x3 : LevelN true s10_T 6 s10_D6x3 := levelStep_fast (nl := 449) (nx := s10_X5) (decH s10_P6 491 [0x1951902e4add2d07,0x67da5d700d57d3fd,0x41e7fd45d201956d,0x98e193926d32d0eb,0x8e4a77d12e073d89,0xe18909132e8922ea,0x8921d69c8ed969b8,0x142e9acad3101891,0x2ebfd02ed8ec9d2d,0x747472e762e13135,0x70c9f1e0e8e76970,0x19082e49f9a4d370,0x192ddac92e591959,0x9adddc59aa37d190,0x9014df4d1959e6d1,0x57d19d5d019f0e01,0x4d25d190f6d19ec0,0x1e03901e03903904,0xd3954d055d390393,0xd01f8ea2e0a0d0a0,0x95929b2ea0d069a0,0xd0c2e2909e129592,0xf2ee2ed2ee8d29c8,0xeac09b2d5fd6cc2e,0x6d16dfad8bdfbd30,0x2decd09010091ba5,0xa7d97d00987d19e7,0x713e03e76dcbd60e,0x1921d090123e029e,0x19dfd053909b6d05,0x7d1925d0f4de4d8b,0xb48d012e508b67d4,0x7db6d087db5d33e8,0x14d5e5d6fd1950db,0xbca5bdd120dca44d,0x2d19c7d97d07d58,0xe63e0890253e43e0,0xe8909ba8fd7c0573,0xbd9bd0cd40eeb139,0xe7dd7d00965d26d1,0x91a1e93e83e8979d,0x519d69d649d56508,0x9d7a9f7d5620e00e,0x57c1e5a3e9ad83e8,0xdebd31b3e3a0e63e,0x7da7dccd49e30d5b,0x6969e59e747b7b1e,0x9d3e7b3e08dc3ea9,0x10b0d079eb0daa02,0xd069010c9b0db9d0,0xa9656f3ee3e0d9b0,0xad93e99d9965608d,0x73ea999d1ea904ea,0xd161608da9656b0e,0x117da914e0cf3e30,0x6ed24e55c584d1a9,0x44e55c9934e9ed5c,0x1202064e9954ef7d,0x69204a20c989e020,0xfb5caafd60d20d90,0x44e5ca54d42d61e1,0x4b2099e3918dd7d,0x72e753e107b971b9,0x10b9713e1011eb9]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6x4 : List (List Nat) := decS s10_W 32 [0x3621097403259996,0x21dc640362159740,0x3989640251396403,0x179540321d964021,0x1597403271097032,0x96032139a9640327,0xa6403eb21603251a,0x74040d3216036217,0x3249139640325109,0x2491860321397a60,0x99a703249199603,0x740321091b740321,0x293218640ba32159,0x932716403271d970,0x216974321391a602,0x740321691a744a03,0x21093974032109f9,0x29321696403]
set_option maxHeartbeats 0 in
theorem s10_I6x4 : LevelN true s10_T 6 s10_D6x4 := levelStep_fast (nl := 449) (nx := s10_X5) (decH s10_P6 443 [0xe49442e3ad9a0b49,0xd415d95d55d57d74,0xd13134494d3d4946,0x3b76d06d2b53d303,0x84e2046d2b0b4a02,0xe994e84ee9232a9e,0x194d070d0958d02,0xc7d0b7db9e96d64d,0x968d019fd00928d,0xc9ec0de2d38d18d0,0xdd9e69890092c89,0xc0d8909d69e9ed9c,0xdaed062d8910effd,0x971b7f9e14ea4ec0,0x1bdeda951ae70aea,0x91bd4e7c4eb4efed,0x5ed0e7f4ee4e33ea,0xc9bb83de2d2ae8a0,0x6d4f9dbdc75d3dd1,0xbedc9c4d3ae086de,0x2a0ec95df1d5ad40,0xad50c81d3e80f6d4,0xb184d38d28d87b11,0x9da19519c3ea9197,0xd17ddaa9cdd730da,0x5ae4ae4af2d28da7,0x180e25e15e7ae6ae,0x10169d9690109109,0xd093bdbbd35e3093,0xae45e099099acdfc,0xd0295910d9071028,0xa098d40e4daa5935,0x5a005d09f9d00905,0xe80807b7d005e5a0,0xc796a80d99083055,0x480d4d4d79494e0b,0x36d7947dc4eb4e6a,0x70a7699ae747a6d,0x7dd4e74715d4752e,0x90d590290766d0a6,0xc6d92e5990d05929,0xcc254c2074e0b302,0x2426a04da1d26a9b,0x426ac1d211d34e6a,0xea3e8ad2c5650510,0x2d7ad64c90eb1e04,0x4efbe3e20d111d52,0x74d151f7d07d565a,0xaaea8d010123e015,0xe02d65e2927dd2e0,0x5e77d291b9eab9e1,0x1de2ea2eeae922e7,0xdd85e82e9c801e99,0xe50d4d0d3b025edf,0x1dd14ceaf2e60db2,0xde5da1d34d4d0d4,0x4d0d22d24eead]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6x5 : List (List Nat) := decS s10_W 13 [0x60293621605c3215,0x3624916032189a9,0x29321396403213a6,0x1098a74032695960,0x8096403216c64032,0xb740321095b74032,0x432181a640321595]
set_option maxHeartbeats 0 in
theorem s10_I6x5 : LevelN true s10_T 6 s10_D6x5 := levelStep_fast (nl := 449) (nx := s10_X5) (decH s10_P6 206 [0xecc4555e9935e545,0x3dc3d4bddbd2cd70,0xd97dbcd520d1c1df,0x17a16b7a154e7ad7,0xda39539a93917a6b,0x1e71ed8d191e0ca9,0x4bc38de7da9da398,0xdb3d2bdabd1cd50e,0x4e7a097a66d36de3,0x70787db5d09f4ee,0xb2065eb920b9227d,0x3eb962e243eb9204,0x5a10ad5fbb8d9b20,0x18dc7d8c2d24d16b,0x5a16b5a174d64e5a,0x4902904e0e0c901,0x234d40a2d4f1dd5d,0x232c977d9c1ed53d,0xb2e9c0e2a4d75ee9,0x85e12ed41fdab014,0xf5d75d32d37d4202,0xdb4da3db1d06dd4d,0xbad4f2dbae204d93,0xdf5d4dd2f915e45e,0x2a425e0490caed6,0x91d02e92332e2049,0xe9a6db4d2]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6 : List (List Nat) := ((s10_D6x0 ++ (s10_D6x1 ++ s10_D6x2)) ++ (s10_D6x3 ++ (s10_D6x4 ++ s10_D6x5)))
theorem s10_I6 : LevelN true s10_T 6 s10_D6 := (LevelN_append (LevelN_append s10_I6x0 (LevelN_append s10_I6x1 s10_I6x2)) (LevelN_append s10_I6x3 (LevelN_append s10_I6x4 s10_I6x5)))
def s10_X6 := toC16 s10_D6
set_option maxHeartbeats 0 in
theorem s10_N6 : 173 = s10_D6.length := by decide +kernel
def s10_P7 : List (List Nat) := [[2,6,0,11,3,7,14,8,32,16,30,15,20,48,47,36],[43,5,128,158,9,78,13,26,154,89,27,93,70,83,97,135],[134,76,239,165,167,73,142,148,216,77,149,242,112,221,40,198],[166,139,143,217,150,109,124,228,159,94,202,203,122,152,155,214],[215,224,235,208,80,206,207,163,87,184,223,193,240,241,190,81],[175,162,185,181,196,232,4,236,146,92,225,226,229,17,199,116],[200,118,144,178,233,211,114,179,231,188,213,173,174,182,180,183],[209,130,131,171,153,29,157,123,125,126,22,151,120,121,71,1],[95,72,195,82,201,96,127,170,115,75,88,84,85,98,86,186],[191,99,222,204,187,192,100,212,210,147,138,161,79,160,132,176],[133,177,90,91,110,101,145,105,104,103,102,106,108,107,140,137],[168,74,113,205,189,230,238,169,218,219,136,237,119,172,227,111],[129,117,220,156,234,197,164,141,194]]
def s10_D7 : List (List Nat) := decS s10_W 17 [0x6403219964032186,0xb640327164032139,0x9640321896403215,0x5164036216403216,0x21a9503249154032,0x3211a603217a503,0x321596403210964,0x29321544a032164]
set_option maxHeartbeats 0 in
theorem s10_I7 : LevelN true s10_T 7 s10_D7 := levelStep_fast (nl := 173) (nx := s10_X6) (decH s10_P7 579 [0xd73d63d1a0a53d01,0x1b3d3aa3d93d2a83,0xdacaba1aaa109a8a,0xb2b01b0bfa11aea0,0xd3dc3d05b0104b13,0x5b7b106b15101e3d,0xa2101bb0ab19b08b,0xd23234a204df3d63,0xb596592cba999014,0x603b60c2fbeb626d,0xc5925c04c3c2c1c2,0x26598c0a99927c66,0xd290a24d0ac69c59,0xcadc29ccbc344d34,0x4d5a54d03299b0da,0x3a4d94d4a84d74d6,0xec34b9c4d295b4d4,0x42944c3c00d0fc30,0xd4d0690420d2910d,0x3540b969f4de4d03,0x30369ea040d6930d,0x5d396a2046945c0,0xd02025d4a2c9315d,0xd50d34394245d35,0xc938bba3970d2396,0x23942ca0d290d80d,0x7a55d14c0d39b0d4,0x5d85d6a75d65dd0d,0x131b5dd0da5d00a9,0xd01d1bcf0d38ae0d,0xd9701d31ddb21d11,0xde5d41dd5d2ac5d7,0xd61d51d716d06df5,0x26d7bb01b0b81d71,0xa1d91d46d36dd95a,0xb1d79d90fc90d80d,0x79d1da9990d9c1d7,0x79779a999e1d0797,0x2097a56d002d7f1d,0x922d12df0d30966d,0x6dc937baa0932d20,0x94996d286d025a7,0x91d342d49ecc9349,0xd4909491c52d2a1d,0xd182d354972d0962,0x1d42d3a6d5abfa92,0xd15b6d16cb2da2db,0xdc2d020dc0dc2d72,0xdc1d3c6d131ac002,0xe9d6d01907ce2dd2,0x921d50b919cbe6d0,0x192b003df2d19e91,0x19b2d890a0de952d,0x108919898c0e9e2d,0x17d07d13d7af6df9,0x57d47d037d2a27d1,0x3d22d12d9af9167d,0x82d130dcc60d50d1,0xfbebf2d23d61d51d,0x177d23236a2f933d,0x1a7d97d02087d3a2,0xdc70d32d26bf9e0d,0x3d281d71d92d140d,0x23d82811d43d10c0,0x2841d08c7db7d082,0xd89303e7dd7d00d0,0x89d1de1d02d2d8a2,0xd14131d0b9805028,0xd462d1014b543d33,0xf1d540410df7d5b0,88512]) s10_cfg s10_I6 s10_N6 rfl (by decide +kernel)
def s10_X7 := toC16 s10_D7
set_option maxHeartbeats 0 in
theorem s10_N7 : 17 = s10_D7.length := by decide +kernel
def s10_P8 : List (List Nat) := [[7,9,17,11,76,83,84,70,71,78,75,73,74,79,81,77],[85,82,72,86,80]]
def s10_D8 : List (List Nat) := decS s10_W 1 [4207125]
set_option maxHeartbeats 0 in
theorem s10_I8 : LevelN true s10_T 8 s10_D8 := levelStep_fast (nl := 17) (nx := s10_X7) (decH s10_P8 31 [0x1930901087652324,0x9796905914903929,0xb91a901998]) s10_cfg s10_I7 s10_N7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 9 := lowSearch s10_B s10_I8 (by decide +kernel)
def s11_T : Nat := 0x1a1a1a1a1a1a1a1a
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16]
def s11_QM : List Nat := [1,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xeaeaeaeaeaeaeaea,0xb0b0b0b0b0b0b0b0]]
def s11_P1 : List (List Nat) := []
def s11_D1 : List (List Nat) := decS s11_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s11_I1 : LevelN true s11_T 1 s11_D1 := levelStep_fast (nl := 0) (nx := []) (decH s11_P1 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_X1 := toC16 s11_D1
set_option maxHeartbeats 0 in
theorem s11_N1 : 2 = s11_D1.length := by decide +kernel
def s11_P2 : List (List Nat) := [[0,1]]
def s11_D2 : List (List Nat) := decS s11_W 4 [0x1063150310431303]
set_option maxHeartbeats 0 in
theorem s11_I2 : LevelN true s11_T 2 s11_D2 := levelStep_fast (nl := 2) (nx := s11_X1) (decH s11_P2 2 [16]) s11_cfg s11_I1 s11_N1 rfl (by decide +kernel)
def s11_X2 := toC16 s11_D2
set_option maxHeartbeats 0 in
theorem s11_N2 : 4 = s11_D2.length := by decide +kernel
def s11_P3 : List (List Nat) := [[2,3,0,1]]
def s11_D3 : List (List Nat) := decS s11_W 1 [4611]
set_option maxHeartbeats 0 in
theorem s11_I3 : LevelN true s11_T 3 s11_D3 := levelStep_fast (nl := 4) (nx := s11_X2) (decH s11_P3 4 [12816]) s11_cfg s11_I2 s11_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_I3 (by decide +kernel)
def s12_T : Nat := 0x1ea01ea01ea01ea
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s12_y0 : SliceProp true s12_R s12_T (0x5555555555555555,5,[1,2,3],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y1 : SliceProp true s12_R s12_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y2 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_y0,s12_y1,s12_y2,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(1,[(3,1,2)]),(0,[(1,1,2),(2,3,0)]),(0,[(1,0,2),(2,3,1)]),(2,[(3,1,2)]),(0,[]),(0,[(1,0,1)]),(1,[(0,1,2),(1,3,0)]),(1,[(0,1,2)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,256]
def s12_QM : List Nat := [1,4,16,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 14 14 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfff0fff0fff0fff0,0xffccffccffccffcc,0xfcfcfcfcfcfcfcfc,0xf0c0f0c0f0c0f0c,0x3330333033303330,0x3300330033003300,0xf000f000f000f00,0xf0c0f0c0f0c0f0c0,0xfc00fc00fc00fc,0xfffcfffcfffcfffc,0xf3f0f3f0f3f0f3f0,0xccc0ccc0ccc0ccc0],[0x300030003000300,0xcfcccfcccfcccfcc,0xfc00fc00fc00fc00,0xfaeafaeafaeafaea,0xfeaafeaafeaafeaa,0xeeeaeeeaeeeaeeea]]
def s12_P3 : List (List Nat) := [[5,8,2]]
def s12_D3 : List (List Nat) := decS s12_W 3 [0x3c940b932450a924,64]
set_option maxHeartbeats 0 in
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P3 3 [528]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_X3 := toC16 s12_D3
set_option maxHeartbeats 0 in
theorem s12_N3 : 3 = s12_D3.length := by decide +kernel
def s12_P4 : List (List Nat) := [[4,3,0,5,2,9,14,1,16,15,6]]
def s12_D4 : List (List Nat) := decS s12_W 18 [0x1503213955029215,0x3218550217549032,0x6315406215031840,0x1505932150217450,0x2179540318540369,0x5032175038921503,0x954021195099321,20529]
set_option maxHeartbeats 0 in
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep_fast (nl := 3) (nx := s12_X3) (decH s12_P4 20 [0x9094810271201036,3428945]) s12_cfg s12_I3 s12_N3 rfl (by decide +kernel)
def s12_X4 := toC16 s12_D4
set_option maxHeartbeats 0 in
theorem s12_N4 : 18 = s12_D4.length := by decide +kernel
def s12_P5 : List (List Nat) := [[0,1,30,31,16,26,20,21,11,5,13,2,12,24,18,25],[19,7,29,15,10,14,28,17,22,23,27]]
def s12_D5 : List (List Nat) := decS s12_W 5 [0x3215063215403215,0x321195032109550]
set_option maxHeartbeats 0 in
theorem s12_I5 : LevelN true s12_T 5 s12_D5 := levelStep_fast (nl := 18) (nx := s12_X4) (decH s12_P5 59 [0x2079695944910639,0x5a94990617010892,0xf9e9d94c903317b9,0x310918150a091381,0x20290190251a2919]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
def s12_X5 := toC16 s12_D5
set_option maxHeartbeats 0 in
theorem s12_N5 : 5 = s12_D5.length := by decide +kernel
def s12_P6 : List (List Nat) := [[1,0,6,15,16,17,14,18]]
def s12_D6 : List (List Nat) := decS s12_W 1 [12820]
set_option maxHeartbeats 0 in
theorem s12_I6 : LevelN true s12_T 6 s12_D6 := levelStep_fast (nl := 5) (nx := s12_X5) (decH s12_P6 10 [0x7615401302]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_I6 (by decide +kernel)
def s13_T : Nat := 0x2828282828282828
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32]
def s13_QM : List Nat := [1,2,4,16,64,128]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 4095 s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0x8888888888888888,0x2222222222222222]]
def s13_P1 : List (List Nat) := []
def s13_D1 : List (List Nat) := decS s13_W 2 [6562642]
set_option maxHeartbeats 0 in
theorem s13_I1 : LevelN true s13_T 1 s13_D1 := levelStep_fast (nl := 0) (nx := []) (decH s13_P1 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_X1 := toC16 s13_D1
set_option maxHeartbeats 0 in
theorem s13_N1 : 2 = s13_D1.length := by decide +kernel
def s13_P2 : List (List Nat) := [[1,0]]
def s13_D2 : List (List Nat) := decS s13_W 4 [0x2063205310431033]
set_option maxHeartbeats 0 in
theorem s13_I2 : LevelN true s13_T 2 s13_D2 := levelStep_fast (nl := 2) (nx := s13_X1) (decH s13_P2 3 [1]) s13_cfg s13_I1 s13_N1 rfl (by decide +kernel)
def s13_X2 := toC16 s13_D2
set_option maxHeartbeats 0 in
theorem s13_N2 : 4 = s13_D2.length := by decide +kernel
def s13_P3 : List (List Nat) := [[2,3,0,1]]
def s13_D3 : List (List Nat) := decS s13_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s13_I3 : LevelN true s13_T 3 s13_D3 := levelStep_fast (nl := 4) (nx := s13_X2) (decH s13_P3 4 [12816]) s13_cfg s13_I2 s13_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_I3 (by decide +kernel)
def s14_T : Nat := 0x2c802c802c802c8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y1 : SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,s14_y1,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,512]
def s14_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0x3300330033003300,0xcc00cc00cc00cc,0xffccffccffccffcc,0xcc00cc00cc00cc00,0x22aa22aa22aa22aa,0xfcf0fcf0fcf0fcf0,0xf0c0f0c0f0c0f0c,0xaa88aa88aa88aa88]]
def s14_P3 : List (List Nat) := []
def s14_D3 : List (List Nat) := decS s14_W 5 [0x1090243245413084,0x130294102194]
set_option maxHeartbeats 0 in
theorem s14_I3 : LevelN true s14_T 3 s14_D3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_X3 := toC16 s14_D3
set_option maxHeartbeats 0 in
theorem s14_N3 : 5 = s14_D3.length := by decide +kernel
def s14_P4 : List (List Nat) := [[0,1,3,6,5,2,4]]
def s14_D4 : List (List Nat) := decS s14_W 4 [0x725130245613025,0x13025513]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 5) (nx := s14_X3) (decH s14_P4 10 [0x2165024103]) s14_cfg s14_I3 s14_N3 rfl (by decide +kernel)
def s14_X4 := toC16 s14_D4
set_option maxHeartbeats 0 in
theorem s14_N4 : 4 = s14_D4.length := by decide +kernel
def s14_P5 : List (List Nat) := [[0,1,4,2,5,3]]
def s14_D5 : List (List Nat) := decS s14_W 1 [77860]
set_option maxHeartbeats 0 in
theorem s14_I5 : LevelN true s14_T 5 s14_D5 := levelStep_fast (nl := 4) (nx := s14_X4) (decH s14_P5 8 [0x54321010]) s14_cfg s14_I4 s14_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_I5 (by decide +kernel)
def s15_T : Nat := 0xe800e800e800e8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s15_y0 : SliceProp true s15_R s15_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_y0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,6,7],[0,1,2,4,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,64,128]
def s15_QM : List Nat := [1,2,4,16,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P4 : List (List Nat) := [[0]]
def s15_D4 : List (List Nat) := decS s15_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s15_I4 : LevelN true s15_T 4 s15_D4 := levelStep_fast (nl := 0) (nx := []) (decH s15_P4 1 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_I4 (by decide +kernel)
def s16_T : Nat := 0xe8a8e8a8e8a8e8a8
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s16_y0 : SliceProp true s16_R s16_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_y0,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s16_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P4 : List (List Nat) := [[0]]
def s16_D4 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_I4 : LevelN true s16_T 4 s16_D4 := levelStep_fast (nl := 0) (nx := []) (decH s16_P4 1 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_I4 (by decide +kernel)
def s17_T : Nat := 0x288028802880288
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s17_B s11_B s11_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,128,512]
def s17_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 8191 3 13 8192 67117057 0x7fffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P4 : List (List Nat) := [[0]]
def s17_D4 : List (List Nat) := decS s17_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s17_I4 : LevelN true s17_T 4 s17_D4 := levelStep_fast (nl := 0) (nx := []) (decH s17_P4 1 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_I4 (by decide +kernel)
def s18_T : Nat := 0x2e8c80002e8c8
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,1,17)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0x3333333333333333,6,[0,2,3,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xffff0000ffff,5,[1,0,2,3],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xf000f000f000f,4,[0,1,4],false),(0xff000000ff00,4,[0,1,2],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s18_y0 : SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false) := mkSlice (w := 1) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y1 : SliceProp true s18_R s18_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y2 : SliceProp true s18_R s18_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y3 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y4 : SliceProp true s18_R s18_T (0xffff0000ffff,5,[1,0,2,3],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y5 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y6 : SliceProp true s18_R s18_T (0xf000f000f000f,4,[0,1,4],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y7 : SliceProp true s18_R s18_T (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y8 : SliceProp true s18_R s18_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkSlice (w := 1) s18_B s11_B s11_L (by decide +kernel)
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_y0,s18_y1,s18_y2,s18_y3,s18_y4,s18_y5,s18_y6,s18_y7,s18_y8,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(7,[]),(4,[]),(3,[]),(1,[]),(5,[]),(2,[]),(1,[(1,1,3)]),(8,[]),(0,[]),(1,[(2,1,3)]),(2,[(1,1,3)]),(1,[(1,1,3),(2,4,2)]),(2,[(1,1,3),(2,4,2)]),(1,[(1,1,3),(0,4,2)]),(1,[(3,1,3)]),(0,[(1,1,3)]),(0,[(1,1,3),(2,4,2)]),(0,[(1,0,3),(2,4,1)]),(0,[(1,0,2),(1,0,3)]),(1,[(3,1,2)]),(0,[(1,0,1)]),(0,[(1,0,1),(1,0,3)]),(1,[(1,1,3),(0,4,0)]),(0,[(1,0,2),(3,1,4)]),(0,[(1,1,3),(1,0,1)]),(0,[(1,0,2)]),(0,[(1,1,3),(0,4,2)]),(1,[(3,2,3)]),(1,[(3,1,3),(2,1,3)]),(3,[(1,1,3)]),(0,[(1,1,2)]),(0,[(1,1,3),(2,4,0)]),(0,[(3,2,3),(1,4,1)]),(0,[(1,1,3),(2,4,2),(1,0,5)]),(0,[(3,0,3),(1,4,1)]),(0,[(3,1,3)]),(0,[(3,1,3),(1,4,0)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(0,[(1,2,3),(2,4,0)]),(2,[(3,1,3)]),(0,[(1,2,3),(2,4,1)]),(1,[(1,2,3),(2,4,1)]),(0,[(3,2,3)]),(0,[(3,2,3),(1,4,0)]),(0,[(1,0,1),(1,4,3)]),(0,[(1,0,2),(0,1,4)]),(0,[(2,1,3),(1,0,1)]),(1,[(0,1,3)]),(0,[(1,0,1),(1,4,3),(0,2,5)]),(0,[(1,0,1),(1,4,3),(3,2,5)]),(4,[(2,2,3)]),(0,[(1,0,1),(2,4,3)]),(0,[(3,0,1)]),(0,[(3,0,1),(1,4,3)]),(0,[(1,1,3),(3,0,1)]),(3,[(1,2,3)]),(0,[(3,0,3)]),(1,[(0,1,2)]),(0,[(1,0,2),(1,1,3)]),(0,[(1,0,2),(1,1,3),(0,4,5)]),(0,[(1,0,2),(2,1,3)]),(0,[(3,0,2)]),(0,[(1,1,3),(3,0,2)]),(0,[(3,0,2),(1,1,3),(3,4,5)]),(0,[(3,0,2),(3,1,3)]),(0,[(1,0,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,6,7,11,13,14,15,17],[0,1,2,4,5,8,9,10,12,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,64,128,2048,8192,16384,32768,131072]
def s18_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 68 68 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xfcfcfcfcfcfcfcfc,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xaaaaa8a8aaaaa8a8,0xfffffcfcfffffcfc,0xffccffccffccffcc,0xfcfc0000fcfc,0x3333303033333030,0xff00f000ff00f0,0xf0f0c0c0f0f0c0c,0xf0f0c0c0f0f0c0c0],[0xf0f00000f0f0,0xfcfc0000fcfc0000,0xff00f000ff00f000,0xf0f00000f0f0000,0xff00fc00ff00fc,0x3300330033003300,0xff000000ff0000,0xffffff00ffffff00,0x3030303030303030,0x303000003030,0xccffccfcccffccfc,0xccccfcfcccccfcfc,0xcfcfcccccfcfcccc,0xf0c0f0c0f0c0f0c,0xf0fff0f0f0fff0f0,0xf3f3f0f0f3f3f0f0],[0x303000003030000,0xfcfcccccfcfccccc,0xccffccccccffcccc,0xffff3030ffff3030,0xccffc0f0ccffc0f0,0xffccf0c0ffccf0c0,0xa0a2a2a0a0a2a2a,0xff00fc00ff00fc00,0xffccfcccffccfccc,0xf000f000f000f0,0xfff0fff0fff0fff0,0xf0f00000f0f00000,0x3333000033330000,0xfffcfffcfffcfffc,0xf0f0f000f0f0f00,0xfc00fc00fc00fc],[0xf0c0f0c0f0c0f0c0,0xfff0ff00fff0ff00,0xaa0aaa0aaa0aaa0a,0xa0aaaaa0a0aaaaa,0xccfcccfcccfcccfc,0x3333330033333300,0x202aaaa0202aaaa,0x303030003030300,0xcfcfcfcccfcfcfcc,0xfc00fcfcfc00fcfc,0xcfcfc0c0cfcfc0c0,0xff003000ff0030,0x33003000330030,0xc0f0c0c0c0f0c0c,0xfffcff00fffcff00,0xfcfcfc00fcfcfc00],[0xf3f3f3f0f3f3f3f0,0xfcfffcfcfcfffcfc,0x3300300033003000,0x3033303030333030,0xf300f000f300f000,0xaa00a800aa00a8,0x303fcfc0303fcfc,0xf0f3c3c0f0f3c3c,0xa8aaa8a8a8aaa8a8,0xaa00a800aa00a800,0xf0c3f0c0f0c3f0c,0xeecceccceecceccc]]
def s18_P3 : List (List Nat) := []
def s18_D3 : List (List Nat) := decS s18_W 2 [0x220d840196984]
set_option maxHeartbeats 0 in
theorem s18_I3 : LevelN true s18_T 3 s18_D3 := levelStep_fast (nl := 0) (nx := []) (decH s18_P3 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_X3 := toC16 s18_D3
set_option maxHeartbeats 0 in
theorem s18_N3 : 2 = s18_D3.length := by decide +kernel
def s18_P4 : List (List Nat) := [[68,0,69]]
def s18_D4 : List (List Nat) := decS s18_W 23 [0x950238cc50428395,0x2850238495021a13,0x929560192da56019,0x492950238b95231b,0x3829542139295231,0x4231dc5043859542,0x50fa213950431ec5,0x50901969150423fc,0x85023800d5046938,0x238509923850ea23,0x602110d5489]
set_option maxHeartbeats 0 in
theorem s18_I4 : LevelN true s18_T 4 s18_D4 := levelStep_fast (nl := 2) (nx := s18_X3) (decH s18_P4 4 [8208]) s18_cfg s18_I3 s18_N3 rfl (by decide +kernel)
def s18_X4 := toC16 s18_D4
set_option maxHeartbeats 0 in
theorem s18_N4 : 23 = s18_D4.length := by decide +kernel
def s18_P5 : List (List Nat) := [[3,1,6,0,13,77,14,74,68,78,70,79,76,84,4,12],[82,75,23,88,71,89,29,9,87,72,85,19,73,81,80,51],[22,2,17,52,11,10,5,61,90,50,27,65,86,69,7,83],[34]]
def s18_D5x0 : List (List Nat) := decS s18_W 32 [0x4523db64231d9296,0x231eb6090231b960,0x456916042fb31604,0x53129605231b9660,0x41c316040c231674,0x2312c6702ba31670,0x5213967042386aa0,0x31393c6045238604,0x3159609423129602,0x4238604529a16704,0x1496090421396090,0x396042314c609023,0x2967423129670451,0x8660421396e94231,0x5960523149660423,0x6096019216090431,7734353]
set_option maxHeartbeats 0 in
theorem s18_I5x0 : LevelN true s18_T 5 s18_D5x0 := levelStep_fast (nl := 23) (nx := s18_X4) (decH s18_P5 59 [0x8993717a0276a892,0x950919209c95b9a9,0x989f9298e98a047d,0xa13954399ab96580,0xad942939aa3291a0,0x59daca1ba492a0]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x1 : List (List Nat) := decS s18_W 32 [0x60ca231505c52316,0x19269167031f949,0x423da6705314966,0x21a316645892166,0x1597960231394967,0x2316090469316043,0x15090992316090ea,0xa166045159602ba3,0x850431590a660422,0x3166019210a60423,0x316046c231670ca2,0x29670995316047c2,0x160455a31642317a,0x6099231396048c23,0x4231a92966045179,0x1921596094892316,0x21a31560]
set_option maxHeartbeats 0 in
theorem s18_I5x1 : LevelN true s18_T 5 s18_D5x1 := levelStep_fast (nl := 23) (nx := s18_X4) (decH s18_P5 49 [0xa6949fa13a2a16ea,0xf94a491a19302193,0x3692b6941ba9040b,0xa605915b994b3b4a,0x7b5ac979120e96b5,1]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x2 : List (List Nat) := decS s18_W 7 [0x6452129674589316,0x231399c604523a16,0xabc231604231ac60,0x70fa231606]
set_option maxHeartbeats 0 in
theorem s18_I5x2 : LevelN true s18_T 5 s18_D5x2 := levelStep_fast (nl := 23) (nx := s18_X4) (decH s18_P5 7 [0x796379059]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5 : List (List Nat) := (s18_D5x0 ++ (s18_D5x1 ++ s18_D5x2))
theorem s18_I5 : LevelN true s18_T 5 s18_D5 := (LevelN_append s18_I5x0 (LevelN_append s18_I5x1 s18_I5x2))
def s18_X5 := toC16 s18_D5
set_option maxHeartbeats 0 in
theorem s18_N5 : 71 = s18_D5.length := by decide +kernel
def s18_P6 : List (List Nat) := [[0,1,7,2,3,5,8,10,15,4,11,6,18,88,20,84],[17,24,97,85,92,81,71,99,127,125,94,115,134,13,41,112],[89,21,106,132,129,42,43,22,73,114,133,86,124,68,104,102],[12,108,62,53,128,93,109,98,110,66,96,91,126,48,25,103],[75,123,64,118,116,130,56,122,32,40,80,69,100,82,74,72],[30,76,107,37,47,59,95,120,49,105,78,113,46,87,117,111],[70,19,131,33,136,77,35,137,57,135,83,27,138,14,45,28],[90,55,79,60,119,101,121]]
def s18_D6x0 : List (List Nat) := decS s18_W 32 [0xb452317097042317,0x5231704589231704,0x5216042315b60904,0x1496045231d97604,0x1796760423177023,0x3160422a31601923,0x160452316b70423a,0x60423129601927b3,0x704231596042314a,0x192314a609604231,0x4523170231c9a960,0x5231770423139770,0x931704531796e904,0x9704523129760426,0x670231c966042317,0x6042310a70904231,0x2314956019215]
set_option maxHeartbeats 0 in
theorem s18_I6x0 : LevelN true s18_T 6 s18_D6x0 := levelStep_fast (nl := 71) (nx := s18_X5) (decH s18_P6 324 [0x9107a6aa9492610d,0xa7020d8a0405902b,0x98a40d3ba030daa9,0xddaca50d069ba8c,0x9ea101da0ca1d96,0xb39a70d0bfa5f9e9,0xd0a403b2b0935351,0x90190d7914b34080,0x901018b7a7b6b5b7,0x9b02119a901a21e,0xa76101079b010107,0x8183a1a0d8727062,0xc0d0b0d04018281,0x692942957ab10101,0x10894bcbbbb97ab2,0x2998391015989010,0xdba94a839384a44a,0x11999fb1aebead0d,0x101598910159897,0xc920100c01810c1,0x492c21011c032b93,0xcd94e0dcb3048b3c,0xf9704c5c0f0d0704,0x916cfa09101d3930,0x7c1b3095095fb391,0xdb51f92522a8c69,0x1029c21d11d0209c,0x93949251d41d31d0,0x69771d429461d299,0xeb6c181dbc5ac22a,0x7991d179109ccac,1080092]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x1 : List (List Nat) := decS s18_W 19 [0x1604239b508b2315,0xb570431f96045a23,0x316046a23160423a,0x1597042313967045,0x316042bb31660423,0x150452317a770992,0x316048a2316048a2,0x316aa0423160429a,0xb6045231a9770192,271132]
set_option maxHeartbeats 0 in
theorem s18_I6x1 : LevelN true s18_T 6 s18_D6x1 := levelStep_fast (nl := 71) (nx := s18_X5) (decH s18_P6 178 [0xa1d0161016363046,0x30404b1d0a0903b,0xdcc1d01020dc0404,0xe1d12d1d10166b02,0xaf1d2ce92525c129,0x249fc55bec327c3a,0x2522912d42902d23,0xc99cc0b531a2c9fc,0xc22d01610161016b,0xa0103c6a42d32d0e,0x16101610168c323,0xa5319462d2b452d1,0x2d219419319472d0,0x1212a2d0492d0208,0xb32323a0c2db2d10,0xd15ad9d2d5100db,0x15a15a10]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6 : List (List Nat) := (s18_D6x0 ++ s18_D6x1)
theorem s18_I6 : LevelN true s18_T 6 s18_D6 := (LevelN_append s18_I6x0 s18_I6x1)
def s18_X6 := toC16 s18_D6
set_option maxHeartbeats 0 in
theorem s18_N6 : 51 = s18_D6.length := by decide +kernel
def s18_P7 : List (List Nat) := [[1,0,4,8,6,2,3,5,11,16,96,7,10,91,77,94],[36,15,117,87,26,98,116,63,95,73,88,106,90,74,44,28],[76,103,9,39,54,58,78,79,81,86,83,21,69,80,70,71],[93,82,111,114,102,67,92,85,97,108,84,68,89,107,110,75],[99,101,109,31,104,113,112,100,38,118,72,115,105]]
def s18_D7 : List (List Nat) := decS s18_W 15 [0x4231a9604231796,0x160231c950192315,0xd960452316019423,0x2316604231604231,0x42316042310b6704,0x423160422b31601b,0x313b604231f96e90,66]
set_option maxHeartbeats 0 in
theorem s18_I7 : LevelN true s18_T 7 s18_D7 := levelStep_fast (nl := 51) (nx := s18_X6) (decH s18_P7 264 [0x5591493091339da3,0x9ea0790151353969,0xa907899977900908,0xd90b0fac9242b907,0x2a9f912e9424e959,0xb21b0104040402b9,0xb99492a1a10a2122,0x8b7b196b55b14b63,0x66aab65a64a3a19b,0x54616a4a15a561bb,0x2c900a2cb565646,0xb19eb7db697a0808,0x1a1092080801c0cf,0x7a0f91d908a1292a,0x1014c3c192c29029,0x317c6c01045c1010,0x304030329c8c39a,0xbc39a301010101ac,0x4ec030103232dccc,0xa0401aa3a1fc0303,0x1ba110d010400d0a,0xa08a121ba2520d12,0x202ca20730d020c]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_X7 := toC16 s18_D7
set_option maxHeartbeats 0 in
theorem s18_N7 : 15 = s18_D7.length := by decide +kernel
def s18_P8 : List (List Nat) := [[4,6,9,73,81,72,70,71,75,82,78,77,79,76,68,69],[80,74]]
def s18_D8 : List (List Nat) := decS s18_W 1 [271125]
set_option maxHeartbeats 0 in
theorem s18_I8 : LevelN true s18_T 8 s18_D8 := levelStep_fast (nl := 15) (nx := s18_X7) (decH s18_P8 20 [0x9191098071654302,0x8979695949392]) s18_cfg s18_I7 s18_N7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_I8 (by decide +kernel)
def s19_T : Nat := 0x1eaefea01eaefea
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,9,25)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xffff0000ffff0000,7,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0xffff0000ffff0000,7,[0,1,2,3],false) := mkSlice (w := 16) s19_B s12_B s12_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,6,7,8,9,10,11,13,14,15,17,19,21,22,23,24],[0,2,4,12,16,18,20,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,64,128,256,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,16777216]
def s19_QM : List Nat := [1,4,16,4096,65536,262144,1048576,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s19_P7 : List (List Nat) := [[0]]
def s19_D7 : List (List Nat) := decS s19_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s19_I7 : LevelN true s19_T 7 s19_D7 := levelStep_fast (nl := 0) (nx := []) (decH s19_P7 1 [0]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_I7 (by decide +kernel)
def s20_T : Nat := 0xeee2e8e0eee2e8e0
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[3,0,4,1],false)]
set_option maxHeartbeats 0 in
theorem s20_y0 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,6,[3,0,4,1],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
theorem s20_Y : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨s20_y0,by simp⟩
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[5,6,7,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,10,12,16,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Y (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,64,128,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,0x8000000,0x20000000,0x40000000,0x80000000]
def s20_QM : List Nat := [1,2,4,8,16,256,512,1024,4096,65536,262144,524288,1048576,16777216,0x10000000]
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s20_PM s20_QM (toC16 s20_t.cuts) (toC16 (s20_t.kws.map mkKwM)) := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s20_P6 : List (List Nat) := [[0]]
def s20_D6 : List (List Nat) := decS s20_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s20_I6 : LevelN true s20_T 6 s20_D6 := levelStep_fast (nl := 0) (nx := []) (decH s20_P6 1 [0]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_I6 (by decide +kernel)
def s21_T : Nat := 0xe8eee800e8eee8
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,9,25)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s21_y0 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
theorem s21_Y : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨s21_y0,by simp⟩
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,5,6,7,9,10,11,13,14,15,19,21,22,23],[0,1,2,4,8,12,16,17,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Y (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768,524288,2097152,4194304,8388608]
def s21_QM : List Nat := [1,2,4,16,256,4096,65536,131072,262144,1048576,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s21_PM s21_QM (toC16 s21_t.cuts) (toC16 (s21_t.kws.map mkKwM)) := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s21_P6 : List (List Nat) := [[0]]
def s21_D6 : List (List Nat) := decS s21_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s21_I6 : LevelN true s21_T 6 s21_D6 := levelStep_fast (nl := 0) (nx := []) (decH s21_P6 1 [0]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_I6 (by decide +kernel)
def s22_T : Nat := 0x2c8cac802c8cac8
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,11,27)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s22_y0 : SliceProp true s22_R s22_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s22_B s14_B s14_L (by decide +kernel)
theorem s22_Y : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨s22_y0,by simp⟩
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,7,9,11,14,15,19,22,23,25],[0,1,2,4,5,8,10,12,13,16,17,18,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Y (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,64,128,512,2048,16384,32768,524288,4194304,8388608,33554432]
def s22_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,65536,131072,262144,1048576,2097152,16777216,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff s22_PM s22_QM (toC16 s22_t.cuts) (toC16 (s22_t.kws.map mkKwM)) := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s22_P6 : List (List Nat) := [[0]]
def s22_D6 : List (List Nat) := decS s22_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s22_I6 : LevelN true s22_T 6 s22_D6 := levelStep_fast (nl := 0) (nx := []) (decH s22_P6 1 [0]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_I6 (by decide +kernel)
def s23_T : Nat := 0x2eee20002eee2
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,5,21)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,3,1,4],false)]
set_option maxHeartbeats 0 in
theorem s23_y0 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,5,[0,3,1,4],false) := mkSlice (w := 0) s23_B s7_B s7_L (by decide +kernel)
theorem s23_Y : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨s23_y0,by simp⟩
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15,17],[0,2,3,4,8,12,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Y (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768,131072]
def s23_QM : List Nat := [1,4,8,16,256,4096,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff s23_PM s23_QM (toC16 s23_t.cuts) (toC16 (s23_t.kws.map mkKwM)) := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s23_P5 : List (List Nat) := [[0]]
def s23_D5 : List (List Nat) := decS s23_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s23_I5 : LevelN true s23_T 5 s23_D5 := levelStep_fast (nl := 0) (nx := []) (decH s23_P5 1 [0]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_I5 (by decide +kernel)
def s24_T : Nat := 0x6e6e6e6e6e6e6e6e
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := []
theorem s24_Y : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Y (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,64]
def s24_QM : List Nat := [1,16,128]
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 7 5 3 8 4681 32767 s24_PM s24_QM (toC16 s24_t.cuts) (toC16 (s24_t.kws.map mkKwM)) := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c,0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2]]
def s24_P1 : List (List Nat) := []
def s24_D1 : List (List Nat) := decS s24_W 2 [1582850]
set_option maxHeartbeats 0 in
theorem s24_I1 : LevelN true s24_T 1 s24_D1 := levelStep_fast (nl := 0) (nx := []) (decH s24_P1 0 []) s24_cfg (LevelN_nil true s24_T 0) rfl rfl (by decide +kernel)
def s24_X1 := toC16 s24_D1
set_option maxHeartbeats 0 in
theorem s24_N1 : 2 = s24_D1.length := by decide +kernel
def s24_P2 : List (List Nat) := [[1,0]]
def s24_D2 : List (List Nat) := decS s24_W 4 [0x1063105314031033]
set_option maxHeartbeats 0 in
theorem s24_I2 : LevelN true s24_T 2 s24_D2 := levelStep_fast (nl := 2) (nx := s24_X1) (decH s24_P2 2 [16]) s24_cfg s24_I1 s24_N1 rfl (by decide +kernel)
def s24_X2 := toC16 s24_D2
set_option maxHeartbeats 0 in
theorem s24_N2 : 4 = s24_D2.length := by decide +kernel
def s24_P3 : List (List Nat) := [[2,3,1,0]]
def s24_D3 : List (List Nat) := decS s24_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s24_I3 : LevelN true s24_T 3 s24_D3 := levelStep_fast (nl := 4) (nx := s24_X2) (decH s24_P3 4 [12816]) s24_cfg s24_I2 s24_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_I3 (by decide +kernel)
def s25_T : Nat := 0x1afa1afa1afa1afa
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s25_y0 : SliceProp true s25_R s25_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
theorem s25_Y : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨s25_y0,by simp⟩
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Y (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s25_QM : List Nat := [1,4,256,1024,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s25_PM s25_QM (toC16 s25_t.cuts) (toC16 (s25_t.kws.map mkKwM)) := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P4 : List (List Nat) := [[0]]
def s25_D4 : List (List Nat) := decS s25_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s25_I4 : LevelN true s25_T 4 s25_D4 := levelStep_fast (nl := 0) (nx := []) (decH s25_P4 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_I4 (by decide +kernel)
def s26_T : Nat := 0x288aa880288aa88
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,25,29),(3,1,9),(4,11,27)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s26_y0 : SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s26_B s25_B s25_L (by decide +kernel)
theorem s26_Y : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨s26_y0,by simp⟩
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,9,11,13,15,19,23,25],[0,1,2,4,5,6,8,10,12,14,16,17,18,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Y (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,128,512,2048,8192,32768,524288,8388608,33554432]
def s26_QM : List Nat := [1,2,4,16,32,64,256,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff s26_PM s26_QM (toC16 s26_t.cuts) (toC16 (s26_t.kws.map mkKwM)) := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s26_P5 : List (List Nat) := [[0]]
def s26_D5 : List (List Nat) := decS s26_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s26_I5 : LevelN true s26_T 5 s26_D5 := levelStep_fast (nl := 0) (nx := []) (decH s26_P5 1 [0]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_I5 (by decide +kernel)
def s27_T : Nat := 0x28a828a828a828a8
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s27_y0 : SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s27_B s24_B s24_L (by decide +kernel)
theorem s27_Y : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨s27_y0,by simp⟩
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Y (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32,128,2048,8192]
def s27_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s27_PM s27_QM (toC16 s27_t.cuts) (toC16 (s27_t.kws.map mkKwM)) := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P4 : List (List Nat) := [[0]]
def s27_D4 : List (List Nat) := decS s27_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s27_I4 : LevelN true s27_T 4 s27_D4 := levelStep_fast (nl := 0) (nx := []) (decH s27_P4 1 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_I4 (by decide +kernel)
def s28_T : Nat := 0xeee8eee8eee8eee8
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s28_y0 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
theorem s28_Y : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨s28_y0,by simp⟩
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,5,6,7,9,10,11,13,14,15],[0,1,2,4,8,12])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Y (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768]
def s28_QM : List Nat := [1,2,4,16,256,4096]
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s28_PM s28_QM (toC16 s28_t.cuts) (toC16 (s28_t.kws.map mkKwM)) := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P4 : List (List Nat) := [[0]]
def s28_D4 : List (List Nat) := decS s28_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s28_I4 : LevelN true s28_T 4 s28_D4 := levelStep_fast (nl := 0) (nx := []) (decH s28_P4 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_I4 (by decide +kernel)
def s29_T : Nat := 0xaaacaaacaaacaaac
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s29_y0 : SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
theorem s29_Y : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨s29_y0,by simp⟩
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Y (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s29_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s29_PM s29_QM (toC16 s29_t.cuts) (toC16 (s29_t.kws.map mkKwM)) := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s29_P3 : List (List Nat) := [[0]]
def s29_D3 : List (List Nat) := decS s29_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s29_I3 : LevelN true s29_T 3 s29_D3 := levelStep_fast (nl := 0) (nx := []) (decH s29_P3 1 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_I3 (by decide +kernel)
def s30_T : Nat := 0xeaeeea00eaeeea
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,9,25)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := []
theorem s30_Y : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23],[0,2,4,8,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Y (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608]
def s30_QM : List Nat := [1,4,16,256,4096,65536,262144,1048576,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s30_PM s30_QM (toC16 s30_t.cuts) (toC16 (s30_t.kws.map mkKwM)) := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s30_P4 : List (List Nat) := []
def s30_D4 : List (List Nat) := decS s30_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s30_I4 : LevelN true s30_T 4 s30_D4 := levelStep_fast (nl := 0) (nx := []) (decH s30_P4 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_I4 (by decide +kernel)
def s31_T : Nat := 0xaea0aea0aea0aea
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := []
theorem s31_Y : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Y (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,32,64,128,512,2048]
def s31_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s31_PM s31_QM (toC16 s31_t.cuts) (toC16 (s31_t.kws.map mkKwM)) := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s31_P3 : List (List Nat) := []
def s31_D3 : List (List Nat) := decS s31_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s31_I3 : LevelN true s31_T 3 s31_D3 := levelStep_fast (nl := 0) (nx := []) (decH s31_P3 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_I3 (by decide +kernel)
def s32_T : Nat := 0xefe0efe0efe0efe
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s32_y0 : SliceProp true s32_R s32_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s32_B s4_B s4_L (by decide +kernel)
theorem s32_Y : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨s32_y0,by simp⟩
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Y (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s32_QM : List Nat := [1,256,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s32_PM s32_QM (toC16 s32_t.cuts) (toC16 (s32_t.kws.map mkKwM)) := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s32_P3 : List (List Nat) := [[0]]
def s32_D3 : List (List Nat) := decS s32_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s32_I3 : LevelN true s32_T 3 s32_D3 := levelStep_fast (nl := 0) (nx := []) (decH s32_P3 1 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_I3 (by decide +kernel)
def s33_T : Nat := 0xaac8aac8aac8aac8
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := []
theorem s33_Y : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Y (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s33_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s33_PM s33_QM (toC16 s33_t.cuts) (toC16 (s33_t.kws.map mkKwM)) := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s33_P3 : List (List Nat) := []
def s33_D3 : List (List Nat) := decS s33_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s33_I3 : LevelN true s33_T 3 s33_D3 := levelStep_fast (nl := 0) (nx := []) (decH s33_P3 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_I3 (by decide +kernel)
def s34_T : Nat := 0xeefaeefaeefaeefa
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
def s34_Z : List SliceD := []
theorem s34_Y : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Y (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s34_QM : List Nat := [1,4,256,4096]
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s34_PM s34_QM (toC16 s34_t.cuts) (toC16 (s34_t.kws.map mkKwM)) := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s34_P3 : List (List Nat) := []
def s34_D3 : List (List Nat) := decS s34_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s34_I3 : LevelN true s34_T 3 s34_D3 := levelStep_fast (nl := 0) (nx := []) (decH s34_P3 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_I3 (by decide +kernel)
def stop_T : Nat := 0x32262200faeeea00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,1,17),(5,11,43)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555555555555555,9,[4,2,3,1,5],false),(0xffffffff00000000,9,[4,0,3,2,1],false),(0xffff0000ffff0000,8,[0,2,3,1,5],false),(0xffffffff,7,[4,3,0,2,1],false),(0xf0f0f0f0f0f0f0f0,7,[3,4,0,1,5],false),(0xf0f0f0f0f0f0f0f,7,[4,0,3,1,5],false),(0xcccccccccccccccc,6,[4,3,0,2,5],false),(0xff00ff00ff00ff,6,[4,0,2,1,5],false),(0x33333333,5,[0,3,4,2],false),(0xf000f000f000f,5,[4,0,1,5],false),(0xffff000000000000,7,[0,2,3,1],false),(0xf0000000f0000,4,[0,1,5],false),(0x5555000000000000,5,[2,3,1],false),(0xc0c0c0c0c0c0c0c,5,[4,0,3,5],false),(0xf0f0f0f0,5,[3,4,0,1],false),(0xcccc0000cccc0000,4,[5,3,0,2],true),(0x30303030,4,[0,3,4],false),(0xff00ff00ff00ff00,5,[0,2,4,1,5],false),(0xff000000ff00,4,[0,2,1,5],false),(0x3030303000000000,4,[0,3,4],false),(0xf000f000f000f000,4,[0,4,1,5],false),(0xf0f0f0f,4,[0,4,1,3],false),(0xffff0000,4,[0,2,1,3],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0x5555555555555555,9,[4,2,3,1,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0xffffffff00000000,9,[4,0,3,2,1],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,2,3,1,5],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0xffffffff,7,[4,3,0,2,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,7,[3,4,0,1,5],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[4,0,3,1,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[4,3,0,2,5],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,6,[4,0,2,1,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (0x33333333,5,[0,3,4,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0xf000f000f000f,5,[4,0,1,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (0xffff000000000000,7,[0,2,3,1],false) := mkSlice (w := 48) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0xf0000000f0000,4,[0,1,5],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0x5555000000000000,5,[2,3,1],false) := mkSlice (w := 48) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,5,[4,0,3,5],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0xf0f0f0f0,5,[3,4,0,1],false) := mkSlice (w := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[5,3,0,2],true) := mkSlice (w := 18) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0x30303030,4,[0,3,4],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,5,[0,2,4,1,5],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (0xff000000ff00,4,[0,2,1,5],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (0x3030303000000000,4,[0,3,4],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (0xf000f000f000f000,4,[0,4,1,5],false) := mkSlice (w := 12) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0xf0f0f0f,4,[0,4,1,3],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0xffff0000,4,[0,2,1,3],false) := mkSlice (w := 16) stop_B s34_B s34_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(11,[]),(19,[]),(13,[]),(8,[]),(18,[]),(15,[]),(14,[]),(4,[]),(11,[(0,1,2)]),(6,[]),(5,[]),(7,[]),(9,[]),(12,[]),(3,[]),(9,[(0,2,3)]),(17,[]),(16,[]),(20,[]),(21,[]),(2,[]),(10,[]),(1,[]),(22,[]),(10,[(1,2,3)]),(6,[(2,0,1)]),(2,[(1,2,3)]),(2,[(3,2,3)]),(10,[(1,2,3),(2,4,1)]),(2,[(0,3,4),(3,2,3)]),(0,[(0,2,3),(3,5,0)]),(13,[(2,0,2)]),(1,[(2,0,4),(2,5,2)]),(2,[(0,3,4),(1,2,5)]),(3,[(2,0,1)]),(1,[(1,2,4),(2,2,4)]),(1,[(1,2,4),(0,5,3)]),(4,[(3,0,1)]),(4,[(1,2,3)]),(1,[(2,2,4),(0,5,0)]),(2,[(0,3,4)]),(2,[(0,3,4),(1,1,5)]),(0,[]),(1,[(1,2,4),(0,5,0)]),(1,[(2,0,4),(1,5,2)]),(1,[(1,2,4)]),(1,[(2,0,4),(3,5,2)]),(2,[(1,2,3),(0,3,4)]),(1,[(0,2,4),(1,2,4)]),(0,[(0,2,3),(1,2,3),(3,5,6)]),(3,[(0,1,3)]),(5,[(0,1,4)]),(14,[(1,2,3)]),(3,[(0,0,1)]),(2,[(3,1,3)]),(1,[(3,2,3),(3,5,0)]),(1,[(2,0,4),(2,2,4)]),(12,[(0,0,2)]),(0,[(1,2,3)]),(0,[(0,1,3),(0,3,4)]),(2,[(1,1,3)]),(7,[(2,3,4)]),(4,[(0,0,1)]),(1,[(0,3,4),(1,5,1),(1,3,4),(3,6,7)]),(0,[(0,2,3),(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,3)]),(1,[(2,2,4),(3,5,0)]),(0,[(3,2,3),(2,2,3)]),(0,[(2,0,3),(1,5,2)]),(0,[(0,0,3),(1,5,2)]),(1,[(0,2,4),(2,0,4)]),(3,[(0,0,1),(1,5,4)]),(0,[(0,0,3),(1,5,2),(0,1,6)]),(0,[(0,2,3),(2,0,3)]),(0,[(0,3,4),(0,0,2),(3,6,3)]),(1,[(2,0,2),(1,5,4)]),(0,[(3,1,2),(3,5,0)]),(1,[(0,2,4),(1,2,4),(3,5,6)]),(0,[(2,2,3),(0,0,3)]),(0,[(0,1,3)]),(3,[(3,0,1)]),(1,[(0,2,4),(3,5,0)]),(0,[(0,2,3),(3,5,0),(0,3,4)]),(1,[(2,2,3),(3,5,0)]),(0,[(2,0,3),(3,5,2)]),(0,[(0,3,4),(1,2,5),(3,1,6)]),(0,[(0,3,4),(1,2,5),(0,1,6)]),(0,[(0,0,2),(1,5,3)]),(0,[(0,0,2),(3,5,3)]),(0,[(2,0,3),(3,5,4)]),(1,[(0,0,2),(2,2,4)]),(0,[(1,2,3),(0,5,0)]),(1,[(1,2,4),(2,0,2)]),(1,[(1,2,4),(0,0,2)]),(1,[(1,2,4),(2,5,3),(2,0,2)]),(2,[(1,2,3),(2,5,1)]),(1,[(1,2,4),(2,5,3)]),(0,[(1,2,3),(2,5,1)]),(0,[(1,2,3),(0,5,1)]),(2,[(1,2,3),(0,5,4)]),(1,[(2,0,2),(2,2,4)]),(0,[(0,3,4),(0,0,2),(1,6,3)]),(1,[(0,2,3)]),(1,[(0,2,3),(3,5,0)]),(0,[(3,2,3),(3,5,0)]),(0,[(0,3,4),(3,1,2),(3,6,0)]),(1,[(2,2,4)]),(1,[(0,0,3),(1,5,2)]),(1,[(0,0,3),(3,5,2)]),(0,[(2,2,3),(3,5,4)]),(0,[(1,2,3),(0,5,4)]),(0,[(0,1,3),(2,0,5)]),(0,[(0,1,3),(1,2,5)]),(7,[(0,2,3),(1,5,1)]),(0,[(0,1,3),(0,0,5),(1,2,6)]),(2,[(1,1,3),(2,5,2)]),(6,[(1,2,3)]),(1,[(1,3,4)]),(0,[(0,1,3),(3,4,5)]),(1,[(2,3,4)]),(0,[(0,3,4),(2,2,5),(2,0,2)]),(1,[(0,3,4),(1,5,1),(1,2,6)]),(0,[(0,3,4),(0,1,2)]),(0,[(0,3,4),(0,0,1)]),(0,[(0,3,4),(0,0,1),(1,5,6)]),(0,[(0,3,4),(2,0,5),(2,0,2)]),(0,[(0,3,4),(0,0,1),(2,0,2)]),(0,[(0,3,4),(2,0,5),(2,2,6)]),(0,[(0,3,4),(2,0,5),(1,2,6)]),(0,[(0,3,4),(2,0,5)]),(0,[(0,3,4),(0,1,2),(3,6,0)]),(0,[(0,3,4),(2,2,5),(0,0,2)]),(0,[(0,3,4),(3,5,2),(2,0,5),(2,0,2)]),(0,[(0,3,4),(3,5,2),(2,0,5)]),(0,[(0,3,4),(2,2,5),(2,0,6)]),(0,[(0,3,4),(2,2,5),(0,0,6)]),(0,[(0,3,4),(2,2,5)]),(0,[(0,3,4),(0,0,1),(1,6,2)]),(0,[(0,3,4),(2,1,2),(1,5,6)]),(0,[(0,3,4),(3,1,2),(3,6,3)]),(12,[(0,0,2),(1,3,1)]),(0,[(0,3,4),(3,1,2),(1,6,3)]),(0,[(0,3,4),(3,1,2)]),(0,[(0,3,4),(0,0,1),(3,1,2)]),(0,[(0,3,4),(3,1,2),(2,1,2)]),(0,[(0,1,3),(0,3,4),(2,0,1)]),(0,[(0,3,4),(2,1,2),(3,6,0)]),(0,[(0,3,4),(0,1,2),(1,5,6)]),(0,[(0,3,4),(2,1,2)]),(0,[(0,3,4),(1,1,2),(0,6,0)]),(0,[(0,3,4),(1,1,2)]),(0,[(0,3,4),(2,0,1),(0,1,2)]),(0,[(0,3,4),(0,1,2),(1,1,2),(3,6,7)]),(0,[(0,3,4),(1,1,2),(0,1,2)]),(1,[(0,3,4),(1,5,1)]),(0,[(0,3,4),(0,0,1),(3,1,2),(3,7,3)]),(0,[(2,0,3),(3,1,2),(1,5,6)]),(0,[(0,3,4),(1,1,5),(0,0,1)]),(5,[(2,0,1),(3,5,4)]),(0,[(0,3,4),(1,1,5),(2,1,2)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,3,4)]),(1,[(2,0,4),(2,0,2)]),(0,[(2,0,2),(2,0,3)]),(0,[(3,1,2),(3,5,0),(2,0,3)]),(0,[(2,0,3),(3,1,2)]),(1,[(0,3,4),(1,5,1),(2,0,6)]),(0,[(1,1,2),(2,0,3)]),(0,[(0,3,4),(2,0,2),(2,0,3)]),(1,[(2,0,4),(2,2,4),(2,0,2)]),(1,[(2,2,4),(2,0,2),(1,0,4)]),(1,[(2,2,4),(1,0,4)]),(1,[(2,2,4),(3,5,0),(1,0,4)]),(1,[(1,2,4),(2,0,2),(1,0,4)]),(1,[(1,2,4),(1,0,4)]),(0,[(0,3,4),(2,0,3)]),(0,[(0,1,3),(0,0,5)]),(1,[(0,3,4),(1,5,1),(2,2,6)]),(0,[(0,3,4),(1,2,5),(0,0,6)]),(5,[(1,1,2),(0,5,4)]),(0,[(0,3,4),(1,2,5),(2,0,2)]),(2,[(0,3,4),(3,2,5)]),(0,[(0,1,3),(3,2,5)]),(1,[(0,3,4),(1,5,1),(3,2,6)]),(0,[(0,3,4),(1,2,5),(0,0,2)]),(1,[(0,3,4),(1,5,1),(0,0,6)]),(0,[(0,3,4),(1,2,5),(2,0,6)]),(1,[(0,3,4),(1,5,1),(0,0,6),(1,2,7)]),(9,[(0,1,3)]),(0,[(0,3,4),(1,5,2),(2,2,5)]),(0,[(0,3,4),(1,2,5)]),(0,[(0,3,4),(3,5,1)]),(0,[(0,3,4),(1,1,5),(0,0,6)]),(0,[(0,1,3),(2,0,5),(0,0,1)]),(0,[(0,3,4),(1,1,5),(3,2,6)]),(0,[(0,3,4),(1,1,5),(0,2,6)]),(0,[(0,0,1),(3,1,2)]),(0,[(0,0,1),(2,0,2)]),(0,[(0,0,1),(3,5,2)]),(0,[(0,0,1),(1,5,2)]),(0,[(0,0,1),(3,5,3)]),(0,[(0,0,1),(1,5,3),(2,0,2)]),(0,[(0,0,1),(1,5,3),(3,2,6)]),(0,[(0,0,1),(1,5,3)]),(0,[(0,0,1)]),(1,[(2,2,3),(0,0,3)]),(0,[(2,0,1)]),(1,[(2,2,3)]),(0,[(3,1,2),(3,5,0),(3,3,6)]),(8,[(3,0,3)]),(0,[(0,0,1),(3,1,2),(3,6,3)]),(0,[(3,1,2),(3,5,3),(2,0,6)]),(0,[(3,1,2),(3,5,3)]),(0,[(3,1,2),(1,5,3)]),(0,[(3,1,2)]),(1,[(3,2,3),(2,2,3)]),(0,[(0,1,3),(1,1,3)]),(0,[(2,0,2),(3,5,3)]),(0,[(2,0,2),(3,3,5),(1,1,6)]),(0,[(2,0,2),(3,3,5)]),(0,[(2,0,2),(1,5,3)]),(1,[(2,0,2),(0,4,5)]),(0,[(2,0,2),(0,3,5)]),(0,[(2,0,2)]),(0,[(0,0,2),(2,0,2)]),(1,[(0,0,2),(2,4,5)]),(0,[(3,1,2),(2,1,2)]),(0,[(0,0,2),(1,3,5),(0,4,6)]),(0,[(0,0,2),(1,3,5),(3,1,6)]),(0,[(0,0,2),(1,5,3),(2,0,2)]),(0,[(0,0,2)]),(1,[(2,0,3),(3,5,2)]),(0,[(2,0,1),(3,5,2)]),(1,[(2,0,3),(1,5,2)]),(0,[(2,0,1),(1,5,2)]),(0,[(2,0,1),(3,5,3)]),(0,[(0,3,4),(0,0,2),(1,6,3),(2,0,2)]),(0,[(0,1,2)]),(1,[(0,3,4),(1,5,1),(1,3,4)]),(0,[(0,3,4),(2,0,2),(1,5,6)]),(0,[(0,3,4),(2,0,2)]),(0,[(0,3,4),(0,0,2),(2,0,2)]),(15,[(1,2,3)]),(1,[(0,0,2),(3,4,5)]),(8,[(0,2,3)]),(1,[(2,0,2),(2,2,4),(0,6,0)]),(0,[(0,1,2),(1,5,3)]),(1,[(0,3,4),(1,5,1),(1,3,4),(0,7,0)]),(0,[(0,3,4),(0,0,2),(1,5,6)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,3,4),(2,0,1),(3,6,2)]),(0,[(0,3,4),(2,0,1),(1,6,2)]),(0,[(0,3,4),(2,0,1)]),(1,[(2,0,4)]),(0,[(0,1,3),(1,5,2),(3,4,5)]),(0,[(0,3,4),(0,0,1),(3,6,2)]),(0,[(1,1,2),(0,5,3)]),(1,[(3,2,3)]),(0,[(2,1,2),(3,5,0)]),(0,[(2,1,2),(3,5,3)]),(0,[(2,1,2),(1,5,3),(0,0,6)]),(0,[(2,1,2),(1,5,3)]),(0,[(2,1,2)]),(1,[(1,2,3),(0,5,0)]),(0,[(1,1,2),(0,5,0)]),(1,[(1,2,3)]),(0,[(0,1,3),(0,3,4),(3,1,2)]),(1,[(0,2,3),(2,0,3)]),(0,[(2,0,1),(0,1,2)]),(1,[(0,2,3),(1,2,3),(3,5,6)]),(0,[(0,1,2),(1,1,2),(3,5,6)]),(1,[(0,2,3),(1,2,3)]),(0,[(1,1,2),(0,1,2)]),(0,[(0,1,2),(3,5,0)]),(0,[(0,1,2),(3,5,3)]),(0,[(0,1,2),(1,5,3),(0,0,6)]),(0,[(1,2,3),(3,2,3)]),(0,[(0,3,4),(1,2,3),(0,6,1)]),(1,[(1,3,4),(2,5,2),(0,0,6)]),(0,[(1,1,3),(2,5,2),(2,0,6)]),(1,[(1,3,4),(2,5,2),(2,0,6)]),(1,[(1,3,4),(2,5,2)]),(0,[(1,2,3),(0,3,4)]),(0,[(0,0,3),(1,2,3),(0,6,1)]),(0,[(0,0,3),(1,2,3)]),(0,[(1,2,3),(2,2,3)]),(0,[(1,2,3),(0,5,1),(3,2,3)]),(0,[(1,1,3),(2,5,2),(0,0,6)]),(0,[(1,1,3),(0,5,0)]),(1,[(0,2,4)]),(1,[(1,3,4),(0,5,0)]),(0,[(0,3,4),(0,2,3)]),(0,[(0,2,3),(0,3,4),(2,0,3)]),(0,[(1,1,3),(0,5,0),(1,2,6)]),(0,[(0,2,3),(2,0,3),(3,6,4)]),(0,[(1,1,3),(0,5,0),(2,0,2)]),(1,[(1,3,4),(0,5,0),(2,0,2)]),(0,[(3,1,2),(3,5,0),(1,2,3)]),(0,[(0,3,4),(1,1,3),(2,6,2)]),(0,[(2,0,2),(1,2,3),(2,6,1)]),(0,[(0,3,4),(1,1,3),(0,6,0)]),(1,[(1,2,4),(2,5,3),(0,0,2)]),(0,[(0,0,2),(1,2,3),(2,6,1)]),(1,[(0,0,2),(2,3,4)]),(1,[(2,0,2),(2,3,4)]),(0,[(1,2,3),(0,5,4),(0,1,5)]),(0,[(1,2,3),(0,5,0),(0,1,5)]),(0,[(1,1,3),(0,5,4)]),(0,[(1,2,3),(3,1,2),(2,5,6)]),(0,[(1,2,3),(3,1,2)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2)]),(0,[(1,1,3),(0,5,2)]),(0,[(0,3,4),(1,2,3),(0,6,0)]),(1,[(1,3,4),(0,5,2)]),(0,[(1,1,3),(2,5,2)]),(0,[(0,3,4),(1,2,3),(2,6,1)]),(0,[(0,0,1),(3,5,2),(3,1,3)]),(0,[(3,1,3),(3,5,2)]),(0,[(2,1,3),(3,5,4)]),(0,[(2,1,3),(3,5,2)]),(0,[(2,1,3)]),(1,[(2,0,2),(3,3,4)]),(0,[(3,1,3),(2,0,2)]),(1,[(0,0,2),(3,3,4)]),(0,[(0,0,2),(3,1,3)]),(0,[(3,1,3),(2,0,2),(0,0,1)]),(0,[(2,1,3),(0,3,4)]),(0,[(3,1,3),(0,0,1)]),(0,[(3,1,3),(0,1,2),(3,6,0)]),(0,[(3,1,3),(0,1,2)]),(2,[(3,1,3),(0,3,4)]),(0,[(3,1,3),(0,3,4)]),(0,[(3,1,3),(2,1,3)]),(1,[(3,3,4)]),(0,[(3,1,3),(3,5,0)]),(0,[(2,0,2),(3,1,3),(3,6,0)]),(1,[(1,3,4),(0,0,2),(2,5,6)]),(0,[(1,1,3),(0,5,4),(0,0,2)]),(0,[(1,2,3),(0,3,4),(0,2,3)]),(2,[(1,1,3),(0,5,4)]),(0,[(0,2,3),(1,2,3),(3,5,6),(0,3,4)]),(0,[(1,1,3),(0,5,4),(2,0,2)]),(0,[(0,2,3),(1,2,3),(0,6,4)]),(0,[(1,1,3),(0,0,2)]),(1,[(1,3,4),(0,0,2)]),(0,[(1,1,3),(0,0,2),(2,5,6)]),(0,[(1,2,3),(0,5,0),(3,1,5)]),(0,[(1,1,3),(2,0,2)]),(0,[(0,2,3),(3,5,0),(1,2,3)]),(0,[(0,2,3),(3,5,0),(2,0,3)]),(0,[(0,2,3),(1,5,0)]),(1,[(1,3,4),(2,0,2)]),(0,[(0,0,3),(0,5,2)]),(0,[(3,1,3)]),(0,[(3,1,3),(1,5,2)]),(0,[(3,1,3),(1,5,2),(0,0,6)]),(0,[(0,0,3),(1,5,2),(2,0,3)]),(0,[(0,3,4),(0,0,3),(3,6,2)]),(0,[(0,0,3),(3,5,2)]),(0,[(0,0,3),(1,5,2),(0,4,6)]),(0,[(0,0,3),(1,5,2),(3,1,6)]),(1,[(0,0,4),(1,5,2),(0,3,6)]),(0,[(0,0,3),(1,5,2),(0,4,6),(0,1,6)]),(1,[(0,3,4),(3,5,2)]),(1,[(0,0,4),(1,5,2)]),(0,[(0,0,3),(1,5,2),(0,3,4)]),(1,[(0,0,4),(3,5,2)]),(0,[(0,3,4),(0,1,3),(3,6,0)]),(0,[(0,0,3)]),(1,[(2,0,4),(1,2,4)]),(0,[(0,3,4),(2,2,3)]),(0,[(2,2,3),(2,0,3)]),(1,[(2,2,4),(0,0,4)]),(0,[(0,0,3),(0,3,4),(2,2,3)]),(1,[(0,3,4),(3,5,0)]),(1,[(0,3,4)]),(0,[(0,1,3),(3,5,2)]),(0,[(3,1,3),(3,5,0),(1,2,6)]),(0,[(2,0,3),(2,2,5),(2,0,2)]),(0,[(2,0,3),(3,5,2),(2,4,5)]),(11,[(0,0,2)]),(0,[(0,3,4),(2,0,3),(3,6,2)]),(0,[(0,3,4),(0,1,3),(1,6,2)]),(0,[(2,0,3),(1,5,2),(2,0,2)]),(0,[(2,0,3),(1,5,2),(2,4,5)]),(1,[(0,3,4),(1,5,2)]),(0,[(0,1,3),(1,1,3),(3,5,6)]),(0,[(2,0,3),(1,5,2),(0,3,4)]),(0,[(0,3,4),(0,1,3),(3,6,2)]),(0,[(2,0,3)]),(0,[(0,0,3),(2,1,2)]),(0,[(0,0,3),(0,1,2),(1,5,6)]),(0,[(0,1,2),(0,0,3)]),(1,[(0,0,4)]),(0,[(0,3,4),(0,0,3)]),(0,[(0,0,3),(2,0,3)]),(0,[(0,3,4),(1,1,3)]),(0,[(3,2,3),(3,5,0),(2,0,2)]),(1,[(3,2,4),(3,5,0)]),(0,[(3,2,3),(3,5,0),(0,3,4)]),(0,[(3,1,2),(3,5,0),(0,1,3)]),(0,[(3,2,3),(0,5,0)]),(0,[(2,0,1),(0,1,3)]),(0,[(1,1,3)]),(0,[(1,2,3),(3,5,0)]),(0,[(1,2,3),(0,5,0),(0,4,5)]),(1,[(3,2,4),(3,5,0),(2,0,2)]),(0,[(2,0,2),(1,2,3),(0,6,4)]),(1,[(2,0,2),(1,2,4),(0,6,0)]),(0,[(2,0,2),(1,2,3),(0,6,0)]),(0,[(1,2,3),(2,0,2)]),(0,[(0,0,2),(1,2,3),(0,6,4)]),(0,[(0,3,4),(1,1,3),(0,6,2)]),(0,[(1,2,3),(0,0,2)]),(0,[(2,0,1),(1,2,3)]),(0,[(1,2,3),(2,5,1),(0,4,5)]),(0,[(0,0,1),(3,2,3)]),(0,[(1,1,3),(0,5,0),(0,1,3)]),(0,[(2,2,3),(3,5,0),(0,3,4)]),(0,[(2,2,3),(3,5,0)]),(0,[(2,0,3),(0,5,2)]),(1,[(2,0,2),(3,2,4)]),(0,[(2,0,2),(3,2,3)]),(1,[(0,0,2),(3,2,4)]),(0,[(0,0,2),(3,2,3)]),(0,[(3,2,3),(0,0,1),(1,5,6)]),(0,[(2,0,3),(3,5,4),(2,0,2)]),(0,[(2,1,2),(3,2,3)]),(0,[(0,1,2),(3,2,3)]),(1,[(3,2,4)]),(0,[(0,3,4),(3,2,3)]),(0,[(2,0,3),(3,2,3)]),(1,[(3,2,4),(2,2,4)]),(0,[(2,2,3),(0,3,4),(3,2,3)]),(0,[(0,1,3),(3,1,2)]),(0,[(3,2,3),(2,2,3),(1,5,6)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,11,13,14,15,17,18,19,21,22,23,25,27,28,29,30,31,41,45,49,50,53,57,60,61],[0,1,2,3,4,5,6,7,8,10,12,16,20,24,26,32,33,34,35,36,37,38,39,40,42,43,44,46,47,48,51,52,54,55,56,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x20000000000,0x200000000000,0x2000000000000,0x4000000000000,0x20000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,4096,65536,1048576,16777216,67108864,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x800000000000,0x1000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 439 439 0x7fffffffff 25 39 0x8000000000 0x1000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xffffffff00000000,0xcccccccc00000000,0xff000000ff0000,0xeaeaeaeaeaeaeaea,0xff000000ff000000,0xffccffccff00ff00,0x3333000033330000,0xffccffccffccffcc,0xcc00cc00cc00cc,0x33330000ffff0000,0xcc00cc00cc00cc00],[0xf0f00000f0f00000,0x3300330033003300,0xcccc0000cccc0000,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c,0xffccccccffcccccc,0xf000f000f000f000,0xf0c0f0c0f0c0f0c,0x33003300ff00ff00,0xf000f000f000f00,0x33cc33cc33cc33cc,0xffeaff00ffeaff00,0xf000f000f000f0,0xf0ff0000f0ff0000,0xcccccc00cccccc,0xffcc0000ffcc0000],[0xffccffcc00000000,0x33000000ff0000,0xf0c0f0c0f000f00,0xfcfc0000fcfc0000,0xff33ff00ff33ff00,0xf0c0f0c0f0c0f0c0,0xccccffff00000000,0xfcfcfcfcf0f0f0f0,0x1515000015150000,0xc0c0c0c0c0c0c0c0,0xf0f00000f0f0000,0x33ff000033ff0000,0xffccff00ffccff00,0xeaea0000eaea0000,0xffcc0000ff000000,0xf0c0f0c0f000f000],[0xffeaffeaffeaffea,0xfff0fff0fff0fff0,0xcc00ff00cc00ff00,0xea00ea00ea00ea,0xeaeaeaea00000000,0xff330000ff330000,0xf0c0c0c0f0c0c0c,0xfff00000fff0000,0xfff0ff00fff0ff00,0xff0f0000ff0f0000,0xf00ff000f00ff00,0xc0ccc0ccc0ccc0cc,0xffccccccff000000,0x3030303030303030,0xccff0000ccff0000,0xfcfcfcfc00000000],[0xcc000000cc0000,0xccfcccfcccfcccfc,0x33000000330000,0x3300ff003300ff00,0xf0c0f000f0c0f000,0xffcccccc00000000,0xccfcccfc00f000f0,0xf0c0f0f0f000f0f0,0xf3f30000f3f30000,0xccffccff00000000,0xfff00000fff00000,0x3f3f00003f3f0000,0xfc00fc00fc00fc,0xfcfcccccfcfccccc,0xff0fff00ff0fff00,0xfc00fc00fc00fc00],[0xffc0ffc0ffc0ffc0,0xcfcccfcccfcccfcc,0x3f003f003f003f00,0xf000ff00f000ff00,0xfc000000fc0000,0xf0f3f0f0f0f3f0f0,0x33000000ff000000,0x33000000ff00ff00,0xfcfcfc00fcfcfc,0xff030000ff030000,0xccff000000ff0000,0xfcfcccccf0f00000,0xffccff0000000000,0xfcfc0000f0f00000,0xff00ff00ff00ff0,0xf0f3f0f0f0fff0f0],[0xff30ff30ff30ff30,0x3330333033303330,0xccffccccccffcccc,0x30303030f0f0f0f0,0xf300f300f300f300,0xcfcf0000cfcf0000,0xfcccfcccfcccfccc,0xc0ccccc0c0ccccc,0xcfcfcfcf00000000,0xcc0ccc0ccc0ccc0c,0xccc0ccc0ccc0ccc0,0xcc00cccccc00cccc,0xff0cff0cff0cff0c,0x3300000033000000,0xcfcfcccccfcfcccc,0xcf00cf00cf00cf00],[0xcc000000cc000000,0xffffcc00ffffcc00,0xc0c0ccccc0c0cccc,0xccc0ccc0ccc0ccc,0xf0c0f000f0c0f00,0xccfc00f0ccfc00f0,0xccfc0000ccfc0000,0xfc00fc00f000f000,0xfcccfcccf000f000,0x3033000030330000,0xcc00ff000000ff00,0x30300000f0f00000,0xfffcff00fffcff00,0xfff3ff00fff3ff00,0xfc00cc00fc00cc,0xf0fc00ccf0fc00cc],[0x3f330f003f330f00,0x3f3300003f330000,0xff0c0000ff0c0000,0x30ff000030ff0000,0xfcccf000fcccf000,0xfccc0000fccc0000,0xffccffff00000000,0xccffcccc00ff0000,0x3c3c3c3c3c3c3c3c,0xfc00fc00f000f0,0xf0ccf0ccf0ccf0cc,0x30003000f000f0,0xff33ff00ffffff00,0xcc330000cc330000,0x505000005050000,0x33030000ff0f0000],[0xf0cffcc0f00ff00,0xcfccffcc0f00ff00,0xff030000ff0f0000,0x1414141414141414,0xefeaefeaefeaefea,0xfffcff00fff0ff00,0xffeaffea00000000,0xeaeaffff00000000,0x33cc000033cc0000,0x33300000fff0000,0xf0a0f0a0f0a0f0a,0xfffcffccfff0ff00,0x33223322ffeaffea,0x1414fcfc1414fcfc,0x22222222eaeaeaea,0x1414000014140000],[0xfc14fc14fc14fc14,0xffeaff0000000000,0xfce8fce8fce8fce8,0xebeb0000ebeb0000,0xf0a0f000f0a0f00,0xf0f50000f0f50000]]
def stop_P4 : List (List Nat) := []
def stop_D4 : List (List Nat) := decS stop_W 2 [0x2ac5d80552aaa805,5]
set_option maxHeartbeats 0 in
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := levelStep_fast (nl := 0) (nx := []) (decH stop_P4 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 2 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[439,3,120,38,115,440,142]]
def stop_D5 : List (List Nat) := decS stop_W 14 [0x2aa980632a48bb06,0x45d63148035d653,0xd6314055dab65318,0x53175d8065318065,0xa84b0632a85d4806,0xfa653195d80651a,0xd6531a5d80652a48,0x32a48066532a80b5]
set_option maxHeartbeats 0 in
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := levelStep_fast (nl := 2) (nx := stop_X4) (decH stop_P5 8 [0x65403210]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 14 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[1,2,0,3,15,6,8,19,17,5,52,24,57,38,444,63],[189,449,28,51,25,211,343,59,440,452,116,439,12,447,244,23],[134,61,195,256,441,268,147,154,238,247,365,157,115,450,443,451],[446,190,442,22,179,172,171,246,249,445,181,160,175,174,448]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0x629a776a14062597,0x1a73190629a77310,0xca062597534044d2,0x54d73c914625a731,0x31062e97753180fa,0x625a73cc10902db7,0x33c14625a7319094,0x40627731406264d7,0x74d75b14062776a1,0x3196b06277314062,0x4d062731ec062597,0x27737b1480673148,0x314806fa7195b406,0x2e0d7301d140627,0x394d1406273ba4da,0x91462763106251d6,0xea062753121ae96c,0x26331d1bc02630c1,0x53180a4d6317962c,0x314621a6]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 14) (nx := stop_X5) (decH stop_P6 59 [0x4041909a2048a509,0x96ca131ba3aa5640,0x90ea09339da13392,0xb81b01b90b429fa2,0x9694b593b49c9402,0xd90d969c]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x806ab70c14062597,0x69b27532a4806314,0x731ec0628a731940,0x629a8a73148bb4b0,0xb07316b0628a7310,0x531b4d806531a984,0xc025971909406277,0x8053c1406277314d,0xc75b140628a7514a,0xb148bb0731940621,0xab7121d40627737,0x314062b0d7537b48,0x259eb71ea7906277,0x773161d062771406,0x6229f97731c0d062,0x62731914dc02740,0xa7531aa806319ba4,0x4d14062735b10629,0xfa73fb19406273c,5326923]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 14) (nx := stop_X5) (decH stop_P6 67 [0xa790a2f95b1e9317,0x3797b6b2792a8921,0xf99b499962a8b051,0x2042908208204a3a,0xbcb0a9bb75ab2080,0x25a2fbeb4a595a1d,563097]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0xd14807531a980ab7,0x73148bb0ab737bd4,0x259f97635b16b062,0xf97314e4d80fa740,0x32a484b073ba4062,0x99a7534021af4d75,0x31484b067319102f,0x62db73109062e97,0xa731090629a73109,0xa980fa7319090629,0x259737a1421a6531,0x1940622977145c06,0xc06271411d062297,0x731406205d73191e,0xbb0fa7537b18015d,0x77314062f0d73148,0x41d4062771aa4062,0x62773c910962db71,0x73fb1ea0627cb140,0xb1a9807194790627,1335]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 14) (nx := stop_X5) (decH stop_P6 59 [0x601a90191c3a0c49,0x192c07a6a637a66a,0x40a1e9313958921a,0xc018359099009009,0xb90a9390197574c3,0x693495c54]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 3 [0x628a7325d140627,0x319096b06273161d]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 14) (nx := stop_X5) (decH stop_P6 4 [343]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := ((stop_D6x0 ++ stop_D6x1) ++ (stop_D6x2 ++ stop_D6x3))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append stop_I6x0 stop_I6x1) (LevelN_append stop_I6x2 stop_I6x3))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 99 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[1,8,0,4,2,5,3,15,6,13,24,17,23,25,19,34],[18,31,32,29,21,33,28,49,39,36,76,444,14,35,41,481],[22,16,490,464,9,178,502,485,451,84,531,12,123,489,50,87],[470,47,514,187,319,512,524,463,450,491,528,483,468,452,77,37],[146,331,127,507,56,495,521,533,446,168,496,535,184,185,118,51],[363,465,304,303,230,515,289,280,103,73,449,448,494,137,92,479],[513,476,484,506,499,458,418,376,530,447,46,482,471,457,472,459],[529,107,537,517,82,466,296,288,74,467,461,53,43,439,61,436],[429,474,145,348,339,527,360,516,257,486,328,132,492,460,282,520],[122,102,79,519,182,96,454,441,420,498,440,518,526,443,532,522],[509,68,488,501,534,487,389,88,478,477,294,386,170,196,370,300],[161,503,505,344,497,318,44,188,272,383,341,410,220,95,133,510],[473,262,480,191,203,415,197,149,155,210,129,120,352,306,186,183],[148,55,253,250,307,166,364,141,493,252,308,295,7,380,285,349],[455,315,368,180,245,385,381,384,204,338,400,409,428,143,297,298],[158,213,403,387,243,391,340,456,110,105,511,442,359,281,117,62],[358,351,299,414,48,229,372,153,305,231,445,508,113,159,173,136],[151,126,139,109,114,525,504,382,140,412,411,394,277,421,241,362],[302,301,408,194,500,453,345,279,523,462,438,212,310,176,135,469],[240,402,390,536,475,130,271,128]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0x90628533b102b2d7,0x339146692731914d,0x692e975314c2d027,0x75310902e9753391,0x402b0d75310902db,0x462637a140277531,0x7731094625a73c91,0x4062d0d7531c0d02,0x4b073094062f9731,0x65314d2d02753148,0x7531801b6531800a,0xb140628531021cb9,0x773191402f973195,0x60d406275140d402,0x4062737a102e9631,0x731f2d4062731e2d,0x699289738b1d9062,0x3d753148c9927314,0x10902db8514a4020,0x3191406289853c9]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 99) (nx := stop_X6) (decH stop_P7 355 [0x303070d3023070d,0x17b41017d8590803,0x30203531014018b,0x4290d320280d3204,0xd2a0d9b204290d20,0x92b0d27942b0d2a0,0xd8a2d92d9c0d20d,0x492d0de0d8a28a2d,0x13131313132e0d9a,0xf0d1313109127d13,0x94194f94701d1974,0x11aba12a0911aaa1,0x7927927921d1611d,0xd792792792792792,0x41d1279d931d3237,0x1f941d1f91ba1c91,0x616151d57d16147d,0xb71d261dca6ca161,0xaabda77d67d2ca2a,0x87d3532ab81dda2c,0x1d297d0253535252,0x9020202020290209,0x4bb024bb42bb4202,0x9c1d3ab1da1d1912,0xd216cb161a7d1ea1,0x7d104492492492b7,0x329d1d29d1d2910c,0xe7d5940410d7d29,0x7ddb095904040704,0x5058b5e1d0eb70f,0x8d3520205050e1d,0xd202020803020202,0x4a04ad902d490f1,1098]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x2593a83140613d27,0xb297314806631406,0x1094062498514022,0x923d831ea4062783,0x814a406263140625,0x406278310940625a,0x27319094062731a9,0x50d14062730c1406,0x1ca02633c1406273,0x97314da69229737a,0x4a402297531ca024,0x2c26533b1bc02751,0x78a8314625a63146,0x31406279c8314062,0x1ca027314a0d0627,0x275333d14027536a,0x14062f985343d140,0x314da0229e0d8339,0x6b0628531bc09927,0x31094062b9831914]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 99) (nx := stop_X6) (decH stop_P7 282 [0x39639760939718d7,0x2dfb39593973912d,0x4040404028d032d2,0x40462d71d52d42d1,0x2026030238d3010,0xd0c59859859a9ba5,0x1082d05905a00972,0xd11c48d1519a2a75,0x2d821d6196761958,0xd4196ab2d68da2d9,0x2dfb1591c2d88d78,0x719a8d101098d143,0x8d42c19819878719,0x9293d2d35373294b,0x329329d2d293293a,0xe2d02020e2d329a9,0x3020303c8d32020,0x52f2d30303020803,0x8d603dd8d5205252,0x11a01a01a013c86e,0xd5ca914c391f8d39,0x19d1009d1faa9131,0xd525229d53535252,0x242349d57a565239,0x30930704a037a363,0x20f2d0113df9309,0x8464648590202]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0x1ca09927140622b6,0x98a8536a102e9753,0x36a1406273140625,0xb14062733b140627,0x6273c9109462735,0x3146289497370d14,0xb2297714da022977,0xa7314069b275409,0x3140253d73179062,0x8c249751fc402775,0x275cb1402775314,0x31480d62653163d4,0x402f0d751aa40277,0x3a753140273d7531,0x3140283d7310620a,0x940628514a00b265,0x27314062ac733910,0x109406283ba14da0,0x90d71094062773c9,3227746]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 99) (nx := stop_X6) (decH stop_P7 320 [0x202059d00b0100b,0x534353534369d402,0x89d53923d79d8153,0x5451443d5f95833d,0x4a5099d0fa56514,0x19119a9d50450505,0x981981811923d191,0x9701d197f0dea4c1,0x762af1d753db9d71,0x1410c9d1047aa19,0x10163d10163d7b1,0x949373d349329301,0x2d9d3234973d3130,0x12d6146091e9d149,0xb973c093d14183d,0xa7a32f9d3707093d,0xad28928924232793,0x3234202028928920,0xad340322ad1b21ad,0x32323104ad030303,0x3d326ad1c26c25ad,0xd2b3dc3da3db3d2a,0x1017ceb12020207a,0x202028ad307c107c,0x70551d20291d09ad,0x50d3d050d3d5a99b,0x93613d343434aad,0x9496c0d2a753d34,0xdaa7496a72c09bad,0x101010410101ca]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0x94062831096c4027,0x283140621c731910,0x40622b733c109406,0xb97753102ebb9731,0x6314062eb7517902,0x3b1402297534021a,0xd140271406259775,0xb75393d140275301,0x914a402753914022,0x25a837a109402753,0xcc109402753c9140,0xf977314062598983,0x831d90621b734062,0x1421a73109a94062,0x2773194062775339,0x31406274985c9140,0xb273109ea40628,0x7851402a3d6531aa,0x9140627833914062,0x531480fa731]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 99) (nx := stop_X6) (decH stop_P7 341 [0x6191601651091dad,0xad1f3d16ab2de3d7,0x104dfadf3d81418e,0xb192c3a11d1914,0x428c2428c42100b1,0x9214d8926c2428c2,0x924d28914d6c8928,0x34d10bd24d14db15,0xe902bd51bd0e914,0x3913030303bd0303,0x19c3986391399c16,0xac1691b99c1391b9,0xa25bd254d44d24bd,0x32427bd326bd54d8,0x3020208bd20267a,0x3023030309bd206,0xbd7097657abd0803,0xcbd0602b2a37376b,0x9719761971976197,0xbc5064d09dbd990,0x74d16916169174d1,0x410ccac169184d69,0xc3d5765fbd10ebd0,0xda4d94d80d32e923,0xb4d6ac98669169b4,0xdcc969c9169c4d69,0x20cd2c1dece4dd4d,0x1516492492aa1949,0xd2f4d8598598641b,0x102020202f4d505,0xc913afafc184d151,0xcd26464cc96a15d1,0x225d62cd00dda201,0xd35dda23cd00d62d,512]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0x9062733914062598,0x319140623a831ea7,0xd062731406229f98,0x7310d14062731411,0xb1406273121d4062,0x2b978537b148073f,0x8314da09b2731406,0xc06273c9cc109402,0x2756a140277314d,0x4d9062598531b3d4,0x277531c3d402731,0x73145c06273d3d14,0x4a40627314e3d062,0x7c833b31d1402731,0x31aa406273140627,0x6a1402753102e977,0x6283141d4062737a,0x6259d0d831914790,0x92753102f3d63140,0x31ca06263397a146]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 99) (nx := stop_X6) (decH stop_P7 345 [0x43d45d0bc095f905,0x70455d0404cd0409,0x94859810d0c5a090,0x775d5cd65d094040,0x96985d696cdcc0bc,0x40707cd65d1991b,0x720d5905a0408cd4,0x55dacd9cd495d5a0,0xb5d14141820da5d1,0x4b2bcd3b42d46462,0xdcd4b20ccd23bc5d,0xd13189868963b63b,0x3ba16131313131ec,0x40fcd04b949602d1,0x230fb095922d010d,0x20321ddfa20dd323,0xdb395902020202dd,0x52523dd034d39590,0x3131313132535352,0xdd51310913179131,0x57464d59950985d4,0x95c1995c5dd74509,0x93296dd291082d19,0x7a32932903d32932,0x9a5707dd40511b53,0x232323232323231c,0xc4dfc3232328dd23,0x90add35353439dd2,0x4da5d72d5a07bdd5,0x9ec8598cdd20d590,0xd5d03969998bc99,0x9329ddd429020d5d,0xa4edd329329a4d32,0x1445d10100a140]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 31 [0x140628a8316b0626,0x22975314021a7319,0x5ba4022977314669,0x1421a631910629a7,0x204d714062297753,0x731406220d731406,0x421a49731406230d,0xc2731ea0623a7531,0x531480ab75317902,0x414d027316c40277,0xd831914062298531,0x629a63191406224,0x98063140259f9731,0x62731062e96531a,0xa73ba1406273cb14,0x34d1406273140628,0x48bb065310251d63,0xb062714790627731,203030]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 99) (nx := stop_X6) (decH stop_P7 367 [0x9fdd8145b45b4e5d,0x20e9c9ea06df5d13,0x94d7b02020e9020,0x16d0104a91416d02,0x3249326d3101a910,0xcb06b0a06b49326d,0x6dd9b1de4da2dcb,0x4904912e926062e9,0x9149094936d09491,0x6d1ccdc0936d4914,0x56d046d0ed095904,0x4d59a066d1056d10,0x21ed025066d4044,0xc2d405b04076d202,0x2b092b02ed7076d0,0x4b230d2630d2b3c0,0x30d40d52d286d40d,0x516a6d240d96d4b2,0xd1491091a6d10161,0xd4ed20202020203e,0xdc04009409483db6,0xd06b06b85980a10d,0x396161b9115dd9e3,0x6ed50dac1615ed61,0xed625d61d86db5d2,0x6d06205d50d250d7,0x108edfc59b0c6d0c,0x9ed401ba94141010,0x93a09175db6dd6d,0x1991e6da94141414,0xea3941bed8aed199,0x6d39ced199e6d33d,0xb9396396b939139d,0xf6d239998391b939,0x290292ebded2f6d2,0xd81d96dc5d07d60d,0x107d2960d2960d35,0xc0c195d09eed8918,0xa010100ae5d189e,0x5d1a1dd4d92d05b1,15]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := ((stop_D7x0 ++ (stop_D7x1 ++ stop_D7x2)) ++ (stop_D7x3 ++ (stop_D7x4 ++ stop_D7x5)))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append stop_I7x0 (LevelN_append stop_I7x1 stop_I7x2)) (LevelN_append stop_I7x3 (LevelN_append stop_I7x4 stop_I7x5)))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 191 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[0,1,2,4,3,9,8,7,6,14,21,27,5,26,10,12],[37,40,22,15,62,24,13,30,60,20,11,54,44,83,31,45],[69,99,474,85,18,36,533,17,43,367,98,459,164,47,75,46],[111,90,551,48,34,101,502,576,520,560,106,430,498,451,35,292],[446,401,70,100,487,165,606,325,324,541,564,580,466,441,529,91],[602,86,470,33,624,53,556,475,269,555,465,29,512,347,628,377],[283,434,526,516,42,55,426,559,227,64,544,480,228,81,156,388],[366,95,112,354,207,326,443,505,97,462,518,425,424,332,540,539],[519,138,619,570,452,554,78,488,587,437,528,455,456,562,590,523],[622,623,275,105,542,419,68,585,495,485,621,444,591,603,514,513],[59,473,511,534,608,94,447,508,530,108,567,598,507,504,393,467],[531,577,486,535,614,72,616,440,569,594,536,481,565,558,561,532],[510,448,479,449,491,270,582,223,589,265,572,109,574,503,433,167],[407,16,373,553,460,113,317,609,144,522,490,478,254,483,494,193],[131,23,472,545,150,482,611,543,427,89,330,457,605,597,601,548],[278,80,71,235,316,461,311,615,549,404,273,626,242,493,476,287],[217,568,41,93,592,620,221,537,596,423,361,369,379,550,200,110],[398,177,515,350,431,612,233,198,218,327,334,333,337,497,571,405],[290,496,521,422,312,413,397,284,374,442,499,309,342,192,501,629],[599,617,604,618,458,509,600,251,538,484,124,104,464,50,224,266],[201,263,454,293,346,524,525,199,546,117,205,517,222,477,595,625],[506,471,579,320,557,500,260,236,395,581,248,583,314,417,274,202],[586,492,226,162,463,607,593,152,399,121,375,575,613,453,566,627],[321,169,261,258,468,219,450,584,114,286,125,573,357,547,335,489],[439,588,215,322,563,416,435,469,445,578,552,119,329,610,25,355],[353,214,527,237,276,234]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x9102e97314062b97,0x7498531fc4027533,0x5371d14027531402,0x4022b7531d902b97,0x9853cb1402498531,0x4062f975314023a4,0xb20a75314a402731,0x753100b21b753100,0x3cb14027531aa402,0x402eb753ba140275,0x2753147902498531,0x3391ca02753145c0,0x391402853102e965,0xb27514022977538b,0x531402b978314060,0x699275339140278,0xa026339140627314,0xa85314229897531c,0xda02297531409923,788]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 191) (nx := stop_X7) (decH stop_P8 710 [0x4242424242424242,0xdddb8282421dd242,0xd2d28a25928a2eb2,0x3d1b2f2de2d21b31,0x22a204dd2723dd20,0x432a41413d2a421,0x333dfb303023d353,0x3023d03030303030,0x21010101033d0c30,0x3d21243d2727243d,0xa00a040e90108105,0x4a063d4a9a040e94,0x1311c131031011c1,0x10107102c1017013,0x102c01073d102c0,0x2623c462b0983d01,0x6d94c60962686264,0x965c0983d5dd6d9,0x3d6463c468693d2b,0x70d3dc3db3d6868a,0xf3daae3d0105010,0xd14d01004d0aa0aa,0xdd0101010124d004,0xd77dd01010134d06,0x4d6c5f953153f944,0x91a7c8dd31a37f95,0x11c16c64df96c7f,0x108c74d12912903,0x8c10fb2953291291,0x2902292029c8c129,0x7ba27ba020284d3a,0x4d03a293a2923a29,0x53d094da4d020409,0xdd31c4d10b4da4d2,0x4d31316917169319,0xadd313131313131c,0x4d0e4dd4d50500a0,0x2ca0bc27202ac20d,0x18a78a05dca20f4d,0x25d15d1b5151518a,0x31bdd6911b35df2d,0x3169313169169131,0x5a13181369316931,0x5a013cc013e99a0,0x45d305a0cc3bd901,0xa05a0cc65d3b055d,0xd175d13b0dc3b035,0xd1d9a5d95d175d85,0x27907906121212b5,0x79fc020790204ec0,0xfc7913d0790790ec,0xfceb5a0790ec079,0x530430303030300d,0xd10d3030cdd03030,0x3020d303035d30c5,0x5de5d1ddd1d5dc5d,0x2edd8918930d189f,0x6d206d23c46a426a,0x6d24b40d216d4b40,0x6d210d4b50d415d2,0xd0bcac0590ac24b3,0x50ca0ca026dca546,0x56d0fdd05050500a,0x6d1066d10100ed10,0x2d9260d201010105,0x96d260d28986d76d,0x65d892891ed34289]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x40692298316c4026,0x27531409b2298531,0x3109406273191406,0xd02897531d9021b7,0x26314d9062731400,0x3140277c831400d0,0x140275310d140275,0x92753148c02753fb,0x8314062497314066,0x2290a853109a9402,0xd75314029c753140,0x1406289753140281,0x220d75147902773,0x9753140230d75314,0x4022949853146922,0x2753140d4027531,0x3140620a7531491d,0x6928973140621b7,0x597314062a1d7534,3227746]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 191) (nx := stop_X7) (decH stop_P8 693 [0x51515199199172ed,0xeda6d14141414751,0xb4121029025bb6d3,0xd101019a0290105,0x23029380d30c6d7,0x80d03086d6b36b3,0x20303039a0290303,0x916a0914ed155d0,0x90d6a90d16a12b2b,0xdf6d1e6dd6da0d12,0xd128ed17ed6ed25e,0xd17d1a0d07daed9e,0xedbed47d37da0d27,0x7da919eedb0ddedc,0x90fdfedc0da9c0d5,0x3da9c0d27d17d4ca,0xd267d4dbd0da919b,0x9b7da7d497d87d77,0x92a919e0d50da92a,0xdada19a98a92a98a,0x10c7df0d070c7d0,0xc507b0f0d001df0d,0xd22fd21fd057b505,0x6868e6d624fd283f,0xd11db4d219282d7d,0x504500999097b601,0xfd349300905047b4,0x30303e7dfb349305,0x7df7d3030ba03030,0x18d08d010506fd0e,0x8d04020207fd08d0,0x58fd528d059038d2,0x5750515066d73d50,0x105991509ea509fd,0x89151afd1010ea10,0xd1670d40d48d63d1,0x158d74d121d12158,0x90c21de0d121d31d,0xd0d01390b90bfd0b,0xdb9cfd0b90b9041d,0x20dfd2041d0a6d41,0xd21e3d00a01068d0,0x1010101812101068,0x22925927278d2010,0x920278d209299249,0x101014988d088d04,0x8d20101010919910,0x98de4d2d92426a29,0x2a8d646490d625c2,0x8d0efd070630d31d,0xc8d019051d1900db,0x1d040c8d61d02040,0x70543d8d61d0b5d6,0x7d8d71dffd307c3,0x7e8d71d30350353,0x6d402905b71d000e,0x181d102905b096dc,0x131381d313131310,0xe595313181d1413,0x695595595f955951,0xf959915095f920e5,0x2030e2f9ea169b8d,0x9d1f8d1099009020,0xd29df3d1191219d0,0xd139d16a1d91d1f8,0x901d139d11959d49,0x9d101010101b1d01,0x12169d1212121216,0xe289d1240e1979d6,0xb0d70e60e89d4c50,0x993d0911979d180e,0x9d1d7d19a8d16d11,0xa9d191199]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0xb1d40273140623a7,0x4985340289497531,0x3c91402753109402,0x2b97531094025a85,0x5314c1d027531790,0x4069285339146927,0x5339140249853391,0x4099285314992897,0x27530c14027533b1,0x4d9099285350d140,0x27531d1d4027531,0x3914020a853160d4,0x7c7533914021b853,0x538b1d9027531402,0x406277531402e1d7,0x2897531499692731,0x531020a3a7533914,0xea40627510940277,0x4062738b14062731,0x53396a1402831a9]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 191) (nx := stop_X7) (decH stop_P8 558 [0xd219282890e2b9d2,0x6d6d9d2c1d2b9dc9,0xe2691d299d6868f,0x121e9d210401020a,0xd3493693f9d317a2,0x1de0d693453f9dd1,0xad23293d1d3693d,0x259287dc92c921a2,0x9c92e1dc942c927,0x8bf1d059b08bc92,0xf1d0a7df1d97d9b,0x1ad2722a26921ad2,0x816900d2a22a2ad2,0xe002d010101012a,0xd14adab01d2d3adb,0xad0149015ad50102,0x4010101ab40d1016,0x2317ad1311a17ad1,0x4901413131bc311a,0x19ad139101508ad0,0x31310313112d3103,0x2040d0e14131c0e,0x10e0ec1d0c9dc1d,0xaad07049daad0501,0x10710101e010f0e1,0x9511e59510101010,0x1e51505595595055,0xea105991509ea502,0xd05010507031e010,0x10dad0bad0cadba,0xdad01fad0490ead2,0x181201010101010,0x1041e0101010101,0x4910bd1813010101,0x51e1291010bd1291,0x1bd2bd011d1bd070,0x1e21212121212121,0x1e6bb3bd10691216,0xd264f7dbbb0d81e7,0xa19626868626464b,0x37d6bb5bd6193bdd,0xd6a9d19c3d6bb47d,0x1d6dc190c10deb22,0x1010d91010da195,0x5050506bd06bd01,0x32d07bd01032d2bd,0x1e19091d7bd032d0,0xd1a1e10da19e1d09,0xbdd1ec1eb1e8bdd9,0x1e1e15bd9bd57d19,0x1f1e119118d6211d,0x1d954de8dcad102e,0x39339abd22d39d0d,0x3e2df4d23393390,0xbdfa239239339339,11]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x92ac853140992898,0x265314806531409,0x98314da026314f1d,0x4002d27538b14022,0x12d27514022b6531,0xd27514a402653140,0x3140279c85314022,0x99285370d140275,0x7314790627533914,0x24cb975332d1402,0x4027536a14027531,0x753140242d7533b1,0x1480d027531402ac,0x90d7531452d02753,0x531462d027531402,0x9402851406922b7,0x83397a1402753391,0x4022985314028949,0x285314021c753ba1,0x53c910940]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 191) (nx := stop_X7) (decH stop_P8 634 [0x9410101049108ad0,0x1201010101013913,0x101049303012e30d,0x2d01010103013910,0x40420cbd5942d44,0x59042d59085d52d2,0x52d52e42e32e22e0,0x52d034d24d59062e,0x45059009990972e,0xd9098960d0090504,0x3898282098924242,0x10101813101082e,0x1212192e21210101,0x1e9106912121212,0xa48d106ad1e94a9a,0x10101a2e14a10104,0xfadb2e0114d7d3d0,0x1c2e1aa0729daa01,0xdbd3293010101e90,0x3c920d3293d2e030,0xd0303030303e2ec9,0x40f2e0c94bd30db,0x2d059095d62d0402,0x39103e2139162d06,0x9139103913910391,0x19213e14139146d3,0x9a907d88bd2823e2,0x19a1d219ebd38d21,0x10727233e251d192,0x1010421242043e24,0xd10153e121212fbd,0xa2490490349020ab,0x9fa49730739036df,0xdfa249fa20d49434,0x2d4904901490109a,0x5963e01010e5d0b1,0xb4910b49773e101,0xcd00b0983e0b49,0x1cd0500cd0909905,0xcd0401cd2cd04050,0x2193e2121210f5d2,0x9121212121709d1,0x1017101010101991,0xd040203cd0199109,0xd0a5d72d0403cd72,0x1b3e00a010a3e172,0xc3e101010e900a0,0x5d3082d50d030439,0xcd82d303082d0292,0x403d05d4ad292d24,0xbbd3cb3ab2343ab3,0x10107a15ad012cb2,0x50107a41010107a0,0x3239c310d3e31d10,0x3239c76d3a33a30,0x3a3430a45d32323,0x5cd6cd07040205cd,0xad0ebd6cd022ad0,0xee3e077dc967d9b0,0x904e0c9e1d049bf3,5356]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 21 [0x42894973140624c7,0x2975140992297531,0x531a940278314062,0x4069275314072d27,0x5314d902498582d1,0x1402c27531409b27,0x25a75314092d2753,0x7531469249753140,0x9402497533940692,0x2a2d737a14026533,0x75314a0d02753140,0xa900b2753179020a,0x53109402b98531]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 191) (nx := stop_X7) (decH stop_P8 337 [0x2121212124e12121,0x44e06212134e2121,0xd1207a010507a3ad,0x21212d17cd21217c,0xd899cd84d2d928cd,0x289a3dd6d42d928c,0x901acddc8928970d,0xacd079a2d07c7903,0x790a2d22d54e0790,0xb6da2d7964d0790,0x1074e010e901064e,0xd010bcd101010e90,0x1010bcd0101071ea,0xe90405080d01010,0x184e109cd6b0506b,0xcd19d1094e101015,0x18b1010101a4e10c,0x7d12911a18b12915,0x210101010b1d129b,0x1b1d2121e9d2102d,0x92d4292d12133932,0x8282cb2409990924,0x9d5dcb4cd098282,0x4e21212121212121,0xc4e1ba1aba1a121b,0x59ddcd010701050,0x2d00accd0ecd0dcd,0x2d0a1db2d010ecdb,0xbd1fcdcbd1fcd10b,0xb900ddb91044d10f,0xdd0b9c2db90b920,0x9020c2ddb0420b90,797963]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := ((stop_D8x0 ++ stop_D8x1) ++ (stop_D8x2 ++ (stop_D8x3 ++ stop_D8x4)))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append stop_I8x0 stop_I8x1) (LevelN_append stop_I8x2 (LevelN_append stop_I8x3 stop_I8x4)))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 149 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[0,10,7,1,2,20,21,12,9,121,569,255,530,65,528,500],[108,579,66,291,513,581,27,26,45,396,209,104,267,554,488,259],[523,119,58,67,54,336,3,572,432,378,460,540,532,524,323,551],[567,392,472,494,495,468,570,487,461,264,447,469,503,529,225,571],[463,464,442,526,491,586,533,60,486,462,439,484,466,485,490,465],[478,498,549,499,475,509,456,585,563,505,568,535,514,356,444,587],[512,580,511,527,574,506,548,521,522,561,81,450,451,518,216,208],[476,313,543,489,481,443,559,510,538,564,454,473,575,470,539,483],[541,516,480,497,546,545,406,520,493,452,471,163,14,531,501,474],[448,502,206,496,525,482,565,457,477,479,550,504,441,573,560,445],[542,446,453,458,467,440,459,534,552,562,582,537,547,558,492,371],[515,553,536,555,556,576,449,544,557,577,517,584,239,519,583,455],[232,566,507,508,578]]
def stop_D9 : List (List Nat) := decS stop_W 19 [0x14024c7538b14027,0x23a753140229753,0x4027531402775314,0x90273140626531a9,0x9753140289753147,0x531406927531402b,0x3914027531402497,0x9927531400b2753,0x1b75314020a75314,0x75314d9027531402,0x53109402]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 149) (nx := stop_X8) (decH stop_P9 604 [0xa2d292d031b0282d,0x23a014b23b3a2b03,0xc2d1215b13a25b2d,0xf2d09109e2d15d2d,0x7b0980303806b15b,0x41424241458b0901,0x33d23d5a13d03d4a,0x9b48b53d43d29195,0x2b4db29195cbbbab,0x3d10c129fb5295eb,0x10c6a83d151273d6,0x4c13c6a402c1c40,0xb3da3d07a93d5c6a,0xc3961020201c3d5a,0xacfb69c8c7c6c05,0x83831cc2d3d396bc,0xdf3de3d2dc8a8383,0x6cecfc14d8a2ec04,0xd54d44d34d624d8a,0xddc00d84d674d64,0xd50d40d30d20d7b1,0xd80d3c3b70ddb60,0xa4d194dacb0da0d9,0x190d6d0d47c0db4d,0xbc616e0d16d4dc4d,0x102020109a594490,0x9e4d05054a0aa690,0x94690404905df4d7,0x31d21d11d01df0d5,0x279079050d79cb40,0xd2ba25d15d21241d,0x4da4da6b241dca35,0xd51d210dca4bada,0x893aa0ca7cba61dc,0x496901020201099,0xd65d55d050545dea,0x991d81d71d30a975,0xda9ab9b0a1d36908,0x3aa89399a90a9020,0x7a39ac9b91323231,0x989399fa95d85dd9,0xbbd911d01df0dc9b,0xd9d0d1c3b1d40dfa,0x71d49afa9cd9c1d3,0x594959c9b991d81d,0xd1b430df94e94d1d,0xd241424b5da5d1e1,0x9b9f9f1de94d5dc5,0xde5df98ce902dc99,0x16d06df95a4e94f5,0x6d12112d26d112d1,0x40cc10b56d1546d3,0x2d22d100d0b40303,0x13232313566d0b03,0x6d96d7a86d76dea3,0x21dd1da1d30a195a,0xc342d60d0a19531d,0xdb6d252d20a50a52,0x2d1ae6dd6d2521c6,0xaeb0303e1d022d25,0x21a01ae0d4c280d1,0x27d17d07df6d262d,0xd60f1d332d262d6,0x57d47d137d672d2a,0xd2a4042db1d4051d,0xd4b12a67d1512170,0x61dfc777d2a02a72,0x4ab7da7d97d87dea,0x172717b0d6c1d02d,0x39396727]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 19 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[20,22,42,452,444,448,440,449,451,450,447,453,441,445,456,439],[442,454,446,455,457,443]]
def stop_D10 : List (List Nat) := decS stop_W 1 [87113766]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 19) (nx := stop_X9) (decH stop_P10 26 [0x3902919098765432,0xa909989796959491,29952913]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 3613613138616707584
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 18) (p1 := 26) (p2 := 27) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130071__k13
theorem PEqualNP.Outside.V_meta_130071__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3613613138616707584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3613613138616707584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130071__k13.upper, PEqualNP.Outside.V_meta_130071__k13.lower⟩
