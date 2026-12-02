import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130495__k13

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

def s1_T : Nat := 0x2e2e2e2e2e2e2e2e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P2 : List (List Nat) := []
def s1_D2 : List (List Nat) := decS s1_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 0) (nx := []) (decH s1_P2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_I2 (by decide +kernel)
def s2_T : Nat := 0x8e8e8e8e8e8e8e8e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,128]
def s2_QM : List Nat := [1,16,32,64]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P3 : List (List Nat) := []
def s2_D3 : List (List Nat) := decS s2_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep_fast (nl := 0) (nx := []) (decH s2_P3 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_I3 (by decide +kernel)
def s3_T : Nat := 0x808e808e808e808e
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xcccccccccccccccc,3,[3,2,0],true),(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s3_y0 : SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_y1 : SliceProp true s3_R s3_T (0xcccccccccccccccc,3,[3,2,0],true) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_y2 : SliceProp true s3_R s3_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_y0,s3_y1,s3_y2,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,7,15],[0,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,128,32768]
def s3_QM : List Nat := [1,16,32,64,256,512,1024,2048,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfff0fff0fff0fff0,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0c0c0c0c,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2,0x8888888888888888,0xffa0ffa0ffa0ffa0,0xffc0ffc0ffc0ffc0]]
def s3_P2 : List (List Nat) := []
def s3_D2 : List (List Nat) := decS s3_W 2 [0x4119340903]
set_option maxHeartbeats 0 in
theorem s3_I2 : LevelN true s3_T 2 s3_D2 := levelStep_fast (nl := 0) (nx := []) (decH s3_P2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_X2 := toC16 s3_D2
set_option maxHeartbeats 0 in
theorem s3_N2 : 2 = s3_D2.length := by decide +kernel
def s3_P3 : List (List Nat) := [[3,4]]
def s3_D3 : List (List Nat) := decS s3_W 8 [0x4150439210441064,0x1194492104320904,0x410844107432]
set_option maxHeartbeats 0 in
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := levelStep_fast (nl := 2) (nx := s3_X2) (decH s3_P3 3 [1]) s3_cfg s3_I2 s3_N2 rfl (by decide +kernel)
def s3_X3 := toC16 s3_D3
set_option maxHeartbeats 0 in
theorem s3_N3 : 8 = s3_D3.length := by decide +kernel
def s3_P4 : List (List Nat) := [[2,5,3,9,10,7,0,8,4,1,6]]
def s3_D4 : List (List Nat) := decS s3_W 6 [0x653210295321505,0x4321085321075321,16912]
set_option maxHeartbeats 0 in
theorem s3_I4 : LevelN true s3_T 4 s3_D4 := levelStep_fast (nl := 8) (nx := s3_X3) (decH s3_P4 17 [0x4341909308276105,33]) s3_cfg s3_I3 s3_N3 rfl (by decide +kernel)
def s3_X4 := toC16 s3_D4
set_option maxHeartbeats 0 in
theorem s3_N4 : 6 = s3_D4.length := by decide +kernel
def s3_P5 : List (List Nat) := [[0,1,2,4,6,7,3,5,8]]
def s3_D5 : List (List Nat) := decS s3_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s3_I5 : LevelN true s3_T 5 s3_D5 := levelStep_fast (nl := 6) (nx := s3_X4) (decH s3_P5 12 [0x827162540103]) s3_cfg s3_I4 s3_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_I5 (by decide +kernel)
def s4_T : Nat := 0x8fe08fe08fe08fe
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s4_y0 : SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_y0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,6,7,11],[0,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,64,128,2048]
def s4_QM : List Nat := [1,256,512,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x8888888888888888,0xeeeeeeeeeeeeeeee,0x2222222222222222,0x4444444444444444,0xaa00aa00aa00aa00,0xaa00aa00aa00aa,0xffccffccffccffcc,0x3300330033003300,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xffaaffaaffaaffaa,0x5500550055005500],[0xf0faf0faf0faf0fa,0xf2f2f2f2f2f2f2f2,0xcc44cc44cc44cc44,0xaa22aa22aa22aa22,0xddccddccddccddcc,0xf3f0f3f0f3f0f3f0,0xcceecceecceeccee,0xbbaabbaabbaabbaa,0x88cc88cc88cc88cc,0xaaeeaaeeaaeeaaee,0x88aa88aa88aa88aa,0xf5f0f5f0f5f0f5f0,0xf0fcf0fcf0fcf0fc,0xf4f4f4f4f4f4f4f4]]
def s4_P3 : List (List Nat) := []
def s4_D3 : List (List Nat) := decS s4_W 15 [0x3544089214079214,0x914032a940399140,0x403d9140c921403b,0x320a4031f94032e9,0x21402a2140321a40,0x4a21403a]
set_option maxHeartbeats 0 in
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := levelStep_fast (nl := 0) (nx := []) (decH s4_P3 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_X3 := toC16 s4_D3
set_option maxHeartbeats 0 in
theorem s4_N3 : 15 = s4_D3.length := by decide +kernel
def s4_P4 : List (List Nat) := [[3,2,0,15,8,4,1,9,12,7,11,5,14,6,10,13]]
def s4_D4 : List (List Nat) := decS s4_W 12 [0x2165035215032145,0x9503218503217503,0x1295190321503210,0x3214950323915032,0x32169559032150]
set_option maxHeartbeats 0 in
theorem s4_I4 : LevelN true s4_T 4 s4_D4 := levelStep_fast (nl := 15) (nx := s4_X3) (decH s4_P4 16 [0x9291909876543210,0x6959493]) s4_cfg s4_I3 s4_N3 rfl (by decide +kernel)
def s4_X4 := toC16 s4_D4
set_option maxHeartbeats 0 in
theorem s4_N4 : 12 = s4_D4.length := by decide +kernel
def s4_P5 : List (List Nat) := [[1,2,3,4,0,5,11,6,12,9,7,10,8]]
def s4_D5 : List (List Nat) := decS s4_W 1 [12820]
set_option maxHeartbeats 0 in
theorem s4_I5 : LevelN true s4_T 5 s4_D5 := levelStep_fast (nl := 12) (nx := s4_X4) (decH s4_P5 13 [0x9291909876543210,3]) s4_cfg s4_I4 s4_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_I5 (by decide +kernel)
def s5_T : Nat := 0x1818181818181818
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16]
def s5_QM : List Nat := [1,2,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a,0x5050505050505050,0x3030303030303030,0xc0c0c0c0c0c0c0c,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c0,0x2222222222222222,0x4444444444444444,0xecececececececec],[0xa8a8a8a8a8a8a8a8,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xb0b0b0b0b0b0b0b0,0xc8c8c8c8c8c8c8c8,0xeaeaeaeaeaeaeaea,0x4c4c4c4c4c4c4c4c,0x2a2a2a2a2a2a2a2a,0xf4f4f4f4f4f4f4f4,0x3232323232323232,0x5454545454545454]]
def s5_P2 : List (List Nat) := []
def s5_D2 : List (List Nat) := decS s5_W 15 [0x3891032179326903,0x9031a90305639910,0x1e9320d932c9132b,0x211a3200a3f91032,0x14332873]
set_option maxHeartbeats 0 in
theorem s5_I2 : LevelN true s5_T 2 s5_D2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_X2 := toC16 s5_D2
set_option maxHeartbeats 0 in
theorem s5_N2 : 15 = s5_D2.length := by decide +kernel
def s5_P3 : List (List Nat) := [[14,4,13,0,8,6,11,1,12,7,9,2,3,10,5]]
def s5_D3 : List (List Nat) := decS s5_W 12 [0x2104421034210094,0x9210421054192104,0x1074210642139042,0x594210494281042,33]
set_option maxHeartbeats 0 in
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := levelStep_fast (nl := 15) (nx := s5_X2) (decH s5_P3 18 [0x2211909871650043,0x59493929]) s5_cfg s5_I2 s5_N2 rfl (by decide +kernel)
def s5_X3 := toC16 s5_D3
set_option maxHeartbeats 0 in
theorem s5_N3 : 12 = s5_D3.length := by decide +kernel
def s5_P4 : List (List Nat) := [[8,9,10,11,0,3,1,2,6,5,7,4]]
def s5_D4 : List (List Nat) := decS s5_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := levelStep_fast (nl := 12) (nx := s5_X3) (decH s5_P4 12 [0x291909876543210]) s5_cfg s5_I3 s5_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_I4 (by decide +kernel)
def s6_T : Nat := 0x7a207a207a207a2
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s6_y0 : SliceProp true s6_R s6_T (0xcccccccccccccccc,5,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_y0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,32,128,256,512,1024]
def s6_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s6_P5 : List (List Nat) := [[0]]
def s6_D5 : List (List Nat) := decS s6_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s6_I5 : LevelN true s6_T 5 s6_D5 := levelStep_fast (nl := 0) (nx := []) (decH s6_P5 1 [0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_I5 (by decide +kernel)
def s7_T : Nat := 0x88ba88ba88ba88ba
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,128,2048,32768]
def s7_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s7_P3 : List (List Nat) := []
def s7_D3 : List (List Nat) := decS s7_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_I3 (by decide +kernel)
def s8_T : Nat := 0xacacacacacacacac
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128]
def s8_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s8_P2 : List (List Nat) := []
def s8_D2 : List (List Nat) := decS s8_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s8_I2 : LevelN true s8_T 2 s8_D2 := levelStep_fast (nl := 0) (nx := []) (decH s8_P2 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_I2 (by decide +kernel)
def s9_T : Nat := 0xaac0aac0aac0aac0
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s9_y0 : SliceProp true s9_R s9_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_y0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [64,128,512,2048,8192,32768]
def s9_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P3 : List (List Nat) := [[0]]
def s9_D3 : List (List Nat) := decS s9_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P3 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_I3 (by decide +kernel)
def s10_T : Nat := 0xaac0ff54aac0ff54
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xff00ff00ff00ff,6,[1,2,4,0],false),(0x5555555555555555,6,[1,2,3,4],false),(0xc0c0c0c0c0c0c0c0,5,[3,4,0],true),(0xcccccccccccccccc,6,[4,2,3,0],true),(0x3333333333333333,4,[3,0,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xf0f00000f0f00000,3,[0,1,3],false),(0xf0f0f0f0f0f0f0f,4,[3,0,1,4],false),(0xf000f000f000f0,3,[0,4,1],true),(0xcccc0000cccc0000,3,[0,2,3],false),(0xcc00cc00cc00cc,3,[0,4,2],true),(0x55005500550055,4,[1,2,4],false),(0x3030303030303030,3,[4,0,3],true),(0xc0c0c0c0c0c0c0c,3,[4,0,3],true)]
set_option maxHeartbeats 0 in
theorem s10_y0 : SliceProp true s10_R s10_T (0xff00ff00ff00ff,6,[1,2,4,0],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y1 : SliceProp true s10_R s10_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y2 : SliceProp true s10_R s10_T (0xc0c0c0c0c0c0c0c0,5,[3,4,0],true) := mkSlice (w := 6) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y3 : SliceProp true s10_R s10_T (0xcccccccccccccccc,6,[4,2,3,0],true) := mkSlice (w := 2) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y4 : SliceProp true s10_R s10_T (0x3333333333333333,4,[3,0,2,4],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y5 : SliceProp true s10_R s10_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y6 : SliceProp true s10_R s10_T (0xf0f00000f0f00000,3,[0,1,3],false) := mkSlice (w := 20) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y7 : SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f,4,[3,0,1,4],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y8 : SliceProp true s10_R s10_T (0xf000f000f000f0,3,[0,4,1],true) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y9 : SliceProp true s10_R s10_T (0xcccc0000cccc0000,3,[0,2,3],false) := mkSlice (w := 18) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y10 : SliceProp true s10_R s10_T (0xcc00cc00cc00cc,3,[0,4,2],true) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y11 : SliceProp true s10_R s10_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y12 : SliceProp true s10_R s10_T (0x3030303030303030,3,[4,0,3],true) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y13 : SliceProp true s10_R s10_T (0xc0c0c0c0c0c0c0c,3,[4,0,3],true) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_y0,s10_y1,s10_y2,s10_y3,s10_y4,s10_y5,s10_y6,s10_y7,s10_y8,s10_y9,s10_y10,s10_y11,s10_y12,s10_y13,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(9,[]),(11,[]),(4,[]),(7,[]),(2,[]),(8,[]),(10,[]),(1,[]),(12,[]),(5,[]),(0,[]),(13,[]),(2,[(2,1,2)]),(3,[]),(2,[(0,0,1)]),(0,[(1,2,3)]),(2,[(3,0,1)]),(2,[(1,1,2)]),(2,[(3,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2),(3,4,1)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(2,[(3,0,1),(1,3,2)]),(2,[(0,1,2)]),(1,[(0,0,3)]),(0,[(2,1,2),(3,4,0)]),(0,[(2,0,3)]),(1,[(2,1,3)]),(1,[(2,1,3),(3,4,0)]),(1,[(2,0,3)]),(1,[(2,0,3),(3,4,1)]),(3,[(2,0,2)]),(2,[(1,0,2)]),(1,[(0,1,3)]),(1,[(1,0,2),(2,1,2)]),(1,[(2,0,2)]),(1,[(1,0,2)]),(1,[(3,0,3)]),(2,[(1,0,1)]),(0,[(0,0,2),(1,4,3)]),(1,[(1,0,3)]),(2,[(3,0,1),(3,3,2)]),(1,[(2,1,3),(1,4,2)]),(3,[(2,0,2),(3,4,3)]),(2,[(1,1,2),(2,3,0)]),(2,[(2,0,2)]),(2,[(3,1,2)]),(0,[(0,0,1)]),(1,[(3,1,3)]),(0,[(1,2,3),(2,1,2)]),(0,[(1,2,3),(2,1,2),(3,5,0)]),(0,[(1,2,3),(0,1,2)]),(3,[(0,0,3)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1]],[2,4,6,8,9,10,11,12,13,14,15,22,23,25,27,29,31],[0,1,3,5,7,16,17,18,19,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,16,64,256,512,1024,2048,4096,8192,16384,32768,4194304,8388608,33554432,0x8000000,0x20000000,0x80000000]
def s10_QM : List Nat := [1,2,8,32,128,65536,131072,262144,524288,1048576,2097152,16777216,67108864,0x10000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 55 55 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xcc00cc00cc00cc,0x5555000055550000,0xf000f000f000f0,0xffffaaaaffffaaaa,0xff000000ff0000,0xaaffaaaaaaffaaaa,0xf0f00000f0f0,0xf0f00000f0f00000,0x4444444444444444,0xcccc0000cccc0000,0xff00fff0ff00fff0],[0xff44ff44ff44ff44,0xffaaffaaffaaffaa,0xffffff00ffffff00,0xff55ff00ff55ff00,0xcccc0000cccc,0xcccc0c0ccccc0c0c,0xc0f0f000c0f0f0,0xaaeeaaeeaaeeaaee,0xf0000000f00000,0xaaaafafaaaaafafa,0xcc000000cc0000,0xc000c000c000c0,0xff330000ff330000,0xf0f03030f0f03030,0xaa00aaaaaa00aaaa,0x55000000550000],[0xcc000000cc,0xcc000c00cc000c,0x44004400440044,0xff00aa00ff00aa,0xffff00ccffff00cc,0xcc00cccccc00cccc,0xffff4444ffff4444,0xbbbb0000bbbb0000,0xf0f0f030f0f0f030,0xff00ff50ff00ff50,0xaaeeaaaaaaeeaaaa,0x30f0303030f03030,0xfff0fff0fff0fff0,0x8888cccc8888cccc,0xffccff00ffccff00,0xeeeeaaaaeeeeaaaa],[0x5050505050505050,0xccf0fc00ccf0fc,0xf0000000f0,0xf000f0f0f000f0f0,0x505000005050,0x5050000050500000,0xcccc8888cccc8888,0x5555550055555500,0xff50ff00ff50ff00,0xccc0c0c0ccc0c0c,0x5555004455550044,0xaafaaafaaafaaafa,0xffbbaaaaffbbaaaa,0xfff0ff00fff0ff00,0xffbb0000ffbb0000,0xaaee0000aaee0000],[0xffccffccffccffcc,0xffffffaaffffffaa,0xcccccc00cccccc00,0xf030f030f030f030,0xff88ffccff88ffcc,0xff440000ff440000,0xaaaaeeeeaaaaeeee,0xcccc8c8ccccc8c8c,0xcccccc0ccccccc0c,0xffaaffeeffaaffee,0x5500555055005550,0x4444000044440000,0xaaaaaafaaaaaaafa,0xaa00fa00aa00fa,0x88cc888888cc8888,0x4400444444004444],[0xf0f0f000f0f0f000,0xcc0ccc0ccc0ccc0c,0xfaaafafafaaafafa,0xffccff0cffccff0c,0xa0a0f0f0a0a0f0f0,0xaaeaaaeaaaeaaaea,0xaaaaaaeeaaaaaaee,0xee00aa00ee00aa,0x5544550055445500,0xffbbff00ffbbff00,0xaaee0000aaee,0x50ff505050ff5050,0xffff0044ffff0044,0xf0f000c0f0f000c0,0xafafaf00afafaf00,0xff3f0000ff3f0000],[0xa0e0a0e0a0e0a0e0,0xaafaaaaaaafaaaaa,0xff0f0000ff0f0000,0xbb000000bb0000,0xff004400ff0044,0xffff00c0ffff00c0,0xf0f05010f0f05010,0xff00ff44ff00ff44,0xb0f0b0b0b0f0b0b0,0xcc008c00cc008c,0xff00ffccff00ffcc,0xfff0ff30fff0ff30,0xf0003000f00030,0xff3300ccff3300cc]]
def s10_P3 : List (List Nat) := []
def s10_D3 : List (List Nat) := decS s10_W 1 [41491860]
set_option maxHeartbeats 0 in
theorem s10_I3 : LevelN true s10_T 3 s10_D3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P3 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_X3 := toC16 s10_D3
set_option maxHeartbeats 0 in
theorem s10_N3 : 1 = s10_D3.length := by decide +kernel
def s10_P4 : List (List Nat) := [[55,5,6,15]]
def s10_D4x0 : List (List Nat) := decS s10_W 32 [0x520d1d15520b3155,0x203918b52e1d3419,0x79172a5204f1d195,0xfb315520b3102d52,0x269178a54c416752,0x204192b5204a4195,0x20149d9527959175,0x5869417512d31655,0x8a580fa15580310c,0x32d522d041658031,0x162b50c916750416,0x1d99a580c917504,0x793a3158904a4652,0x1d9b95201d97a52,0xfa4165803e91a52,0x803942c5]
set_option maxHeartbeats 0 in
theorem s10_I4x0 : LevelN true s10_T 4 s10_D4x0 := levelStep_fast (nl := 1) (nx := s10_X3) (decH s10_P4 6 [3146241]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_D4x1 : List (List Nat) := decS s10_W 3 [0x5242d03150fa1655,33839659]
set_option maxHeartbeats 0 in
theorem s10_I4x1 : LevelN true s10_T 4 s10_D4x1 := levelStep_fast (nl := 1) (nx := s10_X3) (decH s10_P4 0 []) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_D4 : List (List Nat) := (s10_D4x0 ++ s10_D4x1)
theorem s10_I4 : LevelN true s10_T 4 s10_D4 := (LevelN_append s10_I4x0 s10_I4x1)
def s10_X4 := toC16 s10_D4
set_option maxHeartbeats 0 in
theorem s10_N4 : 35 = s10_D4.length := by decide +kernel
def s10_P5 : List (List Nat) := [[3,1,2,0,7,4,9,12,15,5,24,11,70,19,73,36],[6,58,8,81,67,27,78,63,104,64,71,38,87,110,14,66],[60,119,13,55,121,41,80,44,69,111,79,82,68,89,30,88],[75,65,62,45,120,112,86,21,72,97,76,61,59,57,16,84],[109,46,98,77,83,43,52,115,107,56,100,85,10,32,74,17],[118]]
def s10_D5x0 : List (List Nat) := decS s10_W 32 [0x2a9316562bc03416,0x391529603391656,0xc03416203419b962,0x34dc62fb034162c,0x1960968203656289,0xa1620318b296034,0x962034191a620394,0x96203ec1520345af,0x520345919680341f,0xc5203fc15269417,0x3591627931552031,0x176200d034162790,0x15580394176204db,0x110d620318a520fa,0x1752034ca1962034,0x466204120d762794,8979257]
set_option maxHeartbeats 0 in
theorem s10_I5x0 : LevelN true s10_T 5 s10_D5x0 := levelStep_fast (nl := 35) (nx := s10_X4) (decH s10_P5 62 [0x22959b8b19892090,0x9799530119ab3896,0xcb1a6756bb10af93,0xb63dbb92aa904907,0x905a4a59c963afbe,0x49b969497a6a1952,10508]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x1 : List (List Nat) := decS s10_W 32 [0x20311c5620414b76,0x3430d1620318a296,0x34140d620c917520,0xc90a1680417f9620,0x3915620315bb6203,0x411c62030a156803,0x318b520b3415203,0x34196a6206b41762,0x60d620341950d620,0x9682042c76203419,0x6a9341609604167f,0x34197b60370d416,0x93416a6203419662,0x3149623b41aa52a,0x6aa620591497625b,0x1b520359e9162034,0x20341b162034]
set_option maxHeartbeats 0 in
theorem s10_I5x1 : LevelN true s10_T 5 s10_D5x1 := levelStep_fast (nl := 35) (nx := s10_X4) (decH s10_P5 43 [0xa32c971cd9097449,0x941532c14aa049a8,0xe97958a24c3c1988,0xaba2312b9692a35c,12]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x2 : List (List Nat) := decS s10_W 32 [0x62a9417520b03416,0x690318a6203e911a,0xe912a6269041f962,0x3c9162040a176203,0xa699234190962690,0x6803460962014972,0x623c034162a93415,0x23c0315628904a41,0x5980d17620315d96,0xd341626903941620,0x4662794149762090,0x1582034e96289a93,0x3941b0d662a0d03,0x3c0d15603941676,0x36b156203d0d1562,0x31b1562031b5520,0x5b315520341e0d62,2]
set_option maxHeartbeats 0 in
theorem s10_I5x2 : LevelN true s10_T 5 s10_D5x2 := levelStep_fast (nl := 35) (nx := s10_X4) (decH s10_P5 47 [0x60a16c2093530aa1,0xa27a790923501473,0xc1ba029693158da5,0x168c1ca6e9797c97,156]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x3 : List (List Nat) := decS s10_W 32 [0x4c03416603416f96,0x4a416620341f0d6,0x9034166034ca1662,0x3165b96031657a66,0xc031569934160960,0x5c034162015d9525,0x41d95201d034162,0xca5a6992345a0962,0x17620152a2962034,0x6296803c915204ea,0x296804179b689034,0x962031511d680417,0x6da2041762793410,0x34121d6203c9109,0xd203156da2031562,0x3149620341d15631,0x203451d1623a0]
set_option maxHeartbeats 0 in
theorem s10_I5x3 : LevelN true s10_T 5 s10_D5x3 := levelStep_fast (nl := 35) (nx := s10_X4) (decH s10_P5 49 [0xa3af94aeaac1e999,0x3b452b1b484fa0bf,0x915bdc0944bcc2bc,0x9d979239fcecd935,0x5b10d690400d0943,244368]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x4 : List (List Nat) := decS s10_W 24 [0x34167a6803ab416,0x412b0962036c156,0xa416b96803152962,0x315623a0319a604,0x1a62a9341096261d,0x29604a4165ba2031,0x6ba20312a6039416,0x203171d568690341,0x3481d09620346c16,0x4129604167b9620,0x1d620341a1d6291d,0x6c1d20315620341b,0x203ea15623a0317a]
set_option maxHeartbeats 0 in
theorem s10_I5x4 : LevelN true s10_T 5 s10_D5x4 := levelStep_fast (nl := 35) (nx := s10_X4) (decH s10_P5 34 [0xba92594b6a020d1a,0xb9a40dda30d6b481,0xb203959ea87b50d0,0x2b6b809970d60d87]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5 : List (List Nat) := ((s10_D5x0 ++ s10_D5x1) ++ (s10_D5x2 ++ (s10_D5x3 ++ s10_D5x4)))
theorem s10_I5 : LevelN true s10_T 5 s10_D5 := (LevelN_append (LevelN_append s10_I5x0 s10_I5x1) (LevelN_append s10_I5x2 (LevelN_append s10_I5x3 s10_I5x4)))
def s10_X5 := toC16 s10_D5
set_option maxHeartbeats 0 in
theorem s10_N5 : 152 = s10_D5.length := by decide +kernel
def s10_P6 : List (List Nat) := [[2,3,1,5,0,4,7,9,13,10,16,23,20,17,6,8],[28,11,24,29,35,215,129,12,18,159,111,346,34,42,102,33],[38,19,25,15,85,191,210,165,75,222,30,27,81,322,89,115],[110,127,114,40,150,22,303,184,48,39,87,208,120,209,200,125],[91,72,172,130,94,66,166,68,181,178,206,70,183,140,47,116],[169,176,124,121,189,14,336,229,97,307,95,58,167,187,126,139],[238,86,264,151,101,248,113,146,231,295,223,211,109,26,76,78],[247,192,196,136,195,205,84,202,138,36,175,168,41,219,64,107],[260,158,83,106,309,201,310,272,282,218,288,220,43,318,37,162],[335,198,284,306,345,141,62,132,77,257,197,185,173,179,160,90],[73,214,92,137,74,154,65,100,352,340,170,69,119,99,53,96],[79,50,63,294,142,57,194,152,143,135,153,304,103,104,255,256],[71,59,261,105,93,171,339,148,147,245,258,44,82,156,122,123],[144,204,190,280,49,145,80,224,323,157,118,117,324,174,60,128],[112,149,199,61,237,55,155,108,56,98,88,180,186,182,203,177],[354,326,51,54,188,193,308,31,131,353,164,163,133,134,161,287],[67,235]]
def s10_D6x0 : List (List Nat) := decS s10_W 32 [0x6204172962041676,0x203591b962a90341,0x45a09620340a1297,0x14956203419a6203,0x4109699803416203,0x3c9152034e916803,0x41662890341b9720,0x59a6203e915623b0,0xa16203419b62031,0x6b97203ab4162034,0x2962031529620341,0xa728903466203c91,0x620341bb6820341a,0x7827c03168033941,0x34166a7203416cb,0x2034669923410962,0x203414b678]
set_option maxHeartbeats 0 in
theorem s10_I6x0 : LevelN true s10_T 6 s10_D6x0 := levelStep_fast (nl := 152) (nx := s10_X5) (decH s10_P6 387 [0xc9b3da3d8595595,0x5c4cc93c2c01c8ba,0x2957c353506c5295,0x293d3d9cc3d5358c,0x3cf3d03131e3dac0,0xd23204dca1a03535,0xc8695da321232a14,0x4d24d19019809ccb,0x4d1ea0ea44decdc3,0x3a164d0917913a15,0x913fc131691793a1,0x2079310d00d1fa7,0xd0b0190202040202,0xd606d90430d20d74,0x50d60984d650d040,0xb2b94d1b312160d6,0x4d213b4da4d70d21,0x4d80d22b7c323b1c,0x844b0f4d1e4d3a0d,0x90d6068080804080,0xd63615d005d60a0d,0xd45d7fa070735d25,0x69465d0b0d707055,0xd429475d24c0d24,0x89809a985d84292d,0xcc6cf0d8a995de0d,0x901d30de969a5de9,0xe94929e929b5de94,0xd5d72a09c5d84a49,0x11df0d03b75be5d6,0xf5d41d31d329321d,0x232321bbc2321d29,0xd02535b06d22b51d,0x16d81d4b71d00961,0x8248426b19419009,0x248946d36d426d24,0xf94b956db945411d,0x20202076d20d466d,0x5886d491d2020f90,0x6d200a2ea8b1a7b0,0x6d8698186bd9c949,10]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6x1 : List (List Nat) := decS s10_W 32 [0x9034591703394166,0x4591672045917628,0x5915625b03416203,0x3419162034195203,0x4db1620359149620,0x3151a68204176203,0x3152a62690341620,0x3411a6203157a620,0x3412978203415720,0x1497279034162690,0x1620414976279034,0x1620341aa68c2034,0x2034109f972036b4,0x203416a620341cb6,0x3416096203414b6,0x9903416620349c16,0x2033941097]
set_option maxHeartbeats 0 in
theorem s10_I6x1 : LevelN true s10_T 6 s10_D6x1 := levelStep_fast (nl := 152) (nx := s10_X5) (decH s10_P6 454 [0x81db94b9b6d8b984,0xf6da1de6dd6dc6d8,0xd35955951212171d,0x4cc1d9b3bab1d007,0x212121da339339da,0x27d17d269d1d22a8,0x239ab39ab2bb39ab,0xe1d10913139160d,0x931bb391302df1d1,0x967d57d47d9937d3,0x1987d9977d199901,0xd995a01922d9912d,0x917b019032d99097,0xd3142d1310599519,0x31d1d3142d109152,0x121212121212129b,0x7db7d40a7d62df92,0xdc1dc9c90595595c,0x7de7d7072d362dd7,0x7397a0d67bb3970f,0x28d293918d08d82d,0x294948d92d38de0d,0x68d498c293b58d49,0x1078d14929229a2d,0x2d31390d98d88d13,0x8d731d3b8da8d31b,0x767e8dcbd8d7370c,0xd7cb09df8dc2d7cb,0xb76a673976929d19,0xb040d3976a76adb0,0x616139df1d262120,0x55b49594a2d51d49,0x8a7a8afa798a7a54,0xd791798ad2d7952d,0x18917ae2d0959d49,0xd369d595595f2d7a,0xd13dbad2df2d7903,0x2039b79303d23d72,0x5121019020402020,0x79d0491d026b0454,0x233df9e1d233d124,0xd594099db1df989d,0x589a9d584549ec43,0x51311905a5b9d89a,0x89c9d18181801a53,0x9ddb53d01c818181,0x7263dd90a01da1dd,0x972727272773d272,0xd0de9deb73d02023,0x454545b912d0a]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6x2 : List (List Nat) := decS s10_W 25 [0xa903416720341eb6,0xa203416203416572,0x4ca1097ba203156b,0x9799203417b7203,0x7992034167820341,0xa2034169920341eb,0x9297da20341497d,0x6203417b09720341,0x703416b968034129,0x23a0341620341609,0x34ea162034191097,0x31562034ea149720,0x5620341096a723a0,0x203419096203ac1]
set_option maxHeartbeats 0 in
theorem s10_I6x2 : LevelN true s10_T 6 s10_D6x2 := levelStep_fast (nl := 152) (nx := s10_X5) (decH s10_P6 218 [0x961d1a0205351212,0xdb616163d2cf9d00,0x983d02d80ac181eb,0x646428926240ad26,0x2ad1ad6082d6b2d2,0x3ad49149dc93d767,0xa204d9019354ad45,0x9fb0900dfb4a200,0xc15ad098913dfb4a,0xa922d80d6a590c10,0x356932d7ad6ad535,0x2d470d24a94898ad,0x9c441d24a99ada99,0xadcadbad82a4aaad,0xc83d8ead4b809ebd,0xfadfc60ad9ca7b05,0xd6aa0bd6896aa669,0xa0c9a53d195a011b,0xd10d9a1e2d2bd899,0x6aab0d61c0d10923,0x64bd36aa603bdc2d,0x76765a0ca19015bd,0xbd076bd676767676,0x198b8bd43d93d997,139]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6 : List (List Nat) := (s10_D6x0 ++ (s10_D6x1 ++ s10_D6x2))
theorem s10_I6 : LevelN true s10_T 6 s10_D6 := (LevelN_append s10_I6x0 (LevelN_append s10_I6x1 s10_I6x2))
def s10_X6 := toC16 s10_D6
set_option maxHeartbeats 0 in
theorem s10_N6 : 89 = s10_D6.length := by decide +kernel
def s10_P7 : List (List Nat) := [[2,5,11,1,8,3,18,40,16,17,23,34,29,10,85,13],[26,20,84,7,61,102,28,201,108,113,79,147,71,156,133,163],[223,75,131,186,144,160,62,103,121,92,168,95,214,221,77,88],[90,176,68,127,117,135,115,170,169,58,207,0,63,126,64,59],[72,76,66,104,99,56,69,70,100,142,98,123,101,140,196,178],[65,122,136,145,106,105,130,129,139,138,107,67,150,177,171,86],[114,82,112,175,203,120,57,83,157,74,134,210,55,179,87,110],[91,89,81,222,96,192,97,80,185,78,109,137,143,94,93,141],[60,200,124,162,111,191,213,73,132,220,118,125,128,119,116,205]]
def s10_D7 : List (List Nat) := decS s10_W 11 [0x5620315520341296,0x4162034149620341,0x415203416628903,0x34162034591623b,0x2034162034109682,153]
set_option maxHeartbeats 0 in
theorem s10_I7 : LevelN true s10_T 7 s10_D7 := levelStep_fast (nl := 89) (nx := s10_X6) (decH s10_P7 342 [0xc8c1391a497c6c39,0x1193a49bcac192a9,0x6a5a493919394a19,0x9a49192acc8a17a,0x20d10d00d1fcecdc,0xaaa0250d1040d30d,0x570da9028a160d2b,0x9ca580da9c9510b9,0x1faea02da10190da,0xdd9141212a0d0b12,0xd0de95d9b95c0db0,0xa141401df0d1be0d,0x95b04b3bd911d2bd,0x9021d296bb902902,0xaf904a2941d31d02,0x1d61d69e951d5940,0x1d0b1da1d91d81d7,0x69595b40ae1dd1dc,0x2d8b7bbafaf1d690,0xd32d22d9b69012d0,0xcbbbab07a6a52d42,0x2121219beb0121db,0x92b1e957962d3791,0xc8b7bfb379896b7,0xc0b189c9572d3891,0x59594841c38982d0,0xa2dfb3aaea92d686,0xdc2deb6861b36b2d,0x1a36f2d5ae2d2cd2,0x3d8f9385c4c3c386,0xd43d33d23d0413d0,0xc983d473d0a63d53,0x3dc3db3da3d93d09,0xd0904b090992e3dd,0xc209dbcb5c4c02f3,0x929a0914d204d091,0xb3c30224d703b709,0x2744d34d0f930bba,0x764d2c27ca3754d3,0x9999273a3]) s10_cfg s10_I6 s10_N6 rfl (by decide +kernel)
def s10_X7 := toC16 s10_D7
set_option maxHeartbeats 0 in
theorem s10_N7 : 11 = s10_D7.length := by decide +kernel
def s10_P8 : List (List Nat) := [[5,8,11,58,69,59,63,60,72,57,56,62,66,61,68,67],[73,55,65,64]]
def s10_D8 : List (List Nat) := decS s10_W 1 [2110485]
set_option maxHeartbeats 0 in
theorem s10_I8 : LevelN true s10_T 8 s10_D8 := levelStep_fast (nl := 11) (nx := s10_X7) (decH s10_P8 30 [0x8020761251401301,0x6959490239291909,0xa99928979]) s10_cfg s10_I7 s10_N7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 9 := lowSearch s10_B s10_I8 (by decide +kernel)
def s11_T : Nat := 0x888fefe0888fefe
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,23,31),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s11_y0 : SliceProp true s11_R s11_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s11_B s4_B s4_L (by decide +kernel)
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_y0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,19,23,27],[0,8,16,17,18,20,21,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,524288,8388608,0x8000000]
def s11_QM : List Nat := [1,256,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s11_P6 : List (List Nat) := [[0]]
def s11_D6 : List (List Nat) := decS s11_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s11_I6 : LevelN true s11_T 6 s11_D6 := levelStep_fast (nl := 0) (nx := []) (decH s11_P6 1 [0]) s11_cfg (LevelN_nil true s11_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_I6 (by decide +kernel)
def s12_T : Nat := 0x808a808a808a808a
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,128,32768]
def s12_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s12_P3 : List (List Nat) := []
def s12_D3 : List (List Nat) := decS s12_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_I3 (by decide +kernel)
def s13_T : Nat := 0x88fa88fa88fa88fa
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s13_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P3 : List (List Nat) := []
def s13_D3 : List (List Nat) := decS s13_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s13_I3 : LevelN true s13_T 3 s13_D3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_I3 (by decide +kernel)
def s14_T : Nat := 0x80808f8a80808f8a
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaa00aa00aa00aa00,3,[4,2,1],true),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xffff0000ffff,4,[0,1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0xaa00aa00aa00aa00,3,[4,2,1],true) := mkSlice (w := 9) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y1 : SliceProp true s14_R s14_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y2 : SliceProp true s14_R s14_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y3 : SliceProp true s14_R s14_T (0xffff0000ffff,4,[0,1,3,2],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,s14_y1,s14_y2,s14_y3,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,7,8,9,10,11,15,23,31],[0,2,4,5,6,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,128,256,512,1024,2048,32768,8388608,0x80000000]
def s14_QM : List Nat := [1,4,16,32,64,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xffff0000ffff0000,0xfffff0f0fffff0f0,0xc0c0c0c0c0c0c0c0]]
def s14_P3 : List (List Nat) := []
def s14_D3 : List (List Nat) := decS s14_W 1 [333316]
set_option maxHeartbeats 0 in
theorem s14_I3 : LevelN true s14_T 3 s14_D3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_X3 := toC16 s14_D3
set_option maxHeartbeats 0 in
theorem s14_N3 : 1 = s14_D3.length := by decide +kernel
def s14_P4 : List (List Nat) := [[4]]
def s14_D4 : List (List Nat) := decS s14_W 2 [0x412605512305]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 1) (nx := s14_X3) (decH s14_P4 1 [0]) s14_cfg s14_I3 s14_N3 rfl (by decide +kernel)
def s14_X4 := toC16 s14_D4
set_option maxHeartbeats 0 in
theorem s14_N4 : 2 = s14_D4.length := by decide +kernel
def s14_P5 : List (List Nat) := [[0,5,1,2,4,3]]
def s14_D5 : List (List Nat) := decS s14_W 1 [4268805]
set_option maxHeartbeats 0 in
theorem s14_I5 : LevelN true s14_T 5 s14_D5 := levelStep_fast (nl := 2) (nx := s14_X4) (decH s14_P5 7 [88277520]) s14_cfg s14_I4 s14_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_I5 (by decide +kernel)
def s15_T : Nat := 0x7faa2a007faa2a
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,7,15),(4,0,16)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s15_y0 : SliceProp true s15_R s15_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s15_B s6_B s6_L (by decide +kernel)
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_y0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,9,11,13,15,16,17,18,19,20,21,22],[0,2,4,6,7,8,10,12,14,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,512,2048,8192,32768,65536,131072,262144,524288,1048576,2097152,4194304]
def s15_QM : List Nat := [1,4,16,64,128,256,1024,4096,16384,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s15_P6 : List (List Nat) := [[0]]
def s15_D6 : List (List Nat) := decS s15_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s15_I6 : LevelN true s15_T 6 s15_D6 := levelStep_fast (nl := 0) (nx := []) (decH s15_P6 1 [0]) s15_cfg (LevelN_nil true s15_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_I6 (by decide +kernel)
def s16_T : Nat := 0x77780f0077780f0
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,4,12),(4,0,16)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xcccccccccccccccc,6,[2,3,0,4],false)]
set_option maxHeartbeats 0 in
theorem s16_y0 : SliceProp true s16_R s16_T (0xcccccccccccccccc,6,[2,3,0,4],false) := mkSlice (w := 2) s16_B s6_B s6_L (by decide +kernel)
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_y0,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,6,7,15,16,17,18,20,21,22,24,25,26],[0,1,2,3,8,9,10,11,12,13,14,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,64,128,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s16_QM : List Nat := [1,2,4,8,256,512,1024,2048,4096,8192,16384,524288,8388608,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s16_P6 : List (List Nat) := [[0]]
def s16_D6 : List (List Nat) := decS s16_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s16_I6 : LevelN true s16_T 6 s16_D6 := levelStep_fast (nl := 0) (nx := []) (decH s16_P6 1 [0]) s16_cfg (LevelN_nil true s16_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_I6 (by decide +kernel)
def s17_T : Nat := 0xacccacccacccaccc
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s17_B s8_B s8_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s17_QM : List Nat := [1,2,16,32,256,512,4096,16384]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P3 : List (List Nat) := [[0]]
def s17_D3 : List (List Nat) := decS s17_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s17_I3 : LevelN true s17_T 3 s17_D3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P3 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_I3 (by decide +kernel)
def s18_T : Nat := 0x2eee2eee2eee2eee
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s18_y0 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s18_B s1_B s1_L (by decide +kernel)
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_y0,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s18_QM : List Nat := [1,16,256,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P3 : List (List Nat) := [[0]]
def s18_D3 : List (List Nat) := decS s18_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s18_I3 : LevelN true s18_T 3 s18_D3 := levelStep_fast (nl := 0) (nx := []) (decH s18_P3 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_I3 (by decide +kernel)
def s19_T : Nat := 0x88fe88fe88fe88fe
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,11,15],[0,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,2048,32768]
def s19_QM : List Nat := [1,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P4 : List (List Nat) := [[0]]
def s19_D4 : List (List Nat) := decS s19_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s19_I4 : LevelN true s19_T 4 s19_D4 := levelStep_fast (nl := 0) (nx := []) (decH s19_P4 1 [0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_I4 (by decide +kernel)
def stop_T : Nat := 0xe2aacf0fc000ce0e
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,6,14),(4,1,17),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00,9,[2,0,5,1,4],false),(0xf0f0f0f0f0f0f0f,7,[0,5,1,3,4],false),(0x8888888800000000,5,[3,4,2],true),(0x3300330033003300,6,[0,5,4,2],false),(0x33003300330033,6,[0,5,4,2],false),(0x8888888888888888,6,[4,5,3,2],true),(0x5555555555555555,6,[1,3,2,5,4],false),(0xffffffff,6,[1,3,2,0,4],false),(0xcccccccccccccccc,7,[4,0,5,3,2],true),(0xaaaaaaaaaaaaaaaa,7,[1,3,4,5,2],true),(0xaaaa0000aaaa0000,4,[2,5,1,3],false),(0xffff000000000000,4,[2,0,1,3],false),(65535,4,[1,3,0,2],false),(0xff00ff0000000000,6,[4,0,1,2],true),(0xcccc0000cccc0000,4,[2,0,5,3],false),(0x8888000088880000,3,[2,5,3],false),(0xaaaaaaaa,4,[4,2,1,3],true),(0xff000000ff000000,4,[2,0,5,1],false),(0xcccc000000000000,3,[2,0,3],false),(0x88008800880088,3,[2,4,5],true),(0x88888888,3,[4,2,3],true),(0xff00ff00,4,[1,2,0,4],false),(0xaa00aa00aa00aa00,6,[4,5,1,2],true),(0xf000f000f000f,5,[0,5,1,4],false),(0xcc00cc00000000,3,[2,4,0],true),(0x33003300000000,3,[2,4,0],true),(0x5500550055005500,4,[1,2,5,4],false),(0x22002200220022,3,[2,4,5],true),(0x44444444,3,[4,2,3],true),(0x4444444400000000,3,[4,2,3],true),(0x555500005555,4,[1,3,5,2],false),(0x300030003000300,4,[0,5,4],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,9,[2,0,5,1,4],false) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,7,[0,5,1,3,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0x8888888800000000,5,[3,4,2],true) := mkSlice (w := 35) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0x3300330033003300,6,[0,5,4,2],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0x33003300330033,6,[0,5,4,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0x8888888888888888,6,[4,5,3,2],true) := mkSlice (w := 3) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0x5555555555555555,6,[1,3,2,5,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (0xffffffff,6,[1,3,2,0,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[4,0,5,3,2],true) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,7,[1,3,4,5,2],true) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,4,[2,5,1,3],false) := mkSlice (w := 17) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0xffff000000000000,4,[2,0,1,3],false) := mkSlice (w := 48) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (65535,4,[1,3,0,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0xff00ff0000000000,6,[4,0,1,2],true) := mkSlice (w := 40) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[2,0,5,3],false) := mkSlice (w := 18) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (0x8888000088880000,3,[2,5,3],false) := mkSlice (w := 19) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0xaaaaaaaa,4,[4,2,1,3],true) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (0xff000000ff000000,4,[2,0,5,1],false) := mkSlice (w := 24) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (0xcccc000000000000,3,[2,0,3],false) := mkSlice (w := 50) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (0x88008800880088,3,[2,4,5],true) := mkSlice (w := 3) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (0x88888888,3,[4,2,3],true) := mkSlice (w := 3) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0xff00ff00,4,[1,2,0,4],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,6,[4,5,1,2],true) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y23 : SliceProp true stop_R stop_T (0xf000f000f000f,5,[0,5,1,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y24 : SliceProp true stop_R stop_T (0xcc00cc00000000,3,[2,4,0],true) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y25 : SliceProp true stop_R stop_T (0x33003300000000,3,[2,4,0],true) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y26 : SliceProp true stop_R stop_T (0x5500550055005500,4,[1,2,5,4],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y27 : SliceProp true stop_R stop_T (0x22002200220022,3,[2,4,5],true) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y28 : SliceProp true stop_R stop_T (0x44444444,3,[4,2,3],true) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y29 : SliceProp true stop_R stop_T (0x4444444400000000,3,[4,2,3],true) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y30 : SliceProp true stop_R stop_T (0x555500005555,4,[1,3,5,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y31 : SliceProp true stop_R stop_T (0x300030003000300,4,[0,5,4],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,stop_y23,stop_y24,stop_y25,stop_y26,stop_y27,stop_y28,stop_y29,stop_y30,stop_y31,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(31,[]),(30,[]),(28,[]),(2,[]),(10,[]),(14,[]),(12,[]),(18,[]),(11,[]),(15,[]),(29,[]),(2,[(2,1,2)]),(23,[]),(3,[]),(17,[]),(27,[]),(7,[]),(6,[]),(1,[]),(25,[]),(22,[]),(26,[]),(4,[]),(5,[]),(13,[]),(20,[]),(4,[(1,2,3)]),(2,[(0,1,2)]),(8,[]),(21,[]),(16,[]),(9,[]),(2,[(1,1,2)]),(19,[]),(10,[(0,2,3)]),(24,[]),(2,[(3,0,2)]),(2,[(3,0,1)]),(0,[]),(4,[(0,1,2)]),(3,[(2,1,2)]),(3,[(2,0,2)]),(1,[(0,1,4)]),(2,[(3,1,2)]),(3,[(2,0,2),(3,4,1)]),(3,[(2,1,2),(3,4,0)]),(1,[(0,0,4)]),(5,[(2,0,2),(1,4,3)]),(3,[(0,0,2)]),(3,[(2,0,2),(1,2,3)]),(1,[(2,1,4)]),(8,[(0,0,4)]),(1,[(3,1,4)]),(1,[(2,0,4)]),(7,[(1,2,4)]),(6,[(1,2,4)]),(3,[(0,0,2),(1,2,3)]),(3,[(1,2,3),(2,1,2)]),(1,[(3,0,4)]),(3,[(1,2,3),(0,1,2)]),(2,[(3,0,1),(1,3,2)]),(0,[(3,0,4),(2,2,4),(3,6,1)]),(1,[(2,1,4),(3,5,0)]),(0,[(1,0,4),(2,1,3)]),(1,[(2,0,4),(3,5,1)]),(0,[(2,1,4),(3,5,2),(3,0,4)]),(1,[(1,0,4)]),(2,[(3,0,1),(3,3,2)]),(3,[(2,0,2),(3,4,1),(1,2,3)]),(5,[(2,1,2),(3,4,0)]),(2,[(1,1,2),(2,3,0)]),(3,[(1,2,3),(2,1,2),(3,5,0)]),(3,[(0,1,2),(1,4,3)]),(1,[(1,1,4)]),(5,[(2,0,2),(3,4,3)]),(2,[(1,0,2)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(3,[(0,0,2),(1,4,3)]),(5,[(1,0,3)]),(0,[(2,2,4),(3,5,1)]),(2,[(1,1,2),(0,3,0)]),(0,[(3,0,4),(2,1,3)]),(1,[(1,0,1)]),(2,[(0,0,1)]),(0,[(1,0,4),(0,2,4)]),(0,[(0,1,4),(1,0,4)]),(0,[(2,2,4),(3,0,4)]),(0,[(1,0,4),(2,5,3)]),(2,[(1,0,1)]),(0,[(3,0,4),(2,1,4)]),(0,[(3,0,2),(3,5,4)]),(1,[(2,1,4),(1,5,0)]),(0,[(0,1,4),(1,5,0)]),(0,[(2,1,4),(1,5,0)]),(0,[(2,2,4),(1,5,0)]),(0,[(3,0,1),(3,5,4)]),(1,[(2,0,4),(1,5,1)]),(0,[(1,0,4),(2,2,4),(3,6,1)]),(0,[(2,1,4),(3,5,2)]),(0,[(1,0,4),(2,1,4),(3,6,2)]),(0,[(3,0,1),(1,5,4)]),(1,[(3,1,4),(3,5,0)]),(0,[(0,2,4),(1,5,0)]),(1,[(3,0,4),(3,5,1)]),(0,[(0,2,4)]),(0,[(3,0,2),(1,5,4)]),(1,[(0,0,1)]),(1,[(0,0,1),(1,0,1)]),(0,[(0,1,4),(3,0,4)]),(0,[(2,2,3),(3,0,4),(1,6,3)]),(0,[(3,0,4),(1,5,3)]),(0,[(1,0,4)]),(4,[(0,0,2)]),(1,[(3,0,4),(1,5,1)]),(0,[(3,0,4),(1,5,3),(2,1,3)]),(0,[(0,2,4),(3,0,4)]),(1,[(3,1,4),(1,5,0)]),(0,[(1,0,4),(2,1,4)]),(4,[(0,0,1)]),(0,[(1,0,4),(2,2,4)]),(0,[(3,0,4)]),(0,[(1,0,4),(3,0,4)]),(0,[(2,2,4),(2,5,0)]),(0,[(0,1,4),(1,0,4),(2,1,3)]),(0,[(0,1,4),(3,0,4),(2,1,3)]),(0,[(1,3,4),(3,0,4)]),(0,[(1,3,4),(2,5,0)]),(0,[(3,0,4),(0,2,4),(2,2,3)]),(0,[(1,0,4),(3,5,1)]),(0,[(3,0,4),(2,1,4),(2,6,3)]),(0,[(2,2,4)]),(0,[(0,2,4),(2,2,4),(1,6,3)]),(0,[(0,1,4),(1,0,4),(3,5,6)]),(0,[(1,3,4)]),(0,[(1,0,4),(0,2,4),(2,5,6)]),(0,[(2,1,4),(1,5,0),(2,2,5)]),(0,[(0,1,4)]),(0,[(3,3,4),(2,5,0)]),(0,[(3,3,4),(1,5,0)]),(0,[(3,3,4),(3,0,4),(1,6,3)]),(0,[(3,0,1),(3,5,2)]),(0,[(2,1,4)]),(0,[(3,0,2)]),(0,[(2,1,4),(1,5,3)]),(0,[(0,1,4),(2,1,4),(1,6,3)]),(0,[(3,0,1)]),(0,[(2,1,4),(2,5,3)]),(0,[(2,1,2),(3,0,2)]),(0,[(3,0,4),(1,5,3),(3,3,5)]),(0,[(3,0,1),(2,5,3)]),(0,[(2,1,2),(1,5,0)]),(0,[(3,0,1),(1,5,3)]),(0,[(3,3,4),(3,0,1),(1,6,3)]),(0,[(2,0,3),(2,1,4),(1,6,3)]),(0,[(2,0,3),(3,0,4),(2,1,4),(1,7,3)]),(0,[(2,2,3),(3,0,1),(1,6,3)]),(4,[(2,2,3)]),(0,[(2,1,3),(3,5,4),(2,2,6),(3,0,1),(1,8,3)]),(0,[(0,1,2),(3,0,2)]),(4,[(2,1,3)]),(0,[(1,0,4),(2,1,4),(1,6,3)]),(0,[(2,1,4),(3,0,2)]),(0,[(0,0,4),(1,0,4),(3,5,6)]),(0,[(3,0,2),(3,5,1)]),(0,[(0,1,4),(2,1,3)]),(0,[(2,2,3),(3,0,2),(1,6,3)]),(0,[(2,0,3),(3,0,4),(2,2,4),(1,7,3)]),(0,[(2,0,3),(2,2,4),(1,6,3)]),(0,[(3,3,4),(3,0,2),(1,6,3)]),(0,[(3,3,4),(0,5,2),(3,0,2),(1,7,3)]),(0,[(2,2,3),(3,5,4),(3,0,2),(1,7,3)]),(0,[(1,0,3),(3,5,2)]),(2,[(2,0,2)]),(0,[(2,1,3),(0,2,4),(3,0,2),(1,7,3)]),(0,[(2,1,3),(3,0,2),(1,6,3)]),(0,[(2,1,3),(0,2,5),(3,0,2),(1,7,3)]),(0,[(2,2,3),(3,5,4),(2,1,6),(3,0,2),(1,8,3)]),(0,[(1,1,3),(2,1,3),(3,6,4)]),(0,[(3,3,4),(0,5,1),(3,0,1),(1,7,3)]),(0,[(2,1,3),(3,0,1),(1,6,3)]),(0,[(0,1,4),(3,0,1),(2,6,3)]),(0,[(0,1,4),(3,0,1),(1,6,3)]),(0,[(3,0,2),(1,5,3)]),(0,[(0,2,4),(3,0,2),(1,6,3)]),(0,[(3,0,4),(2,2,4),(2,6,3)]),(0,[(2,2,4),(2,5,3)]),(0,[(2,1,3),(3,5,4),(3,0,1),(1,7,3)]),(0,[(2,2,4),(1,5,3)]),(0,[(3,0,4),(2,2,4),(1,6,3)]),(0,[(2,0,4),(3,5,2)]),(0,[(0,2,4),(0,5,1),(1,0,4)]),(6,[(0,1,2)]),(0,[(3,0,4),(3,5,2)]),(0,[(0,1,4),(2,1,4),(1,6,2)]),(0,[(1,0,4),(0,5,2)]),(0,[(1,0,4),(0,5,1)]),(0,[(2,2,4),(2,5,0),(2,1,6)]),(0,[(1,0,4),(3,5,1),(2,2,6)]),(0,[(0,2,4),(2,2,4),(1,6,0)]),(0,[(2,0,4)]),(0,[(2,0,4),(3,2,4),(3,6,1)]),(0,[(2,0,4),(3,2,4)]),(0,[(3,0,4),(0,1,5)]),(0,[(3,3,4)]),(0,[(1,0,4),(3,3,4)]),(0,[(3,0,4),(3,3,4)]),(0,[(2,2,3)]),(0,[(3,0,4),(2,2,3)]),(0,[(3,0,4),(0,2,4),(1,6,3),(2,2,3)]),(0,[(1,0,4),(3,0,2),(3,6,4)]),(0,[(0,2,4),(2,5,0)]),(0,[(2,2,4),(3,5,1),(2,0,5)]),(0,[(2,2,4),(2,0,5)]),(0,[(2,2,4),(3,5,1),(1,0,5)]),(0,[(2,0,4),(3,0,4)]),(0,[(2,2,4),(3,5,1),(2,0,6)]),(0,[(2,2,4),(3,5,1),(1,0,6)]),(0,[(2,2,4),(1,5,1)]),(0,[(2,0,4),(3,2,4),(1,6,1)]),(0,[(2,0,4),(3,0,4),(1,5,6)]),(1,[(2,0,4),(1,5,2)]),(0,[(3,0,4),(1,2,3),(2,6,4)]),(0,[(1,2,3),(0,5,4),(1,0,6)]),(0,[(1,2,3),(2,5,4),(2,1,6)]),(0,[(1,2,3),(2,5,4),(1,0,6)]),(0,[(2,2,3),(3,5,4)]),(0,[(0,0,4)]),(0,[(0,0,4),(3,5,2)]),(0,[(0,0,4),(1,0,4)]),(0,[(1,0,4),(3,1,5),(1,2,6)]),(0,[(1,0,4),(3,5,1),(1,3,6)]),(0,[(3,0,4),(2,2,5),(0,2,4)]),(0,[(0,0,4),(0,2,4)]),(0,[(1,0,2),(2,5,4),(2,1,6)]),(0,[(0,0,4),(2,2,4)]),(0,[(0,0,4),(2,2,4),(3,6,1)]),(0,[(3,0,4),(0,2,4),(2,2,4)]),(0,[(1,2,3)]),(0,[(1,0,4),(2,5,3),(3,0,4)]),(0,[(3,0,4),(3,3,5)]),(0,[(3,0,4),(3,0,2),(3,6,4)]),(0,[(1,0,4),(0,2,4),(3,0,4)]),(1,[(3,1,4),(1,5,2)]),(0,[(1,0,4),(1,2,3),(2,6,0),(0,2,4)]),(0,[(1,0,4),(1,5,3)]),(0,[(1,0,4),(3,1,5)]),(0,[(1,0,4),(3,1,5),(2,2,6)]),(0,[(1,2,3),(3,0,4),(2,5,6)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,2,3),(3,0,4),(0,2,4)]),(0,[(3,0,1),(0,1,4),(3,0,4)]),(0,[(0,1,4),(2,1,4)]),(0,[(3,0,1),(3,0,4)]),(0,[(3,0,1),(1,0,4)]),(0,[(3,0,1),(0,1,4),(1,0,4)]),(0,[(3,0,1),(0,1,4)]),(0,[(3,0,1),(0,5,2)]),(0,[(3,0,1),(0,5,2),(2,4,6)]),(0,[(3,0,1),(1,5,4),(3,0,4)]),(0,[(0,2,4),(0,5,1),(1,1,2),(1,0,4)]),(0,[(0,1,4),(2,1,2)]),(0,[(0,1,4),(1,1,4),(1,0,4)]),(0,[(0,1,4),(3,5,2),(1,0,4)]),(0,[(0,1,4),(3,5,2)]),(0,[(0,2,4),(0,5,1)]),(0,[(0,2,4),(0,5,1),(1,1,2)]),(0,[(0,2,4),(0,5,1),(1,0,6)]),(0,[(0,1,4),(2,0,5)]),(0,[(0,1,4),(1,5,0),(0,2,6)]),(0,[(0,1,4),(1,5,0),(3,0,4)]),(0,[(0,1,4),(1,5,0),(0,0,4)]),(0,[(0,1,4),(1,5,0),(3,3,6)]),(0,[(0,1,4),(1,5,0),(0,0,3)]),(0,[(1,1,3),(0,5,4),(1,0,4)]),(0,[(1,1,3),(2,5,0),(1,0,4)]),(0,[(1,1,3),(2,5,0),(3,4,6)]),(0,[(2,1,4),(1,5,3),(2,1,6)]),(9,[(0,0,1),(1,4,5)]),(0,[(1,1,3),(0,1,4),(1,0,4)]),(0,[(1,1,3),(0,1,4)]),(0,[(0,1,4),(1,5,3),(2,1,3)]),(0,[(1,1,3),(0,1,4),(2,5,6)]),(0,[(0,0,1),(1,5,4)]),(0,[(1,0,4),(1,0,1),(0,6,4)]),(0,[(1,0,1),(1,0,4)]),(0,[(1,0,1),(0,1,4),(1,0,4)]),(0,[(2,2,4),(0,0,1)]),(0,[(0,0,1)]),(0,[(0,0,1),(3,5,4)]),(0,[(1,1,3),(1,0,4)]),(0,[(1,1,3),(1,0,4),(0,6,1)]),(0,[(1,1,2),(0,2,4)]),(0,[(2,1,2),(1,0,4),(2,2,4)]),(0,[(2,1,2)]),(0,[(2,1,2),(3,5,4),(1,0,6)]),(0,[(2,1,2),(3,5,4)]),(0,[(2,1,2),(1,5,4)]),(0,[(1,1,2),(0,5,4),(1,0,6)]),(0,[(1,1,2),(0,2,4),(2,5,6)]),(0,[(2,1,2),(2,0,4)]),(0,[(1,1,2),(2,0,4)]),(0,[(1,0,4),(1,1,2),(0,6,4)]),(0,[(1,1,2),(1,0,4),(0,2,4),(2,5,7)]),(0,[(1,1,2),(1,0,4),(0,2,4)]),(0,[(1,1,2),(1,0,4)]),(0,[(0,1,2),(2,2,4)]),(0,[(0,1,2),(2,0,4)]),(0,[(0,1,2),(1,0,4),(2,2,4)]),(0,[(0,0,3),(1,0,4),(3,5,6)]),(0,[(3,0,3),(1,0,4)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(2,2,4),(3,5,1),(0,0,3)]),(0,[(1,0,4),(2,2,4),(3,6,1),(0,0,3)]),(0,[(1,0,4),(0,2,4),(0,0,3)]),(0,[(0,0,3),(1,0,4)]),(0,[(0,1,2),(1,0,4)]),(0,[(3,1,2),(1,0,4),(0,2,4)]),(0,[(3,1,2),(1,0,4)]),(0,[(3,1,2),(3,5,4),(1,0,4)]),(0,[(2,1,2),(2,2,4)]),(0,[(2,1,2),(2,2,4),(1,5,6)]),(0,[(0,1,4),(2,0,4),(1,5,6)]),(0,[(2,2,4),(0,5,1)]),(0,[(0,1,4),(2,0,4)]),(4,[(0,0,2),(1,2,3)]),(0,[(0,1,4),(1,0,4),(2,1,6)]),(0,[(0,1,4),(1,0,4),(2,1,6),(1,2,7)]),(0,[(0,1,4),(1,0,4),(2,1,6),(1,3,7)]),(0,[(0,1,4),(1,0,4),(1,1,6)]),(0,[(0,1,4),(1,0,4),(1,1,6),(3,5,7)]),(0,[(0,1,4),(1,0,4),(3,5,6),(2,2,7)]),(0,[(3,1,4),(3,5,2),(1,0,4)]),(0,[(0,1,2),(0,0,4)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,1,2),(2,0,4)]),(0,[(0,1,2),(1,0,4),(1,1,2),(2,7,4)]),(0,[(0,1,2),(1,1,2),(1,0,4)]),(0,[(3,1,4),(1,0,4)]),(0,[(0,2,4),(1,0,3),(3,6,2)]),(0,[(3,1,4),(1,5,2),(1,0,4)]),(0,[(2,1,4),(3,0,4),(1,5,6)]),(0,[(2,1,4),(1,0,4),(3,1,6),(2,2,7)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[0,1,2,3,4,3,2,1,0]],[1,2,3,9,10,11,14,15,30,31,32,33,34,35,40,41,42,43,46,47,49,51,53,55,57,61,62,63],[0,4,5,6,7,8,12,13,16,17,18,19,20,21,22,23,24,25,26,27,28,29,36,37,38,39,44,45,48,50,52,54,56,58,59,60])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,512,1024,2048,16384,32768,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM : List Nat := [1,16,32,64,128,256,4096,8192,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x100000000000,0x200000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x1000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 344 344 0xfffffffff 28 36 0x1000000000 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xffffffff00000000,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xcc00cc00cc00cc00,0xf0f00000f0f0000,0xfffff0f0fffff0f0,0xaaaa0000aaaa0000,0x22aa22aa22aa22aa,0xffff000000000000,0x30f030f030f030f0,0xffff00000000,0xc0c0c0c0c0c0c0c,0x33ff000033ff0000],[0x33ff30f033ff30f0,0xff00f000ff00f000,0xaaaa0000aaaaaaaa,0x33ff33ff00000000,0xffffffffcccccccc,0xa0a0a0a0a0a0a0a,0xf3fff0f0f3fff0f0,0xf0f0fffff0f0f0f0,0xaaaaaaaa00000000,0xffff0000cccc,0xaaaa0000aaaa,0xf0f0f0f00000000,0xf0f0f0f0c0c0c0c,0xffffccccffffcccc,0xeeeeeeeeeeeeeeee,0xf0f00000f0f00000],[0xf0f00000f0f0,0xffff555500000000,0xcccc0000cccc,0xfcf0fcf0fcf0fcf0,0xf0f0c0c0f0f0c0c,0xaaaaaaaa,0xf0f0ffff00000000,0xffffffffaaaaaaaa,0xe0e0e0e0e0e0e0e,0xffff0f0fffff0000,0xffff0f0f00000000,0xfafaf0f0fafaf0f0,0xf0f0f0f0a0a0a0a,0xffffcc00ffffcc00,0x22aa000022aa0000,0xc000f0f0c000f0f0],[0xeeee0000eeee,0xffff0000,0xf0f00000ffff0000,0xcfcfcccccfcfcccc,0xcf0fcc00cf0fcc00,0xc0c0ccccc0c0cccc,0xaaaaa0a0aaaaa0a0,0xaaaa000000000000,0xffff0000aaaa,0xaaaaaaaa0000aaaa,0xfffffcfcfffffcfc,0xaaaa0000aaaa2222,0x33ff000000000000,0xf0f0ffffc0c0cccc,0xfcfcfcfcfcfcfcfc,0xf0f0fafaf0f0fafa],[0xcc00eeaacc00eeaa,0xf0f0fffff0f0fcfc,0xffff0c0cffff0c0c,0xffff333300000000,0xffffaaaaffffaaaa,0xc0c0c0c0c0c0c0c0,0xf3f3f0f0f3f3f0f0,0xaaaaffffaaaaaaaa,0xf0f0fcfcf0f0fcfc,0xf0f00000f0f0f0f0,0xaaaa0a0aaaaa0a0a,0x30f0000030f0000,0x5555555500000000,0xcccc0000cccccccc,0xffff0000ffffcccc,0xf0f000000000000],[0xc0cffff0c0c0c0c,0xcccc0000cccc0000,0xffff0000f0f0,0xf5f50000f5f50000,0xffffaaaaaaaa,0xffff0f0fffff0c0c,0xcf0f0000cf0f0000,0xf0f0f0f0fafafafa,0xf3f30000f3f30000,0xf0f0f0f0fffff0f0,0x5555ffff00000000,0xf0f0a0a0f0f0a0a,0xa0a00000a0a,0xf3f3f3f3f0f0f0f0,0x22aa22aa00000000,0xffffffff0000],[0x3333000033330000,0xfffffffff0f0f0f0,0xf0f00000f3f30000,0xcc000000ffff0000,0xf2faf2faf2faf2fa,0xf2faf0f0f2faf0f0,0x32fa30f032fa30f0,0xffffdd5500000000,0x3333303033333030,0xffff000055550000,0xaaaa0000aaaa0a0a,0xffff0a0affff0a0a,0xa0acece0a0acece,0x22aa000022aa,0xf0f0fffff0f0fafa,0xce0ace0ace0ace0a],[0xf0ff0f00f0ff0f0,0xffff0f0fffff0a0a,0xdd550000dd550000,0xf3fff3fff0f0f0f0,0x77ff555500000000,0x3fff30f03fff30f0,0x3333333300000000,0x5555505055555050,0x3f3f00003f3f0000,0xaaaaaaaaeeeeeeee,0xaaaaaaaaffffaaaa,0xcc00ffff00000000,0xf0f0c000f0f0c00,0xf2f2f2f2f2f2f2f2,0xeeaacc00eeaacc00,0xf0f00000c0c],[0xcc00ce0ecc00ce0e,0xcccccccc,0x2222222222222222,0x5555000055550000,0xf0f00000000,0xc0c0c0c0cccccccc,0xc0c00000c0c,0xffff0000ffffaaaa,0xfafafafafafafafa,0xffffc0c0ffffc0c0,0xa0a0a0a0aaaaaaaa,0xfffffafafffffafa,0xaaaaeeeeaaaaeeee,0xeeaaeeaaeeaaeeaa,0xa0a00000a0a0000,0xa0aaaaa0a0aaaaa],[0xaaaaa0a0aaaaaaaa,0xaaaaffff00000000,0xf0f00000f5f50000,0xf0f00000c0c0000,0xc0c0ffffc0c0c0c0,0xfa00f000fa00f000,0xf0f00000f0f0c0c,0xaaaaafaf00000000,0xaeae0c0caeae0c0c,0xf0faaaa0f0faaaa,0xf0fcccc0f0fcccc,0x4444eeee4444eeee,0xffff22aaffff22aa,0xaaaa00000000aaaa,0xcc00ce0acc00ce0a,0x22aaaaaa0000aaaa],[0x33ff115500000000,0x22aaffff00000000,0x22aaffff22aaeeee,0xa0a0a0a0a0a0a0a0,0xcccccccc00000000,0xffff000033330000,0xffff0000aaaa0000,0xffffa0a0ffffa0a0,0xa0a0a0a00000000,0xaaaa00000000,0xffffffff0f0f0000,0xfffff0f000000000,0x4444444444444444,0xcc00ff00cc00ff00,0x5f5f00005f5f0000,0xffff3333ffff0000],[0xaaaaaaaa22222222,0xfc00fc00fc00fc00,0xff00cc00ff00cc00,0xf5f50000ffff0000,0xffffffff0000aaaa,0xf3f30000f0f0,0xf3f30000f0f00000,0xe0e00000e0e,0xe0eeeee0e0eeeee,0xf0f00000fafa,0xf0f00000fafa0000,0x4444cccc44444444,0x20a020a020a020a,0xaaaa8800aaaa8800,0x8800aaaa8800aaaa,0xffffffff0000cccc],[0xf0f00000f0f03030,0xf0f0ffffa0a0aaaa,0xa0affff0a0a0a0a,0xffffcc00cc00cc00,0xf0f0f2faf0f0f2fa,0xcf0fcc0ccf0fcc0c,0xcc00eeeecc00eeee,0xcc00ffffcc00cccc,0xcf0fcf0fcc0ccc0c,0x30f032fa30f032fa,0xf0f0fefef0f0fefe,0xfcfcf0f0fcfcf0f0,0xf0f0f0f0fcfcfcfc,0xccccc0c0ccccc0c0,0xcc00cc00ff00ff00,0xffff0000f0f00000],[0xffff0000fffff0f0,0xffff00000f0f0000,0xff00ff00cc00cc00,0x4444cccc4444cccc,0xfcfc0000fcfc,0xffff0000cccc0000,0xc0c00000c0c0000,0xf0f0000,0xff00ff00f000f000,0x303000003030000,0xfafaf0f0f0f0f0f0,0xc4c4c4c4c4c4c4c4,0xf0fafaf0000aaaa,0xfafaf0f0fafafafa,0xf0fffff0a0aaaaa,0xf0f00000a0a],[0xffffffff55550000,0xffffcfcfcccccccc,0xffff0f0fcccc0c0c,0xcc00c000cc00c000,0xcc0ccc00cc0ccc,0xaaaaaeaeaaaaaeae,0x3333cccc3333cccc,0xcccccccccccc,0xfafaf0f000000000,0xc0ccccc0000cccc,0xffffffff00000a0a,0xfffff0f0fffffcfc,0xfffff0f0f0f0,0xaaaaa0a000000000,0xf0f0000cfcfcccc,0x5555f0f05555f0f0],[0xa0a00000a0a0a0a,0xffff0f0faaaa0a0a,0xf0f0f0faaaaaaaa,0xfffff3f3f0f0f0f0,0xf0f00000f0f05050,0xcccccececccccece,0xffffffff44444444,0xaaaaaaaaa0a0aaaa,0xfffff5f500000000,0xdd55dd5500000000,0xaaaaaaaa00000a0a,0xdd550000ffff0000,0xffffcc0000000000,0xfa00f000fa00fa00,0x5555f0f0fffff0f0,0xfdf50000fdf50000],[0xffff0c0c0c0c0c0c,0xf0f020a0f0f020a,0xa2aaa0a0a2aaa0a0,0xf2fa0000f2fa0000,0xf0f0fffffffff0f0,0xe0e0eeeee0e0eeee,0xf3fff0f0f0f0f0f0,0x33ff30f000000000,0xffffdd55cc00cc00,0x22aa0000aaaaaaaa,0xdd55dd55cc44cc44,0xf2faf2faf0f0f0f0,0x4f4f44444f4f4444,0x33ff00000000,0xf0fffff0f0fcccc,0xc0caeae0c0caeae],[0xaaaaa0a0aaaaa2a2,0x33ff3cfc33ff3cfc,0x22aa000022aa22aa,0x3fff0e0e3fff0e0e,0xcc00cf0fcc00cc0c,0x3fff3cfc3fff3cfc,0xf0f0f0f0,0x3030303030303030,0xf0f0f0f000000000,0xaaaaaaaa0a0a0a0a,0xffffffffffff0000,0x3f3f3f3f00000000,0x3333ffff00000000,0xc0c0f0f0c0c0f0f0,0xfcfc0000fcfc0000,0xf0fffff00000000],[0x5f5f5f5f00000000,0x5050f0f05050f0f0,0xffff3030ffff3030,0xcccc0000ffff0000,0xf3f3f3f300000000,0xcf00cf00cf00cf00,0xcfcf0000cfcf0000,0xaaaaaaaafafafafa,0xaaaafafaaaaafafa,0xfafa0000fafa0000,0xfffff0f0aaaaa0a0,0x8888aaaaaaaa,0xeeee0000eeee0000,0x3f3f30303f3f3030,0xc0c0000ffff0000,0xfcfcf0f0fffff0f0],[0xa0a00000ffff0000,0xf5f5f0f0f5f5f0f0,0xaaaaa0a0fffff0f0,0xfffff0f0,0xf0f0f0f0f0f0,0xfffff5f5fffff0f0,0xeaeac0c0eaeac0c0,0xf0fffff0f0f0000,0xf0f0fffff0f0,0xaaaaaaaaaaaa,0xeeeee0e0eeeee0e0,0xaaaaf0f0aaaaf0f0,0xf0f0000ffff0000,0xaaaa0000ffff0000,0xffffffff55555050,0xbbbb333300000000],[0xdd00dd00dd00dd00,0xee00ee00ee00ee00,0xffff5555ffff0000,0x8a0a8a0a8a0a8a0a,0xfffff0f033333030,0xfffffcf0fffffcf0,0xffff30f0ffff30f0,0xfffff3f300000000,0xcc00cf00cc00cf00,0xfffff0f0f0f0f0f0,0xfa00fa00fa00fa00,0xf5f5f5f500000000,0xffffa0a0ffffaaaa,0xafaf0f0f00000000,0xfafaf0f0aaaa0000,0xfffff0f0ffff0000],[0xf5f55555f0f00000,0xa0a0aaaaa0a0aaaa,0xa0a0aaaaaaaa,0xfffff0f0fafaf0f0,0xfffff0f0f5f5f0f0,0xf0f0aaaafafa,0xf0f0000afafaaaa,0xc0c00000ffff0000,0xfffff0f0fcfcf0f0,0xfffff0f0f3f3f0f0,0xff00fa00ff00fa00,0xff00f500ff00f500,0xff00fc00ff00fc00,0xff00f300ff00f300,0xccccc4c4ccccc4c4,0xa2a2a2a2a2a2a2a2],[0x3333f0f03333f0f0,0xf0f03030f0f0000,0xcfcf0f0fcccc0000,0x3333f3f30000f0f0,0x3f3f33330f0f0000,0x5050f0f050505050,0xf5f5fffff0f0f0f0,0xffff0a0affff0000,0xf3f3fffff0f0f0f0,0xffff030300000000,0xf0f0fffff0f00000,0xcf00cc00cf00cc00,0xa0a0aaaaa0a0a0a0,0xc0c0ccccc0c0c0c0,0xc0c00000c0c0c0c,0xddddd0d0ddddd0d0],[0xafaf0f0faaaa0000,0xf5f5f5f5f0f0f0f0,0xffff33ffffff0000,0xfffff3f3ffff0000,0xfffff3f3fffff0f0,0x5f5f000055550000,0xa0a0ffffa0a0a0a0,0xf2f22222f2f22222,0xffffafafaaaaaaaa,0x5555aaaa5555aaaa,0xf0f0fafaf0f0f0f0,0xf0f00000a0a0000,0xf0f000005050000,0xffff3f3fffff0000,0xf0f000003030000,0xaaaaaaaaafafaaaa],[0xcccccccccfcfcccc,0xccccccccc0c0cccc,0xff00ff00f000ff00,0xffff5f5fffff0000,0xf0f00000f0f0a0a,0xc0c00000f0f0000,0xfc00ff00fc00ff00,0xf0f0f0fffff0000,0xf2f20000f2f20000,0xf0f000000000f0f0,0xaaaaf0f0aaaafafa,0xfffff0f0ffff5050,0xfdf5cc00fdf5cc00,0xf2fa0000f2fa,0x8000a0a08000a0a,0xcc00cc00ffffcccc],[0xf3ff0000f0f00000,0xfcf0f0f0fffff0f0,0x22ff20f022ff20f0,0xfdf5f0f0fdf5f0f0,0xf0f0c000ffffcc00,0xc000e0a0c000e0a,0xffffffff00000c0c,0x5555fafa5555fafa,0x75f5000075f50000,0x31f5000031f50000,0x55550a0a55550a0a,0x55555f5f00000a0a,0xfffff5f5f0f0f0f0,0xfa00f000f000f000,0xf0f030f0f0f0000,0x55555a5a55555a5a],[0x33333c3c33333c3c,0xcccccfcfcccccccc,0xf5f5fafaf5f5fafa,0xaaaa0808aaaa0a0a,0xfcf0ffffcc00cc00,0xfcf0fefafcf0fefa,0xf0f05050f0f05050,0xaaaa0f0faaaa0a0a,0xf0fffff0c0ccccc,0xcf0fcc00cc00cc00,0xaaaaafafaaaaaaaa,0xce0a0000ce0a0000,0xaaaa0a0affff0a0a,0xe0a0c000e0a0c00,0x88008a0a88008a0a,0x33ff030f33ff0000],[0xaaaaaaaafffffafa,0xf0fffff0f0faaaa,0xaaaa0f0f00000000,0x33ffbbff0000aaaa,0x30f000c030f000c,0xf3f3fcfcf3f3fcfc,0xf0ff0f00000f0f0,0xf0f0ffff0f0f0000,0x30f030f000c000c,0xc0c04040c0c0404,0xffff020affff020a,0xffff22aaffff0000,0x5555ffff0000aaaa,0xfcf0fffff0f0f0f0,0xc3c3ccccc3c3cccc,0x3bff0a0a3bff0a0a],[0x30f0bafa30f0bafa,0xcf0fcf0fcc00cc00,0x22aaffff22aa22aa,0xf0f00f0ff3f30c0c,0xc000e0e0c000e0e,0xdd5522aadd5522aa,0xc000f0f0c000c0c,0xf7fff5f500000000,0xdd55cc44dd55cc44,0x30f0ffff00c0cccc,0xf0f0f3ffc0c0c0cc,0xfcf0ffffccc0cccc,0xce0ece0ece0ece0e,0x30f0fefe30f0fefe,0x22aa000022aa2222,0x33ff030f33ff000c],[0x30f033ff30f030fc,0x33ff30f0fffffcfc,0x8888cccccccc,0x33fffcfc33fffcfc,0x77ff75f500000000,0xfcf0fffffcf0fcfc,0xf3fff0f000000000,0x33ff31f100000000]]
def stop_P4 : List (List Nat) := [[158,74,59,177,69,68]]
def stop_D4 : List (List Nat) := decS stop_W 30 [0xc3a93958296193a5,0x985d5120bcd19524,0xb512d973d35205a3,0x9d8e630a503a9797,0x63acd52290695d5d,0x5b7b51d96097b518,0x9751d962c0a51d96,0xd51865bfa5b933c3,0x9293919751203995,0x65d0a520665d3a5b,0x1975124c39195206,0x5e1d43919758a439,0xbb190a54375d397,0x3e8e51ab3c2d6951,0x9543b2d39752073d,0xab3c2da9528c3a93,0x3a93950bb3a90a52,8589]
set_option maxHeartbeats 0 in
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := levelStep_fast (nl := 0) (nx := []) (decH stop_P4 6 [5517840]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 30 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[15,21,26,9,0,34,7,10,356,3,13,57,59,71,70,49],[60,359,68,357,47,36,345,372,344,347,11,5,383,351,366,362],[19,67,367,365,371,56,349,384,352,348,29,360,69,361,376,176],[174,355,400,395,369,358,403,393,363,364,170,2,35,387,209,374],[79,378,23,346,171,25,368,12,379,380,353,187,74,354,4,33],[167,377,399,350,179,394,8,45,370,373,155,84,37,401,20]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0x9198bd688a063596,0x96b92033c3961243,0x8904f93b624c063a,0xc2a62087e4a1d362,0x89041bd2a6289040,0x939761218d060962,0x64a23a93976b923a,0xbb3a9612043997e,0x3764a20bb3a96b92,0x8504f997d61c0d06,0x9633a543a93c3976,0x8cd5b9a7d0637682,0x9620433985d61203,0x128c062c6804699a,0xa609a96150a7e436,0x77b6106097fa6805,0x512055d359610609,0x60925d7612fc379,0x379fa61062c70a61,294]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 30) (nx := stop_X4) (decH stop_P5 32 [0x9048d9252cd981c0,0xa05c4c6f9383c39e,0x51a21a7c6cca6490,89]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x959c961063797b6,0x90a68a2d94636186,0xb922966b361d9636,0xd633a610636963d6,0x62043985d1961891,0x63b7e612d9d7d63,0x9e6d6186369fa612,0xd6120c7e46612061,0xd963d7e62d9463b2,0xa3796294c0637612,0x961d90637b612d95,0x43a939761203d1d5,0x4d795120379ba629,0x79612003d7951203,0x182619fa612dbd43,0xd43d1d61806197b6,0xa612061963d612c1,0x6a1d33a612d9630,0x9d795206a1d30a62,4620]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 30) (nx := stop_X4) (decH stop_P5 46 [0x90a0ea992ada5695,0xb9997119a9fa0917,0x32323939c0b2a48c,0x3a4b9ac01690a91b,0x24bcc3b2bbc]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0x2073d3512d963fa6,0x6370d618047c1961,0x95b612073d636180,0x1826193a612b1d43,0x9455d361806190a6,0x9bd61805a65b612d,0x20674d59612d95a6,0x3a9762e7ed946361,0x61205a79196a7d04,0xe3919612abd43919,0x1201cd39196120f7,0x469cd6120695d0a6,0xd625bbd0445d6180,0xd95a609625e90445,0x5b61205a92d39612,0x552d04eb612d95a6,0x4619682d504f9762,0x6b9266b33c68e1d0,0x379ebd614c06369,0x12c1d4d1d196b92]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 30) (nx := stop_X4) (decH stop_P5 38 [0x5951569ecdc59159,0xda9ca09fc29f95b,0xd494a0190c90c910,0xd40d30d0a420d10,0x11b79995]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 32 [0xbb1961294391976,0x961204d1d196b912,0x239197612c1d4391,0xb76120cbd6096b91,0x61951d3a6504eb3,0x8e62061951d0a62,0x76124c6339612063,0xa3693976b9296339,0x939761433c397614,0x62043a9d1d6b9136,0xbd6196b922903919,0x6b929061976b9202,0xd06376b9290d0d63,0x76205a3a9796b93b,0x929aa637617bd063,0xc06196b920665d5b,0x63614b4c0636124,0xd6b90633c761218e,0x12aa4c636180460c,0x1228e0636]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 30) (nx := stop_X4) (decH stop_P5 44 [0x60d5896a215a8939,0x939d96a70907096b,0x97b1970d82839288,0x7a77ada5b8903b78,0x4986a4b2b80d]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x4 : List (List Nat) := decS stop_W 32 [0x609fa6c0d2063a96,0x39761047c1976180,0x612cb379761423d3,0x3d379612aa38e3fa,0xb920391951d61207,0xd193a614a2079196,0xd61206348e6120f7,0x2e943919612063ac,0x630a512b1d437961,0x7b612aa609fa61d9,0x2d7d66b361203919,0x463768a06375961,0x70d68a06379a6fbd,0x1204399cd6120699,0x96976120c7d19ba6,0x3a512466b9961437,0x610635cd7612610d,0x2065b7b612065bfa,0x932d6120647dfa61,73824]
set_option maxHeartbeats 0 in
theorem stop_I5x4 : LevelN true stop_T 5 stop_D5x4 := levelStep_fast (nl := 30) (nx := stop_X4) (decH stop_P5 33 [0xfa6bc90b59190d29,0x9a0d2979293a8b79,0x34ab12a8ac99b197,0x5719a9b0d347]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x5 : List (List Nat) := decS stop_W 32 [0x58e0a62043a908d6,0x612aac7d3ba61206,0x3693976143c2d697,0x69960463b2d761ab,0x6120609f6d612fc0,0x207919612039190a,0x699612aa8c63611c,0x61206368e610d0d4,0x6dbfa6120bcd33a,0x49643a93974cd612,0x2067cd3a643a9397,0xccd7961206378e61,0xa614391974961203,0x906190a622906193,0x79620f7d3a93a622,0xa063798e6120388e,0x8e79622906370d68,0x612038cd7961203a,0x435bd6189a6d043,0x63a970a6189]
set_option maxHeartbeats 0 in
theorem stop_I5x5 : LevelN true stop_T 5 stop_D5x5 := levelStep_fast (nl := 30) (nx := stop_X4) (decH stop_P5 24 [0x19dbcb3bb9a49a70,0xf97b29ab2eb29c0d,0xe9d0d21a094a]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x6 : List (List Nat) := decS stop_W 32 [0xc339768a2d4633c6,0xa62043b2d396147,0x18c063696063693c,0xf4dc9614bd049976,0x2d68a89043761206,0x66b3690a62466b3b,0x99a9768263a9ba61,0x9762043b8e796046,0x823ccd7961040d69,0x339761c0d2061961,0x3a68504eb3b68a46,0x62ca90a62296339,0xa9797628c063a962,0x9762ab3a93976243,0x1c2d93796243c2da,0x5d762a2d43a97961,0x614a2d9379604637,0xe7d62c629063690a,0xa612053d6fa6120,17181801]
set_option maxHeartbeats 0 in
theorem stop_I5x6 : LevelN true stop_T 5 stop_D5x6 := levelStep_fast (nl := 30) (nx := stop_X4) (decH stop_P5 29 [0x8ab9ea67abb1aa69,0x9e0d6aafb9921eb,0x56363aaababa4f0d,139]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x7 : List (List Nat) := decS stop_W 32 [0x8e0636125cd93796,0x7b61218d6339612c,0x9618699595163397,0x14b8c0636128c061,0x20695d5120379fa6,0x39196126c4391961,0x22cd43919612b7d4,0xd633c612d963ba61,0xb6829a2d463620e7,0x266b37b6106333d7,0x76cd68a204391961,0x196e1d0463761063,0xd0461976e1d20439,0x46376126379ba6e1,0xa68a06cb3768aaa,0x2ab63c2d610d0d63,0x8d19610bb630a61,0xa61aa6370a61204,0x1061970a6106320d]
set_option maxHeartbeats 0 in
theorem stop_I5x7 : LevelN true stop_T 5 stop_D5x7 := levelStep_fast (nl := 30) (nx := stop_X4) (decH stop_P5 31 [0x934936911d01d9b4,0xa31d621d4acb0db4,0xa9a41d630c0cfb18,0x5ab951de95ab]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x8 : List (List Nat) := decS stop_W 1 [0x186369ba6]
set_option maxHeartbeats 0 in
theorem stop_I5x8 : LevelN true stop_T 5 stop_D5x8 := levelStep_fast (nl := 30) (nx := stop_X4) (decH stop_P5 1 [4]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := (((stop_D5x0 ++ stop_D5x1) ++ (stop_D5x2 ++ stop_D5x3)) ++ ((stop_D5x4 ++ stop_D5x5) ++ (stop_D5x6 ++ (stop_D5x7 ++ stop_D5x8))))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append (LevelN_append stop_I5x0 stop_I5x1) (LevelN_append stop_I5x2 stop_I5x3)) (LevelN_append (LevelN_append stop_I5x4 stop_I5x5) (LevelN_append stop_I5x6 (LevelN_append stop_I5x7 stop_I5x8))))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 257 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[0,9,10,7,11,2,3,5,34,26,4,15,19,13,36,1],[44,8,12,33,78,27,25,6,32,60,47,70,21,48,37,40],[14,45,49,67,20,56,41,496,57,35,417,29,39,453,23,74],[89,452,560,368,69,377,549,433,468,353,446,51,463,442,410,59],[530,422,563,598,395,454,553,513,814,451,429,600,596,115,348,346],[800,350,356,609,84,359,18,535,354,627,434,411,601,363,459,440],[458,366,436,75,38,391,503,413,431,505,599,372,638,474,684,140],[618,386,585,358,626,473,490,498,62,480,374,71,572,603,441,500],[501,597,396,518,580,542,751,562,758,568,732,508,590,577,803,537],[552,493,786,713,782,783,461,671,672,660,457,479,447,448,469,382],[347,357,428,608,455,108,460,533,534,419,487,622,443,793,435,839],[492,462,345,566,481,551,403,573,526,654,398,412,409,387,392,575],[378,432,664,408,385,554,649,400,375,161,401,376,567,540,564,486],[545,539,402,394,804,423,588,589,767,388,437,189,373,606,54,678],[456,450,444,828,421,611,445,370,380,488,384,65,465,466,185,72],[110,595,725,383,470,471,584,491,687,614,367,769,701,464,132,405],[406,527,472,644,555,556,362,520,768,507,476,578,579,591,617,815],[821,565,524,749,586,777,781,752,546,499,149,592,506,514,569,559],[558,521,776,741,504,594,61,351,715,646,349,343,31,328,337,541],[628,477,371,831,583,364,418,416,420,281,619,523,175,414,525,426],[576,512,415,681,531,397,528,511,695,478,430,843,485,532,407,393],[676,639,381,379,650,272,587,746,28,550,169,168,689,581,124,331],[344,829,244,361,260,634,818,718,427,365,180,610,636,798,449,593],[467,840,399,438,178,502,717,637,675,390,404,156,736,682,795,766],[621,744,340,719,688,166,757,657,745,658,128,630,184,303,702,425],[538,710,475,711,239,770,547,731,730,92,613,439,509,182,181,811],[369,145,352,424,515,737,548,329,819,844,497,510,355,494,484,848],[742,582,849,543,801,81,721,104,332,612,516,495,759,278,536,561],[277,489,43,483,153,661,360,519,697,517,775,482,154,570,850,571],[314,747,389,544,734,827,522,574,24,754,772,529,557,816]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0xd0437185f3e0437,0x25e904f9c971289a,0xf91a725e90409ca7,0x185094d43725e904,0x17d43712890433b7,0x71289e0d04371850,0x69927d6120433c39,0x1d6185091d437120,0x850499772504e4d3,0x40c6188909b4371,0xbd61289049961289,0x5a609a961289041,0x49961256c0411d72,0x2d9423d637104d50,0x34972046a1d32a71,0x20bb43a972046a1d,0x8c043710b0463771,0x378205a63a972295,0x959c9712a0d0629d,0x25e90499ca718540,0x1202bd46197]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 96 [0x4b60d3b350d19419,0x92d96d92d92d92d9,0xd70d343434594d1d,0xa70d380d391939dd,0xa54a53edd3919397,0xdb4d5a4d4a54a654,0x1a1969719fddabc4,0xb5abb50b1edfa0ed,0xb89a0d03090d305b,0xd5f4de4dd4d0965a,0xd29b0d89cb724905,21]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x3d637b92061951d6,0x712040d699618042,0x3790d718591d433a,0x72504f997d629504,0xf93b712890430dc9,0x9043f92a782d2504,0x7d7229552d043728,0x92063a9771504370,0x370a74a2063a977b,0x128901d043729504,0x5d61d612890474d6,0x5004e4361d725044,0x397d72062d43a962,0x61504093b7718504,0x4f93b778504e4d1a,0xd71806359497250,0x1d04651d71850437,0xd61290637e9d712b,0x9da04371203f1db9,0xdc97829504ec6128,0xd0d4637128904e2,297]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 93 [0x262a92a915d26a92,0xfa55d45d35d25da9,0x8ad98ad98ad98ad9,0xc0d5695465ddb7d9,0xdd0deb199965369,0x85de0d0cfb75d399,0x68995d6701d4f0d0,0xed31cc0d05059505,0x1d1c11d193ed3e92,0xa94a9621d39331d2,0xda5d89697a71941d,14673]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x84d31d61250414e6,0x72a0d0463a972504,0x850409622b0463a9,0xd6250484d64d61ad,0x504f9fb62504f959,0x619772504f969d68,0x613bd04637712904,0x8c0630a71263ba7a,0x437124bd0499612,0x1850435bd7185a6d,0x9b3d750437b0d497,0x129aa46377120635,0x6cb37712466b33c7,0xc62904632a771290,0x61850412d6185042,0x95e9043718890499,0x49961b25040c682,0x3612aa63fa6124e5,0xa0d046197120455d,0x1234e0463712]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 123 [0xdb94951954545457,0x9694ed78919b95b5,0x63c5d5695ba5ba51,0xd393434343695ed3,0x401012c1d5d71d61,0xed19d947a0d4781d,0x694f5d691989e5d6,0x3c497ed06d5b495b,0x97a7994391d06b0a,0x70d7a719697a7196,0x8ed69789589e9895,0xa1d8016da1d0a1d0,0x2a79ed52a3a2a52a,0xb1d6492]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0x46197126bd04637,0xb712c1d04637122b,0x8046191a71804635,0x6197126bd0461971,0x8046195b712c1d04,0x6977180461942d71,0x104699749714b043,0x637b62954c04377,0x2d6120455d63714b,0x2b1d046097120633,0x46378046309a971,0x968a20463778a26c,0x2063db5971829635,0x465b717bd5043771,0x20461944e712b1d0,0x339712046198bd71,0xd94639bd712092d4,0xc7712d946354e712,0x185e904997104633,0x460971205a53d66,4716]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 133 [0x92b921b924cb9492,0x29a26d995cca1b0b,0x1b92b924c36db949,0x9a56d05cca46d1b0,0xb8da8aedc1d7db40,0x2a7bbed8da7b8da7,0xc90c9523a523a2a2,0x4caab66d10c9d1d0,0x3f96c376d4794779,0x5ae1d086d136c36c,0x29a959522922946d,0xed01aced49f1d96d,0x4b39fed0a00aeedd,0x4a80fd84a84ae9fb,0x71fd87ba6d858]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0x37959619c2063ba7,0x3a612044d4796120,0x61206190a6120619,0x4e046372064e63a9,0x9a61284e04637127,0x12037983d6120379,0x63f6d612063e6d6,0x63c971205a379612,0x718540921d612d94,0x47c19612d946309,0xb0d712d94631a712,0x1206370d625e9043,0x4635b71204379197,0x37120379d3d612d9,0x2d905a6371809b46,0x3a91a7fad2046361,0x614a203693978046,0x2d9437961263393a,0x6cb37150d2063771,77216]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 230 [0x910131093102fd30,0xfd0b6d2910109010,0x635d20d6dc6d603,0xd7fd296fd5fd64fd,0xd2f6d6d6de6d6a02,0x6d12d9fd8fd6a645,0x96d939d939d9396f,0x390b39d939d9afd3,0xfd1bfd390b390bd9,0xdfd10907d3122d0c,0xd8f9830930317d13,0x8f947d8f98437d27,0x9efd0c9005df932d,0xd37d00e2affd080c,0xa082a867d2a80957,0xeca1a71969191a01,0xc2da2da5299da210,0x99a77d0a9a0a42d5,0xd6ac96ac96ac9698,0x130e01c97c20e721,0xe1ca87d6bca1a8c0,0x7d3122d050e41d40,0xb7da7d1a80982099,0xd2770e523a2f960e,0x9a98b062d39a9952,0x959c7d059059705,0x470d7d9c9b57d9b]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0x263fa61258c042c7,0x6b3697180637b618,0xd71063690a614a26,0xa43796150d2063d4,0x97125e90412d7126,0x204394e618205a61,0x4619612043d1d61,0x6197e1d2046368a2,0x1d204619612abd04,0x939712a4e046197e,0x20b4e4637229043a,0x3a77b91266b36971,0x120633aa4d712063,0x9597120437920d7,0x7120463c4e718063,0x8237959618047c63,0x3977b91203693971,0x92063693c7124369,0xd2063667d820636b,0x1850d063612a]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 199 [0xe7df980e8698981d,0xdf9f7d82d8f972d8,0xaf918d808d8f98e4,0x9f984f4df928d89,0x8d90e48d38d5aa90,0x78dac68db0ea0e75,0x90706a5a6a5a88d,0x92921b691010901,0xd73a47d218de7d8c,0x2ab998dc0e2a3ab1,0x79292d79212a1a8d,0x927921b8d26d2792,0x229a9c8dd0e12127,0xd2792792d8d79279,0x329a9295929e8d56,0x1d09493bc3b5933b,0xa2d7f0e78de0eaa9,0x5c5249cb10090b2d,0x910901e9a52d999a,0x9cc21e60d11e310,0x1e591d31e3938b03,0x101007d1010188d4,0x3101010130305303]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0xe820636120437977,0x3d1d71805a6096d4,0x6180460919712046,0xa206359618504e4e,0x465b78a20639a68,0x6120463f4e7135d2,0x1063697711c2d963,0x70a7b9120610d6b9,0xd78295433a612063,0x925d77150412d790,0x612046305e715040,0x60971a712062d419,0x4196ea8504eb6104,0x182632a59712053d,0x4391971850499597,0x2290439197135d20,0x6339771204791961,0x771294633977b912,0x246372d6290463a9,0x89d1b206361]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 177 [0x83101097d1010101,0xdabf98ca851ef91b,0x4c2ab984f9872dc2,0x9ca66d1b9b5d2ab9,0x7927679619461e71,0x8d7936d2d81e771e,0xaba209d76d37963f,0xa0090a9b090a090,0x2020cc29dfb19d0,0x1e101d742c21e2d2,0x299ba39d4891a1e9,0x59d159d40202049d,0x2124a12dc169b1e1,0x31df2dc1e669d199,0xb593b96d99495929,0xecd1e08c661d79d3,0x89d09fce1e03d009,0xd6ca9d00d0ccc99d,0x1b9dbc400dbc4b61,0x35050501010]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x40c49715042c70a7,0x25e904998b725e90,0x635971289043f5d7,0x71209b6359712da0,0xa0639a714a263397,0x43771804699612d,0x128904314d712989,0x61d725bbd04361d7,0x205a6097725e9043,0x15e61250cbd40971,0xb71250425e612504,0x6369772552d04f9f,0xd61229466b3714a0,0x820603d614a20610,0x91961209b630ad71,0x2d95a636971205a3,0xd7c971205a637971,0x28904321d7150411,0x437735e8a5043771,0x92d4637d7182d50,0x12092d4642d712]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 108 [0x6e5d10d1910d13d4,0xd8bc9d0097c9749,0x2e3123d7af1e14f,0x10d95d891433d31d,0x2719d9d8e9d4d9d8,0x9d06b8b0419eb419,0x1017d1010120202f,0x59f1d43d290c9310,0xad59059012e590,0x532e01ad1a87d22e,0xd4d2a098c80927d8,0xdd0d2ad42e28df7d,0x509db0d5a949d11]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0xd0d637b912061977,0x7b914b06377b9120,0x2d9636b91206333d,0x697120bb4369714a,0x120bb63712dbd463,0xebd711c20a9d36b9,0x1205a65b61204379,0xd040971205a647d6,0x2d2504f92a718543,0x437122d50430d772,0xd4391971219d45e0,0x7b912aa637712092,0x6355e7b91206320d,0x636182063ba71204,0x2950433a77199d20,0x5a63697125a66b36,0x46361205a6db6180,0x9719c206377fbd20,0x2aa63771250474d5,0x9714a206320d714a,0x14b246b36]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 139 [0x2d71d99d3ad2053d,0xd5d4ad62e51d52e1,0xa090a82e72e35ad,0x96ad500a090a9c09,0x2b27ad90d53d6ad9,0x92e03a9041da98ad,0x24a2b2e24a2a2e2b,0xad1b73d63d243d4a,0xe828c2e523a28289,0x59f1d293a69689d2,0xd3cbad0aad592949,0x93d039accad20983,0xaae2e0aab2d70101,0x9008d1bdadaa0aa0,0xd523a585832d82d0,0x27927927927958a3,0x9006d30ead3]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0x6372d77b912d9636,0x9712a0d0639a7124,0xd5e90437122b0635,0xa714a20d0d637202,0xa20bb6371206369b,0x4377b91b2063614,0xc0d5043a4d71c0d5,0x465e612894372d61,0x3d71250375e61250,0x9085e3615091d436,0x97205a3a9396128,0x20460cd612595e04,0xc063771204665d61,0xd72890432a8b7124,0x439197135d204651,0x9229aa06371200bd,0x6375d61206f4d36b,0x6971229fc0637204,0x206a1d36b9229063,0xa90a62063a93a6b9,8291]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 177 [0xf2e0ad7d090a090a,0xc90168d13efad03e,0x62d089a8d491c92,0x85d62d0bd20db3d,0x71bdd0da2d350505,0xe5905989a91bd719,0xd590b43e5933e023,0x8a193bd02bd590a4,0x55d28a28a253e8a2,0x9539573e3953963e,0x80dc1d4753954bd3,0xe3c49592959a9b0d,0x14ac3d14a193e383,0x5795795a3e14a616,0x3d52d795795d3d79,0x8d35bd35f9dfad3e,0x39539bb4bd395395,0x8bd67bd6bdb3e390,0x3e39abd9bd60c3e0,0x6f3d6ae3e0606bdd,0x9f3d6abdcbd6abbd,0x4ef3e6a66a67bd3,3597]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0xd04a5e7b92906376,0x25da01d043712541,0x9f2d615e0d040977,0x97125cd963615049,0x82fc636b92290633,0x3b0d629da0463771,0x7712906375978504,0x906379a71243a939,0x633a7124c063612,0x712b5e046371c0d2,0x89c06361a7d04637,0x40c6b922906a6371,0x2950430dc9725da0,0x46371206332dc978,0xe904f97ad712c5e0,0xd3971201cd619625,0x1436939761204357,0x96369714a2d90637,0x7971243797611c2d,0x6cb360d711c2063,18]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 148 [0xdbd00d3c71dc1d43,0x4724eb2d43414efb,0x1a01a01a04d01a0,0xd60d79d34e51d3,0xe343022d10101c7d,0x4b00943486d36944,0x9dbad3ad4ebdbc0c,0x75d419d4ad2bcad8,0xbdb9d49560354e47,0x6045fbd41010101d,0x2922922962919b1d,0xa25296229229264e,0x24d0900cd14d74e3,0x94e4b8b14d84eea0,0x90b3d09709cca4e,0x31eab4e199091cd1,0x3034dc4e309ec109]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0x4dbc971b250413d6,0x7126c04619712890,0xd046378a20d5e463,0x971046305d7712b7,0xd04619712b7d0461,0x7124339720d7122c,0x633a7a60463a9749,0x3a712e9040d63712,0x50437c6d78295043,0x633cd612504e5e61,0x43712047c6097120,0xa2aa04637ac256c0,0xc65b78a2047c6378,0x72552d04f9612047,0xa20619712e906359,0x6376120bb4196184,0x612e90639a767d20,0x2063d4d6150d0637,0x49962295043f5e71,0x1a0d046377185e9]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 104 [0x49230d4944d19e93,0x49230d2cd4941792,0xbde4ed4e074963cd,0x910101610e2d12ce,0x21905e71969f4e4,0xa2124cd792792102,0xd0949719eb421523,0xd040d06015e54d03,0x4070404070453d0b,0x19fbd30605060303,10151]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 32 [0x79c9712890409c97,0x185040921d712043,0x50433b71047c6377,0x6971820479197829,0x2006e463711c8063,0x27d7712890416e61,0x50440d9977150499,0x33cd7725e9040c61,0x3612026e46371206,0x2c1d4619612c1d46,0x419771046195b771,0x7120ab61977120bb,0xab6377120abd0d63,0x7120ab6333d714b0,0x26cb3771046357d7,0x9fa61289e9043718,0xe61206097b612060,0x62d436971250436,0xe712f9dc4d043712,0xc20632a712046346,25]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 99 [0x9dce3d64d42d0719,0x492b520d090fcec0,0x194db94de948929,0x92b9298db92b9492,0xb92b9225eb92b92b,0x40d5cd9ad69d292,0x1cd14d35e6cd040d,0x63da6d68655e45e8,0xd8c2db4d65e16d68,0xd8695e885e675e72,0x6e9d8c4d67cd8673,0xc9349120269192]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x13 : List (List Nat) := decS stop_W 32 [0x46197714a2039196,0x37712aabb4377182,0xbb4320d712aaab6,0x497120ab6320d712,0x2d96369710d0d463,0x79711c2d9063714a,0x12062c0a614a2063,0x9c971204356e797,0x1850cad096188904,0xa543768a206a4637,0x197125cd96369788,0x4619749711c8206,0x4cd712d946320d71,0x12466b3497104637,0x9c99a712fc063497,0x2290635949712060,0x4370d7185499596,0x7120439194972295,0xae946371aa463749,0x377184a06369712a,1235270]
set_option maxHeartbeats 0 in
theorem stop_I6x13 : LevelN true stop_T 6 stop_D6x13 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 109 [0x40d590a5e59a959,0xb5e1afc059059c9d,0x903d1090b3d7090,0x81d18cd6134dc5e3,0x13d1bbd638d02d16,0x5e78919d5e3013a6,0x7ae97e947911969e,0x54dec090090719e9,0xe6b06e01a9cdf5e0,0x7c76d1d3026e4016,0xe7c133d23d123d36,0x6a9956e6a5946e36,0x701a20d09066e9cd]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x14 : List (List Nat) := decS stop_W 32 [0x7499a7182a2d4637,0xe7106cb374971063,0x890413d612046366,0x476e6128904ec612,0x615e904997712890,0x504ebfb62504eb3b,0x371a710637591a72,0x71504386e7718904,0x45d49612423d66b3,0x96ea28904f962504,0xe0d04097204685d1,0x99714633971a7185,0x77d42c712504b4d,0x6e625049961d6125,0x72063a9ba6850439,0x5040976150435cd7,0x1971504339d77b6d,0xea504eb7610b2046,0x635949620463a6e6,0x12063bab6e718]
set_option maxHeartbeats 0 in
theorem stop_I6x14 : LevelN true stop_T 6 stop_D6x14 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 124 [0x96eacd486ed9076e,0x9651929892999397,0x6919619eb1cdc651,0x6e6be9a6e7d2dbcd,0x50dc6e361910d60b,0x95295d6e29529329,0x64d295295aad2952,0x69369dcdccd9a74d,0xb1e9f6e1e6e18916,0xcd060607ad0ecd60,0x945495e941940ddf,0x39bb5391c4694196,0x3d13fa339539507e,0x1dda93fa31fa3fa3]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x15 : List (List Nat) := decS stop_W 32 [0xe03d9d71c0d20636,0x6e715042c76125c6,0x50412d761509b43d,0x37725000d4361d71,0xad2504f968a504cb,0x3ba7229504b4d378,0x95e904377120c7d6,0x5d78504f9c94972,0x47c6375d7156c043,0xb725094d4f93b720,0x959497250bad4f9f,0xd625e6e043612069,0xd40c49725da04ea,0xa71804609c972500,0x25c03796ac504371,0x33a71206370d4971,0x2d9437969714b206,0x6c9712062d460971,0x50409b0d612053d4,0x630a71826375972,0x14b2d94369712aa]
set_option maxHeartbeats 0 in
theorem stop_I6x15 : LevelN true stop_T 6 stop_D6x15 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 84 [0x16a2d9bd317ec6d1,0x3c5d3532dd747a43,0xa9ecd3dd27e1dd0,0xc9197957953c0d19,0xb74c94168a84d194,0xdc9010101004de9c,0x999099c637e37c84,0xe0769196997b5050,0xc783d4975dd4dd47,154]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x16 : List (List Nat) := decS stop_W 32 [0xaf6e782a2d463a97,0x182d943797120633,0x6d4371040d637497,0x541d0437718541dd,0x4d9a7dad20637629,0x8a25fc0437120635,0x379697250499b0d6,0x6120d7d636971804,0x7d04f9618543d409,0x61204391951d7258,0x6369fa714a20379,0x37b712063697b712,0x2504f4dc971206a6,0x43797243a939761,0x7120633a63d712d9,0x2063fa712063397b,0x7e7122d204619718,0x854cc996126c0630,0x499759719c063761,0x97117e2046197150,0x127e20461]
set_option maxHeartbeats 0 in
theorem stop_I6x16 : LevelN true stop_T 6 stop_D6x16 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 136 [0xb092ba9d967e057e,0x9408040408047db9,0x90698966989f8d4c,0xa87e1ad85a77eea0,0x495945457f9797e5,0x99c25d3a59993cd,0x7eb7da7e393d1091,0x82d0a7d5b63d32db,0x7cddadc7e73d5a29,0x906ddc3d84c94c98,0xde7ed7e0c07dd390,0x904df0ddcdf7e3b,0xe318e4008e8dd407,0x58e85948e38e5928,0xba3dc2d68e2bd0ad,0x78e1f2d729267d05,0x49229288e701f2d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x17 : List (List Nat) := decS stop_W 32 [0x2037961204379697,0xc9715049979a711c,0x6360d59712060959,0xa720463b2d697120,0x7d630a712091d633,0x712077d630a7120e,0x439ad710b206c3d3,0x5000d43b0d72509b,0x6939718203795972,0x714a266b3612d943,0x437e76120f7d633a,0x2a71504376cd7150,0x1d439196802d5043,0xd6104619742d712b,0x504f93b7125dc410,0x6361247e0463782,0x7128904360d7128c,0x5057e36825040c2a,0xeb782504e4dc9712,0xa204636971889043,0x12047c33978]
set_option maxHeartbeats 0 in
theorem stop_I6x17 : LevelN true stop_T 6 stop_D6x17 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 122 [0x393d1099bea00901,0x4cbc3d996acde969,0x75b7a8e98e795343,0x5a5bd5a38cd5a65d,0x74c94c9f3d5a302d,0xa0aa0aa090169895,0x8bdb8eb6d2b0aa0a,0x89bcd4e9419e90a9,0x29a929a9290e1d29,0xc3029dde8d42dc8d,0x6d449549ba50d65d,0xe8ed8e5ddc8e4dde,0x80d89a0d47cbd48d,0x189f5dbaa5d19f8e,0x4dd3dda209e77d79,6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x18 : List (List Nat) := decS stop_W 32 [0x63597120439191a7,0x120439195b710b20,0x3ba61204391942d7,0x971206315d771826,0x2b635961850411dc,0x339726c0463a9712,0x612063ba778a2046,0x295e9436126339ba,0xdbfa712060925d68,0x612046367e712504,0x5047cd3a78a04637,0x8d729504373ad712,0x2046377e71204630,0x97712890434ad71,0x26c4633971c4d043,0x504f96504f97fb61,0x6125049970d782d2,0x9463697712aa63ba,0x697710bb4369771d,0x1206315d610ab63]
set_option maxHeartbeats 0 in
theorem stop_I6x18 : LevelN true stop_T 6 stop_D6x18 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 140 [0xba92d599944d5999,0x936d49594c991ccd,0xd5cd3ae1d43d5a9,0x8d59992cd4959993,0xd54d101019dd3ad,0xd1b91b91fcd334d2,0x9e7792495bdd49ad,0xa90774d79d3d92d1,0x8628282889719070,0x49699a3d39d85282,0xcd2adb8d432dd499,0x9ed2d4e3dead74d4,0x2bdd30dba2898dd2,0xc939add44d198949,0x1d36341969469469,0xea070203dd84d361,0x3060624d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x19 : List (List Nat) := decS stop_W 9 [0x410d3a6124637977,0xb7125040932d7125,0x463c2d771289043e,0x697712ab63397712,0xc6106370a618463,730372]
set_option maxHeartbeats 0 in
theorem stop_I6x19 : LevelN true stop_T 6 stop_D6x19 := levelStep_fast (nl := 257) (nx := stop_X5) (decH stop_P6 43 [0x1e2d0139e3eafc10,0xdd0cd49e7cdd0d1d,0xea7dd24d6cd0cdd6,0x45ad29d13d40dd2c,0x83d12d47ac8ad01d,0xe93e93e0da9d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := ((((stop_D6x0 ++ stop_D6x1) ++ (stop_D6x2 ++ (stop_D6x3 ++ stop_D6x4))) ++ ((stop_D6x5 ++ stop_D6x6) ++ (stop_D6x7 ++ (stop_D6x8 ++ stop_D6x9)))) ++ (((stop_D6x10 ++ stop_D6x11) ++ (stop_D6x12 ++ (stop_D6x13 ++ stop_D6x14))) ++ ((stop_D6x15 ++ stop_D6x16) ++ (stop_D6x17 ++ (stop_D6x18 ++ stop_D6x19)))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x0 stop_I6x1) (LevelN_append stop_I6x2 (LevelN_append stop_I6x3 stop_I6x4))) (LevelN_append (LevelN_append stop_I6x5 stop_I6x6) (LevelN_append stop_I6x7 (LevelN_append stop_I6x8 stop_I6x9)))) (LevelN_append (LevelN_append (LevelN_append stop_I6x10 stop_I6x11) (LevelN_append stop_I6x12 (LevelN_append stop_I6x13 stop_I6x14))) (LevelN_append (LevelN_append stop_I6x15 stop_I6x16) (LevelN_append stop_I6x17 (LevelN_append stop_I6x18 stop_I6x19)))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 617 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[0,9,4,11,2,1,3,6,10,7,5,8,12,14,27,19],[13,25,15,32,26,16,22,37,30,48,18,41,36,17,55,34],[20,40,62,23,46,45,24,28,75,52,35,33,81,54,43,39],[31,50,61,21,92,65,38,192,98,108,79,88,60,163,51,119],[89,83,834,58,853,930,111,64,42,102,78,49,888,449,76,630],[958,117,671,433,932,730,486,416,801,681,1172,425,820,835,666,373],[526,104,114,443,538,783,1401,620,610,556,100,779,608,374,63,126],[1194,1530,67,790,586,764,499,751,924,267,583,194,926,800,910,398],[415,944,460,707,859,806,309,456,498,1336,1378,468,780,387,276,667],[673,399,1419,59,426,571,913,653,390,752,1420,197,612,868,124,66],[974,73,503,428,672,564,674,664,341,523,622,230,559,1392,553,634],[93,635,927,540,844,1076,444,1439,581,1293,845,1235,863,1509,891,488],[712,658,706,1371,549,959,534,469,697,566,889,536,693,793,570,554],[970,920,732,684,557,691,791,832,591,29,572,575,726,625,624,44],[385,627,127,640,419,370,405,138,558,955,807,884,472,759,1147,333],[600,941,346,347,348,338,917,772,892,921,1493,855,767,604,694,952],[605,902,866,389,247,298,295,531,629,574,223,380,299,852,788,765],[631,507,794,951,761,1480,595,231,690,173,198,422,258,1416,1067,897],[224,430,826,495,210,755,234,431,828,1088,613,409,584,954,454,817],[541,413,383,945,838,585,717,839,77,378,960,1026,914,569,739,843],[942,125,397,364,1129,371,1350,1179,1394,368,675,565,705,1434,482,483],[594,1046,414,847,491,840,1159,718,784,822,459,400,786,401,654,870],[376,384,999,797,628,803,644,432,696,434,56,597,396,1013,1306,377],[1367,1123,135,614,1175,682,417,402,429,356,323,349,386,1523,661,662],[663,1377,388,815,641,642,524,355,883,785,357,201,683,1075,890,438],[96,410,727,441,411,528,1193,1016,668,548,953,567,738,728,1001,555],[1273,1234,685,657,1291,1276,919,686,678,824,878,1099,894,475,1497,1370],[770,420,912,896,476,1491,535,502,723,509,724,588,676,611,1219,1220],[394,928,1404,510,877,501,484,1098,846,473,871,480,1346,157,451,861],[580,1085,1397,698,515,1426,598,462,544,922,744,599,923,908,1035,496],[485,669,1137,1292,621,1074,214,799,1299,512,593,505,1206,1042,362,136],[929,918,936,1002,492,1110,427,1150,403,474,504,1154,511,850,756,470],[851,900,533,369,1344,220,633,494,592,1249,1139,623,1277,1164,1265,1218],[1287,1180,643,279,1167,275,757,266,86,573,907,560,616,655,760,561],[982,1104,587,782,1160,722,607,618,652,677,617,563,602,547,769,933],[407,353,412,97,645,1021,53,490,1398,734,916,938,1205,639,1005,875],[1399,659,836,1521,709,1526,248,989,762,763,637,931,489,1422,1312,695],[862,471,943,745,720,746,778,748,638,776,901,948,1338,406,1383,219],[133,773,715,1391,957,950,1316,687,947,704,225,255,1502,802,810,1410],[949,1427,925,708,775,831,721,898,865,899,424,646,812,811,236,212],[160,1551,241,946,1230,1372,336,869,842,841,813,84,529,829,350,915],[191,551,568,636,284,615,1355,827,358,980,199,1022,263,330,665,274],[1514,372,856,1064,1065,961,237,1342,251,998,1012,818,293,1522,703,887],[375,656,578,962,1345,796,359,360,798,361,1023,1114,392,579,393,1435],[271,130,308,650,911,736,391,647,986,259,128,680,1211,1413,351,320],[1227,1208,477,1415,576,408,439,1190,1207,1112,539,514,354,737,105,713],[313,436,150,1471,513,716,527,837,731,461,903,183,857,172,1053,500],[848,1489,1122,895,188,186,854,1496,1069,1490,508,1465,452,147,1436,821],[1395,1226,771,525,609,1388,729,70,1101,481,250,1169,440,881,983,442],[742,700,516,984,1322,304,302,318,315,886,445,446,743,447,702,518],[448,545,768,1113,1102,465,679,95,874,880,506,1152,1151,453,437,497],[1178,1034,714,626,542,543,971,774,458,1409,606,532,589,1478,741,758],[1297,1143,1077,232,352,1376,537,825,242,1149,867,144,872,873,1125,291],[934,1531,976,139,688,988,979,152,648,1117,879,1195,141,860,1325,582],[1006,996,269,113,326,1508,885,787,493,365,849,692,1209,660,208,1198],[562,1091,1109,1210,1481,590,165,753,754,1281,455,1182,520,670,1353,262],[1204,1240,781,994,1060,1241,725,978,206,1078,651,69,479,1082,366,367],[344,286,997,1199,216,435,1019,1469,1043,1405,521,466,467,487,546,632],[1083,1084,1106,1044,805,522,1120,1045,1411,1328,740,711,1119,1340,94,1406],[939,1335,882,1339,1004,1331,789,1303,418,749,603,1165,735,893,719,205],[1479,282,552,975,1007,1473,517,463,1024,747,601,766,985,1224,1337,710],[1050,1549,327,995,457,699,1457,1461,240,1363,129,1499,733,905,940,1507],[777,1362,1318,450,1553,1348,550,1357,935,977,968,969,381,1403,322,379],[814,619,1447,864,937,123,830,1354,596,1500,819,795,1498,273,809,1301],[965,1231,904,1402,221,1264,1213,217,421,689,530,1477,1278,519,808,1451],[1189,464,1192,858,1330,382,395,649,804,404,577,243,345,270,423,1349],[750,956,1181,876,816,222,701,342,792,478,1072,1008,363,906,833,823],[1432,909]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0xd04371e5d5043497,0x7125a6d04371850e,0x2504db712519d043,0x1a71256c437a71bc,0x437491a88a50437,0x32a811ed25043715,0x1825fc43710b2046,0x42c6ac250432ed7,0xd8b718509b437125,0x1250412d61250410,0x5040972295e90437,0x22d250432a8122d2,0x1d712504a3d31d71,0x4332d71250430d3,0x1d7b6d2504096125,0x4d85040971850431,0xb612504a3d64d712,0x2504f9fb62504f93,0xd5971250430d64d7,0x5043db59818253f1,0x12040d6349712]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 353 [0x29472940294044a4,0x592a92bab40fbaa9,0xd55953dd52dd591a,0xfa9503dc9a9593d,0xa91aa903dd903dc4,0x524a2525192513d2,0xdd5d40f354919292,0x5dd7529535cb5ec4,0x9409409409573cb,0x290d0259405946dd,0x694f94f942902020,0xa4694694f94f94f9,0xd69dd58dd257dd64,0xe40f0bddadd5a67d,0xd50989bddf40f5fc,0x93949090b094acd,0xdd64a6090b095095,0x96ddd6fdd5edd25d,0x949150f0ed3050fc,0x93c939cb0d49a0dc,0x2525192513d239c4,0x31913d261ed45295,0xd8192ed292329232,0x59282838283833e,0x6595ed0594ed0595,0x50f2523d623d2525,0x101fb1623d66ed52,0xed17350fa9133da9,0xdc0d23450f19297,0x68ed59559059529d,0x6bede0daed9ed47a,0x67a63d53d0c7a43d,0xeede0ddedced2f0d,0x3d573d257af0d67a,0x984fed84847a47a8,0x141414091b91b91b,0x98a090fd609693d,0x96098a6090a3d096,0xb3d098a098a0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x43c6d8125dc6a437,0x25040c2a612541d0,0x3ed43725040c496,0x78120629d3c97185,0x4e2d1a7152b04309,0x9725da043ca71850,0x5434ed7104d50434,0x5ed7189c50437182,0x71263597a6125043,0x463a978820463a9,0x437125dc0437812,0x125d6d043718c5d5,0xed0437120458d377,0xd729504374971256,0x5043f6d7125043e6,0x7c971250437ed712,0x1504097ca7150409,0x4339d71504f971a7,0x71258ed6a4371250,0x349ca7ea2506a4f9,34052]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 370 [0x19550faa75019050,0x1fd7da66919c9695,0xda700d3fd7da62fd,0xfd2fd5fd4fd2c3d6,0x202a9da525da6da6,0x80868a925650fa9,0x868080850f750f8,0x7fd53511a1510808,0x49199fd297ed28fd,0x93434f94f94f9423,0x22979491a19afd22,0x3d1d3d1d3d129719,0x902020201d02091d,0x95691a6919695692,0xbfd0905b10b90c96,0x989b50fa50f950f0,0x4f3de3dcfd069896,0x9efddfd0b9089489,0x914d14d06ffd04db,0x8938903000e89698,0x44d310e34d24d03,0x90a90190aa30e20e,0x5d9dbc50f51a5c50,0x3393397793733937,0xb1d9691691339739,0x57279c340e57091d,0xc21c21c27d50f11d,0x292d954d254d2321,0xe54d1c292c92923,0xe0e50f595059295,0x5d97950b59559026,0xa535ba5590b59559,0xf80e70e5ba5ba5b,0x329764d39b7373f5,0x7945947353295737,0x160f060f594594d9,0x599525594594260f,0xe595595997a0c559,0x4d095590c5950c90,0x95360f0927]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0x3594971250439ed7,0xd718295435971206,0x461951d712504370,0x371229aa04638120,0x90432a766d229504,0x49712890438b7128,0x89043aed71289043,0x4d618500d4349712,0x295437bed7125047,0x9d04372504361d61,0x8185040993d71254,0xb6a437150437c949,0x1a815043eb771252,0x5043f94971850437,0x37125e0d04307d88,0xdcf0d4371ced2504,0xd7124d2504db7125,0x8904349718504390,0x43781b250438b718,0x1d04360d812501d0,0x1250ded4371250]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 367 [0x82828282828287b8,0xad0ec0e6b0ea0e8a,0x68af0e621de0e398,0x1e1984d8a68a619,0x9a4d09a4d6f0e94d,0xa5919590911ea4da,0x921eb0e8a598a598,0x86c8685931e460f1,0xc760f660f839560f,0x1e6c8651e41e8686,0x6b48471e86c86c86,0x4b4d860f6bfa6bfa,0x4d672972964fa409,0x4d392901b0960f2c,0x91e81e39a60f29d,0x60f3be4db60f3929,0x3b296939f4dd60fc,0x9e60fa1e22969e4d,0x15d19229493905d1,0x4d070ff60f3b2949,0xf3b293b39296939f,0x198b2298b2969170,0x1e199a4a298b498b,0xa25dc919270f25db,0x9509c925dc95199,0x70f470f7370f6095,0x94a89da727da6da5,0x89d9894a892894a8,0xd35da9289289dbab,0x55da9195b2a91945,0x70f717157670f195,0x1d3535053a953177,0x70fc1e3575d65d73,0x15970f41d1612918,0x98d94978f9654af9,0x9505b9584a849db4,0x251929d1e25b975b,0x229193191aedd229,0x939e1e2291934919,0x915d491922949394,0x90b0902e409f1e22,0xb70970970939490,0xea1751d290b51d67,0x18141db1d9181]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0x33b7818504309598,0x7185f0d043712504,0x50430a7120423d63,0xb3d7125043eed718,0x25043fed71289043,0x4377125da04cb381,0x8254359c98122d50,0x484d3718a5043771,0x712504359d72506a,0xd50437712504369d,0x80b250432aca8102,0x46377122906a463,0x712504e2d31d7129,0x1fd4371504370fd,0xd371252b04378125,0x43093fd7125042f,0x3fb779d825043715,0x8125094d43718504,0x17d437125e0d0437,0xd71850434fd71250,0x182543f2]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 391 [0x71d12e61d15a15a1,0x2e63d32e522e27b5,0x8a0b94b050b905a4,0xe9452e8aa70f4e94,0x48a4e939b70f48a4,0xdd219e972e62e48a,0xe4919229193191a8,0x9759329193491982,0x249785d597d94975,0xd9e70f19d70fc70f,0x91922949da05d49,0x92e090b094a097b2,0x992e0b092090b09,0x95d99373090b090b,0x80ff70fa2e505195,0x61d8991901975050,0x7373707373297b2e,0xa81d5595598ed559,0xd97948c4581d5997,0x434548c90e474524,0xd949479494347943,0x5349e0d449434494,0x97f9735053535329,0x943409c2e05c6b0,0xd2eb5d339309a5d3,0x4d280fc5db4d180f,0x39e5de2ed5d20e32,0x1e211df2e3093909,0x3e292329232319d,0xf353295cb3530519,0x92792d92a95a9380,0xa1ba1070391714aa,0x291c9113eba1291b,0x43404324343113e1,0x5d50991df5d09243,0x190209f5d480f09f,0x1973d29219329193,0xd97951a592919349,0x64df96529523e595,0x595d9795095933e5,0x9143ea911a15580f,0x7397197a915680fa,7444249]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0x2063a9625c063a96,0x33a784a2063a96b9,0x250433aa4d812504,0x50437125091d4371,0x7a7185049965fd82,0x2504997a7125040c,0x49977125040c771,0x710b2504314d8125,0x2b0463712a0d0463,0x321d718046309712,0x971804631a718254,0xa04637815043f2d4,0xa8b91250410d712d,0xb250437180b50432,0x7125049927d789d1,0x2046371250440d99,0x818250409c981e5d,0x43c97182504f9c9,0x825046fd3097ac25,0x630978122952b043,4612]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 449 [0x6060601b41b40606,0x8969780f89089690,0x6880f7967953e69,0x1b073e63e644dbfd,0x980f61b891b89089,0x93e04d0683e79679,0xd5b3e19ea579a3e6,0xc5d3e7c3e1916d06,0x92e3e75d9db51a55,0x926d0930991d26d0,0x5a15a10926da80f0,0x1f3e9a12914b1fb1,0x14b1b80ffb04e36d,0x94b46d9b14efb129,0x4a509629e1efb4b2,0x2e0960924e09509,0xd0900d0924e092,0xb499a1926c80f209,0x9a4919c92926292f,0x4e353569da529532,0x195ca19573500d53,0x54e359b44e5759b5,0xf9759b59a46d14e5,0x4e59c9f942f94f94,0xe5956dd80f7974e6,0x6d5979f80fe80f84,0x159894e090f59396,0x90f179110d76da4e,0x96d86db4ea9290f1,0x10a1d1a918a91791,0x5da91b6db1da6da9,0xc6d71de3da9112e5,0x5d0d262549513a91,0xe091010c4e125192,0x9120d4909d6d1d4,0xf4e3713e6de4ef3d,0x303495d3497791a7,0x8015e80805e08b5d,0x8970b70b8190839,0x989089398908925e,0x9868ca8ca8ca8891,0xa89490f2390fca8c,0xa89ca89ca89ca89c,0x1989ca890fdca89c,0xa1907a198019035e,0x5e5ac1981940190e,0x41d7a55e65a297a4,0x2828246404724046,0x7590f6b728282828,0xd1030a4143729729,0x107d65e3f6]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0x431a7ac25043097,0x9712504cc997ac25,0xd5043771250480d9,0x43712aa05a6371c8,0x2063c99a718207fd,0x99a712063095971,0x9812047c63712063,0x20633a6129504375,0x38d0636120630a61,0x410d7150d2063612,0x29504379a814a250,0xa637185e90434981,0x20463a9c9714b205,0xa91a7182504dbc98,0x961826a463720463,0x8182046378120437,0x5043ba8120463749,0xd77b929504377182,0x43498b8295043d2,0x18208fd43725e9]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 497 [0x4724242424242424,0x494494644940690f,0x790f9a69a819a17d,0x69a6f4e59aafd19a,0x717171719af3e19a,0xfa70737319737171,0x90f0fa0fa075efa0,0xe0a90ffa990f0fa8,0x9a939a9fa27d6a85,0x919391939b90f193,0x37d606065ed95e0a,0xe10a0c1d60666d19,0x90ad1d6160a60aa5,0xa63947d96d86d13,0xc6d171d0ad1d57d6,0xa161c5e0a16b5e,0x10a16c1d10a637d1,0x90fe967d2ae9607d,0x919d5e2a192a77dc,0xd90fe5e392ae92ae,0x92ae92a87de90fe9,0x97370a0ff90fc4ee,0xf2a0f1a0f06d5d30,0xef5ed3e604a0f3a0,0xf046e36e26e16e06,0x68a0f7a0f6a0f5a0,0x6d97d9a0f56e063e,0xfaa0f1976e66e60,0xe86e198aca0f19ba,0xab6ea7d6a6e26e96,0xffa0f19ea0fda0f8,0x19c6e73e61b0f0b0,0x60a7d6c7db7d82e,0x6e190796796d7d06,0x7ed7d190f6ee6ed,0x83980827e08617e,0xd8be7d37e2973538,0xc47e6a796a8b19a0,0x97c6a796a796a797,0xf6a7c3b0f2b0f6a7,0xe6a057e6a7c6a4b0,0x404046477e047c67,0x40640404084e5b0f,0x6b0f4abf7d7bba20,0x3987e42a4642a87d,0x497e2a642a42a464,0x1017b0ff3d2a42a,0xf08d10101b90a7e1,0x2c018d109b0f8b0,0x130db9ab0fc7eb7e,0xed7e1cb0f09bb0f0,0x1b90eb0fdb0f10e7,0x28e18e108eb90f7e,0xa7e010c0f0fb0f10,0x8d038e09038d28d1,0x8a3044e35903bc12,0xeae1d011d1948d3,0x5d1c0f58e329048e,0x31972c0f16d3293e,0x58d34fd78e73768e,0x2392397a239a9392,169]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0x619c9712046337d7,0x2d71204635b71204,0x2046191a71204634,0x50437ea829504371,0x7189fd5043718d5d,0x54cc37829504330d,0x7120461937d71829,0x61942d712046195b,0xd7120463afd71204,0x2d90463712046347,0x437a71bfd2504371,0x11c289043712541d,0x33919712504b4d37,0x43712da046371204,0x825e90438199d250,0x5a637125e9049971,0xd718205a6371206a,0x46331d718206336,0x46362046309a9712,0x2295043b0d78a20]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 603 [0x3c0f1980808fa808,0x8d0808080fa80808,0x64e4c0f80808aa86,0x980a80805c0f8080,0x8397c0f6c0f80a8e,0xa8e98e9f1d80a899,0x8ea1d80a80a878d0,0x1398c0f12a1612a8,0xa12a81819c0f8168,0x67d2a82a898e1812,0x8aa839a8e82a8aa8,0x8d2aac0f82ab8e86,0x2bc0fd6d82a82a88,0xd095cc0f09202d09,0x951adc0f09274d98,0x2921a2721a491920,0x112d29c8e129212d,0x915b15ec0f129a8d,0x9fc09fcfc0f09fca,0xf80808aa868d080,0x80d8e80801d0f0d,0xd0f80a8aa8b8d0a8,0x1d80a8998393d0f2,0x80a809e0af8ee8ef,0x867d2a19e4d0f80a,0x68998395d0f82a86,0x39e2a29e82a6d0f8,0x8049e7d0f82a82a8,0x808088d0f198083a,0x180a1ea18180803a,0xa10a818147e81818,0x79e3c69e059e1810,0x2cb7e0b903c43c4,0xfc8d0ea9d0fb989e,0xf3cd8d0b922dad0,0x97170900943c40bd,0x902b48e32d2b101c,0xa3e8d13697969132,0xf78d3999793a393,0x3a793a393a393acd,0xa3988d3a99e39f8d,0x409d43a9e393a793,0x794319d43479dd0f,0xb9e01343434329d4,0xded0f05d8b298b01,0xa42dc9243423c9a0,0x2e7d4d9ec9e4ca4c,0xe9e235d9e4e9e39d,0x5905958dc94349b5,0xf5960e0590590f9e,0xae6a06a05930fd0,0xab96a52da949db1d,0x7e1ae6a796a059d6,0xf6a2ae0e0fcfda9d,0x36a0a950e6aa91e0,0x3e0f2e0f6a0a96a,0xa0e7e6a06a03aea9,0x95e0f4e0f8a96a06,0xf838198387981c87,0x4ae48ab81981c6e0,0xe40a4640a40a4819,0xa46465ae46439b4,0xe0fe3d0a40a47e0f,0xe9e0f69d6aeb8e68,0xae0f0969d8ae097a,0xe0fce0fbe0f687d4,0xaefe0fd4e09ee0fd,0x4c94294f94640949,0x29429529429429]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0x437812552d043fb8,0x850435949819c250,0x19812504359b3d81,0xcfd2046371820463,0x46371dfd2046371,0xd814b2046378184b,0x3693c814b2046333,0x712046364d712046,0x204a9d37120463db,0x434d711b20463718,0x71820446d3718250,0x50403d7b91b25043,0xd37efd8250437182,0x82043b9d718204ff,0xba7a7182044d4671,0xa88ac25043712543,0x504c9d71258c0430,0x90d8182504ec7182,0x43d04097125e9043,0x9712062d4637125,0x104d5043]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 419 [0x29ced79d31a4aae3,0xb69136d21e289d03,0x9b1eaa79aa0984d8,0x1a1d0f0f0121dd97,0x8d6da6d00ae19918,0xc10108baeb999899,0x91010101ea1b902,0x1ea1b902c1010101,0x101010109101010,0x40d00901010101b9,0x9e9199d0162d062d,0xbe969391f0f6be90,0x2f0f6b4e9daecae6,0x598085980859808,0x18791ea181810808,0x48ab818149d81818,0x1b902c101018193d,0x40400910101032d,0xe020940a9d404ea4,0x290d9202020aa2ea,0x9091391391791391,0x90893989089a9d08,0xa093f0f009289198,0x9009d9090090090a,0x391290d920202020,0x91b91ea1b93912c1,0x152d10091391390,0xbe1010091010fae1,0x1010101a91b90100,0x202b9d0205c0a910,0xa191be3290d92020,0x2be0231986ec9d31,0x92290d9202020aa2,0x927aa1e4972bb491,0x93be326292c9d9d2,0x1935d64a319c9371,0x3a69919994f0f45d,0xe0803a4be03a68d0,0xf03a03a077e3a5b,0x1791ba13a56d195f,0x1baa91baa9]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0x6d043712053d4637,0x9a71820635971828,0x1204632a78182063,0x372d7718504ec497,0x98295da043771254,0x30d7c98125e90439,0x7185043097812504,0x9043f97128904309,0x6361289043ca7128,0x6182063d3d719c20,0x8295437712503d9d,0x4378182504360d81,0x29504cb378182890,0x3697100e29543771,0x12505a4db71205a6,0x4309818295043c98,0x8250484d37182950,0x12061961825dc437,0x433a81246377a7b9,0x289043db71c0d250,1]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 424 [0x7be10a6be1b8d0a1,0xa10a17c10a10a7c,0xf0f17c6f0f1390a1,0x101091e9d1010107,0x1db2e1009061001d,0xe8be04ae693de4e7,0x8f0f0f9d09bcbc08,0xeae121d69f0f84d,0x1019be0901ea190d,0x3089309101028e10,0xfb2f2ebbeabe0389,0x49192d9d29262bb2,0xa7cbe07019572927,0xd357374b7cbedbe1,0x43c934179caf0fb5,0xb8a2e23142dc9343,0x5351ac155a15a157,0x1d982d13918fd72d,0x914945e1290ad149,0x4d3b393b55d72d12,0xc55e3b293b0ad6cc,0xb6c81e1ad3b293b6,0x3b296939bf0f3b23,0xcf0f5b079296991e,0x89d01d10795b15b1,0xd5b0ea3ad15b02ad,0x52d02be15b09794a,0xf091ea01d190d01,0x91010ebe10101df,0x90d96d9019ef0f06,0x509ff0f5096d9651,0x3909dd4d0b09509,0x1f09509a5d7309,0x1f101fe96af1de9,0xce27d0ce69efbe02,0x979e93ce79e92ce1,0x301fe9796a5ad79e,0x284ce59d501f401f,0x2701f849d601f828,0xa9a8d5a4b294b298,0xed1a91801fa91292,0xf16ad5181d6ada92,0x1f1b91b916ad901,0x2b82b8082b06091a,0xf065ce79b01f71e6,0x6ed01f46e67adc01,0x1010101008ddbe1b,0x1da029f5e529c3e0,0x98ad14913982d139,0x129149f7d12]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0x6339716d29504377,0x818210e04371205a,0xe0438125a0d0439a,0x25e9043c98182520,0x30981252b0435981,0x5e90431a8125e904,0x33b8ea82504f9712,0xdd6d0438182d2504,0x8182896a43712541,0x5043712950437e9d,0x818505a4097130e2,0x543fa712505a4097,0x71252bf9d0438182,0xe309712c4d04309,0xd7ea2504eb625044,0x90430971504309f2,0x71826d5043098188,0x504309712550e043,0x371250437fb8160e,0x25043ba812570e04,0x597120632a59719c,19203225]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 334 [0x3a03a03a73737297,0xf8d03a6ce6a0e01f,0x1f3a5ad03a03a7ce,0xce0111f3a011f0f0,0x397a239239239a98,0xb84b66d7598559a9,0x47b84b311f211f84,0xba4a14a19ad7b47b,0xc934279d986dea79,0x2badc935932aad43,0x94a09a902d09a93,0xd53d095090ccada9,0x973d09cad1ad09ca,0x9649ed6454e0d09a,0x93949193969411f1,0x2e0973539ce49394,0x252525192524a27e,0xe511f2b1dacea925,0xf6d611f23acea9bc,0x811f2ccea92711f3,0x922aeccea9bce2a9,0x1eb12911fdcea92a,0xb1eb1eb1eb1eb1eb,0x4a11f7fd1eb1eb1e,0xa672424242424242,0x1d502d25ece64a64,0x3253f0d6ece43d63,0xdad101353791a535,0xb11ffce129149ead,0x2424292a9fce172d,0x7575971714171424,0x78787fed7878549,0xd606064ad06023ad,0x9d0600de21d0bdfa,0x1ca6ca81cac11f6f,0x136dd0eca6ca6ca5,0xd11f04e]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0x9463697120439196,0xa71229046369812d,0x120637a712063499,0x63797b91206377b9,0xd812504999a71204,0x30ad8150d25043d4,0x1205a609612509b4,0x43eb8122bc4d0437,0x7120460919718250,0xa043598ea12504db,0x812509b43598125d,0x439a81229046339,0x150d2504378125da,0x48d371ad8250437,0x182504380e811c25,0x40971b2504390e7,0x71b2504309718bc5,0x50431a718504306d,0xca81b25043ca71b2,0x5f0d43725e904349,0x1204636920d8182]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 448 [0xe1de39f8d7939639,0x3a61e3de39e2de09,0xce5de793979394de,0xfe11f3a6de1bd395,0x3bdb92bd7de3cf11,0xb9021f3ccae394bd,0xbd221f2bd121ffbe,0x99de8de6b09321f3,0x421f6be9094096b0,0xe6196196ade8a196,0x61960cde198a19bd,0x109648d198a1968a,0xa9d09609005e1096,0x9009009010b9e096,0x3019ededde0397d0,0xe2ee1ee7ad0eefde,0x1903521f44d4ee3e,0x7de5d621f06d3190,0x90ea5bd01818c7db,0xbae0be010898890b,0xd10b90b91ae721f,0xefd921f0821f0903,0x6266bd0a21f5eeb9,0x6c96264929ab21f2,0x1907e054e26bde49,0x86be6a8c21f5c959,0x66a86a866ee6af1d,0xe6a7ce75e0a6d21f,0x9ef21fe21f5ae63c,0xd16031ff6db1d6af,0xb169dce176d1eb76,0xa80a82ab0ad5295,0xb8d0a819131f8aa8,0x8aa839a4e80a8aa8,0xfa6d80a80a899e0a,0x642423ed44a42231,0xdec959195919d479,0xe0940946b0919590,0xa331f8ee6b6de47e,0x434343c5d431f6b3,0x94a9ee219e6e029d,0x9519aee491929621,0x32d022919da531f4,0x35a025202920bee2,0x94f94f94f94abcee,0x92922950d294294f,0x2925d0dc0d2631f1,0x2724242424242424,0x491912d2920202fb,0x4946464494dee425,0x4f94f94f94dee494,0xeee2950d294294f9,0x173971329f942d3,0x2d60d0b90e97bd01,2]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0x8046369712466b36,0xa8b9229506a4381,0x2ad2504371250437,0xe4d371850d504371,0xd718504399782504,0x506a43722950433a,0x718250434ad879d2,0xe2504371a0e25043,0xe7125043c0e71b0,0x2504e0e37125043d,0x637a712046369781,0x9814a20637714a20,0x96d043712e904634,0x4371f0e250437182,0x1254372d6101e250,0x1e043712506a4ec7,0x3718221e04371821,0x241e043718231e04,0xec7125043790d818,0x504f4d37125000d4,18]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 414 [0xd0fee92d731f2ce0,0x931f92d9de831f8b,0xb90a2d09a31fa1d,0x9bd0b959d62eb31f,0xc2e70d0c31f0feb9,0xd49b7d3535cd31f3,0x4d940404d7d04ab,0x9129020202d6e024,0xa903e1a99fd11fea,0xe31f1bbd7181dbbd,0x15a15a15a15a1bbd,0x15fb15a15a15a15a,0x9c909609c909609,0x595997a91d5592fe,0xb8ad29a929a9591d,0x909cbd509cbd092a,0x509dbda909cbd09d,0xf909dbd09d909dbd,0x9f909f909f90950d,0xf90950d09f909f90,0x95f953f930950d09,0x1a669569f935353f,0x8d030e97bd069569,0x96170db2d40debdd,0x6097909609027e10,0x9009010903fe09,0x1960d4fe03b9d09,0xb2d62d0cdfbd5fe3,0xc319019093e3f31f,0x30ed394a3dc9e30c,0x239239193923198a,0x11cd511cd1290239,0x9890942911cd1d9,0x9009d9090090090,0x74c24c54c0190525,0x4c252524c2525729,0x25254c729752508d,0x3927bb79949bb759,0x2292023923923919,0x2db2392392391939,0x2392392391939229,0x90392020202292db,0x9bb5932cd2353592,0xbb49bb597bb59994,0x10a1686fe159c959,0x41f1a5e0a161c9]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0xfc063612046a1d37,0xe3712295fc043812,0x2543d04381825051,0x1a7185f3d0409718,0x5043b0d61504305d,0xd3d7182504361e82,0x504371e712503f1d,0x81e7125043c6d712,0x5043997498125043,0x1d7125f3d0409781,0x54c043781b250437,0xdb71289043f1d712,0xa04371a8125f3d04,0x38b71254c043715d,0x125091e43725da04,0x43b1e7125043a1e7,0x71250499c1e71250,0xc063771206309a8d,0x6d71298d04377125,0x9b4c3d381825047,0x1250410dd2d7125]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 342 [0x91b141f694669669,0x1f697969669241f6,0x41f6979694693934,0x541f53e691b691b4,0xd07fe3c5e030641f,0x8feade38fe030390,0x20202c909509509,0x1f0994a35d290d92,0x92ba2099194a1974,0x52a92ba841fa9baa,0x929f9296c96599fe,0x4d2953cd4cd63cdf,0x95a995a13cdafe57,0x92062bee190995a9,0x9101601d9019062,0x921ac91924a27b10,0x73bfe1922921a294,0x573737373d949749,0xe089941f324a34a3,0x8908908939089cf,0x2bb92b58e37fde19,0xb092bb92b52d2bb9,0x24a21c092bfaeb92,0x930eedfe3782ab1c,0x1d34ea41f31adfe1,0x9169169101017375,0x7697697697169106,0x89b41f9a89769769,0xa89c9896896c41f2,0x16818181619a2899,0x4818181818181818,0x90303031903d41f1,0x3919393391930301,0x9d9090090090a93,0xefe7989798979090,0x1908198390808]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0xe04371825043f5d8,0xea229504097125d1,0xa4637712044d4677,0x39712046320d712a,0xb204632a814a2063,0x6b369712d9463614,0x7718204636981246,0x2504315d71206cb3,0x943771250435ad71,0x497180b504371828,0x85e9434978295043,0x36d7725e90438b71,0x1bc250410d712063,0xd504377126c04637,0x34981204619771d5,0x14b04637712aa046,0x6369712046333d7,0x60d71b20463614a2,0x7ac2504377120463,0x120446d37]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 453 [0x98abc4d65652dd19,0x648c982858db8d9c,0x24cd424252e41f4,0x1030303030301303,0x85e009000fffe030,0x91eefbd051ff41f,0xcd0c2d4645cdb4d0,0x27d04640b922d066,0xa100f1903aede60d,0xd03a5de03adc3a03,0x3a0cd083e3a03ad2,0x51f0940093a0200f,0xc251f0ceb9640401,0xeb9300f451f351f3,0xf39651f4bd551fc7,0x951f8de851f3c751,0xb90b9400f92da51f,0x92ddae8bd8cd07cd,0x1f8cd7cd1ce0b51f,0xb930d01b90b901c5,0x1f3500f70d0e9a2d,0x5d3600f0b9e2d0d5,0x2d0303f51fe51f09,0xd076705659cda5de,0x9061f089089295ac,0x9229491923949198,0x21a2921a2721a491,0x29b0da0d19d9d229,0x298b39d229549192,0x93c95fd349192b0d,0x306a0261f161f34,0x30700f3461f361f,0x525252519252306a,0x61f561f800fa8e32,0xe3761fe5e79900f6,0x61f379961f861f87,0x947073732733919a,0xac00fb00fa00f049,0x9e0b61f3434bcd0a,0xbcd7ad5fe1bd49e1,0xf8ac61ffad00fd2e,0xfa8a394e61f39d61,0x57e0090e00f5cd8a,0x3ee62d40d98e59e,0x1f046434df61f009,0xd67e040940090607,0xbd019e909171f099,0x8bd8cd60d4bdc8d3,0x97919d2d79e979e9,0x9f00fe9b2da2d79e,0xfe089094271f0e97,0x8979371f890925e3,0x8959890989798959,0x467ccdfad89309d4,0x97395707017d7070,0x7039573977907aa1,1849]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x8904371e1e250437,0x98125c0636971bc2,0x46369812046357d6,0x714a206a63712d90,0x463754d8184a2063,0xd77125f1e0437120,0x250403d771250434,0x3c98125040925d71,0x289043f981828904,0x4619702e25043618,0x120d0d463712b1d0,0x54cb378120bb4637,0xa71250413d7a7182,0x5e90437812504ec7,0xec771250413d7712,0x15043096ad712504,0x1d7a7185040931d7,0x8a204631a7125432,0x43fb722950433b7,0x81206a4634982295,0x18204632a]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 394 [0x9929997272727192,0x9e929dcd99399929,0x90e90e989e010f01,0xe2ae98e90e90190e,0x471fe92ae9400f7d,0xd110fb922d0c8d2a,0x9210fb90e9010f30,0xacd590305905905,0xfa2d1b9571f15901,0x918e5ee179101671,0x913f2de1d1004d0,0xf8394e103091013,0x91969069c9f96950,0x302369c969196976,0x771f0302302310f0,0xee871f8286828302,0x71f82da71f971f26,0xdad7a410ff7deadb,0x606027a293b8ad29,0x91de041ee8e99099,0x92b099aa99099aa9,0x71f0c71f990992b9,0xce0998994e71f99d,0x510ff71f7a87a86,0x4181f100f0ea081f,0xf381f281f7ee048,0xc2d0898898481fb0,0x4fe0dc581f00e7bd,0xb209e2d089889dde,0x610f80d09cdd2097,0x610f80df1e09da09,0x19681f2620980d09,0x9192c929262949bb,0x7997a7279c372bb4,0x7994974973780d73,0xa15a15a140e7bb73,0xf1921a2710f15a15,0x9ee29881f781f810,0x5262525981f19292,0x9d910f8192549519,0xc81fb81fa81f8686,0xd81f48ab81986819,0x3d4494645dd19819,0x4679d4642e98d464,0xa10f59549449f0d,0x989add0900938a3,0x9e81f089f9d38e06,104]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0xb4632a8120ab6377,0x12000d4634981209,0x89043712512e0437,0x77185437497124d2,0x904332e812022e43,0x125e90437ad8125e,0x52e8125e90442e38,0x2d463c98125e9043,0x7182504321d81206,0x46379814a2aa063,0x720d818246377182,0x71258c0437120463,0x409c97826d504349,0x8125040921d71850,0x3391a8150437591a,0x1504379a1a812046,0xbb4637811c820637,0x5d78104637497120,0x2950433a71250431,0x5ad7822950430a72,0x125062e437125043]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 325 [0xc00f301906cddc03,0xfb10f000f3f81f,0x19030cc091fc10fe,0x5908919efe593190,0x598a1930d10f5989,0x9929997d94973193,0xd2729191fdcd9929,0x9393192749719746,0xf342433919393391,0x40291f3791979e10,0xd290290403a403a,0xa0fa7adcd2957a5c,0x90f10ffafbd0fa0f,0xa0fae9dfa0fa60d1,0xd1b9391f1b91b91f,0xd5bdb9dfd091b99b,0x49bcd139b9e2d16b,0x14d0938d6bd70d1,0x3020f6cdc2dd8d03,0xd31a120f296e120f,0xba5a2974919229c9,0xa295a25aba5a195a,0x1dba33d5aac5aba5,0xfead5ba220fb6d6,0xfd0d5c0d65656522,0x91f420f19320f491,0x39900f2a3ad5e395,0x88d510f192a7ae3a,0x35691f3520f2a97e,0xe1b9791f1620f17d,0x12c18d5bd32d100f,0xf2de1d1310ffd09,0xa00f0dcc2d009009,0x19dc891f720fffe,0xfb91fa91f3991f59,0xd311d39b3d34dc91,0xf5cd9bd00f3199c,0x6920f0294d30e382,0x1fa20f2966eda629,0xa629c9d629616dd9,0x91f0abd29629a7dd,0x999d99919991999e,0x1999199919997]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 32 [0x9c981250435954d8,0x252b435971204636,0x504371250472e371,0x7120463691a888a2,0x52d043718ad25043,0x78182582e0438125,0x67d20635125043ba,0x5e943718254372d7,0x38229504390d7182,0x959c9810b2504c3d,0x504f9c9497125040,0x2a71250409591a82,0x43b0d497250439ad,0x7182503f1d598250,0x60d9a866dac25043,0x2506a430a8125043,0xa8125091d433a81,0xb250437125077d43,0x4381850436ad70b1,0xcc3498125e0d017d,0x504b4d3498229504,0x1825c063712]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 289 [0x91f47d831c793793,0xe0e980e905be56df,0x110d6110d110d179,0x424242424196d10d,0x75d2ec49192724c9,0x296ae0a1f495b20f,0x2ae948aee92ae999,0x20f48c409fee300f,0x3098c0940948c09c,0x1ad949d949dedaae,0xa1f727a21a1f79d3,0x96cc0206c9c8e7a2,0xc196d20f9be07967,0x924c9ce24c1921a4,0xd2928b28b491922,0x92cd29629c96296b,0xa68976dd89098978,0x3a1f61d57d46fe61,0x4a1f541d4569ad46,0x946e20f46419d1d6,0xf030feeef20f464f,0x130f296464645a1,0x26976976920b90b9,0x9ccd893535969269,0x51959193c6e59355,0x96a1f19aa36e230f,0x193a6e59193330f5,0x7297297197297297,0x291ac17a1f4b1ac1,0x9e8d6f91ac710f1,0xe8d1a430f3095096,0x10b90f7e10101093,0x90101ea1010]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x17 : List (List Nat) := decS stop_W 32 [0x250437192e204637,0x1504cb37498aadac,0x43fb8b6d504371a7,0x5094d433b812506a,0xa71250bad43fb812,0x9c5043775043749c,0x437125dcf0d04381,0xaad2504371a2e250,0x504371c5d5043771,0x712506a49971b2e2,0x9b43881d2950437,0x25000d499712501d,0x431a815043706d71,0x9b432aca8125fc0,0x825000d4349ca825,0x904371250433a63d,0x250432a8b881d128,0x43c2e71509b43778,0x61504356d4971250,0x854cc31a78a50437,0xd49814b25c06371,19203127]
set_option maxHeartbeats 0 in
theorem stop_I7x17 : LevelN true stop_T 7 stop_D7x17 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 323 [0x6979696169169169,0x969796918a1f6939,0x9009009f909409c,0xcd9a1f09009d9090,0x4953cb35aee6ed59,0x594359bed4235373,0x559afe130f323eed,0x97072ad050203253,0x969269769769207b,0x9009c9f909469c,0x707009009d909009,0xa69d969769270705,0xf5ca19569d9692d,0xb5530f5195530fa1,0x2909c3032959a759,0x250b50b52fe37290,0xfd10f9aca49a29a4,0xb9a629a630f9a630,0x59b5c99a29ac99a9,0xeaa1f303495cb350,0x30f29f9e20f327f,0x30f030ba1f329359,0x3b16e230f29830f7,0xca1f3b393b393b39,0x7dae4d709fc3fd29,0x930fbbe570b7930f,0x9ab897b8929890b7,0x484895897b89589d,0x5dda1f354324044a,0x535375cb12db20f7,0xcb320f3ec3535cb3,0xfa1f7cbea1f379ae,0x120d0b1f091cb7ec,0x101ea1010101010,0xa0e31ea30f597909,9]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x18 : List (List Nat) := decS stop_W 32 [0x9b432a810b204637,0xa71252b4cc371850,0xcc9949825049949c,0x1250ab3759812504,0x432a82504f92ac97,0x25e0d040971252b0,0x9ca72504092aca71,0x4f9491a72504094,0x3ca70b25043f9725,0x9c250432a80b2504,0x4359815f0d043771,0x125043d2e710b250,0x3591a7ea15040977,0x7ea2504f97a71854,0x50cad37ea2504f97,0x9725da043e8d7182,0xe2e043712549d049,0x8125e90480d38125,0x9498b712541d0437,0x8120436939725049,0x40d38150440d3749,19261700]
set_option maxHeartbeats 0 in
theorem stop_I7x18 : LevelN true stop_T 7 stop_D7x18 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 331 [0x92b1f139491b1f1,0xbe09179160bd3b1f,0x707091390916139a,0xff914b1f1ba1ba1,0x16526f942d6f96f2,0x7190171ca6ca430f,0xf64641ed6464390,0x40396464a26464b3,0x6f92f964d5b1f626,0xd64cd2676b1f4764,0xd467b1f4645262aa,0xb30f1671752646ba,0x1f092c30f0971716,0xc94ad5929590968b,0x7097070570707059,0x7943434341a090bd,0x1f331d73273434d9,0xab1f09120d132e9b,0x95b1e6d20d09120d,0xb09d30f0c094a5b0,0xc09d30f5bc20f095,0x5997a5253090c090,0x50c5331d5e30f353,0x4a810f283d3563d3,0xbb1fecd1929aa219,0x9ecdcb1f19ecd519,0x40f751df30f3291,0xb1f24a892894a893,0x9599892fb1feb1fd,0x7199959959959959,0xfe7aa7190aa19719,0xd626c3d2140f68eb,0x979392c30d396258,0xd2d790c1f78d3913,0x95ad52e8ee39110f,0xbd391c1fd2d79397,0x19019b3d35efcde,0xa3d19019]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x19 : List (List Nat) := decS stop_W 32 [0x543ba7182543d437,0x7712092d46197182,0xc04371a81250476d,0x6197120637597156,0x4b2043697135d204,0x437971206379a71,0x9c97dad20635182,0x812046091a712046,0x498b812504995949,0xf0d437a725000d43,0x981825f0d0438125,0x28d4377125e90435,0xa8125e90439a8125,0xd50437718250433,0x437125043d4d715,0x50430dc98f2e1b25,0xa8185043c9498182,0x40903e7125043eb7,0x371bc50409771250,0x1289043712513e04,0x12504323e7ea]
set_option maxHeartbeats 0 in
theorem stop_I7x19 : LevelN true stop_T 7 stop_D7x19 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 362 [0xf39a919a945d19a9,0x2049a919a9192c1,0x1f992919f2d49192,0xde99240f29ed8e3c,0x992b992b99799963,0xf99499394c1f992b,0x30535c1f4996240,0x24dd1a6c1f9fe305,0xd32ad89d030eacc0,0x3fad0b9bc07c1f47,0xd5dbc420fb5e019d,0x2b2de51ef8e9994d,0x2b997999aa992b99,0x9899488c1f993999,0x7917917cd2bd7919,0xcd920f03940d1791,0xd0d20f3030310f3a,0xd3ccd01909c1f337,0x37e019620f07d029,0x19bdb9ac1f2c148d,0xebe18d340f8be139,0x7960938d28d13909,0x83986700f3ae0796,0x97be8198aa8aa4be,0xdc1d57d487a8aa83,0x800f16177d680eb6,0xe161d1d467a61416,0x40f1c0e6caa30f65,0x509ea5093596fd4,0xa79ea79190d90719,0xc1f371017171e0ee,0x95e3e19cdec935cb,0x20f0730f06056e61,0x6e052902906830fa,0x7e0429404047b47f,0x2424248c24c94291,0x4a8d7acc1f87a43e,0x95a941d85a2dc1f8,0x27276262ec1f627a,0x9d9349353527267a,0x96921ad69231ad94,0x979424692540f693,17741]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x20 : List (List Nat) := decS stop_W 32 [0x37fb712587d04378,0x3712504333e71504,0x96d04377143e2504,0x53e7125043a4d712,0x8128904377125043,0xb3d8d7182501d043,0x1250cb309d71250a,0x3e7716d2504360d7,0x12504ead77125046,0x83e377125073e377,0x7712501d43771250,0x8d5043771293e043,0x43712f8d0437716,0x825a0d04381a3e25,0x43eb71252b43771,0x7d718250433b8185,0x25043b3e71250430,0x33a7a71046369771,0xc715043790d71254,0x4332dc98125e904e,4688]
set_option maxHeartbeats 0 in
theorem stop_I7x20 : LevelN true stop_T 7 stop_D7x20 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 310 [0x353073fc1f595372,0x35d979529583d349,0xc969269769769235,0x1953392393392369,0x82d89089535d9795,0x9d4d39190190cee2,0x39039c1e72d0d1f2,0xd50b515d1d1f3919,0xf0370640f303daf4,0x7370b9070b907640,0x7997a7273040f729,0x569da52953780d73,0x1973500d5f30f353,0x70572d1f73769da7,0x7376973737070570,0x973970395739730b,0x9393392937073732,0xa58c978787283392,0xd1f1717174e3d1fb,0xd1f4b04ba94b7174,0xf02da95aa95aa95,0xa9740fdad4ba9574,0xa46d1f7a2423e24b,0x1a26498d540f53d7,0x2926294921a4a192,0x95495333e192921a,0xf720f0535353d94,0xd40d7d1f88e70dc1,0xd4ce72e24d210fb2,0x101da15e15c4eefc,0xd840f385d59197d0,0x93493492cd385dfd,0x95e03c93799499]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x21 : List (List Nat) := decS stop_W 32 [0x410d712047c631a8,0x1e3d504377ea1250,0x4370a7124633977,0x60d8185049949715,0x5da0437812504cb3,0x1250409c99a881d2,0x5d77182504e2dc98,0xe3d2504997150430,0x635961286d043771,0x5981825dc0438182,0x25043c3e71825437,0xa043712d3e043771,0xb250438b781d25d,0x25043712046356d7,0xa725e9043f97bc1b,0xa2d0463725e9043c,0x4371c0d25043712,0x5000d43998fad825,0x1a71250411dc9712,0xd25040971250411d,0x12587d04371e3]
set_option maxHeartbeats 0 in
theorem stop_I7x21 : LevelN true stop_T 7 stop_D7x21 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 323 [0xfe92ae92a42a77d,0x44a424e92a4e9491,0x9b535495424248c2,0x20f0b908d1f31a53,0xce1bda9e009b10f0,0xefcdebd520f9d1f8,0xfc5d2ee0cdad1f10,0xdd940f3bd1f5c820,0xc7dcd1f32abd31a9,0x264929a39de7d192,0x970929274919229,0x1d24654ed707600f,0x65d57a410f1febac,0x525262ed1fdd1f75,0x9301903019036252,0x340fb9a9e6dc6d1b,0x10b90501e11e0901,0x91969ea69569bc07,0xd97aa19576956956,0x3c93739703957397,0x27192c971fd273c9,0x3030303030303037,0xc93294965d192292,0xf32c9bade10f9ad3,0x1b0dd01b29aada40,0x1b0dd1b01b0dd1b0,0x1b0fd1f1b01b01b0,0x21b1e1f01b190e1f,0xa21ab3e1906e4919,0x1dd1922921a2949d,0x21dd2e1f21dd52ec,0x8482852424242429,0x83e1f68470e33d84,0x2525262729878687,0x3434d9db4e30f346]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x22 : List (List Nat) := decS stop_W 12 [0xe2a71250412d90d7,0x4361d49725043e3,0x32a7182d25043725,0x2d5043497202d504,0x4619712063b8d620,0xa712063ba61200bd,0x25dc4377125dc437,0x125042c0a71]
set_option maxHeartbeats 0 in
theorem stop_I7x22 : LevelN true stop_T 7 stop_D7x22 := levelStep_fast (nl := 617) (nx := stop_X6) (decH stop_P7 170 [0x26262649253be262,0x7140f6767676840f,0x19c3d67da440f78e,0x22e19aed292191a2,0x629191a29496191a,0x67674e1f076c30f7,0x60606072967a40f,0x99964de998998996,0x8998998998998997,0xdc5e1f0684899899,0x793adcc60e9d6e1f,0xd200ff10f07e1f60,0xde1d0a3e6f00f099,0x58e1f1616ccb9df2,0x3730cfe091609101,0x30737b9073b973b9,0x262649330f1be262,0x6940f2676e496]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := ((((stop_D7x0 ++ stop_D7x1) ++ (stop_D7x2 ++ (stop_D7x3 ++ stop_D7x4))) ++ ((stop_D7x5 ++ (stop_D7x6 ++ stop_D7x7)) ++ (stop_D7x8 ++ (stop_D7x9 ++ stop_D7x10)))) ++ (((stop_D7x11 ++ (stop_D7x12 ++ stop_D7x13)) ++ (stop_D7x14 ++ (stop_D7x15 ++ stop_D7x16))) ++ ((stop_D7x17 ++ (stop_D7x18 ++ stop_D7x19)) ++ (stop_D7x20 ++ (stop_D7x21 ++ stop_D7x22)))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 stop_I7x1) (LevelN_append stop_I7x2 (LevelN_append stop_I7x3 stop_I7x4))) (LevelN_append (LevelN_append stop_I7x5 (LevelN_append stop_I7x6 stop_I7x7)) (LevelN_append stop_I7x8 (LevelN_append stop_I7x9 stop_I7x10)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x11 (LevelN_append stop_I7x12 stop_I7x13)) (LevelN_append stop_I7x14 (LevelN_append stop_I7x15 stop_I7x16))) (LevelN_append (LevelN_append stop_I7x17 (LevelN_append stop_I7x18 stop_I7x19)) (LevelN_append stop_I7x20 (LevelN_append stop_I7x21 stop_I7x22)))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 716 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[3,0,1,9,11,4,6,16,2,17,13,18,7,8,12,5],[32,27,24,14,22,50,43,46,20,26,10,40,48,28,25,107],[23,42,83,80,52,31,19,53,63,95,66,91,93,76,90,86],[106,122,73,193,30,58,116,87,190,82,85,77,123,15,109,290],[120,139,1030,627,89,964,1031,529,839,865,196,164,129,88,245,211],[113,118,41,1113,428,1545,246,813,339,319,228,571,618,75,959,249],[126,280,285,1334,37,36,229,55,127,254,252,289,462,1006,983,454],[821,151,986,1594,1024,511,980,873,512,440,1126,513,1237,967,935,970],[989,700,990,165,424,253,1320,1246,429,300,1708,581,1402,869,437,1000],[148,1080,929,1053,923,321,930,690,54,1633,570,1655,1057,392,1058,1079],[264,1045,836,488,641,305,387,653,1654,676,1326,617,389,573,765,134],[1505,564,963,1539,487,503,1566,354,602,603,668,669,797,527,887,1029],[798,713,714,233,283,406,1572,787,647,610,619,991,257,760,324,906],[427,903,1002,1492,1007,843,1261,1333,325,978,307,940,941,215,629,218],[1032,226,195,774,436,202,755,1035,471,1601,810,112,957,960,531,953],[256,317,235,213,203,301,111,265,922,638,858,486,927,502,370,1008],[441,820,1537,371,892,466,659,985,928,468,1147,480,482,378,379,1027],[506,663,507,671,902,479,500,688,844,856,871,1231,1446,504,897,432],[968,442,694,738,1114,516,1012,475,853,517,699,1020,1629,401,691,847],[351,932,926,1588,159,1215,1038,931,306,1119,692,1018,455,384,402,1325],[895,1025,459,1134,685,448,943,747,491,1023,607,596,725,1013,992,904],[1052,456,933,908,735,693,1039,909,407,395,605,1021,703,522,777,419],[776,977,1205,1144,829,435,842,679,557,682,1034,749,463,1628,1132,976],[1329,1252,1254,1255,1272,473,1288,391,376,393,900,1295,1280,1044,367,1414],[561,680,348,793,1257,678,982,541,542,782,614,569,896,661,934,762],[292,625,1327,447,536,1129,1500,837,1225,764,870,758,496,951,924,885],[385,490,965,969,1589,409,1561,1483,539,918,1239,575,576,785,946,497],[1036,857,1378,538,754,674,1397,1382,1173,1174,846,861,1125,1383,1538,489],[615,737,1452,450,374,876,1166,583,592,585,756,532,508,586,757,701],[1279,1277,121,457,822,590,1106,562,563,580,770,697,848,1278,268,1236],[591,988,39,1014,608,560,360,1672,534,344,1046,297,936,662,1190,766],[1056,616,1623,971,667,1563,648,733,746,1150,1627,599,949,794,1338,712],[1011,628,1349,683,973,623,620,632,515,458,533,484,664,1019,719,644],[103,368,817,1260,1340,655,656,689,101,818,403,828,726,1082,706,1347],[804,1162,805,554,745,1733,582,811,814,1188,1054,743,791,553,947,948],[778,966,729,1458,1028,654,1275,1584,1491,788,799,824,771,789,763,783],[779,1495,498,499,1131,261,1133,612,639,640,1037,790,877,1582,801,584],[802,720,1606,845,1141,925,772,878,955,1043,905,601,373,915,901,1003],[716,993,1078,162,882,1738,994,287,296,426,675,650,657,658,464,642],[1051,893,467,1536,568,863,894,1580,884,469,430,1009,1168,1342,495,944],[753,1282,1576,481,483,1632,1015,365,635,979,1138,727,476,630,1041,910],[880,477,972,1365,852,1059,356,593,841,881,879,444,518,445,597,1130],[1249,449,609,425,349,1528,1197,1161,1529,1531,1199,872,709,710,478,702],[383,1048,359,434,1121,438,874,1692,875,987,711,800,1226,1099,465,626],[363,864,543,470,431,408,1123,364,544,1040,888,728,1253,1393,1256,718],[1088,1085,420,1004,400,761,1176,399,1595,945,673,1201,1351,1721,357,913],[1394,352,707,1650,899,567,1214,1404,509,413,784,1097,375,950,886,555],[919,411,523,550,577,786,767,1266,750,835,598,381,1069,1636,1541,485],[537,524,600,677,565,1016,514,1091,1431,781,1542,819,566,540,526,594],[1303,724,1310,587,736,1286,1287,1156,1090,1308,1299,492,558,744,748,1364],[552,579,572,838,670,961,528,1306,390,823,1203,1296,652,1137,520,51],[698,1142,715,1374,453,1259,1010,1587,204,474,1221,803,1568,1569,1248,634],[345,686,792,346,981,99,1101,1315,1294,795,1159,796,665,551,768,695],[769,696,578,1511,443,622,1573,666,1577,207,1390,519,672,974,460,1118],[645,1098,621,421,1117,397,646,914,1352,353,493,423,1167,549,574,808],[1265,556,633,1380,681,1562,867,1061,816,883,742,119,606,995,433,721],[1607,105,1218,396,1241,1149,1688,649,535,380,1160,461,398,732,952,510],[1617,855,1151,631,589,1520,1371,1544,418,446,1496,358,312,472,1459,1251],[751,759,752,1049,912,1050,422,96,405,705,452,369,660,372,898,388],[907,730,1449,704,501,1361,1206,1370,439,942,731,722,684,1042,1522,806],[1298,1504,1384,1207,1273,849,809,840,1515,1107,1385,1479,1499,604,1219,530],[850,361,1209,1637,1005,1073,636,525,624,1076,366,1311,860,1145,637,831],[832,833,834,1497,559,868,1065,780,1543,505,355,889,1234,1235,962,1189],[807,546,547,958,548,954,412,1055,1240,1281,1242,1678,1421,1181,595,812],[815,734,1026,1666,956,891,1457,350,451,916,1611,1395,851,1506,1517,1398],[521,854,773,827,825,921,826,588,1180,740,414,939,310,410,723,717],[1096,1448,1668,643,394,377,739,1313,382,1337,651,1228,866,1227,1229,362],[404,1353,1693,1356,996,997,998,999,1001,1208,1475,1074,975,687,494,917],[386,316,545,1711,1164,1022,1336,890,920,775,1165,1077,937,859,611,613],[911,415,1509,416,417,1350,334,1017,862,984,1047,938,708,1186,830,1033],[33,1535,1066,347,741]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0xcd430981252b0437,0xb71250433b71250f,0x25e0d0437125043f,0x5040c6125040dd61,0x3c99a81250499612,0x81bc250409712504,0x3099a81250430959,0x7125f0d043712504,0x480d3812528d043,0x7182504b5d381825,0x250430a71250433a,0x6a43812538d04371,0x5040993d71dd1250,0xa1a81250437c9812,0x2504371a81250437,0xf949725043f92a71,0x1250437aca825043,0x43e2d81250437ca8,0x18250448d3818250,0x4390d7125da04378,4688]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 716) (nx := stop_X7) (decH stop_P8 883 [0x3093793093093093,0xbd3fade97933b79,0x3b793b93793b91bd,0x20fe93b097932bd,0x3b3bd79e942d32d3,0x93293ca33bb9120f,0x3b737937220f793e,0x9320f8e9837934bd,0x808098085918e980,0xf420f6870df98080,0x20f52d8f908e9520,0x920f820f62d720f6,0xd6bd9af95bda20f0,0xf2959bd8bd0f907b,0x9d20f62d5c20fb20,0xdf9abd9bd72d0f92,0xf90ebddbdcbd5bb,0xde20f4b82dfbd72d,0xbb030ff20f82d00c,0xd092d230f130f1cd,0x330f990992999082,0x5cd4cd3cd2cd430f,0x30f630f09530f009,0x7cd700906cd09aa7,0xcd09cd830faa8cd0,0x30fccd930fbcdaaa,0x7aa707c30fb30fa,0x10109e30fd30f1aa,0xa2d101dcd0101090,0xc2d1b2d010f30f5,0x140f040ff9509509,0xfcd0d2d2ecd52f90,0x93a240f33a009f9,0x2d0233a03a0903a0,0xa290dd1bd0bd329e,0xf2d3a03ae2d1dd03,0x509502dd13d303d,0x4dd05053a5e93dd5,0x5b2d053aa2d5105,0x289219033d523d3a,0x1989209289209289,0x16dd4a5dd1219892,0xd8dd7dd21989243d,0x19689153d243d19d,0x1791689219768972,0x1191b963d1793109,0xa133917179179129,0x13131add3130a130,0x9139139130a31313,0x7939139793913917,0x39139b9391391391,0xf440f73d340f997a,0xf740fbdd640f540,0xf1997acdd997a84,0xf99eddddda40f94,0xf295d40fc40f7ab4,0x9050fbdd5f40fe40,0x97a0ed997afdd992,0x2ed1ed250f5150f9,0x3d10350f101fdd99,0xdaa99b68901093d8,0x9068968969b450f6,0x9009650f550f0190,0xf2b3d692a3d0a3d0,0x92ca20920a3d0750,0xf2c3d1242142420,0x142092ca2643ed85,0xed212842c3d12292,0xf212c3dd3d950f4,0x695ea509505ea5a5,0xfc50f49a95b50fea,0xda9ea69509505d50,0xa4955ed495049580,0x4e50f25eaa9ea69e,0x60f425b212f50f1,0xb269290d42160f62,0x425be3d6a0d28425,0x25b2eac0db0d26ed,0x708ed7070707ed4,0xced6abedaed9ed07,0x70ded707070bed6,0x2f3d52fedeed260f,0xd9360f49d9fed0fd,0x9d904dd94bd94b49,0xd4b49d909d949d94,0xd4bd91fd49d94904,0x2449d94b494b4904,0x1410cd492d24460f,0x9249243fd2fd2459,0x245fd24fd4242daf,0x14d37fd426fd424b,0x30936b3293d0d3cb,0xf38fd660f560f79,0x3cbd0d799fd37976,0x3793d0dafd3d0d34,0xa3fa24d130a130a1,0x3131bfd30a131314,0xd4684639130a3131,0xdfd676ab6434d6cf,0xabffd61462efd624,0x16ab00e6c964e0d6,0x960f860f010e6eb6,0x44d99c9750b20ec9,0x40e30ea60f5c9990,4512144]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x32aca712501d0437,0xd72504349ca72504,0x50433dd71250432d,0x58d3612544dd3612,0x4371850434971204,0x825043a3d8125da0,0x437182504330d81,0x7120463a971255dd,0xc5d50437125dc043,0xb3d71250436dd712,0x1250437dd7125043,0xa5a43812504311d7,0x2506a4393d812506,0x25043812509b4371,0x37ea1825043818bc,0x9c25043712d5d504,0x9504371ac2504371,0xa71822950438ea22,0x2aa0463712543597,0x12504c3d32a81]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 716) (nx := stop_X7) (decH stop_P8 801 [0xd54d50eb60fba990,0xa2950e2b60e99064,0x4b0d60f9907c60fb,0x4d90e80e774d70e0,0x60f4b74d94d0a0e8,0xdb0ef60f074d6fde,0xe84dd0ec0e5b4da4,0xe52c4dd4d0c4de0,0x70f7190c4d7fd2f,0xf70701929190170f,0x6691190190191270,0x159159029070190,0x4d3001e370f590b9,0xec9ccd31e21e11ee,0xc937c61ec9351e41,0x1c71ef4d29993793,0xef3d7937c81e3c93,0x7c25d15d305dc9f0,0xb1eeba1e7c79391e,0xef4dc1e7cf4d79c9,0x85a85a3470f793d1,0xa85a8ab7097ca75a,0x74a7e1e5ac94fd75,0xb702e5a6f1eab7b9,0xe7ab34dc9ab7c970,0x2e7ab7297997ab12,0xe36b3f0d3cb14d32,0x342e670f570f7932,0x23cbf0d79770f379,0x70f793f0d52e3f0d,0xf970f57901d792c8,0x70f579b70f579a70,0xf579d70f562e79c,0xe501d652c01d79e7,0x7795f70f79501d72,0xfda591901010179,0xda92e5a5982e5a08,0x9280fdaa2e5a180f,0x2e0190190b2e1901,0x380f0e2ed2e5919c,0x9cf2e18c580f480f,0xdd8c055d45d35dac,0x911908c01299c195,0x203e4993d21680f4,0x4a7097ca7019013e,0x72b799711d729717,0xf75a85a811d295a,0x5a15a123e11d2978,0xf097ca880f711d29,0x73c70b7b974a7980,0x753c585877b7b93c,0x5633e3c21d8c984d,0x17065d73c76563c8,0x290b80fa80f7597,0xaa0707015915929,0x43e07075d29c80f7,0xd80f653e5675d85d,0x18963e18907075d0,0x959189e80f18973e,0x1518941f80f89218,0x959189189090f189,0x8921892189218928,0x8928928909289092,0x19190f891928922b,0x2290f2b83e89ba89,0x899960eba2390f89,0x490f22b789722bba,0x2b897690f2ba590f,0x49f993eecd578972,0x95d52951b51ba969,0x580d5f9a3ea92a5d,0x5491b5095f952949,0x395b5d3954c3eb3e,0xbd399a394399ac5d,0x3e39c5dd3e39c5d6,0xf394790fcbdf3ee,0x92f9062d39439489,0xf3e552d229990f52,0x90fd91190f9004e2,0xe19d9095d909519a,0xd9134e24ed5d5114,0x91954ed914a44e15,0xf7649119075d974,0x5d707070197071b9,0xe492749774e64e0e,0xf074e8bd0f5d2e3,0xe793906d72db0ec9,0x3953979392793984,0x16d398a31d398a1c,0x4e391cd90f39226d,0x971ee90fa4e391c9,0xd1d9343d10a17399,0x1d59f90f19593936,0x9d4e41dc4eb4e594,0xe19594a591959195,0x56d46d05e59f4ee4,0xf41d0a0f82e5941d,0xa15a05a15a05a1a0,0xf15a15a125e15e5,94460458]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0x34981250440d3498,0x50435949812504cc,0xd32a814b20463712,0x480d34981250480,0xc97120463a5d7125,0x7120463097120463,0x5043d3d81204631a,0x9a81825043598182,0x1250437a81825043,0x83d8b912504378b9,0x1206a46371825043,0x43098dd818204637,0x814a250437a81250,0x506a43814a250437,0x7125e90434981229,0x506a4381e5d25043,0x981e3d250437ea12,0x4a206361250432a5,0x99a814a25080d371,0x2505a40971250434,0x1825f3d04381]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 716) (nx := stop_X7) (decH stop_P8 1036 [0x392a3935e039039,0x392a392a39145e39,0x92a392a392a3902a,0xa0f393a0f2a392a3,0xf5a0f2a7cd55e04,0x2ac92a02a72a76a,0x62a75e692a02a65e,0xec905d69c92a085e,0xa698a0f7a0f2a065,0xa5e298cd95e02a72,0x692a02ab5e02a21d,0xd6915dc5e2a02a06,0x99a0f190b5ed5e25,0x5e3bcaa0f3e5ebc5,0x6d06e51d51d19bcf,0x6e35916e1966d196,0xf5946d35946e36e2,0x919da0fbcca0fba0,0xf6106a2e3bcea0f3,0x1610616101617fa0,0x156e699cd0690616,0x69669669069b9169,0x9101016690696696,0x1010101076e66e11,0xe1a1b0f0b0f59010,0x6d1a0192b0f059b4,0x5b0f86d4b0f3b0f7,0x996d0597b0f06b0f,0x6e8b0f086ee5e59f,0xacc0d3da6d59c2d9,0xe03a3a6e1a9b0f33,0x6d1a2bd3591a19b6,0xc96dc6eab0f05937,0xe6e3d6ec4e3af9c,0x6d3f6e23df2dbb0f,0xf90d69cc007ec6db,0x90df5e69db0fcb0,0xffb0f596919eb0f,0xf0591c0f86d690c,0xdf9cc4c0f3c0f2c,0xc0f027e6917ed4e9,0xd67e6957e47e37e5,0x7c0f6c0f510d6de3,0xad5d58c0f1fae6d1,0x7e15ac0f9c0f4914,0x491b951515187e57,0xd7dd1d5d31bc0f31,0x3197e39109c1038d,0xf0b7ecc0f03da7e,0xdc10c7ef6d1291dc,0xdec0f10a1d7e39dc,0xfe7e5121d0fc0f15,0x14a515129e6d10d0,0xd15f7e1d0f4914a5,0x1b95151514a51507,0x9949312d0f37a349,0xd0f3137a3108e493,0x931ddd3131317d13,0xd464161d69413135,0x27d61d5d0f4d0f73,0x461dedd416916914,0x4628e46d0f61d18e,0x48e79392ed1ed38e,0xd39103e68e39158e,0x978e1797d0f39183,0x39b9391391391793,0x6e8d0f18973e1391,0x37d11917a157e89f,0x47d23e189198e88e,0xfc8e359b8e89a8e,0x6d359f8ee8ed8e9d,0x86d37909e67eb6da,0x590a590a59fa0a79,0x924d5929e19e26e3,0xfbd0fad0f5946d31,0xd2eed0f79dd0fcd0,0x6d0a57d30a59fd0f,0x7930a07d77d367df,0x7931977e0a34a39e,0xcfcec47d5978e49e,0x930e0f7959fc98ee,0x792e0f91e1e0f395,0x9ee93093033b33e3,0x933e0f8303036b35,0x309309309309e93e,0xe9359ee9309309e9,0x91015e0f5104e0f3,0x9104911951051511,0x515151587d1569e4,0x171d54491595179e,0x41515142497d71d4,0x71d4189e471d100d,0x6a7da8e699e02641,0x6a7d8a7e0f616e0f,0x7606db6768a6068a,0x7d68a68a8e0f68a6,0xe4c9eb9e7a9e476a,0x48d9e7470b7c9745,0x9e0f42a42ac0e748,0xb7e9e51e6941e70b,0x9f9e7ebe9e694c90,0x5094909b7d295690,0x5490905094904909,0x4904916966eb7d29,0x29b7d29694910691,0x4904970aeae0f49,0xcf99ac7d89689749,0xf899a899a8949a4,0xd892189599a59abe,0x22ae0aa6cd1ae0bb,0xcda9292fd2ce0fa9,0x4e102ae0de0f2291,0xaed7d10107010165,0xd7e4ae1083e21d3,0xd6aee4e195aeee0f,0xf0f0fe0f0e7d1966,0x7ae97d87d77d37d0,0x51198ae019019019,0x91f0f0a901901902,0x70a90a9c99aea90a,0xa9aae10a9acd0a90,0xcaea90baea90a91,0x1d081d5095092f0f,0x81d4f0f3f0f0c6e8,0xd05f0fdaef7d563e,0xfaeeae5792979081,0xd52952991d792979,0xbe7f0f5796f0f91,0x1be591d79095793b,7952669]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x43f5d7182504378,0x43712504306d7125,0x120463697104d250,0xd250437b9120636,0x4377125043db715,0xa812504314d71295,0x504399710b250432,0x6a43712046339712,0x371268d504371825,0x85043097178d2504,0x978125043097a81,0x12504321d7125043,0x3f978125043f97a8,0x781254377a712504,0x825043816d125043,0x9812504ec497124d,0xd250437122950430,0x43812504add3719d,0x88d504361826d250,0x182505a4381]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 716) (nx := stop_X7) (decH stop_P8 968 [0x298b16918f0f5a1d,0x8d29252934d4931d,0xecdc69294242b0d0,0xb649298b2941418b,0x6a1e16d2928d18d8,0xf9f0f0938d009064,0xd026a48d238d0af0,0x29bf0f090aa09038,0x8d0cf0f009058d09,0x9058d068d2e4d525,0x909df0f2be519291,0x9192919790949794,0x949775eef0f4919b,0x1fb1da6eff0f7497,0x7ae7d51d19101f00,0x401f301f201f5919,0xf701f56d601f501f,0x1fb1d92e901f801,0xb1d59c01f19b01fa,0x1d3be1927ee6e86e,0xe19e595bee7d4be5,0xfd01fb1d7be6be29,0xf4e198be0f01fe01,0x11fc2e05be16e9be,0xdd27d17d49e88e00,0x51211f190ed111fc,0xf183d51bbeabe68e,0x94a090190411f311,0x10d09e9093b09190,0x97099909ca092909,0x8e9c3e93efaecbe0,0x10d858209e10db7e,0x810d81a82e910de9,0x1c26d16ddbe4281a,0x6ebe4229240292db,0x1f78d2db4242410e,0xfbe48a611ff5d451,0xce28e711f420cedb,0x8a911f811f292db1,0xbb11f688d462a11f,0xd090090ebc11f6d,0xd0090e11fd11f092,0x56020d02f11f4b20,0x67b649615e6962ce,0x21f80e68bb62b67,0x9b6199121f61867b,0x90090699676767b6,0x90090aa0929221f0,0xaa00900900900900,0x590aa0321f231e52,0x9597a19421f59c1d,0x59c1d621f521f591,0x21f193ce821f721f,0x195917ec1dd6e599,0xae19a21fb2e3be59,0xc1db21f4ce599be6,0x692d1d295692c21f,0x7dd1d290a2954925,0xb29d1d6949691694,0x6ced1d5ced21f298,0x2929904969269229,0x1f4927229497ce49,0x992999099098d2e2,0x93e1d3e9380da8d3,0xde1d031ff21f36be,0x9b3df7d53e3793b8,0x936b3c8de1deae3e,0xaceb3e799ce38ce7,0x6d6b13d03d3d8de9,0xe9e8d5c08d6b793b,0x793dcecce6bbce79,0xb3f8de93093032e3,0xd3f8de93ece63036,0x93f8d3493e934909,0xca2292422920923e,0x42625c2323a42092,0xe625c22942d32d21,0x6d6a0dd2d131f2da,0x9e8d08d233d425cc,0xfce2292f90625c2e,0x95d2f9fcd0292092,0x96a0f9020de1ba5d,0x909d96ad909d96ad,0xd96ad9796a19d6ad,0x949d909d19d6ad97,0x9d6a29dd949d96ad,0x240925d96ad926a1,0x31ff927924092409,0x2424242424742422,0x239d41de2468d78d,0xce331f290fd6426a,0x149d2169122918b5,0x9d15252512125162,0x51269169125149d5,0xa9964964525249d1,0x6469b64764431f6d,0xe54eb6429ebe6464,0x1ba9694954531f8c,0xf92dea9a5d95d545,0x9490be5fa631fa9,0xd3dea9e70aa07049,0x11e5669d04de7069,0x4bd807069d0731f6,0x8780899e831f88a,0x9931f64e80809808,0x80870df980284e8e,0x59a91a959a929080,0x9d2a31f6929201a9,0x269289d089d29697,0x9855de39dce089d0,0xa398a99d39539bb3,0x99db31f39631d398,0x8a391c3999d6de39,0x907c31f3999d1e39,0xef7d5796c7999299,0x79b9579e8e6c79cb,0xf6ce31fd31f79291,0x1f141f041f579f31,0x4516c79341f57924,0x7956c5b956c5]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0x90437182504393d8,0x8b811b2504371828,0x504378b81250437a,0x71d7a8125c063612,0x2504371d78125043,0xd2d7a81298d04361,0x25043d2d78125043,0x498b7250432a8b71,0x2506a43a3d825043,0x43712506a4330d81,0x125fc0437125bdd0,0x9a8d881d22950437,0x255c043781250430,0x1d9a7125043f2d71,0x2504cc3098125037,0x1d81250480d30981,0x1825437718250433,0x4637a7125043b8d7,0x43ba712046377120,0xc97120cdd4361250,19203081]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 716) (nx := stop_X7) (decH stop_P8 918 [0xa79291541f441f79,0x9796979641ffa79f,0xa79841f6979741f6,0x79096979b3d6979f,0xfa69b969fa2691fa,0xa93597de35937969,0xe2dea41f941fcce3,0x30a593499deafd8d,0x3b41fa9324d5930a,0x930abde30aade30a,0xd6ce590a590a5934,0x49a9d28d18da9d18,0x94959faa9359c41f,0xf6dec1ed41f4959a,0x82981051ff41fe41,0x7097ca7bb8bb8fb1,0x8181fbdde11fdcde,0xfb2917108e7174a7,0x39b9d151f79977b7,0xd39ba2cdeded9a4e,0x39251fd939d939c9,0xd9b9d39d939c9dba,0x439ba39ba39c9dba,0x54d3cdfde4764296,0x64db6459db42964d,0xa6422e646da99649,0x351f0590ee0646b,0x919451f04be06e59,0xadd31ee0d9d57d5,0x2ee39303931551f3,0x2431393591335d13,0xb912692b942412b9,0x40c1429155d45d42,0xb90412124243ee59,0x1390b9018e651f59,0x7a3397a391751f39,0x973999391851f339,0x39339591394ee133,0x479d951f64391391,0x5ee46b916696b946,0x1646401e5940c141,0xba4cda51f01ce646,0x699065de9d699070,0x51fc51f996bab51f,0xeef9e76ee075cd0d,0x9252990998ee65d7,0xb89cb289e51f2899,0xf8928959189f51fc,0x9289261f2161f061,0x892cb8924cf9cb28,0x9591892c689361f6,0x6892c89461f68968,0x19062c64cf92c689,0x1f561f71970697e1,0x3dd1091410701966,0x2914e6d9ee1761f4,0x9909ae4861f17141,0x961f498a78a498a7,0x4da61f997088daee,0x51a51a5091a7a1a4,0xab61f1a01a51a51a,0xa51a51a51a5091a3,0x1ab6e3a1a51a5091,0x9d141416914c61f5,0x92414140cbee169d,0x7219f9d291909240,0x61fcee2192919764,0xe61f219f9d29194d,0x90198ae019085e64,0x190251190b91901,0x3a09f61f3a33a0ad,0xa03afade93e93a09,0x33a03a0ad0e90093,0xd3e93a0cee23a2be,0x636363619303e9d8,0x3636363230930363,0x1f071f6956363636,0xf30d530deeedee17,0x371f495cafee5271,0x499fd5099ce5471f,0x8de530d25ea30d69,0xa1ad690a249530d,0x28b569264922928b,0xc8b5492569c0de8d,0x9a9d8b694969669f,0x9b1e6926926d2296,0x71f0101571f01014,0xf771f10d9101ee16,0x10d912ad11910871,0x6d1d93971f0fedde,0xd1fe3959d17d87d3,0xc71f1b71fa71f476,0xa2fe456de71fd71f,0x12adfcec193fe147,0x41f1effd44fef71f,0xfe181f6fe081f5fe,0xde3d07ec6dd3d417,0xe36e4ce05e10c1d6,0xe2e281f47be6be46,0x197d43add9d1381f,0xdfcec18fe27d44ad,0x1f0ce581f481f459,0xe2900df1d0781f68,0xf1d07aef1d01b944,0x1d000d79e6ad5ad1,0x90092909029b90f,0x9009e9090881f090,0x96d7ad1dd0e943e0,0xc8d9fee97adb2d02,0x8087ad8084ed2]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 32 [0x4091a71825043c98,0xa81250409ca71250,0x25043f9818250431,0x4371250ddd43718,0x8125e904371288d5,0x5043781bc250437a,0x36d6ac2504361bc2,0x4d61204619612063,0x6120446d36125043,0x2044d4661250403d,0x413d612504edd61,0x371a712504ec6125,0x7812504375981504,0x4379a81250480d3,0xd812504b5d378125,0x2504f96125043783,0x49814a2506a438ea,0x9b432a812506a43,0x8125000d43498125,0x18255c043]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 716) (nx := stop_X7) (decH stop_P8 797 [0x5981fa1d02d51691,0x9c81fb81fa81ffee,0x14d009509050a1d0,0xee1d151d81f4948d,0x9009e81f42ec8d9f,0xa7e2962eafe8fd00,0x102d29010102da6d,0x81f1bfe7de02d229,0x900912d0980881ef,0x9191f0090091f0,0xc12de2d00ad85d09,0x6a8d49612d04906c,0xaa0904912d60a0d,0x2cfe0090091aefbd,0xcfe94d05fd2ace49,0x529eeedee695d4d0,0x495295095f9529a9,0x9509a8d5391f291f,0xc0db0d5eaa96949f,0x96a79495f9dfea92,0x9b8d06d798ad48d7,0x94979095de79e4d4,0x4979491f49afe790,0x26a26a8adb5d7909,0x6aefe9de8adced79,0x92907795f3d79579,0x9901591592905915,0x691f591f4c949929,0x4ffe0b409791f409,0xa5e4c9d0eded000f,0xb419991f419891f,0xc90b7aae456ea91f,0x7e0dd91fc91fb91f,0x9e0d9920e4c90b74,0xb7ee4d9e70b7472,0x51ba91b69e91f505,0xf4950495fce51b50,0x1ba91b691b495100,0x2a92449a90de51b5,0x24d2d24f91f24ca9,0xcd011945b242421b,0xa1f070a1f04dd19d,0x72a1f200ff7e1191,0x1f3a1f190300f719,0xf8e1190195a1f04a,0x7a1f596a1f1907fe,0xba1faa1f9a1f8a1f,0xe19ea1f0da1fca1f,0xd8e598be5ae0ee3c,0x1b1f0b1ffa1f06fe,0x90500fe7e1400f19,0x3ee600f59b90b901,0x9700f48e12b1f190,0x5901901901901909,0x97a99299905fec8e,0xfdeede4b1f3b1f9,0x1f6b1f5b1f800ff9,0x1f8b1f24de0f907b,0xea2ab1f425ca0d9b,0x1f468d25bea2bb1f,0x1ffb1feb1fdb1fcb,0xc0db0d900f42420c,0x5b4242efd425b80d,0xba00f4ea1c1f1de4,0x5bb00f4ea5b4d6d5,0xe24e1241414a00d1,0xc1f40dd64153d234,0x7d10adc14ac00f12,0x3ad1a00f2dde1e4d,0xa67a6126d5efbedc,0x963d1261617a1617,0xd00f3c1f16161612,0xf41414c1f21500f4,0xc1f4a2d200f615c1,0xd33d02e4e00f1516,0xae7c1f15124ad16e,0x614141416141414c,0xf493d69c1f8c1f41,0xe6bbeabe1f00f700,0x149148fe14149413,0x29db5dc7df9e5d04,0x937d189abd5bd39d,0x989151d00f891418,0xd26800f896891895,0xad6c9ac1f61896bc,0xb8e62a8962688969,0x6c96eb69adc969ad,0x68967b625e896289,0x89a0e6889676762b,0x762b61062bbc1f61,0xe897676bacc1f606,0x97189110f010f73d,0x9c97897aad7c90bc,0xc92a89c9e0e7c988,0x90c9aadc9aaddc1f,0x7c961e69c97c9ebc,0x310a14a357d138ee,0x3131313fa210f131,0x3b93131314a3134a,913]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x6 : List (List Nat) := decS stop_W 32 [0x356d71825043f1d8,0x8166d25043712504,0x4371d881d1250437,0xd618254359718250,0x1c82504381250476,0x43812506a4371d81,0x2c8d50437184a250,0x4309812541d04371,0x50430911d81252b0,0x635961286d043612,0x7d8d8120639a6120,0x250432ac98125043,0x91a81250432a1a81,0x12504fdd61250434,0x37e8d812504360d7,0xc371b25043612504,0xd8125dc43618254c,0x4cb378125043754,0xd49810b250437125,0x43092a8125043a5,293]
set_option maxHeartbeats 0 in
theorem stop_I8x6 : LevelN true stop_T 8 stop_D8x6 := levelStep_fast (nl := 716) (nx := stop_X7) (decH stop_P8 884 [0x40d340d3291ac9c3,0x10fc7e339313ec1f,0xd343140d3987e343,0x940939340dbde340,0x764762922d291410,0x2d2940940922d294,0x1f622d29414176e2,0xa96daa9da0410ffc,0xd1f629510fa9296,0x9a9b9a919a9b9a90,0x494019300f1d1f01,0x474612e00e459159,0x429429492940be0d,0xd4aee0c41610f459,0x9c340e30e98d4688,0x600f0a3fa13291ac,0x30a132310a339313,0xc9dd0a39319313b9,0xa792d1f13d30a4aa,0x92933d1f310f67d0,0xf58e119025d4d1f3,0x39e50d6950190f00,0x9469150d694bfd69,0xdade6950d6ad5ad6,0x4916950d5d1f6950,0xe1614a6196126491,0x11914a12615916f2,0x96977da969561616,0x6929691691a94691,0x710fa916946ad5ad,0x9691969169b9a9fa,0x2997a49169469194,0x4973d2296d1f4929,0x8d1f109938e27d1f,0x1b9da05ee4ee9d1f,0xfdabd1fad1fb9da,0xda079ddd1fcd1f51,0x9293093ed1f01da1,0xca30930930930930,0xfd1f33b093093093,0xca36b31e1f3b0e1f,0x51a51a091a031a38,0xa585d1a51a51a51a,0xa01a091a51a51a51,0xf59b90651a091a51,0x190190b90bee210,0x2d96e05919014e19,0x6d67df6d591937ef,0x9c5e2e1f4ae03ad3,0xf01909ee19400f01,0x47e23dc2d01193e1,0x1f4e1f04ad07d119,0x263d1214a21bae5e,0x210a12810f12653d,0x8591808086212126,0x809808780866e1f,0xed08082910f85918,0x8097e1f809808089,0x808a10f8298e1f87,0xed082498a10f8087,0x1f80808b00f9e1fa,0x98087808a98c9ae,0xed8a98a98ea000f8,0x70f929f9087eda9e,0x77ce71974a7097ca,0xd8a2bb8272b760d,0x24fe60dd7d88a726,0x728a31d260de00f8,0xce1fbe1f4764760d,0xc64d54dee1fde1f,0x496498d64fe1f594,0x6ba64dfd646da996,0xecefb291f1f0f1f1,0x3f1f72f1f5ed100f,0xe69e10fefb294f1f,0xf7fb29fb75f1f2e,0x96f1fd8d30ab9db1,0x938f1f7f1ff9d0a7,0x6dd8c005d9f1f392,0x1424208c00a35dac,0x263ed2bad42d32d2,0xa1d2c10f4209af1f,0x2e92bad1fe262bad,0x10f121bf1f4c10f6,0x1cfd4cf1f10a1add,0x2141900fdf1f2124,0xbe1ad16123fe1641,0x37b910f39b3ef1fd,0x38ed7ca3093ca309,0x1f7b3ae39b390e49,0x374a3b934a3b93ff,0x2f6002f39b7b349,0xb4979969b39939b1,0xf7e9d493202f737,0x7399e9d4999329b1,0x9808c987302f8c98,0xf80808e10f8c980,0x808410f680ae58e1,0x987402f809808c9,0x86870df980809808,0x8087808591813bd,0x806bce94d8]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x7 : List (List Nat) := decS stop_W 15 [0xd043612504309498,0x436128904361296,0x98178d5043612f8d,0x50437a812506a43f,0x37ea12504378ea12,0x50ab43781202d504,0x497125043709d812,0x125043eb71250499,0x949812504314d2a8,19203129]
set_option maxHeartbeats 0 in
theorem stop_I8x7 : LevelN true stop_T 8 stop_D8x7 := levelStep_fast (nl := 716) (nx := stop_X7) (decH stop_P8 380 [0xdf98e9ffe809808,0x8087858585858587,0x710f59b9065d4d85,0xfe1be59b90b9089e,0x52edfea3e502fb9b,0xd5972e602fd3eefe,0x9802f702f28d592a,0xb02fa02f902f94eb,0xb90610fc02f59b90,0x92896a2899929990,0x2892892892892890,0x6a2c7d8928909289,0x8926a7892892d02f,0x2f539895392896a,0xde398939cad9a39e,0x2f399a3989399ac,0x9cad9a39529d395f,0x4c5439cad9a399a3,0x12f52d4249a4cf9,0x59a39d4212f6112f,0xd4214597bd49a59a,0xf0ebddbd04e42f5,0x2d229312f49292f1,0xf70e03fd2412f499,0x10f424a4da4d0f10,0xdadc00f41dad6918,0x12fdad00d41422fe,0xd412469169141425,0x4612f5940c155d45,0x2f12692d10f42412,0x35e7070742124271,0x5858707aa110fc9e,0xaa95e055eb4d75aa,0xf621e56aa056812f,0x12f0906ee7aa7912,0x90090090ead29a,0x9db8d06d2eade5d,0x8780870ead7078d,0x820d80822ce820d8,0x80808708087bb8bb,0x858aa010fb9e8087,0x8585808785858585,0x8b12f5b4d878585]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := (((stop_D8x0 ++ stop_D8x1) ++ (stop_D8x2 ++ stop_D8x3)) ++ ((stop_D8x4 ++ stop_D8x5) ++ (stop_D8x6 ++ stop_D8x7)))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append (LevelN_append stop_I8x0 stop_I8x1) (LevelN_append stop_I8x2 stop_I8x3)) (LevelN_append (LevelN_append stop_I8x4 stop_I8x5) (LevelN_append stop_I8x6 stop_I8x7)))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 239 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[3,13,18,16,22,0,24,17,143,121,112,131,28,137,200,238],[134,31,227,38,288,311,440,497,20,392,335,294,445,634,710,421],[422,435,436,531,545,427,428,441,558,567,368,377,434,654,412,591],[743,604,483,105,724,624,475,476,484,442,744,566,568,369,378,409],[410,656,413,437,532,746,383,605,606,763,668,602,573,432,725,424],[544,635,453,493,540,478,479,711,481,482,414,505,142,797,580,353],[642,506,494,354,416,495,355,643,456,457,458,687,530,508,460,461],[625,370,371,477,535,491,398,399,561,419,541,425,358,420,359,423],[678,551,405,525,552,527,754,529,512,513,499,500,526,528,539,574],[575,462,360,480,677,546,361,501,569,521,349,455,572,510,470,581],[449,407,450,565,533,397,554,555,742,522,350,376,465,523,582,579],[451,351,408,430,511,534,794,556,395,396,630,771,485,486,391,429],[363,502,467,509,389,562,381,518,547,382,538,468,603,146,431,537],[393,584,490,548,344,426,549,394,438,364,728,503,345,466,607,608],[348,433,576,550,387,498,598,471,472,662,439,504,507,622,385,708],[447,464,496,631,372,386,373,543,418,536,473,570,404,695,637,469],[686,703,611,735,726,401,356,487,673,649,593,517,641,753,488,756],[402,514,352,676,594,519,542,362,446,390,459,520,627,516,684,515],[415,417,406,452,411,444,759,388,755,653,655,618,648,443,492,379],[733,619,651,652,357,380,734,571,489,454,375,346,403,400,347,557],[713,799,796,474,560,660,720,366,714,609,696,751,563,702,798,613],[623,553,577,578,564,802,463,559,374,384,767,661,721,768,778,365],[367,524,715,610,697,448,752]]
def stop_D9 : List (List Nat) := decS stop_W 28 [0xa250437b91250437,0x32a7125043dcd714,0x971250438b712504,0x12506a4371250434,0x4371d7125043ecd7,0xd7125043d2d71250,0x25043097125043a5,0x43ca7125043f971,0x4371255c0437125,0x9a71250435971825,0x12504383d7125043,0x12046361bc250437,0x480d3712504cc37,0x43712504b5d37125,0xea125043781d1250,0x25043771250437a7,1]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 239) (nx := stop_X8) (decH stop_P9 879 [0x7a6a5a4a6903a690,0xd069a4d06994d020,0x99a08a79d4dc4db4,0x9e4d020dacabaaa7,0x15d05d01079f4d07,0x6055d45d35d25d62,0x1375d65d0ea3602,0xaa5d95dfa380185d,0xb8d5d0202c5db5d0,0x4b83b022b1be5d00,0x380208b7b286b05b,0x6d16d06d039b0f5d,0xebdbcbbb60ab6022,0x6d46d36d00c3fb9b,0x96d01386d76d66d5,0x2c6d0a3b6da6d231,0x29d6d2c0ab1c3029,0x297c6c5c4ce6d03c,0xcdcccbc29ac09c8c,0xb01c32930300dfce,0x917d289207df6d5f,0x30d37d27d20d10d9,0x921239247d50d40d,0x280d4a70daa560d9,0x9990d57d26209299,0xa9120bcbb77d67d,0x14202a7d97d087d4,0x910d7d2c7db7d014,0x70d414a0d0e7d40a,0xd014140d0dc0db0d,0x18d008d40a9102f7,0xdf0de0d80d41428d,0x8d238d0101414001,0x68d58d2b9212024,0xdb920707b92078d2,0x72c088db92050511,0xd27198d01731d21d,0x492c8d41d7b8da8,0x9df8de8dd8d051d7,0x1d049029d719d070,0xd91d81d71d021d76,0x49d1d0c1db1d49a1,0xd12d02df1de1d10d,0x3c049d490b039d22,0xd59d0c51d01aea02,0x52d42d30d1a32d69,0x279d4c01a1b062d,0xd2a81d99d89d02a,0x2a2b092d82d72d5,0x2d2c910a2dc9025c,0x9db9d0a9dc90c2db,0xadf9de9dd9d0c9c,0xdf1de1d192ad1ad2,0xad6ad5ad4ad3add2,0xdbadaad9ad898ad7,0xdf2d2cad72de2d42,0x33d23d1913d03db2,0x9ead1dadb0d43dba,0xd5a53d390bd1fad3,0x9e9d990d219e0d63,0x1bd197b73d2e909d,0xccb5bd4bd3bd22bd,0x9bd68bd7bd6bddcc,0xcbd10bbd1010aabd,0x1d1fbd02ebd10dbd,0xd03d283d1210cd0a,0x1cd13b0a3d93d13,0xcd4cd3cd12cd017c,0x8cd7cd16cd010125,0x3d1acd0d1d19cd05,0xd16b0c3d43d5a0db,0x2ecddcdccdac0bc,0xd510d3d100ddfcd1,0x20df961d010e3d63,0xf91dd0204df3dd2d,0xd4dd3dd2dd01031d,0xddb1d7dd11d6dd5d,0xddbddadd9dd1a918,0xa2d01fddeddddd0c,0x3a0b3d18a01083d1,0xd24d14d23d60dd3d,0x22ed1018c1ed4b0e,0xed4ed1213ed091d1,0x7ed1f2d2126ed105,0xd19ed058ed1016c0,0x101012bed1aed0c1,0x15b034d33d59aced,0x51010101019c0ded,0x4d73d2601044d53d,0xfdfed08eed60805,0x2d40df932d71d1fd,0xf92fd02074d64de,0x26fd8925fd4fd3fd,0x19259212398fd7fd,0xcfd5bfdafd29fd62,0xdefdf3d02d592dfd,0xd200e82d64d52dff,0xd6ac0dca514d5993,0xe10e5984d2592f0,0x8940e41d30eecdb2,0x90e180e70e60e50e,0x919e9d91b0ea0e39,0xee0e6d0efac0e20,0x41e31e21e11e01ef,0xd22d12d0961e51e2,0x4d62d91e81e71e04,0x9a3dc2d2a1e92d7,0x4dd0dc3dda34d24d,0x4de9d9201de3d7a4,0x1ec1eb1e098b54d8,14667453]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 28 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[395,372,381,390,354,396,375,374,38,355,363,377,376,356,369,357],[385,365,358,360,351,364,366,345,361,352,367,344,362,353,350,359],[370,371,382,368,346,347,383,391,348,349]]
def stop_D10 : List (List Nat) := decS stop_W 1 [19203126]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 28) (nx := stop_X9) (decH stop_P10 42 [0x9291909876543210,0x9a99989796959493,0xa2a1a0af9e9d9c9b,0xaaa9a8a7a6a5a4a3,0xbfaeadacab]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 16333094665165262350
def wit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [9]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 48) (p2 := 49) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130495__k13
theorem PEqualNP.Outside.V_meta_130495__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16333094665165262350 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16333094665165262350 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130495__k13.upper, PEqualNP.Outside.V_meta_130495__k13.lower⟩
