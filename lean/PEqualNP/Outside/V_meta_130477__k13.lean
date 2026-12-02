import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130477__k13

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

def s1_T : Nat := 0x7e7e7e7e7e7e7e7e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64]
def s1_QM : List Nat := [1,128]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c0,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a,0x5050505050505050,0x3030303030303030,0xc0c0c0c0c0c0c0c,0x2222222222222222,0x4444444444444444,0xcececececececece],[0x8a8a8a8a8a8a8a8a,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xb0b0b0b0b0b0b0b0,0xa2a2a2a2a2a2a2a2,0xf4f4f4f4f4f4f4f4,0xdcdcdcdcdcdcdcdc,0xc4c4c4c4c4c4c4c4,0xbabababababababa]]
def s1_P2 : List (List Nat) := []
def s1_D2 : List (List Nat) := decS s1_W 15 [0x3891032179326903,0x321b9320a939910,0x910321d9341331c9,0x320a0356032f903e,0x2873211a]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 0) (nx := []) (decH s1_P2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 15 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[11,14,7,0,12,10,4,13,1,5,8,2,3,9,6]]
def s1_D3 : List (List Nat) := decS s1_W 12 [0x1019421009421034,0x2104210294421042,0x1074210394216045,0x594210494281042,33]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 15) (nx := s1_X2) (decH s1_P3 17 [0x9111909008765432,93623186]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
def s1_X3 := toC16 s1_D3
set_option maxHeartbeats 0 in
theorem s1_N3 : 12 = s1_D3.length := by decide +kernel
def s1_P4 : List (List Nat) := [[8,9,10,11,0,3,1,2,6,5,7,4]]
def s1_D4 : List (List Nat) := decS s1_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s1_I4 : LevelN true s1_T 4 s1_D4 := levelStep_fast (nl := 12) (nx := s1_X3) (decH s1_P4 12 [0x291909876543210]) s1_cfg s1_I3 s1_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_I4 (by decide +kernel)
def s2_T : Nat := 0x6e6e6e6e6e6e6e6e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32,64]
def s2_QM : List Nat := [1,16,128]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c,0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2]]
def s2_P1 : List (List Nat) := []
def s2_D1 : List (List Nat) := decS s2_W 2 [1582850]
set_option maxHeartbeats 0 in
theorem s2_I1 : LevelN true s2_T 1 s2_D1 := levelStep_fast (nl := 0) (nx := []) (decH s2_P1 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_X1 := toC16 s2_D1
set_option maxHeartbeats 0 in
theorem s2_N1 : 2 = s2_D1.length := by decide +kernel
def s2_P2 : List (List Nat) := [[1,0]]
def s2_D2 : List (List Nat) := decS s2_W 4 [0x1063105314031033]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 2) (nx := s2_X1) (decH s2_P2 2 [16]) s2_cfg s2_I1 s2_N1 rfl (by decide +kernel)
def s2_X2 := toC16 s2_D2
set_option maxHeartbeats 0 in
theorem s2_N2 : 4 = s2_D2.length := by decide +kernel
def s2_P3 : List (List Nat) := [[2,3,1,0]]
def s2_D3 : List (List Nat) := decS s2_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep_fast (nl := 4) (nx := s2_X2) (decH s2_P3 4 [12816]) s2_cfg s2_I2 s2_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_I3 (by decide +kernel)
def s3_T : Nat := 0x6eea6eea6eea6eea
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s3_y0 : SliceProp true s3_R s3_T (0xcccccccccccccccc,5,[0,2,3],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_y1 : SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_y2 : SliceProp true s3_R s3_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_y0,s3_y1,s3_y2,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(2,[(0,0,2)]),(0,[(3,0,1),(3,3,2)]),(1,[(0,0,2)]),(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(3,0,2),(3,3,1)]),(1,[(2,0,2),(3,3,1)]),(1,[(2,0,2)]),(0,[(0,1,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384]
def s3_QM : List Nat := [1,4,16,256,4096,32768]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 14 14 63 10 6 64 0x41041041041041 0xfffffffffffffff s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x5050505050505050,0x5500550055005500,0xf000f000f000f000,0xa0f0a0f0a0f0a0f0,0xaf00af00af00af00,0xaa00aa00aa00aa00,0xa0a0a0a0a0a0a0a0,0x50f050f050f050f0,0xa000a000a000a000,0x5000500050005000,0xaaa0aaa0aaa0aaa,0xff50ff50ff50ff50],[0xf5f0f5f0f5f0f5f0,0x5f005f005f005f00,0xfaaafaaafaaafaaa,0xc444c444c444c444,0xcc40cc40cc40cc40,0xc4c0c4c0c4c0c4c0]]
def s3_P3 : List (List Nat) := [[11,2,4]]
def s3_D3 : List (List Nat) := decS s3_W 3 [0x90542b904432a904,60]
set_option maxHeartbeats 0 in
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P3 3 [528]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_X3 := toC16 s3_D3
set_option maxHeartbeats 0 in
theorem s3_N3 : 3 = s3_D3.length := by decide +kernel
def s3_P4 : List (List Nat) := [[3,2,0,4,1,5,14,12,10,15,16]]
def s3_D4 : List (List Nat) := decS s3_W 18 [0x753210295361045,0x2104953210395321,0x7432105953107553,0x3218056921045310,0x553101945218045,0x2180432108953791,0x5539921052100955,9744]
set_option maxHeartbeats 0 in
theorem s3_I4 : LevelN true s3_T 4 s3_D4 := levelStep_fast (nl := 3) (nx := s3_X3) (decH s3_P4 20 [0x1209018726540102,3150227]) s3_cfg s3_I3 s3_N3 rfl (by decide +kernel)
def s3_X4 := toC16 s3_D4
set_option maxHeartbeats 0 in
theorem s3_N4 : 18 = s3_D4.length := by decide +kernel
def s3_P5 : List (List Nat) := [[1,0,25,29,17,18,14,31,7,8,4,6,2,9,30,20],[13,22,24,23,28,15,27,26,19,16,21]]
def s3_D5 : List (List Nat) := decS s3_W 5 [0x95321045326105,0x3210553210195321]
set_option maxHeartbeats 0 in
theorem s3_I5 : LevelN true s3_T 5 s3_D5 := levelStep_fast (nl := 18) (nx := s3_X4) (decH s3_P5 62 [0x101797160569594,0x802b9a9991895028,0x109313c919409106,0x2920d9394022919,0x131a0af90e954939,95379]) s3_cfg s3_I4 s3_N4 rfl (by decide +kernel)
def s3_X5 := toC16 s3_D5
set_option maxHeartbeats 0 in
theorem s3_N5 : 5 = s3_D5.length := by decide +kernel
def s3_P6 : List (List Nat) := [[5,1,0,17,15,16,18,14]]
def s3_D6 : List (List Nat) := decS s3_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s3_I6 : LevelN true s3_T 6 s3_D6 := levelStep_fast (nl := 5) (nx := s3_X5) (decH s3_P6 11 [0x12706254130]) s3_cfg s3_I5 s3_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_I6 (by decide +kernel)
def s4_T : Nat := 0x1a1a1a1a1a1a1a1a
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16]
def s4_QM : List Nat := [1,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xeaeaeaeaeaeaeaea,0xb0b0b0b0b0b0b0b0]]
def s4_P1 : List (List Nat) := []
def s4_D1 : List (List Nat) := decS s4_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s4_I1 : LevelN true s4_T 1 s4_D1 := levelStep_fast (nl := 0) (nx := []) (decH s4_P1 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_X1 := toC16 s4_D1
set_option maxHeartbeats 0 in
theorem s4_N1 : 2 = s4_D1.length := by decide +kernel
def s4_P2 : List (List Nat) := [[0,1]]
def s4_D2 : List (List Nat) := decS s4_W 4 [0x1063150310431303]
set_option maxHeartbeats 0 in
theorem s4_I2 : LevelN true s4_T 2 s4_D2 := levelStep_fast (nl := 2) (nx := s4_X1) (decH s4_P2 2 [16]) s4_cfg s4_I1 s4_N1 rfl (by decide +kernel)
def s4_X2 := toC16 s4_D2
set_option maxHeartbeats 0 in
theorem s4_N2 : 4 = s4_D2.length := by decide +kernel
def s4_P3 : List (List Nat) := [[2,3,0,1]]
def s4_D3 : List (List Nat) := decS s4_W 1 [4611]
set_option maxHeartbeats 0 in
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := levelStep_fast (nl := 4) (nx := s4_X2) (decH s4_P3 4 [12816]) s4_cfg s4_I2 s4_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_I3 (by decide +kernel)
def s5_T : Nat := 0xacacacacacacacac
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P2 : List (List Nat) := []
def s5_D2 : List (List Nat) := decS s5_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s5_I2 : LevelN true s5_T 2 s5_D2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_I2 (by decide +kernel)
def s6_T : Nat := 0x78a078a078a078a
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,3,1],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true)]
set_option maxHeartbeats 0 in
theorem s6_y0 : SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f,4,[0,3,1],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_y1 : SliceProp true s6_R s6_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_y2 : SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true) := mkSlice (w := 1) s6_B s5_B s5_L (by decide +kernel)
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_y0,s6_y1,s6_y2,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[(0,0,2)]),(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,128,256,512,1024]
def s6_QM : List Nat := [1,4,16,32,64,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0x8888888888888888,0xaa00aa00aa00aa,0xaa00aa00aa00aa00,0xf8f8f8f8f8f8f8f8]]
def s6_P3 : List (List Nat) := []
def s6_D3 : List (List Nat) := decS s6_W 2 [0x245407144]
set_option maxHeartbeats 0 in
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P3 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_X3 := toC16 s6_D3
set_option maxHeartbeats 0 in
theorem s6_N3 : 2 = s6_D3.length := by decide +kernel
def s6_P4 : List (List Nat) := [[5,1,4,2,0]]
def s6_D4 : List (List Nat) := decS s6_W 3 [0x2315502316502144,0]
set_option maxHeartbeats 0 in
theorem s6_I4 : LevelN true s6_T 4 s6_D4 := levelStep_fast (nl := 2) (nx := s6_X3) (decH s6_P4 6 [17185]) s6_cfg s6_I3 s6_N3 rfl (by decide +kernel)
def s6_X4 := toC16 s6_D4
set_option maxHeartbeats 0 in
theorem s6_N4 : 3 = s6_D4.length := by decide +kernel
def s6_P5 : List (List Nat) := [[1,3,4,5,0,6]]
def s6_D5 : List (List Nat) := decS s6_W 1 [8980]
set_option maxHeartbeats 0 in
theorem s6_I5 : LevelN true s6_T 5 s6_D5 := levelStep_fast (nl := 3) (nx := s6_X4) (decH s6_P5 8 [0x10543120]) s6_cfg s6_I4 s6_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_I5 (by decide +kernel)
def s7_T : Nat := 0x2cc02cc02cc02cc
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s7_y0 : SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s7_B s4_B s4_L (by decide +kernel)
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_y0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,64,128,512]
def s7_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s7_P4 : List (List Nat) := [[0]]
def s7_D4 : List (List Nat) := decS s7_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s7_I4 : LevelN true s7_T 4 s7_D4 := levelStep_fast (nl := 0) (nx := []) (decH s7_P4 1 [0]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_I4 (by decide +kernel)
def s8_T : Nat := 0x2cec2cec2cec2cec
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s8_y0 : SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_y0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s8_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P4 : List (List Nat) := [[0]]
def s8_D4 : List (List Nat) := decS s8_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s8_I4 : LevelN true s8_T 4 s8_D4 := levelStep_fast (nl := 0) (nx := []) (decH s8_P4 1 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_I4 (by decide +kernel)
def s9_T : Nat := 0x2c2c2c2c2c2c2c2c
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32]
def s9_QM : List Nat := [1,2,16,64,128]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xdcdcdcdcdcdcdcdc,0xe0e0e0e0e0e0e0e0]]
def s9_P1 : List (List Nat) := []
def s9_D1 : List (List Nat) := decS s9_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s9_I1 : LevelN true s9_T 1 s9_D1 := levelStep_fast (nl := 0) (nx := []) (decH s9_P1 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_X1 := toC16 s9_D1
set_option maxHeartbeats 0 in
theorem s9_N1 : 2 = s9_D1.length := by decide +kernel
def s9_P2 : List (List Nat) := [[0,1]]
def s9_D2 : List (List Nat) := decS s9_W 4 [0x1063150310431033]
set_option maxHeartbeats 0 in
theorem s9_I2 : LevelN true s9_T 2 s9_D2 := levelStep_fast (nl := 2) (nx := s9_X1) (decH s9_P2 2 [16]) s9_cfg s9_I1 s9_N1 rfl (by decide +kernel)
def s9_X2 := toC16 s9_D2
set_option maxHeartbeats 0 in
theorem s9_N2 : 4 = s9_D2.length := by decide +kernel
def s9_P3 : List (List Nat) := [[2,3,0,1]]
def s9_D3 : List (List Nat) := decS s9_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := levelStep_fast (nl := 4) (nx := s9_X2) (decH s9_P3 4 [12816]) s9_cfg s9_I2 s9_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_I3 (by decide +kernel)
def s10_T : Nat := 0x2e2e2e2e2e2e2e2e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32]
def s10_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s10_P2 : List (List Nat) := []
def s10_D2 : List (List Nat) := decS s10_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s10_I2 : LevelN true s10_T 2 s10_D2 := levelStep_fast (nl := 0) (nx := []) (decH s10_P2 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_I2 (by decide +kernel)
def s11_T : Nat := 0x24e024e024e024e
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xff00ff00ff00ff,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s11_y0 : SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_y1 : SliceProp true s11_R s11_T (0xff00ff00ff00ff,3,[1,0,2],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_y0,s11_y1,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,64,512]
def s11_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc]]
def s11_P3 : List (List Nat) := []
def s11_D3 : List (List Nat) := decS s11_W 2 [0x2105431044]
set_option maxHeartbeats 0 in
theorem s11_I3 : LevelN true s11_T 3 s11_D3 := levelStep_fast (nl := 0) (nx := []) (decH s11_P3 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_X3 := toC16 s11_D3
set_option maxHeartbeats 0 in
theorem s11_N3 : 2 = s11_D3.length := by decide +kernel
def s11_P4 : List (List Nat) := [[0,2,1,3]]
def s11_D4 : List (List Nat) := decS s11_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s11_I4 : LevelN true s11_T 4 s11_D4 := levelStep_fast (nl := 2) (nx := s11_X3) (decH s11_P4 4 [12816]) s11_cfg s11_I3 s11_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_I4 (by decide +kernel)
def s12_T : Nat := 0xaea0aea0aea0aea
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,2048]
def s12_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s12_P3 : List (List Nat) := []
def s12_D3 : List (List Nat) := decS s12_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_I3 (by decide +kernel)
def s13_T : Nat := 0x24ea2aa024ea2aa
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,11,15),(3,3,11),(4,2,18)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[1,0,3,4],false),(0xff00ff00ff00ff,5,[1,0,4,2],false),(0xf000f000f000f0,4,[1,0,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,4,1,3],false),(0xf0f00000f0f0000,3,[0,1,3],false),(0xaa00aa00aa00aa00,3,[4,1,2],true)]
set_option maxHeartbeats 0 in
theorem s13_y0 : SliceProp true s13_R s13_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y1 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4],false) := mkSlice (w := 4) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y2 : SliceProp true s13_R s13_T (0xff00ff00ff00ff,5,[1,0,4,2],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y3 : SliceProp true s13_R s13_T (0xf000f000f000f0,4,[1,0,4],false) := mkSlice (w := 4) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y4 : SliceProp true s13_R s13_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y5 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[0,4,1,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y6 : SliceProp true s13_R s13_T (0xf0f00000f0f0000,3,[0,1,3],false) := mkSlice (w := 16) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_y7 : SliceProp true s13_R s13_T (0xaa00aa00aa00aa00,3,[4,1,2],true) := mkSlice (w := 9) s13_B s5_B s5_L (by decide +kernel)
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_y0,s13_y1,s13_y2,s13_y3,s13_y4,s13_y5,s13_y6,s13_y7,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(6,[]),(3,[]),(4,[]),(1,[]),(5,[]),(0,[(0,0,1)]),(0,[(0,0,1),(1,2,4)]),(2,[]),(2,[(0,1,3)]),(0,[]),(3,[(2,0,1)]),(0,[(0,0,1),(2,2,4)]),(0,[(3,0,3)]),(0,[(3,0,3),(3,4,1)]),(0,[(0,1,3)]),(0,[(0,0,3)]),(0,[(2,0,2)]),(0,[(3,2,3)]),(0,[(1,0,2)]),(0,[(3,0,1)]),(4,[(2,0,2)]),(1,[(3,1,2)]),(1,[(1,1,2)]),(1,[(2,0,1)]),(0,[(2,0,1)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,7,9,13,15,17,18,19,22,25],[0,2,4,6,8,10,11,12,14,16,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,128,512,8192,32768,131072,262144,524288,4194304,33554432]
def s13_QM : List Nat := [1,4,16,64,256,1024,2048,4096,16384,65536,1048576,2097152,8388608,16777216,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 26 26 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0x4c4c4c4c4c4c4c4c,0x5555000055550000,0xaaaa0000aaaa0000,0xa0a0a0a0a0a0a0a,0xf0f00000f0f00000,0xffa0ffa0ffa0ffa0,0xa0aaaaa0a0aaaaa,0x4c004c004c004c,0xaa00aa00aa00aa,0xff000000ff0000],[0xffaaffaaffaaffaa,0x5050505050505050,0x5f005f005f005f00,0xff550000ff550000,0xf0a0f0a0f0a0f0a0,0xcc44cc44cc44cc44,0xa0a0f0f0a0a0f0f0,0xffaa0000ffaa0000,0x4c004c004c004c00]]
def s13_P4 : List (List Nat) := [[12,7]]
def s13_D4 : List (List Nat) := decS s13_W 4 [0x9534273951056495,0x1056f9514064]
set_option maxHeartbeats 0 in
theorem s13_I4 : LevelN true s13_T 4 s13_D4 := levelStep_fast (nl := 0) (nx := []) (decH s13_P4 2 [16]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_X4 := toC16 s13_D4
set_option maxHeartbeats 0 in
theorem s13_N4 : 4 = s13_D4.length := by decide +kernel
def s13_P5 : List (List Nat) := [[1,0,11,9,4,27,7,28,12,22,2,6,29,26,24,14],[5,23]]
def s13_D5 : List (List Nat) := decS s13_W 14 [0x2061205995134065,0xc90513b92051a934,0x4192076130565134,0x612942051320d953,0x51e9342061342039,0x961320856129205,78344]
set_option maxHeartbeats 0 in
theorem s13_I5 : LevelN true s13_T 5 s13_D5 := levelStep_fast (nl := 4) (nx := s13_X4) (decH s13_P5 45 [0x90308030207202,0x9392912121011901,0x7941616905405904,6490261]) s13_cfg s13_I4 s13_N4 rfl (by decide +kernel)
def s13_X5 := toC16 s13_D5
set_option maxHeartbeats 0 in
theorem s13_N5 : 14 = s13_D5.length := by decide +kernel
def s13_P6 : List (List Nat) := [[0,2,1,3,6,5,4,17,9,38,25,39,20,13,32,16],[8,30,28,18,19,29,36,31,37,27,21,33,26,34,35,15]]
def s13_D6 : List (List Nat) := decS s13_W 10 [0x1342069613420596,0x9513205517934206,0x761342089613200,0x4208613420561342,0x1341920613]
set_option maxHeartbeats 0 in
theorem s13_I6 : LevelN true s13_T 6 s13_D6 := levelStep_fast (nl := 14) (nx := s13_X5) (decH s13_P6 142 [0x1010993010897070,0x101010101010a90,0x94603d901c9010b9,0x402090420a8f902e,0x1a0291191410208,0x3920202423921191,0x94930302a5060490,0x124a123a42421235,0x795656921241212,0xa050369032909079,0x15156a5593155]) s13_cfg s13_I5 s13_N5 rfl (by decide +kernel)
def s13_X6 := toC16 s13_D6
set_option maxHeartbeats 0 in
theorem s13_N6 : 10 = s13_D6.length := by decide +kernel
def s13_P7 : List (List Nat) := [[2,3,10,33,29,30,31,28,26,34,32,35,27]]
def s13_D7 : List (List Nat) := decS s13_W 1 [1262085]
set_option maxHeartbeats 0 in
theorem s13_I7 : LevelN true s13_T 7 s13_D7 := levelStep_fast (nl := 10) (nx := s13_X6) (decH s13_P7 18 [0x9021910987650432,3739666]) s13_cfg s13_I6 s13_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_I7 (by decide +kernel)
def s14_T : Nat := 0x2eee2eee2eee2eee
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s14_B s10_B s10_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s14_QM : List Nat := [1,16,256,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P3 : List (List Nat) := [[0]]
def s14_D3 : List (List Nat) := decS s14_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s14_I3 : LevelN true s14_T 3 s14_D3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P3 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_I3 (by decide +kernel)
def s15_T : Nat := 0xaca0aca0aca0aca
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s15_y0 : SliceProp true s15_R s15_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s15_B s10_B s10_L (by decide +kernel)
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_y0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,64,128,512,2048]
def s15_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P3 : List (List Nat) := [[0]]
def s15_D3 : List (List Nat) := decS s15_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s15_I3 : LevelN true s15_T 3 s15_D3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P3 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_I3 (by decide +kernel)
def s16_T : Nat := 0xacaeaca0acaeaca
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,13,29)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0xff000000ff,3,[1,0,2],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xcc00cc00cc00cc00,3,[0,2,4],false)]
set_option maxHeartbeats 0 in
theorem s16_y0 : SliceProp true s16_R s16_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y1 : SliceProp true s16_R s16_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false) := mkSlice (w := 5) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y2 : SliceProp true s16_R s16_T (0xff000000ff,3,[1,0,2],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y3 : SliceProp true s16_R s16_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y4 : SliceProp true s16_R s16_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y5 : SliceProp true s16_R s16_T (0xcc00cc00cc00cc00,3,[0,2,4],false) := mkSlice (w := 10) s16_B s10_B s10_L (by decide +kernel)
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_y0,s16_y1,s16_y2,s16_y3,s16_y4,s16_y5,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(4,[]),(0,[]),(3,[]),(5,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,6,7,9,11,13,14,15,17,19,22,23,25,27],[0,2,4,5,8,10,12,16,18,20,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768,131072,524288,4194304,8388608,33554432,0x8000000]
def s16_QM : List Nat := [1,4,16,32,256,1024,4096,65536,262144,1048576,2097152,16777216,67108864,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 6 6 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xc0c0c0c0c0c0c0c0,0xff000000ff00,0xff000000ff000000,0x2a2a2a2a2a2a2a2a,0xf0f000f0f0f000f0,0xf000f000f000f000,0xf0f00000f0f00000,0x3030303030303030,0x8888888888888888,0xf000f000f000f0,0xf0f00000f0f0],[0xf0f0f000f0f0f0]]
def s16_P3 : List (List Nat) := []
def s16_D3 : List (List Nat) := decS s16_W 1 [2135316]
set_option maxHeartbeats 0 in
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_X3 := toC16 s16_D3
set_option maxHeartbeats 0 in
theorem s16_N3 : 1 = s16_D3.length := by decide +kernel
def s16_P4 : List (List Nat) := [[6,1]]
def s16_D4 : List (List Nat) := decS s16_W 6 [0x5165420585420385,0x5203179527051520,2099505]
set_option maxHeartbeats 0 in
theorem s16_I4 : LevelN true s16_T 4 s16_D4 := levelStep_fast (nl := 1) (nx := s16_X3) (decH s16_P4 3 [16]) s16_cfg s16_I3 s16_N3 rfl (by decide +kernel)
def s16_X4 := toC16 s16_D4
set_option maxHeartbeats 0 in
theorem s16_N4 : 6 = s16_D4.length := by decide +kernel
def s16_P5 : List (List Nat) := [[0,1,5,8,3,9,11,7,6,10]]
def s16_D5 : List (List Nat) := decS s16_W 10 [0x3152031654019315,0x2051542013952029,0x4031595420314964,0x6952703154203516,8241]
set_option maxHeartbeats 0 in
theorem s16_I5 : LevelN true s16_T 5 s16_D5 := levelStep_fast (nl := 6) (nx := s16_X4) (decH s16_P5 43 [0x101021236101010,0x8020235047020201,0x12091215214]) s16_cfg s16_I4 s16_N4 rfl (by decide +kernel)
def s16_X5 := toC16 s16_D5
set_option maxHeartbeats 0 in
theorem s16_N5 : 10 = s16_D5.length := by decide +kernel
def s16_P6 : List (List Nat) := [[0,1,4,2,3,11,13,10,9,6,12,8,15,14,7]]
def s16_D6 : List (List Nat) := decS s16_W 1 [4326165]
set_option maxHeartbeats 0 in
theorem s16_I6 : LevelN true s16_T 6 s16_D6 := levelStep_fast (nl := 10) (nx := s16_X5) (decH s16_P6 35 [0x8476030102010405,0x291019200913121,0x594910393]) s16_cfg s16_I5 s16_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_I6 (by decide +kernel)
def s17_T : Nat := 0x1bfa1bfa1bfa1bfa
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x3333333333333333,5,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0x3333333333333333,5,[0,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12],[0,2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096]
def s17_QM : List Nat := [1,4,1024,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P5 : List (List Nat) := [[0]]
def s17_D5 : List (List Nat) := decS s17_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s17_I5 : LevelN true s17_T 5 s17_D5 := levelStep_fast (nl := 0) (nx := []) (decH s17_P5 1 [0]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_I5 (by decide +kernel)
def s18_T : Nat := 0x2aec2aec2aec2aec
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s18_y0 : SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3],false) := mkSlice (w := 1) s18_B s1_B s1_L (by decide +kernel)
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_y0,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,128,512,2048,8192]
def s18_QM : List Nat := [1,2,16,256,1024,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P5 : List (List Nat) := [[0]]
def s18_D5 : List (List Nat) := decS s18_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s18_I5 : LevelN true s18_T 5 s18_D5 := levelStep_fast (nl := 0) (nx := []) (decH s18_P5 1 [0]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_I5 (by decide +kernel)
def s19_T : Nat := 0x78aff88078aff88
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,0,8),(4,1,17)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[3,0,1,4],false)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,7,[3,0,1,4],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,7,8,9,10,11,12,13,14,15,17,19,23,24,25,26],[0,1,2,4,5,6,16,18,20,21,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,8388608,16777216,33554432,67108864]
def s19_QM : List Nat := [1,2,4,16,32,64,65536,262144,1048576,2097152,4194304,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s19_P7 : List (List Nat) := [[0]]
def s19_D7 : List (List Nat) := decS s19_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s19_I7 : LevelN true s19_T 7 s19_D7 := levelStep_fast (nl := 0) (nx := []) (decH s19_P7 1 [0]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_I7 (by decide +kernel)
def s20_T : Nat := 0x2cecfcf02cecfcf0
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,20,21),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[2,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s20_y0 : SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,7,[2,1,3,4],false) := mkSlice (w := 1) s20_B s3_B s3_L (by decide +kernel)
theorem s20_Y : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨s20_y0,by simp⟩
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,5,6,7,10,11,12,13,14,15,18,19,21,22,23,26,27,29],[0,1,2,3,8,9,16,17,20,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Y (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,0x8000000,0x20000000]
def s20_QM : List Nat := [1,2,4,8,256,512,65536,131072,1048576,16777216,33554432,0x10000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s20_PM s20_QM (toC16 s20_t.cuts) (toC16 (s20_t.kws.map mkKwM)) := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s20_P7 : List (List Nat) := [[0]]
def s20_D7 : List (List Nat) := decS s20_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s20_I7 : LevelN true s20_T 7 s20_D7 := levelStep_fast (nl := 0) (nx := []) (decH s20_P7 1 [0]) s20_cfg (LevelN_nil true s20_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_I7 (by decide +kernel)
def s21_T : Nat := 0x8f808f808f808f8
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s21_y0 : SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false) := mkSlice (w := 1) s21_B s10_B s10_L (by decide +kernel)
theorem s21_Y : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨s21_y0,by simp⟩
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Y (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,64,128,2048]
def s21_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s21_PM s21_QM (toC16 s21_t.cuts) (toC16 (s21_t.kws.map mkKwM)) := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P3 : List (List Nat) := [[0]]
def s21_D3 : List (List Nat) := decS s21_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s21_I3 : LevelN true s21_T 3 s21_D3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P3 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_I3 (by decide +kernel)
def s22_T : Nat := 0x28a028a028a028a
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Y (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,128,512]
def s22_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s22_PM s22_QM (toC16 s22_t.cuts) (toC16 (s22_t.kws.map mkKwM)) := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P3 : List (List Nat) := []
def s22_D3 : List (List Nat) := decS s22_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s22_I3 : LevelN true s22_T 3 s22_D3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P3 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_I3 (by decide +kernel)
def s23_T : Nat := 0xeacaeacaeacaeaca
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := []
theorem s23_Y : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Y (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s23_QM : List Nat := [1,4,16,32,256,1024,4096]
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff s23_PM s23_QM (toC16 s23_t.cuts) (toC16 (s23_t.kws.map mkKwM)) := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s23_P3 : List (List Nat) := []
def s23_D3 : List (List Nat) := decS s23_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s23_I3 : LevelN true s23_T 3 s23_D3 := levelStep_fast (nl := 0) (nx := []) (decH s23_P3 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_I3 (by decide +kernel)
def stop_T : Nat := 0x55ff5d007f2a5d00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,11,15),(3,0,8),(4,1,17),(5,16,48)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xc0c0c0c0c0c0c0c,7,[3,4,0,5],false),(0xaaaaaaaaaaaaaaaa,8,[4,1,5,2,3],false),(0x303000003030000,5,[0,3,5],false),(0xffffffff,7,[3,4,0,1,2],false),(0x3030000030300000,5,[0,3,5],false),(0xcccc0000cccc0000,6,[5,2,3,0],false),(0x3030303030303030,6,[4,3,5,0],false),(0xcccccccccccccccc,8,[4,5,2,3,0],false),(0x8888888888888888,6,[4,5,2,3],false),(0xf0f0f0f0f0f0f0f,8,[1,4,3,5,0],false),(0xaa00aa00aa00aa00,5,[1,4,2,5],false),(0xa0a0a0a00000000,4,[1,4,3],false),(0xc0c0c0c0c0c0c0c0,4,[4,5,3,0],false),(0xaaaaaaaa00000000,5,[1,4,2,3],false),(0xa0a0a0a0a0a0a0a0,4,[4,5,1,3],false),(0xf0f00000,3,[3,0,1],false),(0xc0c0c0c000000000,3,[4,3,0],false),(0xc0c00000c0c00000,3,[5,3,0],false),(0x8888000088880000,3,[3,2,5],true),(50529027,3,[4,3,0],false),(0xf0f0f0f0,4,[3,4,0,1],false),(0xa0a00000a0a00000,3,[3,1,5],true),(0xf0f0f0f,4,[3,4,0,1],false),(0x8888888800000000,4,[4,2,3],false),(0xcccc0000,3,[3,0,2],false),(0xcccccccc,4,[3,4,0,2],false),(0xa000a000a000a00,3,[1,4,5],false),(0xaa00aa00,3,[4,1,2],false),(0xa0a0a0a0a0a0a0a,5,[1,4,3,5],false),(0x808080808080808,4,[3,4,5],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,7,[3,4,0,5],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[4,1,5,2,3],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0x303000003030000,5,[0,3,5],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0xffffffff,7,[3,4,0,1,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0x3030000030300000,5,[0,3,5],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,6,[5,2,3,0],false) := mkSlice (w := 18) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0x3030303030303030,6,[4,3,5,0],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[4,5,2,3,0],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (0x8888888888888888,6,[4,5,2,3],false) := mkSlice (w := 3) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,8,[1,4,3,5,0],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,5,[1,4,2,5],false) := mkSlice (w := 9) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,4,3],false) := mkSlice (w := 33) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[4,5,3,0],false) := mkSlice (w := 6) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[1,4,2,3],false) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[4,5,1,3],false) := mkSlice (w := 5) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (0xf0f00000,3,[3,0,1],false) := mkSlice (w := 20) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0xc0c0c0c000000000,3,[4,3,0],false) := mkSlice (w := 38) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (0xc0c00000c0c00000,3,[5,3,0],false) := mkSlice (w := 22) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (0x8888000088880000,3,[3,2,5],true) := mkSlice (w := 19) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (50529027,3,[4,3,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (0xf0f0f0f0,4,[3,4,0,1],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0xa0a00000a0a00000,3,[3,1,5],true) := mkSlice (w := 21) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0xf0f0f0f,4,[3,4,0,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y23 : SliceProp true stop_R stop_T (0x8888888800000000,4,[4,2,3],false) := mkSlice (w := 35) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y24 : SliceProp true stop_R stop_T (0xcccc0000,3,[3,0,2],false) := mkSlice (w := 18) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y25 : SliceProp true stop_R stop_T (0xcccccccc,4,[3,4,0,2],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y26 : SliceProp true stop_R stop_T (0xa000a000a000a00,3,[1,4,5],false) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y27 : SliceProp true stop_R stop_T (0xaa00aa00,3,[4,1,2],false) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y28 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,5,[1,4,3,5],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y29 : SliceProp true stop_R stop_T (0x808080808080808,4,[3,4,5],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,stop_y23,stop_y24,stop_y25,stop_y26,stop_y27,stop_y28,stop_y29,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(27,[]),(11,[]),(24,[]),(23,[]),(10,[]),(13,[]),(21,[]),(2,[]),(5,[]),(19,[]),(26,[]),(3,[]),(4,[]),(6,[]),(20,[]),(10,[(2,1,3)]),(8,[]),(18,[]),(16,[]),(2,[(0,0,1)]),(22,[]),(2,[(2,0,1)]),(2,[(2,1,2)]),(0,[]),(2,[(1,1,2)]),(25,[]),(3,[(0,0,1)]),(3,[(0,1,2),(3,5,0)]),(29,[]),(1,[]),(14,[]),(2,[(2,0,2)]),(12,[]),(10,[(2,0,2)]),(9,[]),(8,[(0,0,3)]),(2,[(3,1,2),(3,3,0)]),(17,[]),(7,[]),(2,[(0,1,2)]),(3,[(0,1,2)]),(8,[(0,0,1)]),(4,[(0,0,1)]),(1,[(0,0,2)]),(1,[(0,0,4)]),(2,[(3,1,2)]),(4,[(2,0,1)]),(5,[(3,0,3)]),(28,[]),(3,[(0,3,4)]),(3,[(2,3,4)]),(1,[(0,0,2),(1,1,5)]),(5,[(3,0,3),(3,4,2)]),(4,[(0,1,2)]),(0,[(0,0,3)]),(1,[(0,2,4),(3,5,0)]),(4,[(2,0,2)]),(0,[(3,0,3),(2,2,4)]),(0,[(3,0,3)]),(3,[(2,2,4)]),(3,[(2,2,3)]),(2,[(2,0,2),(3,3,1)]),(1,[(2,0,2)]),(1,[(0,2,4)]),(4,[(2,1,2)]),(3,[(0,2,3)]),(5,[(3,0,3),(1,4,2)]),(3,[(0,2,4)]),(1,[(0,0,4),(0,0,2)]),(0,[(0,1,3)]),(5,[(3,0,2)]),(2,[(3,0,1)]),(4,[(3,1,2)]),(3,[(0,3,4),(3,5,2)]),(3,[(3,1,2)]),(3,[(0,1,2),(0,3,4)]),(5,[(3,2,3)]),(4,[(2,0,2),(3,3,1)]),(1,[(3,0,4)]),(0,[(2,0,3),(0,1,3)]),(1,[(0,0,2),(1,3,5)]),(5,[(0,2,3)]),(11,[(2,0,1)]),(2,[(2,0,2),(1,3,1)]),(3,[(0,1,2),(2,3,4)]),(5,[(1,0,2)]),(1,[(0,0,2),(2,1,5)]),(1,[(0,0,4),(2,0,2)]),(1,[(3,0,4),(0,2,4)]),(4,[(1,1,2)]),(6,[(3,1,2),(3,4,3)]),(1,[(0,0,2),(2,3,5)]),(2,[(2,0,1),(1,3,2)]),(1,[(1,0,3),(0,5,4)]),(15,[]),(10,[(0,0,2)]),(6,[(0,1,2)]),(1,[(0,0,2),(0,1,3),(1,5,6)]),(0,[(2,1,3)]),(0,[(0,1,3),(2,0,4)]),(1,[(3,0,4),(0,2,4),(3,6,0)]),(1,[(2,0,3),(3,5,1)]),(4,[(3,1,2),(3,3,0)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(0,[(0,0,2),(0,1,2),(0,1,3)]),(9,[(0,2,4)]),(9,[(3,2,4)]),(7,[(3,3,4),(0,5,0)]),(9,[(3,2,3),(3,5,4)]),(1,[(3,0,2)]),(3,[(0,2,3),(3,4,5)]),(5,[(0,0,2)]),(0,[(0,0,3),(3,4,1)]),(2,[(0,0,2)]),(4,[(2,0,2),(1,3,1)]),(2,[(3,0,1),(1,3,2)]),(2,[(1,0,1)]),(8,[(0,1,3)]),(0,[(0,0,1)]),(1,[(3,3,4)]),(4,[(0,0,2)]),(0,[(2,2,3),(1,4,0)]),(6,[(3,2,3),(1,4,1)]),(0,[(0,1,2),(0,1,3)]),(0,[(1,0,3)]),(0,[(0,1,3),(2,2,4)]),(0,[(0,1,2),(3,0,3),(2,4,5)]),(0,[(0,1,3),(2,0,4),(2,2,5)]),(3,[(0,2,3),(0,3,4),(3,6,2)]),(0,[(0,1,2),(0,3,4)]),(0,[(0,0,2)]),(0,[(0,0,2),(2,2,3)]),(4,[(3,1,2),(1,3,0)]),(0,[(3,0,2)]),(1,[(0,0,2),(3,5,1),(3,3,6)]),(1,[(3,0,4),(3,5,2)]),(12,[(0,0,1)]),(13,[(0,0,2)]),(7,[(2,1,3),(1,5,2),(0,4,6)]),(7,[(0,0,1),(1,2,5),(0,4,6)]),(7,[(0,0,1),(1,5,2),(1,3,5)]),(0,[(0,1,2)]),(0,[(3,0,1)]),(0,[(3,0,2),(0,1,3)]),(0,[(3,0,3),(3,4,2),(2,1,3)]),(0,[(3,0,3),(3,4,1)]),(0,[(3,0,2),(0,1,3),(1,4,5)]),(6,[(3,1,3),(1,4,2)]),(0,[(0,1,3),(1,0,4)]),(7,[(3,2,4),(0,0,1),(1,5,6)]),(0,[(2,1,3),(1,0,4),(0,2,5)]),(0,[(0,0,2),(3,0,2)]),(7,[(0,0,4),(0,0,1),(1,2,6)]),(1,[(1,0,3),(0,5,2)]),(2,[(0,1,2),(1,1,2)]),(0,[(0,0,3),(3,4,2)]),(0,[(0,0,3),(1,0,3)]),(0,[(0,0,3),(1,0,3),(3,4,5)]),(0,[(2,0,3)]),(0,[(2,0,3),(3,0,3)]),(6,[(2,0,2)]),(0,[(0,1,2),(0,0,4),(0,1,3)]),(0,[(0,1,2),(0,0,3),(3,5,1)]),(0,[(0,1,2),(3,0,1)]),(0,[(0,1,2),(3,0,3)]),(0,[(0,0,2),(0,1,3)]),(0,[(0,1,2),(0,1,3),(2,2,5)]),(0,[(0,1,2),(0,1,3),(1,0,5)]),(0,[(0,1,2),(0,1,3),(2,0,5)]),(0,[(0,1,2),(3,0,4),(0,1,3)]),(0,[(0,1,2),(3,0,4)]),(0,[(0,2,3)]),(6,[(3,1,2),(1,4,3)]),(0,[(0,1,2),(0,0,3)]),(2,[(2,0,1),(3,3,2)]),(0,[(0,1,2),(0,0,4)]),(2,[(3,1,2),(1,3,0)]),(6,[(0,0,1)]),(0,[(2,2,3),(3,4,0)]),(0,[(2,2,3),(3,4,1)]),(0,[(2,2,3)]),(0,[(2,2,3),(3,0,3)]),(8,[(3,2,3)]),(11,[(0,0,2)]),(2,[(1,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,10,11,12,14,17,19,21,24,25,26,27,28,29,30,40,42,43,44,46,48,49,50,51,52,53,54,55,56,58,60,62],[0,1,2,3,4,5,6,7,9,13,15,16,18,20,22,23,31,32,33,34,35,36,37,38,39,41,45,47,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,1024,2048,4096,16384,131072,524288,2097152,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x10000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,512,8192,32768,65536,262144,1048576,4194304,8388608,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x200000000000,0x800000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 186 186 0xffffffff 32 32 0x100000000 0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffffffff00000000,0xffff000000000000,0xaa00aa00aa00aa00,0xffff0000,0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xff000000ff000000,0xc0c0c0c0c0c0c0c,0xff00ff0000000000,0xaa00aa00aa00aa,0xaa00aa00aaaaaaaa],[0xaaaaaaaa,0xff00ff00000000,0xff00ff00,0x5500ff005500ff00,0xff000000ff0000,0xaa000000aa000000,0xff0000ffff0000,0xffffffffff00ff00,0xff00ff00ff00,0x8888888888888888,0xffffff00ff00ff00,0xaaaaaaaaaaaa,0x2a2a2a2a2a2a2a2a,0xff00ff000000ff00,0xaaaaaa00aaaaaa,0xcccc0000cccc],[0xa0a0a0a0a0a0a0a,0xffff0000ff000000,0xcccc0000cccc0000,0xff000000,0xaaaa0000,0x2222222222222222,0xff00ff005500ff00,0xa0a0a0a0a0a0a0a0,0xff00ff0055005500,0xffffffffff000000,0xff003300ff003300,0xaaaaaaaa00000000,0xcc00cc00cc00cc00,0xffff000000ff0000,0xff00ff00ffffff00,0xff000000ffff0000],[0xaa00aa00aaaaaa00,0xff550000ff550000,0xffff000055550000,0xff000000ff00,0xffaaff00ffaaff00,0xff0000aaff0000,0xaa00aaaaaaaaaa,0xffffff00000000,0xfffff0f0fffff0f0,0xf0f00000f0f0000,0xc0c0ccccc0c0cccc,0xff00ff00ffaaffaa,0xff00000000000000,0xaaaa2222aaaa2222,0xaa000000aa0000,0xffffff005500ff00],[0xff00f000ff00f000,0xffffc0c0c0c0c0c0,0xaaaa0000aaaa,0xaaaaaaaa0000aaaa,0xaa00aaaaaa00aaaa,0xf000f000f000f00,0xffffffffaaaa0000,0xcccccccccccc,0xff00ffff00ff00,0xffffffff5500ff00,0xaa000000aaaa0000,0xff00550055005500,0x2a2a22222a2a2222,0xffffff00ffffff00,0xff00ff00ffaaff00,0xaa00aa00aa00],[0xfffff0f0,0xffffffff0000cccc,0xf0f0f0f0f0f0,0xfffff0f0f0f0f0f0,0x22aa22aa22aa22aa,0xaa0000aaaa0000,0xffff222222222222,0xaa002200aa002200,0xcccccccc,0xaaaa000000000000,0x808080808080808,0xff000000ffaa0000,0xc0ffc0ffc0c0c0c0,0x5500dd005500dd00,0xffffffff000000,0xaaaaaa00aaaaaa00],[0xffffffff00aa00aa,0xffffffff0000aaaa,0xaaaaa0a0aaaaa0a0,0xff005500ff005500,0xaaaa00aaaaaa00aa,0xffff00aa00aa00aa,0xaaff00ff00000000,0x8800880088888888,0x2a2a2a2a2a2a,0xaa00aa00,0xffffffff0000ff00,0xaaaa00aaaaaa,0xff00000055000000,0xaa88aa00aa88aa,0xffffaa00aa00aa00,0xaaaaaa00aa00aa00],[0xaa00aa0000000000,0xff55ff5500000000,0xffffffff00ff0000,0xffffcccccccccccc,16711680,0xaa00aa000000aa00,0xaa00aaaaaa00aa,0xaaaa00aa00aa00aa,0xaaaaaaaa00aaaaaa,0xffccff0000cccc,0xff0000ff000000,0xffff00000000,0xfff0fff0fff0fff0,0xcc00cc00cc00cc,0x55ff000055ff0000,0xf0f0f000f0f0f00],[0xcccccc00cccccc00,0xccc0ccc0ccc0ccc0,0xaaaa0000aa000000,0xa0a0a0a0a0a,0xaaaa222222222222,0xffff0000ffff00,0xffff3333ff003300,0xaaccee00aaccee,0x2a002a002a2a2a2a,0xaaaaaaaa00aa00aa,0xff00ff00ff000000,0x8800880088008800,0xaaaaaaaaaa00aa00,0xaa00a000aa00a000,0xff00aa00ff00,0x222222222222],[0xff000000ffaaaaaa,0x55005f0055005f00,0xfffffffff0f0f0f0,0xffffffffffff0000,0xff00ffff00000000,0xffffffff0a0a0a0a,0x8080808080808080,0xc4c4c4c4c4c4c4c4,0xff00ff00f000f000,0xff00ff0033003300,0x5555ffff00000000,0xaa00aaffff00aa,0xff00ff00aa000000,0xaa000000,0xf000f000f0f0f00,0xffff0000aa000000],[0xfffff0f0f5f5f0f0,0xffffffff00aaaaaa,0xff55000055550000,0x888888888888,0xa000a000a0a0a0a,0xaa0aaa00aa0aaa,0xaa00aa00aa000000,0xaa00aa00aaaaaa,0xffffffffaa000000,0xff0000aaffaaaa,0x22ff22ff22222222,0x2a2a00002a2a0000,0xffffc0c0d5d5c0c0,0xfffff2f2f2f2f2f2,0xffff2a2a2a2a2a2a,0xff00000000ff0000],[0xd500dd00d500dd00,0xaa002200aaaa2222,0xf0f0f0f00000000,0xcccccccc00000000,0xfffff0f000000000,0xffffff00,0x55550000ffff0000,0x55005500ff00ff00,0xffff333300000000,0xffff00ff00000000,0xaa000000aa00,0xa0aaa0aaa0aaa0aa,0xffff0a0a0a0a0a0a,0xcccc8888cccc,0xff00330000000000,0xff003300],[0xa0a0a0a0a0a0,0xaaaaaaaaaaaaaa,0xa0ffa0ffa0a0a0a0,0xfffff0f0ff00f000,0xff55ff55ff550000,11184810,0xaa00aa0aaa0aaa,0x3300330033333300,0x55ff0000ffff0000,0xffccff00000000,0xff00f000fffff0f0,0xaa000000aaaaaaaa,0xffffff0000ff00,0x5500550055555500,0xcc00cc00cccccc00,0xff00ffaaffaaffaa],[0x5500ff00ff00ff00,0xffff00ffff000000,0xffffffffff003300,0xaa00aa88aa88aa,0xff55f050ff55f050,0xaa00aa00aa,0xaaaa808080808080,0xff00ffff000000,0xff00ff0000ffff00,0xffffff0000000000,0xff0aff0aff0aff0a,0xffffffffcc00cc00,0xaaa0aaa0aaa0aaa0,0xa0a0a0a0aaaaaaaa,0xaaaa0000aaaaaaaa,0xffffffff0f000f00],[0xffff555500000000,0xf0fff0fff0f0f0f0,0xf500f500f500f500,0xffff00aaffff00aa,0x22222222aaaaaaaa,0xaaaaaaaa22222222,0xffffffffaa00aa00,0xa000a000a000a00,0xaa22aa22aa22aa22,0xcc44cc44cc44cc44,11141290,0xaaaaaaaaaaaa0000,0xffffa0a0a0a0a0a0,0xf000f000f0f0f000,0xff00ff000000aa00,0xaaaa222200000000],[0xff00ff000000cc00,0xff00ff000a000a00,0xff00ff0000000f00,0xaaaaa0a0a0a0a0a0,0xff00ffcc0000cccc,0xffffff00ff00,0xaa00000000000000,0xff00550000000000,0xff005500,0xff00f00000000000,0xff00f000,0x22aa22aa00000000,0xff550000,0xff55555500000000,0x2a002a002a002a,0xffff0000ff550000],[0xffaaff00aaaa0000,0xaaaa000000aa0000,0xa000a000a0a0a0a0,0x2a002a002a002a00,0xcc00cc88cc88cc,0xff55000000000000,0x88008888888888,0xff55ff55f050f050,0xaaaaaaaaaa000000,0xdd55dd5500000000,0x55ffffff00000000,0xffaaff00000000,0xff0fff00000000,0xaa00aacceeccee,0xaa0000ffff0000,0xffffffffff550000],[0xaaffff00000000,0xaa00aa0022002200,0x222a222a222a222a,0xffffffffff005500,0xffffffffff00f000,0xaa002200aa0022,0xff00f0fffff0f0,0xffffccccddddcccc,0xaa00aa00a000a000,0x2200220022222222,0xaaaaaa00000000,0xaaaaaa00aaaa,0xaa00aaaaaaaa,0x8800880088888800,0xff00ffffaa000000,0x55aaff0055aaff00],[0xdd00dd00dd00,0x3f003f003f2a3f2a,0x3f003f003f3f3f00,0xffd5ffd500000000,0x800080008080808,0xd500ff00d500ff00,0x5500dd00dd00dd00,0xff003300ffaa3322,0xff2aff22ff2aff22,0x3f3f0000,0xaa00a000aaaaa0a0,0xfff0fff0,0xff00f000ff00f0,0xffff0000ff00,0xff00ffaaff00ffaa,0xffffffff00cc00cc],[0xff00ffffff00ff00,0xff0fff0fff00ff00,0x33003300ff00ff00,0xff00ff00ffccffcc,0xffaaffaaff00ff00,0xffccffccff00ff00,0xff000000ff00ff00,0xffff0000ffffaaaa,0xf5f5f5f500000000,0xff00ffccff00ffcc,0xf0faf0faf0faf0fa,0xff00ff00f000f0,0xf000f000ff00ff00,0xffff0000ffffff00,0xcc00cc00cccccccc,0xff00ff00ff0000],[0xaaaaaaaaa0a0a0a0,0xaaaa0000ffaaff00,0xaaaa0a0a0a0a0a0a,0xaaaaaa0000000000,0xffff0000ff00ff00,0xffffaaaa0000aaaa,0xaaaa00aa00000000,0xaaaa00aa,0xffff5555ff005500,0xffaa0000ff000000,0xaa000000ff00ff00,0xccccaaaaeeee,0xcc00cc00eeaaeeaa,0xcc00cc00cc88cc88,0xcc00ccaaeeaaee,0xaa00ff000000ff00],[0xff00aaaaffaa,0x55000000ff000000,0xaaaaa0a000000000,0xa000a00ff00ff00,0xaaaa888888888888,0xaff0aff0a0a0a0a,0x5555ffff5500ff00,0xf000f00afaaafaa,0xa0aaa0aaa0a0a0a0,0xff00ffffff0000,0xccccff00ffcc,0xffff888888888888,0xffffff0055555500,0xaaaaaa00,0xffffff00ffff5500,0xffff000000aa0000],[0xfffff0f055555050,0xaaff000000ff0000,0xfff0fff0f5f0f5f0,0xf0f0a0a0f0f0,0xff00ff00fffffff0,0xff00ff00ffff0000,0xaa00aa00ffffaa00,0xaa0000aaaa,0xa000a0a0a0a0a,0xaa00a000aa00a0,0xaaffff00aa00aa,0xaaaaff00ffaa,0xffff00aa00000000,0xdd00dd0055005500,0xffaaaaaaff000000,0xffffff0000ff0000],[0x5f005f0055005500,0x5500ff0055005500,0xffaa00aaffaa00aa,0xfff0fff055505550,0xaa00aa000000aa,0xff00ffaa0000aaaa,0xfffff0f000ff00f0,0xff00ff000000aa,0xff00ff000000cc,0xff0000ffffff00,0xaa00aaaa0000aaaa,0x22aa22aa22222222,0xffff000055ff0000,0xffff00aa,0xaaff00ffaaaa0000,0xffffffff0000aa00],[0xffff55ff00000000,0xaa000000aa00aa00,0xffaaff0000aaaa,0xf000f000f0a0f0a,0xaa000000aaaa,0xaaaaaa0000aaaa,0xaaaaaa00aa00aa,0xaa00ffffaa000000,0xffffffff00ffff00,0xffffff0000ffff00,0xff0a0a0a0a0a0a0a,0xa000a000a0a0a000,0xff55ffffaa000000,0xa000a000a0a0a00,0x5f005f005f5f5f00,0xf000f000f0a0f00],[0x80ff80ff80808080,0xf2fff2fff2f2f2f2,0xc4ffc4ffc4c4c4c4,0x80aa80aa80808080,0xc000c000c0c0c0c,0x8000800080808080,0xc4ccc4ccc4c4c4c4,0xaa0022aaaa2222,0xff0000ff00,0xff00ffcc5500ddcc,0xf000f0f000f00,0x5555ffffaaaa0000,0xffaaff005500ff00,0xffffff005555ff00,0xff00f000ffaaf0a0,0x55ffffff5500ff00],[0xffc0c0c0c0c0c0c0,0xffa0a0a0a0a0a0a0,0x5000f000f0f0f0f0,0xffffffff00ff00,16776960,0xff22222222222222,0xcc00cc00cc88cc00,0x2200220022222200,0x3f2a3f003f2a3f00,0xeaeac0c0c0c0c0c0,0xaa00aa00aaaaaaa0,0xff00f0aaffa0f0,0xdd00dd00dddddd00,0xaaaaaa00aaaa0000,0x4400cc00cccccccc,0x5500ff00ffffff00],[0xaaff0000,0xff00ff00ffff5500,0xff00000055550000,0xaa00aa00aaaaaa22,0xc0ffccffc0c0cccc,0xffff000055000000,0xcc00cccc00cc00,0xaa00a0aaaaa0a0,0xff00f0ff00f000,0xffff000022ff0000,0x2a002a002a2a2a00,0xaaaaaa000000aa00,0xaaff000022ff0000,0xffffdd00dd00dd00,0x2aff22ff00000000,0xffc0f3c0c0c0c0c0],[0xffaaffff005500,0xffccffff003300,0xff0fffff00f000,0x55ffffffaa000000,0xff0033ff003300,0xeaeae2e2c0c0c0c0,0xe2eae2eac0c0c0c0,0xaaffffff550000,0xffffffaa000000,0xff55555500aaaaaa,0x2aff22ff2a2a2222,0x2a0022002a2a2222,0xff00c000d5d5c0c0]]
def stop_P4 : List (List Nat) := []
def stop_D4 : List (List Nat) := decS stop_W 11 [0xc2097551196941d5,0x1dd951038e2351a8,0x56c209790d551934,0x176d73a556d127f9,0x7f1d5d3d0193d955,0x2d56c4097ec51a12,0x6c4209c]
set_option maxHeartbeats 0 in
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := levelStep_fast (nl := 0) (nx := []) (decH stop_P4 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 11 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[9,194,186,6,187,196,1,36,190,195,193,3,191,189,0,17],[175,95,192,19,15,61,105,83,24,129,10,28,13,27,31,188]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0x39d965119341d896,0x6219097f96e909a3,0xa990d6510693a6a6,0x66c04309ec662097,0x97a9ec66c642097,0x93966c042092a664,0x602339cb660262d0,0x960d6504330dd96,0x6a7d0423d9660219,0x1962d09610423f6e,0x9365101b19696602,0x127392a6d3d10491,0x93600d423a9d961a,0xb06b23396510edd1,0x3996510194c6969,0xd0d103f9646dd0d1,0x2a61a6219097646d,0x193d96a61a021909,0xa652d60219096e90,0x193fc6a61a121972,0x1019303d99610]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 16 [0x1900983096930982,18426178]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x3951d610219351d6,0x551069f3d6a61023,0xb06b219366c42097,0x986d651019386d69,0xd07e60436510196,0x2d651019e0d42d6d,0x121969a965101974,0x1909651269a93965,0x6602193cb66020d2,0xa339fc656d1023f9,0x8600d423a9cb6109,0x101b31d36423a9d9,0x2339610269f3d865,0x6020d2093961066d,0xb17e861add00a3a5,0x6602093960d61027,0x13b38dd56da423cb,0xdd966c04227e0965,0x542384dd96542341,0x392a652d60209396,1704457]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 19 [0x9d97396c92069b95,0x29495e977989792]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0xaf3d51a8c0230ed6,0x66c0230990d65100,0xe1df3d56021d2339,0x3d64b06b23396510,0x209739f96510197e,0x3d8d61a1023f1d66,0x60437e3b3d61a102,0x6273a61a62097396,0x35961a8c123761a1,0x1a8c0230961a8c12,0xe0d3a6160262d3a6,0x3a651027f1d65107,0x16273af9651cdd27,0x1c3cb68c52d10236,0x93651031d34c6504,0x1073a30d61066d21,0x1b73a6536d102765,0xba651033a03d6510,0xda4209c2d66427a9,0x6021d219366]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 20 [0x141171a7860a89f9,0x5592a9903934]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 32 [0x43b3d64b06b21936,0x1019303d79647e10,0x3a9d9651076d33a6,0xb6523a939d965219,0x426941d6509a339c,0x30d651426984d651,0x56d160276104357e,0x3913d650193cb6a6,0xd68a02339d961023,0x4209a9651476d730,0x965033ad96a6620d,0x142c92a6d3d0423d,0xeb61a4209c92a61a,0xda6b4236102f2dea,0x209765167e01b361,0xd610430a51d66da4,0x42377e61043ca51,0x387e6501934cd961,0xfc61042397e61042,0x6cda4230961041c3]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 12 [0x93594a193902993a,1284]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x4 : List (List Nat) := decS stop_W 32 [0x2092a61a642095a6,0x61a2942092a68a04,0x2193d9610219313d,0x3d9610423a7e68a0,0x60420922d6501b19,0x3b7e600d14269a96,0xd6510c7e34c61042,0x2092af1d616027f1,0x97636d102389660,0x510d7e3b0d68c602,0xc42097651273af96,0xf96104f2d0aeb656,0x6c1da4236642095a,0x7a51d61023ea51d6,0x9660273a26d61023,0x42092a6e9041c3d,0xa98610423e7e665d,0x8610423f7e614269,0x108e042361427ba9,0x51fdd4730d6]
set_option maxHeartbeats 0 in
theorem stop_I5x4 : LevelN true stop_T 5 stop_D5x4 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 10 [0x59a964a96a5a610]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x5 : List (List Nat) := decS stop_W 5 [0x46930d65104318e6,0x23651046928e6510,0x4919341d61f8d294,81]
set_option maxHeartbeats 0 in
theorem stop_I5x5 : LevelN true stop_T 5 stop_D5x5 := levelStep_fast (nl := 11) (nx := stop_X4) (decH stop_P5 2 [1168]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := ((stop_D5x0 ++ (stop_D5x1 ++ stop_D5x2)) ++ (stop_D5x3 ++ (stop_D5x4 ++ stop_D5x5)))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append stop_I5x0 (LevelN_append stop_I5x1 stop_I5x2)) (LevelN_append stop_I5x3 (LevelN_append stop_I5x4 stop_I5x5)))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 165 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[0,3,2,1,15,10,36,9,19,37,6,7,27,31,5,32],[13,21,8,45,14,18,41,17,24,16,20,61,28,52,4,33],[79,95,25,92,75,35,321,73,97,83,23,57,77,315,251,235],[71,84,300,39,105,12,66,226,279,198,242,116,22,100,303,167],[268,204,261,316,229,215,211,228,258,212,223,317,294,253,227,243],[213,216,281,187,233,76,274,238,257,249,82,314,333,188,341,196],[320,256,231,141,185,153,325,193,290,302,277,127,293,200,262,263],[264,287,338,208,186,318,295,56,203,202,217,207,350,288,201,265],[222,99,189,270,254,284,309,332,301,133,248,286,343,30,218,239],[190,195,214,230,282,255,330,298,48,219,123,289,328,323,349,305],[306,307,335,336,51,342,337,312,42,275,267,86,199,244,197,273],[46,91,236,280,237,266,278,232,135,209,246,247,240,276,339,206],[192,194,191,252,272,128,205,334,224,220,221,313,297,271,269,327],[259,250,322,292,299,345,331,210,340,70,64,326,140,319,296,308],[310,311,90,347,177,344,163,234,80,151,241,145,85,225,169,68],[147,245,168,139,130,283,260,138,129,183,170,285,150,137,117,329],[11,47,324,29,118,162,113,291,304,348,173,346,148]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0x7ad97502923ead97,0x10219c95a7502923,0x975a750423c9d975,0xa7604097ec651021,0x42360d8751021972,0x9875042309e3e710,0x42354d875423a9b,0x1d6975103b196961,0x10423e2d87510429,0xdb87510292f2dea7,0x61a1642097710427,0x1623739751073a6a,0x3d9710427d2d871a,0x2d1da93dd758b042,0x3ba760423a987104,0x102193c0d7602942,0x2dd75102310d3975,0x4092aa5d65104209,0x6a71a1042092a760,0x1934ce0d750423cb,0x51026910d397510]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 73 [0x7c7e1d0808539729,0xf1d3b92656560390,0x3a12d16d06d8402d,0x792590403909c8c8,0x908b322d7922dba3,0x19026d049d904904,0xd8198932d4b0ac9b,0x8bbc12722]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x3dcd7e9fb0423d97,0x50423d95a7e91042,0x4da3d66029423ac7,0x51047b4dd8716036,0x4278651042f2dc97,0x5971a162193779b0,0x42309d971a162193,0xd71da423098975bb,0x939d97510219310,0xd7512c3b19365023,0x1932a75102196910,0xd65041c3d961a102,0x19b0237604092a64,0x75101934c897536d,0xb193798d5101b193,0x75102197b6e95101,0x423b97510494330d,0x1a129423aa754a29,0x3f97f3e50423c3d7,0x8a29423f9718a042,0xdd971a129423f971,84157361]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 88 [0x900900959242d36d,0xccc52d0100900900,0xba57923972d762dd,0xb46d510b82d7d9d2,0xcc1fcbaec3720b10,0xb97b956dab7b900d,0xd9026d0d90d992d,0x10d19349690d90bb,0x25257b2d7966da2d,0x3902056d297]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x2313d6195d042387,0x9610423d913d7104,0x8a04a42378a0423d,0x194c7660423c9871,0xf98714237f987510,0x1021d23397142359,0x3fc7510292693975,0x7d10494237fb1042,0xa5dba6604235a87a,0x975101b193776043,0x2309c975101b1935,0xd1da423a97a0d60,0xd09655dd04230970,0x2092aa3d6604234,0x42371604262d0976,0x1b193e0d716021d,0x365101b19342d751,0x10423d975d3d1019,0x237504e02942370b,0x1da423cb714b06b4,0x650d4230965]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 80 [0x30d20d4029cb292,0x819818590d2dc2d4,0xd042d40d39979059,0x2d80490490142d36,0xe9d395976d1950d1,0x6d0e2d0e2d010990,0xa19db990190e2d08,0xf91f2df91f9ebebc,0x10db60d594041]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0x2386602092a77d6,0x101b19308d775d9b,0x36a75101b1938975,0x8d021937e9104919,0x7e910499a3397166,0x427ba6029423d98,0x960d7a2d60409766,0x768b042387160420,0x3a9d9751bb492193,0x751074d233975042,0x96a9975102bc3979,0x9a33989997101938,0x60d751427a9ba710,0x2339c8d71602193,0x237602193095c716,0x1da294237515dd04,0x93751da4209c2d75,0xb233979751021d21,0xd751029219697106,0x27b39861602193e2,0x27751423c978d710,14423556]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 85 [0xb490490f9d049049,0x3dca304903086d0b,0xa80d70df2df996d0,0xb0da0d90d090b091,0x90d90e90cb010102,0xd70a7942590990d,0xc9929fb5ab0d13d8,0xa6d4a39c0d8c0d80,0x629097223d90d579,0x6160ad61]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0xc96dd71602197797,0x61032d4238751423,0x2193f9751019341d,0xf97102197b86e910,0x20d42387e9102339,0xcb7160233960d710,0x74d2193750429a3,0xc8d7160273979751,0x6c16042371602193,0x937971a602193097,0x1934cccd7106b21,0x96986102193fc651,0x6160219362d71021,0x2693986102339fc,0x37dd7510690a3961,0x10197b0d6d0d1604,0x9f975102339c0d75,0x1fa483d366023093,0x23cb75029423cb75,0x9651031d36a61604,0x51069e1d3]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 120 [0x929cb2999059511a,0x631ab2d33d198196,0xcb299905926321ad,0x929996a143d21c29,0xd00ddc0392c192ce,0x19873d992963d353,0x680d1515d0d20d89,0x53dc6d0929262b6d,0x2ad6b0d131e0d30d,0xd3ad616161b6a616,0xb3280a5859a83d4a,0x2a02af0d5ad191c8,0x9796d66d090592a0,0x6162b60]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0x395a75102c9395a7,0x6dc6042097751027,0x27392a7510193e0d,0x3651420969a97510,0x33a896a751fa473d,0x39751019342d6510,0x19690a61668d023,0x3975114e02923751,0xbb49233975602097,0xe1d6160233af9751,0x51027b3965101969,0x7e0d7546dd0d1036,0xa162339597510193,0x9897512193a98971,0x14a423a975123a93,0x303d69b029423875,0x1a1023392a751019,0x4cd97514942341d7,0x514942384d750423,0x2d0a75100a3a5bd6,0x18b021977510294f,5]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 117 [0x5a78ca8198caeb19,0x93a09d6d4a04a039,0x50dca89caeb93d10,0x62940d7a29b97a89,0x3c6a8d9165b56161,0x565656a3d3ce6d09,0xd2f6d616166a6b3d,0xc16d50d197a27a07,0xd79910d71039bc3e,0xd01d8c1213dc3dd6,0x7d59d3d717d17d33,0x93890a898a8938a2,0x98a8938a37d38a38,933144]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0x236dd6519b021977,0xd751bb423d97514,0x35d423751bb423c,0xdd651da423c0d716,0x51041c3db7510238,0x23d9751da423b1d7,0x7104ad27b8651da4,0x4209776042097c9,0xd6517bd0427700d1,0xd104238751073a11,0x5a751bb42c95a7c1,0x209c92a7604209c9,0x7602309c990d7604,0x23a9ba716042a92a,0x866035d423097604,0xb06b42379b04347d,0x5d861027b24e8619,0x102397d8610248d5,0x1c779751da423c97,0x7604309c9ec75104,0x149423a98]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 75 [0x5095390590e9147d,0x633959390946d509,0x853a58580e901964,0xdda01908358583a5,0xfb039089f3d6ad57,0x23232464604911d4,0xb5989b939304d303,6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x1936a714a423a987,0x512c09a3397512c0,0x31d37512942354d7,0x610231d386510292,0x2699bd86510239dd,0x7b8610269b5d8610,0x651042c987d76042,0x427d2d7a0d602097,0x42376042095a6510,0xd1042d1d375134e0,0x975423a9b9ba700,0x219309f976c60423,0xcd6510219bc79760,0x27b44e8651033a9,0x9597103e7d55d861,0x73959f0d75109a73,0x971042d1d0977510,0x9a9ec752d160233,0xd7504230ccb76043,0x3e2d397510233906,0x160427b61602]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 104 [0x971b09767ddb6b59,0x6325252a92327099,0x8020232346b9464,0xd8919da59808019,0x1931d21d8976d89c,0x7d3944c392c192c1,0x7d1997de919287d7,0x9541de929e90c39a,0x3242434602952952,0xb7de1d97d02914d0,0x2020c7d0a79]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0x2097a97102354e86,0xa971642097f97604,0x42a93dd751da423,0x42365423a9d9651,0x875da42309cb76c1,0x339897971042097b,0xa61add0233a6109a,0x239dd8651019696,0x423875109a693961,0x150d2364e861da29,0xcad975029430ad97,0x1d16023397502943,0xd42366c0423096c,0xd971042096987165,0x2339cb750a1d423,0x1c37160fa2339751,0x193896a797510fa4,0x19375103b31d3610,0x20d233970b103c2,0x3d97501b423d9716,5274690]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 116 [0xc39590419cb19319,0x4cd7d6b394c03904,0x194e7de91982d24d,0x5095134d4204c459,0x3d7f7d209537d09,0xb72a932a93208d72,0xad4c94c90c95c272,0x8de98ad18d419aa7,0x951d420301013042,0x1d1929161d43d327,0x7571c3d44db7d3b6,0xd297a54dc9a97a95,0x71d61d1297a64]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0x3a3dba68a4b04236,0x4e61027b55d86602,0x1031d30a651030a7,0xb5d651084e316d65,0x510294e36510297d,0x42c95a7168b04277,0xa750423c9f7d7160,0x423c9f9716042c92,0x9f0d71604275a751,0x23c9ba7182d03395,0x2a7dc51042bc7604,0x9a990d7604209a9,0x9716da4230976023,0x23f3d61a6023093,0xa4e6510269f3d651,0x51031d3b4e651023,0x62d397510269bdd6,0x6514235af9716023,0xdbdd651069e1dc4e,0x102d4e69651069e1,0x518b0273975]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 118 [0x40c90c90c90c9130,0xa95a95a95b5a9542,0x526a2a95b5a95a95,0x95a9504d504d26a2,0xd38d19059039b39a,0x74da7d0293919087,0x95184d01d9c9ad4a,0xd2b52b50955b0950,0x575b6dea08d2b5b3,0xc95095c95c937aad,0xd584d6766a66a609,0x65656762b656b3]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0x97a96510724d3a6,0x3a6519b027397642,0x2d160219375103b7,0xd59758b04235cd75,0xfa21937510193e3,0x2193751023f1d616,0x751023d8d616020d,0x423e8d7510423e4e,0x710f8d4a4237104a,0x60233a75106b233a,0x97106b21939971a1,0x423b987106b23399,0x71042351daa74a29,0xfcf4e750423c3daa,0x510197596a710423,0x273a752d16042097,0x375160273a751029,0xd42097c1d160219,0xa750423cbab71602,0x90ad4d6510cdd233,0x510690a11d65106]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 124 [0x1985157858158585,0xe1de9fb19018d77d,0xd94d858585174d19,0x36991d52a81d9948,0x34969497c3496949,0x32a092a09a4d49ea,0x93737bad7373791d,0x6d52df9fceaa969a,0x4de0db4dd0d1f91c,0xc380a8990a81d42c,0x9aa99aa1d4d58187,0x6ea356958d7b04a1,0x616161b6a6565b5]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0x19097751026911d6,0x8660209790d65602,0x510193e3d610273a,0x33ad975105e04237,0x6a75102693a65102,0x9a36939751019369,0x616043b3dddd7510,0x3959875100a3aabd,0xa2d604309c971027,0x1b33a65102193cb7,0x5100cd193b0d7510,0x209770b103c23397,0x71621937f9760294,0x2095a716219359f9,0x602942092a760294,0x8c10236536d10236,0x5e7102339ebaa71a,0x23739f9710423fc1,0x95c7518b423f9716,0x1042325e66023093,0x50219309d97]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 128 [0x4d080851616166a6,0xa89ca89818183837,0xae4dab69598981dc,0x71ea93d15291515e,0xb72b93d709a2d10d,0x8697bdadcad27272,0x69fadead698f4d69,0x80bd869f4d869f4d,0x692991d32d379c0d,0xda3d1005d2912dca,0x94947d3ac04bda41,0xd62da1df90968d30,0x9a1dfc78df963d72,0xdf91af9a1df9a1df,0x1191bd8f0d105d88,9431]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 32 [0x3cb87102193ebaa7,0x65100a3a8961da42,0x19759875102e4d69,0x37751027c93a7102,0x58c102359758c102,0x23a9716233959f97,0x219306d700d1494,0xf1d751033a30d651,0xb02942387510232a,0xd75d0d10437dd74,0x423a9d9751042096,0x4237514269a9651,0x751423a9c0d756c1,0x233975142310da9,0x37510edd4237162c,0x6d160236512c041c,0x96a75142341d8975,0x42384d897e90423d,0x7751426910da9751,0x2c9a95a751b7d042,0x51427a95a7514]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 108 [0x95b38a360d45954d,0x938aa93a90aa98aa,0xe980a61656a938aa,0x5d7d59297c9a39a8,0x9293a2bd69293a69,0x491a293a06d693a6,0x909a83d9a1204969,0xbcec5a3998d5a6b3,0x29395a3901951d39,0xdb967d40d129b97a,0x3b1d15d1b15d6915,0xdea3b1d3bdb1da8d,0x8db2d25d3eab1de6,0x39f1d70db]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x13 : List (List Nat) := decS stop_W 32 [0x6023096602097396,0xd7042ac09b9878c,0x42bcba751fdd0433,0x2339760423cb6510,0x16bd60423754b029,0x4230975135e04237,0x7545e042309756c0,0x922d75104293d22d,0xa0420922d7510420,0x37510a1d4228d758,0x429a3d9751055e42,0x2375101b42697e90,0x7c42697d3d10494,0x603618a4b0423751,0x60219759746dd0d1,0x9c9716021972a71,0x142365ea97602193,0x233971423a989875,0x1029427b8718a049,0x21937514209778d7,0x56042095a75c1d10]
set_option maxHeartbeats 0 in
theorem stop_I6x13 : LevelN true stop_T 6 stop_D6x13 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 82 [0x19bb81c14d198bb8,0x29c1df0d9c8bb1d9,0xfa35dc1d294bd3fa,0x29c1d29c1d29faba,0x3ac8d5bd229ba63d,0xd43261d91d60d069,0x3da0d0dada1939d8,0xd2f6d245db8df2d0,0x9cc3d1d9a7a27ae8,0xd2d30d51d3989e98,0x5a99790a020]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x14 : List (List Nat) := decS stop_W 32 [0x292371074d42387,0x50292193d975175e,0x2193897e98c10236,0x7510364da3d614b0,0x4272a65185e02923,0x102d1d3a995e71a1,0x3b0d7604230993d7,0x429a3fc75104919,0xd423876bb4209761,0x7510fa1936a71021,0xd2bd7510fa9a339,0x18d423997510193b,0x5e7102942351d710,0x9423e8d71029423a,0xaa78a02942387102,0xb29423aa7106b423,0x2387102942698715,0x6b66d4237150d294,0x86150d21d4238710,0x104316d86104690a,0xa42097710469ca86,1309]
set_option maxHeartbeats 0 in
theorem stop_I6x14 : LevelN true stop_T 6 stop_D6x14 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 71 [0x9c9f93c9f972c972,0x91b4dd0df91ac9f,0xcc9b040090090090,0xe90190b0d1da038c,0x3d99799132d4a590,0x1604255d06bd4914,0x65d4a43242121246]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x15 : List (List Nat) := decS stop_W 32 [0x954d7510233960d7,0x1042306d87510233,0x970d65103b193db7,0xd61042351d610426,0x23c3db5e710423e8,0x3610423fc13d7504,0x469e1d861066d42,0xd4236104690dd861,0x751c5e02943710f8,0xc237a70b103c23ea,0x75102739db70b103,0x233975102772d3a,0x6162c0219375c1d1,0x42387d751fa3b193,0x6150d4d5e3860b10,0xd1d3c971047be5e8,0x865102197db71042,0x4237cd3bd710427b,0x5e6c1d102390d610,0x51bb4a423751023f,0x423a9b986]
set_option maxHeartbeats 0 in
theorem stop_I6x15 : LevelN true stop_T 6 stop_D6x15 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 85 [0x5d046b9626105999,0x5d54da5d95d85d7,0x464674e0dd0d0104,0x5d95d55d40134242,0xa90d10b091aaa71a,0x40b10b410b12a512,0xaa0aaf8d64614242,0xe9046b0e95e95aa0,3732]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x16 : List (List Nat) := decS stop_W 32 [0x23b9751006e23097,0x5042ac09b9751da4,0x3cb874a42309b987,0xd651fa4261d61042,0xd427b86104216e70,0xca861047b0a86150,0x1019724d7971047b,0x209765042097d975,0x75103b1977971a64,0x423097510219360d,0x71a042092a665d60,0x42326e75fb0423cb,0x37510219354d7510,0x2921937510491b19,0x75102193e2d754b0,0x294237f5d103c423,0xe914a2942370b14a,0x8d7b861047b4dd86,0xab76042ac0961045,0x4933a6a75fa423cb,0x510233af97510]
set_option maxHeartbeats 0 in
theorem stop_I6x16 : LevelN true stop_T 6 stop_D6x16 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 86 [0x4a059042594fa72,0x614140163b96264a,0xc190401543242461,0xda57d19979509cd,0x1d00d190f3db5d,0xc5d79c971d997959,0x4232323646246460,0xd4d3c693ce4d09]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x17 : List (List Nat) := decS stop_W 32 [0x43f96d0d1043996,0x9737d1023f96d0d1,0x420960d65642097a,0x9bc660420978760,0x710423eb45d76042,0x91934c71042bc879,0x6510193db6a75104,0x27395978c60230ed,0xec616027392a7160,0x209392a6c1d1043,0x932b7604262d0966,0x76021d42365101b1,0x9219375101b19379,0xb029423d9718a04,0x6b42361da423b987,0x3861047be7d864b0,0x23eaebaa710436e,0xe3d710237aebaa71,0xd10423c97510427,0x423871bb49423870,113482]
set_option maxHeartbeats 0 in
theorem stop_I6x17 : LevelN true stop_T 6 stop_D6x17 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 116 [0x9d07a07d07a010,0x19d09a09d83de8d,0xc0c0fb19d8db919d,0x5d080e9080412121,0xd3d19733d07bd39c,0x929091a09291a309,0x91a88d2909291a0,0xaa0aa0aa8c19a11a,0x91964d1c6c496c49,0x1d496c196c496c4,0xd90d84d53d09908b,0xb4d04c2d20d0db40,0xd95d212124242c4d,0x81da5d02]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x18 : List (List Nat) := decS stop_W 32 [0x96939760da423097,0x1042303d79751020,0xd42371041c389797,0x1934c6ad70b1032,0x89750292339d9751,0x42bc8ba714b02339,0x97610458d48d8610,0x78c1602377602190,0x235976cd1cbd0423,0xd1423a98978c160,0x2193760219092a60,0x9b0233989751032d,0x3d96a616023f1d61,0x93716023d8d65019,0x160273a651020d21,0x4209651021909697,0x510fa3b19376020d,0x39f971a102193f97,0x1020d420971a1023,0xa3a6510fa4246e75,0x2309c9397510490,6]
set_option maxHeartbeats 0 in
theorem stop_I6x18 : LevelN true stop_T 6 stop_D6x18 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 167 [0xbc6a1723a465d120,0xbd8bdc5d44dc3d8b,0x212021c4de0d7799,0xe98d980c94dd9821,0xa41ddc8d935d83d9,0x8d62d8d1d35d48d9,0xd495998d72d899af,0xa49d949a4d0cd929,0x1a69ba00d49d949b,0x9fa0923d190a790a,0x949fad1d09490930,0x1d7d3d209eafc490,0xa7fa7fa70de4d727,0x69378d739d739d7f,0xda8d3d980a2a692a,0xd52d8d98d98d5dd1,0x8d0b5dbaec5723a3,0xb5d03b03b64da4d3,0xb30190abdb91a510,0xbdab8a38aab3bbda,2204]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x19 : List (List Nat) := decS stop_W 32 [0xbc3a600d10294237,0xd7510424c6975102,0x193a9751043b3ddd,0x514923a939751492,0x339d97042309d987,0x75121937f97e9102,0x9359f97510427a8d,0x4d1d3a956e75121,0x67d7510493b33a71,0x1b1939975101b193,0xf975123739f97510,0x95d023397168b423,0x961da32d4238751,0x1049273a752d6042,0x9f9751233959f975,0x232af1d7642309c,0xb7a861027bea8616,0x797642097f961027,0x9a7397975101976a,0x97510231d3097510,0xa339d961604234d0,1289]
set_option maxHeartbeats 0 in
theorem stop_I6x19 : LevelN true stop_T 6 stop_D6x19 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 84 [0xb017ba2d25d18585,0xa0d30d6b82d24d37,0x791b71702cd4dd2d,0xac92ac90c95c791b,0x931d07014d94d202,0x329d493094931a4,0x1904313403431343,0x7991ba727f0d41d0,0xa0d27dbd72]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x20 : List (List Nat) := decS stop_W 32 [0x3dad754b4a294237,0x1bbda4237f5d1042,0x92a715b423a9875,0x1da32d4237e91042,0xa26d6106b423ba75,0xe9102193d9760233,0x322d715b29423ba7,0x6da4232a779d1042,0x697a8610269ea861,0x4237160427ba7102,0x516b423a971a168b,0xa989ba71042366e6,0x309616da42361423,0x5109a339db76da42,0x30d7510339dbdbd7,0x4941c37510476d3,0x236104230cfc7e91,0xb103c430a715bda4,0x42770b103c43ca70,0x51042a95a751b8d0,0x165d604237]
set_option maxHeartbeats 0 in
theorem stop_I6x20 : LevelN true stop_T 6 stop_D6x20 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 111 [0xd40403b2a4a2a49d,0x5c3912a3b14b1934,0x3092909309293090,0x9293d5d092909309,0x13b0c2d70d20d290,0x3431343033933b3,0x1340219239404134,0x13904a360d0e7d39,0xd7b2728d39139a6d,0x92debdc93a7b6959,0x5c4034134e5d1e5d,0x35a85d75d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x21 : List (List Nat) := decS stop_W 32 [0xa92a7512942a95a7,0x1650d42309751042,0x4230978a60423097,0x62942309f971a629,0xad423716042393d7,0xfa339bbd7acd10e,0x79710423cb76e751,0x57d42371018d423,0xbcd100bd423798d1,0x423f9716042322d7,0xb129423f97e9129,0x2351d70b10423f97,0xb50423c3d70b104,0x3d2d788d10423aa7,0x9718b04278716042,0x42c92a716423c9f,0xa26d719b04278751,0x42e0d42d7510273,0xc5d751042742d751,0x427c5d75104244d,0xe5d7510427d7d751,0x51042d5d]
set_option maxHeartbeats 0 in
theorem stop_I6x21 : LevelN true stop_T 6 stop_D6x21 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 30 [0xdac21dda4b1db390,0xa89d79d590469d31,0x83a858d583a8010d,0x50debd5d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x22 : List (List Nat) := decS stop_W 32 [0xda4237510427e5d7,0x7540dda423097160,0x10427b61042310d8,0x36186e0fa423781d,0x96e4237575decd10,0x5101b57d1937106b,0x4269680d1042a6e6,0xe91bad0423780d10,0x1c6965042391dd97,0x3651041c36975104,0x4230cd975104b6e,0xf9751042fbd5a7e9,0x423f2deb7164235a,0x6d610426910d8710,0x104275975104e1d1,0x5d751041c759780d,0xb427ba7104231cd4,0xc976042097ba751b,0x230901d71a642309,0x751032d233978a04,0xd2339719b0219389,331808]
set_option maxHeartbeats 0 in
theorem stop_I6x22 : LevelN true stop_T 6 stop_D6x22 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 93 [0x1646165939104040,0xd71771d3cfbd4090,0x45d1799d71717199,0x6b96b90cd6b9227d,0x97097b9a9d7b9769,0x2de3d31d92d0970,0x5ab9d1cd5a51d590,0xfb65d0203949db9d,0xb91b4b1f3d3921d4,0x91b68d73d10a790a,10981543]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x23 : List (List Nat) := decS stop_W 32 [0x6986d751042386d7,0x5104330d89751042,0x3b2d70b4b0294237,0x2d104269614a2942,0x313d718a0423d971,0x8a0423cad718a042,0xbaa710430aebaa71,0x10427c0d71043cae,0xc0d8771d1043ec65,0x7604a42309710423,0x4237104232cdfad,0x379b06b423618a9b,0xd02193718ac6e042,0x751023e2d3975195,0xd1bd71042308d67d,0x42338daa7104233c,0x99710423fcd6e710,0x275970d71042313d,0xc971042c95a87104,0x104275a871a16423,0x97f975042097f7d7,332832]
set_option maxHeartbeats 0 in
theorem stop_I6x23 : LevelN true stop_T 6 stop_D6x23 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 56 [0x7d725d5a210d75a2,0xd729a9d44dc92cdf,0xde3d75d046461655,0x11d011d3cd11d85,0xd73d0369d1912059,0x79dc7d7927969323,0x19b3959089d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x24 : List (List Nat) := decS stop_W 22 [0x4272a875104730d6,0x9d9751da4235c710,0x1da423896542309a,0x426965da42309b97,0x751fa2363d681d10,0x303d99710423fc6a,0xd7510423e6e71042,0x42691ed75104231e,0xa71041c389997510,0x4231dd75104228d5,0x4bd0423c7d785d10,0x23eb71a164235a71,0x18a04232a785d104,0x10d871a1294232a7,1065595]
set_option maxHeartbeats 0 in
theorem stop_I6x24 : LevelN true stop_T 6 stop_D6x24 := levelStep_fast (nl := 165) (nx := stop_X5) (decH stop_P6 46 [0x83af5d59dc8d8f5d,0x16415c414102f5d,0x913d80d45d04a04a,0xde5db92f1d5b9255,0xac9b4b121dc9dc9,216409]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := ((((stop_D6x0 ++ (stop_D6x1 ++ stop_D6x2)) ++ (stop_D6x3 ++ (stop_D6x4 ++ stop_D6x5))) ++ ((stop_D6x6 ++ (stop_D6x7 ++ stop_D6x8)) ++ (stop_D6x9 ++ (stop_D6x10 ++ stop_D6x11)))) ++ (((stop_D6x12 ++ (stop_D6x13 ++ stop_D6x14)) ++ (stop_D6x15 ++ (stop_D6x16 ++ stop_D6x17))) ++ ((stop_D6x18 ++ (stop_D6x19 ++ stop_D6x20)) ++ ((stop_D6x21 ++ stop_D6x22) ++ (stop_D6x23 ++ stop_D6x24)))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x0 (LevelN_append stop_I6x1 stop_I6x2)) (LevelN_append stop_I6x3 (LevelN_append stop_I6x4 stop_I6x5))) (LevelN_append (LevelN_append stop_I6x6 (LevelN_append stop_I6x7 stop_I6x8)) (LevelN_append stop_I6x9 (LevelN_append stop_I6x10 stop_I6x11)))) (LevelN_append (LevelN_append (LevelN_append stop_I6x12 (LevelN_append stop_I6x13 stop_I6x14)) (LevelN_append stop_I6x15 (LevelN_append stop_I6x16 stop_I6x17))) (LevelN_append (LevelN_append stop_I6x18 (LevelN_append stop_I6x19 stop_I6x20)) (LevelN_append (LevelN_append stop_I6x21 stop_I6x22) (LevelN_append stop_I6x23 stop_I6x24)))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 790 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[0,3,2,1,4,10,5,7,19,15,6,21,9,24,22,31],[8,12,14,39,13,33,45,17,11,26,40,35,16,41,47,53],[18,56,36,42,49,55,50,57,82,20,27,102,77,61,46,59],[71,52,90,37,64,83,72,68,60,70,67,51,23,85,34,65],[89,28,66,115,58,30,69,74,80,84,38,75,81,73,88,111],[112,32,92,87,101,656,76,91,44,209,655,290,840,289,832,935],[692,864,86,255,893,25,93,528,624,574,98,585,389,861,246,735],[316,433,434,742,550,243,800,933,99,189,486,872,346,881,188,445],[524,788,789,248,113,483,871,857,657,293,208,193,263,43,609,948],[29,606,726,158,912,118,913,949,186,187,377,190,201,225,94,856],[633,423,830,210,636,230,600,399,339,712,338,711,556,349,538,211],[926,622,474,254,489,608,302,882,425,719,925,487,485,973,347,666],[358,325,858,79,326,114,702,458,459,874,539,314,109,768,505,572],[468,451,583,613,647,369,277,691,682,734,916,772,602,778,722,482],[737,221,950,880,299,723,292,286,955,257,258,919,288,821,822,301],[322,298,792,736,884,886,889,879,700,123,936,117,951,318,320,407],[205,422,197,420,220,501,873,419,759,859,342,920,779,569,781,834],[453,309,332,495,356,785,546,555,218,261,300,426,844,443,507,359],[799,231,203,728,353,514,192,517,740,850,967,509,559,560,862,863],[643,270,587,763,463,256,739,238,336,547,644,250,750,629,251,878],[224,406,393,690,229,563,119,260,769,308,523,149,204,365,371,494],[669,96,906,626,793,429,801,618,596,441,312,484,685,591,273,748],[648,265,266,747,749,718,240,808,285,708,540,815,776,798,366,367],[421,412,974,313,953,350,809,466,570,638,329,522,226,227,234,328],[852,891,853,931,854,932,464,297,472,473,530,531,802,804,567,232],[411,513,470,490,825,499,455,335,733,409,649,126,590,958,845,765],[511,381,380,191,960,686,835,614,756,757,195,697,604,701,413,965],[199,646,291,710,820,348,824,212,777,745,714,378,244,628,305,680],[681,855,842,202,214,444,787,331,751,675,625,743,641,488,566,124],[321,814,784,541,557,558,428,565,578,340,806,303,508,334,294,847],[885,887,888,890,599,760,907,703,738,828,892,645,964,968,658,54],[838,839,780,915,851,962,462,758,922,709,877,343,607,803,97,164],[672,662,664,575,401,283,469,721,770,388,390,790,402,939,544,361],[233,545,767,219,262,732,631,394,395,491,437,492,400,568,868,553],[783,242,385,235,351,216,330,317,249,928,253,914,632,684,435,146],[500,362,901,396,551,408,267,397,917,816,580,930,827,215,938,274],[275,354,898,239,807,284,694,579,295,259,476,404,432,352,414,520],[521,333,562,241,860,493,341,456,752,376,865,937,439,869,943,870],[944,526,576,577,379,171,382,307,650,424,345,217,506,478,727,554],[586,447,323,921,372,373,972,206,693,398,280,593,467,970,281,589],[918,615,659,282,200,438,717,667,196,766,634,375,198,597,969,222],[475,271,720,942,813,391,213,236,786,392,941,811,841,810,228,368],[909,264,744,761,971,908,272,829,450,651,687,279,753,405,699,534],[823,344,415,621,670,417,418,276,731,883,683,364,512,542,549,729],[310,360,319,440,311,184,536,537,108,866,370,774,848,637,573,601],[696,324,296,934,754,952,956,665,959,762,764,619,945,771,846,900],[725,529,436,533,510,773,532,775,603,287,515,706,730,707,794,957],[715,961,876,247,678,410,826,630,676,677,910,705,620,355,795,668],[460,471,796,654,552,465,176,130,652,653,833,95,595,896,963,374],[902,903,639,610,904,746,671,818,819,383,165,924,663,954,927,223],[496,427,461,174,581,582,100,929,78,713,446,386,252,543,416,895],[178,679,278,384,617,327,448,831,940,836,315,106,452,237,561,304],[269,640,357,48,548,480,497,498,966,504,623,337,107,454,947,430],[477,180,194,812,571,516,481,627,132,791,837,695,616,923,166,817],[755,588,716,704,660,245,673,946,564,674,527,688,457,661,519,268],[698,612,724,689,403,431,975,144,136,207,805,642,867,594,782,741],[635,63,843,363,584,897,875,518,442,611,306,449,905,155,911,479],[894,592,899,605,849,387,502,503,797,161,535,525,598]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0x236510492923ea8,0x104929237a83ad16,0x23c9851021975975,0x1021937c98510494,0xc79810423772d885,0x4270c798510427c,0x2d88b6d104237751,0x104a42378104237c,0x423597104235c875,0x851042325d7b6d10,0x238fd75104a42359,0x38979b0423865104,0x4942327d85103b19,0xa85103c423c98510,0xc4235a8510494235,0x80b1602942385103,0x23bc87e916029423,0x2387160239fd6104,0x510427b8715b04ad,0xc9397c4d10494237,0x51042095a751023]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 285 [0x71c7fcf4d703030,0x303071c701900b7,0x53a5315d53a505d7,0x3963902df1de1d3a,0x982a25d03d83961b,0x99535d6abe582a8e,0x280808080806bd3a,0x90096f98bd127bd6,0x9029029092909290,0x1232323232902902,0xe145d31910119019,0xd5393a5390cbe3bb,0x39d939139d9dbe9b,0x993d939539d95395,0xd2aebe1b62a393b9,0x290603d13d8aa8ab,0xdcbd295b292a6bbd,0x23d210dbd0a60abb,0x9809009fbe20960,0x6be0d39939978098,0x6b76b7e0d76be0d7,0xd27230ce232376b7,0x3232323232892312,0x323232355d36d0f2,0x9956a56a56a5ebd2,0xa33d82a86a5996a5,0x2a82a899199c9192,0x19f0d29f0d298c98,0x5d75d29429f0d65d,8]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x92a700d10423097,0x1d105ad423751042,0xbb9881d104942378,0xfa29423851021932,0xd9719b0423897510,0x5102196965102193,0x9233985102193697,0x51029233980b5102,0x385104234c6ad8e9,0x1dafd7e9fb104942,0x366023ea86510426,0x760237a8637d1602,0x2097c985102193c9,0x785104204d775104,0x291d77510420901d,0x975104259d775104,0x25d5985100ad1935,0x4209c95a8510423,0xa97510423a9ba851,0x35d4230986042309,0x981042315dba7510,0x5104923093]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 338 [0x1ce11909fbd19119,0x9192c11910919119,0xce22d8a695a691a6,0xa1900cd43d691902,0x32323691a95d0691,0xd010539232323232,0xce02c041cd790150,0x92a5d13cd2cd4ce3,0xcea92a923a923a2a,0xcdb5d5cd2a94cd25,0xce56ce7d0fea2ba6,0x8cd7cd9bdeaba527,0x1acd5ea59cdba525,0xe5ea51525c5d15b9,0x5152ccd5eabcd18c,0xada2ecd1badcd151,0xcd9ce3917b95a127,0x9205bce0ddacef9f,0x731c737320202071,0xe6b896b89e0d891c,0x3896b899939989cc,0xd089189389389389,0xb30b5e982a82a53,0x32d41948582a82a8,0x8aa83a6022d41010,0x5ccaa8385806dce4,0x958080808aa838cc,0x4626295391529512,0x3d40fced5dece419,0xe5d3dd2dd1dd1a66,0xeb19e919eb197919,0x9019eb9d0f8d0f19,0xee90de5dd4dde5d1,0x41941941b2de191d,0x19091914de1913de,0xddf5d192139ad0f1,0xd8dd717dd6]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0xa6a6fb1042389798,0x751021935a751033,0x3c9d39651021932a,0x780d107ad4237510,0x3db6a880d1049423,0x75104941c3751042,0x430af9751041c399,0xf975104a430a7510,0x104a43ca751043ca,0x3ea87104923ea875,0x71049237a87104a2,0x8ad4237104a237a8,0xd875103b19377510,0x3b19359710423c2,0x3097602942309751,0x5104209697e96042,0x4239c75105ad4237,0x3975101934c6e960,0x49423b0d85102369,0x2375107ad4237510,0x69d10494]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 413 [0xe73abd0f75de5303,0x8c1ab78cab8cab6d,0x3d7bdd1add79dd3a,0x30b292a292a292a5,0x5292a2925d2a290b,0x6d1cddcd0f69ba29,0x69ddd1691697de50,0x3737369ba1691691,0x9123913913973737,0xdd02139123913913,0x998de39fdd23901e,0x9397a3999399decc,0xaa90ed39adea939a,0xa59fa59fa99fa59f,0x90590590591edfa7,0x1a91a95905905905,0x3c00ca9091a909a9,0xc00c00c00c0b90,0x141c12323232320c,0x91091091a91a91a9,0x6a346b36aa91a91a,0x30930936a36a36a3,0x959956a36a36a36a,0x1858569959959959,0x58516d82ed515398,0x523232323285826d,0x2952953915295129,0x3ed01deb190190eb,0x78977974ed36d85d,0xd0496ed5ed0642d0,0x301012c8ed0197e,0xe439993923942424,0x1a4aedccd1a9edbd,0x4904923232323bed,0x93a0490490490490,0xaededde1946dcdeb,0xced3ab93a1919ce3,0x9eed1ded79b93a79,0xa56d1eac9b9c9ea7,0x1c92c966d1b91c9e,0xa0fd12aedc9eafed,0x139139b911fd391d,0x6a59951391391239,435609]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0xd4237510423ccdb8,0x5104230cdb85109a,0x4a42375129423f97,0x1d814a2942387510,0x4a423751049423b,0x712d1049423712d1,0x6423b9750423d9ab,0x423710423db871a1,0x18a042399718a049,0x423aa718a042387,0xd61bfd042399718a,0xa10423f9716023aa,0x3d2d871a10423871,0x510427e9d7981042,0x2d8510423c945d8,0x427c9798510423c9,0x7871049423788510,0x8104a42378860423,0x2359871049423598,0x9885c1d104237604,0x104a4235]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 260 [0x7992323232303993,0x23d0590a599de199,0xd0cbd13dbb590c59,0x6d23232323590adb,0x73d26a266aa926a7,0x3232323fde791b06,0x20a20a6afde23232,0x92dd0f6aa926a26a,0x4904904904904900,0xfd261d31f9141490,0xa40a4fd3fd435d12,0x141ee0ee5fded0f0,0xa6d1496d86d14914,0x94911d0949149149,0x996d86d149a6d10,0x1900b89301303f90,0x89fc891cfc891cfc,0x90891c891c891c,0x952da3d93d83d0f9,0x9490949096f90920,0x1091496094909490,0xbd12fd261d3126fd,0x2ee68fd7fd05357,0x35d606fd0f460606,0x107bd6201031021d,0xd10d4ee3ee01030,0xd090d090db990d09,0x60f99fd0690]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0xd3097510423c9ba8,0xa860423ba61042d1,0x604236104230989b,0xb85104347d797cfd,0x339898510292339e,0x514b023397510292,0x233975106b23397,0xb8515b0233971a16,0xad04237510423b3d,0xac6504230cd9751b,0x88104278ba760423,0x309c971042325d59,0x51042d1d3a986042,0x3b985102193b9798,0x4b02942370b51042,0xd8510423b1ddfd85,0x4237510423b1def,0xd7e910423d9714b6,0x5b04237e910423ca,0xd8510423c9dad816,0x4230965104237c2,157]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 359 [0xa19b6d1a68fd4046,0xe191a190afd19e91,0xd31a30e9191ae95e,0x9190bfd21a31a121,0x8930389798933dd0,0x9fa0fa0fa0fa0fa0,0xfdcfd23779fa0fa6,0x91591249efd2a49d,0x159ffd1c6d599915,0xc966d2d96eed9159,0x2c9d926ee2d900e2,0x20e492da10e2c9d9,0x50eda40e30e20e49,0x920ed6d17ee4960e,0x3dda49da4993dda4,0x3c23c2b927a31499,0x2121212b9218ee21,0x923970e013913921,0x680e39edd63980e3,0x99a923980e29ee39,0x999adea999a999a9,0xe99a999b3da999a,0x91ec3ec13ec3ec39,0x945de6d109171d0,0xfce06221d31d1091,0xf019819879885deb,0xb6deb190198060e0,0xebeeb0ea0eaee32d,0x60fefeeeeedeece,0xb7b197b1e0fe9f6d,0x5693ac0e3531fe51,0x97ac6d07d00a00a6,0xf421971975a17d05,0x90590590590192e0,0xd5fd093e0ff90965,0xefcdf0ee0ed0e6c,0xe010f90101ee0ee9,0x2079207202c01e2f,0xf920720890890707,0xe11e8aa82aabd620,0x1a4728bd63fe1b21,18247]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0x23ab798162c04237,0x510fa4236a8512c4,0x1b1936e919b04237,0x7a7e916023ea7510,0x42724d798e916023,0x51042317d02d8510,0x2d851042717d798,0x42097a98510423ab,0x98510423b7798510,0x4278797510427ab7,0x90d7160294237810,0x292339598160237,0x5985160233959851,0x235990d716029423,0x700d510423a98160,0x23a93975102193a9,0x9651049423a98510,0x230990d6a0d60230,0x33975ffd10423760,0x95103b1937512c02,0xc985102923395a8e,0x16029423]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 338 [0x1070ac41e31e0f90,0x890ac0707ac0790,0x50d10ac61e51e0ac,0x171e018b04e0f8b6,0x2c0101014fe8b39,0x2a46d6fe6deb95fe,0x1e7991e81e8fe7fe,0xafe9fe79b9b1e2aa,0xee1ed1ec1ecfebfe,0x49049049049049f1,0x7c07c07c07c0490,0x6050d060602e0141,0x50d060606f0d460,0x104dd5ee1ce41906,0x91f90914064626d0,0x1010910945de6d10,0x808080836d27d08,0x9c94ee99198012e8,0x9294a291298c9919,0x29029029019122ec,0xd196290290f9dfe0,0xbe9463d32eefe0f6,0x93e93ae98e93ae97,0xe42ee95e97be9bae,0x97b1917b197b1952,0xe919da1911911981,0x642662e7dd19c97b,0xc190dee894ffee92,0xfc891a72efc891af,0xd7891a891a891a89,0xe0d2de0eee71a7e0,0x491a71a12ee0d71a,0x9c9cb31494491491,0x91eac91eac9eac9b,0xf1cbc982e1b9c,0x49549541e1c9cbc9,0xc92a33d149515bc5,0xc3deb019]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0x232a8160294235a8,0xe9104232a7160294,0x423715b02355d87,0x510294209785165d,0x2373985160420978,0x7516023739851029,0x9a9b9751bb29423,0x5102942095a85423,0x3d32b75100e04237,0x7160233979751047,0x193eb8510473d379,0x292193898510292,0x1937514b02193751,0x1a160219375106b2,0x3c9398515b021937,0x518a023ea7510292,0x3095c8518a0237a7,0x16042309ba816042,0x32b75104230910e8,0x10fa42387510483d,0x42387510483d3797,4314]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 348 [0x779703edc3deb0eb,0xd037d701dd3d0689,0x95d02c0192e47d4e,0x9320920920947d01,0xf2892200f100f0,0xd3f93e3d43132093,0x4822d4836d4194e3,0x2e48aa83a31da2e6,0x99988c57dc962d8b,0x77dc2e19919967dc,0x91d2ec984a887d4a,0x191b4194e90e929e,0x3ed497df0d4e92dd,0x3943943930a34313,0x17a7d12394394392,0x5a1dae2e41e15a17,0x1c95ada87d1da31,0x5a400f040b90395a,0xd2af2e39235a05a0,0x3392492a49500f8c,0x107d590b59159159,0x2600fd915915903e,0x9210d2d913e25c5d,0x2ba23e25d925d92d,0xba43e33e4c700f49,0xb7d3800f4963e53e,0x4c494c49900fba49,0x83dba49ba4983dba,0x5e0f53523a00f549,0x9192325252125b92,0x49149149c933d2ac,0x47c37c37c1491494,0xf202919eb837c37c,0x45a190190c00fb00,0x7d0c7d0c7d019019,0x3101406e0f1c7d0c,0xf040690d7d8b72d,0x9109169069069d0,0xd8b0972d383e173e,0xf00fe00fd7]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0xaaa8510293c430a8,0x9430a99851029430,0x510293c43ca85102,0xa9985102943caaa8,0xdead42385102943c,0xa1d423fad8510a1,0x98510a1d42399851,0x7d42385102339b97,0x1b42367d85101b5,0x2385101b42399851,0x4231bd85107c0bd4,0x5107c4239985107c,0x23f9851029423aa8,0xd029423aa8510294,0x3751029423998540,0x29219378d9d16042,0x5985160219378510,0x2193598510292193,0xc851423a95c75160,0x6042375102309395,0x9375602193097dc1,0xb12c04238512c021,0x16021937975f]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 275 [0x93ee7d597e0f592a,0xa3e60a90010f460d,0xc7890c8e0f06060,0xc3e3070d0b3ef7d,0x2d3e598959790606,0x6060210f104110f,0xe3e3797c93310fc9,0xf3e59b959799fec9,0xf9510f7abfe2410f,0xa7b9779f97ae1e39,0x10f7a99610f04e77,0xa302f97af97af97,0xf20a23d008d0a04,0x101030303810f9e,0x4e5879879e3d0103,0xb06d50b4a83a25d1,0x4a18dddd324e0b30,0x334e584a3910f28d,0xe0b291293ae92979,0x9129a10f0b10b53e,0x194b10f194144e52,0x29c10f2a8e9191b4,0x11a1a2e54e19c10f,0x191a10d10f191a19,0x320d34a374a7191a,0x74a7320d7320d18d,0x351538d520d320d5,0x15b95164e51ae0f5,0x59c5e10f159c574e,0xf9c9939cb99931e1,0xa84e31e369305be0,0x4a69ba6928d3693b,13673]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0x193c9851042320e7,0x2921935a8510292,0x380b510292193851,0x193b98e951029219,0x492339b98510492,0x7510423b0d2bd851,0x4235c851030a3989,0x65102339d97dc510,0x273959751026939,0x797510193724d751,0x10294238575d1023,0x8518a029423892d5,0x30a8971a18a60423,0x510237c939851019,0x4238514237ab998,0x359ab99871d5a9d1,0x51029423d6d85142,0x89797510fa423cb8,0x233989797102193,0xb9aa8510193b0d61,0x29423b9885029423,0x99810294238aa850,0x10294238]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 290 [0x9010b905c010b910,0xd2a5e92a82a1010b,0x7a52953d2a295853,0xa79497a0b7a94e49,0x79125952593927ab,0xf39169b969169159,0xfedc91d91d9bcf10,0x1c91d9bc1d91c9d9,0x2f5da90020fa4ed9,0xda92a923b3d2a923,0xe48db4e8dd2a9b3,0xfc9120fc4eea2dad,0xddad4eeadac92220,0x3ac9e4edac92c9ef,0x2d3a82dc95158dc9,0x815816d58b2da2d9,0x2e58320f5153985,0x6903030303030308,0xd0a20a10a0303030,0x51d9504952d09011,0x95d9420fbcd515d9,0x57dd9168d5d9515d,0xa50d0606040c919,0x6060790a67920a6,0xcd151510520f09ca,0xc91c978d15113e52,0xc91300ec91c93cd1,0x20f1f10f73a7188d,0xa7511fd716d3a76,0x98d200a89c2d0c2d,0x792797a4f3d7ac0d,18829]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0x9aa81b4d0423b988,0x142097a97160423f,0xa9771d5102942385,0xfa429a385149423,0x95a75104230e3751,0x51023392a7510233,0x94238510494234c8,0x293c4238885d5102,0x43ca8660430a8610,0x7ba7510427598860,0x851042749d751042,0x423998518b049423,0x18b04233bd8518b0,0x23a97518b0423885,0x5142309a98981604,0x41c32b751da4236,0xab7510440e379751,0x1042350e751fa423,0xd44d851041c37975,0xd04235a851042391,0x4b042386514b]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 297 [0x19419400952d2060,0xd01015ddf4ee91dd,0x1befe50d41b61b63,0xf720f1b7dd42e50d,0x5e8b4b8b4b05e820,0x906906901920f4b1,0x3d29690690690b96,0x2999199292a292a3,0x9292a2957d2a292a,0x67d169da25e6929c,0xe169169169a20fc9,0x939169da169169c2,0x71ded39b20f4edd1,0x270430d20f3c20f,0x171041d598959792,0x3fb7937930789717,0x91309303434306fb,0xa0aa0aa021d331d0,0x20f296060aa0aa0a,0x6f96f9f20f60606e,0xf198197b1904df9,0xf192c192cde0fce,0x191b7b197be97b03,0x1b3bde35e414d190,0x130f8bee0f3133dd,0xa99fa99fa55e45e3,0xa99fa99fa99fa99f,0x690fa99fa99fa99f,0x4b50d4b690690690,0xd520f4b50d4b14b1,0x906906906904b450,0xa330f230ffa8afa6,0x5efa8afa8a6bdfa8,0x6aa30d19aa8298a6,0x31295b292a430f0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0xd237a75104a23ea7,0x75104a237a75108a,0xc42779751042697a,0x238510423c2d7512,0x21935985182d8b04,0x1d510423ab8518b0,0xc0d85150d4230977,0x42309d9851042309,0x9751042393d7510,0x604309ec658a0423,0x2699c758a04239c7,0xb751042360e75104,0xfa423b3718a04232,0x79751fa42343d751,0x42370e751042f9d,0x8ba818a042379751,0x423b1d9981029423,0x98510423dbab8510,0x3d9b988510423d9b,0x510423dbc0d81042,0x322d7510423d9aa8,331842]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 305 [0x9091a909a91a91a9,0xa36a656a56a56a5a,0x6a0936a096a36a36,0x9599599599599535,0x103995995995359,0x6396232323232321,0xa5292a15d75e2939,0x9c414319c0606292,0x5e062530f1b00f41,0xf95e72ca1a630f8,0x41431a8dd2d1a272,0x30f41730f449181d,0xa791d7189142d418,0xd71a91d1de0cee71,0x4941491a71aa5e91,0x9242421494491491,0x42424ecb5e2420b9,0xa123232323232ec2,0x4b14b40a10a10a10,0x4b414b1c5e4b14b1,0x10404b04b04b04b0,0x5a0b95a010101010,0x5a05a05a0b905c0,0x45fe12cfe0f1415a,0xf930f72db8d7a41,0x3001dd5e51dc8de0,0x92090a50d06020,0xd8d01020241d6009,0xf0f1431a8d0a30a2,0x1d3d41e5e41790]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0x3d2d7160232a77d7,0x102923eaaa851042,0xaa85102923ea9985,0x237a99851029237a,0x510423c999851029,0x2360d7510423c988,0x182d042359885104,0x3a9b9751bb423c97,0xd8042309b9875142,0x2380e851029423e6,0x10fa423cc8510294,0x54d7510fa4230c85,0x2932d4238510423,0xbd71029423879851,0x49483d37510233a5,0x51042391d90e8510,0x9aa851042391d898,0x5104235a8510423c,0x885104235a99885d,0x4235aaa85104235a,0x751042304dab8510,0x23e2d7160232aa3d,20740]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 289 [0xfc0696b0696b069,0x6903690a7d69069,0xca3155d690a30f69,0xf416fd098bd1055d,0x6060f5e60a90b30,0x6060606006e606a,0x90a1df96f96f9606,0x79060b905c0790b,0x624d67d06d22d079,0x905b10f1f0fe9ece,0x6ee9191b4194194e,0xe36e09009d2d26e1,0x726e091909709646,0x530a10a020640606,0xb3b4b3b330f145b9,0xc0790b903c30f3b4,0x30f079079060b905,0x9779f30f56ee30fd,0x40f8b41cd56e678,0xf54c8d72d140f640,0xab5b9ab53cab52f0,0x240fab5ab3f0f353,0x97a3a90a90a90ab5,0xf66ecc992cc3b97,0x2399440f53b97934,0x40f0a607fd404699,0x34d262603034015,0x8a1c08a1c08a0606,0xa0640f8a08a0e0d0,0x8a0840f8a0740f8,0xf067905cb90b979,0x76ea40f94]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0x43ca7518a0430a7,0xc4d1049237a7518a,0x72dc9871d5104277,0x6510427db7510423,0x18b0219376042097,0x23771d518b042385,0xc60423097516bd04,0x4d097517bd04237d,0x423098bd8510423,0xa65104230910d851,0x19b0219376042092,0x423751033a11d65,0x37514a294237518a,0x49473d3751a12942,0xe75195d04237510,0x942302d8510237aa,0x98168b042375102,0x23a999851bb49423,0xa8510423a9885104,0xd60423651029423b,0x510423cb79881]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 388 [0x44c3149149449149,0x6a356a56a514c14c,0x639101010106a56b,0x2d01021e83961b39,0xa7932d35df8de8de,0x4a0aa0804a0aa0a,0xaa8aa4aaa09db40f,0x4d5dd4dd86e032d8,0x39d29daa21d19d4,0x80a5eaa96e4a04a,0xa6e012e872eaa0aa,0x292a2915d2a29b6e,0x101290b30b5292a,0x54d3f9354d431343,0x11a1191ac6e19119,0xf191a03de191a19,0x619019019619e9c4,0xe417941479119019,0x5e42420e6e8ed1d6,0xf4ad40f8a1a8a1a3,0x40f8aa30f698ae40,0xa4a8a4af40f09d08,0x1a0de0aee698a698,0xa4a07ef6e8a1a44d,0x7e1a8a08a691a4a8,0xf0f4f0f6927e1691,0x2cd1d30f549d6915,0x78c78c3c8c169169,0x149737050f38c78c,0x6aa926a149149449,0x4944959dc2d26a26,0x23943944937e0a24,0xd02250f150f02394,0x5cb90b90b90b910,0x5bb5bb52fd0ca05c,0x606bb35bb5bb5bb,0x29d0d2969deb2906,0x29450f350feb295b,0xb85e02904d0654d0,0x60601b06060550f1,0xe16e26e96650f4e9,0x657e404614d47e05,0x9303897989301d1a,0x606206068]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0x99985102942345d8,0x9423f2d85102339b,0x5102942304d85102,0xaa5d751029423ac8,0x816043b0e6160432,0x43ca85104929430a,0xd1603ca65104929,0x209787160423c97a,0x98504209723d7104,0x437ec7510294277,0x9ec71604231ad716,0x423c915d8160435,0x23b981bb04238751,0x5042309b98dc5104,0x9751049a1d4238dc,0x91b42385109a3398,0x7510497c42385104,0x4a2942381604235a,0xd71029423ac88510,0x93c23ea816042334,0x510293c237a85102,0x5fb10427598]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 320 [0xf640c9279d657e0,0x60750f7fdb30f01,0x94a06989d2676206,0x96906904a069fb06,0xd40f690850f6908,0x6cdc4a6c4a6c4a69,0x701010796c796cdc,0xbdcf7d8903030e7d,0xb89fb89fbfcdc89f,0x6e3d0198ebc3d89f,0xd8aa830d837deb80,0x862d628a1d0a9d99,0x909190981909844d,0x908044d060098091,0x808080808060480e,0x1054d79031080a5e,0x950f029029029010,0xf09020f290290f9,0xe9197091902196a5,0x9891971979e9197,0x1906f0fe90a4e19,0xd3e7926262197f0f,0xd23a12b9392bc392,0xc39212b9279d4e0f,0x779c1eb9d88d239b,0x6997b9f3e7262672,0x29ebc3d04e799699,0x927deb290d3d60eb,0x50f295b29d0d85d2,0x620a22934d0c50fb,0x26c9dc2d2890a892,0x6e0781d03162689d,0x92a598f0f1018edd,0x2abb9f0f067ef4d5,0x7e5af0f077e05dbb,412936]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x2377dc510420978,0x168b0423598a0d16,0x235975109a339597,0x14b0423098a0d160,0x3098160423099985,0x1604230985106b42,0x98816042309f981a,0x1b4232b815b04230,0x885107c4232b8510,0xd42379810294232b,0x510fa423b3851021,0x237985101b423798,0x91049219375107c4,0x7d8fb1042389998e,0x9423d97510294238,0x8851029423db8502,0x2942388104929423,0xd754b0423ab7104a,0xb0423897160423b2,0x3d614b0423b2d714,0x51089d3ca616043b,0x5102397d6]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 307 [0xaa0aa074dc6e119,0x9daa0aa0aa072eaa,0x9293a293a82d2906,0x182d3a293a293913,0xb05b05b05b05b029,0x1010103059e6e35,0xd1a79451d297e459,0x7ea7e19081d09099,0xd0905ed19d50f49b,0x619d9d0190649042,0x6ed59c7ea9d0190,0x319b1de50f090209,0xb97909193797f50f,0x997b939a1e639639,0x6060626262996996,0x679b94b91d7e010,0x60606b9706b1e06,0xe7e56cdbae9d1515,0x7797060f030dd3fd,0xa40a160fabd04689,0xdf7de7d41d0a2420,0x8db5dbbd03d05df4,0x606090af7e299394,0xd26241d726262060,0x59073d241d792676,0x9049059010590590,0xf08e04904904904,0x101ffd03e360f26,0x897301396d86d0f9,0xb0897fbbf0f0c1d7,0x97fb7fb7fb791d7f,0xcf0f489489489bc8,0x4bc41cbcccd954bc,4591388]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0x23c0e651023eaf97,0x597510237af97510,0x1604237c98160427,0x4237f971604272a7,0x9751033959f0d751,0x42301d75142359f,0x9397510da4237dc1,0x510423d0e7560230,0x3cc7510423e6dab8,0x51032d423751fa42,0x3e0e7510fa423ab8,0x37510231d3651042,0xb10426975a7d1042,0xbd65fb104236985f,0x10269b5d65102699,0x2a64d751023f0e65,0x7604232aba716043,0x9430a8751020d423,0xa87104a430a87104,0x4a43ca87104943c,1]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 423 [0x9059059059059059,0xbb0bb36b348c5905,0xbb0bb0bb0bb0bb0,0x1909a2df1d69d0f9,0x21d31d0f932d027d,0x4f9d38e28e18e37d,0xadd2e34eb2e13d0,0xe329392d29329329,0x29392d29329da48,0x191a1ad22e44e58e,0x19014de191a191a1,0xe093ca8b0313191a,0xe45e3093560f8b57,0xd100d1768e17183,0x7168e17100d77d10,0x941911900d100dc9,0x4206019141911911,0xb33b33b33b33b33b,0x10d2ad49d03b433,0x5cb90b90b90b910d,0x72d08b0ca0ca05c0,0xa58a54660f790606,0x8a58a58a58a510d8,0x20fbcacddf0f58a5,0xef0fbcba52760f54,0xfdbebcbabc80d25,0x9960fba525500f86,0x497a497a37a497a4,0x99a29a7a497abce5,0xa5a60f999a5ff0f9,0x29ab60f999af9999,0xf999a29a566e993,0xc4ea4ea4ea3f9534,0x1fc4e9bea4c60f1,0xbea9b46b59b59b40,0x9489d60f6b46bea9,0x5a89489489cc358,0x7d091d05a6c05a6c,0x5a015a0640fab0a,0xc010ec15a0e40f5a,0x740f3030850f102,0x10da20f7de2ce01,0x903b03b0b903b10d,0xa0ca3b03b05c04bb,0x146c178e03b0ca0c,0x91091091a91a91a9,0x170d14fb1a91a91a,0x232323270d3]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 32 [0x43597a2d1604377,0xe95101936a7a2d16,0xd96a7e95109a3397,0x104942370d750423,0x3997109ad42370d7,0x49423c6d7510473d,0x60436104a4238710,0x76a7510273a6d0d1,0x5109a37397510193,0x96a7518b02339598,0x233aabd75101935,0x33a751029233a751,0xb9710233a8651602,0x219399750292193,0x93871602193f9716,0x292339b9715b021,0x39f9716023399975,0x715b023398716023,0x3b9f97510483d399,0x9715b423b9871642,0x10423fc9]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 455 [0x96e30d030d089070,0x789030d030d030d0,0xd0d0d0d0d0d0d0d0,0xd49e60f1d1e49149,0x13ad4914914921e9,0x92f3e6ac20f21492,0xf0e25cd6a3926a2f,0x590232323232323,0x3203202059059059,0xdcfbdc91ddc23232,0xc1d79f60ffb0101f,0xa353579fb79201f0,0x358070f3535050f3,0xf585abe3a7320f3a,0x14e9dd2ed3a53170,0xe398e24e5388e585,0x8ced3a46d270f8a8,0x913983a83ae1d81e,0x3a8e1d3a9dd83a83,0x83a83a82d83a84ad,0xad3a882d3a839139,0xf370f29c958d815,0x293ae1d91e293a47,0xe1d3a2939139293a,0xcab5b9ab5301f529,0xab5ab5ab5ab5ab53,0x80d2a7ab5570fab5,0x572a714e2a7580d5,0xdd40d375740d340d,0xf540d71724e373c,0x373737340d340d67,0x57797575717a8e37,0xa59159ba1ba15917,0x9770f6ad1559159b,0xc870f5983dba0c5,0xc59ba59d8ec8eb8e,0x2359ba5983dba590,0xd9401f2323970f23,0x97c97c9232792d92,0x915949199159779c,0xad591c959159a7d5,0xd5993dda59a70f17,0x9ef8ee8ef2d59f2,0xda5993dda59f2d59,0xd212d2727a312159,0x21212721b70f2112,0x7a07a07a07a07a0,0x9259059059059059,0x2d9209209d90920,0x13501f0303030303]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x17 : List (List Nat) := decS stop_W 32 [0x23f9871042301e87,0xd7a2d16037a6104,0x42325d875103739f,0x93b985103b33a610,0x2339b9892d51021,0x751042311e792d51,0x1d89751030ad4d89,0x9160430a751030a1,0x11d89721e160436e,0x7e916043ca751023,0x93095c8518b02339,0x10fa423bbd851021,0x3a897519b0233975,0x510193896a751023,0xa3d9729d10494237,0x370b160423750429,0xcbd04238e914b042,0x81042309c988518b,0x1d885042309c923d,0x492339710423090,0x6510423dbdbd8e91,31081016]
set_option maxHeartbeats 0 in
theorem stop_I7x17 : LevelN true stop_T 7 stop_D7x17 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 397 [0x2590659232323232,0x5925976e624d020,0xad0adbb590c59659,0x4a896b894a895901,0x3838896b894a896b,0x283892d38392d838,0x1f7232323232323,0x9e72ed3a7c70f756,0xc90b5597a75c70f1,0x10b90107a039102,0xd953ad95d9701f51,0x8d5d935d9d70f535,0xcd960dd935d95d96,0x9e70f160d1d91d98,0x160d1d9bc1d960dd,0x49049049049049d9,0xa76c4a76c74a7490,0xd1d98cd960d76c74,0xd960dd91d956d160,0x4cd9160d1d91d91,0xa294c04c0304c04c,0x2a292a2958d2a292,0x29e982999399c929,0xf129ee929f70f2a,0xe169801f6914b008,0xd1e30fc92ad16939,0x51acd5351691693c,0x515600f7571518ce,0x40d15bdd1568d151,0x1e39eed279180f21,0xf397cddcd23a12f,0xd78dbdd392123c86,0x139a93913913928a,0xa3926a26a23a2139,0x49149e0e2b4e6a26,0xa490a4908d0a490a,0x86d0f90301304910,0x58e2a295b292a96d,0x90929eb0280f75e6,0x5a3023229eb901f1,0xeda13adda131389,0x91c1d14fdda49e1d,0x1f355e73e1380f3,0xb01f8ba]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x18 : List (List Nat) := decS stop_W 32 [0x9a77981042353d87,0x8710219378751042,0x58c1023610219359,0x9898710233989997,0x8810237398710233,0x6043096104230989,0x7510232b39b98a2d,0x9389871021938999,0x38975100a3a51021,0x4276a7985102e4d,0x3098102339598751,0x193b999851049219,0x7510429a3db85102,0x29423876029423b9,0xc9a9765b04238760,0x85160423c9851423,0x97998514237c9a9,0x8510420978851042,0x7c423785101b4237,0x78510f4d42378510,0x51014d423]
set_option maxHeartbeats 0 in
theorem stop_I7x18 : LevelN true stop_T 7 stop_D7x18 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 343 [0x98098090096f909,0x818102d815ad2098,0xd29181802d1a8e81,0x902d129129129102,0xa10f3910fdc72912,0x73cdd80d3c01f0b7,0xfba0b80d0b7ba7dc,0xfd1c9149ec917480,0x2d212b9d1310ec9f,0x121272e4e1212721,0xb2d181b2d8181213,0x79bedb1d19202098,0x897792c47e097197,0xe2c791a2ce90bee7,0x791a8908972c1a96,0x17793232791a791a,0x5123e503e151e7e5,0xf329cd3232328ad1,0xd923232d92792960,0x3a737240f3570f72,0x580f515768d39ad7,0xd95d951d95d9d01f,0x3910d915d95d9515,0x91291b2d2914ad01,0xea5de939129b2d12,0x5591220d4cd42e59,0xd070707069e39239,0x9779720200a89d01,0xa70a70a734d0a1d8,0x323230a090a611d0,0x289232128923ebd2,0x9191b4d5d1941923,0x48aa2a43d406060e,0x620620680fa1d13d,0x9e5881e79e3a862d,0xa9e99e18]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x19 : List (List Nat) := decS stop_W 32 [0x235985101b423598,0xebd04235985107c4,0x98510f4d42359851,0x42359851b7d04235,0x51bb04238851014d,0x3a98975104209bc7,0x75133dfa42375142,0x423c7d851074d423,0x8531e10423751029,0x342d85101b423e0d,0x7c42344d85101b42,0x85107c423c5d8510,0x35a8510f4d423d7d,0x29423fbd8516042,0x1e7510294232a851,0x363d9975104261d4,0x5106b42310d85102,0x423d5d8604a42387,0x14d423e5d851014d,0x79816042353d7510,0x68b042385fb10427,0x23718b0423598851,0x71d1604]
set_option maxHeartbeats 0 in
theorem stop_I7x19 : LevelN true stop_T 7 stop_D7x19 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 206 [0xe96780f0b9e91e19,0x96e9209c9e897272,0x884da4e41948480e,0xe9ede01f48aad084,0x2e41b61b32e41b97,0xf3b03b47e1b62e5,0x80f880f03b03b0d0,0x79040b905c790b99,0x1905a05a140f09c0,0xd6febad2a1905a05,0xcadcadd1dcc7feba,0x4295b2a75d06060b,0x7797d9e60634dcbd,0x75a06043d7060689,0xa05a05ae9e040190,0x7a07a07a07a07a5,0x1ab1d451d297e47a,0xaddad62323232323,0xa30328080808080d,0x4d0606058e4295b2,0xa80f01300919ead0,50529027]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x20 : List (List Nat) := decS stop_W 32 [0x4347d751042ac097,0x429a389798519b0,0xc7975104239d7971,0x49292193851042b,0x751040cd23b0d851,0x423b987029423b98,0xcd815b043e7d8760,0x237f7d8510423c91,0x8510294275a85104,0x32b398510da42309,0x10232b63d7510292,0x798551e10fa42385,0x9429a3810423896a,0x102942c95a8e9104,0xaeb81604232aba85,0x4b0430a751029430,0x30a75106b430a751,0x2943caeb81a1604,0x3ca7514b043ca751,0x1a16043ca75106b4,0x42375102353d397,0x51ebd042375161e]
set_option maxHeartbeats 0 in
theorem stop_I7x20 : LevelN true stop_T 7 stop_D7x20 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 303 [0x9094d23fad232323,0x69069b9069069106,0x304088d1bbe0690,0xe84d04030f01f303,0x72323392f9ee3ec0,0x620fb91391391b5d,0x709773d0900941d,0x60707020706f90f9,0x2127212108907070,0x27a212d212d1b80f,0x60962ee1b621300f,0xd40c80f09221ee2d,0xf0ae8fd4ca424f0,0xe1ca4e80f1263dd8,0x779090fbfdf80f1a,0x4242424249923232,0x10608b19ca0011f2,0xee0e3ad78d10190f,0x19111f028a97d42a,0x1a3e011a18a6918a,0xd94d94d930703030,0x9049d96cd94d96c4,0x4904904904904904,0x23079030301c3e06,0xfb2427924b925424,0x8904904c04c04c2,0x98c98c984c04c04c,0x9830d8c98991c98c,0x3930f9030301308c,0x1395b391]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x21 : List (List Nat) := decS stop_W 32 [0x2193751b7d04237,0x10a1d4232cd851bb,0x4237510422b61d75,0x29423eb79851021d,0x8d85104261d79710,0xb4238985101b4230,0x5107c4233cd85101,0x23db85107c423898,0x51018d42375fb104,0x423751029423d98,0x5102942328d8514b,0x26975102942338d8,0x718a604237510294,0xb2942371a1629423,0xd8792d1604237515,0x4930a39715b04248,0xea651023ead97510,0x510237ad97510269,0x23095c75102697a6,0x9886042309ba7604,0x232bb9885042309b,260]
set_option maxHeartbeats 0 in
theorem stop_I7x21 : LevelN true stop_T 7 stop_D7x21 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 378 [0x9529129129b9e129,0x5b9e9211f535e957,0xbe9559ee95e979e9,0x10f06311f4e95350,0x10f4202025192062,0xcb95c2b92b9000fe,0x1e49c426249c4b95,0x5a0679db8d61e05,0x5a05ae9e019055a,0xf2a510f2cfe6b95a,0xb962f1e49b949290,0x9a60fd1d710f9967,0x3ae9936997a7b97,0x5de2566e99d92d93,0xa060f2d925d92d9,0x13041d0a2d8d727,0x24ae060430790303,0x39efd8cd4390f247,0xa242993999392392,0xc494c495ae0a4240,0x42dd3d681d47d0a7,0x952d0a497c494c49,0xd7c494c4960490a4,0x495ed92e0ab50f99,0xa3d0a490a2037e0a,0xf3d242492449049,0x2323203030303013,0x200f231490f2371d,0xa91a91a96ae1a923,0x1ca96a9caa9c91c9,0x909f4da9caa9caa9,0x1c4ea4ea4eaa91ca,0x6a6b6a66aca6a7ae,0xb6a0905d6aca6aca,0x4580f56d9b4746a6,0x6b419b19b439b39b,0x929d0daad0eb08ae,0x29e0190d0d290291,0xf1530f0394d154e,0xb6d315a1a590f09,0xca091a11a19d1e5d,0x262016e096fad0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x22 : List (List Nat) := decS stop_W 32 [0xe10423712c042387,0x6a75104a23397571,0x5b0427b875104269,0x4209775604209771,0x2377160237397160,0x4234cd5985a0d10,0x2385a0d102359751,0x42092a7dc510294,0x42385104281e3716,0x102942385191e0fa,0x8510491930a7f5d5,0x1937751023772d39,0xd716021935971602,0x21930965104234c,0x30c8518a04230986,0x9b0294238512c042,0x32a7104921938751,0x104a219387160219,0x2339871049233987,0x810423acb988104a,0x518a042393d]
set_option maxHeartbeats 0 in
theorem stop_I7x22 : LevelN true stop_T 7 stop_D7x22 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 412 [0x309189091f909101,0xa009b8d9c0918909,0x3105a03b9030b905,0x121212b92127a3c2,0xf2290f49b2411f42,0x27cd9b3929bf9690,0xf790f2309209209,0x9100f22b0ce23b8,0xdc6e0404f4e0aa02,0xaa4a77d18d21d19,0x9d890f19080408aa,0x1d44d190190832dd,0xdc7ea7e8aa830d83,0xd8511f84a862d036,0x4a87ad990f994aa2,0x30e84a39d828ea2d,0xaa0aa0aa0aa01e8e,0x6940e945b05b05b0,0x90fd9d8a695a691a,0x9030f37d0691a19a,0x7e691a691a6901a1,0x10691a0694ed1ab,0xe33b030130f90303,0xa91a91a91a9034eb,0xd1a9515a91a919ad,0xb4a84af1d3918f8,0x4a98e84a86adb90f,0x4ac90f29d818ef1d,0xa294af1d3b8e33e8,0x29b7dd90f0b4a294,0xe294ae90f29f1d4a,0xe74a7232323c8e43,0x29d4a734a29ee9a0,0x3e20d74af90f7f6e,0x42d49e5e10a1d8e6,0xb0bdcb0bdcb230f1,0x90bdcb0bd3ccb99c,0xd756e40101078977,0x69232a92323232c8,0xa0f6ad4a9ae611f,0xa18e4a6931a0fb7d,0x694a69baf6e694ab,0xa9232323269ba53e,0x212a9121232a9792,0x2a9212a9121212a9,0xa136e79026202621,0x81da8d10]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x23 : List (List Nat) := decS stop_W 32 [0xd387518a042322d8,0x60430a99715b0458,0x30a87160430af971,0x716043ca99715b04,0xd103ca616043caf9,0x5d815b043ca875a0,0x1042377510420971,0x8510423595cd8f6d,0x2359751049233959,0x1029423a98f6d104,0x9a985160423a985,0xb10fa42385149423,0x1e7540d1fa42375f,0x1936a997519b023a,0xd75109a339997510,0x423aa71b1e042370,0x975029423c3d7160,0x6b423871629423f,0x38710294238b2d81,0xc1e04238715b2942,0x42399714b0423871,4203]
set_option maxHeartbeats 0 in
theorem stop_I7x23 : LevelN true stop_T 7 stop_D7x23 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 347 [0x9d3d830f3a8d493,0x12490f790f092092,0x303209892892727,0x9059059301030303,0x910915905905905,0xd912a0f091d91d91,0x303030303d918909,0x890700c33a0f010,0x90c00cf60f00c00c,0x32389089fc890dc8,0x9234a0f23711f212,0x980808080806238,0x29029100975e2096,0xa5a0f4290290290,0x1b6e961b811f65d4,0x14d1b7b197b0cde9,0xb3b96a0f630f1b64,0x8b3911f8b07a0f8,0xa0f400f4be9e04b3,0x9069b90690604b08,0x5930690690693c06,0x91e1e59159391591,0x159391591598ad15,0xa11f232359b9d159,0x59123b923792b923,0x959bb59159149121,0x10f9a0f074710590,0x90c59059a3d0a598,0xf0a6edc50fa9dbb5,0x9c0d251d590a0aa0,0xb2092b1ddbd92dbf,0x76d07a11d209209d,0x9dbd92dbf3d2d5e,0x9102323232092492,0x1098d59f95915915,0xc0d208eb11f0c0d4,0x10e23e4360f260f0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x24 : List (List Nat) := decS stop_W 32 [0x4a423715b042387,0x4238751023aad616,0x715b0423aa7150d0,0x2923ea815b04a423,0xb51029237a80b510,0xd1e8751bb4209770,0x851023395c710423,0x2309885104235cba,0x104a423098810494,0x937975103b1932b7,0x4230c899985103b1,0x5a80b510423c9810,0x29423aa80b510423,0x616029423aa854b0,0x2942399850423c3d,0x8816029423f98160,0x2942388106b29423,0x238610423fc615b0,0x3897104269868a04,0x7150d42386104a42,0x104a423b2d]
set_option maxHeartbeats 0 in
theorem stop_I7x24 : LevelN true stop_T 7 stop_D7x24 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 350 [0x23792892371d2323,0x6fd626aa92a92389,0x9f92a9262a921bd,0x903089cc00b89202,0x910910189089fc8,0xf18909318909171d,0x989b8d099c09930,0x109101ba0f091091,0x9232092c0df3d09,0x19e940377e0367e2,0xd32321986e0e9aae,0x3289323279289271,0x1c929c929c929232,0xf70f29c929c92999,0xa684dd80f061a029,0x2d05ec9e61d19201,0xfa50f61d1921bdd,0x913946ed2d1962ca,0x9213913913913913,0xd7e164e516913913,0x516916926d169c5e,0xa3030a1ed1bae69,0x617dda0f4d9e0a3,0xc11f07437e009102,0xa40606064747d11f,0x2c0d00aa3d52d020,0xea0f0f3d2092090a,0x4094989497949a0d,0xf11f0a4d0a4de11f,0xd408e121f5fd021f,0xea4d2ae449ee7ea4,0xd314bae0dda4d4ca,0x22b6262609490911,0xb0f2fa0f2bf92626,0x9d60f2bc60f9a2b0,0x4e9cd2b092b1b0f0,0x5ae2b092b9a22b2e,0xfdae120920923209,0x421f321f3221f2b0,0x1a6dba0f521f099c,0x76d0903]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x25 : List (List Nat) := decS stop_W 32 [0x9797104a423d2d88,0xd518b04238510273,0xd85102193098986c,0x193db75104230993,0x5104929233985102,0xe1e8e910494236a8,0x68d04237510423db,0x9894d51042759816,0x197797a4d5104275,0x510219309c985102,0x423a9751bb494237,0x21930901d800d10,0x7540d042309ba851,0x1041c371042ac098,0x6510423dbf1e8e95,0x42353d8810427b8,0x423751021935c751,0x104230901d816bb0,0xb9850219309b97e9,0x2193bc7510423d6d,0x2375102339db7510,0x2391d02e85d3d104,20740]
set_option maxHeartbeats 0 in
theorem stop_I7x25 : LevelN true stop_T 7 stop_D7x25 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 356 [0x9e1c91eac9162609,0xf187dc95ad1c9133,0xfccdc5de920d0280,0x52e539120d713760,0xba7ede5e120d120d,0x1e8d3150f79a5d13,0x12127793bafdd70e,0xd3b0f1f99ee48d72,0xf0f9011acaef0ee9,0x9079070ac4b0f0a0,0xac0890ac0707ac07,0xe030907ac61e51e0,0xe27e35338d5309b9,0x34ad26d3a3533a02,0x982a582a295328d5,0x9e95e6dd59e0a0ee,0xf6d196fbd19e919c,0x2e621f1909e919f9,0x91391713721f5a13,0x21a1821f1ae024ae,0x36e23232394d2323,0xedb9fa49fa7a49fa,0x626030bfa4999fa0,0xb01eebd262622b62,0x1f9a2ba21f2921f2,0xf62b0f09c21f2bb2,0x70f970f2b092bd21,0xa0f2b092b9a22b2b,0x2950f96f906f909e,0x2950b3529529510d,0x9079e907e9070295,0x9019089190719e91,0xf1995d11901902c1,0x95779720d53a5730,0x858502726262575e,0x585b0f5350b8510d,0x380fdab93c858c0e,0x131250f79f5d1b91,0x1e60f491da69ef8d,0xe95814913b0ff949,376077]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x26 : List (List Nat) := decS stop_W 32 [0x9f0d8510427596a8,0x1020973975104275,0x3598510492193785,0x42312e751049219,0xe75104230978d851,0x423ab79851042322,0x9851042306d751fa,0x233ab9710423b987,0x8510292193aa8510,0x93b9851029219399,0x92339aa851b4d021,0x5102923399985102,0xaa851b4d02339b98,0x423b988510423b9,0x8510423f9aa892d1,0x39597518b04237cd,0x7510423e3d716023,0xd10423651bb02339,0xb6a71042389ba700,0x9a32b3975101932,0x96a816023392a751,0x492942385104236,177]
set_option maxHeartbeats 0 in
theorem stop_I7x26 : LevelN true stop_T 7 stop_D7x26 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 317 [0x92d6e1d3ab4d0eae,0x9c9193a8c983ac98,0x9d77d8c983a813a1,0x1391e8d88e51393,0x22d0190629029029,0x3031dce011e1906,0x8b0b906430130f9,0x1fe408b0ca0b905c,0xb0f096b0f08b310f,0x5b0f535f9e600966,0x757540d3575753c7,0x159107d259797575,0xa597a07d59259f2e,0xfd1c6d2523392ba7,0x779c93da3c6d727c,0x596008d259020092,0xf994aa2d29f20f06,0xe21f294a29d6d7b0,0x1f8e40e29a2d4a29,0x9f96f9292a292a29,0x292a470f29eae2a2,0x2bdc9193c192bd19,0x2bde9193c192bd19,0x3199919c96dd19c9,0x30919095a0f31319,0x910145e0910932c,0x21212a1e3912151d,0x2121213921212121,0x6921212121212139,0x4b0f7ad4a69da25e,0x5e694a6918b0fd6d,0x7e694ada28e4a692,0xfae469da50e694a0,0x29b3929bf99b0f12,0xff7e0a60adcd9b39,2736]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x27 : List (List Nat) := decS stop_W 32 [0x23b98510494261d7,0x10494209785104a4,0xf0d8510492373985,0x1d3a97182d042359,0xe91604230981042d,0x4232b850423d99c7,0x10294237980b1029,0xa6975104a219370b,0x10429a3698510429,0x987588d102942385,0x237a89871023ea8,0xc988510429a75981,0x2e10423597104237,0xcb7510423e3d5983,0x10493b1937510423,0x4c7710423b98ba85,0x7510fa2193751042,0x219375103b19399,0x37514a423b97e916,0x309c9398c1d16042,0x10230901d3985102,0x5102921932b85]
set_option maxHeartbeats 0 in
theorem stop_I7x27 : LevelN true stop_T 7 stop_D7x27 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 348 [0x2d09592424258924,0x9100be8e2dc40f0c,0x948e1391018f8d13,0x1fafd19e9196f6d1,0x1f19131fe9031ff2,0x981d1190e9191b23,0x9142d19d6e4995d1,0xca2f9d3e2992ca24,0xf60a60a092ca2892,0x2a912a9232304040,0x9b3929b29b232323,0x29b29b2d4e9b29b2,0x40fd9b3929b29b39,0x9d910910a21be0a,0x91d97ae091460fd9,0xdb3db3091d91d91d,0xb3db3db1db8ae093,0x90093bd1982d3a3d,0x70feae2902902902,0x65cb95cb98bb9ca3,0x331f60906130f08b,0xe920fcb0fbb0fca0,0xf8b1cdc30f7a0f4f,0x9d7d3be02be09660,0xa913970e11fd19e3,0x9a939539a939139,0xe60090f00f096d7d,0x8194193a83a848fb,0xed7e131383aced81,0x53bb0f8b49d71ec5,0x59391591384e538b,0x4914959151591591,0xba79149149480fba,0x2d2596491ba494bd,0x90f026aa926a209c,0xd79950f090d7b0fd,0x90d89dfe090d090,0x29c9db0f0690d9fd,0xeb0fb0ee9db0f8c9,0xae9139175a1eb0f7,0x2339232324]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x28 : List (List Nat) := decS stop_W 32 [0x3f97510292193798,0x5102339f97510219,0x23b98751423b9f97,0x98510442e23714a4,0x3c42380b5029423b,0x10293c42380b1029,0x980b1029423aa8e9,0x9423880b10294239,0x91029423aa80b102,0xb988e9102942388e,0x4a423b9881049423,0x977510492e4d3710,0x42378cd85102190,0x979852d160423751,0x160233a651029233,0x602193868c160236,0x10439cd660233986,0x8aa810423b989985,0x4930ad4d710423b9,0x75104930a11d7510,0xd42378510492311d,331781]
set_option maxHeartbeats 0 in
theorem stop_I7x28 : LevelN true stop_T 7 stop_D7x28 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 302 [0xdba3693a49d880f3,0xd59ba0c59940f306,0xe34e0c670f59ba4b,0x67d594bdba0c5944,0xda5bd59da59a40f1,0x22ed2ef2d59f2d59,0x90595bdda59f2d59,0xd259620925905905,0x7b0246e6aa926a73,0x7b0107b07b07b010,0x3d090fb0ff7edbd6,0x7a17d59d0a20c0f2,0xd11d59d0a7a17d0a,0x9c9d07a390f790c9,0x590092059011d27,0x91a91a91a9273d09,0x3a8583a858a9515a,0xd8583a833ae95e98,0xf890f034be29d18,0x707907990fb90fb4,0xf3797e3d0090890,0x3ab3ab4a7da2ad98,0xf739aeab431f3ab,0xf40d74a798e4a1c,0xec90fdc737870f70,0xf0bf90f7bae90f5b,0xc75be9aeab5be531,0xab0b7900fba7ba7d,0xba7373631f7ba70b,0xda71da7171ba7797,0x202747477a747b97,0xda93a99ad3a90090,0x2c0f32c0fa93a9c4,0xda9c4da96aec4da9,0x9c93c9a93c4da9c4,0xd160da91a91a91a,79567510]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x29 : List (List Nat) := decS stop_W 32 [0x5985182d02339598,0x939b9751005d423,0x9851049233a75023,0x29430a85104234c8,0xb5102943ca80b510,0x38acd510a1d42380,0x19b0237512c0429a,0x10429a389998575d,0x423898d5101b4238,0x5107c4238e95101b,0x38e95107c4238bcd,0x2942380b5102942,0x918a6042380b540d,0x233975104238cd7e,0x751a1023397518a0,0x19353d7510423a8d,0x5102193772d85102,0xc21938510427b9d7,0x4234ce0d8510293,0x3610423896a99851,0x4270c59853ad102,0xd8f5d510423c9851,0x5104209702]
set_option maxHeartbeats 0 in
theorem stop_I7x29 : LevelN true stop_T 7 stop_D7x29 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 219 [0xc98cc9648e291391,0x96be76bec97c900d,0x9ad131376bec919c,0x5ce740dadd19e88e,0xffae1939340d340d,0x393c0f41719719b0,0x6b3ed9193eeed391,0xccb9ccb9c2110f10,0xf08a0b9cb1cb82e9,0x8a038a08a08a4c0,0xfeb9d2ae8acbe08a,0x7af9d1e397a410fa,0xa997af97a610f39,0x3232322fe39a0f23,0xc949149149149232,0x49c94914914914fd,0x49c939c9494c49c9,0xbe129129c1d491c9,0x50b3585857985294,0x70f5139e8d185858,0x959731f101010401,0x9294eb5d59392597,0xfcae10cde8192a82,0xcc00b7fc78ad05c0,0x831f013fed4d3a70,0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x30 : List (List Nat) := decS stop_W 32 [0x2779751042097ba8,0x9851b8d042371604,0x2309c98dc510423c,0x816042309c985604,0x942385152e029423,0x106b294238514b02,0x94238588d1042375,0xa16029423818a602,0x302d7562e1042371,0x88dc510427716042,0x42360d710294237,0x235c716042378816,0x8102942359881604,0x423a987160423598,0xcccd8160423ba710,0x5d423a8d85104234,0xd85104269cc75100,0x423d975104942391,0xc7510423dcd75fb0,0x42372e751042690,0x1029423c98851]
set_option maxHeartbeats 0 in
theorem stop_I7x30 : LevelN true stop_T 7 stop_D7x30 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 315 [0x1ddaae5a0e80f424,0x8d21d31d0f9019d6,0x987ed1d2910487d2,0x9f96f929d1d295b2,0x290b6d406075d402,0x298d059015928190,0xbe494494490a7c0d,0x20aaa0f0260a4961,0x90a3d0a209011d,0x303030303059059,0xd174d1a2e0103013,0x70790703bd098174,0xad09dd9d07060890,0x2031d232324d7ad6,0x2df9d302a1d24d09,0x2902900ad093aa16,0x3232919290290290,0x35b104d202099fd2,0x6196931f1921ad09,0x9e914dca0fe50f19,0x26e1909e91961981,0xa55e83e3dae035a3,0x1a5a1a5a31d35a31,0x291948305a01d093,0x2b52b52b52b26dde,0xaecc9932b52b52b5,0xf793cc9926c0f43,0xc0f99a92a929927c,0x3ae2f9fcd04e9927,0x99a92a92a926a926,0x9aea9a999a99ace2,0x9a999a999a998c0f,0xb910d09a999a99ea,0x1901930301903190,0x9e4da0d09]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x31 : List (List Nat) := decS stop_W 32 [0x363d710294235a88,0x7160423bc7510492,0x423e2d716042304d,0xa3d7160423ac7160,0x5b0423ba7510232a,0x1043615b0423ac71,0xa98537d102365d0d,0xd0423598510423c9,0x985129423a9751b8,0x5d423751042301da,0xcc76023093965103,0xcd19b0437512c423,0x7975101936a7975e,0x42341d75109a339,0x90c851042384d751,0x9423c9a985104236,0x2d851042382e7512,0x294238510420977,0x8160423c8d75192e,0x3b9ba851bb0423ba,0x42309b9ba851042,5]
set_option maxHeartbeats 0 in
theorem stop_I7x31 : LevelN true stop_T 7 stop_D7x31 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 363 [0x2424992409e4da0d,0x8080aad80808024,0x7790301303030303,0xea70f770f0670789,0x3272323232323276,0x289d0932394d232,0x8a08a1c08a308a2,0x8a08a08a09c0f8a,0x910109173e0918a,0x323251dd5e091091,0xdc91ddc232323232,0xfbb31f0c1d79a31f,0xb38c898c79dc3a0f,0x7e65dafdfbd48936,0x1b4e997d19419cc8,0xbe90cd1b60ac0f19,0xf341943131b7b197,0x9b0e4a768e4a7d10,0x7e39d4a714a54ee,0x5ac5ac09e60e00d7,0xac5ac35ac5ac5ac,0x103c03c4c0f080d,0x4efa5a10790b9101,0xdfab1e5afa5a71e7,0x15a1398c15a78d4a,0xad18c5a15a15e82e,0x97b1967b195a88d5,0x7b19f91961961981,0x93c0fb20f7be9ede,0xf9e96e96e98e97be,0x99440f6c0f7bcce9,0x9abc0fea9a5999a5,0x1997d499ea9a99ea,0x74d19019e904d5d,0xf86e2d8e90f9074d,0x7078977901904c80,0xf0ae09d6db7d054d,0xa695a69669aaeac0,0x4d6560f096ca0098,0x6f80ffad09ca0098,187657]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x32 : List (List Nat) := decS stop_W 32 [0x4230976042309b97,0x97604230999754b0,0x42309f971a604230,0x2309860423098760,0x54b04239c75104a4,0x4239c7604239c997,0x3851a2e042371a60,0x42379751074d2942,0x370b103c4237106b,0x423ebaa80b104942,0x102942389aa81029,0xeb881029423eb998,0x2942389881029423,0x4237e910423f9710,0x16042362d7e9104a,0x3d2d8510232a77d7,0x6023ea9975104a42,0x3ea8716023eaf971,0x7160237a99715b02,0x237a87160237af9,0x518b0427715b]
set_option maxHeartbeats 0 in
theorem stop_I7x32 : LevelN true stop_T 7 stop_D7x32 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 363 [0x707aad0eb0eb0eb0,0x7901010159070190,0x4901059010101010,0xa6e0197ed0090fee,0x60e63e2ccc0f17e,0x1906019049079049,0x5907905902c09d0,0xed8eb6e00fe59019,0x38994d31a31a309,0x2d314d0a1d8931bd,0xf2ca42091a8931a6,0x91bd6ca46650f780,0x590305905905905,0x9059059059059059,0x4904904904904905,0x29c68a08a08a0490,0x3ce051d4c31f051d,0xb3e93e00e13e44ce,0xd94e160f0a77e67e,0xdc0fd31fd8d08dec,0xf30a7be3d8d0a130,0xf1be02ab0f602fb0,0xd20a620a600a0c0,0xa009498949795aea,0x2d23d5bd4bd0f907,0x9d7be3e31ff93135,0x8907079070a6d09c,0xfcc0fd50f0781d0,0xb0696b069097ee80,0x906903c690690696,0x109355d36906906,0x9059101301010101,0x915905905905905,0xff31f09d91d91091,0x1010101d91d91ec0,0xbb0bb0bb10313010,0x3093bb0bbcce0bb0,0x3fc0f093db3db309,0xd658d15d4db109db,961897]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x33 : List (List Nat) := decS stop_W 32 [0x2c95a751042727d7,0x5a710423c9875104,0x8519b04277510427,0x3744d85104237e0d,0x810423770d751042,0x237f975104237fcd,0xd5d85104272a7164,0x10422ad775104237,0xd75182d021935985,0x2359f97104235970,0xc9810423b2e87164,0x2309a9851042301d,0x9851da4230975604,0xe042375102309398,0x3760423f99c751c2,0x230c89798160fa42,0x697e916023397104,0xd10423897510423b,0x423751042303d780,0x51041c38975d2e10,0xe910494230c8]
set_option maxHeartbeats 0 in
theorem stop_I7x33 : LevelN true stop_T 7 stop_D7x33 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 326 [0xaa5aa5aa53aa5aa5,0xc3d33d53d65dd5d4,0x4d8a1df909f96e4d,0x9aa830d80919829e,0xd25d4f0d464f0d40,0x139e27e03bd27d57,0x270f79e1945de6d0,0x64d1818164d8189e,0xec7ea9d0f9099e68,0xd01040ade8eb8eb6,0x4a9e6f9dc2eddd43,0x2915139181814181,0xf064d129129164d,0x71d321adf8ec8e45,0x6232328932892792,0xe48aa82a43d39639,0xe5d1906041f07911,0xf0ae1b318b1bf4e,0x1ae18b141f163d0d,0xf590fc00fbfd241f,0x1aed66d1900d71d0,0x62ec91391d0f00d7,0x92caa92a900d100d,0x5902ec2a920926a,0x1e2e84e059059059,0xb0403b073b03b03b,0x5e13103b3be2be03,0x95bdda49149da496,0x399a49a49a491da4,0x1391399a399a49bd,0x9339b939b939690f,0xae63913913913923,0xb39239db639f939f,0xf39db180f190f39d,0xb97a07a07a0db5c0,0xc0fbc0f99b0d997a,0xa99d9b999341fd98,0x65e992d0fd999d97,0xed1d91ed99d999d9,0xbae90e441f0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x34 : List (List Nat) := decS stop_W 32 [0x5a875104235ac7d8,0x710423ac89710423,0x4232a8716020d423,0xb87510432a64d710,0x510430ad97104237,0x42690a75104690a6,0x6d651043cad97510,0x7510469ca6510431,0x3095c886bb042309,0x985150d42361042,0x423c0d756029423,0x2e751042309f9851,0x4236a881d10423e,0x98510fa23397512c,0x363d797160294237,0x80d10423f2e75102,0x9423aa85104330d6,0x751042338d7514a2,0x2303e75104261d99,0x712d104238975104,0x5104269ab]
set_option maxHeartbeats 0 in
theorem stop_I7x34 : LevelN true stop_T 7 stop_D7x34 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 478 [0x34d262430f3d9ef9,0xd29a0d29a0de4d29,0x232323209293bda0,0xff40fa90f0232323,0x703b790798b0f1a0,0x3b07078903b03b0,0x3b3be2be073b02c,0x8a69169f9016978e,0x69f9d16978e0924d,0x5a6c05a6c05a0691,0xa05a09c0f80d03c0,0x9189109015a05a05,0x209b1d1098930930,0xec0f34a0f2a0f109,0xaa912f50f109fc0f,0xcaa9caa96ca96a9c,0x414a96ca909e7da9,0xa419a4e70fd70f9a,0xd9a19a8be6c46c19,0x9a19a19a156d9a38,0x19a1fedbcd9a49a1,0xd6b3dca70d9a19a,0x70dca70dca70dfb7,0xfb70d0970df7db3d,0x24641fbc541f470d,0x4ea4ea3d0ffb4bc4,0x190e9199befb4ea,0x197e90192c19786e,0x80198919719079e9,0x3434314134319a0d,0x92406075d01d4dae,0xf085e65cb95cb92b,0xda5de2dca1a060d0,0x22d040661d1a09f5,0x1f3232b2e013d706,0x3232893289279274,0x4e3901841f09c232,0xc4b3c4b31b9399c7,0xad15e1b9080f14b3,0xec914bc91cb0f4b2,0x70b940601d0601e2,0x5a05a8a0f0405a0,0xb939941f1391395a,0x139139239339b939,0x41fa41f7a7b97139,0x974d0fb0db977a7b,0xda0f72d0f7a8de7b,0x2792425b9242659d,0x5905905905902424,0x3232424242b92524,0x3289328927925d0f,0xf24239992423232,0x2424f95d]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x35 : List (List Nat) := decS stop_W 32 [0x13e7510423d9c0d8,0x510469e1d6510423,0x90dd65104269e1d7,0x5104269b5d751046,0x43b3d65104323e6,0x898710430a898751,0x510427b0d71043ca,0x4277975133e04237,0x7780d104237751fa,0x4235943e751041c3,0x59780d1042359710,0x423d959851041c3,0x3e375042309d9751,0x512c423b37510425,0x936a7510233a26d7,0x518a021937510491,0x9a339751a1021937,0x751023bc39751049,0x3eb5a8104238970d,0x71042389aa751042,0x10423ebaa]
set_option maxHeartbeats 0 in
theorem stop_I7x35 : LevelN true stop_T 7 stop_D7x35 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 455 [0xa261d1a2c41f95e0,0x2ca26260925cb92c,0xf39d41fea42ec209,0x99a394399a394e41,0xa9a49afa0f6c3943,0xea9a4399a4c4e9ae,0x99a4120f6ce9a49a,0xffb4ea4ea4ea9a3,0x8d52b52b52b52b0b,0x72b52b52b52b52b3,0x7b974747c1d747b9,0xb970107f41f0c1d,0x91d91d9109170707,0x1d91d9051fd98be0,0x9be3232793d0f232,0x3a48483232328932,0x13083a8416d84818,0xd10101030f903030,0xdd4d818b4d1818b4,0x899fa998b0daa8b0,0xd8d4db0d4d0f8b0d,0x12909291aa86bdb0,0x291291b4d2909129,0x295bb0dd4d29b4d1,0xb0d5b99fa995bb0d,0x20f26065b295bd4d,0x24d2d092ca2ca06e,0xe6a0f550f03d9939,0xdd4cd0beca820fff,0x419e919419419098,0x90194e919619f919,0x64ecb1cb1cb41cb1,0x73c80d7cb4cb1cb1,0x7380d373151f580d,0xf375780d7070f373,0xd392c1e39ded21c0,0xcd27921392fdd1ad,0x3fd549149149e9d5,0xd54954951491491,0xae39535495395491,0x12b9279269e12396,0xc98c983adb4e2792,0x3ec98c93c9998c98,0xb60f323232830d8e,0x423232b932b92792,0x7be0914ae40d20f6,0x251f1c0d09101091,0x102750f79ddc0f0a,0x6ef5ec3ea3ec0d0a,0xcfdf2e0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x36 : List (List Nat) := decS stop_W 32 [0xd987510423b1dc98,0xd710423698710423,0x10427b6510432aa5,0xea75102923eaeb85,0x106b23ea7514b023,0x7aeb81a16023ea75,0x14b0237a75102923,0x237a75106b237a75,0xa81042759871a160,0x42b1d77510427c95,0x37763e1042377510,0x10423e0d773e1042,0x3fcd751042344d75,0x712d104237751042,0x4237d9807d104237,0x7ec71a1642377510,0x7510423d5d751043,0x4235c8851042383e,0x359718b042387510,0xd1042359712d1042,7]
set_option maxHeartbeats 0 in
theorem stop_I7x36 : LevelN true stop_T 7 stop_D7x36 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 333 [0x9261df9209219429,0x6aa926a26a266a20,0x9189109f9141dd2d,0x1092b1d098930930,0xd098ae7ae39be8be,0x9069069fb06912be,0x4690690690690b96,0x9a419a48eea00f9a,0x3f5e0671d01e2421,0xd94d910701010301,0x9d91cd94d91c4d94,0x4904904904904904,0x1010301306e06490,0xb6b4db4db4db1070,0x7c07c07cdb6bdb4d,0x1097c07c07c07c0,0xf4b2d02dead09109,0x984868194848680,0x8080830980938098,0x981982abad808080,0xad82a46d82a8f96f,0x30d8f96f98cc829c,0x39aa391391398aa8,0x980938098091391,0x6096808080808083,0x99d00be09203de2d,0x930e33ea6ea7e38e,0xdad8080808080800,0x6f90808080818181,0x4df909f960f96f90,0x29a0d29eada0d290,0x290930929092909,0x29029029029]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x37 : List (List Nat) := decS stop_W 24 [0x359ec71a16423597,0xd75104238bd75104,0x1042389751042310,0xab751042393e781d,0x23a3e797512c423,0x2339819b04238751,0x1042342d7510293c,0x3d7d7510423c5d75,0x510423c9eb851042,0xbc885104235a1dd8,0x10423acb98510423,0x910d75104232dd75,0x104269b3e7510426,0x232a7510423c3e75,0x7510423e5d71a104,0x510423d3e]
set_option maxHeartbeats 0 in
theorem stop_I7x37 : LevelN true stop_T 7 stop_D7x37 := levelStep_fast (nl := 790) (nx := stop_X6) (decH stop_P7 285 [0x940e43e0f9350f0,0x80f0290290290290,0x130303010290f9a,0x5e45cb95cb92b923,0x1d1a466dc5d241a3,0x32892792b5e3232b,0x5b92424232323289,0xb2ec242424279242,0xcb4cb4cb1cb4cb4c,0x369030303030303,0x8a69e6d169169103,0x69c8df30f0972d69,0xd48d59dfd59dfd10,0xf9292a292abad2ec,0xa8fe2979e2a29f96,0x29d1d29d1dcad292,0xb2989ed1d29f96f9,0x5b99e15b15b0b295,0x60540f4ae679d1b6,0x9e0960920984d209,0x10310fad7906260f,0x392392101e6e0790,0x241a9ed351f43999,0x421b0f1a220f7ce4,0x424ecb5e2420b992,0x792425b9242ec242,0xe02c00902ec24242,0x2e50e53e17eb7e38,0x9e1291291dad47d9,0x29029029029a]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := (((((stop_D7x0 ++ stop_D7x1) ++ (stop_D7x2 ++ stop_D7x3)) ++ ((stop_D7x4 ++ stop_D7x5) ++ (stop_D7x6 ++ (stop_D7x7 ++ stop_D7x8)))) ++ (((stop_D7x9 ++ stop_D7x10) ++ (stop_D7x11 ++ (stop_D7x12 ++ stop_D7x13))) ++ ((stop_D7x14 ++ stop_D7x15) ++ (stop_D7x16 ++ (stop_D7x17 ++ stop_D7x18))))) ++ ((((stop_D7x19 ++ stop_D7x20) ++ (stop_D7x21 ++ stop_D7x22)) ++ ((stop_D7x23 ++ stop_D7x24) ++ (stop_D7x25 ++ (stop_D7x26 ++ stop_D7x27)))) ++ (((stop_D7x28 ++ stop_D7x29) ++ (stop_D7x30 ++ (stop_D7x31 ++ stop_D7x32))) ++ ((stop_D7x33 ++ stop_D7x34) ++ (stop_D7x35 ++ (stop_D7x36 ++ stop_D7x37))))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 stop_I7x1) (LevelN_append stop_I7x2 stop_I7x3)) (LevelN_append (LevelN_append stop_I7x4 stop_I7x5) (LevelN_append stop_I7x6 (LevelN_append stop_I7x7 stop_I7x8)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x9 stop_I7x10) (LevelN_append stop_I7x11 (LevelN_append stop_I7x12 stop_I7x13))) (LevelN_append (LevelN_append stop_I7x14 stop_I7x15) (LevelN_append stop_I7x16 (LevelN_append stop_I7x17 stop_I7x18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x19 stop_I7x20) (LevelN_append stop_I7x21 stop_I7x22)) (LevelN_append (LevelN_append stop_I7x23 stop_I7x24) (LevelN_append stop_I7x25 (LevelN_append stop_I7x26 stop_I7x27)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x28 stop_I7x29) (LevelN_append stop_I7x30 (LevelN_append stop_I7x31 stop_I7x32))) (LevelN_append (LevelN_append stop_I7x33 stop_I7x34) (LevelN_append stop_I7x35 (LevelN_append stop_I7x36 stop_I7x37))))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 1208 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[4,1,0,3,7,11,2,12,8,19,21,22,16,5,9,42],[10,24,46,31,26,14,6,72,18,53,13,39,44,56,43,64],[40,45,89,54,50,15,49,28,58,62,35,94,63,59,65,33],[47,78,60,96,23,17,121,41,67,114,69,29,34,51,74,103],[57,70,71,81,426,117,179,85,1036,945,316,1168,660,156,104,106],[286,872,429,20,588,38,233,235,237,454,189,107,486,487,1215,722],[1106,68,876,782,783,718,1105,471,833,472,1154,533,834,308,311,488],[1163,1166,458,633,669,1339,339,948,996,997,1066,76,1018,1019,1143,1351],[134,190,489,216,236,1009,1112,1244,198,110,1336,707,356,612,1091,1129],[594,544,599,545,743,964,1044,1159,108,1164,1366,1208,30,1189,785,786],[954,959,617,845,1243,300,182,152,160,575,1052,1021,1053,307,1022,934],[310,269,271,968,969,1071,375,1075,204,1183,329,270,1258,1099,1020,383],[788,384,896,895,576,789,613,614,987,711,733,385,386,897,769,460],[989,467,750,395,773,774,998,710,431,432,908,764,713,433,434,909],[765,1045,609,694,412,924,1314,906,881,610,696,415,927,1315,1012,1116],[758,550,647,889,193,194,1266,706,546,1230,427,285,731,511,983,628],[589,955,238,358,1378,203,360,557,1028,119,363,840,1102,992,229,1034],[321,364,677,392,1267,723,1273,359,361,365,272,974,887,911,1194,700],[446,652,1076,1081,1082,831,1031,438,441,719,457,335,871,655,485,602],[1153,336,470,541,543,976,473,87,657,1095,1229,754,784,98,778,943],[1124,942,1141,450,1262,468,624,767,768,775,701,759,637,673,1040,818],[186,264,188,266,573,1373,770,600,1329,993,462,464,1291,1365,1357,801],[1372,826,763,777,822,615,1147,217,219,1304,518,295,296,981,301,1162],[1206,1197,1046,1198,1332,1278,936,1191,1290,404,1056,640,805,681,1296,1235],[1064,1238,1065,250,653,970,966,915,918,1096,1109,952,505,1108,844,231],[741,744,351,352,273,276,210,1131,843,828,1245,1161,1165,122,1356,1358],[1364,342,249,448,1088,949,1210,1212,1218,779,222,334,419,780,603,888],[447,1132,143,772,79,25,1242,120,157,1241,1316,1353,55,1346,1236,732],[1350,1239,1361,491,1324,735,469,1186,1004,629,920,1204,1145,962,357,476],[239,634,1160,1146,931,461,855,907,227,226,397,749,455,191,1136,1137],[709,242,513,577,1255,645,279,326,751,195,199,1110,1111,1281,848,261],[112,1284,852,263,388,622,1209,644,967,756,620,1288,1167,757,1195,553],[680,913,554,502,703,1334,1050,1302,288,290,532,291,260,262,666,668],[672,674,1292,1083,1084,1085,506,508,197,201,1216,1060,892,289,1051,1077],[1231,305,354,1327,649,525,526,527,890,407,400,376,481,1379,228,1033],[320,482,1134,205,281,282,258,284,328,1374,522,347,1376,1026,682,500],[377,378,627,379,1157,877,977,947,345,821,1008,762,574,192,332,1287],[886,246,585,771,520,371,372,1213,1214,1219,1264,465,1013,1330,1185,330],[530,1072,859,1042,387,1000,1010,800,715,443,444,252,1139,445,1030,394],[716,253,1331,410,413,631,632,206,208,1089,1223,1090,411,414,540,542],[562,566,1225,1337,428,1094,1226,605,564,1092,1227,606,878,565,1093,1228],[1032,1035,474,879,572,721,917,717,725,919,422,278,453,323,1149,451],[675,580,1133,712,745,1114,512,1054,547,882,1098,884,48,215,509,477],[514,825,1003,274,641,496,802,317,221,679,483,625,256,257,702,861],[864,567,659,531,991,1015,781,869,656,293,490,241,463,578,492,494],[1269,829,240,1172,561,841,1297,1179,816,830,1014,1333,1180,1385,211,1181],[1386,1276,510,1318,1246,353,303,306,355,548,1259,314,619,999,1079,1151],[1150,1192,1002,1080,1011,570,571,401,402,912,519,521,524,529,294,362],[366,590,498,791,1249,670,671,698,616,635,1362,1251,795,1256,636,595],[699,618,638,1370,1257,277,350,251,207,1049,1224,902,916,1047,1391,611],[80,850,925,854,928,901,389,937,437,551,1058,223,914,1059,863,1344],[1348,435,245,938,1260,1074,1295,479,348,803,939,940,1265,687,686,868],[259,664,86,985,695,697,265,267,309,313,658,287,1097,1086,728,958],[752,1128,739,740,1029,1117,1103,380,630,1294,650,582,254,776,1122,838],[430,1252,1363,898,823,1371,900,971,1383,1177,972,1335,1178,406,439,374],[440,346,408,1119,847,1120,851,929,623,418,646,651,790,794,1126,866],[93,626,425,792,797,1343,1347,975,1130,875,1155,639,1211,1217,396,322],[661,849,853,1345,1349,1222,953,642,398,324,292,793,799,399,325,883],[885,452,720,932,935,391,393,591,705,559,726,979,950,1275,727,643],[724,926,930,1237,1240,1254,746,368,586,349,965,436,403,1207,248,748],[753,1138,1005,1303,1037,1118,1048,893,1158,1073,1319,1113,1322,1115,224,225],[1062,1061,736,737,960,961,209,1301,596,812,814,1320,1171,1173,1201,1175],[1272,369,549,370,478,597,495,598,1323,621,517,1325,1057,340,980,1067],[824,1367,1268,101,1282,1283,1286,1359,1368,1360,1369,1305,982,1340,187,234],[684,154,683,283,232,815,88,569,1038,1234,539,480,501,1375,528,1156],[837,318,523,957,984,409,761,766,654,604,1300,973,214,507,738,247],[125,319,456,933,268,856,1326,584,275,327,760,1006,535,994,592,1317],[344,243,200,1023,1289,676,497,280,503,1017,1200,560,1176,1203,132,244],[1024,921,922,537,297,212,91,499,1377,648,1248,1101,1190,1148,1078,607],[691,538,568,995,1277,846,692,299,742,708,1152,552,1221,804,556,218],[315,903,747,904,842,466,1070,870,690,663,951,986,302,534,685,608],[587,714,558,1328,341,442,990,678,373,1068,1321,1205,312,1202,905,484],[862,1220,601,1187,416,1121,417,860,390,891,807,808,1380,420,1125,421],[865,809,810,1381,423,1127,424,867,811,1382,873,946,1063,1387,662,817],[1390,1232,459,819,820,1392,1342,1393,665,667,1104,593,806,1107,978,298],[1182,475,956,1280,894,1007,880,923,835,213,381,1250,1253,796,857,798],[858,944,704,515,839,1261,1270,1247,1100,1069,1041,899,910,1016,1140,1169],[1199,230,1087,813,874,1170,1135,405,131,1027,1174,1271,367,1001,1043,333],[1055,382,1193,581,516,1263,1352,787,963,196,331,734,142,255,1298,1299],[1313,1285,202,583,1025,449,832,1338,337,338,136,1306,1307,536,1309,1308],[1310,688,1311,689,1388,1389,1312,755,988,493,1039,1196,827,1123,941,555],[729,730,1142,1188,343,1144,304,836,1354,1355,579,220,1293,1384,563,1274],[504,1341,1279,1233,1184,693]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x160237a616023ea6,0x4235985104942378,0x875103b193651049,0x51042097710423ac,0x396d598510237397,0x7510219389751042,0x219359751021937,0xb385104232b6a851,0x942343d851049423,0xb97b6d1042365104,0x1049430a7510430a,0x30a87510430a9975,0x7510494230a85104,0x4943ca751043cab9,0xa8751043ca997510,0x5042309b9751043c,0x30923d7104230987,0x798104232b875042,0x4230c798510423cc,0x5104232ed7510]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 838 [0xfb41c45a5b1f45a4,0xa6b1f7d0d457e47e,0xd787e77e4b67e75,0x252c9259232592e,0xd06d202026283d32,0x969209336d26d16,0x9c959346d297e092,0x366d56d2a7e62325,0x6d2b7e1921999219,0x96d3986dd7ec7e47,0xc6d4394b6d39a6d4,0x7de7e3f6de6dd6d,0x7e383537d27d117d,0x980f0d18e608e1f,0x3900969009390090,0x938e28e009009f0d,0x48e0f0d096909390,0xe98e88e78e68e58e,0x57d47d09b8e93da8,0x6900939093909390,0xd009067d69096909,0x7da7d97d87d77d16,0x9eae7dd7dc7d09b,0x9ea09ea0960d39ea,0xdc8e01d39ea09ea0,0xb3bae8ed8e6b09a3,0x8df7d57d01d39ba6,0xb336d6b0928d18d0,0x20958d30948d38d6,0x9929929929921299,0xda391da992992992,0xfada7b1ffa09ef8e,0xefa19eda8da1da1a,0xdda79678d7968d29,0x679a8d98df6dfa88,0xd11d39c8db8dda79,0x3d49e391a39e3960,0x791da69e59e7909b,0xd11d3979e60d39da,0xd3960d3960dd8d47,0x126d7909f8de8d86,0x929d10919d09d79,0x91a89e3921d11d39,0x79a9e99e19c3d793,0x21d11d39dab9e1da,0x49d39d96d3921d39,0x69d59d79156d7919,0x96365636561979d1,0x1a639365636c9e05,0x689d593636363636,0x59abaa59d9e05963,0xa59aa592a593e9e0,0x95f9e592a59aa592,0x2a59aa2a59aac6d5,0x902a590592a59359,0x90590590592a5935,0xe1a4842a590592a5,0x45454541ae8b1f0a,0x4045b0490404045,0xae2a2aeaa3b40404,0x32a32a5b2a5b35b3,0x2a5bab5b3b2a5b2a,0xb35b2aab2aab2a5b,0x5b02a99d4ae5b2a5,0xd15ae32935b13a9d,0x3034c9d3030290b9,0xd34d9da9d34346ae,0x3d3d2aaa2a32a431,0x2aaa32a32a32a32a,0x32a32a3f9de9d2a3,0x2a0302a32a32a32a,0x809b049080407080,0x3baa808074748080,0xb7ae9b499baa3baa,0xad9b07ae00ad8ae9,0x2ad19ae38c3aa131,0xaae1013ad30308c0,0x1d184ad1ad181818,0x47478707a02c084,0xd5ad70daecae2bae,0xd0b074740878706a,0xaeeae494f7e0b57a,0xd9e3d0be45a51d4f,0x7d0b3bef3d2be1be,0x404494498ad40b4d,0x4842492d924be45a,0x1353032404de7d27,0xaad69ad135353535,0x14a14a19b1f4a14a,0x7be6be15be014abb,0x14a514a14a14a14a,0x91a94a014a14abad,0x1a99be8be1a914aa,0x94aa94aabea939a9,0x1a9dad14aa9cad1a,0x710171717151017]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x423b9751042370d7,0x61d6510423aa7510,0x8510423c6d751042,0x42399751049423ab,0x2387510423f97510,0x2d85104a42375104,0x423b99c751042370,0x798510423b32b850,0x2343d798510423b3,0x3971042387975104,0x5160233975102923,0x230c851049423cc8,0x10423899c8510494,0x3ed7510423ab7985,0x6160294237510423,0x4234ed809d10423,0xd851042353d7e951,0x423096510423772,0x423d6d7604239c66,0xe951021937510]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 862 [0xbbe1414ab1f10141,0x7075049070704cbe,0xc1380d70d1317070,0x748400d14d1fc29b,0xdbe4cb1f0bb1f40,0xd171715101714ebe,0xd60a6fbe06710ea,0xab90ce6b96b960a7,0x6db1f1ce060a2a60,0x60602ce60a62960a,0x90d1380d12915131,0x49249fad21510290,0x6a296a8c26aeb1f2,0x80d26a49fb1f5292,0xa4ce8c23ce6a0bd5,0xe7ce26ce6a5ce296,0xbceace6a26a9ce8c,0xd1bd56a26a2958c2,0x13bd0bd5cce26a2b,0x71515171770d1017,0xce2bdce2aaae6ae3,0x1c1f0c1f34bd2b3e,0xde2a32b1de0defce,0x32a32a32b2a33de2,0xb2a2b1a2b2a2b32a,0xb52b32b2a2b2a1a2,0x834de2b52b52b2a2,0xb7bd6bd55bd2b32b,0x5bd2b7de36de5de2,0x3239bd23b224d8bd,0x9de28de1323233b2,0x40404323238e023,0x90c5935904045c04,0x590c593935955935,0xc593593593593593,0x3593a6d595593590,0x9393a932c1fa9359,0x3a9cdebde3ade03a,0xda953a93a93a9abd,0x233c1f2a903a93b6,0x232a9dde202a92a9,0xc1a92a92a92a9ede,0xbbd17b0eefde1312,0xbebd13dbd1510cbd,0xd1ee0cd40cd4fbd7,0x1cd28d3ee2ee1ba3,0x1d40cd43cd1b2cd4,0x7ee6ee35eeba4ee6,0xd6cd5cd4cd61d4ba,0xba8cd338d1c41c7c,0xbaebba9cd48eeba3,0xba41cba41cba4acd,0x4ccdbcdba4bce9ee,0xac90aaee00a71dba,0xa5beec90aaac90aa,0xc90a1cee0c90aaa0,0xc90a1c90aaa0aaa,0xee2aaa2ac92a0ac9,0xac92a1ac92a1ac9d,0xee1c9aa2ac92ac92,0x2ac92a1c92ac92ae,0xc1f6062adcdc9fee,0xe606a0dc96060644,0x46861fe062c05c0f,0xc606060606064676,0x9a9495c1fa92a965,0x3fe02fe34da96a94,0xaa98ba96fe5fe4fe,0xecd8ba952a949a93,0x49040a90a90a98b6,0x44d7fe7484040450,0x90ddfcd9fe8fe81d,0x947481dd4afe81db,0xd400d2dd91d6c1fb,0xefedfecfebfeb9a1,0x5ffe40748b1da1d4,0x5389389089389454,0x8938903089b0d389,0x3a0090690090ac03,0x90d8e59e09050490,0x690969090ac09ac0,0x200f100f09000f20,0x232096909306d232,0x92592325927c1f09,0xe228e02026300f2c,0x747875a400fe8e69,0xf700f600f500f4,0x900fb7d10d3dd5a8,0xa00f878785dd4dd7,0xc00f7474748b00f7,0xf00fe00f7a7d00f4,0xc474845a8c1f45a4,0x1f10131110f010f5,0x10f6210f1318159c,0x11a6ddd6d3131513,0x8dd17989797ddfa3,0x189410f9dd1fa]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0x9d04237104238ba7,0x193751bb04237511,0x8516021937510292,0x3c423851029423b9,0x51029423aa851029,0x4238851029423998,0x1b4d0423b9851029,0x239985160423b985,0x515b042388514b04,0x4237c4d510237a7,0x98610219386515ed,0x829d510423710233,0x36a998510429a399,0x9751030a39651042,0x101930a651023398,0x3397dc5104230985,0x19b0423798e95102,0x2359851023395975,0x4232b43d85182d04,0x98510423b3998510,0x51042343d9]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 848 [0x1fcc1fbc1fac1f13,0xd20d510fcbdbbddc,0xf7b710f13610f10,0x8071ea717ea7ea81,0xa0cc0a10f910fcc0,0xcc0cbcccbcc80801,0x9ccd9cc1a01a03c0,0xcc02cc10fb10f0d,0xe10fccd10f204905,0xb3d020f8f10f41be,0x49df8d220f120f1b,0xc1d8484bdd1badd4,0xf520f1420fda320f,0xd7ddcddc1d4da620,0x9d109d8720fa8ddd,0xdaedd4820fda1da5,0x84ec1fda4fdddaeb,0x9ddda4ace920fda4,0x91ed040d1dda40ed,0x4a1d24fc2ed2404b,0xfb20fa20ff1de1d,0x20ffc1f0b9d20fc2,0x8b94ee320ff20f2e,0x9659659b94b948b9,0x9c959b94b947b97b,0xbd1bdb949bcb9c95,0xfb9030f264ed3ed2,0xd5edb9230f262130,0x9297298290d1f06e,0xd2d1f7bd6bd1d1fb,0xf330f64d54d8ed7e,0x3730f630f530f430,0x293296ee520f830f,0xfc9ed29f929f9293,0xa30fb9930f354db9,0x30fc30f9ed29b30f,0x9e30f074d02d2ddd,0xb92982bc32972982,0x9d08ed7ed28292bc,0x30f84dbedaed2adb,0x9293293296cddddf,0xf3040fb9029f929f,0xdb90b902905b9140,0x494240f094ddedce,0x6bcb9504912d5bc,0x484b97bd6bd6340f,0xeed9ad440f49a4d7,0x9540f55ede1d4ebd,0xfede1d45640f02d4,0x24b1db91fdded0fd,0x202b9249259c9596,0x2472482840f740f0,0xd2524940f222d426,0xda40f2524252080,0xe202427242824253,0x821212132d2424cc,0x1252121232fd1212,0x613d1f6170d61612,0x6165616167616867,0x497ea7ea7ea3fd65,0x504040704d1fb40f,0xfc40f1484140490,0xd129d8e40fd1d4d4,0xff40f34fd4348479,0x8d4fd44fd71d4050,0x1c0df9e14145fd35,0x329593298c293415,0x6fd293298c298c29,0x5d1f293297fd3293,0xf029329593293293,0xd293295329329150,0x394bb394299fd38f,0xbafa4afd3f9d4394,0xf250fba393ba1afa,0xba3ba1afabafa350,0xbafdb4dfa450fba8,0xfdfacfdba6b6bfd6,0xefdba6b66b7cdbad,0xe4394394394ffd,0xd93d9468d1e9d439,0x5d9750f3650f550f,0x6d1fcaed9388ed9,0xf38d92cd9850f3d9,0x6b896b5cd10e37d1,0x89950fbcd3fa20e3,0xf23124c121282123,0x12521219d1f218d1,0xd6b01d3919ea1912,0xba6bb50fa50f19c4,0xea1921d39bac50f3,0x1d39ea19ea19ea19,0x6d6b191cd40e30e0,0x5fd31950e8cd6b36,0xf623259c9593219,0x932c50fb9e0202d5,0x1927921999e50f21,0x593590cf50f2ad1f,0x593590c593593595,0x3593593593593593,0x9593293932933929,0x6d29532932932932,0x2292aa229303293e,0x29229229229229]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x104923ea76042386,0x423751049237a75,0x5104237a898c4d51,0x42309771d5104237,0x51042309898540d0,0x32bab881d5104237,0x510494236a851042,0x3ab99851042361d7,0xa7510423db751042,0x42302d75119d0237,0x98510423796d8510,0x1042378851042379,0x35c7510423723d85,0x1d51042359851042,0x5988510423599987,0x4235923d8510423,0x4237510423ba751,0x780d51042376ed51,0x42391d751042339d,0x3d651042349d7510,5308982]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 836 [0x4947497817d10d49,0x41d84931d760e3fd,0x2d42d49e0d7d0d47,0x745787871dd1d755,0x9fbaa3baa3baa574,0xa070e060ffb2afb4,0xd3d0aaa3b80efb02,0x10a4b0a4b14b160f,0xb3b0ab40f4b0a10a,0xa0aaa0a4b0a4baa4,0x260f4b0a4b14b0aa,0x60f73a0e4b00a90e,0xbd1f460f3737373,0x179e979179e97973,0x79e979fae9560f79,0x9179e979179e9791,0x979fa79e979e979e,0x179e979e979e979e,0x60f0660f13b0e1e9,0xcd1f860f10151017,0x4960fd9248b0418,0x1fd904ffe7a0408b,0x60f02cc0eed1f0dd,0xf040407d904083a,0xf059c95965967ab6,0xd4de60f7ad60fc60,0x71d0e7abfd78d060,0x1710fd1f0fef60f1,0x5649649656717e0e,0x4963a6360fc968b6,0x6070f064d968b656,0x6ab6170f3606068b,0xf6270f0656ab0e1f,0x70f36ab596ab5370,0x6ab6ab686f0eab64,0x4840401e570f6863,0x4840404905040740,0x4770f670f040740,0xd294929495295294,0xf29229629870f034,0x90d29a70f0290970,0x11e6a298c2952949,0x1f53b2960629021e,0x1a240d1a240d1a1e,0xe3e1f3b3240d2e1f,0x3b55e1f24e1f8231,0xec70fb70f40d506d,0xd5470fd70f40d2e9,0xeeee70f40dcee240,0xa080f501ce2f70f5,0x3b13171ea717ea7e,0x34d074d136e1f181,0x1269212692e4d101,0x9269269269180f20,0x5202326926926926,0x13232323239bd202,0x23277d023229284d,0x93d4bd7e1f30311e,0x4d162d323fce0130,0xca353400f100f09a,0x1dbd30bc7d62d353,0x230942d372dca46d,0x80f2041e20920209,0x20920925a2092092,0x190f4d02092e7d09,0x90504903a0190990,0xd19f4d190c4dc3d1,0x5d20991999190f4,0x2123b0e2f3d15d19,0x23232520480f380f,0x323232323b232323,0x1e232580f2921232,0xe213029e1f8e1f32,0x680f1915d162d30d,0xd162d35f50f353ca,0x9231952d382dca76,0x1921920219ae1f21,0x13121921921925a2,0x5ade1fce1f1be1f0,0xd125d7b94d1393d1,0x5101413410d20dd4,0xf780f370f1414101,0xc707c0d707410ee1,0xf07070490507073,0x1efe1f1a47070788,0x1f1f35d0f1f035d5,0x846c4535d152f1f4,0x46c4980f6c1a46c4,0x1714b80f1a80f41a,0x80f17173f1f1013c,0xf0c80f4084717171,0x4f80f0e80f4d80]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0x42304d7510423bc7,0x59d7510423ac7510,0x8510427797510423,0x901d851042309c9,0x69d5104237510423,0x10423712d5104237,0xd6518a0423792d5,0x751a104237160239,0x232bcc8517ed0423,0x85104232b0c85104,0xd04237512c042379,0x775fb1042378518e,0xfb10423598160423,0x1042361604235975,0x33965101936a679d,0x510492942385109a,0xd1602361604232a7,0x43ca6160430a6a0,0x985102942309816,85328931]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 928 [0x3a0690090ac0690,0x9090f61e04905069,0x69ac690290f190f6,0xf2069096909690ac,0x131590f490f69390,0xf139bd1871e1015,0x13690f101870f0e3,0x1381e181815104bd,0x7d890f1790f6240f,0xf1f202041e2417d0,0x504d4280f04d4544,0x2121520150521454,0x93d1a90f20990f21,0x212c90f39b90f212,0x15f90f2e90f1d90f,0xd5f1f39d8d150210,0x12a1e91e392abdf7,0xc1ecadb1e1bad212,0xdbd1d1e20210ecd2,0x91b69e1e3a6f1f02,0x7a497a0d90969096,0xf0d9096909691b69,0x1a0f055d45dd90a0,0xd3a3a0f2a0f550f,0x6a0f5a0f4a0f069f,0x7a4be0be500f7a0f,0xa47a837af1e5a7a3,0x7a7f1f07a47a7d97,0xa0f59c95935967a3,0x5a750f7ad98a0f21,0xf2aa0f9a0f5a678e,0x3cbee1717ad7aba0,0x70d02e0ce1717151,0x10102901ed131715,0xf312980da40f1015,0xfa0fea0f1da0fca0,0xaf1f9f1f12e8f1f0,0xf32b0f9a1b0f0b0f,0x50f410f9a4b0f3b0,0xa139a39a39a39a39,0x892d19a19a19a09,0x35b0fb909a92d09a,0xabf1f3891db9022e,0x49a42e32e391db99,0xdf1f6b0f1c45cf1f,0x454545d00f457b0f,0xd08909ee920f890,0x58b0f051a08905c,0x504045052e589b0d,0xdb1db51db1db4504,0xc93c1db151db1db1,0xbc91db1db1db1c91,0xb0f0c390c10c10cd,0x91c90c10cc90cc99,0xcc910cc90c10c1c,0x90f21213b2121212,0x1f2123ef1f231259,0x2127b002f212feff,0xc096ca2d71717120,0xc9009051e102f096,0x96c09a2d6c09c91,0xf096909b1e6c980f,0xb0f1090ae2090ab0,0x969eb269b2d5a09b,0xe202f2525a092690,0xf26944dcb0f562,0xb7d97ddb0fb2d5a0,0xfeb69eb248d19d69,0x6909692fb0f69eb0,0x6b0f090c0f692692,0x69fcd2c0f1c0f269,0x196ca2d0b42d72d2,0x2f302f190190196c,0x19a2d6c19c91c940,0x91ae21903c0f1999,0xb19b2d5a194c0f11,0x502f2525a199919e,0xf5c0f1905d2572e,0x250e69d19b2d5a6c,0x8c0f197c0feb19eb,0x199c0f9919992192,0xbc0fac0f21927b0f,0xa40b52d82d2190dd,0xdc0fcc0f45454545,0x89d839d39e8dec0f,0xfd6ddf0e8bb82e39,0x908d81a8bb1a98d8,0x1a8a2e3992e830e3,0x99ddfd6fd10eb2e8,0xc0f083d90e70e0ad,0x594cdcddf70f0b9f,0x59c959b948b96596,0xb9bc4b94b947b9c9,0x1d0f0d0fb906b949,0x90604ed3edb9490d,0x2feb24602fa9fedb,0x2f4a24802fa9870,0xf72ea02f62e2a979,0x20dd02fc02f5ab02,0xf2d0f5a5db0f10d,0x9eb24d0f3d0fa990,0xd0f5a95a94a2a95a,0x6d0f7c2e52a9afe5,0xf759c0f7d0f0c0f,0x5a75757575e02fc0,0x8d0f5b4745af02f4,0x5a012f1c31d49d0f,0xbd0fad0f9b6d0f1c,0x10f0d93a03a441d8,0xd0fb93ae2ed2ed9b,0x7de1edd0f3a494dc,0xe4047a497a043a46,0xa7aed0f265d1ddf2,0x3efd0f7ad97a495,0xa4f1e7a87d5a420d,0x9ce07a477a487a45,0x7a423e13e7a24f2e,1309]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 32 [0x23798510294232b8,0xb971604236510294,0x1023ea99751023ea,0x37ab9751023ea875,0x87510237a9975102,0x42309a98510237a,0x4237510423e6d751,0x510423cc998510fa,0xc9985fb10423898,0x651089d236510423,0x10494238716043ec,0x423b987104a42387,0x38aa710423899710,0x851049429a381042,0x160436e95fb10423,0x1d651030ad4d6a2d,0x5102311d651030a1,0x91604237510233a6,0x30985104236a798e,0xe951042]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 909 [0x112fb94748b93ab9,0x90e0f0b91212fb91,0xdaddb93ab9210f4b,0x6c91c916596592c,0xadb9060b911e0fb9,0xed49a94aa94a84a9,0x233e49412f312f26,0xd2e0f074d43e512f,0xab9c1e3a3e0f4a94,0x9394a394a3cdbdd3,0xf494e0f24aa94aa,0x4ebd53e024a2525e,0x40404545454545a,0x31404040404fb049,0xaed3136e0f1291aa,0xce101463e1010290,0xd1473e80e141414d,0x74b0490707074d0,0xf16a13b317070707,0x10106a0bed3137e0,0x171717ece101783e,0x90d97e0d1793ea0e,0xd93ad9cbd93ad98d,0xad9612f49d93ad90,0x5d45dd9cbd9712f7,0x9e0fd98a0f8e0f05,0xfbaed90cb68e58e,0x31800fbe0fc60fae,0xe0f1315812f18151,0xe0fdc3b151070f00,0x1a912fdc1a2de0fc,0xfdcdde2cdebdedc,0xa12fdc1dc2fe0fee,0xbe0f0f2dc1a2dc1a,0xe219be1f0fdc7be6,0x12fc12f828b12f43,0x5fe2f0f2e0f023bd,0x13f0f2021023b6fe,0x91f93cf96af920ee,0xf93cf96af91f96af,0x6af91f91f96af9c9,0xf91f91f96a5f91f9,0xf4f0f66c166af90,0x68a61a8a68a6bb5f,0x8a68ae12f68a6561,0xf68aa3e61b80fc9,0x1f9cbe65b3e6796f,0x9c9f91f91af929f9,0xff9329f929f929f,0x29f929f929f9297f,0x729c3ef929f929f9,0x2f757570f12f8f0f,0xc0f9f0ffb0f74502,0x161454545b00f458,0x9d0a5601061122f5,0x515a0e80e11ad61a,0xad3e76d146d080f,0xa50a85f3e0ae3e1,0xa10a10a10a160a6,0x4e0afedc2d50a51,0x185d6185d75d6161,0xf0f0a8bd60e6af0f,0x6ef0fdf0f1cf0f6b,0xff0f322f222f127d,0xa6d40f16fae001f,0xa60a360a636050f,0x610a10a10a610a16,0x201f101fc2d60a65,0x422f49ca401f301f,0xeca810f5ca14ec2d,0x301f501fca14e418,0xa49f3dca32d4401f,0x748f1d4590fca49c,0x8351383f1d8ad4ca,0x9ded1353034e24e3,0xf34e24e24d1344e2,0x14e2902d1300d601,0xd70f36ab596ab6ab,0x6ab6ab86ab686ab6,0x1f68636ab6b2eab,0x9f91f989f98954e7,0xc9f964e79801ff98,0x89522ff91f95f989,0xf67e1cf989f91f9,0x2fa00f857c0f4ceb,0x941c585851c51c62,0xae439439439400e3,0x94394bb394901f12,0x394a01f33ae43943,0xf4b4d3d3d4394394,0x2f922f1822f39722,0xfc7e79e00e3914a2,0xc01fb01f4f10fec0,0xe40fd01f720f29e1,0xa94e8984e374e9a4,0x4e13ee01f523a4e9,0x5d34cf01f3c4e9ab,0xa39a3bcd9dd9a4c9,0x99a89839a839a539,0x59a8939a899a59a8,0xb22f53529ad4e0bd,0xa99a30d39a91de4e,0x393a93a93c22fa93,0xa93a9fe0f011f3a9,0xe3a953a93a9111f0,0x389a9f4e382ea9a1,0x12ed22f353ba0f01,0xc211f3890e22f3d9,0xb0fb4e313e030132,0x383891b0f0]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x6 : List (List Nat) := decS stop_W 32 [0x9f0d6e95104239c8,0xe9518a0423851033,0x29a32b85102e4d36,0x7510429a37985104,0x294237851099d423,0x3598516042378510,0x294235985a9d1042,0xed75160423598510,0x29423c985104239,0x2b8510294235a851,0x2c042375133d0423,0x985133d042379851,0xed04237510fa4237,0xa751029430a751a,0x5102943ca7516043,0xa1d4237516043ca7,0x2b851bed04237510,0x104237985fb10423,0x42375101b42375fb,0x75107c423751ced0,0x510f4d423]
set_option maxHeartbeats 0 in
theorem stop_I8x6 : LevelN true stop_T 8 stop_D8x6 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 860 [0x3895389389089389,0x903089389f22f389,0x43892b0f389c4e38,0x40e118dbb4bb311f,0xe0101314ba1ba414,0x2e1891e4e89151e4,0x11f1160f43943942,0x3636365636563644,0xe596596596363636,0xf3a97ba93a963692,0xba991e3a9ee0f511,0xa93a2ea93a97ba97,0xa7ea7ea7eaa905e3,0x90806907171ea7e,0x6903a06903a0690,0x67d15e611f74d0b9,0x969396928df8dc1e,0x9024920690969093,0x923269225efcd06,0x265d5fad20252692,0x2025e4d711f25269,0xd1e25aa7d87d811f,0x11f269392338d09d,0x209a11f269269eb9,0x237ce2020969260d,0x19019042d72d269,0x190196380f03a19,0x9132f4919032f219,0x8b232f0199919801,0x49d0b9660f03a190,0x99919391939191cd,0xe0dd019024920991,0x2f25219992993235,0xf252b11f99252033,0x238cd59d2595d860,0x99299ebc11f29939,0x1999221d219d11f2,0x2d82d299238ce202,0x1b693aa5d4343435,0x2e432f3a09690969,0x3a6ed532fb90e2ed,0xb691ee020fb5da5d,0xf0690969091b691,0x69f11f730fe11fe2,0xb993aa5d021f7fe0,0x3a993a199919991,0xa5d3a33e632fb93a,0xe120fdd0f611fb5d,0x1999191b991b992e,0xf830f121ff20f099,0xdb2321f8fe099221,0x21fdb2db212db252,0x50db2db2db2db394,0xade0621f521f45e0,0x1f3511f80301a01a,0x1a03c045e5be001,0xe0238be721f45e1a,0xf2030508732f033f,0xf0f2024a2fde3821,0x80f24a832f24a210,0x24a24a39921f4a18,0x212021212124a24a,0x1231a90f21252121,0x14fe20212932f7b2,0x49041a0404040412,0x43a43a40c0d05040,0x30f49a21f5ba20f0,0x4b9d99d045bb21f3,0xb475b45a4395b45a,0xc9d74e5b43ce5b05,0x74743a83a831d5b4,0x9bb20f0874747474,0x9bd21f430f49c21f,0x2f9b85a82ad0ad08,0x1f9b79b74745a8a3,0x49b79b89bbb9b4e2,0xad84e9b84ce9b09b,0xf043a43a441d9b83,0x2fd32f49c32f5b32,0x314031ff21f045e3,0x61a161518f32f101,0x6165616561616bb1,0x7b165610131f6161,0xb1f0f721f11a1bb1,0xbb1e1042f7b17b17,0x107b231f17b17b17,0x42f1a4841517ba3e,0x1f342f242f1b55e1,0x111f1bc9e4431f33,0x542f5442f48dc0f4,0x270f45742f642f49,0x4343631f150f531f,0x31f51e842f1a4843,0xc0fab0fa42f942f7,0xa4231f731f131f43,0x42f49c42f5b42f41,0xf801f831f45e42fd,0x5ea0d7aa76f0f931,0xfa31f052ff42f496,0xaa75a0daa7497b31,7998793]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x7 : List (List Nat) := decS stop_W 32 [0x9423751029423eb8,0x1029423898540d02,0xb042375102942375,0x42375106b4237514,0x751014d42371a160,0xded4237515b0423,0xa89751023ea89751,0x5104923397510237,0x19365eed10423798,0x7a7f6d1042361602,0x104232b8510fed23,0x540d10423798540d,0x483d36510473d36,0x23875029423b9751,0x97160423b9710294,0x160423f971604239,0xa0d1023616042387,0x430a8615b0423875,0x423781043ca8610,609617]
set_option maxHeartbeats 0 in
theorem stop_I8x7 : LevelN true stop_T 8 stop_D8x7 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 1058 [0xdb94748b9152f0b9,0xb912d4b940b94964,0xd31fc31fd21fb21f,0xf5e0fb9221f2f11f,0xc9596596597ee620,0xa30f930fb926c959,0x404640f140fb9262,0x30ff31f2e31f252f,0x4070408041f03a0b,0xb9012d4141f352f0,0x9596596597cda8d0,0x14dd30fb906c959c,0xdb9043a41fdb9060,0x90d0b904b9bc4964,0x6e0f19ae325ae6a4,0xf3452f2371e27e0f,0x6a2441f6a341f241,0x6a36a232641f541f,0x6a126a2136a36a32,0x2526a25236a26a21,0xd2970f6a28ed7ed0,0x2f325d2d23741f2f,0xe24e36ad2d26a255,0x9941f60841fe9234,0x2f0b41fe9a41f8ae,0x9b60f0752f6c0e65,0x450f19ee9c41f50e,0x8ae98a60e986e986,0x90812d5e90e98ae9,0xe90e912d58e2d5e,0xc28d0f9ae2dd41f5,0x7e9a47e899aad0fe,0xf5d0f5ac0f1c0f27,0x2f2010f9ae00fe41,0xf41f9a4c72e24c85,0xaec29a59aec2051f,0x9a59a29a29a89ec9,0xfec5d529a8929a89,0xd52e5151f29acfeb,0xa30d29a91d952fc5,0x2f4975ea52f74849,0x94351f251fc52fb5,0x4b949b94b949b944,0x1f451f8a02cd52f0,0x38a80301a08a055,0x638a1a01a03c08a,0x830508a0503340f,0x41e2748475d85e6,0xa0454545420e52f2,0xfa651f02c0f52ff,0xfa0fba41f0404fa,0x62f1073efb0fa0fa,0xfa751f02c01ae900,0xbb41f0e901ae90bb,0xe90411fb4de9fa04,0xdaa93e4b04be904b,0x6dc70fba3baf9dd3,0x1abaaa3695e66d33,0x51fba8ba3bab2eaa,0xf3e20ebaa5e64cd8,0x213125a212121212,0x9d8d01f4125a2121,0xd43d0febda69deb1,0x1ff41fda48162f4d,0xeba51f1a48d1d495,0x171454545454b51f,0xb17262f10171bb17,0x202125624d962714,0x139c51f621670f21,0x125626c80f2c9212,0x9212a92f0f202a92,0x1fa921770f362f2a,0x92d80fa921a939d5,0x401a48421252a92a,0xf0e51f4d51f0c51f,0x421f401a462f4f51,0x1f0061f41a4921f0,0x84861dc1d4040416,0xe274740747484840,0x408eeed710f9edb5,0xdc5ee2d562f4902d,0x5e361f261f02d55e,0x748b1d4201f101fc,0x1f321feede3d021f,0x2f1df1d435e25e46,0x524390f24c24c05d,0x2748a1d4530dd2d2,0x61f151f24748d5e4,0xc14ce4d132da1d45,0x416a81826a690f14,0x6a00d1662f5416a1,0xe13ad31c9d6ad2d2,0x5e6ae5e23e283e63,0xa56a32ccd6a0ed1f,0x56a156a16a16a16,0xc24c62e2126aced5,0xa22928c229762f24,0xd862fc5d522926,0x8c29d0f29d2d2292,0x87e6a257e292bd0f,0xf661fbc0f2c0f2,0x1f951f292110f29f,0x29526a229528c276,0xf2292efedfec5d52,0x494c20d493bd5561,0x5e600d49407d494c,0x2d74848bd630d498,0x1d4c2e549582d497,0xbd52e54754854495,0x11fe21f732db1d43,0x75962f7d11f7d0fa,0x1f36e9e7e510f375,0xe3fd85d24d85d660,0x1f1961f3861fe985,0x2fca3ca3cab61fa6,0x337d63c62fb62fa6,0xfe93e9eae0bd62f,0xe62fe93e93f40fc4,0x1e91e98f62f3e934,0x2fe916e94072f1e9,0xe9361f261f3e9717,0xb456e9e2d6501fca,0x31d4bf0f861f4940,0xf961f10b840b40b,0x871710b80b41d8cf,0x72f1691691691f2d,0x9f2d1690697965e2,0x6979a31f16916916,1]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x8 : List (List Nat) := decS stop_W 32 [0x23598a4d51042378,0x51042359894d5104,0xc6d61042370d6a4d,0x650423b9ab710423,0x104238b2d7104238,0x1932b75102193097,0x97e9104232b75102,0x1042379751021937,0xba8510423095c8e9,0x10423b3851042309,0xca7e9510430a7e95,0x102339797e951043,0x423ab80b51042375,0x78e95104237e9510,0x42a6d378510429a3,0x98510429a3598510,0x423cc851042a6d35,0xe95104230c8e9510,0x3b988510423b9998,0x510423896a851042,0x51049423b98]
set_option maxHeartbeats 0 in
theorem stop_I8x8 : LevelN true stop_T 8 stop_D8x8 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 687 [0x5e372f309309303d,0x1f30903d30900907,0x3093090251f090c6,0x99791991991f2d0b,0x9f2d1572f472f990,0x3d19979b31f19919,0x72f1901923193190,0x2351f1903d3772f6,0x72f494490b319319,0x49bb0f1a484972f8,0x84ead04944944c0f,0xb040404e31f04074,0x40b45424d75d4940,0xdaf0f42e32e75d13,0x394ca89cac5e1330,0x1f910fcbb3d4a0f4,0xa9a0f39e61fc3dd6,0x439447d394dacb1d,0xdd478d106e5ad439,0xda1da1da13914dde,0xd89da6d391391da1,0x1315101da116e6ad,0xe0f521f13913b0f0,0x39139d8df61f17bc,0xd126e7bbdd82eb6d,0x3032c071f30fdd88,0x99861e03a4b0f01,0x4d997a4903a01999,0xe0f0d9019991999f,0x1f0990171f650f28,0xe700f2371f271fd6,0x3a72f0181e35a32b,0xf137b35ac72fb72f,0x99e0f171f471f2a0,0x960f37ba8e571f3d,0x3893dd03ee60fdae,0x893d6d89fa389389,0xe303013890308903,0x84e3030134ca0f74,0x931a3a93ea38da0f,0x71f3a9de0f621f33,0xf7d3a9eaa9eaa916,0xdcfd336ea93cda2e,0x1d0f12ed8964d1ac,0x89189b0d771f1518,0x41f0895893890890,0x1013102989060891,0x93913d18b0d1510,0x93590939093909ac,0x991e390913d39095,0x9ac09ac09ac09ac0,0x9232092093908d0,0x9209871f2392092,0x3d1913d092092092,0x5935919391939192,0x3d1923d1913d3919,0x30e1923d1923d192,0x2192192321921939,0x9192192192192523,0x9fa799a799a799a7,0x9fa799a799a799a7,0x971ff93f919a7917,0xf989f91af989f989,0x89f91f989f989f91,0x9c9f9dcd1af989f9,0x22928229a71f2f98,0x229f929f9229fc27,0x22956e46e202090d,0xc4922d549ca4944e,0xc4790fca25d5ca5f,0x5d426de5de60ca6f,0x1f5cae1d4490f491,0x4845940f49ca49b7,0xe1d4fbdcaaad66e7,0x96432d2444eca04e,0xc71f3656e9d72f6e,0x365780f6631f0e96,0xe9639e71fd71f639,0x6e9596e9636bbe96,0x59629fd698de9f4e,0x20202b9f71f259c9,0x22d4247248a5e76e,320098]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x9 : List (List Nat) := decS stop_W 32 [0x2376a85104a42388,0x85104237f0d85104,0x59f0d8510423596a,0x1042389797510423,0x9a38985104921937,0xea71602339651042,0x9510237a7e951023,0x939975102193b97e,0x9751021938751021,0x23399975102339b,0x236a851023398751,0x75104234c7e95104,0x423c9d7510423b9d,0x238510fd04237510,0x102942380b510294,0x9851005d4237e95,0x230915d851bb0423,0xc851602942385104,0x42370c85104237c,0x985101fd42359851,0x510423b97]
set_option maxHeartbeats 0 in
theorem stop_I8x9 : LevelN true stop_T 8 stop_D8x9 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 902 [0x12b12b12b02b12b1,0xb52b12b52b12b62b,0xe72f0900960e2b12,0x9081f39093955e,0x1f209181f309331f,0x3590939093933da5,0xa1e390933d390959,0xf72f0900939e8d09,0x4909281f0094986e,0xd49094909390943d,0x9093918d09490943,0x190182f082f19094,0x381f319431f01939,0x39193933db51f219,0x1933d39195935919,0x382f282f193939d,0xd4919481f0194919,0xf49194919391943,0x940e1943d49195e5,0xd323503b01949193,0xb0581f232d4d30d5,0xcfd88dd5dc41f03,0xa3ed5d0f4ed5d05e,0x1dae9dc01faa0dad,0x6e56d126db70fda,0x8da1daf0ec6daa16,0xdda76e6cdd681fda,0x1f781f63936e3e8d,0xe9686e968686e988,0x596e96e9636bbe96,0xfde96e96e905e6e9,0xeb48d1c41c47fd6d,0xc5dd44d0febba50e,0x71d4761f051fba41,0xea0f94e101030131,0xa0fa4e1010301314,0xf791791c3d7914f,0x981fda79c1d48419,0x8b01f4da740f1791,0x8426e7916e5ad479,0xaa31446e7976ec1d,0xfde6d313541f1291,0xedb8d146e29ddd8,0x84142de451f14184,0xd6b4d1d14c8de3e1,0x61d4290f6b36b3c4,0x840f36b3a81fba6b,0x6ad46b96e496e4ba,0x61d496e436e6ba6e,0x293b6e3456e6ba5e,0x6e291641f3293aa3,0x96cd6fd329b6e29b,0x83434ccdefd356e2,0x383434343de551f3,0x89471d34ffdf3e34,0x95389389531f0893,0x936dd89482f38938,0x2f439438959301e8,0x2fd9682f0d955e58,0x43945d935882f478,0x39cc0f4394081f39,0x433934c71f3170f4,0x4871f3434982f303,0x14141086e1394143,0x40404141439311f4,0xfc21fa21f4049050,0x121f3e11fc81fb81,0x33e0a82f4e0f1e0f,0x8893893895ee420f,0x89789f989f989889,0xfb9030f2edb5e897,0xe89f31fb9354d130,0xb98908040f0d0fb5,0x8908992d540fd81f,0xf9895cd7dd054dbc,0xf989f9898089f989,0xf95b9230f0897089,0xe81f0b82fb93c30f,0x992d0fdd4e0b9089,0x86ec6e1aaa4090d8,0x1f281fd82fc82f49,0x9aa45c6eaa449448,0xa0f0d9cbd94c6e4,0x8e0471fd92d98bd9,0x8cbd94cbd98bd944,0xd9f81f0d907d94d9,0xf2d949d97a0d90,0xe82f0d9cbd949d96,0xcbd97ad97ad97ad9,0xf7ad97ad923a0fd9,0x97ad92cbb8ed9571,0x9091f81d65d7484d,0x1db94f2e191f81db,0xdb947b948b9453e8,0x1fb92b949bcb0d92,0xfb9000d2dd771fd8,0xd4eb9242bd1bd8b0,0x796979b1db94ced,0x97969d6e79079179,0xc969079697969796,0x7969bad796979179,0x969096909697969,0x9291f69f82f0969,0xd53d096909690969,0xc91c969169096950,0xcad50d6953d50d69,0x1790799979690969,0x9799979c91799979,0x2029979997999799,0xa92824a20249092f,0x90f24924a25d24a2,0x2023a2a94a24a390,0xfbd24a36e26e20]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x10 : List (List Nat) := decS stop_W 32 [0x39985133d0494238,0x423cc8985133d042,0x985fb10494238510,0x230c8985fb104239,0x7a861023ea865104,0x7a8510423a971023,0xd510423751049423,0x598510423cc598d9,0xc51042375104230c,0x309751049423098d,0xc816042309756042,0x4239c7510494239,0x9423716042379756,0x7e910423997e9104,0x99d237a7e9104238,0xe9d8510427597510,0x104237c985104237,0x4235987104237875,0xb397510230939710,0x10423b3898510232,5]
set_option maxHeartbeats 0 in
theorem stop_I8x10 : LevelN true stop_T 8 stop_D8x10 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 917 [0xa2120a2aa061f0a2,0x26aaa26a20a20a20,0x26a26a26a3161f6a,0x391f79e6e791796a,0xe979bb79e979bbe9,0xe979e979e979c979,0x2ae9c979e979e979,0x16a80fe70f1c92a6,0x1f62a6162a1a62a6,0x831f192f62a6549,0xc9f91f9bbe65664e,0x92ff929f91f929f9,0xf929f91f929f9292,0x95f929b3ef90931f,0xd1c91ac98a1ac91f,0xfa8a691f591fc950,0xac98a1c98a1ac98a,0xac9791f8afa8ac98,0xdadc9fa8ac98ac98,0xb48ac3ec98ac98a,0xbd0d4df0fa61f494,0xfb61f4970b740b40,0xc8b70b70be0d7ef0,0xad91ad99c8d98cb9,0x9c8b3a55d45d9c1,0xf49492f392f5d98b,0x5792f692f49d9592,0xccb0891fe61f9c8b,0xcd99cd99ccb9ccb9,0x8b0e2ed2ed99cd99,0x91fb91fa91f991f0,0xf9cd91fed0fd60fc,0xa10a10a10a3bee91,0x10a5460f10a10a10,0xa10a10a10a10aaa,0x1310ac91c90a10a1,0x997918892f711f10,0xc917999799979079,0x9979997999799979,0xd53d991999799979,0x1c91950d19991950,0x1f193919991999c9,0x99199919991999f9,0x98e1991953d50d19,0x92f10a1fd9cd0f13,0x61512c12cfd0f109,0xf7ad97a59c959359,0x81f83d31eb92fa92,0x1fa91fae0fc10f0f,0xe06e3b616d3b7ab9,0x7a37a4d97a437a95,0x3e7a02a1f1a1f7a4,0xabe0f27a0f47484d,0x410d3dd850f7a5a7,0x9cdedd45a7aa7d5a,0xa74747a47a87a848,0xe5eb4e7a07a47a77,0x1fd10fd944d6a0f4,0xd03e5ad91f05d37,0x474845a42d0f97d2,0x5e1dd4661fe41f7a,0x646a0dc963b651dd,0xf6f21f065c64c92f,0x4964763b63b5cf60,0x45a465c603a1f646,0xc45c45a4e0e5c45c,0x3a9f5ec4e5c05c45,0x2e4d3a97372a9838,0x3504d3f0f95d821f,0xd1e5aa93a910d20d,0x95a93a93acdfdda9,0x953e505a95a94a2a,0x520e8ddf6e0352a,0xef6e05001ef6e54e,0x1f04a1f5050dcd64,0x1352fd3035b0f5a,0xa0fd138357de322e,0xa3842e32e35ca89c,0xc07171ea7ea7ea7e,0x1d11de5db0e07e02,0xde5d233de5d13d00,0x2f2d53da2de5d043,0x7963d62d03db2d20,0x9796917969d6e791,0x9179c96907969796,0x9697969d90f79697,0x91b6915e0d92f697,0x208b0e92f0969096,0x6900901b0690249,0x90ff0d8de300f069,0x36a1fcb0fc8e49ee,0xf27d0a2f3f92fca,0xfca309693090b61,0x963d0b5a42d72dff,0x6a1f0b0969ca0930,0x63d0b200fca09e3d,0x9309358d29d09d7d,0xf1a2f3ca25e69ca0,0x9993190b37dca2a2,0x5a52d82d001fca31,0xb19991931963d0b,0xb8a1f7a1f19f3dca,0x31935fd79d1963d0,0x394ca35e99199919,0xcba3d5a0f3943a2f,0x9891fc4d271fa10f,0xd394bacb3baaa0f3,0x395e6ad439439457,0xea3ba35dd9cd4bfd,0xc9eac9eac9eac913,0xa3ba3ba31a3393ea,0x3a6e62cd92e3ba3b,0x99a1f059390593ba,0x591a598a59395935,0xa590590598a0598a,0x590598a590f6d598,138]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x11 : List (List Nat) := decS stop_W 32 [0x1041c3680d104236,0x430a89751043ec65,0x975104230a898510,0xb042359851043ca8,0x9851042309b98518,0x4230988510423099,0x985104239c998510,0x423b0d75104232bb,0xa38510423f9d7510,0x4232fd7e9510429,0x423851043fd23751,0x10423998540d1049,0x36510423b1d7540d,0x7d10423612d1042,0x23b9851042389ab8,0x10423b2d792d5104,0x423998510423d975,0x975104269654fd10,0x51045fd365104236,0xad35985104236fd7,5309472]
set_option maxHeartbeats 0 in
theorem stop_I8x11 : LevelN true stop_T 8 stop_D8x11 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 820 [0x4381f49181f1a484,0x2f45a2f494a2f449,0xf91faa1f291f1a6a,0x41a4abeaa1f9b0f4,0xf791f7f0f971fdee,0x11f9f0f911f1a7a2,0x1a8a0393045454c,0xa0bb8a01aba1f039,0xa901ffa05b841f08,0x5b8a05b8a0a01f8,0xca1f038a38ad9d5b,0x8a38a1a8a08a38a,0x8a38a3b4d8afa8a3,0xa3afd68d8a38afa3,0x8a2ffa08a3038a38,0x808f0ffada1f02c0,0xfa0fa0fa09b941f0,0x90991b07e04ad9b0,0xf480f0990990199,0xb991b99a50f99ed5,0xf24920991999191,0x3a03a03a07a1f5c,0xd9047a49040461e,0x40425d0a1f2991f,0x938ad66e4d5e2404,0x3b171eaa2f39a2fd,0x329341f241f38293,0x32977d3c91f084d1,0x15a15ae5e23e3030,0x5a711de01781e15a,0xe91f15de10fa4d71,0x17c7d151d9157ad1,0x51d17d0e1d3e66e7,0x293293ba2f293297,0x93293441f2932963,0x3295329329031f02,0x2f5e329303029329,0x59c9596252024920,0xf424748202023a2,0x94aad26a6e16e231,0x5da2f35ca2f43943,0x439439d7e417e394,0x504043940403d9e,0x404ede0401a40403,0x389ec89ec8938940,0x89310e89ec389389,0x7038959354e89ec3,0x49070707503c070,0x1f63bdbe07171717,0x96aa6aa67976aae5,0x6060a71f60e80f6c,0xf71f2292292ead65,0x921293f51f293ebe,0x23252292292f80f2,0x95fa2f48b3aea2f4,0x27e8b45d90b2f49d,0x7484a70ffbe048b4,0xde4494fa1f49ea1f,0x2f0b1f748402e494,0x64545454541b1f1b,0x2e606a0dc960e81f,0x46862b1f068b0650,0x29f9260606064676,0x981f25201ed229f9,0xf22922972298a81f,0x1b0d01312fc29b71,0xe631e2b2f30d1013,0xa0a86860a3b2f637,0x2d0a494b2f2a60a2,0xae0a58c2d570d682,0xf0a060f2a0a8ae64,0x1a1fb7e97e37e260,0xa537e3a1f0a2a1f,0x701f60a6851f681f,0x491f0a2a0a2a570f,0xd2ce0a4ed3ed5fee,0x121212c2d4a1f522,0x252121213180d212,0x7b2f7c06b2f5b2f1,0xab2f9b2f08b2f7c0,0xf09e7c5cb2fbb2f,0x71f881f7c09a1f35,0xf5f0f7c391f07c5e,0x1f52b1f0041f5691,0xa03c7c087c01a03b,0xa1fca1f0508c0e01,0xf0651f7c0da1f7cb,0xc51fea60f751f560,0xf7c781f0250ff8e7,0x5591f4f0f7c05d71,0x5401adb2f44b1f50,0x4907075049070454,0x3019019019319070,0x9e19231901901959,0x19391908]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x12 : List (List Nat) := decS stop_W 23 [0x9b04237518b04237,0x8987104238999751,0x75102923ea710423,0x29237a7516023ea,0x724d85160237a751,0x8510423c97510423,0x23b378510423717d,0xd75104237ab85104,0x423b35985104231a,0x3651042359ab8510,0x1042327d781d1042,0x235a75104237fd75,0xa751042334d75104,0x104232ad75104232,5]
set_option maxHeartbeats 0 in
theorem stop_I8x12 : LevelN true stop_T 8 stop_D8x12 := levelStep_fast (nl := 1208) (nx := stop_X7) (decH stop_P8 681 [0xb0b50fa9e1907e3a,0xb191b191b191b191,0x1999199919990191,0x90193a193a991999,0x2f5eb2f580fa7e01,0x11f51c2f0c2f49fb,0xa8a1f680f196c0fb,0x2671ff61f4ab90f5,0xc2f4ac0d2c2f34a3,0x14a14a1214a321a3,0xa3c5c2f11a4c2f4a,0xe0f06c2f2043e214,0xa5a1581f071f24a3,0xf04acbdbbd14a5a4,0x350f5d3235a1f7c2,0xdd41f0741f23214d,0xdf5d7fd0efdb8df5,0x2f50c3eb3ef5d09f,0x14d1e9890fd4d38c,0x4b1f530b355bd6ca,0xe954e95e93833b1f,0xe9e2d5e953415e97,0xca93e73e14ad3d9d,0x93ffdc8de93e9d0e,0xca1fde9cae91e93e,0x1ffbc20f043a43a4,0x4fbc31f530f49b8,0x9c2ffb45a4aed70e,0xcefb0fb4bbfb45a4,0xd0dfb463e94efb45,0x1f4bd20f073a73a7,0x74bd31f630f49c8,0xac2f4b75a7bed90e,0xce4b04b7bb4b75a7,0xe0d4b783ea4e4b76,0x9300917e0093009,0x90305909009023,0x93909039e09c90f,0xd0969091b09b5d3a,0xc2f5bc2f08b55d45,0x93a5ec2fdc2f49c,0xb091b091b0a3db3d,0x3a69096909690091,0xd65d84d83d009009,0x93a0e3da4d0944,0xfc2f49093a00927e,0x600900900d2f209,0x9009f90f0099de,0x5909009009309009,0x9abd009017e09030,0x3909086d09230900,0x7e0090093a009009,0xf209ea1f49090092,0x934d0600900900b1,0x1310911e009ecd00,0x95d1013101d2f180,0x5930190190193190,0x96d192319019019,0x90190193a0193919,0x901b1f219fa1f491,0x190196760f01901,0xf492d2f40b41921e,0xe73d773d7e0e43d2,0x773d7535d15797e6,0xe773d773d7d6ee6e,0x71065e13c17791ae,0x9b5d3a7171717171,0x3a03a199919991b9,0xf6d2f495d2f54d2f,0xf99e1e15e3a57d2,0x91b991b991b3ee22,0x99919991999191b9,0xffc0f0990993a991,0x440f999fe091ff30,0x1f01812e0131461f,0x4a55af01f1013121,0x4ac0d9d2f31a8d2f,0x1abd2f4a3cad2fa9,0x3cd2f2020fad2a92,0x5a5f1e811f5a4a5a,0x34a34a38ee820f4a,0x91f4a34a24a24aa9,0x75e171c2e5e01f21,0x171717c61f1710]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := (((stop_D8x0 ++ (stop_D8x1 ++ stop_D8x2)) ++ (stop_D8x3 ++ (stop_D8x4 ++ stop_D8x5))) ++ ((stop_D8x6 ++ (stop_D8x7 ++ stop_D8x8)) ++ ((stop_D8x9 ++ stop_D8x10) ++ (stop_D8x11 ++ stop_D8x12))))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append (LevelN_append stop_I8x0 (LevelN_append stop_I8x1 stop_I8x2)) (LevelN_append stop_I8x3 (LevelN_append stop_I8x4 stop_I8x5))) (LevelN_append (LevelN_append stop_I8x6 (LevelN_append stop_I8x7 stop_I8x8)) (LevelN_append (LevelN_append stop_I8x9 stop_I8x10) (LevelN_append stop_I8x11 stop_I8x12))))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 407 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[12,7,11,8,13,3,4,29,23,16,38,1,43,5,58,54],[62,125,34,131,134,181,255,431,63,159,527,436,282,172,530,373],[302,562,297,220,307,579,583,44,120,78,271,193,277,535,536,460],[338,379,234,488,422,275,489,272,235,482,490,267,273,196,197,450],[451,453,190,337,253,485,480,249,486,195,254,424,487,266,298,194],[413,202,207,349,352,545,211,229,549,505,447,473,470,261,433,471],[365,206,203,208,283,515,284,188,189,520,523,199,200,368,292,506],[236,509,237,224,339,555,223,526,363,463,204,209,350,353,299,304],[546,548,280,281,269,270,507,358,510,360,258,556,294,572,434,366],[205,210,351,354,300,305,547,214,233,259,528,573,110,348,301,306],[213,393,395,342,343,186,187,333,335,522,246,247,241,448,286,192],[344,288,377,289,345,521,212,378,238,524,230,279,382,198,328,404],[329,346,427,291,452,318,231,232,383,376,215,405,216,347,428,239],[454,479,525,411,219,332,103,334,369,359,439,440,512,513,533,534],[432,574,483,420,575,576,484,421,577,475,477,491,472,476,478,464],[466,552,481,465,467,398,400,385,388,497,412,501,399,401,386,389],[375,226,441,443,458,459,457,468,469,462,442,444,581,584,537,502],[517,508,503,104,518,511,541,542,543,582,585,560,374,312,331,554],[314,561,323,260,295,563,315,564,262,414,316,263,418,474,227,317],[327,419,310,430,217,340,370,362,341,325,416,435,251,384,285,319],[499,252,455,355,514,320,274,519,456,500,265,402,290,586,336,403],[356,248,330,394,396,357,423,276,571,293,221,429,313,242,222,446],[311,408,240,201,218,445,250,191,367,438,449,364,381,296,529,264],[426,492,495,406,309,538,425,494,397,498,493,407,390,391,392,589],[256,496,461,257,410,591,540,437,326,225,588,409,553,590,380,324],[243,592,417,568,550,268,551,308,587,321,539,371,372,557,322,558],[559,566,565,567,361,415,578,531,532,580,244,245,516,228,569,504],[387,544,570,303,287,278]]
def stop_D9x0 : List (List Nat) := decS stop_W 32 [0x5102193651023396,0x423b9751042396d7,0x3997510494237510,0x3d75104238751042,0x133d042375104232,0x104237a716042365,0x4239c75104230975,0x37975104232b7510,0x7540d10423751042,0x610423865fb10423,0x7510237a651023ea,0x423f0d75104236a,0xa6d37510429a3751,0x3751029423751042,0x94d5104237516042,0x5104237e95104237,0x43d7510423b37a4d,0x510423cc7510423]
set_option maxHeartbeats 0 in
theorem stop_I9x0 : LevelN true stop_T 9 stop_D9x0 := levelStep_fast (nl := 407) (nx := stop_X8) (decH stop_P9 1238 [0x934b3b092b1b6a8,0xbbab39b8b7b86b5b,0x992c1c0cfbebdbcb,0x36c5c094c3c193dd,0x19991999198c7c09,0xdfcecdccc3bcac9c,0x7040d30d20d10d00,0xd08026dd5dd4dd0,0x7a6020202060d295,0xd910160307dd6767,0x8a69dd8dd2670de9,0xd1090d3680d02add,0xd0d0dc0d6b0d0a0,0x36abcc001df0d6e,0xde9d901010601303,0x51d41d31d621d11,0x1d6991d81d71d61d,0xd1dc1df9b1d69f9a,0xdf1df9e1dbdd2f92,0x2692bbdc69212d02,0x52d42d32d6922d24,0x2d72d62d69269242,0xb2dcdd23a2d292d8,0x5f2de2d21dd2dc2d,0x5450a54ddd57579a,0xdaa520a29454290a,0x3d1a50edfdd353ed,0xd43d33d2923d13d0,0xa5fc83d73d63d53,0x95c3db3da3d93ddb,0x14d04df3de3dd3d2,0x4d21a5231d34d24d,0xd579ba5264d554d4,0x2edaa5101503501e,0x74d025ed4ed8a3ed,0xb4d5a4d094d184d5,0x4d579e4d50d4dc4d,0x3505051c30d079f,0xd05d015012010135,0x5d264d15d5f2d261,0xed6ed135d203a2a2,0xd55d013145d28ed7,0x802121275d165d35,0x95d685d0709ed60,0x20d3d662d0808aed,0xd10b5d339a5dbed0,0x92f5de5d39d5d0c5,0x3926d016d06dced3,0xd0ded303030c20d0,0xfd1fed0101013ee,0xa51d036d2fd1fd20,0xfd4fd3fd0746d3a2,0x8080808070807025,0x101009056d29c1d0,0x7a9fd8fd7fdca6fd,0xfddfd2cfd7bfdafd,0x7066d7000ebaffde,0x90090090094b6c0,0xd86d76d01010101,0xa6d73d96d02dd0dc,0xdd4d16dc6d06db6d,0x30e20e10e1775dd6,0xde0d1717150e240e,0x6d07df6d83de6d12,0xe24a242424a2722,0xb7c4a2780e2370e6,0x4a247d37d27d17d5,0x87d277d67d57d85d,0x5e4db7df0da7d97d,0xa5c945429c945c94,0xac0eb0edaa0e90e9,0x7d7f0ee0e353d0eb,0xde7dd7d6b8cc972c,0x8d18d95dc9508df7,0xd68d58d48d2538d2,0x4d598d88d278d501,0x1e01e86d1601312f,0x921e158d697d7171,0x2db8da8d31e19911,0x1e51e141e2124d6c,0xe3e8dd8dc8d48436,0x3843428d67dd8d71,0xdf3df8d82d91e81e,0xd1ec1eb1e4a1e209,0x2ef1e101030e1e79,0x9d45d3a2a22e12e0,0x49d039d1029d3791,0xd0790d6d69d59d79,0x1d79d01013032c40,0xb1da0d189d878787,0xdc5db9da9d33d99d,0x42e32e6a08739d94,0x808080772e62e52e,0xdd9dd1db0d0c9d80,0x9da4dd5df9de9d43,0xe3a2e92e482e3094,0xd484343d2e2c2eb2,0x8d0947d31ad090a,0xc3d2ad52d343ac43,0x903ef2ee2e1713ad,0x915ad494ad411911,0x3124921191198b14,0x7d37ad096ad48434,0x4343434343f7d093,0xadb3d8ad42d3437b,0x9aad411913e10919,0x21233e23e121bad0,0x9d10dad3eacad121,0xe53eca43eeac9d08,0x7dea076dfadead63,0x30303039bbc048d8,0x101010101013030,0x3e83e273eb8de9d9,0x9d9a8d0b3eaaa3e9,0x2bd1bd14d0bdb2de,0xd3393bd79d05d36d,0x5bd39f9d0b9d104b,0xc6db6dc3e23926bd,0xd098d23923907d0,0x3e20219232303fb1,0x3e2020101202320d,0xef3e21202029921e,0x54d7bd241d02bd04,0x99bd0803a2a208bd,0x80807014e490abd4,0xbd5834e24e024920,0x6d9d29599d89cbdb,0x44e78db7d5e6d96d,0x56dbdcbec897da57,0x68954589542ad8ad,0x58925fbdf8d89ebd,0xd20cd60bd4298954,0x4e215d57bd21a5e2,0x2d5374e8a53564e5,0x12cd491cd01311aa,0x94e1249217184e49,0x4e10946d8bd12a4e,0x7d14cd093cd4119b,0xc12c4e1091d7d091,0x93ddbd22d1191199,0x12e4e119d4e175cd,0x191e7d627d164119,0xf4e0fa01a3d632d1,0xcdfa6cd080205e08,0xd0808018dfa57d07,0x8cde3debd72]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_D9x1 : List (List Nat) := decS stop_W 8 [0x10430a65104230c7,0x43ca65104230a75,0x23897510423ab751,0x3597510423775104,331842]
set_option maxHeartbeats 0 in
theorem stop_I9x1 : LevelN true stop_T 9 stop_D9x1 := levelStep_fast (nl := 407) (nx := stop_X8) (decH stop_P9 312 [0x14141415e1814141,0x7d1bcdacd9cd4814,0xfbd92d14138dacd7,0x35e25e1197ccd04d,0x1417109109109109,0xd91d80d1cad41414,0x4da5d3bddcd13dbb,0x91096a1810919d7,0x91b3c10918091091,0xd581d10910910910,0xd90d3dad878781ec,0x5d4bdfcd23dcbda1,0x70d45e10b29d84db,0xdd013175e265e55e,0x168d0ba7d11dd0b0,0x22dd34d0cdd2d11d,0x5e42195995e85e27,0x303d299592b5e42a,0x6fcd59dcdecdc5e2,0xda6de9d56d6a9d59,0x5cdeb00d5988d2f6,0x8cd65923ad9ad596,0x2dd61bd2ccd09d59,0xa94d5e5a725d44d2,0xaf5e7a9e5e46a946,0xe6226e16e606e36c,0x7d66d5a729a46e36,0x6ada963cd2b4ca9c,0xda96cd64adaad0ad,0xd6ead50d9bd9cdc8,0xcde5d5bd53de1d0d,0x94675a55d59db4d1,0x7b946466eb9456eb,0x696e86e36376e7a6,0xa72c6eda6b6ea6e2,0x7adb964cd3b5cb95,0xdb97cd65adbad1ad,0xd6fad60dabdbcde8,0xcdf5d6bd63df1d1d,0x65d69dc4d2]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_D9 : List (List Nat) := (stop_D9x0 ++ stop_D9x1)
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := (LevelN_append stop_I9x0 stop_I9x1)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 40 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[23,29,220,219,221,204,196,205,224,225,197,198,199,200,187,186],[215,216,208,206,209,207,194,217,202,218,212,188,210,201,222,189],[190,213,191,223,211,195,214,192,203,193]]
def stop_D10 : List (List Nat) := decS stop_W 1 [84951606]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 40) (nx := stop_X9) (decH stop_P10 45 [0x9190987615014032,0x9989796959049392,0x1a0af9e9d9c9b9a9,0x9a8a7a6a5a4a3a2a,0xbfaeadacabaaa]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 6196773868999957760
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [11]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 9) (p2 := 11) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130477__k13
theorem PEqualNP.Outside.V_meta_130477__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196773868999957760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196773868999957760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130477__k13.upper, PEqualNP.Outside.V_meta_130477__k13.lower⟩
