import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130307__k13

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

def s1_T : Nat := 0x9898989898989898
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16,128]
def s1_QM : List Nat := [1,2,4,32,64]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0xfafafafafafafafa,0x5050505050505050,0x3232323232323232,0x5454545454545454]]
def s1_P1 : List (List Nat) := []
def s1_D1 : List (List Nat) := decS s1_W 2 [1581170]
set_option maxHeartbeats 0 in
theorem s1_I1 : LevelN true s1_T 1 s1_D1 := levelStep_fast (nl := 0) (nx := []) (decH s1_P1 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_X1 := toC16 s1_D1
set_option maxHeartbeats 0 in
theorem s1_N1 : 2 = s1_D1.length := by decide +kernel
def s1_P2 : List (List Nat) := [[1,0]]
def s1_D2 : List (List Nat) := decS s1_W 4 [0x1063510310433103]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 2) (nx := s1_X1) (decH s1_P2 2 [16]) s1_cfg s1_I1 s1_N1 rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 4 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[2,3,0,1]]
def s1_D3 : List (List Nat) := decS s1_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 4) (nx := s1_X2) (decH s1_P3 4 [12816]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0x606060606060606
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8,16,32,64,128]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c]]
def s2_P1 : List (List Nat) := []
def s2_D1 : List (List Nat) := decS s2_W 2 [5514802]
set_option maxHeartbeats 0 in
theorem s2_I1 : LevelN true s2_T 1 s2_D1 := levelStep_fast (nl := 0) (nx := []) (decH s2_P1 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_X1 := toC16 s2_D1
set_option maxHeartbeats 0 in
theorem s2_N1 : 2 = s2_D1.length := by decide +kernel
def s2_P2 : List (List Nat) := [[1,0]]
def s2_D2 : List (List Nat) := decS s2_W 4 [0x163501340230233]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 2) (nx := s2_X1) (decH s2_P2 3 [1]) s2_cfg s2_I1 s2_N1 rfl (by decide +kernel)
def s2_X2 := toC16 s2_D2
set_option maxHeartbeats 0 in
theorem s2_N2 : 4 = s2_D2.length := by decide +kernel
def s2_P3 : List (List Nat) := [[1,0,2,3]]
def s2_D3 : List (List Nat) := decS s2_W 1 [531]
set_option maxHeartbeats 0 in
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep_fast (nl := 4) (nx := s2_X2) (decH s2_P3 4 [12816]) s2_cfg s2_I2 s2_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_I3 (by decide +kernel)
def s3_T : Nat := 0xacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P2 : List (List Nat) := []
def s3_D2 : List (List Nat) := decS s3_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s3_I2 : LevelN true s3_T 2 s3_D2 := levelStep_fast (nl := 0) (nx := []) (decH s3_P2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_I2 (by decide +kernel)
def s4_T : Nat := 0xead8ead8ead8ead8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,3,1],true),(0xff00ff00ff00ff,3,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem s4_y0 : SliceProp true s4_R s4_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_y1 : SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,4,[0,3,1],true) := mkSlice (w := 4) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_y2 : SliceProp true s4_R s4_T (0xff00ff00ff00ff,3,[1,2,0],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_y0,s4_y1,s4_y2,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(0,[(3,0,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,64,128,512,2048,8192,16384,32768]
def s4_QM : List Nat := [1,2,4,32,256,1024,4096]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaa00aa00aa00aa,0x5050505050505050,0xffaaffaaffaaffaa,0xf050f050f050f050,0x3322332233223322]]
def s4_P3 : List (List Nat) := []
def s4_D3 : List (List Nat) := decS s4_W 2 [0x1308417204]
set_option maxHeartbeats 0 in
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := levelStep_fast (nl := 0) (nx := []) (decH s4_P3 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_X3 := toC16 s4_D3
set_option maxHeartbeats 0 in
theorem s4_N3 : 2 = s4_D3.length := by decide +kernel
def s4_P4 : List (List Nat) := [[0,4,3,5]]
def s4_D4 : List (List Nat) := decS s4_W 3 [0x1320512054132045,6]
set_option maxHeartbeats 0 in
theorem s4_I4 : LevelN true s4_T 4 s4_D4 := levelStep_fast (nl := 2) (nx := s4_X3) (decH s4_P4 4 [12816]) s4_cfg s4_I3 s4_N3 rfl (by decide +kernel)
def s4_X4 := toC16 s4_D4
set_option maxHeartbeats 0 in
theorem s4_N4 : 3 = s4_D4.length := by decide +kernel
def s4_P5 : List (List Nat) := [[0,2,5,1,6,4]]
def s4_D5 : List (List Nat) := decS s4_W 1 [78340]
set_option maxHeartbeats 0 in
theorem s4_I5 : LevelN true s4_T 5 s4_D5 := levelStep_fast (nl := 3) (nx := s4_X4) (decH s4_P5 9 [0x10543201]) s4_cfg s4_I4 s4_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_I5 (by decide +kernel)
def s5_T : Nat := 0x8282828282828282
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,128]
def s5_QM : List Nat := [1,4,8,16,32,64]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0x8888888888888888,0x2222222222222222]]
def s5_P1 : List (List Nat) := []
def s5_D1 : List (List Nat) := decS s5_W 2 [5514082]
set_option maxHeartbeats 0 in
theorem s5_I1 : LevelN true s5_T 1 s5_D1 := levelStep_fast (nl := 0) (nx := []) (decH s5_P1 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_X1 := toC16 s5_D1
set_option maxHeartbeats 0 in
theorem s5_N1 : 2 = s5_D1.length := by decide +kernel
def s5_P2 : List (List Nat) := [[1,0]]
def s5_D2 : List (List Nat) := decS s5_W 4 [0x2063205310431033]
set_option maxHeartbeats 0 in
theorem s5_I2 : LevelN true s5_T 2 s5_D2 := levelStep_fast (nl := 2) (nx := s5_X1) (decH s5_P2 3 [1]) s5_cfg s5_I1 s5_N1 rfl (by decide +kernel)
def s5_X2 := toC16 s5_D2
set_option maxHeartbeats 0 in
theorem s5_N2 : 4 = s5_D2.length := by decide +kernel
def s5_P3 : List (List Nat) := [[2,3,0,1]]
def s5_D3 : List (List Nat) := decS s5_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := levelStep_fast (nl := 4) (nx := s5_X2) (decH s5_P3 4 [12816]) s5_cfg s5_I2 s5_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_I3 (by decide +kernel)
def s6_T : Nat := 0x1a1a1a1a1a1a1a1a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16]
def s6_QM : List Nat := [1,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xeaeaeaeaeaeaeaea,0xb0b0b0b0b0b0b0b0]]
def s6_P1 : List (List Nat) := []
def s6_D1 : List (List Nat) := decS s6_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s6_I1 : LevelN true s6_T 1 s6_D1 := levelStep_fast (nl := 0) (nx := []) (decH s6_P1 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_X1 := toC16 s6_D1
set_option maxHeartbeats 0 in
theorem s6_N1 : 2 = s6_D1.length := by decide +kernel
def s6_P2 : List (List Nat) := [[0,1]]
def s6_D2 : List (List Nat) := decS s6_W 4 [0x1063150310431303]
set_option maxHeartbeats 0 in
theorem s6_I2 : LevelN true s6_T 2 s6_D2 := levelStep_fast (nl := 2) (nx := s6_X1) (decH s6_P2 2 [16]) s6_cfg s6_I1 s6_N1 rfl (by decide +kernel)
def s6_X2 := toC16 s6_D2
set_option maxHeartbeats 0 in
theorem s6_N2 : 4 = s6_D2.length := by decide +kernel
def s6_P3 : List (List Nat) := [[2,3,0,1]]
def s6_D3 : List (List Nat) := decS s6_W 1 [4611]
set_option maxHeartbeats 0 in
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := levelStep_fast (nl := 4) (nx := s6_X2) (decH s6_P3 4 [12816]) s6_cfg s6_I2 s6_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_I3 (by decide +kernel)
def s7_T : Nat := 0x2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s7_P2 : List (List Nat) := []
def s7_D2 : List (List Nat) := decS s7_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s7_I2 : LevelN true s7_T 2 s7_D2 := levelStep_fast (nl := 0) (nx := []) (decH s7_P2 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_I2 (by decide +kernel)
def s8_T : Nat := 0xacdcacdcacdcacdc
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x3333333333333333,4,[2,0,3],false),(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true),(0x5555555555555555,3,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s8_y0 : SliceProp true s8_R s8_T (0x3333333333333333,4,[2,0,3],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_y1 : SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true) := mkSlice (w := 4) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_y2 : SliceProp true s8_R s8_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_y3 : SliceProp true s8_R s8_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s8_B s3_B s3_L (by decide +kernel)
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_y0,s8_y1,s8_y2,s8_y3,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,6,7,10,11,13,15],[0,1,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,64,128,1024,2048,8192,32768]
def s8_QM : List Nat := [1,2,32,256,512,4096,16384]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x5500550055005500]]
def s8_P4 : List (List Nat) := [[1]]
def s8_D4 : List (List Nat) := decS s8_W 1 [3280965]
set_option maxHeartbeats 0 in
theorem s8_I4 : LevelN true s8_T 4 s8_D4 := levelStep_fast (nl := 0) (nx := []) (decH s8_P4 1 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_X4 := toC16 s8_D4
set_option maxHeartbeats 0 in
theorem s8_N4 : 1 = s8_D4.length := by decide +kernel
def s8_P5 : List (List Nat) := [[3,2,0,1,4]]
def s8_D5 : List (List Nat) := decS s8_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s8_I5 : LevelN true s8_T 5 s8_D5 := levelStep_fast (nl := 1) (nx := s8_X4) (decH s8_P5 8 [17052161]) s8_cfg s8_I4 s8_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_I5 (by decide +kernel)
def s9_T : Nat := 0x1e1e1e1e1e1e1e1e
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16]
def s9_QM : List Nat := [1,32,64,128]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xeeeeeeeeeeeeeeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x2222222222222222,0x4444444444444444]]
def s9_P1 : List (List Nat) := []
def s9_D1 : List (List Nat) := decS s9_W 1 [18]
set_option maxHeartbeats 0 in
theorem s9_I1 : LevelN true s9_T 1 s9_D1 := levelStep_fast (nl := 0) (nx := []) (decH s9_P1 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_X1 := toC16 s9_D1
set_option maxHeartbeats 0 in
theorem s9_N1 : 1 = s9_D1.length := by decide +kernel
def s9_P2 : List (List Nat) := [[0]]
def s9_D2 : List (List Nat) := decS s9_W 5 [0x3034301230133012,37]
set_option maxHeartbeats 0 in
theorem s9_I2 : LevelN true s9_T 2 s9_D2 := levelStep_fast (nl := 1) (nx := s9_X1) (decH s9_P2 1 [0]) s9_cfg s9_I1 s9_N1 rfl (by decide +kernel)
def s9_X2 := toC16 s9_D2
set_option maxHeartbeats 0 in
theorem s9_N2 : 5 = s9_D2.length := by decide +kernel
def s9_P3 : List (List Nat) := [[2,1,0,3,4]]
def s9_D3 : List (List Nat) := decS s9_W 1 [803]
set_option maxHeartbeats 0 in
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := levelStep_fast (nl := 5) (nx := s9_X2) (decH s9_P3 5 [274960]) s9_cfg s9_I2 s9_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_I3 (by decide +kernel)
def s10_T : Nat := 0x35a035a035a035a
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x3333333333333333,4,[0,3,2],false),(0x5555555555555555,4,[2,1,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem s10_y0 : SliceProp true s10_R s10_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y1 : SliceProp true s10_R s10_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y2 : SliceProp true s10_R s10_T (0x5555555555555555,4,[2,1,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y3 : SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_y0,s10_y1,s10_y2,s10_y3,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[(1,0,1)]),(0,[]),(1,[]),(3,[]),(0,[(1,0,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,64,256,512]
def s10_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffaaffaaffaaffaa,0xfff0fff0fff0fff0,0xf000f000f000f00,0xafaaafaaafaaafaa]]
def s10_P3 : List (List Nat) := [[6,1]]
def s10_D3 : List (List Nat) := decS s10_W 3 [0x210744106454104]
set_option maxHeartbeats 0 in
theorem s10_I3 : LevelN true s10_T 3 s10_D3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P3 2 [16]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_X3 := toC16 s10_D3
set_option maxHeartbeats 0 in
theorem s10_N3 : 3 = s10_D3.length := by decide +kernel
def s10_P4 : List (List Nat) := [[5,8,7,3,1,9,0,10,2]]
def s10_D4 : List (List Nat) := decS s10_W 3 [0x1036542104521035,2]
set_option maxHeartbeats 0 in
theorem s10_I4 : LevelN true s10_T 4 s10_D4 := levelStep_fast (nl := 3) (nx := s10_X3) (decH s10_P4 16 [0x5837651040402321]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_X4 := toC16 s10_D4
set_option maxHeartbeats 0 in
theorem s10_N4 : 3 = s10_D4.length := by decide +kernel
def s10_P5 : List (List Nat) := [[2,0,9,3,4,8,10]]
def s10_D5 : List (List Nat) := decS s10_W 1 [135220]
set_option maxHeartbeats 0 in
theorem s10_I5 : LevelN true s10_T 5 s10_D5 := levelStep_fast (nl := 3) (nx := s10_X4) (decH s10_P5 9 [0x654030210]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_I5 (by decide +kernel)
def s11_T : Nat := 0x6a6a6a6a6a6a6a6a
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64]
def s11_QM : List Nat := [1,4,16,128]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c,0x3030303030303030]]
def s11_P1 : List (List Nat) := []
def s11_D1 : List (List Nat) := decS s11_W 1 [258]
set_option maxHeartbeats 0 in
theorem s11_I1 : LevelN true s11_T 1 s11_D1 := levelStep_fast (nl := 0) (nx := []) (decH s11_P1 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_X1 := toC16 s11_D1
set_option maxHeartbeats 0 in
theorem s11_N1 : 1 = s11_D1.length := by decide +kernel
def s11_P2 : List (List Nat) := [[0]]
def s11_D2 : List (List Nat) := decS s11_W 5 [0x3102305320433103,528]
set_option maxHeartbeats 0 in
theorem s11_I2 : LevelN true s11_T 2 s11_D2 := levelStep_fast (nl := 1) (nx := s11_X1) (decH s11_P2 1 [0]) s11_cfg s11_I1 s11_N1 rfl (by decide +kernel)
def s11_X2 := toC16 s11_D2
set_option maxHeartbeats 0 in
theorem s11_N2 : 5 = s11_D2.length := by decide +kernel
def s11_P3 : List (List Nat) := [[4,0,3,1,2]]
def s11_D3 : List (List Nat) := decS s11_W 1 [12803]
set_option maxHeartbeats 0 in
theorem s11_I3 : LevelN true s11_T 3 s11_D3 := levelStep_fast (nl := 5) (nx := s11_X2) (decH s11_P3 5 [274960]) s11_cfg s11_I2 s11_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_I3 (by decide +kernel)
def s12_T : Nat := 0x8782878287828782
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[2,0,1],true),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem s12_y0 : SliceProp true s12_R s12_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y1 : SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[2,0,1],true) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y2 : SliceProp true s12_R s12_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y3 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_y0,s12_y1,s12_y2,s12_y3,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(1,[(0,1,2)]),(3,[]),(0,[]),(0,[(0,0,1)]),(0,[(0,0,1),(2,0,2)]),(0,[(2,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,128,256,512,1024,32768]
def s12_QM : List Nat := [1,4,8,16,32,64,2048,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xc8c8c8c8c8c8c8c8]]
def s12_P3 : List (List Nat) := [[2,6]]
def s12_D3 : List (List Nat) := decS s12_W 3 [0x104541604410724]
set_option maxHeartbeats 0 in
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P3 2 [16]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_X3 := toC16 s12_D3
set_option maxHeartbeats 0 in
theorem s12_N3 : 3 = s12_D3.length := by decide +kernel
def s12_P4 : List (List Nat) := [[2,5,0,9,10,1,7,8,4]]
def s12_D4 : List (List Nat) := decS s12_W 3 [0x6032510325510244,1]
set_option maxHeartbeats 0 in
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep_fast (nl := 3) (nx := s12_X3) (decH s12_P4 17 [0x5273465101043102,8]) s12_cfg s12_I3 s12_N3 rfl (by decide +kernel)
def s12_X4 := toC16 s12_D4
set_option maxHeartbeats 0 in
theorem s12_N4 : 3 = s12_D4.length := by decide +kernel
def s12_P5 : List (List Nat) := [[0,1,4,8,3,10,9]]
def s12_D5 : List (List Nat) := decS s12_W 1 [66340]
set_option maxHeartbeats 0 in
theorem s12_I5 : LevelN true s12_T 5 s12_D5 := levelStep_fast (nl := 3) (nx := s12_X4) (decH s12_P5 10 [0x2102165430]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_I5 (by decide +kernel)
def s13_T : Nat := 0x8882888288828882
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[2,3,1],true)]
set_option maxHeartbeats 0 in
theorem s13_y0 : SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,4,[2,3,1],true) := mkSlice (w := 1) s13_B s9_B s9_L (by decide +kernel)
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_y0,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,7,11,15],[0,2,3,4,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,128,2048,32768]
def s13_QM : List Nat := [1,4,8,16,32,64,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P4 : List (List Nat) := [[0]]
def s13_D4 : List (List Nat) := decS s13_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s13_I4 : LevelN true s13_T 4 s13_D4 := levelStep_fast (nl := 0) (nx := []) (decH s13_P4 1 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_I4 (by decide +kernel)
def s14_T : Nat := 0x6a006a006a006a
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s14_B s2_B s2_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64]
def s14_QM : List Nat := [1,4,16,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P4 : List (List Nat) := [[0]]
def s14_D4 : List (List Nat) := decS s14_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 0) (nx := []) (decH s14_P4 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_I4 (by decide +kernel)
def s15_T : Nat := 0x88ba88ba88ba88ba
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,128,2048,32768]
def s15_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P3 : List (List Nat) := []
def s15_D3 : List (List Nat) := decS s15_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s15_I3 : LevelN true s15_T 3 s15_D3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_I3 (by decide +kernel)
def s16_T : Nat := 0xeabfc084eabfc084
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[1,0,4,3],false),(0xff00ff00ff00ff,6,[0,4,1,2],false),(0xcccccccccccccccc,6,[3,4,2,0],true),(0x5555555555555555,6,[1,2,3,4],false),(0xcc00cc00cc00cc,4,[2,4,0],true),(0x5555000055550000,4,[3,1,2],true),(0xcccc0000cccc,4,[0,3,2],true),(0xf0f00000f0f00000,4,[1,3,0],true),(0xffff0000ffff,5,[1,2,0,3],false),(0xffff0000ffff0000,5,[3,1,2,0],true),(0xf0f0f0f0f0f0f0f,4,[4,0,1,3],false),(0x55005500550055,3,[4,1,2],false),(0xff000000ff,4,[1,0,2],false),(0xf000f000f000f0,3,[0,4,1],false),(0x5050505050505050,4,[1,3,4],false),(0xc0c0c0c0c0c0c0c,3,[3,0,4],true),(0x555500005555,4,[1,2,3],false),(0xcccc0000cccc0000,4,[2,3,0],true)]
set_option maxHeartbeats 0 in
theorem s16_y0 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f0,6,[1,0,4,3],false) := mkSlice (w := 4) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y1 : SliceProp true s16_R s16_T (0xff00ff00ff00ff,6,[0,4,1,2],false) := mkSlice (w := 0) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y2 : SliceProp true s16_R s16_T (0xcccccccccccccccc,6,[3,4,2,0],true) := mkSlice (w := 2) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y3 : SliceProp true s16_R s16_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y4 : SliceProp true s16_R s16_T (0xcc00cc00cc00cc,4,[2,4,0],true) := mkSlice (w := 2) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y5 : SliceProp true s16_R s16_T (0x5555000055550000,4,[3,1,2],true) := mkSlice (w := 16) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y6 : SliceProp true s16_R s16_T (0xcccc0000cccc,4,[0,3,2],true) := mkSlice (w := 2) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y7 : SliceProp true s16_R s16_T (0xf0f00000f0f00000,4,[1,3,0],true) := mkSlice (w := 20) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y8 : SliceProp true s16_R s16_T (0xffff0000ffff,5,[1,2,0,3],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y9 : SliceProp true s16_R s16_T (0xffff0000ffff0000,5,[3,1,2,0],true) := mkSlice (w := 16) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y10 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,4,[4,0,1,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y11 : SliceProp true s16_R s16_T (0x55005500550055,3,[4,1,2],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y12 : SliceProp true s16_R s16_T (0xff000000ff,4,[1,0,2],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y13 : SliceProp true s16_R s16_T (0xf000f000f000f0,3,[0,4,1],false) := mkSlice (w := 4) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y14 : SliceProp true s16_R s16_T (0x5050505050505050,4,[1,3,4],false) := mkSlice (w := 4) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y15 : SliceProp true s16_R s16_T (0xc0c0c0c0c0c0c0c,3,[3,0,4],true) := mkSlice (w := 2) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y16 : SliceProp true s16_R s16_T (0x555500005555,4,[1,2,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y17 : SliceProp true s16_R s16_T (0xcccc0000cccc0000,4,[2,3,0],true) := mkSlice (w := 18) s16_B s2_B s2_L (by decide +kernel)
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_y0,s16_y1,s16_y2,s16_y3,s16_y4,s16_y5,s16_y6,s16_y7,s16_y8,s16_y9,s16_y10,s16_y11,s16_y12,s16_y13,s16_y14,s16_y15,s16_y16,s16_y17,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(6,[]),(14,[]),(5,[]),(5,[(0,1,2)]),(10,[]),(11,[]),(7,[]),(15,[]),(12,[]),(13,[]),(17,[]),(6,[(1,0,1)]),(0,[]),(9,[]),(16,[]),(2,[]),(8,[]),(3,[(0,0,1)]),(6,[(3,0,1)]),(3,[]),(1,[]),(2,[(1,0,3)]),(0,[(2,0,1)]),(1,[(3,0,2),(1,1,4),(0,2,3)]),(3,[(2,0,2),(0,0,1)]),(1,[(0,2,3),(1,1,4)]),(1,[(3,0,2),(1,1,4)]),(1,[(3,0,2),(2,1,4)]),(1,[(3,0,2)]),(0,[(3,0,2)]),(3,[(3,0,3),(0,0,1)]),(0,[(2,0,1),(3,1,3)]),(1,[(3,0,2),(2,1,4),(0,2,3)]),(4,[(1,0,1)]),(3,[(0,0,1),(2,3,4)]),(0,[(2,0,1),(3,4,2)]),(1,[(0,2,3),(2,1,4)]),(4,[(3,0,1)]),(7,[(2,0,2)]),(1,[(3,0,3)]),(0,[(1,0,1),(1,0,2)]),(0,[(1,1,3),(1,0,1),(1,0,2)]),(1,[(3,0,2),(0,2,3),(1,1,5)]),(1,[(3,0,2),(0,2,3),(2,1,5)]),(2,[(1,2,3)]),(3,[(1,0,2),(0,0,1)]),(1,[(3,0,2),(0,2,3)]),(5,[(2,1,2)]),(2,[(1,0,3),(1,1,2)]),(0,[(1,1,3),(1,0,2)]),(0,[(1,1,3),(3,0,2)]),(3,[(2,0,1)]),(4,[(3,1,2)]),(4,[(0,1,2)]),(2,[(1,0,3),(1,2,3)]),(0,[(3,1,3),(1,0,2)]),(0,[(3,1,3),(3,0,2)]),(2,[(2,2,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(2,[(1,0,3),(1,2,3),(1,1,2)]),(3,[(3,0,3)]),(0,[(2,0,1),(3,1,3),(1,0,2)]),(3,[(1,0,2)]),(6,[(2,0,1)]),(1,[(3,0,2),(0,2,3),(2,1,5),(1,4,6)]),(2,[(3,1,3)]),(2,[(3,0,3)]),(2,[(3,1,3),(2,0,3)]),(2,[(1,2,3),(1,1,2)]),(3,[(3,0,3),(0,0,1),(1,4,5)]),(3,[(2,0,2)]),(1,[(3,0,2),(2,1,4),(0,2,3),(1,5,6)]),(0,[(3,0,3)]),(0,[(2,0,1),(1,4,2)]),(3,[(3,0,1)]),(5,[(3,1,2)]),(2,[(0,2,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,7,14,15,16,17,18,19,20,21,23,25,27,29,30,31],[0,1,3,4,5,6,8,9,10,11,12,13,22,24,26,28])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,128,16384,32768,65536,131072,262144,524288,1048576,2097152,8388608,33554432,0x8000000,0x20000000,0x40000000,0x80000000]
def s16_QM : List Nat := [1,2,8,16,32,64,256,512,1024,2048,4096,8192,4194304,16777216,67108864,0x10000000]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 79 79 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa,0x4444444444444444,0xeaeaeaeaeaeaeaea,0xffffc0c0ffffc0c0,0x44004400440044,0x5500550055005500,0xcc00cc00cc00cc,0x3f3f00003f3f0000,0xffff4444ffff4444,0xffc0ffc0ffc0ffc0],[0xff44ff44ff44ff44,0xbbbb0000bbbb0000,0xb0b0b0b0b0b0b0b0,0x4040404040404040,0xc000c000c000c0,0xffeaffeaffeaffea,0x5540554055405540,0x3f2a3f2a3f2a3f2a,0xaafaaafaaafaaafa,0xaaff0044aaff0044,0xf000f000f000f0,0x50005000500050,0xf0a0f0a0f0a0f0a0,0xaaeaaaeaaaeaaaea,0xfbfbc0c0fbfbc0c0,0xcccc0000cccc],[0x5050505050505050,0x5555000055550000,0xc0c0c0c0c0c0c0c,0xcc0ccc0ccc0ccc0c,0xffff0044ffff0044,0xffbb0000ffbb0000,0xff40ff40ff40ff40,0x40004000400040,0xc080c080c080c080,0xcc88cc88cc88cc88,0xc4c0c4c0c4c0c4c,0xcc8ccc8ccc8ccc8c,0xea00ea00ea00ea,0x3f3f04043f3f0404,0x3f7f00443f7f0044,0xf0f00000f0f0],[0xcccc0000cccc0000,0xffffaaaaffffaaaa,0xff000000ff0000,0xf0f00000f0f00000,0xffffff00ffffff00,0xf000f0f0f000f0f0,0xff00fff0ff00fff0,0x88c888c888c888c8,0xffb0ffb0ffb0ffb0,0x3070307030703070,0xf0b0f0b0f0b0f0b0,0x4400cc884400cc88,0x3f6a3f6a3f6a3f6a,0xff3f4404ff3f4404]]
def s16_P2 : List (List Nat) := []
def s16_D2 : List (List Nat) := decS s16_W 1 [4821155]
set_option maxHeartbeats 0 in
theorem s16_I2 : LevelN true s16_T 2 s16_D2 := levelStep_fast (nl := 0) (nx := []) (decH s16_P2 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_X2 := toC16 s16_D2
set_option maxHeartbeats 0 in
theorem s16_N2 : 1 = s16_D2.length := by decide +kernel
def s16_P3 : List (List Nat) := [[79,4,12,66]]
def s16_D3 : List (List Nat) := decS s16_W 21 [0x4510aa9459499294,0x938450a72c4540a7,0x942103c440a73097,0x8194096839409681,0x5a429744c3404093,0xd943405b451990a4,0x405b428e91945934,0x7442974b45a29736,0x24d919435a8]
set_option maxHeartbeats 0 in
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := levelStep_fast (nl := 1) (nx := s16_X2) (decH s16_P3 8 [0x23012010]) s16_cfg s16_I2 s16_N2 rfl (by decide +kernel)
def s16_X3 := toC16 s16_D3
set_option maxHeartbeats 0 in
theorem s16_N3 : 21 = s16_D3.length := by decide +kernel
def s16_P4 : List (List Nat) := [[4,1,88,19,99,0,87,33,79,12,42,43,94,86,83,24],[63,80,91,81,84,85,34,90,96,61,2,71,31,97,93,44],[54,98,3,82,47,39,73,89,92,95,38,53,7]]
def s16_D4x0 : List (List Nat) := decS s16_W 32 [0x2c93a10559349905,0x5489297524992975,0x5263a81554297495,0xa509358750954297,0x74595129a9526514,0x51d956581495510a,0x9658155954297526,0x279401952681fa50,0x240e919509340195,0x930a9395240e9395,0x9640195210e9ea50,0x4892974096403950,0x5793489050963815,0x7459384752681e9,0x93874094297435a]
set_option maxHeartbeats 0 in
theorem s16_I4x0 : LevelN true s16_T 4 s16_D4x0 := levelStep_fast (nl := 21) (nx := s16_X3) (decH s16_P4 60 [0x999899a09890798,0xba019a980b9a9aa,0x36d9490d9c939292,0x91a1260af9e93707,0x29f9da2aca2a103,0x3a02593293a079]) s16_cfg s16_I3 s16_N3 rfl (by decide +kernel)
def s16_D4x1 : List (List Nat) := decS s16_W 32 [0x59340b95210e9b95,0x40938039534074b5,0xfa0526401b509681,0x3405097934052c91,0x4919542974945969,0x8474956814495340,0x4049395640491953,0x968145ca3401956,0x5ca64019526aa405,0x559340195ba34019,0x595199295ba64019,0x9404939534890195,0x3848975269401956,0x96940395240d9395,0x5594297423841950,604231]
set_option maxHeartbeats 0 in
theorem s16_I4x1 : LevelN true s16_T 4 s16_D4x1 := levelStep_fast (nl := 21) (nx := s16_X3) (decH s16_P4 47 [0xc90490a19624aea0,0xb0fa6a06a35a0159,0x2b697a07a19701b0,0x306952148a47899,78352489]) s16_cfg s16_I3 s16_N3 rfl (by decide +kernel)
def s16_D4x2 : List (List Nat) := decS s16_W 16 [0x952344a7526144a5,0x395268439526841,0xb4052c9401952da4,0x934052c940395262,0x614d95234d975597,0x5234f97535a40752,0x49527938452614f9,496448]
set_option maxHeartbeats 0 in
theorem s16_I4x2 : LevelN true s16_T 4 s16_D4x2 := levelStep_fast (nl := 21) (nx := s16_X3) (decH s16_P4 21 [0x55a41465493901a5,0x1595e98a3b4091]) s16_cfg s16_I3 s16_N3 rfl (by decide +kernel)
def s16_D4 : List (List Nat) := (s16_D4x0 ++ (s16_D4x1 ++ s16_D4x2))
theorem s16_I4 : LevelN true s16_T 4 s16_D4 := (LevelN_append s16_I4x0 (LevelN_append s16_I4x1 s16_I4x2))
def s16_X4 := toC16 s16_D4
set_option maxHeartbeats 0 in
theorem s16_N4 : 80 = s16_D4.length := by decide +kernel
def s16_P5 : List (List Nat) := [[4,0,1,2,7,19,8,3,12,9,10,18,25,34,46,32],[5,95,27,28,41,37,38,35,6,156,128,140,136,96,121,31],[150,47,88,79,92,86,81,82,85,83,91,13,90,151,69,133],[141,36,116,155,39,93,87,26,149,131,103,105,134,142,110,109],[146,102,125,114,99,139,11,104,70,115,120,127,135,24,153,122],[55,143,123,80,16,51,84,56,53,132,54,129,14,126,17,130],[57,50,118,145,148,97,101,124,98,94,117,106,100,111,49,157],[158,119,112,30,107,144,147,152,138,137,52,75,29,15,89,20],[43,65,74,113,33,154,108,44]]
def s16_D5x0 : List (List Nat) := decS s16_W 32 [0x51297a962da35106,0x2358476593540762,0x62c9651062542975,0x27935406351890a9,0xc935106279510196,0x5140496354074962,0x5129755979351066,0x8a2a6593510a9659,0x3962651f92a62651,0x6265101b6269540,0x9626965106263a14,0x6234071a60951402,0x96261401a6263581,0x6096935106358104,0x9626581463548907,0x9609354076235401,0xba65101]
set_option maxHeartbeats 0 in
theorem s16_I5x0 : LevelN true s16_T 5 s16_D5x0 := levelStep_fast (nl := 80) (nx := s16_X4) (decH s16_P5 106 [0xaaa40299a695713d,0xbada69297691ca0b,0x1b6906950b7fa1ea,0x933d2bb0d23d1a0d,0xd43d3b70b40b0d8,0x5b56b9a7995b4b2c,0xa8b77bba5b53d799,0xdd0d9b1f90970909,0xd09fa791791b9ba0,0x931a0a1429ab19e0,0xbcb3bbea8bbb63bf,0xf0d09f0dfaca4103,29]) s16_cfg s16_I4 s16_N4 rfl (by decide +kernel)
def s16_D5x1 : List (List Nat) := decS s16_W 32 [0x6510b96ca6510196,0x354039623514a062,0x12b06ca351019609,0x196ba3510196265,0x1965189297559351,0xf952654039626540,0x9767935189062651,0x965140294962351f,0x626510ea66935104,0x6235103b62651aa0,0x3540493960935810,0x9609651406265815,0x623510eb63518901,0x623510d962349907,0x9623401952fb3510,0x1950934075234071,9792]
set_option maxHeartbeats 0 in
theorem s16_I5x1 : LevelN true s16_T 5 s16_D5x1 := levelStep_fast (nl := 80) (nx := s16_X4) (decH s16_P5 128 [0xb097db21d11d711d,0xdfb141da931deb4d,0xa950c99a961d9951,0xa09310311cea5a97,0xb7ab63d2c2f9190,0x6ca1a1097db7971d,0x92903294b96b9cb,0xa99981d09cb03d0d,0xb11b51d31ddaaa3c,0x1392a41d061d1892,0x8920185a4a13a839,0xa04a91dbb0213c0c,0x131206c73d5c4c06,0x1d8139a1d21d001d,0xe1dd1dc1db]) s16_cfg s16_I4 s16_N4 rfl (by decide +kernel)
def s16_D5x2 : List (List Nat) := decS s16_W 32 [0x52640395265100c6,0x6093403950914029,0x626140e962614fa0,0x23140e9625199297,0x653a18a609631406,0x693406a609381052,0x40b96a609310a952,0x2429746314049623,0x7627934050961405,0x9634049395279340,0x4075593404263401,0x402a623407b96593,0xa939626961406261,0x814523140d962340,0x3814609693140626,0x938140626]
set_option maxHeartbeats 0 in
theorem s16_I5x2 : LevelN true s16_T 5 s16_D5x2 := levelStep_fast (nl := 80) (nx := s16_X4) (decH s16_P5 225 [0x91397c0139131391,0x490499c8cf1d7a83,0x944a4905e0d6c490,0xc492cc498cbcac44,0xd31312d89b02d01d,0x2d31da6bc1d32d22,0x4a8c52debecf1d4,0x9fc00dec07905cfc,0xbc60606420acfcb,0x692915a9c8c9242,0x10d56c0511c57b05,0x2d881d0eb00d20d0,0x8a598a5962d0d1d5,0x72d91d93d5983d59,0x2d98a2c4b890898a,0x99c2d9dc2d945ad9,0xd82d40d0105930dd,0x4b40d04020a2d092,0xa3d07b40d0b2d20c,0x9fb0a192d20c2d19,0xdc1d2d313a7950df,0x3f2d50de2d243bc2,0x60d00d020d22d02d,0xc79810a1d70d370d,0x4c612a7c70dec42c,0xb96b920d]) s16_cfg s16_I4 s16_N4 rfl (by decide +kernel)
def s16_D5x3 : List (List Nat) := decS s16_W 23 [0x6231403b623aa405,0x2694039523407a39,0x626140ea63489075,0x2384039669314049,0x3407495351899906,0x9523847523144a06,0x49526140b9661404,0x4962651c10614029,0x9062da3140638140,0x62314f906593519,0x6269340762c9614,2921236]
set_option maxHeartbeats 0 in
theorem s16_I5x3 : LevelN true s16_T 5 s16_D5x3 := levelStep_fast (nl := 80) (nx := s16_X4) (decH s16_P5 129 [0x131921961961a196,0x6a0230dccf2d7a3a,0x3d6a03d26a3c2c8b,0xfb80dd3dc3d21cb,0xaac7c32a430d32d8,0xa72da2de92020217,0xdc2d10de3de990d5,0xb2d2a62d29119680,0x8082190d5c04c03d,0xde1d8c0dc9e960d,0x9c9505c942d81a08,0xd071d10d5e95c95e,0xa26b36d2d4660d90,0x1d12d50d3190aaba,0xd59182d2b593a31b,293602]) s16_cfg s16_I4 s16_N4 rfl (by decide +kernel)
def s16_D5 : List (List Nat) := ((s16_D5x0 ++ s16_D5x1) ++ (s16_D5x2 ++ s16_D5x3))
theorem s16_I5 : LevelN true s16_T 5 s16_D5 := (LevelN_append (LevelN_append s16_I5x0 s16_I5x1) (LevelN_append s16_I5x2 s16_I5x3))
def s16_X5 := toC16 s16_D5
set_option maxHeartbeats 0 in
theorem s16_N5 : 119 = s16_D5.length := by decide +kernel
def s16_P6 : List (List Nat) := [[0,2,5,1,8,4,12,6,3,18,7,11,22,23,9,10],[17,14,15,45,19,30,60,67,26,13,87,108,139,20,112,29],[127,121,144,88,103,175,101,83,177,122,65,158,59,62,21,48],[197,37,118,134,140,104,89,90,125,126,131,120,142,82,107,130],[99,102,194,40,100,25,96,114,93,85,80,164,193,27,91,92],[81,165,136,86,106,109,152,94,124,64,163,68,160,123,161,32],[149,119,105,132,133,98,167,183,28,179,58,128,145,189,182,169],[178,146,162,171,159,187,174,153,155,141,151,172,173,168,188,157],[186,196,166,184,181,154,156,191,35,117,115,143,190,110,111,137],[52,113,135,84,36,129,95,116,79,147,195,180,148,150,76,138],[78,77,170,97,176,192,185]]
def s16_D6x0 : List (List Nat) := decS s16_W 32 [0x23510196235cb106,0x3510b06235107197,0x3514049609351052,0x2651019626510b06,0x2358140726510396,0x7351049526935106,0x7231401a62635140,0x251402962635102a,0x35107a9723540396,0x5935107659351052,0x2db3510623510b96,0x626518a52354076,0x62635101972351f9,0x2793510772793510,0x2693514072512975,0x35189052651406]
set_option maxHeartbeats 0 in
theorem s16_I6x0 : LevelN true s16_T 6 s16_D6x0 := levelStep_fast (nl := 119) (nx := s16_X5) (decH s16_P6 441 [0x1a20a27019219399,0x39079614d8904d60,0xb01a387063a2a060,0x720a7076707bbab9,0xb23192986068974a,0x3fbeb2c92db3299c,0x2c921c3c923590c2,0x8724d173976707c9,0x63934d17a7067396,0x2c396099654d844d,0x1015a0390163973c,0x79a8a05908059390,0x14cb6c15c4c41590,0x9202064daa4a07c4,0x7c018c5939979897,0x2a8a3915987aa25a,0xa404149c1212ba10,0x4040bada431940c,0x1ea010107ac16919,0xb950159fb85bc590,0xcc290d90d92a0151,0xd931cecdc08afad9,0x93874da94930d929,0x9e980910d00dfc24,0xd19fc8e919e920d1,0xd8e9839b50d40d30,0xd880d70de9860d40,0xa79289202024a284,0x4909490195929805,0xd19570d2aa0d90d,0x85c0d309ea04c09b,0x686495493da490db,0xf0d169186e0d1d0d,0x96979169494d0b69,0x11d059801d09c698,0x21d1b21d6a01d6a7,0x1a6a0a20a231da0d,0x41d50d1a6a1b891b,0xb971d61d10d8051d,0x82bea081db960d8,0x3b0c91d02061d8b9,0x91610a1d5c1020dc,0x6eb85b1d67aa4d73,0x6d1d1c1d52c39199,0x5934b3151]) s16_cfg s16_I5 s16_N5 rfl (by decide +kernel)
def s16_D6x1 : List (List Nat) := decS s16_W 30 [0x935140635189076,0x62358106235102a6,0x623510a96265102a,0x35107a3972351aa0,0x5214029526109a52,0x52340395210299a,0x1405265101a62614,0x2340752631406093,0x23519906263109a6,0x6931406235199077,0x23406a52653a1062,0x62353a1062381406,0x2351071a723140a9,0x6314049523140b96,36782202]
set_option maxHeartbeats 0 in
theorem s16_I6x1 : LevelN true s16_T 6 s16_D6x1 := levelStep_fast (nl := 119) (nx := s16_X5) (decH s16_P6 513 [0x1df1de1db4d00d83,0x381df1d4b34b3ab4,0xc0d29286c202db0d,0x991d229bcb1d2192,0x2ec291922979292f,0x4179894141419219,0xa95a9a1d8c141a91,0xd5179579c4daa5b1,0x89917e4d07a0b1d4,0x9217d1de0d1ac199,0x289525bf4d212d20,0x22d694512d095279,0xa41469ca46946904,0x9066b6396101391f,0x2d5b910092b00900,0x101010105042db93,0x62d52dcc029013a0,0x2d29372d032939a0,0x6090a2d093092d38,0x635d25d15d05d139,0x63953c39c2d6b2d5,0x9122d05a0b169165,0xe2dd2d2171ba5985,0xd13df903d29f2d25,0x3df9192932df95b2,0x933d82d29329f922,0x5d7b253d43d01600,0x11d9a039063d13d4,0x949093096565053a,0xd533abb31d51d00,0x2b073d0902d320d8,0x303d5393d83d0309,0x6b01061010135a3d,0x4955d249249266b6,0x5d492798925b65d2,0xde1d30d4924985d7,0x143d83d090d49871,0xb3d23d0203b95d7b,0xd731932c3d03b72d,0x9987171c1da5d0d0,0x35d3dc3d05353571,0xd0920973da909209,0xe3de2d5d2d1a2d33,0x5d7b0552da91a909,0x747989417474353b,0x3429540c5d414094,0x692562d4f2d54094,0x2da059194af0d692,0x3229202ca0201d5d,0xd3d02020253d93d0,0xda3d32e3df3d3293,0xc9342d8bc2d63df3,0x141492d38b2b3d8b,0x8194141414141414,106404]) s16_cfg s16_I5 s16_N5 rfl (by decide +kernel)
def s16_D6 : List (List Nat) := (s16_D6x0 ++ s16_D6x1)
theorem s16_I6 : LevelN true s16_T 6 s16_D6 := (LevelN_append s16_I6x0 s16_I6x1)
def s16_X6 := toC16 s16_D6
set_option maxHeartbeats 0 in
theorem s16_N6 : 62 = s16_D6.length := by decide +kernel
def s16_P7 : List (List Nat) := [[3,1,15,9,2,0,13,7,16,21,11,20,8,22,18,60],[23,80,113,99,116,58,40,29,102,109,123,119,91,126,128,87],[6,124,72,118,95,122,133,140,107,94,120,121,101,127,137,5],[92,85,86,132,115,100,82,104,135,93,96,130,129,106,105,81],[98,97,111,110,88,114,108,89,112,83,84,90,79,10,103,117],[134,136,131,138,125,139]]
def s16_D7 : List (List Nat) := decS s16_W 18 [0x6235106b6265105,0x6a62351039626351,0x8a6235107a623510,0x1076251029523510,0x517b062351406235,0x5109b68b23510623,0x35101a623109a523,0xb235106235ab1062,36782171]
set_option maxHeartbeats 0 in
theorem s16_I7 : LevelN true s16_T 7 s16_D7 := levelStep_fast (nl := 62) (nx := s16_X6) (decH s16_P7 399 [0x92a41a0af9290929,0x2bb4ab49029b8b4,0x61903cb061902024,0x494a3a3290929060,0xb7a6a094909495a4,0x9409490389eb49d,0x9403990c4fb7a8a,0x69a98959a5302090,0x36a5aa699a519535,0x56919693caba5319,0xda71010101010101,0x42994d94c9b9471,0x404c902aac9d9ea4,0x30101010101020d9,0xa2909290929310f9,0x40350352b451b0bf,0xce93c2c79b91c298,0x9c18c7c01896c5c4,0x8129fae9298298ac,0x7915b79e9804b3b,0x8b96bccbc5910179,0xb50a3a59ea65963b,0x96becdc586817590,0x20d10d100dfc715a,0x19617b65687ba868,0x2192192192191756,0x6127271972319219,0x68609209120930d2,0x17181712b52a5a48,0x394993950d40d439,0x3960960d398398a9,0x3738a0965b394373,0x9609397393097b6,0x3031907272717272,0xa4a594b880d70d59,0xd90d568119591b51,0xaca8c0d1b0d191a0,72029]) s16_cfg s16_I6 s16_N6 rfl (by decide +kernel)
def s16_X7 := toC16 s16_D7
set_option maxHeartbeats 0 in
theorem s16_N7 : 18 = s16_D7.length := by decide +kernel
def s16_P8 : List (List Nat) := [[20,16,21,13,87,84,81,79,86,90,85,88,96,92,82,89],[83,93,94,80,95,91]]
def s16_D8 : List (List Nat) := decS s16_W 1 [2314501]
set_option maxHeartbeats 0 in
theorem s16_I8 : LevelN true s16_T 8 s16_D8 := levelStep_fast (nl := 18) (nx := s16_X7) (decH s16_P8 33 [0x1909082760530410,0x9695912149313929,0xc9b92a99989327]) s16_cfg s16_I7 s16_N7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 9 := lowSearch s16_B s16_I8 (by decide +kernel)
def s17_T : Nat := 0xbfa0bfa0bfa0bfa
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x5555555555555555,4,[2,1,3],false)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0x5555555555555555,4,[2,1,3],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,256,512,2048]
def s17_QM : List Nat := [1,4,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P4 : List (List Nat) := [[0]]
def s17_D4 : List (List Nat) := decS s17_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s17_I4 : LevelN true s17_T 4 s17_D4 := levelStep_fast (nl := 0) (nx := []) (decH s17_P4 1 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_I4 (by decide +kernel)
def s18_T : Nat := 0x3e3e3e3e3e3e3e3e
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32]
def s18_QM : List Nat := [1,64,128]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 7 5 3 8 4681 32767 s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xcececececececece,0xf2f2f2f2f2f2f2f2]]
def s18_P1 : List (List Nat) := []
def s18_D1 : List (List Nat) := decS s18_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s18_I1 : LevelN true s18_T 1 s18_D1 := levelStep_fast (nl := 0) (nx := []) (decH s18_P1 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_X1 := toC16 s18_D1
set_option maxHeartbeats 0 in
theorem s18_N1 : 2 = s18_D1.length := by decide +kernel
def s18_P2 : List (List Nat) := [[0,1]]
def s18_D2 : List (List Nat) := decS s18_W 4 [0x1063150341031033]
set_option maxHeartbeats 0 in
theorem s18_I2 : LevelN true s18_T 2 s18_D2 := levelStep_fast (nl := 2) (nx := s18_X1) (decH s18_P2 2 [16]) s18_cfg s18_I1 s18_N1 rfl (by decide +kernel)
def s18_X2 := toC16 s18_D2
set_option maxHeartbeats 0 in
theorem s18_N2 : 4 = s18_D2.length := by decide +kernel
def s18_P3 : List (List Nat) := [[2,3,1,0]]
def s18_D3 : List (List Nat) := decS s18_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s18_I3 : LevelN true s18_T 3 s18_D3 := levelStep_fast (nl := 4) (nx := s18_X2) (decH s18_P3 4 [12816]) s18_cfg s18_I2 s18_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_I3 (by decide +kernel)
def s19_T : Nat := 0x3aa03aa03aa03aa
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x3333333333333333,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0x3333333333333333,3,[0,3,2],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,128,256,512]
def s19_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P3 : List (List Nat) := [[0]]
def s19_D3 : List (List Nat) := decS s19_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s19_I3 : LevelN true s19_T 3 s19_D3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P3 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_I3 (by decide +kernel)
def s20_T : Nat := 0x8a808a808a808a8
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := []
theorem s20_Y : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Y (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,128,2048]
def s20_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s20_PM s20_QM (toC16 s20_t.cuts) (toC16 (s20_t.kws.map mkKwM)) := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P3 : List (List Nat) := []
def s20_D3 : List (List Nat) := decS s20_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s20_I3 : LevelN true s20_T 3 s20_D3 := levelStep_fast (nl := 0) (nx := []) (decH s20_P3 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_I3 (by decide +kernel)
def s21_T : Nat := 0x8082808280828082
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[3,1,2],true)]
set_option maxHeartbeats 0 in
theorem s21_y0 : SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[3,1,2],true) := mkSlice (w := 1) s21_B s18_B s18_L (by decide +kernel)
theorem s21_Y : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨s21_y0,by simp⟩
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,7,15],[0,2,3,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Y (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,128,32768]
def s21_QM : List Nat := [1,4,8,16,32,64,256,512,1024,2048,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8191 3 13 8192 67117057 0x7fffffffff s21_PM s21_QM (toC16 s21_t.cuts) (toC16 (s21_t.kws.map mkKwM)) := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P4 : List (List Nat) := [[0]]
def s21_D4 : List (List Nat) := decS s21_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s21_I4 : LevelN true s21_T 4 s21_D4 := levelStep_fast (nl := 0) (nx := []) (decH s21_P4 1 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_I4 (by decide +kernel)
def s22_T : Nat := 0xaba0aba0aba0aba
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Y (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,128,512,2048]
def s22_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s22_PM s22_QM (toC16 s22_t.cuts) (toC16 (s22_t.kws.map mkKwM)) := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P3 : List (List Nat) := []
def s22_D3 : List (List Nat) := decS s22_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s22_I3 : LevelN true s22_T 3 s22_D3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P3 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_I3 (by decide +kernel)
def s23_T : Nat := 0x88b9f0f088b9f0f0
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,16,24),(4,0,16)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,2,4,1],false),(0xffff0000ffff0000,5,[3,2,1,0],true),(0xf0f00000f0f0000,4,[3,0,1],true),(0x5555555555555555,4,[2,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true),(0xf0f0f0f0f0f0f0f,5,[4,0,1,3],false),(0xaa00aa00aa00aa00,3,[1,2,4],false),(0x3333333333333333,4,[2,0,4,3],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0x55005500550055,3,[2,4,1],false),(0xff000000ff0000,4,[1,2,0],true),(0x1111111111111111,3,[2,4,3],false)]
set_option maxHeartbeats 0 in
theorem s23_y0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff,6,[0,2,4,1],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y1 : SliceProp true s23_R s23_T (0xffff0000ffff0000,5,[3,2,1,0],true) := mkSlice (w := 16) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y2 : SliceProp true s23_R s23_T (0xf0f00000f0f0000,4,[3,0,1],true) := mkSlice (w := 16) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y3 : SliceProp true s23_R s23_T (0x5555555555555555,4,[2,1,3,4],false) := mkSlice (w := 0) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y4 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true) := mkSlice (w := 4) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y5 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,5,[4,0,1,3],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y6 : SliceProp true s23_R s23_T (0xaa00aa00aa00aa00,3,[1,2,4],false) := mkSlice (w := 9) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y7 : SliceProp true s23_R s23_T (0x3333333333333333,4,[2,0,4,3],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y8 : SliceProp true s23_R s23_T (0xcc00cc00cc00cc00,3,[0,2,4],false) := mkSlice (w := 10) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y9 : SliceProp true s23_R s23_T (0x55005500550055,3,[2,4,1],false) := mkSlice (w := 0) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y10 : SliceProp true s23_R s23_T (0xff000000ff0000,4,[1,2,0],true) := mkSlice (w := 16) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_y11 : SliceProp true s23_R s23_T (0x1111111111111111,3,[2,4,3],false) := mkSlice (w := 0) s23_B s7_B s7_L (by decide +kernel)
theorem s23_Y : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨s23_y0,s23_y1,s23_y2,s23_y3,s23_y4,s23_y5,s23_y6,s23_y7,s23_y8,s23_y9,s23_y10,s23_y11,by simp⟩
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(8,[]),(11,[]),(10,[]),(2,[]),(4,[]),(7,[]),(3,[]),(9,[]),(5,[]),(0,[]),(1,[]),(2,[(1,0,2)]),(0,[(3,0,2),(1,1,4)]),(0,[(2,2,3)]),(0,[(3,0,2)]),(0,[(2,0,3)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(1,0,1)]),(1,[(3,1,3),(1,4,0)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[4,5,6,7,12,13,14,15,16,19,20,21,23,27,31],[0,1,2,3,8,9,10,11,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Y (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,32,64,128,4096,8192,16384,32768,65536,524288,1048576,2097152,8388608,0x8000000,0x80000000]
def s23_QM : List Nat := [1,2,4,8,256,512,1024,2048,131072,262144,4194304,16777216,33554432,67108864,0x10000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 21 21 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s23_PM s23_QM (toC16 s23_t.cuts) (toC16 (s23_t.kws.map mkKwM)) := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffccffccffccffcc,0x5555000055550000,0x3333000033330000,0xffcc0000ffcc0000,0x8888888888888888,0xcccc0000cccc0000,0x2222222222222222,0xaaaa0000aaaa0000,0xf5f5f0f0f5f5f0f0,0xfffcf0f0fffcf0f0,0x33000000330000],[0xdddd0000dddd0000,0x7777000077770000,0xfafafafafafafafa,0x4444444444444444,0xff000000ff0000,0xfcfcf0f0fcfcf0f0,0x8888cccc8888cccc,0xffccff00ffccff00,0x8888aaaa8888aaaa,0xc0c0c0c0c0c0c0c,0xeeeeeeeeeeeeeeee,0xfcfcfcfcfcfcfcfc,0xa0a0a0a0a0a0a0a,0xff44ff44ff44ff44,0xff88ff88ff88ff88,0xf0c0f0c0f0c0f0c],[0xddddccccddddcccc,0xff0cff0cff0cff0c,0xbbbbaaaabbbbaaaa,0xbbbb0000bbbb0000,0xff0aff0aff0aff0a,0xff440000ff440000]]
def s23_P3 : List (List Nat) := []
def s23_D3 : List (List Nat) := decS s23_W 4 [0x7924598274598364,0x81289481]
set_option maxHeartbeats 0 in
theorem s23_I3 : LevelN true s23_T 3 s23_D3 := levelStep_fast (nl := 0) (nx := []) (decH s23_P3 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_X3 := toC16 s23_D3
set_option maxHeartbeats 0 in
theorem s23_N3 : 4 = s23_D3.length := by decide +kernel
def s23_P4 : List (List Nat) := [[0,12,21,22,23,24,2,3]]
def s23_D4 : List (List Nat) := decS s23_W 12 [0x5059832504493095,0xf969581274059532,0xca13250517925012,0x958136405128950,0x93d9508122950812,68]
set_option maxHeartbeats 0 in
theorem s23_I4 : LevelN true s23_T 4 s23_D4 := levelStep_fast (nl := 4) (nx := s23_X3) (decH s23_P4 16 [0x4051271054613320]) s23_cfg s23_I3 s23_N3 rfl (by decide +kernel)
def s23_X4 := toC16 s23_D4
set_option maxHeartbeats 0 in
theorem s23_N4 : 12 = s23_D4.length := by decide +kernel
def s23_P5 : List (List Nat) := [[0,2,3,1,4,8,12,24,13,5,25,21,28,30,26,31],[32,6,11,29,23,27,9,15,22,14,10,20]]
def s23_D5x0 : List (List Nat) := decS s23_W 32 [0x499130960127695,0x2641339650449325,0x2295051209505813,0x4c932504a1325051,0x5a13250413d9660,0x504493650e911925,0x2604c91925051192,0xa604136296041793,0x650412f976051326,0x3096641192750513,0xa13250417a366041,0x60e9132508132508,0x7601326950413289,0xb9605133950419a2,0x51275013209]
set_option maxHeartbeats 0 in
theorem s23_I5x0 : LevelN true s23_T 5 s23_D5x0 := levelStep_fast (nl := 12) (nx := s23_X4) (decH s23_P5 147 [0x948042902193723,0x3950536b9320104,0x6901059101490505,0x5020794141c93101,0x4790212121053890,0x4121212140848040,0x1905d90935999541,0xe902913a9202023,0x97632a9606949636,0x238939502101010f,0x7232313021320]) s23_cfg s23_I4 s23_N4 rfl (by decide +kernel)
def s23_D5x1 : List (List Nat) := decS s23_W 4 [0x412a97604120976,0xba13250413aa26]
set_option maxHeartbeats 0 in
theorem s23_I5x1 : LevelN true s23_T 5 s23_D5x1 := levelStep_fast (nl := 12) (nx := s23_X4) (decH s23_P5 17 [0x310101a990230a30,338441]) s23_cfg s23_I4 s23_N4 rfl (by decide +kernel)
def s23_D5 : List (List Nat) := (s23_D5x0 ++ s23_D5x1)
theorem s23_I5 : LevelN true s23_T 5 s23_D5 := (LevelN_append s23_I5x0 s23_I5x1)
def s23_X5 := toC16 s23_D5
set_option maxHeartbeats 0 in
theorem s23_N5 : 36 = s23_D5.length := by decide +kernel
def s23_P6 : List (List Nat) := [[2,4,1,0,3,8,12,6,24,41,48,5,9,11,22,26],[27,50,40,34,52,10,42,37,53,51,18,54,7,19,38,25],[45,44,43,30,33,23,35,32,31,16,47,17,36,28,55,29],[46,49,39,21,56]]
def s23_D6 : List (List Nat) := decS s23_W 18 [0xa605132504991326,0x3266041365041320,0x1320960411925041,0x1322960411a32604,0x13192604132a9604,0x413395042a132604,0x6041323a60412750,0x760132b950413239,16690]
set_option maxHeartbeats 0 in
theorem s23_I6 : LevelN true s23_T 6 s23_D6 := levelStep_fast (nl := 36) (nx := s23_X5) (decH s23_P6 258 [0x1314a3230131359,0x6993689036037969,0x65a36b926a904602,0xc908a20101937a6a,0x84ba1aa9a3101010,0x3d913ca137239941,0xa4da1410438131e9,0x950bfa539297509e,0x976957d9559751b4,0x2020202020300a5f,0x903b49203929022b,0xb30392902520792e,0xa03030305b4901a4,0x107b406b101031a2,0x121213200910a940,0xb8b2894184103a12,0x9bb50104109ab419,0x10404010101010c,0x3213230a19408404,0x12a2f9119242123a,0x9124b92]) s23_cfg s23_I5 s23_N5 rfl (by decide +kernel)
def s23_X6 := toC16 s23_D6
set_option maxHeartbeats 0 in
theorem s23_N6 : 18 = s23_D6.length := by decide +kernel
def s23_P7 : List (List Nat) := [[4,10,27,28,29,30,21,35,36,33,25,24,32,23,22,31],[26,38,34,37]]
def s23_D7 : List (List Nat) := decS s23_W 1 [267045]
set_option maxHeartbeats 0 in
theorem s23_I7 : LevelN true s23_T 7 s23_D7 := levelStep_fast (nl := 18) (nx := s23_X6) (decH s23_P7 26 [0x2919009817605432,0x9989079695914939,692481]) s23_cfg s23_I6 s23_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_I7 (by decide +kernel)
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
def s25_T : Nat := 0x3cec3cec3cec3cec
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s25_y0 : SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_y1 : SliceProp true s25_R s25_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_y2 : SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s25_B s18_B s18_L (by decide +kernel)
theorem s25_Y : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨s25_y0,s25_y1,s25_y2,by simp⟩
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(0,0,2)]),(0,[(2,0,2),(3,3,1)]),(0,[(2,0,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Y (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s25_QM : List Nat := [1,2,16,256,512,16384,32768]
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff s25_PM s25_QM (toC16 s25_t.cuts) (toC16 (s25_t.kws.map mkKwM)) := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffccffccffccffcc,0x3300330033003300,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xf030f030f030f030]]
def s25_P3 : List (List Nat) := [[4]]
def s25_D3 : List (List Nat) := decS s25_W 1 [164100]
set_option maxHeartbeats 0 in
theorem s25_I3 : LevelN true s25_T 3 s25_D3 := levelStep_fast (nl := 0) (nx := []) (decH s25_P3 1 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_X3 := toC16 s25_D3
set_option maxHeartbeats 0 in
theorem s25_N3 : 1 = s25_D3.length := by decide +kernel
def s25_P4 : List (List Nat) := [[0,1,3,2,6,5]]
def s25_D4 : List (List Nat) := decS s25_W 4 [0x1605231055423105,0x23107523]
set_option maxHeartbeats 0 in
theorem s25_I4 : LevelN true s25_T 4 s25_D4 := levelStep_fast (nl := 1) (nx := s25_X3) (decH s25_P4 11 [0x54302020101]) s25_cfg s25_I3 s25_N3 rfl (by decide +kernel)
def s25_X4 := toC16 s25_D4
set_option maxHeartbeats 0 in
theorem s25_N4 : 4 = s25_D4.length := by decide +kernel
def s25_P5 : List (List Nat) := [[1,0,2,8,6,9,7]]
def s25_D5 : List (List Nat) := decS s25_W 1 [143620]
set_option maxHeartbeats 0 in
theorem s25_I5 : LevelN true s25_T 5 s25_D5 := levelStep_fast (nl := 4) (nx := s25_X4) (decH s25_P5 9 [0x654321010]) s25_cfg s25_I4 s25_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_I5 (by decide +kernel)
def s26_T : Nat := 0x8380838083808380
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s26_y0 : SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s26_B s1_B s1_L (by decide +kernel)
theorem s26_Y : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨s26_y0,by simp⟩
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Y (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [128,256,512,32768]
def s26_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff s26_PM s26_QM (toC16 s26_t.cuts) (toC16 (s26_t.kws.map mkKwM)) := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s26_P4 : List (List Nat) := [[0]]
def s26_D4 : List (List Nat) := decS s26_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s26_I4 : LevelN true s26_T 4 s26_D4 := levelStep_fast (nl := 0) (nx := []) (decH s26_P4 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_I4 (by decide +kernel)
def s27_T : Nat := 0x2e002e002e002e
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := []
theorem s27_Y : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Y (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32]
def s27_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s27_PM s27_QM (toC16 s27_t.cuts) (toC16 (s27_t.kws.map mkKwM)) := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P3 : List (List Nat) := []
def s27_D3 : List (List Nat) := decS s27_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s27_I3 : LevelN true s27_T 3 s27_D3 := levelStep_fast (nl := 0) (nx := []) (decH s27_P3 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_I3 (by decide +kernel)
def s28_T : Nat := 0x8380878483808784
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0xff00ff00ff00ff00,6,[4,2,1,0],true),(0xffff0000ffff,6,[1,0,2,3],false),(0xcc00cc00cc00cc,4,[4,0,2],true),(0xaaaa0000aaaa,4,[1,2,3],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0x5555555555555555,4,[3,1,4,2],false),(0x505050505050505,3,[3,1,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xf0f00000f0f,3,[3,1,0],false)]
set_option maxHeartbeats 0 in
theorem s28_y0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,6,[4,2,1,0],true) := mkSlice (w := 8) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y1 : SliceProp true s28_R s28_T (0xffff0000ffff,6,[1,0,2,3],false) := mkSlice (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y2 : SliceProp true s28_R s28_T (0xcc00cc00cc00cc,4,[4,0,2],true) := mkSlice (w := 2) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y3 : SliceProp true s28_R s28_T (0xaaaa0000aaaa,4,[1,2,3],false) := mkSlice (w := 1) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y4 : SliceProp true s28_R s28_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y5 : SliceProp true s28_R s28_T (0x5555555555555555,4,[3,1,4,2],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y6 : SliceProp true s28_R s28_T (0x505050505050505,3,[3,1,4],false) := mkSlice (w := 0) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y7 : SliceProp true s28_R s28_T (0xaaaa0000aaaa0000,4,[1,2,3],false) := mkSlice (w := 17) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_y8 : SliceProp true s28_R s28_T (0xf0f00000f0f,3,[3,1,0],false) := mkSlice (w := 0) s28_B s7_B s7_L (by decide +kernel)
theorem s28_Y : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨s28_y0,s28_y1,s28_y2,s28_y3,s28_y4,s28_y5,s28_y6,s28_y7,s28_y8,by simp⟩
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(6,[]),(4,[]),(0,[]),(5,[]),(7,[]),(2,[(1,0,1)]),(2,[(1,0,2)]),(8,[]),(1,[]),(1,[(3,0,3)]),(2,[(2,0,2)]),(3,[(3,0,2)]),(4,[(3,1,3)]),(1,[(3,2,3)]),(0,[(1,0,1)]),(0,[(0,1,3),(1,0,3),(0,5,2)]),(1,[(0,0,1)]),(0,[(0,1,3),(1,0,3)]),(0,[(1,0,3),(2,4,1)]),(0,[(3,0,2)]),(0,[(3,0,2),(1,4,1)]),(1,[(3,0,3),(1,4,2)]),(0,[(0,2,3)]),(0,[(3,1,2),(2,4,0)]),(1,[(2,0,2)]),(0,[(3,1,2)]),(0,[(1,0,3),(0,4,2)]),(0,[(0,2,3),(3,1,2)]),(0,[(1,0,3)]),(0,[(3,1,3)]),(1,[(0,0,1),(2,0,2)]),(0,[(2,2,3)]),(0,[(0,1,3)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,7,8,9,10,15,23,24,25,31],[0,1,3,4,5,6,11,12,13,14,16,17,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Y (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,128,256,512,1024,32768,8388608,16777216,33554432,0x80000000]
def s28_QM : List Nat := [1,2,8,16,32,64,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,67108864,0x8000000,0x10000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 35 35 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff s28_PM s28_QM (toC16 s28_t.cuts) (toC16 (s28_t.kws.map mkKwM)) := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffaaaaffffaaaa,0x3300330033003300,0xc0c0c0c0c0c0c0c,0x8888888888888888,0xfffff0f0fffff0f0,0xa0a0a0a0a0a0a0a0,0xcccc8888cccc8888,0xf3f0f3f0f3f0f3f0,0xf000f000f000f00,0x4c4c4c4c4c4c4c4c,0xa0a0a0a0a0a0a0a],[0xc4c4c4c4c4c4c4c4,0xf0f0a0a0f0f0a0a,0xf0f0fcfcf0f0fcfc,0xc0c00000c0c,0xfcfcf8f8fcfcf8f8,0xc0c0c4c4c0c0c4c4,0xb3a0b3a0b3a0b3a0,0xcccc0000cccc,0x4444444444444444,0xc0c0c0c0c0c0c0c0,0xffff8888ffff8888,0xccccc0c0ccccc0c0,0xfffff3f0fffff3f0,0xa0a0a8a8a0a0a8a8,0xc0c08080c0c0808]]
def s28_P3 : List (List Nat) := []
def s28_D3 : List (List Nat) := decS s28_W 4 [0x5940c92643b91194,0x501d943029]
set_option maxHeartbeats 0 in
theorem s28_I3 : LevelN true s28_T 3 s28_D3 := levelStep_fast (nl := 0) (nx := []) (decH s28_P3 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_X3 := toC16 s28_D3
set_option maxHeartbeats 0 in
theorem s28_N3 : 4 = s28_D3.length := by decide +kernel
def s28_P4 : List (List Nat) := [[38,36,35,37,17,12,11,0,7,6,8]]
def s28_D4 : List (List Nat) := decS s28_W 15 [0x2501268955011965,0x125301291953b901,0x1c92540792655390,0x3901250939012530,0x302927553015953a,0x5401d925399014a5,0x3087a9530125a]
set_option maxHeartbeats 0 in
theorem s28_I4 : LevelN true s28_T 4 s28_D4 := levelStep_fast (nl := 4) (nx := s28_X3) (decH s28_P4 17 [0x98435174232160,405]) s28_cfg s28_I3 s28_N3 rfl (by decide +kernel)
def s28_X4 := toC16 s28_D4
set_option maxHeartbeats 0 in
theorem s28_N4 : 15 = s28_D4.length := by decide +kernel
def s28_P5 : List (List Nat) := [[2,7,0,8,1,9,12,13,6,48,35,28,5,4,3,40],[36,44,19,38,42,22,49,45,39,14,11,23,41,20,16,46],[29,32,37,47,15,25,43]]
def s28_D5 : List (List Nat) := decS s28_W 21 [0x4301792609012495,0x9530128950930185,0x1276090126553011,0x901251a301850930,0x4301259643087539,0x6965012655301276,0x2a25301292540126,0x121966530185301,0x30127a9650124954,70844709]
set_option maxHeartbeats 0 in
theorem s28_I5 : LevelN true s28_T 5 s28_D5 := levelStep_fast (nl := 15) (nx := s28_X4) (decH s28_P5 154 [0x5924493925030303,0x2023a09020303069,0x2a919992890794a0,0x3503535a737b930,0x6c98686a60101201,0x2040d98a47a406c9,0x9199028939592449,0x47971719f91e9020,0x99aa921211a0a69,0x53838129129e9129,0xa0a4aa0101201053,0x3ca6501ba0101191,0xda2ab942af94d9]) s28_cfg s28_I4 s28_N4 rfl (by decide +kernel)
def s28_X5 := toC16 s28_D5
set_option maxHeartbeats 0 in
theorem s28_N5 : 21 = s28_D5.length := by decide +kernel
def s28_P6 : List (List Nat) := [[2,1,0,6,26,3,34,18,4,37,41,16,40,35,27,44],[46,52,48,47,11,39,31,51,30,53,24,15,8,50,10,43],[21,54,55,13,45,36,7,49,38,42,33]]
def s28_D6 : List (List Nat) := decS s28_W 12 [0x763012e950930125,0x1219640126543012,0x3012543012696430,0x9543012864301855,0x49543010a264301f,16402]
set_option maxHeartbeats 0 in
theorem s28_I6 : LevelN true s28_T 6 s28_D6 := levelStep_fast (nl := 21) (nx := s28_X5) (decH s28_P6 181 [0x94a33929193a0093,0x7a1316a3135a3492,0x910458a415910201,0x99a1419159104796,0x1039b91b9a999aa8,0x30302303016060ba,0x30d90ca1032896c9,0x2e903299d9030230,0xf9ea2a9f979da0c9,0x6910b711a10fa20a,0x520108101009711a,0x10107e9201021020,0x10101023211b1212,0x1810101012050108,0x492a10a2a0]) s28_cfg s28_I5 s28_N5 rfl (by decide +kernel)
def s28_X6 := toC16 s28_D6
set_option maxHeartbeats 0 in
theorem s28_N6 : 12 = s28_D6.length := by decide +kernel
def s28_P7 : List (List Nat) := [[4,10,0,1,43,42,44,39,40,41,45,37,38,36,46,35]]
def s28_D7 : List (List Nat) := decS s28_W 1 [4391205]
set_option maxHeartbeats 0 in
theorem s28_I7 : LevelN true s28_T 7 s28_D7 := levelStep_fast (nl := 12) (nx := s28_X6) (decH s28_P7 22 [0x9319091087623254,0x6915904913902]) s28_cfg s28_I6 s28_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_I7 (by decide +kernel)
def s29_T : Nat := 0x3ae03ae03ae03ae
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x5555555555555555,4,[1,3,2],false),(0x3333333333333333,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s29_y0 : SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_y1 : SliceProp true s29_R s29_T (0x5555555555555555,4,[1,3,2],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_y2 : SliceProp true s29_R s29_T (0x3333333333333333,3,[0,3,2],false) := mkSlice (w := 0) s29_B s7_B s7_L (by decide +kernel)
theorem s29_Y : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨s29_y0,s29_y1,s29_y2,by simp⟩
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(1,0,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Y (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,32,128,256,512]
def s29_QM : List Nat := [1,16,64,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff s29_PM s29_QM (toC16 s29_t.cuts) (toC16 (s29_t.kws.map mkKwM)) := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffccffccffccffcc,0x3300330033003300,0xffaaffaaffaaffaa,0xbbaabbaabbaabbaa,0xf0c0f0c0f0c0f0c]]
def s29_P3 : List (List Nat) := []
def s29_D3 : List (List Nat) := decS s29_W 2 [0x1038412074]
set_option maxHeartbeats 0 in
theorem s29_I3 : LevelN true s29_T 3 s29_D3 := levelStep_fast (nl := 0) (nx := []) (decH s29_P3 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_X3 := toC16 s29_D3
set_option maxHeartbeats 0 in
theorem s29_N3 : 2 = s29_D3.length := by decide +kernel
def s29_P4 : List (List Nat) := [[0,1,5,4,3]]
def s29_D4 : List (List Nat) := decS s29_W 3 [0x1204120355412035,6]
set_option maxHeartbeats 0 in
theorem s29_I4 : LevelN true s29_T 4 s29_D4 := levelStep_fast (nl := 2) (nx := s29_X3) (decH s29_P4 6 [262945]) s29_cfg s29_I3 s29_N3 rfl (by decide +kernel)
def s29_X4 := toC16 s29_D4
set_option maxHeartbeats 0 in
theorem s29_N4 : 3 = s29_D4.length := by decide +kernel
def s29_P5 : List (List Nat) := [[1,0,6,2,4,5]]
def s29_D5 : List (List Nat) := decS s29_W 1 [73780]
set_option maxHeartbeats 0 in
theorem s29_I5 : LevelN true s29_T 5 s29_D5 := levelStep_fast (nl := 3) (nx := s29_X4) (decH s29_P5 7 [5517345]) s29_cfg s29_I4 s29_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_I5 (by decide +kernel)
def s30_T : Nat := 0x6ae06ae06ae06ae
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xcccccccccccccccc,3,[3,2,0],true),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s30_y0 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_y1 : SliceProp true s30_R s30_T (0xcccccccccccccccc,3,[3,2,0],true) := mkSlice (w := 2) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_y2 : SliceProp true s30_R s30_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s30_B s2_B s2_L (by decide +kernel)
theorem s30_Y : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨s30_y0,s30_y1,s30_y2,by simp⟩
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(0,[(0,0,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Y (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,32,128,512,1024]
def s30_QM : List Nat := [1,16,64,256,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff s30_PM s30_QM (toC16 s30_t.cuts) (toC16 (s30_t.kws.map mkKwM)) := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x8888888888888888,0x4444444444444444,0xaa00aa00aa00aa00,0xf8f8f8f8f8f8f8f8,0xbb00bb00bb00bb00]]
def s30_P3 : List (List Nat) := []
def s30_D3 : List (List Nat) := decS s30_W 2 [0x2180437104]
set_option maxHeartbeats 0 in
theorem s30_I3 : LevelN true s30_T 3 s30_D3 := levelStep_fast (nl := 0) (nx := []) (decH s30_P3 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_X3 := toC16 s30_D3
set_option maxHeartbeats 0 in
theorem s30_N3 : 2 = s30_D3.length := by decide +kernel
def s30_P4 : List (List Nat) := [[4,2,1,5,3]]
def s30_D4 : List (List Nat) := decS s30_W 3 [0x1064321055321045,2]
set_option maxHeartbeats 0 in
theorem s30_I4 : LevelN true s30_T 4 s30_D4 := levelStep_fast (nl := 2) (nx := s30_X3) (decH s30_P4 5 [274960]) s30_cfg s30_I3 s30_N3 rfl (by decide +kernel)
def s30_X4 := toC16 s30_D4
set_option maxHeartbeats 0 in
theorem s30_N4 : 3 = s30_D4.length := by decide +kernel
def s30_P5 : List (List Nat) := [[2,1,4,0,5,6]]
def s30_D5 : List (List Nat) := decS s30_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s30_I5 : LevelN true s30_T 5 s30_D5 := levelStep_fast (nl := 3) (nx := s30_X4) (decH s30_P5 8 [0x10510432]) s30_cfg s30_I4 s30_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_I5 (by decide +kernel)
def s31_T : Nat := 0xacecacecacecacec
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := []
theorem s31_Y : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Y (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s31_QM : List Nat := [1,2,16,256,512,4096,16384]
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff s31_PM s31_QM (toC16 s31_t.cuts) (toC16 (s31_t.kws.map mkKwM)) := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s31_P3 : List (List Nat) := []
def s31_D3 : List (List Nat) := decS s31_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s31_I3 : LevelN true s31_T 3 s31_D3 := levelStep_fast (nl := 0) (nx := []) (decH s31_P3 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_I3 (by decide +kernel)
def s32_T : Nat := 0x3c88f8003c88f8
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,2,18)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff00ff00ff00ff,6,[0,2,1,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0x5555555555555555,5,[2,1,4,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[1,0,4,3],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true)]
set_option maxHeartbeats 0 in
theorem s32_y0 : SliceProp true s32_R s32_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_y1 : SliceProp true s32_R s32_T (0xff00ff00ff00ff,6,[0,2,1,4],false) := mkSlice (w := 0) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_y2 : SliceProp true s32_R s32_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_y3 : SliceProp true s32_R s32_T (0x5555555555555555,5,[2,1,4,3],false) := mkSlice (w := 0) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_y4 : SliceProp true s32_R s32_T (0xaaaa0000aaaa0000,4,[1,2,3],false) := mkSlice (w := 17) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_y5 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,4,[1,0,4,3],false) := mkSlice (w := 0) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_y6 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true) := mkSlice (w := 4) s32_B s31_B s31_L (by decide +kernel)
theorem s32_Y : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨s32_y0,s32_y1,s32_y2,s32_y3,s32_y4,s32_y5,s32_y6,by simp⟩
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(3,[]),(5,[]),(0,[]),(0,[(2,0,3)]),(1,[(2,0,3)]),(1,[]),(0,[(0,1,3)]),(1,[(0,1,3)]),(6,[]),(0,[(3,1,3)]),(1,[(3,1,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,4,5,6,7,11,15,18,19,20,21],[0,1,2,8,9,10,12,13,14,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Y (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,16,32,64,128,2048,32768,262144,524288,1048576,2097152]
def s32_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,65536,131072,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 13 13 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff s32_PM s32_QM (toC16 s32_t.cuts) (toC16 (s32_t.kws.map mkKwM)) := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xaaaa0000aaaa,0xf0f00000f0f0000,0xf0f00000f0f00000]]
def s32_P6 : List (List Nat) := [[0,10,3,11,5,6,2,12,8,9]]
def s32_D6 : List (List Nat) := decS s32_W 3 [0x463210466321055,12823]
set_option maxHeartbeats 0 in
theorem s32_I6 : LevelN true s32_T 6 s32_D6 := levelStep_fast (nl := 0) (nx := []) (decH s32_P6 40 [0x7103160105054040,0x8206208017130301,0x2009020920]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
def s32_X6 := toC16 s32_D6
set_option maxHeartbeats 0 in
theorem s32_N6 : 3 = s32_D6.length := by decide +kernel
def s32_P7 : List (List Nat) := [[4,7,1,13,15,0,14]]
def s32_D7 : List (List Nat) := decS s32_W 1 [3280965]
set_option maxHeartbeats 0 in
theorem s32_I7 : LevelN true s32_T 7 s32_D7 := levelStep_fast (nl := 3) (nx := s32_X6) (decH s32_P7 9 [0x165410320]) s32_cfg s32_I6 s32_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_I7 (by decide +kernel)
def s33_T : Nat := 0xa8a8cf00a8a8cf00
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,8,12),(3,0,8),(4,3,19)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[4,1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s33_y0 : SliceProp true s33_R s33_T (0xaaaaaaaaaaaaaaaa,6,[4,1,3,2],false) := mkSlice (w := 1) s33_B s4_B s4_L (by decide +kernel)
theorem s33_Y : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨s33_y0,by simp⟩
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[8,9,10,11,14,15,19,21,23,27,29,31],[0,1,2,3,4,5,6,7,12,13,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Y (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [256,512,1024,2048,16384,32768,524288,2097152,8388608,0x8000000,0x20000000,0x80000000]
def s33_QM : List Nat := [1,2,4,8,16,32,64,128,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,0x10000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s33_PM s33_QM (toC16 s33_t.cuts) (toC16 (s33_t.kws.map mkKwM)) := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s33_P6 : List (List Nat) := [[0]]
def s33_D6 : List (List Nat) := decS s33_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s33_I6 : LevelN true s33_T 6 s33_D6 := levelStep_fast (nl := 0) (nx := []) (decH s33_P6 1 [0]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_I6 (by decide +kernel)
def s34_T : Nat := 0xaefeaefeaefeaefe
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
def s34_Z : List SliceD := []
theorem s34_Y : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Y (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s34_QM : List Nat := [1,256,4096,16384]
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s34_PM s34_QM (toC16 s34_t.cuts) (toC16 (s34_t.kws.map mkKwM)) := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s34_P3 : List (List Nat) := []
def s34_D3 : List (List Nat) := decS s34_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s34_I3 : LevelN true s34_T 3 s34_D3 := levelStep_fast (nl := 0) (nx := []) (decH s34_P3 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_I3 (by decide +kernel)
def s35_T : Nat := 0x8a8b8a008a8b8a
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,8,24)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
def s35_Z : List SliceD := [(0x3333333333333333,4,[0,3,4,2],false),(0xff00ff00ff00ff00,4,[4,2,1,0],true)]
set_option maxHeartbeats 0 in
theorem s35_y0 : SliceProp true s35_R s35_T (0x3333333333333333,4,[0,3,4,2],false) := mkSlice (w := 0) s35_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_y1 : SliceProp true s35_R s35_T (0xff00ff00ff00ff00,4,[4,2,1,0],true) := mkSlice (w := 8) s35_B s34_B s34_L (by decide +kernel)
theorem s35_Y : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  unfold s35_Z
  simp only [List.forall_mem_cons]
  exact ⟨s35_y0,s35_y1,by simp⟩
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,7,8,9,11,15,17,19,23],[0,2,4,5,6,10,12,13,14,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Y (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,8,128,256,512,2048,32768,131072,524288,8388608]
def s35_QM : List Nat := [1,4,16,32,64,1024,4096,8192,16384,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 2 2 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff s35_PM s35_QM (toC16 s35_t.cuts) (toC16 (s35_t.kws.map mkKwM)) := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s35_P5 : List (List Nat) := [[0,1]]
def s35_D5 : List (List Nat) := decS s35_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s35_I5 : LevelN true s35_T 5 s35_D5 := levelStep_fast (nl := 0) (nx := []) (decH s35_P5 2 [16]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_I5 (by decide +kernel)
def s36_T : Nat := 0xaac0aac0aac0aac0
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
def s36_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s36_y0 : SliceProp true s36_R s36_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s36_B s3_B s3_L (by decide +kernel)
theorem s36_Y : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  unfold s36_Z
  simp only [List.forall_mem_cons]
  exact ⟨s36_y0,by simp⟩
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Y (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [64,128,512,2048,8192,32768]
def s36_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s36_PM s36_QM (toC16 s36_t.cuts) (toC16 (s36_t.kws.map mkKwM)) := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s36_P3 : List (List Nat) := [[0]]
def s36_D3 : List (List Nat) := decS s36_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s36_I3 : LevelN true s36_T 3 s36_D3 := levelStep_fast (nl := 0) (nx := []) (decH s36_P3 1 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_I3 (by decide +kernel)
def stop_T : Nat := 0xfa70f577aa00a002
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,1,17),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,9,[2,0,3,4,5],false),(0xffff0000ffff,8,[2,3,5,1,0],false),(0xf0f0f0f0f0f0f0f,8,[3,0,4,5,1],false),(0xffffffff00000000,8,[1,0,4,2,3],true),(0xcccccccc00000000,6,[0,4,2,3],true),(0xcc00cc00cc00cc00,6,[0,2,5,4],false),(0x3300330033003300,6,[0,2,5,4],false),(0xaaaaaaaa00000000,6,[1,4,2,3],true),(0x2222222222222222,6,[4,5,3,2],true),(0xcccccccccccccccc,7,[3,2,4,5,0],false),(0xf0f0f0f00000000,6,[1,4,0,3],true),(0x333300003333,6,[2,5,0,3],false),(0xa0a0a0a,4,[1,3,4],true),(0x303030303030303,6,[0,3,4,5],false),(0xc000c000c000c00,4,[0,4,5],false),(0xa0a0a0a00000000,4,[1,3,4],true),(0x3300330000000000,4,[0,4,2],true),(0x22222222,4,[2,4,3],true),(43690,4,[1,2,3],true),(0xaaaa0000aaaa,5,[1,5,3,2],true),(0xff00ff00ff00ff,6,[5,2,4,0,1],false),(0xc0c00000c0c00000,3,[3,5,0],false),(0x22002200220022,3,[4,2,5],true),(0xaa00aa00aa00aa,4,[1,4,2,5],true),(0xf0000000f,3,[5,0,1],false),(0xcccc000000000000,3,[3,2,0],false),(0xaaaa00000000,3,[1,3,2],true),(0x330000003300,3,[2,5,0],false),(0xc0c00000c0c0,3,[3,5,0],false),(0xcccc0000cccc0000,4,[3,2,5,0],false),(0x30300000303,3,[5,0,3],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0x3333333333333333,9,[2,0,3,4,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0xffff0000ffff,8,[2,3,5,1,0],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,8,[3,0,4,5,1],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0xffffffff00000000,8,[1,0,4,2,3],true) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0xcccccccc00000000,6,[0,4,2,3],true) := mkSlice (w := 34) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,6,[0,2,5,4],false) := mkSlice (w := 10) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0x3300330033003300,6,[0,2,5,4],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[1,4,2,3],true) := mkSlice (w := 33) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (0x2222222222222222,6,[4,5,3,2],true) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[3,2,4,5,0],false) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,6,[1,4,0,3],true) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0x333300003333,6,[2,5,0,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0xa0a0a0a,4,[1,3,4],true) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0x303030303030303,6,[0,3,4,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0xc000c000c000c00,4,[0,4,5],false) := mkSlice (w := 10) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,3,4],true) := mkSlice (w := 33) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0x3300330000000000,4,[0,4,2],true) := mkSlice (w := 40) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (0x22222222,4,[2,4,3],true) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (43690,4,[1,2,3],true) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[1,5,3,2],true) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,6,[5,2,4,0,1],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0xc0c00000c0c00000,3,[3,5,0],false) := mkSlice (w := 22) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0x22002200220022,3,[4,2,5],true) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y23 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[1,4,2,5],true) := mkSlice (w := 1) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y24 : SliceProp true stop_R stop_T (0xf0000000f,3,[5,0,1],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y25 : SliceProp true stop_R stop_T (0xcccc000000000000,3,[3,2,0],false) := mkSlice (w := 50) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y26 : SliceProp true stop_R stop_T (0xaaaa00000000,3,[1,3,2],true) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y27 : SliceProp true stop_R stop_T (0x330000003300,3,[2,5,0],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y28 : SliceProp true stop_R stop_T (0xc0c00000c0c0,3,[3,5,0],false) := mkSlice (w := 6) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y29 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[3,2,5,0],false) := mkSlice (w := 18) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y30 : SliceProp true stop_R stop_T (0x30300000303,3,[5,0,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,stop_y23,stop_y24,stop_y25,stop_y26,stop_y27,stop_y28,stop_y29,stop_y30,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(14,[]),(24,[]),(12,[]),(21,[]),(25,[]),(22,[]),(20,[]),(19,[]),(18,[]),(15,[]),(23,[]),(16,[]),(17,[]),(6,[]),(29,[]),(12,[(1,0,1)]),(7,[]),(8,[]),(8,[(1,0,3)]),(27,[]),(10,[]),(4,[]),(5,[]),(18,[(1,0,2)]),(17,[(1,0,1)]),(19,[(1,0,2)]),(9,[]),(30,[]),(11,[]),(7,[(1,0,3)]),(1,[]),(6,[(1,1,3)]),(28,[]),(3,[]),(2,[]),(8,[(2,0,3)]),(26,[]),(7,[(1,0,3),(1,1,2)]),(4,[(1,1,2)]),(5,[(3,0,2)]),(0,[]),(13,[]),(0,[(1,0,3),(0,1,2)]),(7,[(1,0,3),(2,1,2)]),(14,[(3,0,2)]),(15,[(1,0,1)]),(1,[(1,1,3),(0,5,4)]),(1,[(0,1,4)]),(2,[(0,0,1)]),(0,[(0,1,2),(2,4,5)]),(5,[(1,0,3)]),(5,[(2,0,1),(3,4,2)]),(6,[(2,0,3)]),(1,[(3,1,4)]),(0,[(0,1,2)]),(0,[(3,0,3),(0,1,2)]),(1,[(1,1,3)]),(0,[(0,1,2),(1,0,5),(1,0,3)]),(0,[(2,1,3),(0,1,2)]),(0,[(3,0,1),(0,1,2)]),(0,[(3,0,1),(3,0,3),(0,1,2)]),(0,[(1,0,3),(3,5,1),(0,1,2)]),(0,[(0,1,2),(1,0,5)]),(0,[(0,1,2),(1,0,3),(0,5,6)]),(0,[(0,1,2),(1,3,5)]),(0,[(1,0,3),(2,1,2)]),(1,[(0,1,4),(1,3,5)]),(1,[(3,0,4)]),(0,[(0,1,2),(1,0,3),(2,5,6)]),(2,[(1,0,4),(0,5,1)]),(1,[(3,1,4),(1,1,3),(0,6,4)]),(0,[(1,0,3),(0,2,5),(2,1,6),(0,1,2)]),(16,[(1,1,2)]),(7,[(1,1,3)]),(4,[(0,0,3),(1,1,2)]),(0,[(1,0,3),(3,5,1)]),(0,[(1,0,3),(2,2,5)]),(3,[(1,2,3),(0,4,5)]),(0,[(1,0,3),(0,2,5),(0,1,2)]),(8,[(1,2,3)]),(0,[(0,1,2),(1,0,3),(3,5,6)]),(4,[(2,1,2)]),(1,[(1,0,1)]),(6,[(2,0,1)]),(2,[(1,0,4)]),(1,[(3,0,4),(1,2,5)]),(2,[(1,0,4),(0,0,2),(3,6,1)]),(0,[(3,0,1),(3,5,4)]),(2,[(2,0,2),(3,5,1)]),(6,[(3,1,3)]),(1,[(0,1,4),(1,1,3)]),(2,[(0,0,2),(3,5,1)]),(2,[(2,0,2)]),(5,[(2,0,3)]),(1,[(3,0,4),(1,1,3),(0,6,4)]),(2,[(2,1,2)]),(1,[(3,0,4),(1,1,3)]),(0,[(1,0,3),(0,5,1)]),(0,[(3,0,3),(2,1,2)]),(0,[(0,1,2),(2,1,3),(1,0,3)]),(0,[(3,0,1),(0,1,2),(1,0,6)]),(3,[(3,0,1),(1,5,4),(1,2,3)]),(1,[(0,1,4),(3,1,4)]),(0,[(2,1,2),(0,1,2),(2,4,6)]),(0,[(0,1,2),(1,3,5),(2,1,3)]),(2,[(1,0,4),(0,0,2)]),(8,[(1,0,2)]),(2,[(3,0,1),(2,5,4)]),(0,[(0,1,2),(3,3,5)]),(0,[(0,1,2),(3,0,5)]),(1,[(3,3,4)]),(0,[(1,0,3),(0,2,5)]),(2,[(2,1,2),(1,0,4),(0,6,1)]),(0,[(3,0,1),(0,1,2),(2,4,6),(3,0,3)]),(2,[(2,1,4),(1,5,0)]),(0,[(2,2,3),(3,5,1)]),(2,[(1,0,4),(0,5,1),(1,1,3)]),(2,[(1,0,4),(0,0,1)]),(2,[(0,0,1),(1,4,5)]),(2,[(3,0,1)]),(0,[(1,0,3),(2,2,3),(3,6,1)]),(1,[(1,1,3),(0,5,4),(1,2,6)]),(1,[(0,1,4),(1,2,5)]),(1,[(3,0,1)]),(0,[(0,1,2),(1,0,3),(3,3,5)]),(1,[(3,1,4),(1,0,5)]),(0,[(3,0,1),(0,1,2),(3,3,6)]),(5,[(1,0,2)]),(1,[(3,1,4),(3,3,5)]),(0,[(0,1,2),(2,1,3),(3,0,5)]),(1,[(3,1,4),(1,1,3),(0,6,4),(1,2,7)]),(0,[(2,1,2)]),(1,[(3,1,4),(1,1,3)]),(6,[(1,0,2),(1,1,3)]),(2,[(2,1,4)]),(0,[(0,1,2),(1,4,5)]),(0,[(0,1,2),(2,4,5),(1,0,3)]),(1,[(0,0,4)]),(0,[(2,1,3),(1,5,0),(0,1,2),(1,0,3)]),(1,[(3,3,4),(1,5,1)]),(1,[(3,3,4),(2,5,1),(0,1,4)]),(1,[(3,3,4),(2,5,1)]),(1,[(3,0,4),(3,5,1),(1,2,5)]),(0,[(1,0,3),(3,5,1),(2,4,6)]),(1,[(3,0,4),(2,1,5)]),(1,[(3,1,4),(3,0,5)]),(0,[(3,0,1),(0,1,2),(1,6,0),(1,4,6)]),(2,[(0,1,2)]),(0,[(3,0,1),(0,1,2),(1,6,4),(3,0,3)]),(1,[(3,1,4),(3,0,1)]),(0,[(0,1,2),(2,4,5),(3,0,3)]),(3,[(3,2,4)]),(2,[(3,2,3)]),(5,[(2,2,3)]),(20,[(2,3,4)]),(0,[(1,0,3),(3,5,1),(1,4,6)]),(0,[(0,1,2),(1,4,5),(1,0,3)]),(1,[(3,0,4),(0,0,4)]),(0,[(1,0,3),(3,5,1),(0,1,5)]),(0,[(0,1,2),(2,1,3),(1,0,3),(3,5,7)]),(4,[(0,0,3)]),(1,[(3,0,4),(2,0,1)]),(0,[(0,1,2),(1,0,3),(3,5,6),(2,1,6)]),(1,[(0,0,1)]),(1,[(0,0,1),(3,5,4)]),(2,[(1,0,4),(3,2,3)]),(8,[(1,2,3),(1,0,3)]),(1,[(3,0,1),(3,5,4)]),(7,[(1,1,2)]),(2,[(1,0,4),(0,5,1),(3,2,6)]),(4,[(2,0,2)]),(1,[(3,0,1),(1,5,3),(0,4,6)]),(2,[(1,0,4),(0,5,1),(1,2,6)]),(2,[(3,1,3)]),(1,[(3,0,1),(1,5,3)]),(2,[(3,1,3),(1,0,4)]),(0,[(1,0,3),(2,2,3),(1,6,0)]),(1,[(3,1,3),(3,0,4),(3,6,2)]),(7,[(2,1,2)]),(0,[(0,1,2),(1,0,5),(1,3,6)]),(1,[(3,0,4),(3,3,4),(2,6,1)]),(0,[(0,1,2),(1,3,5),(1,0,3),(3,0,6)]),(0,[(0,1,2),(1,0,3),(2,2,6)]),(0,[(0,1,2),(3,0,2),(1,6,3)]),(10,[(1,0,3)]),(1,[(1,1,3),(2,0,1)]),(2,[(0,0,2)]),(1,[(1,1,3),(0,0,1)]),(7,[(1,2,3)]),(0,[(1,0,3),(3,0,4)]),(0,[(0,1,2),(1,0,5),(3,3,6)]),(1,[(3,0,4),(0,0,1)]),(1,[(3,3,4),(0,0,1)]),(0,[(1,0,3)]),(0,[(0,1,2),(1,0,3),(1,5,6)]),(1,[(3,1,4),(2,0,5)]),(0,[(0,1,2),(1,0,3),(2,5,6),(2,1,7)]),(0,[(3,0,1),(1,5,4)]),(1,[(0,1,4),(2,5,0)]),(1,[(1,1,3),(2,0,1),(3,6,4)]),(1,[(3,1,4),(0,0,1)]),(0,[(0,1,2),(1,4,5),(3,0,3)]),(0,[(3,0,1),(1,5,3)]),(2,[(3,0,1),(2,5,4),(3,1,3)]),(0,[(0,1,2),(3,3,5),(1,0,6),(1,0,3)]),(0,[(0,1,2),(3,3,5),(1,0,6)]),(7,[(1,2,3),(1,1,2)]),(0,[(0,1,2),(2,2,3),(3,6,1),(1,0,3)]),(0,[(3,0,1),(0,5,2),(1,4,5),(3,0,3)]),(0,[(0,1,2),(2,2,3),(3,6,1)]),(0,[(0,1,2),(1,3,5),(3,0,6)]),(0,[(0,1,2),(1,3,5),(1,0,3)]),(3,[(0,1,4),(3,2,5)]),(1,[(1,1,3),(0,5,4),(0,0,1)]),(1,[(1,1,3),(0,5,4),(0,0,1),(3,7,4)]),(0,[(1,0,3),(0,2,5),(2,1,6)]),(2,[(1,0,4),(0,5,1),(0,0,2),(3,7,1)]),(1,[(1,0,2)]),(2,[(1,0,4),(0,5,1),(0,0,2)]),(1,[(3,0,4),(1,1,3),(0,6,4),(1,2,7)]),(3,[(0,1,4),(3,2,4)]),(0,[(0,1,4),(1,0,3)]),(3,[(0,1,4),(3,2,4),(1,6,0)]),(3,[(3,2,4),(3,5,1)]),(1,[(3,3,4),(2,5,1),(0,0,1)]),(3,[(0,1,4),(3,2,5),(1,0,6)]),(3,[(0,1,4),(3,2,4),(3,6,1)]),(3,[(0,1,4),(1,2,5),(3,3,6)]),(0,[(2,2,3),(1,5,0)]),(1,[(3,0,4),(1,2,5),(3,1,3)]),(4,[(2,0,2),(2,1,2)]),(13,[(0,0,1)]),(12,[(1,0,2)]),(13,[(0,0,1),(2,3,4)]),(1,[(2,0,1),(3,5,4)]),(1,[(0,0,1),(1,5,3)]),(0,[(1,0,3),(2,2,5),(2,1,6)]),(1,[(1,1,3),(0,0,1),(3,6,4)]),(0,[(1,0,3),(3,0,4),(2,2,5)]),(0,[(0,1,2),(1,5,0),(1,4,5),(1,0,3)]),(0,[(0,1,2),(1,5,0),(1,4,5)]),(1,[(1,1,3),(0,0,4)]),(1,[(1,1,3),(0,5,4),(2,0,1),(3,7,4)]),(1,[(2,0,1)]),(1,[(3,0,4),(1,1,5)]),(1,[(1,1,3),(0,5,4),(2,0,1)]),(10,[(1,0,3),(0,4,2)]),(6,[(1,0,1),(1,0,2),(1,1,3)]),(0,[(1,0,3),(2,4,5)]),(6,[(1,0,2),(3,1,3)]),(0,[(1,0,3),(3,5,1),(0,1,2),(1,0,7)]),(0,[(0,1,2),(2,1,2),(1,4,5),(1,0,3)]),(11,[(0,2,3)]),(4,[(1,1,2),(0,3,4)]),(0,[(1,0,3),(2,2,4)]),(3,[(1,0,4),(0,5,1),(1,3,6),(1,2,3)]),(11,[(0,2,3),(2,1,4)]),(4,[(1,0,2),(1,1,2)]),(9,[(3,1,4),(3,1,2)]),(2,[(1,0,4),(0,5,1),(1,2,6),(0,0,2)]),(0,[(1,0,3),(2,1,5),(2,2,6)]),(0,[(0,1,2),(1,0,3),(3,5,6),(2,5,6)]),(4,[(1,0,2)]),(0,[(3,0,4),(2,2,3)]),(0,[(1,0,3),(0,4,5)]),(0,[(1,0,3),(3,3,4),(1,6,0)]),(0,[(1,0,3),(3,0,4),(2,2,3)]),(0,[(1,0,3),(2,2,3)]),(1,[(0,0,1),(1,0,2)]),(3,[(1,2,3),(0,2,4)]),(0,[(1,0,3),(3,3,4)]),(0,[(3,0,3)]),(0,[(3,0,3),(0,2,4)]),(0,[(3,0,4)]),(0,[(1,0,3),(0,2,4)]),(0,[(1,2,3),(0,5,1),(1,0,6)]),(0,[(2,2,3)]),(0,[(2,2,3),(1,5,0),(0,1,6)]),(3,[(3,2,4),(1,5,3)]),(0,[(0,2,4)]),(0,[(3,3,4),(1,5,0)]),(0,[(3,3,4),(3,5,2)]),(1,[(2,1,2)]),(0,[(3,3,4)]),(0,[(3,0,2),(3,3,4)]),(0,[(2,2,4)]),(2,[(1,0,4),(2,5,2)]),(4,[(0,0,1)]),(0,[(1,0,2),(0,5,1),(1,3,6)]),(0,[(3,0,2),(3,5,1)]),(0,[(3,0,2)]),(0,[(3,0,2),(1,5,3)]),(0,[(3,0,2),(1,5,3),(0,1,6)]),(9,[(3,1,4),(3,5,3)]),(0,[(3,0,2),(3,3,4),(1,6,0)]),(0,[(3,0,3),(2,2,4)]),(0,[(1,0,3),(0,1,5),(2,2,6)]),(0,[(1,0,3),(2,1,5),(1,0,6),(1,4,6)]),(0,[(1,0,3),(2,1,5),(1,0,6)]),(5,[(1,1,3),(3,1,3),(3,5,2)]),(3,[(3,0,1),(1,5,4)]),(0,[(1,0,3),(3,0,4),(0,2,5)]),(0,[(1,0,3),(2,2,5),(1,0,6)]),(0,[(1,0,3),(3,2,5),(2,1,6),(1,0,7)]),(0,[(1,0,3),(3,2,5),(2,1,6),(2,4,7)]),(0,[(0,1,2),(1,0,5),(1,0,3),(3,5,7),(2,1,7)]),(0,[(0,1,2),(2,1,2),(1,3,5)]),(9,[(2,2,4)]),(0,[(3,0,1),(1,5,3),(0,1,2)]),(0,[(3,0,1),(0,2,5),(3,0,3)]),(0,[(0,1,2),(1,0,5),(2,1,6)]),(0,[(0,1,2),(1,0,5),(2,1,6),(1,0,3)]),(0,[(0,1,2),(1,0,5),(2,1,3)]),(0,[(0,1,2),(1,0,5),(2,1,3),(1,0,3)]),(0,[(0,1,2),(1,0,5),(2,1,3),(1,3,6)]),(0,[(0,1,2),(1,0,5),(1,0,3),(0,5,7)]),(0,[(0,1,2),(1,0,5),(1,0,3),(3,5,7),(2,1,8)]),(0,[(0,1,2),(1,0,5),(1,0,3),(3,5,7)]),(0,[(0,1,2),(2,1,2),(1,0,5),(1,0,3)]),(0,[(3,0,1),(0,2,5)]),(0,[(0,1,2),(1,0,5),(3,3,6),(2,1,7)]),(0,[(0,1,2),(3,0,2),(3,6,1)]),(0,[(3,0,1),(0,5,2),(2,4,5)]),(0,[(0,1,2),(3,0,5),(1,3,6)]),(0,[(0,1,2),(3,0,5),(1,3,6),(2,1,3)]),(0,[(0,1,2),(1,3,5),(2,1,3),(3,0,6)]),(0,[(0,1,2),(1,3,5),(2,1,6)]),(1,[(0,1,4),(3,1,4),(3,3,6)]),(0,[(3,0,1),(0,5,2),(1,4,5),(3,0,3),(2,7,8)]),(0,[(3,0,1),(0,5,2),(1,4,5)]),(0,[(3,0,1),(0,1,2),(2,2,3),(1,7,0)]),(0,[(3,0,1),(1,4,5),(3,0,3),(2,6,7)]),(0,[(3,0,1),(1,4,5),(0,1,2)]),(0,[(3,0,1),(1,4,5),(3,0,3)]),(0,[(3,0,1),(3,3,5)]),(0,[(3,0,1),(3,5,4),(2,2,3)]),(0,[(3,0,1),(2,4,5),(0,1,2),(3,0,3)]),(0,[(3,0,1),(2,4,5),(3,0,3)]),(0,[(3,0,1),(0,1,2),(1,3,6)]),(0,[(3,0,1),(0,1,2),(1,3,6),(3,0,7)]),(0,[(3,0,1),(0,1,2),(3,3,6),(2,5,7)]),(0,[(3,0,1),(0,1,2),(3,3,6),(1,0,7)]),(0,[(3,0,1),(0,5,2),(1,4,5),(3,6,7)]),(0,[(3,0,1),(0,1,2),(2,2,3)]),(0,[(1,0,3),(3,5,1),(0,1,2),(1,3,7),(3,0,8)]),(0,[(3,0,1),(3,0,3)]),(0,[(3,0,1),(2,2,3),(2,5,6)]),(0,[(3,0,1),(2,2,3),(1,6,0)]),(0,[(3,0,1),(2,2,3)]),(0,[(1,0,3),(3,5,1),(0,1,2),(1,3,7)]),(6,[(1,0,1),(1,0,2)]),(0,[(2,1,2),(0,1,2),(1,6,0),(1,4,6),(1,0,3)]),(0,[(0,1,2),(2,1,2),(1,6,3),(1,0,3),(3,0,7)]),(0,[(0,1,2),(2,1,2),(1,0,5)]),(0,[(0,1,4),(0,2,3)]),(0,[(2,1,3),(1,5,0),(1,0,3)]),(5,[(1,0,1)]),(0,[(2,1,3),(3,0,5)]),(0,[(2,1,3),(0,2,5)]),(2,[(2,1,2),(1,0,4)]),(0,[(2,1,3),(0,1,2),(1,4,6)]),(5,[(2,0,1)]),(0,[(2,1,3),(3,0,2)]),(0,[(2,1,3),(1,0,3)]),(0,[(2,1,3),(1,0,3),(0,1,6)]),(0,[(0,1,4),(0,0,2)]),(0,[(2,1,3),(1,5,0)]),(0,[(0,1,4)]),(0,[(0,1,4),(3,0,2)]),(0,[(0,1,4),(3,0,3)]),(0,[(0,1,4),(2,2,3)]),(2,[(3,1,3),(1,0,4),(0,0,2),(1,5,7)]),(2,[(3,1,3),(1,0,4),(0,0,2)]),(2,[(3,1,3),(1,5,2)]),(2,[(3,1,3),(0,0,2),(1,5,6)]),(2,[(3,1,3),(0,0,2)]),(2,[(3,1,3),(2,0,2),(3,6,1)]),(2,[(3,1,3),(2,0,2)]),(0,[(0,1,2),(3,0,2)]),(2,[(0,0,1),(2,1,2)]),(0,[(0,1,2),(1,0,3),(0,5,6),(1,5,6)]),(0,[(0,1,2),(1,0,3),(1,5,6),(2,1,6)]),(0,[(0,1,2),(1,5,0),(1,0,3),(0,2,7)]),(0,[(0,1,2),(1,5,0),(1,0,3),(3,2,7)]),(0,[(3,0,1),(0,5,2),(1,3,6)]),(4,[(2,1,2),(0,0,3)]),(8,[(2,1,2),(2,0,3)]),(0,[(0,1,2),(2,1,3),(3,0,2)]),(0,[(3,0,1)]),(3,[(3,0,1),(3,2,4)]),(3,[(1,0,4),(0,5,1),(1,3,6)]),(3,[(3,0,1),(3,2,4),(1,5,6)]),(0,[(0,1,2),(1,0,3),(1,5,6),(0,2,6)]),(10,[(3,0,2)]),(0,[(0,1,2),(1,0,3),(2,2,3),(1,7,0)]),(0,[(0,1,2),(1,0,3),(2,2,3)]),(0,[(0,1,2),(2,2,3),(1,6,0)]),(0,[(0,1,2),(2,2,3)]),(1,[(3,3,4),(3,0,1)]),(0,[(3,0,1),(1,4,5),(0,1,2),(3,0,3)]),(5,[(1,0,1),(1,1,3)]),(0,[(2,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,13,15,25,27,29,31,32,33,34,36,37,38,40,42,44,45,46,47,52,53,54,57,59,60,61,62,63],[0,2,3,4,5,6,7,8,9,10,11,12,14,16,17,18,19,20,21,22,23,24,26,28,30,35,39,41,43,48,49,50,51,55,56,58])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8192,32768,33554432,0x8000000,0x20000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM : List Nat := [1,4,8,16,32,64,128,256,512,1024,2048,4096,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,0x10000000,0x40000000,0x800000000,0x8000000000,0x20000000000,0x80000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x80000000000000,0x100000000000000,0x400000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 402 402 0xfffffffff 28 36 0x1000000000 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xfffff0f0fffff0f0,0xaa00aa00aa00aa00,0xffccffccffccffcc,0xaa88aa88aa88aa88,0xaa00aa00aa00aa,0xa0a0a0a0a0a0a0a,0xf0f00000f0f0000,0x2222222222222222,0xff00f000ff00f000,0xaaaa0000aaaa],[0xf0f0f0f00000000,0xa0a00000a0a,0x5577557700000000,0xeecceecceecceecc,0xfaf0faf0faf0faf0,0xaa0aaa00aa0aaa,0xaaaaa0a0aaaaa0a0,0x55ff55ff00000000,0x22002200220022,0xfaf8faf8faf8faf8,0xff00f000ff00f0,0xff000000ff00,0xf5f5f5f500000000,0xf0f0fff0f0f0fff0,0xaaaaaaaa00000000,0xaa00aa0aaa00aa0a],[0x55ff50f055ff50f0,0xf0f0a0a0f0f0a0a,0xffffaa00ffffaa00,0xf0000000f00,0x5555555500000000,0xaaaa00aaaaaa00aa,0xffff00000000,0xaaaaa0aaaaaaa0aa,0xff55f050ff55f050,0xffffffffaa00aa00,0xffffffffaa88aa88,0xaa00aa00ff00ff00,0xffffff00ffffff00,0xf000f000f000f00,0xccccffccccccffcc,0xffffaa88ffffaa88],[0xff00f500ff00f500,0xaa00a000aa00a000,0xf0f0f5f500000000,0xfffffaf0fffffaf0,0xffffaaaaffffaaaa,0xfffff5f500000000,0x8888aa888888aa88,0xf0f0fafaf0f0fafa,0xfff0fff0fff0fff0,0xffff00aaffff00aa,0xfffff0fafffff0fa,0xf0f000a0f0f000a,0xff00ff0000000000,0xa000a000a000a00,0xf0f0f000f0f0f00,0xf0f0ffff00000a0a],[0x5577507055775070,0xaa000000aa00,0xfffffff0fffffff0,0xffffffff0a0a0a0a,0xff00aa00ff00aa00,0xf0f0a000f0f0a00,0xaa88aa88ffccffcc,0xfffffaf8fffffaf8,0xf0f0faf0f0f0faf0,0xf0f00000000,0xfffffafafffffafa,0x5544554455445544,0xffcc0000ffcc,0xcccccfcccccccfcc,0xff00ff0aff00ff0a,0x88888a8888888a88],[0xfafafafafafafafa,0xfa00fa00fa00fa00,0xcfcccfcccfcccfcc,0xaa00ffffaa00aa00,0xffccfcccffccfccc,0xf0f0fffcf0f0fffc,0x5500550055005500,0xfffff0f000000000,0xf0f0fffff0f0f0f0,0xaa880000aa88,0xff00ff00000000,0x5555505055555050,0xffccffcccccccccc,0xff000000ff00ff00,0xf0faf0faf0faf0fa,0xaa00af00aa00af00],[0xa0000000a00,0xf0c00000f0c,0xf0f0faf8f0f0faf8,0xf8f8faf8f8f8faf8,0xf0f0a080f0f0a08,0xaa88a080aa88a080,0xaaa0aaa0aaa0aaa0,0xa000a000a000a,0xaaaaffaaaaaaffaa,0xa0aaa0aaa0aaa0aa,0xffff0a00ffff0a00,0xffffffff00000a0a,0xcecccecccecccecc,0xff00fa00ff00fa00,0x8a888a888a888a88,0xffaaffaaffaaffaa],[0xf5f0f5f0f5f0f5f0,0xffff0f00ffff0f00,0xffff00ff00000000,0xf5f5f5f5f0f0f0f0,0xff22ff22ff22ff22,0xf0c0f0c0f0c0f0c,0x3322332233223322,0xfff00000fff0,0xddccddccddccddcc,0xddddddddcccccccc,0xff55ff55ff00ff00,0xfaf0faf0fff0fff0,0xcccceecccccceecc,0xfaf00000faf0,0xa080a080a080a08,0xaaaaafaaaaaaafaa],[0x2222002222220022,0xffaafaaaffaafaaa,0x55005f0055005f00,0x7777557700000000,0xcc0fcc00cc0fcc,0xffff5555ffff0000,0xaaaaaa00aaaaaa00,0xaaaa0000aaaaaaaa,0xffff5500ffff5500,0xfafa0000fafa,0xffff0a0affff0a0a,0xa0a0aaa0a0a0aaa0,0xffccaa88ffccaa88,0xff0fff00000000,0xffccf0c0ffccf0c0,0xeecc0000eecc],[0xeecceeccffccffcc,0xa000a00ff00ff00,0x55ff55f500000000,0xaa88ffffaa88aa88,0xffff0a08ffff0a08,0xf5f7f5f700000000,0xaa88af8caa88af8c,0xfaf0fafafaf0fafa,0xffff557700000000,0xaaaaa0a2aaaaa0a2,0xa0800000a08,0xfaf80000faf8,0x2222202222222022,0xffffffffaa00aa0a,0xff55ff5500000000,0xaa00aa0000000000],[0xffaa0000ffaa,0xaa00aaaaaaaaaa,0xa0a0a0a00000000,0xaaaa00000000,0xffffff00ffff0000,0xf0a0f0a0f0a0f0a,0xffff555500000000,0xff005500ff005500,0xf0fff0fff0f0f0f0,0xaa000000aa,0xff00aa00ff00aa,0x3333222233332222,0xffff00ffffff0000,0xfffff5f5fffff0f0,0xaaaaa0a0fffff0f0,0xffaaf0a0ffaaf0a0],[0xff55ff50ff55ff50,0xa0a000a0a0a000a,0xfffff5f0fffff5f0,0xf0a00000f0a,0xfffffa00fffffa00,0xaaffa0f0aaffa0f0,0xffffaa00ffffff00,0xaa88aa8800000000,0xfff0faf0fff0faf0,0xf5f4f5f4f5f4f5f4,0xaaaaaaa0aaaaaaa0,0x3333323233333232,0xdddddcdcdddddcdc,0xff00fa00ff00fa,0xfac8fac8fac8fac8,0xffcceeccffcceecc],[0xff00f000fffff0f0,0xffff55ff00000000,0xff00f000ff00ff00,0xf5fff5ff00000000,0x5555ff550000ff00,0xaaffff00aa00aa,0xaaaa0022aaaa0022,0xfffff0fffffff0f0,0xaaaa000aaaaa000a,0x55ff55f500ff00f0,0xff0ff000ff0ff0,0xcc00cc00cc00cc,0x55555a5a55555a5a,0xff00fa0aff00fa0a,0xceccceccffccffcc,0xf0f0fefcf0f0fefc],[0xfaf8faf8fffcfffc,0xffff8a88ffff8a88,0xcccccecccccccecc,0xaa0faa00aa0faa,0x7577757700000000,0xff55f555ff00f000,0xe0c00000e0c,0x22022200220222,0xaa00a00aaa00a00a,0x880a8800880a88,0x7777757700000000,0x5577557700020002,0xaa22a022aa22a022,0x55775f7f00000a0a,0xfaf8fffdaa88aa88,0xf0fff0ff00000000],[0xfff0fff0f0f0f0f0,0xf500f500f500f500,0xfff0fff000000000,0xfa00fa00fa00fa,0x3232323232323232,0xffffff0000000000,0xf000f0000000000,0xff0000000000,0xaa00aa00aaaaaaaa,0xff00ffffff00ff00,0xaaaaaa00ffffff00,0xfafafaf0fafafaf0,0xf000a000f000a,0xaaa0aaa0fff0fff0,0xf00ff00ff00,0xfafafa00fafafa00],[0xaa88aa8888888888,0xffffaaa0ffffaaa0,0xfff0aaa0fff0aaa0,0xaaaa0a00aaaa0a00,0xfffffff0fffff0f0,0xfffff500fffff500,0xfff00000fff0fff0,0xfff0f5f0fff0f5f0,0xfff0f0f0fff0fff0,0xffff5544ffff5544,0xeecceecccccccccc,0xfff5fff5ff00ff00,0xfeccfeccfeccfecc,0xffffa0aaffffa0aa,0xf000a000f000a00,0xf5c4f5c4f5c4f5c4],[0xe0c0e0c0e0c0e0c,0xffcc5544ffcc5544,0xfafa00fafafa00fa,0xfafaf0fafafaf0fa,0x2222ff222222ff22,0xff00f0fffff0f0,0xa0a0a000a0a0a00,0xaaa00000aaa0,0xaaaaaa00aa00aa,0xffffaa88ffffffcc,0xa0a0aaa8a0a0aaa8,0xff00aa0aff00aa0a,0xaa88aa88aaaaaaaa,0xff77ff77ff00ff00,0xeecceccceecceccc,0xeeccefcceeccefcc],[0x5577002255770022,0xfaf0fff0faf0fff0,0xcfcccecccfcccecc,0xffaaf0aaffaaf0aa,0xfff5fff5aa00aa00,0xffccfeccffccfecc,0xf5fff5ff000a000a,0xcfcc8a88cfcc8a88,0xff0aaa00ff0aaa,0xc8c8fac8c8c8fac8,0xf0c0fac8f0c0fac8,0x55555f5500000f00,0xa080a08ffccffcc,0x55445f4c55445f4c,0xff0afa00ff0afa,0xffccfac8ffccfac8],[0xaa88a888aa88a888,0xff22f222ff22f222,0xf000ff0000000a,0x55ff55ff00aa00aa,0xff77f072ff77f072,0xf0f0fff500000000,0x5577507255775072,0xff22f022ff22f022,0xff88fa88ff88fa88,0xff44f544ff44f544,0xf000ff0000000a00,0x3030333300000202,0xfaf8fffcfaf8fffc,0x55cc5fcc55cc5fcc,0xf0f0ffff00000000,0xff30ff33ff00ff02],[0xf0f0f5ff0000000a,0x50705a7850705a78,0xf0c0ffcc00000a08,0x8a8a8888aaaaa8a8,0xaaa00aaaaaaa0aa]]
def stop_P3 : List (List Nat) := [[24,247]]
def stop_D3 : List (List Nat) := decS stop_W 3 [0xa6a994359d09894,0x10a7cc946]
set_option maxHeartbeats 0 in
theorem stop_I3 : LevelN true stop_T 3 stop_D3 := levelStep_fast (nl := 0) (nx := []) (decH stop_P3 2 [16]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_X3 := toC16 stop_D3
set_option maxHeartbeats 0 in
theorem stop_N3 : 3 = stop_D3.length := by decide +kernel
def stop_P4 : List (List Nat) := [[3,15,403,4,24,23,402,404,232,44,12,133]]
def stop_D4x0 : List (List Nat) := decS stop_W 32 [0x9991951b60a09195,0x6a563c0d099560a0,0x5620999c95160a09,0x60a7c1951b6209c9,0xdc6a56fa5ed0f951,0x79562096a94d5162,0x50d39b5d9516096a,0x7ed5056ed36c0295,0x9954320949d536c,0x95ec59209956590a,0x609b1d19563205d9,0x91d099536c092941,0x8ed56320949d563,0x6a5160ac1d195163,0x1ec2c1d1951b6209,0x39dc9545d62096a5,0x8a516e4d096a5162,0x160a09c954359d09,0x39b09894]
set_option maxHeartbeats 0 in
theorem stop_I4x0 : LevelN true stop_T 4 stop_D4x0 := levelStep_fast (nl := 3) (nx := stop_X3) (decH stop_P4 21 [0x9609541010105032,73614193]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4x1 : List (List Nat) := decS stop_W 14 [0xc209c9563099b1d5,0xcc951691d091951e,0x563a1d019d512097,0x9ed029563a1d0a3d,0xa9951590a07c536c,0x9560a0991a562096,0xcaed29430929d392,0x9c9536c5bed29536,90263]
set_option maxHeartbeats 0 in
theorem stop_I4x1 : LevelN true stop_T 4 stop_D4x1 := levelStep_fast (nl := 3) (nx := stop_X3) (decH stop_P4 9 [0x8080122297]) stop_cfg stop_I3 stop_N3 rfl (by decide +kernel)
def stop_D4 : List (List Nat) := (stop_D4x0 ++ stop_D4x1)
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := (LevelN_append stop_I4x0 stop_I4x1)
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 46 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[15,3,24,4,0,23,5,25,2,71,43,12,37,45,232,404],[420,19,403,436,11,402,130,434,422,419,413,439,443,427,433,412],[408,441,417,418,18,116,429,216,447,425,411,405,159,162,430,428],[426,442,242,1,410,44,214,407,421,444,406,432,435,437,438,113],[328,70,219,138,344,431,247,9,409,316,399,440,305,233,351,299],[352,261,31,146,371,416,415,446,142,423,445,414,259,424,230,336],[148]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0x9981d61093929195,0xa61ec42091966320,0x8206a94d6639b501,0xd9895166b2091966,0x30d6163eb09539b5,0x6685920996632099,0x92919643a1d20a3d,0x6160a0091a6140a0,0x50299dd61507cc89,0x919618207a69636c,0xb4d42091961640a0,0xb508966209991951,0x1491d20919650d39,0xd091961ec6209196,0x96439b098a5142a4,0x4309998a518207a8,0x2096a516009791a6,0x6aba60b6b9519516,0x96132097c8961682,23339164]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 46) (nx := stop_X4) (decH stop_P5 82 [0x1b32690a01970704,0x3ac545231a232796,0x12bc83a2b62a6935,0x31a5990390893b12,0xa1291b929794a4a9,0x45b6a60604b29cc5,0xc6a49b8b7b2b1b6b,0xdb1cbbbecabd]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x97c69616fa039f96,0x7966830a09961320,0x61b620919516807a,0x91969616a907a79,0xc19614207af96162,0x61b43eb20961650c,0x6250f8d616505cc9,0xa506a61625ea6a61,0x6a61625ca6a6164,0x6162091989616b95,0x20096a6142d90919,0x49cc616806a79616,0x9961620dc1a61607,0x1630a07c6630a009,0x7af961b65920096,0x29516b907a496162,0x5836c0295ac30939,0xa907a89643a20919,0x1b9507a89612]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 46) (nx := stop_X4) (decH stop_P5 53 [0xb8749d949049c9fc,0x74703970900d893a,0xeb8a17a4990bb86a,0x1010c010dfb01010,0xd4b0b9220dfb1010,48]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0x25ea6a614250f8d6,0xb8d61682008d614,0x142091989688d432,0x7a696162d909196,0x6132a4d0969612a9,0x9996150d35d98a,0xb1d6630a09956592,0x142097c196163009,0x7c19616b20919696,0x663209901d616209,0x30a009663209915d,0x5d64209add9951b6,0x32099b1d64320992,0xc5019616b907f964,0xa2061ab250c9616f,0x1fa20f989616bddf,0x98a895164a50a8d6,0x91a6165920dc6130,0x61625eac96620099,0x16298d0c9]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 46) (nx := stop_X4) (decH stop_P5 51 [0xa11a293b729b96cb,0x9273a9a40d01caa9,0xf97a894ba429379e,0x90606c9050d2f90a,0xa8b203ba5a01014e,3]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 32 [0x40d0c9616fc50c96,0xc96164a50c96162,0x96162ca74961625b,0xab208b49616fc074,0xa07496162ea74961,0xd6430a0999296164,0x27c9e8d6162ca773,0x196162ea735d616,0x620c909d61c6cdd5,0xb35d61620b3dc961,0x616b908b49616208,0x62a90c96162749c9,0x620091a66839b051,0xc9f9616208bf961b,0xc96165072c61620,0x96165779c9616b95,0x168fa079616fa200,0x99969663599b506,0x163209ddd66b32]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 46) (nx := stop_X4) (decH stop_P5 20 [0x3209dada60d890ca,0x153230970d8097b]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x4 : List (List Nat) := decS stop_W 32 [0x62009c9616209c95,0x97c643c0d209961,0x616edd5920615920,0x79b3d6150d92c19,0x61b430a092961659,0xdd592061b6420919,0xed20614209c9516f,0x206168079c961680,0x683d592096168c8d,0xa3d6632060d19d61,0x43209998966320db,0x929d2961350d92c6,0x6830999392964320,0x1901d6142091925d,0x162091915d616209,0x7a30d6ec6320996,0x1d6163c0d0096182,0x168c0d07618207a8,0x32099616378d0dc6,0x36c504c5b4d4]
set_option maxHeartbeats 0 in
theorem stop_I5x4 : LevelN true stop_T 5 stop_D5x4 := levelStep_fast (nl := 46) (nx := stop_X4) (decH stop_P5 54 [0xeadb1ceb4c3cea2c,0x890d4c80d8a469fa,0xc09b0dfaea6d9a0d,0x96c0ca0c05c0d2a5,0xae9039a94090390a,0xc17c8d0d1810469a,7]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x5 : List (List Nat) := decS stop_W 32 [0x9c1d196160a09195,0x96160a0091961620,0xc432099663209996,0x919636c1ed50296e,0x6b42091961b40a20,0x89620999391951b,0x60a80d009637b9b5,0x91954c4d2091951,0x966430a0996f4d42,0x209b1d19666b3209,0x9989616825a6a614,0x645d68206a663209,0x2ed2954391d2099,0x8961fa20d9f9636c,0x163205d09618fa20,0x9919640a20999196,0x61642096a66b4209,0xa00961633ed0d4d,0xd61ec59200961659,0xa1d0db6163a1d060,355]
set_option maxHeartbeats 0 in
theorem stop_I5x5 : LevelN true stop_T 5 stop_D5x5 := levelStep_fast (nl := 46) (nx := stop_X4) (decH stop_P5 70 [0x908c28c99c97a0b4,0xc921e0d2154a0b03,0x640323f0d019050,0x501d7929b94e9606,0xd59159159159f96b,0xb9940a59121d2111,0x5c3caa31d2c9a8a9,42]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x6 : List (List Nat) := decS stop_W 32 [0x1d00961668da9076,0x612a907a64d61639,0x9209c961630a0c1d,0x9295163209c96165,0x2a907ad8d633a093,0x9d61ec320c1d61,0xd6168209c9616592,0x592060d616592039,0xd6163263d60d616,0x634a060d61632ea6,0x920db61632cadb61,0x8951634a0db6165,0x961659009796839b,0x42099919616808b7,0xb200961609791956,0x961632ea096167,0x951632ca0961634a,0x8220dc961b209391,0xb796168e4d06a616,1485064]
set_option maxHeartbeats 0 in
theorem stop_I5x6 : LevelN true stop_T 5 stop_D5x6 := levelStep_fast (nl := 46) (nx := stop_X4) (decH stop_P5 37 [0x51d1010b041da9f9,0xa3232323da4a61d0,0x409492492495fa25,0x5b090d939d9]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x7 : List (List Nat) := decS stop_W 9 [0xa079f96168204ed6,0x989616fa502c616f,0x1b309392951502c1,0x99939295163098a5,0x77961ab508b79630,91626]
set_option maxHeartbeats 0 in
theorem stop_I5x7 : LevelN true stop_T 5 stop_D5x7 := levelStep_fast (nl := 46) (nx := stop_X4) (decH stop_P5 26 [0x71d199c0199c198,0xca050103ba01019,7078293]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := (((stop_D5x0 ++ stop_D5x1) ++ (stop_D5x2 ++ stop_D5x3)) ++ ((stop_D5x4 ++ stop_D5x5) ++ (stop_D5x6 ++ stop_D5x7)))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append (LevelN_append stop_I5x0 stop_I5x1) (LevelN_append stop_I5x2 stop_I5x3)) (LevelN_append (LevelN_append stop_I5x4 stop_I5x5) (LevelN_append stop_I5x6 stop_I5x7)))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 233 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[1,15,0,3,5,4,23,2,18,24,12,25,11,45,9,44],[19,37,7,8,35,43,14,39,27,74,70,29,31,60,13,51],[57,21,63,17,32,520,10,94,28,68,61,78,521,86,38,487],[121,441,470,459,41,402,506,415,440,488,442,103,629,430,522,80],[140,617,615,166,502,218,20,620,547,451,463,471,404,409,631,99],[503,449,454,133,89,450,104,100,556,558,566,489,634,496,505,628],[524,516,249,610,439,112,586,587,616,420,570,461,612,550,426,568],[418,562,569,407,413,564,479,578,431,453,36,565,410,417,437,138],[472,445,447,464,465,129,428,444,504,491,583,528,595,466,16,126],[537,507,538,438,622,552,436,460,177,613,483,584,633,518,618,180],[600,630,632,594,456,476,481,477,575,576,508,124,196,500,142,113],[515,517,625,535,585,523,525,627,548,603,526,621,169,606,608,614],[542,253,406,154,468,411,403,462,208,230,473,203,551,577,432,579],[624,580,452,429,199,85,561,435,532,478,251,250,414,519,495,245],[596,239,424,427,581,422,457,480,533,601,130,434,412,593,229,557],[455,446,448,425,467,181,405,458,72,555,433,213,127,474,421,237],[171,408,560,554,482,475,559,419,50,469,572,172,602,423,591,207],[204,510,492,494,541,623,499,501,546,573,514,206,71,509,563,553],[116,604,598,513,599,543,146,571,619,342,443,486,574,527,493,148],[485,46,597,588,170,590,536,607,609,611,531,530,224,539,544,540],[304,297,484,332,549,293,331,582,567,416,381,313,311,314,383,349],[106,6,340,226,225,341,222,330,324,317,159,258,79,162,318,380],[394,529,497,498,511,589,303,400,308,307,350,315,490,238,182,155],[327,320,374,219,360,257,256,376,385,233,386,255,231,605,176,392],[592,545,227,339,83,325,626,512,534,101,382,372]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0xd392961300939296,0x7165077a79718320,0x39296632506a94d,0x613a90392961332d,0x92919f9618073929,0x2d61434a20097103,0x2d63eb506432099c,0x989614320d9f972,0x51432a90a0d71432,0x325008d742099919,0x39614320d909716,0x432024d49718307d,0x20e96ac432092961,0xea714820d9197683,0x768320996143255a,0xa232d061434a20db,0x906ac83039296433,0x96483a2076433a2a,0xa90739296483a201,0x18309392961]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 211 [0x14a1c94a12291291,0xd024a3b923231cb2,0xd697fda969a9dcb1,0x4a34a32321313197,0x14a1c9b922912912,0x312912912cb12292,0x5969169469169ec2,0x29d95aa7d5938fd3,0x31bc1d38a535a35a,0xfde90195ea3fc5ea,0x4e1d614d1d161399,0x996912d6102df1d6,0x322900d24d9b7d69,0xd1afd13131313131,0x900d80090122d3bf,0x2dd7dc7d69616952,0x7d13131313119123,0x96a31931f7d22d3e,0x10d6a16a16a11913,0x314a1c94a2291291,0x8db9242d08db94a]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x9da69616820d9197,0x96163255aea71320,0x33a20f96183a2d03,0x2009616320d9f974,0x96132507a897433a,0xb4209196140a2091,0x197140a200919716,0x320d909716b42009,0x206a616320989616,0x29514320904d6168,0xa76b9507e9636c50,0x432098a616507791,0x9930d61632096961,0x6433a2a90774320,0x62a907e96433a25b,0x7a797132507a697,0x710cd4320dc71635,0x3201cd716350ba5c,0x49714b9207f97148,0x112d4207]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 223 [0x18d53539529820d0,0xfdb93b9351951953,0xa329d93aca28d19c,0xd9913110d6a11918,0x72d24d1d62d24252,0x9391938d30d7982d,0xd92d1a41a421a241,0x941a48d30d2a2de1,0x4c2db2d214219391,0xd29ad945ad2d1a6,0x1d35b53240d32292,0x25ea368d558d31bc,0x8d298d97d88d078d,0x3d2b8d2f2de2d0a,0xd76362a63aa63636,0xde7defddfdd8d7c8,0x707070700e13dff,0x12aaa1312a131312,0x3240d321ea50d313,0x23d5e8d360dc1d35,0x3919433d64f8d653,0x101013196196a19,0x39653d0743d01009,0x6b79403a57]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x20749714fc207497,0x9697cb483206144a,0x1ab2507897162571,0x19f97162019f9697,0x71635d98a61420d9,0x7beb50716359eb50,0x7112d4250197163,0xfc250197cb437b25,0xd77162a90769714,0x6b9507697142a90a,0x20097c71683eb061,0x1a61625018d6143,0x7cb43592507164a5,0x929196142077a49,0x1976257e9196142,0x70b62a90761ab625,0x507e1d7162a90789,0x9716b950789716b9,0x9e6d19614290d076,0x1620091a61420]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 137 [0xe08a919319db770d,0x843900d4fb29eb10,0x363d363d30303029,0x60d73d29990cd919,0xd540d32920e99019,0x83d0e8d09d242363,0xb31957993d0505f9,0xd12a9b129121278,0x7691cb2912ab2d1,0x89019d0891c0697,0x291ba3d189290289,0xd75999080d30e759,0x2c6141c3d9929db3,0xd22ba8d98d22b214,0x3d269d2559d49d39,13]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0x207f9719c6250c97,0x971ab620749719a4,0x625719614502c291,0x198971425072c70b,0x6142507a19716257,0xb6b95076142a907a,0x501a61ab25076970,0x971420919da616b9,0x3209996162019f98,0x49714859205a7bb4,0x69a2074971ab4207,0x1969719a25078971,0x425702d69719a257,0xd8a61620d919f971,0xcb637b25071435d1,0x7e9f96cb63592507,0x1971ab4250197420,0xa2a907697169a250,0x19614232d0769719,0x6b32096964200999,1]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 127 [0x723cda90df3de3d0,0x2b0d7590594c0a0d,0x5a8b99875999205c,0x79d73d08b6c05a07,0xe59059089d04c59,0x99d1391350e80d04,0x92923b3913913914,0xd146462904dc0d18,0xeb60e90dda6e94a9,0x4dca220daa470ea9,0x12c3093093032981,0xc3dd0d21c012c12a,0x9d0d316161414141,87182674]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0x20dc71274d02b396,0x714391d200971643,0xb68320616320097c,0x250c971680791a6c,0xf971425018d619c4,0x1425719897164207,0x7297142019f9897,0x14250786d714b9a9,0xd072971425ca7297,0x714fc50729714233,0xa5072971425b0729,0x1971430a09296144,0x62507a197164b950,0x507697162a907a61,0x961b4209195112d2,0x6420091971642091,0x205a7164fa20f971,0x7683200999716859,0x77a497164b90749,0x142a907897162]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 160 [0x3b9d439429b90b90,0x9d82292d9234dc9d,0x309131f9d58de9dd,0xf944d03d3d2303d2,0x595a80e7c8ba7d05,0xe0d299b19394a987,0x9aaa9a0e090e754d,0xe99c0e664d6b0ea,0xde0d237e0e664d6d,0x992ab9919384d74,0xada3d0ab6c06c02,0x49462d4939f0eb1d,0xd49392c391ad92d4,0x2d239b4d1ada4d94,0x9d30d4c4da2d1a7,0x891a2621a2f1d94d,0x9b00dfb81a426891,0x969169d4d522ad1a,0x2a05ae4d992ab990,2693913]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0x9507a614b9507897,0xb9964320dc99616b,0x713b6250c9748202,0x7a497143a1d20db,0x714320098971632,0x73929196437b3a25,0x7897148b90729715,0x7148201989714820,0xdb297ac432028d89,0xd7168207a614320,0x420979196148320a,0x7d79716820ba1a71,0x162506aaa7163501,0x3a2077162506a2a7,0x2974833a20097483,0x3097929613a90739,0xa771425a0d719714,0x19a8207697162506,0x839b08a60b682076,0x14250ea1a74]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 168 [0xe4d01e80d09929d0,0x416e91e91e91b3d0,0x4ad3ade3d04e9141,0x9b1b198a45a992ab,0x92b92a9593193293,0xd4a959b92a9592a,0x3904291b1939039e,0xd68a5adf4d299b19,0x52d0ab6c08020664,0x64964964966ad53d,0x2d0b7d498c649649,0xd8ad83d27697ad5f,0x939f993d29adf993,0x9b9196a198a196a1,0x493498a49b924a1c,0x9980d20194919493,0xa0890d0d3a7592,0x905d319319389089,0x5bad44d19aad31]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0xb63b950616507cc6,0x2c19697165075c60,0x7163508a1a71250,0x2052d6971632cd25,0x7961b6320096143,0x71632538d66e0d83,0x506a79716348d250,0x964370d209996163,0x3a2019f9643a2571,0x3929718307392974,0x6168207897183009,0x120939195148207a,0xa505a71682019897,0x9716459200971634,0x2506aaa716830d97,0x9076143207a49714,0x3a258d084d743a2a,0x7797125077a69743,0x19c65077971ab650,0x1420919696]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 164 [0x59eb090dcad1c070,0xa02059059089d4c0,0xa0dc3d30dad73c23,0x4da0d49119d4915d,0x49dead497b49549a,0xdfad7fad7dc30509,0xe96911916912a103,0x96a71939196a1961,0x1c9b928d196a10d1,0x92902b924a1c94a2,0x1905a0291b52d18,0xa21a20bd43d08b6c,0x904b12d1b4dc9121,0x31bd29c0d25d1892,0x2bad44d029c022bd,0x13bd196ad9da8bf9,0x646235d011e73d19,0x6d2d46199b626264,1029674]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x39b20618372d0396,0x96150d3508a89748,0x1320dc39618202b3,0x820c971632009897,0xf961303929f96164,0x4b95729197120739,0x9295144a50291971,0x6125077a89713093,0x16820769716350cc,0x24d1971200939196,0x6168201969714250,0x59505c61432e3d09,0x1a716359f0d50716,0x6250ca1a716250ea,0xa0d7718039291961,0x6163200969714820,0x432538d61683f0d0,0x60d714348d25071,0x6135d98a89616432,0x43209953d]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 176 [0xbd1945d319b92020,0x29129b90b9035bd4,0x8955d2291c91c9b9,0x6bd1bd0291c0d1b1,0xd165db94a121e65d,0x7c1b0db9b0d7c165,0xa5931e71c9b0d7c1,0xa75d22d13131313e,0x1c995d185dc914ae,0xad75041eb3da3d99,0x260d43d29051c05c,0xcb121c9229129121,0xa1212a19131fb429,0xd05095e3d05f9012,0x12912129ad38ad83,0x29fb60d2901cb229,0xa7bd5f93091fa131,0x838bd594bd35932d,0x19bd41414]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0xa9077143c0d20097,0x148c0d20771468d2,0x320097163256aba7,0x976320099961ec4,0x32a90e9614320a4d,0x207e9663b950e966,0xdc743209901d668,0x4d432009714378d2,0x99616b4bc200971b,0xd20099964323cd09,0x7188d432052d744c,0x2b996140a80d2009,0x71ec632009742009,0x96971430a00929,0x716430a009716b32,0xb957196166b32009,0x98c716b950719716,0x62501971d7162501,0x233d0761625ca761,0x2508b616fc507616,427]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 198 [0x1d2a5d4f0d23f8d4,0xd11d69f2d53a240,0xb5d6918915aaad93,0xd691bbdabd09c5d1,0x9d959dcbd668d102,0x70109118d99d8a1,0x9d46401009010101,0xbd9bd39dbd1d5d6b,0x918a1fbd3fbd6d9e,0xe9139161e916e91e,0x3230cd161e916e91,0x16142c41414121cd,0xd54cdabd3cd2cd16,0xd6b2de0d1285cde5,0x429372df5d6d2dd0,0x28e5d3a2d06d42cd,0x26bac704c5902024,0x5920c8251e7592ac,0x16d6cd07590c82a9,0xd0c060226d020a90,0x3d61e21d07070d7c,220431]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0x6298d0761625ea76,0xd076163a9077971,0xb076164a50761624,0x71fa250d91971625,0xa5019616250a8daa,0xa6164a5019aa7164,0xc6168202b6168308,0x110d63209616320d,0xea797168592020d7,0x16250c971d716350,0xc92a716250c9aa7,0xc74320dba3d61625,0x74971d716207498,0x2a71620749aa7162,0x25d9198971620749,0x50722d437b250714,0x33a2084d7ac437b2,0x907614250cc19748,0x7716250ca7716b9a,23220458]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 176 [0xa0b0231d08cd36d0,0x9492094909490a00,0x1e0200a00a0b0200,0xd260226d02070db7,0x727907909cd29914,0xd3845d5327929cd,0xd109080808038385,0x97adacd1291898db,0x3150d31581e81318,0xbbccd2b0bcd13212,0x1da1e91e41d31d73,0x46decd46ddcd41d2,0x70dbc28fcd63ad46,0x878970d51d28a989,0x92dbbc992db51d82,0x6d339356d3393a95,0x201c754d25a2195,0xbc6cd20906b7a07a,0x51d36d236d2]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0x2c19716250ea197,0x16507919aa711c65,0x99939743c4d20096,0xd616320d4d683200,0x50ea8b7432052db8,0x96163e4d506a7162,0x2074943d716b9074,0x20961420749cc714,0xb450d32507114d43,0x8b6142501943d7c,0xd71625cd076162a9,0x3508b79716820730,0x9197165950779716,0x3200981d711c250d,0x1d61650d3eb50716,0x16207f961626cd06,0x925196162078b497,0x1961657791960b4b,0x162508b19716b950,0x6257c9616b9508b6,1]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 185 [0x959279b1e61d280,0x9130dd4140959092,0x80c1e866d42d691c,0x10cd414141009080,0xd1ea913da91dd41d,0xd76d7e1e6b7a78d2,0xd2aa2aa79972dde4,0x902e1f1e1390d754,0xb86d031321aa314,0xa9a0296d0ca9a0,0xc09209dc0bd01d0a,0xa6d090a71d39c09d,0x5d7d22b2f0db6d0,0xca16b3a13a090808,0x981dca2817c189ab,0xc012ef3d76d78929,0x9092590959209594,0x9702702727259095,0xc6d075929982ca79,0x1d04dd3dd076d22e,7]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0x20781d7162507c97,0x919616209195168,0x19716fa20f961620,0xfa507919716250c9,0x7cd610c3250d9716,0xb432009997143209,0x797163200930d76,0x68cd5061d6168359,0x29716b0d35907971,0x7e93919648320999,0x3b906160c2507725,0xa610c250d9197168,0x39cd08a614390d08,0x974832099969714,0x685920c971685920,0x7b2507168320c971,0x16b0d320c9722d63,0xca773d6142ca7496,0x2507168307797142,0x625d919897160cfa,1]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 179 [0x1d3dd21dc6d86d28,0x5dd82d26ad01d088,0x1a4d891e9d6dd4cd,0x21218918c21a202d,0xd20d189c2dd6d21,0xd3bca32ed6d2129c,0x283b0e6d2ad04d14,0xa4ba4ba4f6d09e6d,0x924de1d46ba4ba4b,0x42e33d2f0dbae94e,0x8a17dd3bb7070702,0xa969a969a91942d1,0x5c23a03a99069a90,0x43a6da9303037a20,0x5030b0231968a643,0xdd0307d52e8ddc7d,0x2e3bdd020b02add9,0xda4bf902f9256d36,0x72e16d64bca9da5a,0x961d209209490949,39289]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 32 [0x59250711c3250d97,0x7163592009716acd,0x90497971637b2049,0x77433a258d061635,0x4fa20f9614250f7d,0x91961625d9196971,0x71fa325089716807,0x55a6a71625093d19,0x9716c8d325071632,0x920b3d71b430a200,0x7cb650d325071685,0xcd250761637b5079,0x2c6165078b7974b,0x2061483098a61635,0x71667dbc206168bc,0x5a5c7137b508a89,0x20616842d2061635,0x168592044d71687b,0x6834a06168320ea7,0x16897d2061]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 134 [0x9382bdd820b82f6d,0x2092992482e31930,0x89098c209890917d,0x92e8cdde2d5825d2,0x5d62d39474d1ddd8,0x393bd393bb323941,0x959090a71d09597,0x579757957935d96d,0xaa4345795f6d795c,0x8205050820343434,0x50508038edd5050,0x29a205050555d4b,0x301315795ec79fdd]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x13 : List (List Nat) := decS stop_W 32 [0x93d797168320ca7,0x716ccd42d2061635,0x501a716b0d32044d,0x743dcd2506163f0d,0x3209296cb632501a,0xd1968320e93961b4,0x1432ecd061420953,0x209696163250fcd7,0x939616830a061b43,0x97f4d48320683209,0x2028d89716830a00,0x964320999296433a,0xb432099643209996,0xdd0616832005d76,0x6142091901d61432,0x32502dd714321dd0,0xba716325eaba716,0x163250b7d71634a5,0x203dd76432009997,0x639b5054833a]
set_option maxHeartbeats 0 in
theorem stop_I6x13 : LevelN true stop_T 6 stop_D6x13 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 177 [0x5080bb527d02fa2,0x930ed30ed70d9f95,0x4939495493949394,0x985da2e491ddd74d,0x39479ebd42469104,0x7b383424240dd194,0x67b5b2e2a5391ed5,0x96132137a27a57b5,0xd4dc2e7a24346966,0x3917dd1f4d5ad7a2,0x611984d12afc1391,0xd1965639fc63995d,0x42ed11d06d23d624,0x9d434b6d2046d2e6,0xa43ed1943941a42c,0x95e2e08341ac4d41,0x1dd5d06df5d85707,0x9e946fc23d1f1d41,0xdad54ed45d091]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x14 : List (List Nat) := decS stop_W 32 [0x8207396483c4d206,0x3929618308a8960b,0x62a907e9396833a0,0x3204dd71b3200939,0x1a71632505dd7168,0x430a20996cb43250,0x915d7163200901d7,0x6b48320997163200,0x925d732a90e9396,0x1432009b1d714320,0x9c1d73200999396,0x64830a2099716320,0x250198971683c0d0,0x91a78207e939610c,0x654d320097164200,0x25077433a2092961,0x61fa2501989711c6,0x6fa250716274d02b,0xb611c6507919711c,0x630a00961623d502,1]
set_option maxHeartbeats 0 in
theorem stop_I6x14 : LevelN true stop_T 6 stop_D6x14 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 207 [0x383c90f2e0c90434,0x31313185ed3805d5,0x6d01010103f4d75d,0x6ed4991d7b497b16,0xbb49b4d91d85d491,0x3ec5df5d1413fa0,0x8937d34dba7ed11d,0x34db6dc4dd5d37d1,0x6ddbbd37d18955d2,0xed79196910394394,0xd32ed198a22938d7,0x66d1696c916e5d48,0x18edd912d6995d16,0xd45dd3cd9ed1899a,0x5f0d7901d39439d4,0x3e01010103c39579,0x2b32369d3daaed11,0x191bed131bed1312,0x4d5c23a03a775d31,0x590961d209080800,0xed7a270705909209,0xa3c5db5d15d1d9d9,0xe1cd23e382dc2d27,0x39dced18ed33]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x15 : List (List Nat) := decS stop_W 32 [0x764d71b6b4320097,0x1432d7d096162a90,0x7d8d7f4d4320096,0x11c25019897162a9,0x68b9076163b9a906,0xeb501a739b508951,0x6a7165920b3d6163,0x6320c9e8d7164820,0xea497163b9074971,0x971634a049616320,0x163fc50616320ca4,0x3eb20961ab592506,0xd061659250ea714,0x716594a506165924,0x63d07163240d63d0,0x6320ea35d71634a5,0xea7163240d0ea71,0x61632060d61634a5,0x60daa71634a40d0,0x16325bf1d071632]
set_option maxHeartbeats 0 in
theorem stop_I6x15 : LevelN true stop_T 6 stop_D6x15 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 163 [0x479d2a5d394592d6,0xd93ed414ba4ba4ba,0x37a3c20ada5d081,0x906b7a0ac020302,0x9edd5bd509c8d8bd,0xdadd043e07d505d0,0x4dd23bf9b8daedde,0x1d8272dd26bac2ac,0x7cdbc837db253e35,0x60521d0563e50c05,0x36240d31ed63b962,0x5f905dcd047d41d2,0x903a033aeed46df9,0xd21dd57dfa790d97,0x90579057d203fa8c,0xbd20b83e5b73e207,0xa5020fed247d5b27,0x20347dfed57deed3]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x16 : List (List Nat) := decS stop_W 32 [0x50ca716320ca73d7,0x616325b0ca716592,0x165925b0616320db,0x20db2a71634a5b06,0x2971632049c97163,0x45075c29714507cc,0x2a90612507cc6971,0x2076168208b61659,0x197168fa20616b0d,0x16bb32096167b250,0x6dd3206163009796,0xd4d71682061d616,0xf9616820c9616832,0x7163b90496165920,0x9207497163208b49,0x77961659b9506165,0x961607919f961680,0x59507919716502c1,0x143098a516]
set_option maxHeartbeats 0 in
theorem stop_I6x16 : LevelN true stop_T 6 stop_D6x16 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 226 [0xa1d23fa16d2a1dfa,0x29226dfcd5b4ad20,0x5ecd00fd20fd5b2,0x2da1dfa50790532d,0x3e793eeb81d3b823,0xc3e7eb0b3e99392a,0xe04b050586d052b0,0xa9a029c0ca9ad3,0x17d25d02d6d4b00a,0x1350d15ba8138232,0x4909549094913212,0x9d3d67d5098c209,0x3090808080385349,0xfd0bcd3b0be3e080,0xb6bdccd3b2fd8dd1,0xaf3e87d2b87d77d4,0x372733a87d3fd3bc,0x82704e799cad9837,0x949c6d0314e81d32,0x9094953d9c092490,0x9e6d20928c092094,0x9261d5c798909890,0x1409253ca6d27977,0x4aad2a5edea43143,0x2aeaa9d2aeaaa]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x17 : List (List Nat) := decS stop_W 32 [0x323d5061634d3206,0x9aa716592009616,0x716320092a716320,0x3207dd61635079c9,0x9196ac350394c616,0x16fa350797142099,0x320097168205a1a7,0x61632093d4971b64,0xa9077960b2a90739,0x5d9616359508a716,0x61685920ba7163eb,0x32cadb61432f1ddb,0x59207145920f9614,0xb25739196168dd3,0x20096430a2009997,0x9971432ca0961459,0x7168590796648320,0x7971d745d632506a,0x61650779aa716507,21559840]
set_option maxHeartbeats 0 in
theorem stop_I6x17 : LevelN true stop_T 6 stop_D6x17 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 193 [0x9accced303738538,0xadf9d5cd07d0b4fd,0xdd1fd5fd9acccbde,0x267dcc2bdcc52fd9,0xd8fa22becfdd89a8,0xf977d71d2bb2ec27,0x7373735bf929af92,0xaa13913f7d3d8d73,0x9217d1391396139,0xd983947b594de2d2,0x490949c906ed0c90,0xd490949b1d96d092,0xacd5cdd0a905854e,0xad9dad979a1d424e,0x1d091d02da3fdd9d,0xdd1de984d1415909,0xcc5436fd434e91b5,0x5b394627d7942794,0xd367d77d9c23433d,0x88da0d75913d32de,0xa090a090a31d090a,0x4090a090a31d090,4]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x18 : List (List Nat) := decS stop_W 3 [0x20c9616883d59207,0x16b0d83d3207148]
set_option maxHeartbeats 0 in
theorem stop_I6x18 : LevelN true stop_T 6 stop_D6x18 := levelStep_fast (nl := 233) (nx := stop_X5) (decH stop_P6 12 [0x94b6fd434fd4b5fd,4166159]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := ((((stop_D6x0 ++ stop_D6x1) ++ (stop_D6x2 ++ stop_D6x3)) ++ ((stop_D6x4 ++ stop_D6x5) ++ (stop_D6x6 ++ (stop_D6x7 ++ stop_D6x8)))) ++ (((stop_D6x9 ++ stop_D6x10) ++ (stop_D6x11 ++ (stop_D6x12 ++ stop_D6x13))) ++ ((stop_D6x14 ++ stop_D6x15) ++ (stop_D6x16 ++ (stop_D6x17 ++ stop_D6x18)))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x0 stop_I6x1) (LevelN_append stop_I6x2 stop_I6x3)) (LevelN_append (LevelN_append stop_I6x4 stop_I6x5) (LevelN_append stop_I6x6 (LevelN_append stop_I6x7 stop_I6x8)))) (LevelN_append (LevelN_append (LevelN_append stop_I6x9 stop_I6x10) (LevelN_append stop_I6x11 (LevelN_append stop_I6x12 stop_I6x13))) (LevelN_append (LevelN_append stop_I6x14 stop_I6x15) (LevelN_append stop_I6x16 (LevelN_append stop_I6x17 stop_I6x18)))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 579 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[1,3,0,2,5,15,4,8,23,7,10,9,11,12,18,6],[29,17,39,19,14,13,31,22,25,21,46,38,24,16,45,50],[37,35,27,52,20,69,36,28,42,43,51,72,55,32,59,58],[66,81,40,118,49,89,90,57,80,62,93,88,64,79,117,73],[120,91,141,96,106,33,105,83,114,26,684,77,634,538,102,746],[94,685,539,136,156,139,128,751,209,70,571,523,85,469,112,464],[61,132,157,107,30,499,542,101,749,198,210,63,574,633,99,44],[34,504,573,607,589,759,785,41,170,524,714,722,153,109,108,215],[201,150,236,413,488,649,579,510,438,414,640,941,643,462,897,962],[482,641,613,635,543,489,609,408,517,518,439,938,514,569,748,682],[683,502,122,783,525,694,698,549,750,596,540,508,816,561,562,516],[870,625,700,926,769,968,770,555,554,127,145,740,652,143,966,713],[615,811,795,164,160,845,720,686,68,53,240,878,757,756,781,936],[904,176,78,937,953,431,458,854,505,520,246,587,931,435,161,428],[637,454,452,535,895,588,437,629,467,888,572,889,205,478,899,611],[614,626,474,891,473,919,584,430,422,826,586,451,853,610,402,433],[403,590,851,871,432,407,863,550,580,598,515,87,353,491,507,771],[423,718,541,719,476,688,547,636,642,646,485,736,526,490,194,594],[624,764,356,559,731,409,306,479,481,471,794,710,168,434,617,179],[211,546,651,557,956,662,959,665,666,667,175,692,639,942,503,943],[144,645,595,591,822,960,806,495,930,950,739,602,513,869,124,721],[690,712,976,695,724,961,808,158,792,190,741,923,76,818,875,47],[754,753,701,707,939,790,884,260,301,944,765,973,963,898,238,902],[903,913,916,965,296,406,309,619,459,612,578,947,644,654,180,734],[421,874,548,825,836,650,627,849,901,529,830,837,603,605,188,415],[630,183,420,441,929,796,355,862,426,178,427,322,456,429,564,411],[972,425,832,455,82,653,100,831,104,958,457,335,60,568,577,460],[661,855,866,868,834,604,733,468,492,494,470,638,511,887,876,418],[241,632,616,187,287,235,192,768,323,465,552,466,545,396,775,558],[726,484,647,582,648,583,689,500,623,732,608,622,480,410,487,449],[125,453,446,813,534,631,447,620,149,537,593,618,544,126,343,924],[556,793,472,530,800,969,859,678,444,442,390,680,881,135,506,883],[784,195,715,155,716,519,742,696,761,585,440,717,346,576,347,551],[563,560,404,900,501,597,424,531,819,475,779,521,522,191,581,498],[277,890,592,527,129,679,496,817,165,824,477,600,436,681,860,957],[847,970,872,412,803,798,448,234,486,566,509,772,977,786,797,200],[497,185,708,536,789,570,882,121,553,601,419,167,174,880,660,658],[172,763,838,445,443,657,668,606,528,416,512,663,687,711,975,182],[693,395,699,945,704,298,744,747,48,879,760,946,737,227,922,758],[809,979,893,971,752,493,805,782,852,807,773,702,776,873,743,780],[777,154,140,921,321,827,841,954,812,951,767,821,814,978,935,948],[815,111,949,927,846,823,844,755,857,877,703,169,735,933,896,705],[905,906,908,909,911,302,266,914,915,917,918,920,925,940,928,778],[244,955,788,802,115,329,980,858,964,171,103,664,275,450,333,373],[565,223,417,262,197,354,365,856,268,212,220,675,231,864,254,575],[288,294,848,599,292,384,265,483,730,974,405,804,387,655,463,865],[671,252,672,673,676,691,697,762,829,745,766,295,886,738,226,225],[222,828,774,669,461,967,842,801,892,952,656,628,810,835,843,377],[269,337,850,833,364,202,839,659,932,310,723,621,791,338,326,670],[725,799,375,312,532,885,934,727,840,820,907,729,910,912,787,894],[706,867,677,861,533,391,567,709,674,728]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0xd9497143b920497,0x7135039294c71432,0x3929197148202919,0x9642507e91971350,0x1432507a742a907e,0x25d1d7143250a0d7,0x714323d25071bb43,0x20097971432501ad,0x2071432009da7143,0xd432501a816b483,0x9f971432ad250711,0xac35039296143202,0x2507698143209296,0x7da7148207797163,0x1632501969814820,0x2d03961482019da7,0x9696439b2506132f,0x713203d039614320,0x3250ba8146d63250,0x1433c2009719c6]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 549 [0x9313a8d131312131,0x9319c9193b9a3d5,0x31d2ec2e12313093,0x1b8d31313131ba31,0x32d5f925252d2e13,0xc3df95b3d2c8d539,0x9342d28a23209235,0x38ac3d2311d20930,0x999199921d491949,0x94a1949199919991,0x9719319499949194,0x79693739949170f4,0x5bb69996985bb995,0x995850521d99bb69,0xe8dd8d0599499054,0xefb34a03030fbc93,0xa03e0fbf2e0f8de2,0x34913eda4ada349d,0x131e91009d1010da,0x5a807039031323e0,0xa85a819d5a19d5a8,0x29d5a85a495a0a85,0x55a39d85a85ad3d2,0x543933e58954270f,0xe3d3950a4950a50a,0x11a6a3c0a549db95,0x6a16916a11a6a11a,0x59de99a43e611a1,0x9012010101370fe9,0x3eec5ec5b5101016,0x2d53ef3d5795b955,0xf331db8d331d354,0xca21ca369d570f47,0xe7904d63e1525179,0x93eca83e57910a73,0x3e79570d170d795b,0xdca79d70dcab3e5a,0x9179157952170d29,0x3152d10920900910,0x14d41d52d329f2e1,0x93985a85a85a85a8,0xc3e55a24d85a85a4,0x5794939579543954,0x9597210d7b97b979,0x953955934d41d19b,0x395e3d3953953953,0x3e49323093230923,0x3e11ac911ae3e73d,0xa81898c91c9804df,0xa86b51d151d80a10,0x51d24e814e6804e1,0x1a16181a89d151d1,0x9323092349d1a868,0x670f310915913230,0x60d963131312101,0x9539539ba362d44d,0x5395395853953953,57]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x791a71632521d897,0x143b920749816350,0x2d396143250a0d78,0x1632521d6971320d,0x250ba818320ba397,0x1304939296182d43,0x92a9071434a20497,0x507148b92077143b,0x1632507898143fc2,0x5039616325019898,0x143508a3ad71372d,0x32504ad7163eb506,0x9814325056d714,0xd6325d9716b4832,0x25b071631d320611,0x713207493971434a,0x2507898433a2504c,0x7714325019898143,0x33a250197433a250,0x203919648320e964,24]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 437 [0x2b1ba10109134e01,0xd22b02b20d2b44e3,0x361d4c24c01a9d99,0xe3b9d1932354e319,0x9c3ec9d049da4964,0x9101323093230924,0xd9d5f98b5f910100,0x4e8b58b5e9d05252,0x60284e68b58b8a57,0x1342d8a098a30930,0x212f9d1994e121cb,0x1010c214a13254d1,0x10101690ad012010,0x1d0c24c1ad04c020,0xd493904c22ad0406,0x5ad014ad0101013a,0x290200902101072d,0x71d329a4e1315913,0x92b98cb9096ad82d,0xeb959329b4e280d0,0xd8a309597ad82dc4,0x29313109d313138a,0xdd4e64d094c13131,0x99ad09309d4e0974,0x303903293293aadb,0x3c70309b60303390,0x6a43cb96ae4e6ea4,0xbad1034e106a46a4,0x1f4e32327321010,0x10102cad0120101,0xd28a2328a209309,0x5e15e13132305e33,0xc9125e1313139312,0x913171d13290c90,0xc90992d90d71d329,0x95932969c969c969,0x91b095932d90d09b,0x49394939345e35e4,0x73eaddad49a2d1b7,0xd1b71b3f3d1b491b,0x8997349c8d1b49a2,0x9699958089969995,0xbdfad0899899bb9,0x3d281d281d23b299,0x2594d84dc]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0x250396146d432507,0x9616325056d7113d,0x1632505ad7483209,0x39f96110d4325d97,0x81432a9072981320,0xca298143b950729,0x69862507e9614325,0x4830a2071432a907,0x5076981830392961,0x6981820739619a32,0x3250ba814325002d,0x61432521d89713b6,0x320d9497433a2049,0x2a71436ad250716,0x6150739296433a25,0x2a907397132a9039,0x9c5d61632507a713,0x163250ba1a813503,0xa20098132009396,0x110d632501a81483]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 433 [0x31c9169310915913,0x590230932309231,0xf99580a899300903,0xbb99bb995855e770,0x585e75e865e99899,0x6026030a5e9995e8,0xe606036030b5e0ea,0x9ccb60691d6060c5,0xd9ccba1d9ccb3bcb,0xa1dcb530dcb42da1,0x9215b35e795242cb,0x34c101bd5b525b57,0xf0411ada4dd5e329,0x3293b4d741897870,0xd302bd3d8da0dc4d,0xbf91cf94f91c73a0,0x126bf91c6b86f966,0x1892e5e1210c20c2,0x25ac5210a1518912,0x4dac3bd69d515251,0x5bd4bd5c3d25e4dd,0xa27bd542d279d6bd,0x67bc6050b250b258,0xdb5cdb8bdf4df5e7,0xcabd59bd0b58a5c2,0x5c0b30d20b3be4d5,0x605d4131890420b5,0xc5e01ba744d060d9,0xb915d5973f3d4901,0x73093b9306e225d3,0x1717126e16e17121,0xbbd8a11d0937126e,0x27b27b336e8a3293,0xa20202527bcbd23b,0x1bd23bdbd508b08,0xd030fb02320203b2,0xebd46efb3ba030b1,0x9366e56e0fba4e0,0x2d76e09970f20923,0x1aca1a62dfbd0d96,0x6e586e0b50b3bca2,0xd84d23b79d5bdca9,0x420b25ca0b8b0b94,0xb6e421a6ea70f0c2,0xcd2d910c6e0c4242,55552]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0x32089719a4207497,0x19714832095d7148,0xb9250719814b9257,0x5078970b62507614,0x77981483b9207162,0x1483207da8148320,0x20a5d71625019897,0x207148320d971483,0x148320e3d7164859,0x920498164b0d3207,0x7ac4832029716435,0x4250197148320929,0x7714b92a907719a,0x14fc25077112d425,0xa25077182d425077,0x697144a250197144,0x8320099971483209,0xaa71635925000d84,0x435950798162501a,0x162501a2a716]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 505 [0x76a896a896ac1d3c,0xd6e35d31cd76c719,0xa616901c91017197,0xd45d32d92de6e610,0x914916596ac15904,0x2491492cd49169c,0x32965d02055d2902,0xd21921921961d3cd,0xda4d23cd3292193c,0xd294cdb0d85d2975,0x95d29b0d2932905c,0x3293095902b2d029,0xe17e307e59f6e82d,0x30930371d5932927,0x906cd1010c201010,0x5a495a1010101016,0x5d394939495a3949,0x493949039013e49a,0x93d2d80dc2d24939,0xe37e5982d3293095,0x14963093d2d57e47,0x69060491649669c9,0xcd0560e2d0460c90,0x908077e05a3d67e7,0x6060697e87e0505,0x9569560206060a7e,0x5b9533eb7e5b7e5c,0xc7e0101019a2049,0x7e15910101010101,0x152cd5151515121d,0x12125b70f569d73e,0x7ef2d895b21f2d12,0x6af2d1892126bd1e,0x3d37b5d6a76a76a7,0xc00c02076978cd0,0xcd04240249cd061d,0x8ef7ebcd04979a,0xd034a0f7e021918e,0x1d1938e028e3ad4a,0x2034a3ccd03ad0d,0x48e020202020284e,0x48e0d1d3dcd0f9d,0xcd2a969a934a3c5d,0xda92a92a93a9fcde,0xc91c91a94aa932d5,0x58e61a1896b61c91,0xa6e4994990a61891,0x499e7e48e4e4bb45,0x944978e68e49958e,0x1013a12b0dd9949,0xaa8e1dd02698e88e,0xe017171e2d106069,0x6069ac8e1dd026b8]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0x2a907714b9250197,0x771ab62507719a4,0x14fb3508a719c625,0x2d32071648320098,0x9714b9207497164b,0x425719714202919f,0x198142577919719a,0x6250769719a42507,0x3250714250a0d771,0x816250196971466d,0x34a2071483205a2a,0x4d7164207497148,0x7142507897148320,0x220d297142501989,0x714257196971483,0x2019f969719a4832,0x20711c6425019814,0x1483208a71f3d483,0x5a4b81483220d697,0x16c3d32507148320]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 485 [0xf5de5d2692323232,0x3c06a032dd03d09,0x6a406a43dd0c1d3c,0x5ddd8e4dd0497904,0xd05dd022917e0e8e,0x202d9020329f8e6d,0x31312027dd06d020,0x20213134c1309d1,0x24591a1275e60101,0xcc0d5924248dd21a,0xdfcc0dd93afcc0df,0x1d0c3ae1d3ae1dc0,0x939dd899dd899dd6,0x9bddadd319354e31,0x252b3d52309e35d0,0xdf919e53916d5f95,0x934a06a06a06a5cd,0x2933932932933933,0xdddd3f1d73392293,0xdd6a196a196a19c1,0xf4d06addd76c719d,0x352d092090196a19,0x3fdd52dedd41d309,0x930352d32929e26d,0x3493da4939ec9d30,0x3070203da3da69da,0x941d30935910d092,0xa943091ed3190ed5,0x49e201010c70fa94,0x10101021036d101,0xed1cd73add240d59,0x13733ed59e35d192,0xe189490a119c9189,0x7590c90498918969,0x356d5946d90d3293,0xc97371d59329766d,0xd3293759313dc919,0x12173776d16d5990,0x27bd15b189210a12,0x9aa90d73aa7aa721,0xf4d7aa1c7aa73aa8,0x606063c6a041d74a,0x6df92f9aa6069060,0x86df9aaf939f9491,0x192490edf9aaf9aa,0x60608902a979e259,0x3e50a515ac151515,0x95ac96d151589e1d,0x916b18961a918918,0x915913d70f242468,0x1310910917310]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0x8320897168320d97,0x2507192d48320716,0x164204919716476d,0x507297142a907297,0x6974257e919614b9,0x1ab425077142a907,0x5019aa8169a25077,0x7164832020d81642,0x25000d816425061d,0x6142501aaa714359,0x507298c84207e949,0x96142507292a8142,0x1642571970b42571,0xb950771642507198,0x50719a2507697164,0x642019f971666d32,0x20697148372d2071,0x3961683205a71683,0x1430a2009712502b,0x16833c207]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 490 [0x560e70f602a6d060,0x77e0515d99e4ed0,0x1274d10150595ed,0xd6adb9e612a61a9e,0x596ac159d9ec9e7a,0x9a6496496a964961,0x272727239a279a23,0x46d5f95254254727,0x57959cd5b2e9e579,0x56d30305bbdf955b,0x5e4c32934c9cda4d,0xa69996999309303d,0xc4d0996999730994,0x6d8081c8481c8b6d,0x86b87983dd6b1c4,0xd035d6ed03d0edd8,0xd034a06ed0c94a26,0x20901cd7ed069b5,0x2903076dd07ed66d,0xfa02f9e02a95923,0x3024f9b920b90b9,0x49639f70f3079a03,0x9a2ae0261ae0ae06,0x37399494a21d4906,0xe4ae3aeb4dd1d319,0x74ae7080f74a338,0xdcd5ae8edb4dd1d3,0x39693975ae7180f3,0x39c6d85d03955d69,0x932907050d020202,0x21902d6d040d5972,0x10db5d092e5d5920,0x902d9329f8d03d19,0xebe5d090d09041d5,0xeb56d0fdd290add,0x66d703293009009,0xebc76c7bc3ddf4d7,0x902036ae26d707f5,0xe40df6de6d230300,0x9ae0ed7ad0d8ae7a,0x57ad0d282d0d216d,0x108ad108901087a,0x210274d101010101,0x5989d9ed34d14d61,0x57a57a57a5615961,0xdaed59857a57a57a,0x3293aae8a09309be,0xecaebae50cca4ca2,0xae20c293eeaecada,0x2beca4ca1be10bef,0x4380f2894280f3be,0x5051be5480fcedf9,0x502505580f252]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0x50e9196143207ad6,0xa90770b42a907642,0x19813b6250771642,0x59250da8164fa250,0x9722d43250897163,0x50739297ac432508,0x2a90716250d97713,0x9719a48207719a43,0x64320d2d7632507e,0xd919816250d91971,0x18ad432507143250,0x7498143f0d504b7,0xd74833a20619a432,0x325b029714325086,0x77a71434a5029714,0x1432a90779816250,0x506971432a907da8,0x718320739719a32,0x207919f971ab6325,0x142502c19714]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 489 [0x9949e937e949e949,0x4be07d7937499949,0x7d0407d07969790,0x2079ded4cd07904,0x9040dfa5be069059,0x6be2046d590edd5,0x2087a57a0807b042,0x690706d020202d90,0xe592197be7ae2020,0x101ea1012b0dd28b,0xe12972919be39129,0xe39636362931d1ab,0x631d63680f6376bb,0x3cbd1bd8a2093093,0x8a311d2336e8a329,0x305905903e4dd4d,0x6060606a063c3009,0x3c0bc06a06069060,0xc6a406abc8bd0c1d,0xd03030290349390b,0xc4d0303fed0eeda0,0x132310a0d0fd0a0d,0xe590e0d23d232309,0x9d2d3d2debedbecb,0xfbea3d590c969030,0x97cd5905969c9690,0x6060606a06780f0,0xf13131316069072d,0x19c1dbc6abc31880,0x81fd6abc196a76c7,0xe0ce8c8d1beaddad,0x2ce1b81fd8f3d11c,0x1818491b8980f18,0xd13ce31cc117dc91,0xa121213ce117dd1,0xac18ed214ce16e81,0xcd1315ce14131212,0xb2d3021315ceecdd,0xebd0329009030fb0,0xe08cefb7ce06cefb,0x95a495a495a9ce27,0xfd495a2495a495a4,0xd490a49033d064e2,0x1bc1717171714933,0xbd508b08a20207,0xdd20208a23b02d4d,0x63fd0606064dd065,0x8282d3d82603ace0,0xfcd4aa95fd24fd82,0xbce2a93a94aa92a9,0x6fda92ccea9]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0xd32507196d632507,0x716bb32501a8149a,0xda697143233d069,0x43290d05a4b81832,0xa2a81432505aaa81,0x48320ba814325b05,0xaad7183200939716,0x16350d9797143250,0x508981637b250898,0x19c6350797163592,0x63250719c6592507,0x9714325024d71bad,0x232d029714320498,0x2971432a90297143,0xc425029198148207,0x697150392919610,0x70b63250771432a9,0x3250a6d714820769,0x2d07148201969714,0x8439b508a616432f,0x1635925069]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 424 [0x1310101010091013,0xa80f10313131310,0x91f910d900cd2d91,0x6391f9189f91f91f,0x4949d64961496149,0xdce34a6392424496,0xe60239a94a94890a,0x1a398394806060ec,0x5e78e8b8a23b21a2,0x28b8a23b6bd4bd29,0x2b80f3cc0208b3b,0xfce227d3a6293a02,0xe120de295ed3a63a,0x6e9ad7fd1592de1d,0x14de15913de20d1c,0xe2b7dd12b1ba12b3,0xba2b32b12b12b35d,0xd0606066de069a2b,0x1071013688e068f,0xe7de3cc307de0101,0xc9b93b93b9fcd094,0xb9593b934a3b9319,0x50a5151515309b93,0x910a1215c2e1215e,0xbd189215b18945e4,0x2d5f95254525412c,0x798951ad2ead5799,0x7d76d75e4df955b5,0x93bce27289739341,0x3093093cdd8a11d0,0x916b189610c91891,0x2ab0d0290618918,0x293290299fd0b0d,0x290b0dafd0b0d85d,0xa8492d808aa80290,0xb8087988bd49aa8a,0x912131213114d86,0xaa32df92f9aa3213,0xaaf9aaf939f949f9,0x134934df986daaf9,0x9de498de73230912,0x159101010909ad7]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0x3d07163592505a8,0x9616483079716432,0x320f96971b2d3203,0x250719a432049714,0x112d4325071b6d43,0x432507143b950297,0x9814320092971cad,0x25c6d071425074c6,0x2071432009697143,0xd6d4325071483a2d,0xd71432009e6d71,0x14dad32507168320,0x63f0d506cb632506,0xf97192d4325b071,0x6164320749816432,0x2049697120493919,0x971437b250898163,0x8320729814257291,0x1971483200929814,0x42a9077971250739,1]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 477 [0x121aed592a293293,0xe2d83968ea832309,0xdcbfcc0dfc8a6868,0xf9b9f9cbfccb8ac0,0xf9b9f9b9f9b9f9b9,0xb96bf9b9f9b9f9b9,0x76a7b9f9b9f9b989,0xf717171691717171,0xd102d1bcd02d1c80,0x2d102d102d169102,0x3131313131cc1310,0x52543691691314c1,0xce57945d570d5254,0x55b89579895eae21,0xbd70d51570d5b3d2,0xbdeade05d0209055,0xb9030bde3290918e,0x51d8aa843070309b,0xde898aa8aa8445d8,0xaa86b81851d8798c,0xd9d1899ed889886d,0xa12cd491c9119149,0xa457171710178910,0xdde4548454bb8450,0x51515ede05237d58,0x13913139513a5fde,0x93de373b9e47d339,0x3ba337dd80f30eeb,0x98ba3bfdb90dd3ea,0xb9fcb9fa6868686a,0x9a3d9cb99ca1d40d,0xcb99c2a9cb99c19b,0xb9c9b9c957db9199,0x97172140d592592a,0x1967d27272ae2e11,0x3132093209232192,0x1593131091091091,0x591ee9be1c931313,0x9323289232327fd1,0xd2892a2d34a90d30,0x42423211d0934aa4,0xd5b25798921dad79,0x510ce795254254d4,0x925b4bd525b45792,0xa209209330d28a20,0xa811d32cb2329328,0x5a49285a85a85a85,0x5acfd85a8]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0x5077a7142a907da7,0x76981643b9507142,0x16325075d7148320,0x2502c71203919f96,0x50714fbbc2507143,0xf6d3250714f6dbc2,0x969814ead3250714,0x3290d06971483200,0xa81432505ae2d814,0x505a2a81632505aa,0x71432505a5c81632,0x6325089716432009,0x6a7163507989722d,0x4359250898163250,0xd3d713b63507971,0x713b659250716325,0xad325071b5d63250,0x3961425719da714f,0x714250d97712a907,0x1648207716432a90]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 486 [0x3d5795433d5439e5,0x30fbc93079579493,0xfb05befbf8d034a0,0x1e5d01eb29e059e,0x8101010109109101,0xaa8686898aa848aa,0x131213121091316b,0x30d94d84d2d0d232,0x1915cdd2d0d2d0d,0xfd121a931cc12a91,0x103a9dfd1a91a95,0x3169131010103101,0xa847107010173131,0x6b868b9aa8aa848a,0x2ee611c1016b48aa,0x34a611c11911cefd,0x29677d592a3ee329,0xa31232977d592a7,0xafaca2be87d21339,0xee80fced45ee4ee1,0xf6de6d2faca7ee6e,0xe89d9edffd1a7a1a,0xa6804d645d896867,0xe97e400e21a81a21,0xa1a21ac99ee2428e,0xde2baee129187a57,0xd1abe12912932911,0x3abee263a63a2931,0x263a63a63a63a296,0x303023b2d209f80f,0x2d2d93190fba090f,0x2eeedee276ecee0b,0xfee20d143ea8e44e,0x1712171714de1591,0xd902d97ba030d907,0x606060fe069a070,0x10130710136068fd,0x39719c9d73931313,0xb7b7373933d39737,0xd5ded0b5ab8a27ba,0xbbbdab0b30d23be8,0x290290ab20b5ab0,0x10201fa70290c9e9,0x201690107b101010,0x6905902010101010,0x5014d5040dfa03e0,0x42010e2080db092d,91903904]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0x19f9da71625071a7,0x9814250d91971420,0x820197142504b196,0x1981482079197164,0x59250198163250d9,0x39616bb325d97164,0x8168201a613a2d50,0x50796148341d20da,0x61643250c986e0d3,0x320498974320e949,0x2a81437b25029816,0x3079297142502919,0x85d6125739196148,0x8163250a6d714257,0x2505a81437b25069,0x71b432009614359,0x2020d397148307d2,0x5c616325017d7183,0x712074939616350,0xd25071b6d480d25,80712]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 381 [0xfe020329020b2d30,0x9539539599d02d91,0x19c91939539e3d53,0x35913d72fe9ae590,0x2891c1920919737,0xa81df6d2e6d3fe02,0x8281d232d7cd34d7,0x82828287a57a81d2,0xd59022c297d8d3d2,0x5905fe2e0d04fe15,0x6026fe5921094ed,0x3098a36060bad606,0x7fe2dcdee23d9d8a,0xd28fe2fbd6bed060,0xa3a020e3a49396a9,0x87e0b90b909b9eab,0x4969afe9fe0fea7d,0x1091319937994999,0x315931312a31bfe2,0xfebbe10131309131,0x89217d3197fd189c,0x4914913917392ecd,0xd250d24929d1491,0x3c6d2932cb250d25,0x913393693932b6d,0x9c93213091213121,0x90a434a4b989b90b,0x95abae43979330e8,0x79efedfe4794be47,0x4e79ffe39a3e79bb,0xfe000f6ee5a43941,0xf1793943947986ee,0x95210a1491212100,0x53b252100f5f925f,0xa030252527bd53b2,0x20925de0d902d93b,0xd687d06006d2d923,0x8a093098a68fd244,0x1716917305e3230d,0x7171691717]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0x43a25076cb432506,0xb43250743a250196,0x82076169a325071a,0x71425074b6980b4,0xf3d32507196d4325,0xd0718320d0d39716,0x6413d250716325c6,0x2000d7168320da71,0x716432027d71483,0x43237d0716442d25,0xea819c459250716,0x1643240d07164325,0x2b71451d25019698,0x3d4832071423d250,0x2b716425047d71c,0x3b42502b71d6d425,0xd48320763250e961,0x761483c0d20710b,0x6432a90e961431d2,75630569]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 372 [0xe9e49a2d73e6e493,0xe49a2d37497290f3,0x3d066ed37497319,0xd067ed6069060606,0x903063fd060606b5,0xb7d6979697960206,0xbdafd0b7d79b7d69,0xfefd05d3020b7d9,0x9101310309101339,0x53b2528ad5053030,0x903059025253b2,0x9650237d57272303,0xc91496ea5fde5653,0x913231491491691,0x1010101009101323,0x101010091010910,0x60606afe069a101,0x10101091ea60ae06,0x201490f1ae69200f,0x169010300f101010,0x8921921010101020,0xf049903030191c,0x2361c91198918934,0x704990707030913,0xfada0d3390390739,0x261a911989189073,0x1600f2500f4590f1,0x8b28b21ea1240e12,0x9589949369493693,0x99958099bb998699,0x69dbdeed08998996,0x9695996985499579,0x50521d995bb45694,0x499abd0fd0549958,153]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0x7e94971421bd076,0x2b742502be96432,0x714fb2502b716425,0x4320097132502b39,0xba843200999616b,0x1620491961434a25,0x78c742bd33a2507,0xa716250771d71625,0x1625072a7162507a,0x192a71625019aa7,0x2071bb4320961625,0xbb359250814834d3,0x89716832020d716,0x61625061d6163eb5,0x48357d2071620749,0x7713503929e1d71,0xb3b4250770b9a425,0x7919614290d0760,0xd710c3250697165,23605773]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 519 [0x94999493e9369e93,0x1999494a194921d9,0x9319991949997193,0x373694939919991,0x390339030705903,0x8a0308a028a03039,0xf6a3029308ae9d0,0xfdfe81a41a3c70,0xfa00f6a3c1900f8,0xe61a6a04ecde1ab0,0xa690fced700f1a4e,0x90f6a46a89790f41,0x9990f50a80a841a8,0xe59985b90f4a90f9,0x45bb45c00f4daeca,0xf58d00f900f800f,0xff00f995bb4b3ee0,0x499524e110f85010,0x949996e8210f7ee5,0xac7d0a90a901a919,0x1b3209323232ba3b,0xe7dd7d071b31b349,0x29029ccd0310f50e,0x2ed50e10d0370290,0xc90ff7d70e60e070,0xff7d80d03029ccd0,0xe60e0303510f0410,0x29c5d0710f610f70,0x990e080e610f0203,0xe810fe7dd7d0702,0xf020729029c5d0a,0x380d2d90f7067d81,0x93d5d2910fd9223d,0xb0e2f9e2d9020232,0x5d2a92d9208d10d7,0x51572d902027297d,0x110fe90f791a8979,0xf89e791affd1515,0x1a79c979c9791aa1,0x4141414148941479,0xf90f1c0e2d91591,0x95fa25fa252501d9,0xf25f95b9525250b,0x10f1c10f164d71b1,0x1c10f171aee70ded,0x9301a0f30a0f5937,0xfbdd3260d5930935,0x3ed8ce410fe8ee10,0x4141414894143093,0x131f10f314141489,0x6c02131313131ba3,0x3906c03907d06c0,0xe969e93903906c39,0x95cefd5a05ce943d,0x24fdf1d3a55a55ce,0x293a293a120f020f,0x5fa2561410914141,0x25052505fa2]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0x5d1d69716bb83207,0x713b632505a81432,0x76d25061833c2039,0xd20614207494b716,0x4325d9897143bd80,0xa90761451d250771,0x3d70b4b925077162,0x142507cc71425074,0x7e2d7148207c2d7,0x5c71635077971425,0x16fa250197142507,0x67dbc206148bc206,0x9206183205a39714,0xca71648201a71485,0x14bd432507148320,0xd204971435920497,0x1971625719614341,0xb716b95076162507,0x162019f961625078]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 544 [0x59696d159ffd159,0x1212220f1212d0e1,0x7d06710101b1d016,0x35252a0f25250ba8,0x1923e92892323092,0x3193192321932192,0x1d1791698969ab79,0x1d791d1e0e191d19,0x92323c9219319219,0xbfa231921923e92c,0xcd7a6ce320f0acda,0xab7a60d2fad8d54,0x7a53a0f20abf6e7a,0x9057a0cfdab7bab2,0x18d029018d055d2,0x1e0f0e30290295cd,0x9e01e2dd034a00,0x3012d0e912d0203,0xe12d8cd0304a420f,0xdd012d6ae520f0d6,0x42424242424420f6,0x34a0e90f0e30242,0x293a293a0e9c90e9,0x6e627d3a2a2fd3a2,0xa5d3af1d23a293a6,0x999d90e7dd11e24d,0x20090c920e920202,0x23906d021e2c9020,0xd2d928d28d620f20,0x2d9257eebec2d3e0,0x69893293120f28be,0x69db891010dbd0e1,0x20f16989db1414db,0x47b697b8910107b7,0x50b585850b57b141,0xf694dc8a0b50b50b,0xe464057d8ee4820,0x469dc31e694dc463,0x6069ee6906920f06,0xc94a94a9608fe060,0x4694a94a94c94ea4,0x41219b441ea9a20f,0x1957d28919219262,0x194919234a192192,0x922927193194900d,0x2c4d385d29065d2d,0xd25923290f1d250d,0xd75d259232051e60,0x93ebd80d4dde0df5,0xd320982d302d9232,0x29acdebf5d65d75,0x2bd35cd297ceb20f,0xe290c20f290bddeb,0x293061e061e0eb07,0xf22d81e71e03293,0xd0302903061e04a,0xd8eb20f0320f22de,0x38d2d20f0e10f22d,0x7e5cbe620f60d48d,0x57a54fd2d0d23]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x9c2d711c632507,0x716432506a81432,0x250198c714377d25,0x33d0761425ca7614,0x207787d425076142,0x1971425b0761683,0x64250d9198160c25,0x19aa711c4325071,0xd07148308a61425,0x43508a4b71bb4329,0x2b6143508a5bd71,0x9714320dc61482,0x16359250c9816832,0x7498c716b2d3206,0xa7714207492a7142,0x70b642507714250c,0x32505a816325d969,0x49714207f9619c6,0x48370d2097163592,1]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 536 [0x912c14fed951e1d9,0xd91d96dfd121d910,0x4242424242424246,0x240a414242465e0a,0x3ba9a39a39a39a09,0xc8e2eee920f9a29a,0x29a9b9a29a39a2ae,0xe9439a239a29a79a,0x744a747434ad4c94,0xf0d69f0d50d10d74,0x9a950d0a9190e20f,0xf0e7d50df0d19a91,0xe953de969e975a0,0xa0f8310f7be93ae8,0x2034936949369386,0xad502a0592026cd0,0x20592a5d02fa020f,0xe953de969e9db20,0x7a0f8a0edbe98ed8,0x8d2d97be27d6d28,0xda92d9276d2fe10d,0x3d1ed2972972726f,0x94246241219b4091,0x15151792434a424c,0xf030f9de79f20fac,0x41479ac79ac89a10,0x694130f142128a0f,0x189130f131316124,0x99a0f13119131313,0x8919131312931318,0xe043908969390890,0x39043904939e9d91,0x4895aa0f40a49390,0x40a8955e0af9ba0f,0x74ef9230fece5499,0xe20a990a9949940a,0x2a0b90592fae5eb6,0x2ab9592fa285e68e,0xf2330ffa22a21a2,0x200929a2a530f43,0x59a1e730f63d630f,0xd3ad93afcc0dfcd9,0x197e91953d193ae1,0x74a719719328e58d,0x192ed71971953d19,0x9d58d197e91989e9,0x7197197e9197193f,0xf0d19f0d1971967d,0xd7f0d7d1d19019e9,0x290d7db4d7058df0,0x6029095d0b0d0290,0x87d06060090664d0,0xf61d5c979c989c9,0x79930fc1d830f583,0xd930f60d40d521d,0x8d259ca0f2d92793,0xd7e2b1ea30f325d6,0x2b923e1d32b9c1e2,0x4148947914242414,321]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0x504c19714880d206,0x714351d50297142,0x1425702d614833a2,0x20919514250702d7,0xc250714200919614,0x5071483eb207163b,0xd432505a8163e5d2,0x7143200930d7182,0x637b250716342d25,0x44d816359507971,0x6377d25071635925,0x3250716397d25071,0x716341d25071636d,0x232d07614207494c,0x250774a7d2507614,0x714820730d70b4fb,0x63508a614fa25019,0x8320aa7168592061,0xd98971683202a716,90917]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 495 [0x4347916989695c79,0x4a3409bcd434c942,0x6925312131313134,0x9579579495015425,0x1923293269269257,0x92192192e92b30f2,0x1902b30f21921921,0xdc30f0be2c92905d,0xe39dded30fb00f01,0x8df6d2010fe30fff,0x1dd3d39294d01d4,0x2c979c979c9e3d39,0x1d4a00f01d24fae,0x901db3d792f00f79,0x4d01d38de6d286d7,0x9d0e059205903798,0x1f9f3e1f93030305,0x9212da0f1216974d,0x5920b971f98a1614,0xd1e41a4067070590,0xa41a4240a42600f,0xdd0a41a4c9414a5e,0x30f05920590341a8,0xbfee1e30303059f,0xe1e20e1eb4e08c3,0xba1ba103babeea9e,0xe040f327dc1ef1e0,0x1e2a140ff1e02e11,0x2123ba32122e12ef,0x39a0340f3a240f60,0x309a709aea9a29a,0xe0b90ea0ea20b903,0x90321712130303ed,0x3d193030ea0ea20b,0xe193192193e92194,0x43d1934a31930908,0x943de969e9319319,0xabe9abade5a0abe,0x34936949369355a,0x3903902939039039,0x9394db42500f4390,0x4c94db4db10ec944,0x4a424c94242428ae,0x96d59bade3e372d3,0xfa6d0dc30cdb9c0e,0xf330f540f730f440,0xed060b10f68d6640,0xf22edca7edc32e6a,0x40f60231efa0fea0,0x840f36d0740f593,0x60940f2060840f6,0x1ea1236d141e5906,0x121212100e20612,0x101091d064d13]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 32 [0x50d989816b0d3206,0x960b43b925071432,0x4854d320713508a8,0xe97143250d3d2981,0x1632502b79a43250,0x320396143250b7d7,0x1d743a7d2506131d,0x3a250897433a250e,0x7e971432a90e9743,0x43250d1d69814820,0x8320714320099971,0x632501a00d81e0d4,0xc7d70b325073971,0x163250baaa814325,0x1ada8163250ba2a8,0x33a5039296163250,0x7e939614832053d7,0x89816854d3207250,0x43250e97163250d9,0xd969814832001d76,1454672]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 373 [0x22a0b900b0fa40f2,0xe329092a22a2c7e,0x290929b913d0b9e,0x299fd018d018d55d,0xfb9591b0f309290,0xf598de32933b0f2b,0x1421424694143f20,0x709ec0921739214,0xe059025903070499,0x305991e059030323,0x9ba900da97302930,0x3b40fa97a919a919,0x6934969493237237,0x1311b131c40f3131,0xb0f131cfe1b131d3,0x4950157957957134,0x8579579579579579,0xaa85795794969569,0xa51aa01aab1d130,0xa84950a85895c95,0xa50a50a85e30f395,0xbfd20d6e2d606050,0x9073d08b73d02901,0xd9bd073dc6d02972,0xd39da39da29073,0x95b0f6da339da3da,0x632ac7d592ad40f5,0x92a7b40f66b0f0d9,0x7b0f70d967bac7d5,0xd8b0f737301bfd01,0x9b0f4940a141433b,0x83db6d3293731414,0x101430f010203e8d,0x910101201201dc0,0x929d2d01e0e329,0x703a62d03a62d03,0x414ab0f640a61414,0x1ed0b9bb0f090141,9]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x17 : List (List Nat) := decS stop_W 32 [0xa5c8143250bae2d8,0x48320d7d7143250b,0x2071432501a00d81,0xd5d483207114d483,0xbd20716832081d71,0x142a90764d714836,0xe93961642507898,0x9714fb2507698325,0x2501969711c42501,0x971642501989810c,0x832030d71bb48320,0x508142a9077bd716,0x25047d6110d63592,0x2b614250c7d19716,0x10d68320714274d0,0x7e1d84833a202971,0x1c625019714b9250,0x7298433a25084d71,0xb4250729819a4250,0x706d810c42507713,0x488bd320719a4250,1]
set_option maxHeartbeats 0 in
theorem stop_I7x17 : LevelN true stop_T 7 stop_D7x17 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 375 [0x90a2020396a96a96,0x44d0390139233933,0xe44b44b4c944b439,0x15620d4b44b44bd1,0x2569cb0f5891563e,0x1db0f59656564951,0xf2e40f61dc21240e,0x4141461212121530,0x497942eb0f414141,0x97b6bee94e94e94,0x3d3737309071d329,0x4c940aa0aa030bd8,0x7476d74744a43242,0xf141413d7297cce4,0x6141421424894030,0x10e624b240e4b64b,0x64b24b24b24b8dd2,0x9124242424242424,0xd901f40fc0e2d915,0xda39da3932092323,0x793da3dae939da39,0x499079697908969,0x79aae050f0790499,0x96d159159150f159,0xf1212f30f101596,0xe15151510a5612fb,0x3291929493bd1583,0xd28d51ec20f20c0f,0xd323d47edbe2d928,0xfd1c0f279e2d9280,0xf2c0f493293020f6,0x1b32ce49731b33c0,0x4c0f76c0c9366d03,0x7ec739020520f309,0x727c9e91971921e3,0xde919c919e976919,0x91971975fd1927d6,0x1414141405c0f0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x18 : List (List Nat) := decS stop_W 32 [0x16d6143200953d7,0xb616483205a81625,0x6359250ba8162502,0x769814257e91971,0x43b9250e9714b925,0x81d7143200901d7,0x7cb4325089714832,0x950771451d502919,0x74fb2507e97163b,0x14fa32507160c325,0x43250716832021d7,0xaa71630497961e7d,0x6320492a71632049,0x250714370d25b071,0x71632a90771439bd,0x3250cc714325043d,0x20e971632508c714,0x616325071d71483,0x632501a69816bc25,0x1613d25061]
set_option maxHeartbeats 0 in
theorem stop_I7x18 : LevelN true stop_T 7 stop_D7x18 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 475 [0xf2d4f96c0f4ca424,0xf54ca47c0f540a,0xcaf2d41c30f4ca4c,0xe806060320923232,0x400f3050f5933930,0xf0d9230935932930,0xf32e592a020598c0,0x969733933932a9c0,0xc0f0209056d33933,0x499030926dfdd0a,0x50fbc0fd1e403fed,0xf4cc0f840a41a42,0xf414d00f841a425,0x241411a5ee641ad3,0x350f131414616941,0x4347147d13cc31ee,0xadeb020342434343,0xebfed309fd290300,0xad0eb65d75d03b9d,0x990990329030eb2,0x17cd9d6d1d909903,0x96dfd121d91fbe09,0xb423fe461d91d91d,0x52053cc42424249,0x50ec0fdc0f52450f,0x2a32171213059050,0x12a3a21c1e3a2a3a,0x254d1550f5912159,0x2121280ed913e1d1,0x254d142e09121591,0x2121267dd917e1d1,0x6928282fc0f82828,0x7119100d1c917828,0x502a020ad0592020,0x22fd0fa202faeed,0xd0601e606a972d02,0x603012d10210232d,0x18cd010112d30cc,0xd07c602607c013fd,0x650e360ba602025a,0x39569395395610d0,0x539539579395015,0xa65ad0f7d602602c,0x593680d06f7d360b,0xad0109303093720f,0x3230923101a]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x19 : List (List Nat) := decS stop_W 32 [0x2027d616e0d83207,0x7d061642d2506163,0x71635079aa716323,0x63d0aa81659250aa,0xa8163250ea716325,0x3240d06163250eaa,0x506163240d0aa716,0x71634a50aa71634a,0xf1d02a816350792a,0xa8163250ca716325,0x6325b06163250ca2,0x502a716325b02a71,0x716592502a71634a,0x20d9498143abd250,0x714370d20961643,0x1632a9063b433a25,0x1632508b71682076,0x6820196165925077,0x94b716592501971,82720]
set_option maxHeartbeats 0 in
theorem stop_I7x19 : LevelN true stop_T 7 stop_D7x19 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 528 [0x56020e565ea5e2d5,0xd0f5932309323656,0x1632320923030930,0x62a6650f3631620d,0x6163620d620d652e,0x62652eb0e90e652e,0xe069a278d072e62e,0x850f59750f2c06a1,0x21d0f93d0d901d90,0x23d302d0f2c093d,0xe2c550f93d36306,0xd40f3ee623d70e06,0xf2c200f2c93d740f,0x950f10998e62e650,0xf2020162ea50f93d,0xf22a0b90710f3d0,0x750f02a72e22a230,0x672eb50f0ea6950f,0x54d88d060204d0f,0x7d060d5da9c5d0a9,0x88d036d88dc7d67,0xd78d03a90a93072d,0x50f850f60a90a91d,0xf678d0c50fb50fa,0x62a67606910f06c5,0x7c6d50f67676d50f,0xc020b97c0a95982e,0x8d70107c2e50f7,0x7d0d7d42e7c76702,0xef50f77c41e008de,0x7ca909a97c92e0b8,0xb90a0e060f2020b9,0x2a160f22a2ea22a0,0x120cad1ea92e82e1,0xa96a9010120260f6,0x6a906a96a988dcad,0x9a0278d0160ff50f,0x4141219b4069fe06,0x10910914a1314a41,0x91f989279279ca09,0x279ca79cae00f79f,0xb177921f969e79c9,0xb902fa2fa2171711,0x2a360f22a27b22a0,0xa56ea6d0592ad5c2,0x60d27afa0fd5afd7,0x4d5cdb5c6ad7a07a,0x57a027a5e40f202,0xb1d022d0222d08c,0xe0d25d22d30ba0ba,0x360f98d0227da6d0,0xb1e98dace03460f0,0x40f098d81e71e030,0xf2fa232911e098da,0xad7a4ed48d38d560,0x20257a597d281d27,0x3e0d2d9b95d0f68d,0x9302e26fe2d92c2d,0x2424242424242432,0x2439414242424]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x20 : List (List Nat) := decS stop_W 32 [0x61d71432052d4b7,0x96163250c9716325,0x816320749716320f,0x7e971450d325089,0x2507163b95066425,0x16350791970b9a43,0x200961434a2505a8,0x971632501a898163,0x42507e979a42507e,0x3250716320d2d63b,0x8971632026d616fa,0x4320498c7cb63250,0xbd2a71432049aa71,0x14320ca49714320b,0x5c297ac432504c7,0xba787d4325061435,0x7168359207168320,0xd359207143250ea,0x507163250cbd716b,13329458]
set_option maxHeartbeats 0 in
theorem stop_I7x20 : LevelN true stop_T 7 stop_D7x20 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 538 [0x2424242424242424,0xe0590259032419d4,0x59450f05903030b5,0x63d26d0f63d03030,0x3030c2d307d0f8c0,0x1e071ea30f63d3ba,0xc540f660f63dc2d8,0xa1e6de040f8ca7d8,0x5d60dd9a1dd9fad9,0x9ca1dd92a59b9591,0x92325922a68dd92a,0x925d3a8db9d60d25,0xe32093233ed346eb,0x1350f3901380e2b1,0xa0d03030303760f,0x5d23eb230a8deb07,0xf10f06cdeb30130f,0xf032930b1d0b1d0,0x6066c3293021fe46,0x23a2a23a23a606c0,0x23af1d2293a860f6,0x293ab0e202e3a97d,0x3beca2377d4a34a3,0xad0f9d0f8d0f7afa,0x210f5000f7a5bd0f,0xe7a48d38d27afaca,0x7a2ad9ec9e150f99,0x40f960f39dca1aca,0x7a527a57fe940f26,0xd10ee2b1aadf40f5,0x704990707070759,0x9323209907099099,0x8cb90d902d932320,0xd9020560fd9c4e0,0x9323ba0d90d9860f,0xdea60f1713132320,0x9b17147d1313ba32,0x71714a71717100d1,0x4a11911912189119,0x191191e911911913,0x19119119149cd0f1,0x119319b60f19b60f,0xa13142e758d19719,0xf1c40f3131c60f10,0x139121213b8d1c60,0x493221e1ec210912,0x591e052536934969,0x5f95065230f2a52a,0xa52afbd32e5951fd,0x60f020660f502a52,0x2056031e212e029,0x42c400d49b420202,0x46942c4643464343,0x630fd60f02c4dce6,0xf60ea2140f029a2,0x30309a030dc2024,0x60f1fee717147d13,62]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x21 : List (List Nat) := decS stop_W 32 [0xbf1d0716431d3207,0x14320ca73d714325,0x320db614325b0ca7,0x2d0614320db2a714,0x61434d32061632f,0x4320092a7163203d,0x3f0d207168307961,0x8981432052d6148,0xd35925081650d325,0x981e7d6325071683,0x50791a81432501a8,0x614320494c71643,0x43250dbd714357d2,0x7e97142a907e971,0x960b25073964b925,0x32507e9397165077,0x2501971459250197,0x8143250ebd71441d,0x50f7d71632505a1a,0x16325093d71432]
set_option maxHeartbeats 0 in
theorem stop_I7x21 : LevelN true stop_T 7 stop_D7x21 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 432 [0x98f60fa987101717,0x69a9818082a98eaa,0xa2e49b82ea982a98,0xf4a94a94e94a94a9,0x94249b4e50fa9e20,0xa2e4a94a9424a94a,0x4dd0f2e992ea9469,0x4ce42ed0f0a1ae92,0x60f1ae90a1ae953d,0xf4ea4ea41ae90a0,0x80a4e942f4ea2ef6,0x230923e941a260f4,0x8951a220f1515893,0x2309236151a5651a,0xea20f4894ea4ea43,0xc941449394c94249,0x23ac941a00e39414,0x4da5d22aea3a2a5a,0x3a5ed39d2a3a97d2,0xaa9d21222e12e3a1,0x5ea151537d1520e2,0xd0f4e9cae95495ea,0xde9ca0e0f0a070ff,0xe90a2ee4070fe943,0xf2b01d10f0ae9ca,0xf59d60f0760f1a6,0x2171213208c29a44,0x6259d1e60f391193,0x931900d199b19607,0x93ec34a319309b91,0x792147918979ca7,0xec01ec30cc0ec102,0x4969569857957950,0x3030303579579579,0xd2995d292bd04990,0x729ded73dc6d2995,0xfcfd3af1d293a29,0x3a299ce510ff8ed2,0xbd83d0303ba03029,0x3dabd083db6d030d,0x24c942424257d408,0xda39da39da3934a4,0xa606a90da3da39e9,0x9bedcee3290aa06a,0xe4ba936a94ba96a,0x2e02b2e02c34ba9f,0xe5fe006eb2e3ba0b,252]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x22 : List (List Nat) := decS stop_W 3 [0x5d50396143250c97,0x143250fbd713f]
set_option maxHeartbeats 0 in
theorem stop_I7x22 : LevelN true stop_T 7 stop_D7x22 := levelStep_fast (nl := 579) (nx := stop_X6) (decH stop_P7 38 [0xa7d4348c400d49b4,0x7d8c820f4694cc43,0xd49da49da23723a,0xa319da6919da3da0,13]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := ((((stop_D7x0 ++ stop_D7x1) ++ (stop_D7x2 ++ (stop_D7x3 ++ stop_D7x4))) ++ ((stop_D7x5 ++ (stop_D7x6 ++ stop_D7x7)) ++ (stop_D7x8 ++ (stop_D7x9 ++ stop_D7x10)))) ++ (((stop_D7x11 ++ (stop_D7x12 ++ stop_D7x13)) ++ (stop_D7x14 ++ (stop_D7x15 ++ stop_D7x16))) ++ ((stop_D7x17 ++ (stop_D7x18 ++ stop_D7x19)) ++ (stop_D7x20 ++ (stop_D7x21 ++ stop_D7x22)))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 stop_I7x1) (LevelN_append stop_I7x2 (LevelN_append stop_I7x3 stop_I7x4))) (LevelN_append (LevelN_append stop_I7x5 (LevelN_append stop_I7x6 stop_I7x7)) (LevelN_append stop_I7x8 (LevelN_append stop_I7x9 stop_I7x10)))) (LevelN_append (LevelN_append (LevelN_append stop_I7x11 (LevelN_append stop_I7x12 stop_I7x13)) (LevelN_append stop_I7x14 (LevelN_append stop_I7x15 stop_I7x16))) (LevelN_append (LevelN_append stop_I7x17 (LevelN_append stop_I7x18 stop_I7x19)) (LevelN_append stop_I7x20 (LevelN_append stop_I7x21 stop_I7x22)))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 707 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[2,8,0,3,6,1,13,11,9,17,16,22,7,29,12,4],[21,20,19,47,48,10,53,5,56,15,52,92,18,67,49,27],[65,23,95,42,30,84,26,75,54,14,39,34,28,82,36,76],[147,97,110,98,46,55,38,163,50,137,69,62,134,64,77,119],[123,102,66,115,111,73,184,108,109,854,87,40,883,879,160,31],[41,96,135,33,186,83,118,117,90,540,688,741,685,553,583,582],[717,846,845,125,282,286,72,35,472,767,460,461,662,173,680,499],[500,419,359,509,122,550,551,1092,644,1061,370,632,915,825,85,32],[1004,863,942,913,1062,281,217,1015,1045,175,88,666,530,757,727,1051],[407,569,595,483,243,248,678,996,345,442,603,489,406,649,479,502],[501,763,362,760,725,1023,228,615,278,1021,178,458,751,682,622,481],[630,593,766,466,634,936,686,647,974,580,621,693,652,957,422,816],[654,425,465,761,815,721,726,818,589,980,660,912,987,541,539,517],[571,598,742,939,405,740,653,944,560,590,838,546,821,581,379,542],[545,548,958,566,361,683,348,151,739,705,81,440,750,1094,506,423],[833,507,424,426,1102,884,1084,165,909,363,451,368,221,820,712,681],[800,862,802,1037,1006,998,1098,189,995,809,858,795,983,887,886,378],[823,826,975,93,875,855,397,874,817,889,888,128,1036,1039,1068,398],[1046,267,198,132,402,505,692,1049,408,1096,1055,578,1048,476,940,779],[947,722,497,1054,1103,494,732,435,527,932,675,152,526,393,844,404],[811,420,938,444,916,985,436,474,445,990,427,449,482,702,439,484],[263,443,617,522,523,1052,794,547,457,1029,661,491,490,933,1099,956],[274,456,270,902,600,937,1107,783,1074,923,659,765,789,561,462,473],[646,59,477,650,480,58,790,946,485,755,463,756,614,1034,488,588],[776,624,535,707,574,510,511,839,840,962,931,531,812,498,973,585],[572,813,1056,834,514,729,805,657,711,528,714,1030,771,576,518,828],[537,568,984,584,847,733,950,515,969,885,687,668,516,421,552,608],[694,891,951,701,671,524,429,559,433,596,876,503,1097,567,579,570],[669,555,774,959,597,797,719,955,587,860,861,724,960,906,991,832],[605,1050,920,613,606,475,616,438,493,411,534,697,358,633,635,495],[748,533,878,432,640,641,919,713,619,620,1101,929,819,403,610,512],[319,1065,459,197,602,663,554,758,557,762,655,414,1085,415,521,893],[441,564,679,715,549,753,695,558,866,892,945,877,1008,631,658,704],[720,943,992,1100,573,471,417,538,989,648,486,604,728,609,455,562],[637,737,447,504,448,508,434,563,709,639,536,1032,843,718,689,690],[759,651,784,787,785,607,723,672,731,612,284,1091,577,901,430,467],[791,591,788,736,464,780,827,1005,849,881,961,851,870,894,1010,734],[730,1090,114,872,300,149,703,927,928,814,864,841,1083,836,890,745],[968,964,212,873,859,220,806,25,903,1033,882,1057,865,1066,706,1041],[880,1038,1040,982,1069,910,897,1095,1053,994,911,925,926,868,921,1082],[1009,981,935,272,831,907,979,803,1059,1007,628,997,999,369,1014,799],[801,1024,1026,1025,1028,1027,529,1001,1035,366,1080,949,1064,389,1075,223],[1077,107,141,289,167,1002,413,710,900,770,565,575,643,642,1072,594],[453,452,796,972,918,976,830,735,513,970,829,953,544,977,285,786],[691,556,599,908,627,629,749,418,1047,684,601,988,754,437,410,934],[611,645,1003,670,291,636,487,428,409,993,768,769,777,1105,807,1087],[638,896,708,1060,677,543,966,772,773,853,667,202,848,532,798,618],[971,835,496,478,454,416,525,469,264,470,1073,139,696,867,450,917],[656,699,700,1011,895,1012,965,1106,1108,716,856,520,857,747,781,280],[810,1093,586,743,904,519,905,1088,871,1044,1071,914,898,664,963,954],[941,952,738,334,744,357,922,1013,822,1043,808,412,673,431,468,948],[782,967,775,778,625,804,1081,1086,174,1000,869,1104,676,1016,1018,1017],[1020,1019,1022,1089,899,24,824,752,623,492,850,1058,1042,852,1063,446],[1067,837,698,1070,1076,1031,1078,1079,592,978,792,986,674,746,930,793],[665,924,626,764,842]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x5079198143b92507,0xba842507e961432,0x1632501a713b4325,0x4979716325000d7,0xa71433c204971432,0x350392961432049d,0xd397143b9250781,0x432504b69813250d,0x92a8164325021d81,0x1434a25071432507,0x493961434a2502a8,0x6971325073971320,0x4369d250713250da,0x250da71633c25071,0x6132503911d7163,0x643250ba81431d32,0x729814325000d71,0x8143250769814325,0x391971432501969,0x14fb3250ba81325]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 707) (nx := stop_X7) (decH stop_P8 861 [0x28b92324db9bdd2c,0x9cdd2cb98538534d,0x585edddddb94b94b,0x3805bac50f44d5ba,0x9707080703852850,0x8087070717077975,0xd105954d7001d780,0x4d74d105a0191064,0x1040ed0fdd5a94d8,0xd05a102ed5a141ed,0x23171275ed14ed3e,0x1d50f71716ed7171,0x171717ed7891a4d7,0x202892bce50f2027,0xedaed9ed58ed260d,0xd2b4dded2cedd1db,0xc4d00fdd1d5fedee,0xc4d089f50f02d4d0,0xd0b3fd02fd0101fd,0x4fd04fd07908900f,0xe4d1079597907910,0x9290592959095910,0x1795fd1290592915,0x4d8904a101795979,0x4a9fd8fd7fd06fdf,0x35d025d15d05df4d,0x525089055df4d45d,0x5bfd850545afd2c,0x5020efd5dfd2ccfd,0x452cffd52c75d65d,0x508505295400e545,0xcb10ee1d3903908,0x5de1d020cb02b20e,0x3423534323234308,0x395d40e330e0308,0xd30b5da5d395d083,0xf53b060f6a09a395,0x3b5052b50260f160,0x6a60e5050e5058b5,0x1389389313050539,0x13523131370e3793,0xed5d131c5d370e3,0x99099360f590e2a8,0xb5b0e99a0e505e5d,0xed5d2ad0ef5dc0e4,0xa06d4b2a42a42ae0,0x4b099f5d052a24b2,0x9954b99f5d54b2a2,0x5252545d5df0e995,0xe599599535399599,0x3c9b995995ba5201,0x16df1d11e23cab9b,0x46d236d26d05d3c0,0x9b9a9216d203c16d,0xe808b931e21ecb2a,0x6dcb61e51e088941,0xb821d11d2815db92,0x1910280b966d56dc,0x10212076d590101,0x1086d71e81e071e,0xe0205560f460f089,0x1e089a1e02d4d091,0xbb1e02fd03b096d9,0x89d1e210890c1e0,0xfe1e29020102012,0x2e181ef1e029166,0x207a12e3a0792979,0xa1042e1032e5022e,0x6d0760f50a6d0b0b,0x7c9c6da4d10103ab,0x4060590890897c9,0x920401002d5901,0x2e01912d03906204,0x4defd072e62e0925,0x82e090190393392,0x390e6dd6d09031d2,0x451007df6d39015d,0x1a14512d150911a1,0x30a2e0992e1a129,0x1c2e0911917db2e1,0x37d27d09141d1a15,0x1a11a157da5d47d0,0xa100d1a22d101a14,0x1a10332d1a091a11,0x977d1a141d1a67d1,0xb2d92187db5d1a00,0xd92d9028f1d2ab2c,0x82821d11d35d2ab2,0x297028202ab97d2,0x860f7070d2e70707,0x2e73970707070530,562958]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x372d2507433a2506,0x91971c3d43250714,0x7716483207142507,0x13b42507719a4250,0xd250197143c25077,0x8143c2501971455,0x4b92507716435925,0x29714341d250da81,0x6462d32508148320,0x3205a71483206971,0x507614833c207148,0x5d71425072970b42,0x1425076971425076,0x4250771425019697,0x2507716425019716,0x9719a432507814fb,0x3204969714320492,0x5d7143250292a814,0x2d32503971432506,22]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 707) (nx := stop_X7) (decH stop_P8 1005 [0x3e52e142df2e10d,0xd33e10d42d23e13e,0x3e43ea60f960f142,0x20e3904063e0905,0x39339039a7d0402b,0xd142e303073e0910,0x1d08141611910a6,0x1059010591083e59,0xe5d7d2c7d5ca0b7d,0xdf9b3e52d69a3e93,0xd690969c3e5f7de7,0x9cab6d6908d09562,0xd692f970d218dcaf,0x9269e3ed3e45f928,0x2f96926956f3e246,0x692b60f69f904e69,0x69dbf969ca69238d,0x48d02d69db14e96d,0x94a9524e4c68d58d,0x44e4c1ed134ecc5a,0x6c60f64ea954ecc5,0x8d50574ea94ccca9,0x5a94a91ccd60f507,0x4e716a9562961cc1,0xa96f6d1529694e18,0x71a4e60688da9616,0x459619616a96a961,0x5909e1e98d59419,0x707076729707071,0x4e6a707076729707,0xe4ed4ec4e5e60f0b,0xa53bf60f6a5f4ec9,0x5eb05e5eb6ad3e56,0x5e505c525eb5052b,0xc5b1e5c5435e25e1,0xe2c34d75d65d45e5,0xed065e85b94b955,0x96070f85eb975e2c,0xeb94b92cb995e85b,0x170f78d5395b5ea5,0x5b05b05b08080539,0x9795b595b05b05b7,0x490a20a5b05bc5e5,0xf0a2a8d340a20a43,0x62d3d5e0a80d3270,0xa7949e5e72d0a80d,0xa233e06ef5e0a490,0xe0ab8de6dd6d2490,0xa82d346e36e26e16,0x30a30a30a80d56e0,0xca0a55d80dca380d,0x4920a2380d092c8d,0x10a4930a4930a30a,0xa127a2166e27a212,0xd0b2370f5276e12b,0x8a92d3f98a1212d8,0x1a8a4392d62d386e,0x9470f8a1ae8d348a,0x92d96e8a49a2d8a4,0x77d1a37d27d8a38a,0xd3d6ec6eb6ea6e8a,0xd8af949f9e6e8a32,0x4938af9f7d31a392,0x38a498a38a091a8a,0x924976df98a4938a,0xf9497949749472d4,0xd0a79f8d70aa2d49,0x9794919d8a09d08,0x6e74740a7929d78a,0x86d50a74748a0a5f,0xd1974747570f739d,0x4e4865e407e90d49,0x7e890d195a19b2d3,0x60401937eb2d27e1,0x3e019c2d0390090,0x4e3985e047e0931d,0x9082e09019057e5,0xf5998d04025d390,0x101040405a105a67,0x1dc2d159d1091614,0x177e95e59d67e094,0x159d1c2e0911964e,0x10900d12969d109,0x97e087e0941dd2d1,0x51d79d109a7e101a,0x9a5eb9b7eaa7a61d,0xf5478d545c7e74ea,0x89daa3ed017e8770,0xe8d7e569da98a9b9,0xb91b9a9b9aac2de7,0xaa61d51d080a98a9,0x2d9208ed920f7e7a,0x8a70f970f99d870f,0xe79dd90d90a9d7a0,0xd97ad2d38e028e18,0xd98d90d91010d90,0xe048e75050629608,0x47d0506b96029658,0x68e6396b9506b96,0x78e4c5fb50706196,0xc98e1588ecc51545,0x1b2e58d48d51a8e4,0x545454cb8e54c5fb,0x901cc51cc15654,0x19f2d0390b9de2d,0x9005d39082d09f2e,0xd1010910b9d3b9d3,0x30132d091603df2,0x1e5d30303431c9d3,0x3090e3d9dd8e3c8e,0x13e9d34232318931,0xdf9d07d313d9d53e,0x90da59032314a3d9,0x920101405a1405a5,0x8e02be8e20ab2023,43823]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0xb3250814325075d7,0x143250698c81bb4f,0x203961432505a2a8,0xd3d719c632507183,0x14325085d7143250,0x25095d7143250897,0x7981435079297143,0x432507da81432507,0xa5d714325019da81,0x143250d1d7143250,0x250e3d7143250d97,0x97143250294c8143,0x25029198ac432502,0x250719a432507143,0x1f3d4325071455d3,0x207971643250d0d8,0x507148320da71483,0x92d432507182d432,0x507192d432502a81,0x4325004d71b5d432,1]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 707) (nx := stop_X7) (decH stop_P8 816 [0x676e1616d8d10161,0xb363fb303009e301,0x9e3fb019e32b303f,0x3030fb30b70f3fb2,0x1339ec70f3d913d9,0x9e313131319117d3,0xe13d141419199133,0x7123dc0e013d7949,0x3d29d147123113d1,0xdcaf9caf91710ad1,0xe85d97d266d56d55,0xad19d79ef1d69e59,0xd21ad39d3bca2ad1,0xf569589e260d21a,0x24b2a9e6999e02d7,0x206926bc9eb9e3ad,0xb4ade70f52b56289,0x152961715a96a962,0xe9ea961a96a96d9e,0xda7020d70a96175,0x707098d707070197,0x70f431ea8b43d33d,0x180f8184080f636f,0xdea380f280f18a0d,0xad2d22dc2d12d8f2,0x4a383862dea84a84,0x4a1814a18184a8ea,0xd59010d108080590,0xd590890108901072,0x8080805908081c8,0x208105979f9e5928,0xad106ad5ad59001d,0x5914580f480f107,0x5979590ae7141297,0xd8ad59171d711910,0x7017171680f7109a,0x77975971711ae71,0x591059aad7171d71,0xb9610a2d59014160,0x5babad780f5ba56,0x2ae09e856b929608,0x43d33d0856b963ae,0x7b456565457b8bea,0xd7e57b4ae8b0800c,0xb00c00c7b28e5ae0,0xc17b0c7bc3e8b7,0x5901060405900c08,0x37ae880f323106ae,0x30303038903024d,0xe06fd37ae39ae8ae,0xdbae053d078ae0aa,0x8fd53d0e5eaae010,0x240202053d353d0,0x39320cad82d2092,0x1922d039030d202,0x9009b8d2031d213e,0xae4c0f9d239035d3,0xa9568dfb1a95315c,0xe5dae4c1a9fb317d,0xf52b44d52b5a9ea,0x15fb15a94a915398,0x1a0d5a0d315a94a9,0x1707072970767297,0xa7d10be3030fae09,0xaa1be3a141ba1410,0x505ba500be505aa5,0x53a5050a80f50a7d,0x4dc0972ddc050539,0x2ddc3bdc79dc7dc,0x954d7596ad5adc8d,0x8ddc59363d2be795,0x3797363d5979dad1,0xd6ae0a093090aa2d,0xe743ead02d3be3ea,0x79ad8ad0af9794c5,0x976df94be790aaad,0xad79f996d30a30a7,0xf279f979f95979e,0x92c80f56955be2b8,0x92069427be696be1,0x40407108be59021,0x99699969599be991,0x1699946999169997,0xe171699969996999,0x161419a1091717ab,0x19abbe09]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0xc5d713b4370d2508,0x7125039196143250,0x632506971432508a,0x5a71432505a4b81,0x713b63250716325,0x643250781479d325,0x3250816432501981,0x1425029197110d64,0x3250897163250d97,0x49716e0d43250816,0x9712507396164320,0x142507da71425077,0x2507e970b4325077,0x25071425019da743,0x432504bda8143a2d,0x250aa81643507971,0x7164325011d81643,0x3250e9613250ba39,0x250743250ba11d74,1325213]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 707) (nx := stop_X7) (decH stop_P8 948 [0x80f3cbe232363131,0xd03920131313231d,0x11dd9020f8e392d8,0x90806cdbeabcb21d,0x845d6c46dabd96cd,0xa04a060400906cab,0xe0ebe09e80f01904,0xa104a0fad4afbe19,0x3d0b1bd9a19a0bdb,0x9a819a0ce120b217,0x7d9ac9d0bd018101,0xce1ce79d87d169d5,0xaf7d0bd9a50e19a2,0x1813ce0be4e19a19,0x2bd794ce2bd08018,0x80808023d6be107,0xbd0702bdf8d80808,0x9d3bd808080803,0xd2bed6ce99e5ce01,0xd02e9e569588d260,0xbd3ad2ba2a4d694b,0x926b270d270d15e5,0x2570707070289206,0x5a9589ddd57ceaa5,0x5444d545a973deae,0xbdaa8ce05898f80f,0xd0557d061d51d506,0x15a95aac7d5aa512,0x6545a97bd88d5a95,0x7a25208080856545,0xd0b2d929ced952d2,0x1d27a082090f528b,0xd5ae87d0d92061d5,0xd9212d927ad7d222,0xbceacec4e29bdd92,0xce30808d9282083d,0xa339190f33b3a30c,0xf35dce3c93933904,0x4a309a390f32290,0xce0ece0931d30d02,0x2d0390090390de2f,0x45d3900923e019d,0x7b5858b5eaa3d93d,0x8058490f5252abd5,0xe82de57b851de8b0,0x8ba3d93d5de4de3d,0x857de7b50c7b56de,0xf9aea8ba3d93d080,0x2690fbbd0b1bd590,0x90f80890f790f20b,0xeeab90fa90f08899,0xdcdebdeade9de08d,0x9a0edeeaddea3d93,0xaed0b0eefde9a04a,0x96a16a16a6908080,0x896a696a696a6916,0xa89696a896a0696a,0x52d1ee237a3a1696,0x3233a3239b3233a3,0x9d289d6bd033a33a,0x4ae2ee0c9d309b0a,0x9b309b03030f2d3,0xb4e9bcbd329b1031,0x30db202b3d3233ee,0xda9b9a903db303db,0x80b94eecbab21d11,0x5db936dcb5ed037e,0xd105908080b9cb82,0xd105908105ee5901,0x71d105914c90f0db,0x191010119106ee59,0xfd490d47990d4194,0x5a19419b2d88e48b,0xd7ee490d1949d419,0x941e8ee54848e490,0x9405a019b2d84e41,0x49ee5a41b4104041,0x40aee5a198e40cfd,0x45abee45a184d74d,0x4e451ecee504058e,0x971d105916d90f19,0xeee090101010dee5,0x39a6d04060fee390,0x30323039339010d0,0x9303423890fe3034,0xfe3038903031fe37,0xdebd1891ba103031,0xfe6905ec5d5bd118,0x95e90f3958918912,0xb695254b56bf90f6,0x569569569bce5696,0x212693fe5456957c,0x52fbd0b2ba124fe1,0x1d39012121210a0f,0xfe2089fee0ab5fee,0x902ade1d8fe7fe06,0x109fe40191b05a08,0x1094d1b05a0afe5a,0xcfe8ce041b0bfe5a,0x1b05a01b41b61e1,0xda0201b01b01b01b,0x2e92e94020d020d0,0x40ba1a0f40]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0x625076114d432507,0x6250196148320771,0x200971d5d4325071,0x9816e0d325071483,0x432508981643250d,0x4b19714b2d320616,0x14fb325069814250,0x7e9814fb32505a8,0x971425074b714325,0xc4325071451d2501,0x3202a7143508a610,0x2507143bc2507148,0x16432505a8143e5d,0x592507110d632507,0x19614341d2507143,0x71425078c7142049,0x250711d71425072a,0x20d714250192a714,0x1499d32507148320]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 707) (nx := stop_X7) (decH stop_P8 901 [0x90190390d5e2a0f0,0x81d0ea06040390b3,0xfb5eb9dfeaa7a91d,0x6a0f5a0f4a0f3a0,0xeb90cdaa4ed027e8,0xbdb9a9b9aaade82d,0x4096462cdd46080d,0xfeefe479494f9dae,0x4956fa646d6d495b,0x956d1cd56464627d,0x6464646460965ad4,0x7aaa91d81d8ad495,0x88a0f7a0f26cffe,0x7acde84de6c2cd7a,0x6e59080b7d6cd96c,0xc603901904063909,0x1ca8de9aa0f9a0f1,0xca0fba0fbb096fa6,0xa0fda0f79bbe8de9,0x636e16e000f091ce,0xa6e100f09bb096fa,0xebb200f61c679c6e,0x67959ebb1c300f93,0xa0f079400f6bb609,0xf010ba0890500ff,0x906a696a0b0f0260,0xb50c56a50b508908,0x5018e52ee6a08052,0xdcce502ce1ce700f,0x8085150c6a43d33,0x3896930352339353,0xa38ee7e3ea1b0f69,0xe33943d333d4a34,0xf4e4a34a694a3ea6,0xee900f60969800f3,0x900f11e2b0fa00f1,0x259b00f59659b00f,0xc00f262292030d24,0xd0c00f26272083d2,0xabad31a3530702b5,0xae1a47d31a083131,0x31a31a3031303ae2,0x870707070383031a,0xf7390707078080,0xf59404101940590d,0x403cd41904140e00,0x190414059f00f459,0xcd5cd4cd404b9410,0x84395be4b94010f6,0x97cd6cd4b9429404,0x80b96cdb9a5d05b,0x1d30d28fce268cd2,0x1d99d22926297e8a,0xcd6232296080282a,0xd92961d94367dd99,0x23b0f328bd3239ce,0x3731d96d96d96323,0x4a5b0f04b0f09191,0x110f097b0f196b0f,0x2e0e210f4094194a,0x3c928be47463b646,0x7c929df9310f64c9,0x9646323228df96c9,0x410f4094da40919f,0xa94029e408b0f409,0x19a9419a9419510f,0x1acd1acde9acde91,0xb0f14120d120d1da,0x80808140ce1412b9,0x3bd08d8080808080,0x23d7610f0ad4bd10,0xf3a0ea710f3a5de0,0xb810ffad0390ab0,0xf02cb0fbb0f09ed,0x404b0d3eebc0eadb,0xcc9610febaceeb0f,0xce3e4bc4da4bcc95,0xb4b0deb4b0d4eb4b,0xdc3deb4eb4045c4e,0xb1d1aefb0f40405f,0x4c3d4c3d4da4c3d0,0x1d40a1eb1d400c0f,0x9b1d04b1d4a0d4b,0x92cda9d009290929,0xfecccdbcd41946d3,0x10f4a9402c0f41c0,0x4a900d43c0f14199,0xea9ec57e15a10fec,0xcd414a941910f1c7,0xa0e4b10fdcdccdb,0xa9429414c10f4a94,0x9dcd07d15ecddcd4,0x290191c10f17bda,0xd416029019106291,0x4b0e9926296d9100,0x122961646171283d,0x961719bdd916f9d,0xa6096fa609624c0f,0xe0979093b5c0f09f,0xe2679e6e09609656,0x67979ee10fd10fb3,0x7597895975975979,366425]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 32 [0xd2507143f5d2507,0xd20714207496143f,0x1662d32507148370,0x2504b8148320d0d7,0x13b432502981bb43,0x4250719714257196,0x19f961425074c71,0xb713b432505a8142,0x1635925071483204,0x2a907614380d2507,0x6432508168320614,0x814325029e1d819c,0x698981432502989,0x8433a25029714325,0x250e971432502969,0x81432506906d8143,0x5021d7143250ba2a,0xba71432502b71632,0x43250ba4b8163250,0x133c2503971]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 707) (nx := stop_X7) (decH stop_P8 887 [0xf0201fbd20d1e120,0xd4dd3d0fe03be6c0,0xd090d3d0d3d04060,0x4e39f10f75e02940,0xcd89d02ed19a10f4,0xf49ca491936d390,0xf449ca49ca020f00,0x8c0f7c0f49649120,0x23e909bbe49f9496,0x20f207a202049349,0xac0f9c0f27a20392,0xa649fa649263e490,0xd5649649f9fae49f,0x20f3034964985dfc,0x3030323034303093,0x4c9fbe32032363c9,0x4ad3c0d323032c93,0x3c0d43e137303c0d,0x4a3c0d339d9ef6d2,0xc0d3c0d32420f303,0x5d26296196389303,0xd49d1948c58d4247,0xd8c91d61d2684d3c,0x971d198c01d19221,0xc9cd2908cd40d290,0xd65d209290919298,0x468d48d8c230d434,0x60994d74d198c00d,0x98c31d092092909,0x281d51d8c091941d,0xfc5cd4cd41911d8c,0x8439cc0f4b94bc0f,0xc4b930d4dc0f0419,0xb9fc77e05b9f10ff,0x49240d1dd0dd6080,0xef7e287e492ddece,0xdd83e492dbe2ddff,0x1717123171dee492,0x520f78914bd71197,0x424270d242427171,0xdc935620f2424242,0x720fbc35352c97f8,0xfc0f0ec0fabd5b0d,0x920f2820f5050d0f,0x20f5c5ce0ee810f5,0xfb20f2d0f1d0fbca,0x5d20fb0debb0dc20,0x3d0f5c05256be3d,0xc525c52e3d5c9e25,0xf4094da409193fd5,0x94d0f419b9409120,0xd09291939cbe4193,0xc424e9cd0d455ed0,0xafdde20f07e50d49,0x7e09d0d0940d50df,0x50dd0d4967e099c4,0xd0d6d0f50d9c5d0f,0xdd0d4ee9cdfeb7e,0xcdca6ee50d9c5ee5,0xf300ffcd4dd23dd1,0x10f6ded10ff3df20,0x5dddb09d030fede7,0x20f70d2dadcaf9ca,0x86dded130f2c20fb,0xfdb8d0f7d0f2db,0x353560d5360d1fd5,0xd35e5357c54b3535,0x535357c35352a560,0x30cad3b903b9353,0x3230f03703030389,0x3937b0339307fd32,0x30303038039d0f23,0x4a3ad0f3330fbae0,0x1303bd0f1a30c130,0xd0f3101313131319,0xf9ae089010d013c,0x10f5e10d330f0123,0x339303ea313109fd,0x303033933930339,0x930303103190303,0xfe59010190590393,0x13a913a93101910e,0xfe9131a313167d3,0xe909e979e91e94dd,0xe9e9d1e91e989d0e,0x29e923e96e929e91,0x9e9d1c6de91e94e9,0xf208bed0f3a0e91e,0xe08b1e0f0e0f0fd0,0x19050390030f3add,0xf402e0f4094da094,0x9195a19419393e0,0xf540d2e409430f4,0x419396ed4197fe53,0x30f207a630f3a019,0xf4e0f830f530f07,0xf042d03905dd3a5e,0x89ced930fa9ea20,0xe90e94e92e90e989,0x397bee90e909e979,0xe96e92e90e9890e9,0xe90e953e94e92e90,0x2e0a30f01010e90,0x89089039da30f]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x6 : List (List Nat) := decS stop_W 32 [0xc2d71431d33c207,0x614832030d714832,0x142502b61425016d,0x425019714250a9d6,0xb9d61bb48320710c,0xd614320d2d614320,0x16bb325071432026,0xd432507143290d06,0x4b7136d4325071c9,0x8163204961432049,0x5a39714370d2502a,0xd7148320ba713250,0xb3250da8143250e2,0x796143250d9d714f,0xd7163250aa716350,0x632502a716325011,0x505c716433c25081,0x5071480d25061432,0x163250771433a2]
set_option maxHeartbeats 0 in
theorem stop_I8x6 : LevelN true stop_T 8 stop_D8x6 := levelStep_fast (nl := 707) (nx := stop_X7) (decH stop_P8 750 [0xb209a8d270707670,0x200fb30f27938d23,0xe8d37927963d363d,0xc1d6e0fe909309e9,0x96f96c1d38d7e0f3,0xfc30f6c1d3c1d7,0x904ef96c1d679f94,0xd96196196796f967,0xe0f48e0f0919d30f,0x99fe1939ae0f409,0x6198fe39830f32e0,0x296d99cd6196c619,0x900dc9a7ed90de12,0x99dc9208ed92961d,0x171d96171be0f992,0xa49f9e30f100f49,0xa49ca49f9e7d30a3,0x49f909110febe49c,0x9f9496496410f494,0x9496496de0fce0f4,0x9293c2909290949f,0xe39220f66e261961,0xb2909290919619e8,0x700f0192919f30f9,0xd0f30f3a0eae7d3a,0xf02040f510f0bafa,0x2b0140f0bd4ed30,0x10f29caee0f290ea,0x297940e320ffe0f0,0x10707070707929ca,0x20921612fbd4fe16,0xb3d26dd20e2d229,0x20306dd7cd262192,0xf23c7a3a06dd30,0xc3a23a23a23af3da,0xe3a2cd23a0cd7dd3,0xfe4d3c9b3c08de1d,0xdb02db20240f2720,0xf3134309340f3130,0xc9329363131310f0,0xf1013136c934c93,0x79019d440f808044,0x40961b0904deee09,0x91f0f790979430f,0xd7909790979f973e,0xddb6d04d79c91b04,0x97904d792ade10f5,0x9791b791bc91bc90,0xf9919691999bad6,0x9196906962a4b62f,0xb68e62a296069196,0x62a4b6e2e69d00f4,0x3f0f3730373034b,0x5903890303030373,0x4014014020d590da,0x7ade4debd89ba890,0xfde7deb7d64d0dbd,0x40fb9ed20fdadebd,0xfbbd5600f89eed5,0xf6b6f0f5f0f0504f,0x6d2a9f0f58f0f7f0,0x589690525bce3d50,0xf52a5240f6b06989,0x96ce5695740f2640,0x7c2a5130f6b930f6,0x5fed2e3d5540f2a5,0xf0faf0f202695269,0x40f73d690202120b,0x8dda40f940f06908,0x6d01e2ac40fb40f,0x9690692a2692aba5,0x2acbd8dd06989698,0x90ad56959bd27bd5,0xba2a28d8dd2ac6d6,0xf252a225e5c5d2a,0x3bf1e520692695d4,0x515725cf0f253b5,0x750575053b50abe5,0xc26229204ad20505,0xe420f26272027c27,0xd7c27ed7520f7ca4,0xf0f09b9197c2723a,0x6e591939ef0f4b9d,0x5989159459659890,0x9f40fe40faa25989,0xff0fabd58edd00eb,0x8898ee80001fbbd,0xd28b97ddaacfecee,0x1cdaa9de85891d81,0x20f57adb9a9b93dd,0x802808ed640f89e8,0]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x7 : List (List Nat) := decS stop_W 32 [0x25019714351d2507,0x2d06143eb2507163,0x97143203d061432f,0x3290d04b7142507e,0x250716432501a814,0x64325000d81e0d43,0xa907714320492a71,0x5061432508c71432,0xa71413d250614bc2,0xb43250798143250a,0xa714325f1d02a813,0x3250ca2a8143250c,0x5b02a714325b0614,0xd7143250e9d71432,0xd3250da8143250f9,0x749714320f96140a,0x4c71432009614320,0x761432a906143250,0x1482019614820]
set_option maxHeartbeats 0 in
theorem stop_I8x7 : LevelN true stop_T 8 stop_D8x7 := levelStep_fast (nl := 707) (nx := stop_X7) (decH stop_P8 893 [0xa1d8cd2428cad262,0x1d8bd26229262838,0xa2aa238a1d20282a,0x28201f101ff3d27,0x83de2891d81d27a2,0x64d2d927a4dd2bde,0x10802820740f920f,0x6e050fda1050f19a,0xa16141bd19a19a18,0x39150f1be2291919,0xf12e22919291910e,0x901929195fe39630,0x1910e20f593cd105,0x4270d24242105910,0x93524301f2424242,0xf0535352c9dc4cec,0x45b4d52589525401,0xce140f52526a0895,0xb4d5f3e2800fdce3,0xd3fe52d40f522fe5,0x590250fd1d5c1ed1,0x3d3089104061014e,0x313c4d303893523d,0x89030250f345e131,0x9103d32909501f29,0x292b3d80e32350fc,0x12296291450f1291,0xbcbd31291ecd2913,0x294291291450f319,0x49c78e4292afd409,0xfa299eee00f47949,0x2e49542962e49529,0xe40f5429429fa299,0x29429429f9e4921e,0x4ac40ae495294294,0x942b601f4ec4daec,0x3dec701f14a0d4a,0xec4ec1a900d41315,0xa94a94153173da94,0x940901f4801f0919,0x22e2619a919040fa,0x94196196fe39730f,0x2a46b4da6ba01f41,0xd42ab3d6b0419424,0x6bc96923dc969583,0x31373136942a46b4,0x31315bd373138937,0x9550f99ac9941991,0x9ac9949919949940,0x2999499399599299,0x1fac4c9840f99199,0x1fc914d99acdab0,0x1c9d914dc9e5d99c,0xac1c9650fc9199d9,0x4bcdc8ec914d350f,0xfac1d94c9d9c9ccd,0xda40fd9c999c9210,0x9c999c9d91650f14,0xc9994c9993999d99,0x9c999c9ac750f994,0x9c999c999c999399,0x4c999c9992999ac9,0xf994c999c9992999,0x8e340f2d01f29940,0xff92979f9b10f29d,0xf550f4f92979c40,0x294292f0e43b2975,0xc92e01f299be4794,0x969c949ef9294c93,0x4293232b40ff929c,0x120d591da591f929,0xa101960610140140,0x5b075b0606060605,0x9850f6fa65b075b4,0x2d09950f40d682d0,0xff3d52d850f6793,0x9290979679f1d95,0x2dc9bdddfd040d29,0x903dc9caea8e390e,0x9190929afeaee193,0x397dd6bd07cd2902,0x19ecd2939291926d,0xb49fa011ff01f1c6,0xf49311f211f111fb,0xf491c611f511f411,0xd0dd6fa46e26e020,0xeb6ee30f49bb491d,0xe1c620f61c4979d6,0xe491c69ebbf20fa3,0xb649f6e310f6bb2b,0xfc4dafc4244be49b,0x4a0d49dd711f4b94,0x30d4b9e2dfc811f0,0x4b94fc4fc0309dd,0x2e09229fa2909dd3,0x79a2e099c29fa297,0x931e9cf40f7ce229,0xe0d4ffde0d679297,0xe494f0d4b8ef0d09,0x6d49e0dbeef00f7e,0x49f0d4940d649fae,0x7de0db30f6e0d37d,0xd49e0d66df0d3ddc,0xf0d50dc30f6f0d6a,0x6b8d4926fa69ad49,0x2677d49add1dd0dd,0xd49297dadd4ddd7d,0xaad49add654]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x8 : List (List Nat) := decS stop_W 2 [0x5002d7163250d0d7,5170]
set_option maxHeartbeats 0 in
theorem stop_I8x8 : LevelN true stop_T 8 stop_D8x8 := levelStep_fast (nl := 707) (nx := stop_X7) (decH stop_P8 45 [0x11f0aa0aa150f3a0,0x390fcd3a02a11f9,0xf262da2a50f24205,0xa50f20282b50fb11,0x230e0b50f5cd4cd2,128]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := (((stop_D8x0 ++ stop_D8x1) ++ (stop_D8x2 ++ stop_D8x3)) ++ ((stop_D8x4 ++ stop_D8x5) ++ (stop_D8x6 ++ (stop_D8x7 ++ stop_D8x8))))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append (LevelN_append stop_I8x0 stop_I8x1) (LevelN_append stop_I8x2 stop_I8x3)) (LevelN_append (LevelN_append stop_I8x4 stop_I8x5) (LevelN_append stop_I8x6 (LevelN_append stop_I8x7 stop_I8x8))))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 258 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[16,13,30,2,20,6,34,8,17,0,22,33,54,48,47,119],[53,131,21,67,40,84,56,7,92,95,193,571,570,123,134,110],[151,82,388,654,474,475,401,638,480,464,273,616,428,648,283,152],[641,651,290,276,271,419,411,420,515,465,432,500,413,612,526,470],[593,425,459,467,541,542,433,615,461,429,453,486,510,585,447,476],[569,463,462,430,455,431,456,449,414,502,421,367,450,503,551,504],[574,469,408,477,516,403,437,491,523,617,642,416,279,409,441,443],[451,621,423,410,478,517,479,520,492,522,424,498,440,11,405,505],[514,507,457,448,508,458,490,605,427,438,620,525,564,531,555,533],[601,568,565,532,656,657,567,613,575,579,548,566,592,591,588,528],[658,611,609,544,540,610,625,627,619,652,636,557,559,558,481,614],[561,484,581,529,530,582,485,584,624,434,628,583,468,587,550,534],[473,594,426,506,496,483,563,650,446,554,472,622,607,537,482,509],[538,415,444,553,580,524,633,513,634,635,578,445,572,439,556,454],[452,631,404,573,545,600,442,604,501,547,549,639,597,535,653,560],[595,596,603,499,466,630,521,640,590,598,436,173,629,435,489,602],[577,623,599,497,659,632,606,493,422,511,552,512,589,576,471,618],[406,536,407,539,643,645,644,647,646,418,417,495,494,649,562,608],[637,655,412,402,460,487,518,543,519,586,527,626,546,488]]
def stop_D9 : List (List Nat) := decS stop_W 25 [0x4fb3250713250396,0x2506971432502971,0x7971432505a7143,0xa71433c250714325,0x13b432507143250d,0x6142507616432507,0x1bb4325071425019,0x462d325071483206,0x50d0d7143250ba71,0xb714370d25071432,0x9616325061432504,0x71432502a7143204,0x432507714325011d,0x1432501971]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 258) (nx := stop_X8) (decH stop_P9 1008 [0xcfbebdb6cbbb262,0x66cbb5c44c3c2c1c,0x56d9c161918c47c,0x16161dc4ccbcac8a,0x48a1476d66d18a16,0x96d13aa86d839aec,0x9bac6db6d3a9a6d3,0xe6d343294d6dca3a,0xd6863fc9a07df6d,0xd3a930d20d310d0,0xd63dba96350d9a4,0x273434380d70da96,0xd0aba27d17d70ada,0xa7057d747d17ea37,0xd70a90dda67d70f,0x202d0dc0db0da0d4,0x1d2f0dbc0ae0dda7,0x21d011d270727070,0x21dfa02010bca040,0x761d51d41dcc431d,0x40ca4081d71d704c,0x91d1b3b42412b41b,0x1dc1d7b1da1d60d4,0xd702df1d4e1d1b4d,0xb342d32d422d12,0x7362d1352d5077d3,0x34372d97d87d32d3,0x92d82d3512b34a7d,0x324bb7d7232937c7,0x30fa329312915171,0x6b3bd7d36b35bc7d,0x208df7d131e7d4b3,0xdc2db2d3a2d5b229,0x3f2d5b311d2e2dd2,0x22936b313d203dec,0xd23d09191292293,0x3d71d018d1233d17,0x928d16163d2153d4,0x8d121212112d43d0,0xd93d83d673d1a103,0xde3d2d3dc3db3da3,0xa78d068d58d48d01,0x4d1af3d451d88db,0x98d14d63d2f1d626,0xdd8d7bc8d1b8da8d,0xde8d13d24224d482,0x39893a2a3b09d4f8,0x49d5939d29d4919d,0x99d89d79d069d59d,0xd05910d04934d39,0x9fb5944d93d4939b,0x93a2ac2d059b1d04,0x79691b9d69a9d893,0x54d89d9d01791c9d,0x6989d0d07930d069,0xd1d0692c7964dc3d,0x80b974d802e2d079,0x60e3d284dac3e9d,0x2ad1ad020adf9d06,0xd50d94dc9023ad01,0xd4add4dc4d1b4da4,0xde0d74dd96ad8b5a,0x9c9f4d1c9e4d9931,0x6cd905d04dc97ad9,0x15d1d9b91e1d99c9,0x9d98ad99d919972d,0x69ad18910101f2d9,0xce925da3d09aad1,0x9cad80bad1218910,0xdfad0ead104dad0b,0x5ddc4e4d8021bd0b,0x2bd05ce945df3d3,0x3bd865d055d53de9,0x25bd039064bd039,0x75dd3d3515d4d801,0xb98060151503ce9,0xbd7bd060694d6bd8,0x23de9abd0209bd18,0xbd0905009aa5085d,0x5409109dbdcbd9bb,0xb54a097b5ebd094a,0x995d9bfbd094092,0x84d4a5b5d09a5d56,0xbf4d0935d441df0d,0x5095095641094099,0xc5d1a03d44a09409,0x64de5d25d44dd5d6,0xd3cd2cd1cd0cd75d,0x2d62605d1a45d461,0x92d7cd6cd5cd4cd0,0x819b989cd8cdf5d4,0x1981988bacd19819,0x934d06dfc85a8198,0x195a090d86a854d1,0xacb6ac5d73d5a95d,0x42d16d196a91d05,0x50bcdea5a2d06a19,0x9fcdecdabdcdccd0,0x5192f97b51dd0ddf,0x916dab3dd2dd7a4b,0x36d1926d580d85df,0x915dab55d7a81d25,0x222d7af914d2519f,0xd4dd1012197a5219,0x1319129126dd165d,0x5d24d3165d29746d,0xd7dd391291298c7f,0x49aa5add9dd498d,0xb559ea5cddbdd59,0xedfddedd029ddd0,0xa100d04906d391ed,0xda4d39a0d05903a2,0xd49a5d5499c149b4,0x9a1d049eb59d5d83,0x52d559126d533d15,0x91391b2d05946d10,0x1793ed1692ed8b13,0x2a120d069194ed10,0x89c4d1c0d079103a,0x9e5db3d69b5d1691,0x36d1791c1d0691c7,0xd2d0791062d]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 25 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[30,33,34,40,422,419,404,425,412,416,426,413,418,414,405,406],[417,415,403,420,411,421,402,407,410,423,408,424,409]]
def stop_D10 : List (List Nat) := decS stop_W 1 [21177606]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 25) (nx := stop_X9) (decH stop_P10 38 [0x392919098765243,0x9992893791695949,0xaf90e912d90c9b9a,0x3a102a11a0]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 18046193601175658498
def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [10]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 5) (p2 := 37) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130307__k13
theorem PEqualNP.Outside.V_meta_130307__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18046193601175658498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18046193601175658498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130307__k13.upper, PEqualNP.Outside.V_meta_130307__k13.lower⟩
