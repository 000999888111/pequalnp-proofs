import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129481__k13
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
def w0 : Nat := 18374966859414961920
def w1 : Nat := 12297829382473034410
def w2 : Nat := 14757395258967641292
def w3 : Nat := 17361641481138401520
def w4 : Nat := 18446462603027742720
def w5 : Nat := 17361376567555522560
def w6 : Nat := 18374686483949813760
def w7 : Nat := 67555025218437360
def w8 : Nat := 6148820867675914240
def w9 : Nat := 71776119077928960
def w10 : Nat := 11596945995831746800
def w11 : Nat := 17294086455919964160
def w12 : Nat := 11574427654092267680
def w13 : Nat := 6124988953138320640
def w14 : Nat := 18442520853841248000
def w15 : Nat := 14770906264011328764
def w16 : Nat := 18422818335611355050
def w17 : Nat := 1081144286285725440
def w18 : Nat := 12153149036796881064
def w19 : Nat := 723401728380766730
def w20 : Nat := 18442521884633399280
def w21 : Nat := 17072280789786094828
def w22 : Nat := 67553994426286080
def w23 : Nat := 17293822573129236480
def w24 : Nat := 67818908009165040
def w25 : Nat := 18084954904991541930
def w26 : Nat := 47851476196393130
def w27 : Nat := 18378908608601456640
def w28 : Nat := 6845575888801652480
def w29 : Nat := 12249977906276641280
def w30 : Nat := 17723071912712929280
def w31 : Nat := 18442240478376099840
def w32 : Nat := 6172840429334713770
def w33 : Nat := 17294087486712115440
def w34 : Nat := 18420003542893920160
def w35 : Nat := 12321754755499010730
def w36 : Nat := 17076784458133990652
def w37 : Nat := 3674993371882992384
def w38 : Nat := 18398611856975790080
def w39 : Nat := 12320347724212513530
def w40 : Nat := 11596945652234363040
def w41 : Nat := 12250071364765024000
def w42 : Nat := 11574515958619894000
def w43 : Nat := 12320347380615129770
def w44 : Nat := 1152640029898506240
def w45 : Nat := 18229723555195321596
def w46 : Nat := 1080880403494997760
def w47 : Nat := 723578337436019370
def w48 : Nat := 17207390840222969548
def w49 : Nat := 18432388630850633676
def w50 : Nat := 18229445395933298688
def w51 : Nat := 5787213827046133840
def w52 : Nat := 3472328296227680304
def w53 : Nat := 5497853135693827148
def w54 : Nat := 14703351238792891404
def w55 : Nat := 6872211557990727680
def w56 : Nat := 17216961135462248174
def w57 : Nat := 18062524867779689130
def w58 : Nat := 6124895494649937920
def w59 : Nat := 2459565876494606882
def w60 : Nat := 768438411859724970
def w61 : Nat := 12252792698994076170
def w62 : Nat := 17076523891058016256
def w63 : Nat := 17339123139398922400
def w64 : Nat := 6196671613727866880
def w65 : Nat := 12321567108377804800
def w66 : Nat := 11596769043179110400
def w67 : Nat := 17678035916428738560
def w68 : Nat := 14771525306237779968
def w69 : Nat := 3684563667122271010
def w70 : Nat := 11597033956761989360
def w71 : Nat := 12252793386188843690
def w72 : Nat := 14770906057852898508
def w73 : Nat := 18422537230001766400
def w74 : Nat := 18398892232440938240
def w75 : Nat := 14770959040569474300
def w76 : Nat := 17721934948970067440
def w77 : Nat := 18422724877122972330
def w78 : Nat := 17365598692207165440
def w79 : Nat := 1085086035472220160
def w80 : Nat := 17072298450691620092
def w81 : Nat := 18432107379212156928
def w82 : Nat := 11577242446809702570
def w83 : Nat := 3689292520605548544
def w84 : Nat := 1148435428713435120
def w85 : Nat := 5787125522518507520
def w86 : Nat := 11601167776886005920
def w87 : Nat := 17721757996317431040
def w88 : Nat := 18442505391958978800
def w89 : Nat := 12249978636421081770
def w90 : Nat := 18229670572478745804
def w91 : Nat := 70932776479359228
def w92 : Nat := 17216698429492559872
def w93 : Nat := 23925373025976320
def w94 : Nat := 12297641735351828480
def w95 : Nat := 6849693559848632320
def w96 : Nat := 18419722480234004480
def w97 : Nat := 17721664537829048320
def w98 : Nat := 6193857894752256240
def w99 : Nat := 6293499005738876928
def w100 : Nat := 18422255377067868072
def w101 : Nat := 15986934255957377024
def w102 : Nat := 11600991167830753280
def w103 : Nat := 17654110543402762240
def w104 : Nat := 13902824189954408688
def w105 : Nat := 48038393173158570
def w106 : Nat := 16204198715729174752
def w107 : Nat := 17654379923751630080
def w108 : Nat := 18419899089289257120
def w109 : Nat := 6269106340270987008
def w110 : Nat := 14771750482783227084
def w111 : Nat := 68961369310167040
def w112 : Nat := 18158513701785698304
def w113 : Nat := 11574251045037015040
def w114 : Nat := 12249790989299875840
def w115 : Nat := 6845471435196989440
def w116 : Nat := 17364192047467724970
def w117 : Nat := 5832162549594849520
def w118 : Nat := 17678299799219466240
def w119 : Nat := 18377781652132396810
def w120 : Nat := 22518341739479120
def w121 : Nat := 9847833801217706154
def w122 : Nat := 14770680881307451392
def w123 : Nat := 18158790778715962368
def w124 : Nat := 11529390970613309440
def w125 : Nat := 5832250510525092080
def w126 : Nat := 790955722807052810
def w127 : Nat := 792363097690933770
def w128 : Nat := 4938272343467771016
def w129 : Nat := 17072245467975044300
def w130 : Nat := 17149969068787297792
def w131 : Nat := 12317532931495078640
def w132 : Nat := 14738254668489084040
def w133 : Nat := 17207409531920646092
def w134 : Nat := 12295014589755599520
def w135 : Nat := 6193856863960104960
def w136 : Nat := 3472275313511104512
def w137 : Nat := 17348130476094714048
def w138 : Nat := 12610271374108307200
def w139 : Nat := 6868093886943747840
def w140 : Nat := 14700029562624999168
def w141 : Nat := 18397204482091909120
def w142 : Nat := 4923635421337109588
def w143 : Nat := 1148699311504162800
def w144 : Nat := 17207353456827616460
def w145 : Nat := 1148698280712011520
def w146 : Nat := 4222124651642880
def w147 : Nat := 18389322083230547712
def w148 : Nat := 4957412933946328268
def w149 : Nat := 17316604454062059520
def w150 : Nat := 11596770073971261680
def w151 : Nat := 17723336826295808240
def w152 : Nat := 18420003886491303920
def w153 : Nat := 3674937296789962752
def w154 : Nat := 18432332555757604044
def w155 : Nat := 17365863605790044400
def w156 : Nat := 18085043209519168250
def w157 : Nat := 18216212550151634124
def w158 : Nat := 15924971278159633664
def w159 : Nat := 12288259087233755784
def w160 : Nat := 14699973487531969536
def w161 : Nat := 5764695485306654720
def w162 : Nat := 18397485201154441040
def w163 : Nat := 1083959766197927850
def w164 : Nat := 1234568085866942754
def w165 : Nat := 17076802050320039164
def w166 : Nat := 6126302869533818880
def w167 : Nat := 70369474338488490
def w168 : Nat := 6845751810662137600
def w169 : Nat := 17076784389414513900
def w170 : Nat := 12288259233262643882
def w171 : Nat := 66992066674950382
def w172 : Nat := 26740122793738240
def w173 : Nat := 5479838462302243852
def w174 : Nat := 17341937932116357290
def w175 : Nat := 6845487927871409920
def w176 : Nat := 216453157629263616
def w177 : Nat := 768614333720210090
def w178 : Nat := 6076574518398440532
def w179 : Nat := 70931694147600384
def w180 : Nat := 45036683478958240
def w181 : Nat := 9838263505978427528
def w182 : Nat := 17655517918286643200
def w183 : Nat := 18377512271783528970
def w184 : Nat := 6172746970846331050
def w185 : Nat := 18446463333172183210
def w186 : Nat := 12176793295623334140
def w187 : Nat := 4957338167155622092
def w188 : Nat := 12295108391841366000
def w189 : Nat := 71209853409623292
def w190 : Nat := 18443928228725128960
def w191 : Nat := 720856316012199680
def w192 : Nat := 18397484857557057280
def w193 : Nat := 12659337080509235200
def w194 : Nat := 17339123482996306160
def w195 : Nat := 17316340571271331840
def w196 : Nat := 5497782492071726092
def w197 : Nat := 384213343299502080
def w198 : Nat := 18377782339327164330
def w199 : Nat := 6869396808222965760
def w200 : Nat := 6076481798644432896
def w201 : Nat := 18158791861047721212
def w202 : Nat := 18401426606743552000
def w203 : Nat := 768437724664957450
def w204 : Nat := 12610359335038549760
def w205 : Nat := 12252616777133591050
def w206 : Nat := 14355223815585792
def w207 : Nat := 18379188984066604800
def w208 : Nat := 17294102948594384640
def w209 : Nat := 17316604797659443280
def w210 : Nat := 1080863910820577280
def w211 : Nat := 47850746051952640
def w212 : Nat := 17506321826814554866
def w213 : Nat := 17149707385019826176
def w214 : Nat := 12655396018517508000
def w215 : Nat := 12273716362325852160
def w216 : Nat := 6172933887823096490
def w217 : Nat := 18442521541036015520
def w218 : Nat := 9847833655188818056
def w219 : Nat := 1075813776603614958
def w220 : Nat := 17153909778591706638
def w221 : Nat := 1013009672410427118
def w222 : Nat := 18014674465325120250
def w223 : Nat := 792352059624980480
def w224 : Nat := 790956753599204090
def w225 : Nat := 5832161518802698240
def w226 : Nat := 18082139425079339520
def w227 : Nat := 17063273453090303180
def w228 : Nat := 9838301035402668714
def w229 : Nat := 12320160764286075120
def w230 : Nat := 12153241756550888700
def w231 : Nat := 17347865768670265344
def w232 : Nat := 1084522862180368332
def w233 : Nat := 8598835140628919040
def w234 : Nat := 18062436906849446570
def w235 : Nat := 6869413300897386240
def w236 : Nat := 14703140132560309260
def w237 : Nat := 11577253441925982890
def w238 : Nat := 18445898553562562304
def w239 : Nat := 13902612052929675264
def w240 : Nat := 17577605424812667648
def w241 : Nat := 18215934597048041472
def w242 : Nat := 6147413492792033280
def w243 : Nat := 6147506951280416000
def w244 : Nat := 12320159733493923840
def w245 : Nat := 14703352063426612428
def w246 : Nat := 18420002855699152640
def w247 : Nat := 18014585430653053440
def w248 : Nat := 17654204001891144960
def w249 : Nat := 3684544975424594466
def w250 : Nat := 17339035178468679840
def w251 : Nat := 11577242403860029600
def w252 : Nat := 15046755950319947984
def w253 : Nat := 18384537154654240546
def w254 : Nat := 18014673391583296000
def w255 : Nat := 13889366167627297008
def w256 : Nat := 6125175870115086080
def w257 : Nat := 6144129543616877892
def w258 : Nat := 13522827173100698538
def w259 : Nat := 13527593556008217258
def w260 : Nat := 17577817561837401072
def w261 : Nat := 9277556796665397440
def w262 : Nat := 14142644529479861316
def w263 : Nat := 5480015414954880252
def w264 : Nat := 17865875383450097408
def w265 : Nat := 14771187532829674700
def w266 : Nat := 790944684741099520
def w267 : Nat := 67834369891434240
def w268 : Nat := 791220636389931770
def w269 : Nat := 17188250249744412296
def w270 : Nat := 6173027346311479210
def w271 : Nat := 5809732168785612960
def w272 : Nat := 11551909312352788560
def w273 : Nat := 1128995762482118570
def w274 : Nat := 17341674049325629610
def w275 : Nat := 17005851681654631424
def w276 : Nat := 18442417431028736240
def w277 : Nat := 12317626389983461360
def w278 : Nat := 6192450519868375280
def w279 : Nat := 6868005926013505280
def w280 : Nat := 6123770677074591996
def w281 : Nat := 18421974280048214016
def w282 : Nat := 6269010682759348224
def w283 : Nat := 17940274559315388584
def w284 : Nat := 18422159719556229288
def w285 : Nat := 1148417905246863360
def w286 : Nat := 6868269808804232960
def w287 : Nat := 17216398039479807692
def w288 : Nat := 18379471558555009024
def w289 : Nat := 67253750442421998
def w290 : Nat := 18384256633160204288
def w291 : Nat := 2315115122590281968
def w292 : Nat := 2450238573325123328
def w293 : Nat := 6848390681519087370
def w294 : Nat := 17699416607230588320
def w295 : Nat := 745920070120245850
def w296 : Nat := 18377501233717575680
def w297 : Nat := 11529479962335703280
def w298 : Nat := 12317344983726161920
def w299 : Nat := 18206079296368868520
def w300 : Nat := 18205801497884098560
def w301 : Nat := 1104789283846553600
def w302 : Nat := 1107604033614315520
def w303 : Nat := 6196672343872307370
def w304 : Nat := 11599760788549181690
def w305 : Nat := 12176607495338065920
def w306 : Nat := 5479979199790631948
def w307 : Nat := 68962400102318320
def w308 : Nat := 17072020291429597184
def w309 : Nat := 18082233914359873520
def w310 : Nat := 18375530908880142336
def w311 : Nat := 12288352837779914700
def w312 : Nat := 13775712468136176
def w313 : Nat := 18086362279875422890
def w314 : Nat := 12658210811234942890
def w315 : Nat := 11577066524949217450
def w316 : Nat := 8598779065535889408
def w317 : Nat := 9847871184613059242
def w318 : Nat := 12177451920268394496
def w319 : Nat := 12177637359776409768
def w320 : Nat := 18374311181117467306
def w321 : Nat := 6158391016886304768
def w322 : Nat := 3459029428208726256
def w323 : Nat := 6533133897166379690
def w324 : Nat := 18062249259728240640
def w325 : Nat := 1148434397921283840
def w326 : Nat := 6151635617443676160
def w327 : Nat := 12275311040733555290
def w328 : Nat := 14748387922271849644
def w329 : Nat := 9847270842674219176
def w330 : Nat := 18017400223370488330
def w331 : Nat := 18158738002157816832
def w332 : Nat := 70932570320928972
def w333 : Nat := 18388477658300219136
def w334 : Nat := 14916202344789114624
def w335 : Nat := 12295013902560832000
def w336 : Nat := 3688504170768249600
def w337 : Nat := 5832426432385577200
def w338 : Nat := 13902876966512554224
def w339 : Nat := 12295003594639319200
def w340 : Nat := 12320435685142756090
def w341 : Nat := 724809103264647690
def w342 : Nat := 12273904009447058090
def w343 : Nat := 14762180333572836556
def w344 : Nat := 12302614457078229674
def w345 : Nat := 17298309611363758320
def w346 : Nat := 1220494122279768304
def w347 : Nat := 1296755218007916544
def w348 : Nat := 17298590124267859984
def w349 : Nat := 17149970090989514478
def w350 : Nat := 70369817935872250
def w351 : Nat := 432064089351454720
def w352 : Nat := 18084767257870336000
def w353 : Nat := 45300909867069680
def w354 : Nat := 18422817605466914560
def w355 : Nat := 287948901242044416
def w356 : Nat := 3458817291183992832
def w357 : Nat := 13511005043687472
def w358 : Nat := 11574438692158220970
def w359 : Nat := 11719107999768421026
def w360 : Nat := 9982943851654580874
def w361 : Nat := 15914838024376868060
def w362 : Nat := 18082228416801733360
def w363 : Nat := 17364456273855836410
def w364 : Nat := 14916149568230969088
def w365 : Nat := 1084258154755919628
def w366 : Nat := 17197820544983690922
def w367 : Nat := 14141518612392887360
def w368 : Nat := 14717988160923552832
def w369 : Nat := 4669178159680995532
def w370 : Nat := 791225103155920650
def w371 : Nat := 4947279680163562664
def w372 : Nat := 789817685322366720
def w373 : Nat := 17153100529443540492
def w374 : Nat := 4938421877049183368
def w375 : Nat := 1234549394169266210
def w376 : Nat := 12175667034938976424
def w377 : Nat := 287384851776864000
def w378 : Nat := 6192729864541372160
def w379 : Nat := 12317625359191310080
def w380 : Nat := 14767583557051285248
def w381 : Nat := 4938347110258477192
def w382 : Nat := 1234586777564619298
def w383 : Nat := 18370444568088866304
def w384 : Nat := 17365318239432605934
def w385 : Nat := 1075797361238605824
def w386 : Nat := 17153648034694692864
def w387 : Nat := 17370665241789136896
def w388 : Nat := 1076060067208294126
def w389 : Nat := 1292814568333049856
def w390 : Nat := 17153910740664381166
def w391 : Nat := 17213019463585164800
def w392 : Nat := 16207893134928904430
def w393 : Nat := 17153663487987027470
def w394 : Nat := 1075812814530940430
def w395 : Nat := 1081707382268165922
def w396 : Nat := 18298368282336484608
def w397 : Nat := 17009229432915553292
def w398 : Nat := 17699146539686952960
def w399 : Nat := 11598176418062991360
def w400 : Nat := 17723072943505080560
def w401 : Nat := 18017224301510003210
def w402 : Nat := 3679440896418381824
def w403 : Nat := 17153346820048219660
def w404 : Nat := 6129117619301580800
def w405 : Nat := 6172746240701890560
def w406 : Nat := 17220901845266657020
def w407 : Nat := 12317531900702927360
def w408 : Nat := 6192542947564606720
def w409 : Nat := 12317620892425321200
def w410 : Nat := 240661105143644160
def w411 : Nat := 17318011828945940480
def w412 : Nat := 1103398745234476880
def w413 : Nat := 14747262005184875688
def w414 : Nat := 17341673319181189120
def w415 : Nat := 1104805776520974080
def w416 : Nat := 17341938275713741050
def w417 : Nat := 12677826399326744560
def w418 : Nat := 260567075974396
def w419 : Nat := 17076749067603463372
def w420 : Nat := 6848953640062574348
def w421 : Nat := 12966884707801473264
def w422 : Nat := 11601168120483389680
def w423 : Nat := 6269855107689676800
def w424 : Nat := 17076749273761893628
def w425 : Nat := 57421771435671756
def w426 : Nat := 69226282893046000
def w427 : Nat := 4919149413894739028
def w428 : Nat := 6866880077646008076
def w429 : Nat := 12943613544194175984
def w430 : Nat := 1082551661169606400
def w431 : Nat := 18182434676765162496
def w432 : Nat := 18081952508102574080
def w433 : Nat := 12295107361049214720
def w434 : Nat := 12295091899166945520
def w435 : Nat := 24488322979528704
def w436 : Nat := 12442598032676814076
def w437 : Nat := 935900982066085116
def w438 : Nat := 18162169560769035516
def w439 : Nat := 18302815806871874048
def w440 : Nat := 71495374245593258
def w441 : Nat := 18398610757464162048
def w442 : Nat := 12322128958819729152
def w443 : Nat := 12369980435016122282
def w444 : Nat := 16932033400116259498
def w445 : Nat := 12374672051132934826
def w446 : Nat := 12144144045153233578
def w447 : Nat := 12680641192044179450
def w448 : Nat := 382811809571145040
def w449 : Nat := 17298044697780879360
def w450 : Nat := 790956410001820330
def w451 : Nat := 12655396362114891760
def w452 : Nat := 12317532587897694880
def w453 : Nat := 14703352269585042684
def w454 : Nat := 791132675459689210
def w455 : Nat := 17341849971186114730
def w456 : Nat := 6510703859954526890
def w457 : Nat := 12655395331322740480
def w458 : Nat := 791132331862305450
def w459 : Nat := 18017400910565255850
def w460 : Nat := 18377688880838781610
def w461 : Nat := 17364378964444490410
def w462 : Nat := 12317609897309040880
def w463 : Nat := 17341860966302395050
def w464 : Nat := 5479768093558049804
def w465 : Nat := 1148682818829742320
def w466 : Nat := 17341938232764068080
def w467 : Nat := 12317532630847367850
def w468 : Nat := 5479838737180150860
def w469 : Nat := 12144141837540042920
def w470 : Nat := 6072070918770021460
def w471 : Nat := 16141147358858633216
def w472 : Nat := 63051356870541536
def w473 : Nat := 16203951463051821056
def w474 : Nat := 66991044472733696
def w475 : Nat := 17303093792615755808
def w476 : Nat := 2373433219341099248
def w477 : Nat := 2521734316937904128
def w478 : Nat := 18437172829282500352
def w479 : Nat := 17447774138291909154
def w480 : Nat := 2518113565017252594
def w481 : Nat := 17506092235042726434
def w482 : Nat := 2521771846362145314
def w483 : Nat := 6917247554274918400
def w484 : Nat := 18401706982208700160
def w485 : Nat := 11529495424217972480
def w486 : Nat := 6510615555426900570
def w487 : Nat := 11529391657808076960
def w488 : Nat := 18014398513676288000
def w489 : Nat := 70368744194048000
def w490 : Nat := 18376093858833694720
def w491 : Nat := 70644695842880250
def w492 : Nat := 3675556330426479362
def w493 : Nat := 5836383643454341120
def w494 : Nat := 5836471947981967440
def w495 : Nat := 18225219886847425772
def w496 : Nat := 17338858569413427200
def w497 : Nat := 17339139675023015850
def w498 : Nat := 2319389199166349360
def w499 : Nat := 6849787018337015040
def w500 : Nat := 17339122452204154880
def w501 : Nat := 18062513142518968320
def w502 : Nat := 17654374426193489920
def w503 : Nat := 11529478931543552000
def w504 : Nat := 45037027076342000
def w505 : Nat := 3679778446488187648
def w506 : Nat := 1082287778378878720
def w507 : Nat := 18350759642045021866
def w508 : Nat := 12321473641299487486
def w509 : Nat := 6144035793070718976
def w510 : Nat := 4923841768745926656
def w511 : Nat := 18413248186400964522
def w512 : Nat := 8574947150998295808
def w513 : Nat := 17307597254805221376
def w514 : Nat := 3526319539844284656
def w515 : Nat := 17524614461899665408
def w516 : Nat := 3743336746938728688
def w517 : Nat := 6072070850050544708
def w518 : Nat := 13450768479534365354
def w519 : Nat := 18216159773593488588
def w520 : Nat := 768426686599004160
def w521 : Nat := 230528005979701248
def w522 : Nat := 17365862574997893120
def w523 : Nat := 18445242875265067690
def w524 : Nat := 14766402595663432940
def w525 : Nat := 14761898927315537116
def w526 : Nat := 12302333050820930234
def w527 : Nat := 12252605739067637760
def w528 : Nat := 3675781721720291328
def w529 : Nat := 1152641060690657520
def w530 : Nat := 5788532897402388480
def w531 : Nat := 14973624116224786380
def w532 : Nat := 18420003585843593130
def w533 : Nat := 6845564893685372160
def w534 : Nat := 6126396328022201600
def w535 : Nat := 18062530365337829290
def w536 : Nat := 17316428875798958160
def w537 : Nat := 17721929451411927280
def w538 : Nat := 12288221703838402696
def w539 : Nat := 17348077699536568512
def w540 : Nat := 17316605484854210800
def w541 : Nat := 5832249823330324560
def w542 : Nat := 13902823983795978432
def w543 : Nat := 17348130682253144304
def w544 : Nat := 12295014632705272490
def w545 : Nat := 18062525211377072890
def w546 : Nat := 18216212756310064380
def w547 : Nat := 1083695196212432650
def w548 : Nat := 5787390436101386480
def w549 : Nat := 6147507294877799760
def w550 : Nat := 12658122850304700330
def w551 : Nat := 12659524727630441130
def w552 : Nat := 18446744069414584320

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
def s0_d_1 : List (List Nat) := [[w359,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w12,w1,w2],[w19,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 4485090715960753726
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32]
def s1_QM : List Nat := [1,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,1,3]]
def s1_d_1 : List (List Nat) := [[w2,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w56,w3],[w19,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 9114861777597660798
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1],[0,1],[0,1,0],[0],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 6 2 4 1365 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,4,8,1,5,3,2,11,6,7,14,17]]
def s2_d_2 : List (List Nat) := [[w181,w56,w3],[w1,w2,w212],[w360,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 3 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w181,w1,w2,w3],[w1,w2,w56,w3],[w19,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 3) (nx := s2_x_2) (decHints s2_P 4 [8448]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 3 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 12 [205163978892336]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w2,w106],[w361,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w2,w56,w3],[w59,w2,w3],[w12,w2,w3],[w51,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 2304189318492200954
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096]
def s5_QM : List Nat := [1,4,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [53216]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 2015391585683381240
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,3,[2,3,1],false),(14757395258967641292,3,[0,2,3],false),(1085102592571150095,3,[0,3,1],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,3,0],false),(18374966859414961920,3,[2,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(1,0,2)]),(4,[(0,0,2)]),(5,[]),(4,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,6,7,8,9,11,12],[0,1,2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,64,128,256,512,2048,4096]
def s7_QM : List Nat := [1,2,4,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 8 8 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[3,7,0,1,2,6,8,9,12,14,15,10,11,13,16,17],[18,19,20,23,26,27,28,4,5,21,22,24,25,29,30]]
def s7_d_3 : List (List Nat) := [[w1,w2,w107,w20],[w1,w2,w11,w260]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w1,w2,w3,w212,w0],[w1,w2,w158,w3,w0],[w1,w21,w3,w0],[w28,w1,w2,w3,w0],[w12,w1,w2,w0,w20],[w1,w2,w3,w107,w0],[w19,w1,w2,w0,w20],[w7,w19,w1,w2,w0],[w1,w48,w3,w0],[w1,w2,w3,w362,w0],[w1,w2,w3,w363,w0],[w18,w2,w3,w0],[w1,w2,w3,w123,w0],[w1,w2,w364,w3,w0],[w159,w2,w3,w0],[w1,w2,w11,w3,w49],[w365,w1,w2,w3,w0],[w1,w2,w3,w260,w0],[w37,w1,w2,w11,w3],[w7,w37,w1,w2,w3],[w46,w1,w2,w3,w0],[w61,w2,w3,w0],[w1,w15,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 28 [2507152594854487090,6493102384758194]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 23 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w59,w1,w2,w3,w0],[w12,w1,w2,w3,w0],[w19,w1,w2,w3,w0],[w29,w1,w2,w3,w0],[w26,w1,w2,w3,w0],[w1,w2,w3,w45,w0],[w52,w1,w2,w3,w0],[w1,w2,w3,w0,w49],[w37,w1,w2,w3,w0],[w1,w2,w11,w3,w0],[w1,w2,w3,w0,w20],[w7,w1,w2,w3,w0],[w46,w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 23) (nx := s7_x_4) (decHints s7_P 270 [2162134993741152257,4822506083984146,1163195478697947730,598319631958307,2383006405092354306,144678275501802059,3458799716004926001,3544633086333858593,1239052999204737329,18100550816928314673,3771961582394814496,4835794190709362883,192417907233468689,5455060483498389762,4990853772036637765,1351713208020523957,13088679068369632308,4994829614135460938,345412]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 13 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 13) (nx := s7_x_5) (decHints s7_P 24 [12756447800137811457,8893302267845417234]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 3385069721987198714
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(18374966859414961920,3,[0,1,2],false),(14757395258967641292,4,[0,2,3],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192]
def s8_QM : List Nat := [1,4,256,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[3,2,1,5,4,0,6]]
def s8_d_3 : List (List Nat) := [[w160,w366,w3,w0],[w1,w160,w11,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w1,w160,w3,w0],[w1,w2,w11,w3,w0],[w46,w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 9 [13473239636]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 11 [27623159812200928]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 9845019008500271264
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [32,128,2048,32768]
def s9_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 4539134736135503614
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s10_QM : List Nat := [1,256,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1504]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 3237011625050123500
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s11_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 7992322441884626666
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(14757395258967641292,5,[0,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[(0,0,2)]),(0,[]),(2,[]),(2,[(2,0,2)]),(1,[(0,0,1)]),(1,[(3,0,1)]),(1,[(0,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[2]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384]
def s12_QM : List Nat := [1,4,16,256,4096,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 9 9 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[4,1,3,9,0,10,6,7,12,8,2,13,17,16,5,22],[14,26,27,18,19,28,11]]
def s12_d_1 : List (List Nat) := [[w1,w367]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w261,w1,w160],[w1,w262,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 1 [3]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w51,w1,w368,w3],[w261,w1,w2,w0],[w369,w1,w2,w3],[w10,w1,w160,w2],[w1,w262,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [21300]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 5 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w51,w12,w1,w2,w0],[w124,w1,w2,w3,w0],[w125,w1,w2,w3,w0],[w161,w1,w2,w3,w0],[w51,w1,w2,w3,w162],[w51,w1,w138,w2,w3],[w10,w1,w2,w3,w0],[w10,w1,w2,w0],[w51,w1,w2,w11,w0],[w1,w2,w3,w57,w0],[w60,w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 5) (nx := s12_x_3) (decHints s12_P 21 [2630864297028527169,989989650]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 11 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w12,w1,w2,w3,w0],[w51,w1,w2,w3,w0],[w1,w2,w11,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 11) (nx := s12_x_4) (decHints s12_P 69 [1321771947070976,9238872333375397987,8070511790119854603,2427591625556473712,161569011901471147]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 3 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 3) (nx := s12_x_5) (decHints s12_P 16 [13393999009664741857,523]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 12460524401540771052
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s13_QM : List Nat := [1,2,16,256,512,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 16918030148870662856
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s14_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 2015641930737188776
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (5787213827046133840,4,[3,4,1],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3472328296227680304,5,[0,3,4],false) := mkSlice (w := 4) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (6148820867675914240,3,[2,3,1],false) := mkSlice (w := 16) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (6148914691236517205,5,[2,3,4,1],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SliceProp true s15_R s15_T (3689348814741910323,7,[3,2,0,4],false) := mkSlice (w := 0) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SliceProp true s15_R s15_T (18374686483949813760,3,[2,1,0],true) := mkSlice (w := 24) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_18 : SliceProp true s15_R s15_T (3689292520605548544,4,[2,3,0],false) := mkSlice (w := 16) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_19 : SliceProp true s15_R s15_T (71777214294589695,4,[0,2,4,1],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(5787213827046133840,4,[3,4,1],false),(12297641735351828480,4,[1,2,3],false),(3472328296227680304,5,[0,3,4],false),(4919131752989213764,4,[2,3,4],false),(13889313184910721216,4,[0,3,4],false),(2459565876494606882,4,[2,3,4],false),(1085086035472220160,3,[0,3,1],false),(17361641481138401520,6,[0,1,3,4],false),(14757170082422194176,3,[0,2,3],false),(6148820867675914240,3,[2,3,1],false),(18446462603027742720,7,[0,1,2,3],false),(14757395258967641292,6,[0,2,3,4],false),(18374966859414961920,4,[4,2,1,0],true),(12297829382473034410,5,[1,2,3,4],false),(6148914691236517205,5,[2,3,4,1],false),(3689348814741910323,7,[3,2,0,4],false),(18374686483949813760,3,[2,1,0],true),(1085102592571150095,4,[0,3,1,4],false),(3689292520605548544,4,[2,3,0],false),(71777214294589695,4,[0,2,4,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_19
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(2,0,1)]),(4,[]),(5,[(0,0,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(2,[(3,0,1),(1,3,2)]),(10,[(0,0,2),(1,4,1)]),(11,[(0,1,3),(0,2,3)]),(12,[]),(10,[]),(11,[]),(13,[]),(3,[(0,0,2)]),(14,[]),(15,[]),(2,[(0,1,2),(1,1,2)]),(16,[]),(5,[]),(17,[]),(2,[(3,0,2)]),(11,[(0,1,3),(1,4,0)]),(2,[(0,1,2)]),(18,[]),(10,[(0,0,2),(1,2,3)]),(10,[(3,2,3)]),(10,[(0,0,2),(3,4,3)]),(0,[(2,0,2)]),(2,[(0,0,1)]),(10,[(2,0,2),(2,2,3)]),(10,[(2,0,2),(1,2,3)]),(2,[(1,1,2)]),(7,[(2,2,3)]),(7,[(3,2,3),(1,4,0)]),(2,[(3,0,1)]),(3,[]),(7,[(0,2,3)]),(2,[(3,1,2),(3,3,0)]),(19,[]),(1,[(1,0,2)]),(2,[(1,0,1)]),(5,[(0,1,2)]),(10,[(2,0,3),(1,4,2)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(10,[(0,0,3),(1,4,1)]),(10,[(0,0,3),(1,4,2)]),(10,[(2,2,3),(1,4,1)]),(2,[(3,0,1),(3,3,2)]),(2,[(1,0,2)]),(7,[(3,2,3)]),(2,[(3,1,2)]),(2,[(2,1,2)]),(10,[(1,1,2),(0,4,3)]),(2,[(2,0,1),(3,3,2)]),(15,[(0,0,3),(0,4,2)]),(11,[(0,1,3)]),(11,[(0,2,3)]),(11,[(3,2,3)]),(15,[(0,0,2),(3,4,3)]),(2,[(0,0,2)]),(15,[(3,0,3),(0,2,3)]),(4,[(1,0,1)]),(2,[(2,0,1)]),(2,[(2,0,2)]),(15,[(3,0,3),(3,4,2)]),(10,[(0,0,2)]),(10,[(2,0,2)]),(15,[(0,0,3),(3,0,3)]),(2,[(3,1,2),(1,3,0)]),(10,[(2,0,2),(3,4,3)]),(15,[(0,0,2)]),(1,[(2,0,2)]),(10,[(0,0,3)]),(15,[(3,0,2),(3,4,3)]),(10,[(2,0,3)]),(15,[(3,0,2),(0,4,3)]),(2,[(2,0,1),(1,3,2)]),(15,[(0,2,3),(3,4,0)]),(0,[(0,0,2)]),(2,[(3,0,2),(1,3,1)]),(2,[(3,0,2),(3,3,1)]),(10,[(3,1,2)]),(10,[(2,2,3)]),(10,[(0,2,3)]),(10,[(1,2,3)]),(10,[(1,1,2),(0,4,0)]),(10,[(1,1,2)]),(10,[(1,1,3),(2,4,2)]),(10,[(2,2,3),(3,1,3)]),(10,[(3,1,3),(1,4,2)]),(15,[(0,0,3),(3,4,2)]),(15,[(3,0,3),(1,4,2)]),(15,[(0,2,3)]),(10,[(2,0,1)]),(15,[(0,0,3)]),(15,[(3,0,3)]),(10,[(2,0,1),(3,4,3)]),(15,[(3,0,2)]),(15,[(0,2,3),(1,4,0)]),(10,[(1,1,3)]),(10,[(3,1,3)]),(10,[(1,1,3),(0,4,0)]),(10,[(0,2,3),(1,1,3)]),(10,[(3,1,3),(0,2,3)]),(10,[(2,2,3),(3,4,0)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,7,8,9,10,11,12,13,14,15,19,20,21,22,23,24,25,27,28],[0,1,2,4,6,16,17,18,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,128,256,512,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,268435456]
def s15_QM : List Nat := [1,2,4,16,64,65536,131072,262144,67108864,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 110 110 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,18,16,7,2,1,15,22,23,14,39,19,13,42,21,4],[6,9,27,40,54,3,8,29,88,62,5,87,26,61,77,70],[17,55,35,45,79,89,60,71,30,91,20,24,28,38,105,99],[100,86,33,12,36,98,11,56,32,44,37,47,51,111,112,75],[219,223,90,104,189,209,221,248,110,114,115,222,233,239,67,69],[78,116,117,118,119,130,139,144,154,43,187,194,199,204,208,210],[49,237,247,261,266,328,460,550,120,126,134,149,152,158,161,169],[179,181,183,200,240,250,253,265,267,279,436,121,122,123,124,127],[131,132,34,146,155,160,173,180,182,185,191,192,193,196,207,211],[212,215,217,225,230,244,249,252,271,276,327,423,679,684,113,25],[125,133,136,140,148,150,151,153,163,175,176,184,190,195,201,202],[203,213,214,216,220,224,226,228,229,231,232,236,242,243,58,251],[258,262,269,74,281,302,334,347,439,457,463,561,573,585,806,129],[141,145,147,156,157,159,162,166,167,168,174,177,188,206,218,235],[238,245,246,256,263,59,264,268,270,272,273,274,63,64,72,295],[308,314,322,346,349,359,366,378,381,384,385,418,434,437,511,560],[687,690,691,1021,1025,102,128,31,137,138,142]]
def s15_d_3 : List (List Nat) := [[w139,w1,w21,w6],[w47,w21,w6,w14],[w43,w15,w30,w0],[w370,w1,w2,w14],[w371,w10,w0,w4],[w263,w1,w62,w0],[w66,w18,w62,w0],[w95,w18,w62,w0],[w70,w18,w62,w0],[w18,w2,w264,w6],[w40,w18,w62,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 11 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w1,w2,w106,w6,w14],[w1,w2,w213,w3,w14],[w1,w21,w5,w6,w34],[w1,w21,w5,w0,w96],[w115,w1,w21,w5,w0],[w28,w1,w21,w5,w6],[w139,w1,w21,w0,w4],[w12,w1,w21,w6,w14],[w1,w21,w5,w0,w108],[w21,w3,w25,w6,w0],[w1,w21,w3,w6,w14],[w21,w5,w25,w6,w0],[w47,w21,w0,w14,w4],[w47,w21,w5,w6,w0],[w1,w21,w5,w6,w14],[w17,w1,w21,w5,w6],[w53,w1,w5,w6,w34],[w53,w12,w1,w6,w14],[w53,w1,w5,w0,w108],[w28,w2,w3,w25,w6],[w40,w1,w2,w0,w31],[w12,w43,w2,w0,w31],[w86,w1,w2,w0,w27],[w139,w1,w2,w3,w6],[w47,w12,w2,w6,w14],[w139,w12,w1,w2,w6],[w1,w214,w2,w5,w6],[w1,w15,w182,w0,w4],[w22,w1,w15,w30,w0],[w1,w15,w30,w0,w27],[w7,w43,w2,w30,w0],[w7,w35,w2,w30,w0],[w24,w1,w75,w30,w0],[w1,w15,w182,w30,w0],[w372,w1,w2,w3,w0],[w35,w265,w3,w30,w0],[w266,w1,w15,w0,w4],[w126,w1,w15,w0,w4],[w19,w43,w15,w0,w4],[w19,w43,w2,w0,w27],[w126,w71,w2,w0,w4],[w126,w1,w72,w0,w4],[w126,w1,w2,w14,w4],[w19,w43,w72,w0,w4],[w19,w35,w2,w0,w27],[w267,w19,w1,w2,w14],[w17,w1,w2,w5,w183],[w268,w1,w75,w0,w4],[w19,w40,w2,w6,w0],[w127,w1,w2,w14,w4],[w1,w140,w2,w3,w141],[w32,w269,w3,w0,w4],[w48,w3,w25,w6,w0],[w1,w48,w3,w6,w14],[w1,w373,w3,w0,w4],[w374,w270,w3,w0,w4],[w163,w64,w2,w3,w0],[w128,w271,w3,w0,w4],[w128,w272,w3,w0,w4],[w184,w2,w5,w3,w0],[w375,w184,w3,w0,w4],[w184,w215,w2,w3,w0],[w273,w8,w2,w3,w0],[w8,w2,w274,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 11) (nx := s15_x_3) (decHints s15_P 13 [1018077407431687439,3959525346800368911]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w18,w2,w5,w0,w73],[w128,w32,w3,w0,w185],[w32,w10,w2,w0,w38],[w128,w32,w3,w0,w38],[w164,w32,w76,w0,w4],[w164,w32,w10,w0,w4],[w32,w10,w36,w0,w4],[w58,w2,w3,w116,w0],[w41,w2,w3,w116,w0],[w10,w1,w36,w97,w0],[w13,w1,w15,w97,w0],[w10,w186,w1,w62,w0],[w13,w10,w18,w62,w0],[w10,w18,w62,w3,w0],[w10,w1,w36,w0,w31],[w66,w18,w2,w0,w4],[w95,w18,w2,w0,w4],[w10,w1,w2,w6,w14],[w263,w1,w36,w0,w4],[w66,w18,w36,w0,w4],[w66,w1,w62,w36,w0],[w66,w1,w36,w6,w0],[w95,w18,w36,w0,w4],[w95,w1,w62,w36,w0],[w10,w18,w275,w0,w4],[w10,w18,w62,w0,w4],[w10,w18,w62,w0],[w91,w142,w10,w0,w4],[w91,w10,w1,w62,w0],[w66,w1,w2,w0,w276],[w70,w1,w2,w0,w31],[w70,w18,w165,w0,w4],[w70,w1,w62,w165,w0],[w1,w277,w2,w5,w0],[w278,w1,w2,w5,w0],[w58,w1,w15,w5,w0],[w18,w2,w87,w0,w4],[w1,w2,w87,w6,w20],[w1,w15,w87,w0,w4],[w279,w1,w80,w0,w4],[w42,w1,w80,w0,w31],[w187,w117,w1,w5,w0],[w280,w1,w2,w5,w0],[w41,w1,w15,w5,w0],[w24,w1,w2,w118,w0],[w24,w1,w2,w67,w0],[w143,w8,w1,w2,w0],[w188,w2,w5,w25,w0],[w98,w1,w15,w5,w0],[w98,w1,w54,w5,w0],[w98,w2,w5,w25,w0],[w166,w1,w15,w5,w0],[w8,w15,w5,w25,w0],[w24,w8,w82,w2,w0],[w167,w17,w8,w2,w3],[w99,w2,w5,w0,w100],[w99,w2,w3,w6,w100],[w18,w2,w5,w6,w100],[w18,w2,w5,w0,w281],[w282,w18,w2,w5,w0],[w18,w2,w264,w0,w4],[w109,w18,w2,w5,w6],[w99,w2,w5,w283,w0],[w18,w2,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 11) (nx := s15_x_3) (decHints s15_P 32 [7061380312720990452,2265862254398406415,5197015430280999414,62826398091002875,2449022778]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_2 : List (List Nat) := [[w376,w2,w5,w0,w4],[w17,w18,w2,w5,w6],[w18,w2,w5,w0,w284],[w189,w17,w1,w2,w5],[w377,w1,w2,w3,w0],[w7,w1,w54,w67,w0],[w35,w2,w3,w67,w0],[w285,w143,w1,w2,w0],[w40,w43,w2,w0,w31],[w17,w1,w15,w5,w6],[w129,w3,w25,w6,w0],[w1,w129,w3,w6,w14],[w168,w2,w3,w25,w6],[w286,w1,w2,w3,w6],[w144,w3,w25,w6,w0],[w145,w1,w2,w3,w6],[w145,w1,w2,w3,w31],[w1,w287,w3,w6,w14],[w1,w144,w3,w6,w14],[w378,w1,w2,w3,w6],[w70,w1,w2,w6,w14],[w1,w379,w2,w3,w6],[w1,w2,w380,w3,w6],[w17,w43,w2,w3,w6],[w17,w1,w75,w5,w6],[w58,w1,w75,w5,w0],[w381,w216,w3,w0,w4],[w382,w216,w3,w0,w4],[w66,w1,w165,w6,w0],[w40,w1,w169,w6,w0],[w40,w1,w2,w6,w217],[w28,w40,w1,w2,w6],[w218,w40,w2,w0,w4],[w181,w40,w110,w0,w4],[w40,w170,w2,w0,w4],[w40,w18,w169,w0,w4],[w40,w1,w62,w169,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_2 : LevelN true s15_T 4 s15_d_4_2 := levelStep_fast (nl := 11) (nx := s15_x_3) (decHints s15_P 5 [14499053876475]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := (s15_d_4_0 ++ (s15_d_4_1 ++ s15_d_4_2))
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append s15_l_4_0 (LevelN_append s15_l_4_1 s15_l_4_2))
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 165 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := [[w1,w2,w106,w0,w14,w4],[w1,w2,w106,w5,w6,w0],[w1,w2,w213,w5,w3,w0],[w1,w2,w3,w383,w0,w4],[w1,w2,w130,w3,w14,w4],[w1,w2,w5,w3,w0,w288],[w1,w2,w3,w384,w0,w4],[w171,w17,w1,w2,w3,w4],[w385,w1,w2,w3,w0,w4],[w44,w1,w2,w92,w3,w0],[w1,w2,w386,w3,w0,w4],[w22,w1,w2,w92,w3,w0],[w7,w1,w2,w92,w5,w0],[w47,w2,w92,w5,w3,w0],[w1,w2,w92,w3,w0,w14],[w1,w2,w92,w33,w3,w0],[w7,w219,w1,w2,w0,w4],[w1,w2,w3,w387,w0,w4],[w388,w1,w2,w3,w0,w4],[w389,w1,w2,w3,w0,w4],[w1,w2,w220,w5,w0,w4],[w1,w2,w390,w3,w0,w4],[w7,w221,w1,w2,w0,w4],[w1,w2,w391,w3,w0,w4],[w1,w2,w56,w3,w6,w14],[w1,w2,w392,w3,w0,w4],[w289,w1,w2,w5,w3,w0],[w1,w2,w393,w3,w0,w4],[w394,w1,w2,w3,w0,w4],[w395,w1,w2,w3,w0,w4],[w1,w2,w5,w3,w0,w290],[w1,w2,w3,w396,w0,w4],[w291,w1,w2,w3,w6,w0],[w292,w1,w2,w5,w3,w0],[w1,w2,w101,w23,w3,w0],[w1,w2,w101,w3,w0,w27],[w7,w1,w2,w101,w5,w0],[w17,w1,w2,w101,w3,w0],[w24,w1,w2,w101,w3,w0],[w59,w1,w2,w3,w6,w14],[w1,w21,w5,w0,w34,w4],[w1,w21,w3,w6,w34,w4],[w9,w1,w21,w3,w34,w4],[w1,w21,w3,w0,w96,w4],[w172,w1,w21,w3,w0,w4],[w28,w10,w1,w21,w0,w4],[w10,w1,w21,w0,w4],[w115,w1,w21,w3,w0,w4],[w102,w1,w21,w3,w0,w4],[w7,w28,w1,w21,w0,w4],[w28,w1,w21,w5,w0,w4],[w28,w1,w21,w3,w6,w4],[w9,w28,w1,w21,w3,w4],[w55,w1,w21,w5,w0],[w55,w1,w21,w3,w6,w0],[w12,w1,w21,w0,w14,w4],[w12,w1,w21,w5,w6,w0],[w1,w21,w3,w0,w108,w4],[w86,w1,w21,w3,w0,w4],[w8,w1,w21,w5,w0],[w8,w1,w21,w3,w6,w0],[w21,w3,w57,w0,w4],[w1,w397,w3,w0,w4],[w21,w3,w25,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 118 [1096861602700676367,14000392070556159794,1109205682681684213,11039179460638212045,3959525425309595235,8096213684983107435,2238126153804603639,938646544494628623,17879217158850998536,8655762305657802720,1130632668663136363,8481526336232624379,1536290951]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w1,w21,w3,w0,w14,w4],[w17,w1,w21,w3,w0,w4],[w1,w21,w5,w3,w6,w0],[w21,w5,w25,w0,w4],[w47,w21,w5,w0,w4],[w1,w21,w5,w0,w14,w4],[w17,w1,w21,w5,w0,w4],[w1,w21,w5,w6,w0],[w9,w1,w21,w3,w6,w0],[w53,w1,w5,w0,w34,w4],[w53,w1,w3,w6,w34,w4],[w9,w53,w1,w3,w34,w4],[w53,w1,w3,w0,w96,w4],[w172,w53,w1,w3,w0,w4],[w53,w28,w10,w1,w0,w4],[w53,w115,w1,w3,w0,w4],[w53,w102,w1,w3,w0,w4],[w7,w53,w28,w1,w0,w4],[w53,w28,w1,w3,w6,w4],[w9,w53,w28,w1,w3,w4],[w53,w55,w1,w3,w6,w0],[w53,w12,w1,w0,w14,w4],[w53,w12,w1,w5,w6,w0],[w53,w1,w3,w0,w108,w4],[w53,w86,w1,w3,w0,w4],[w10,w1,w2,w0,w34,w4],[w7,w28,w1,w2,w34,w4],[w55,w1,w2,w5,w0,w34],[w55,w1,w2,w3,w6,w34],[w55,w1,w2,w3,w0,w96],[w12,w1,w2,w5,w6,w34],[w12,w1,w2,w5,w0,w96],[w8,w1,w2,w5,w0,w34],[w8,w1,w2,w3,w6,w34],[w8,w1,w2,w3,w0,w96],[w1,w2,w5,w3,w6,w34],[w1,w2,w5,w3,w0,w96],[w1,w2,w5,w6,w34],[w115,w12,w1,w2,w5,w0],[w55,w102,w1,w2,w3,w0],[w28,w55,w1,w2,w3,w6],[w28,w12,w1,w2,w5,w6],[w102,w1,w2,w0,w20,w4],[w9,w28,w1,w2,w20,w4],[w10,w102,w1,w2,w0,w4],[w28,w10,w1,w36,w0,w4],[w173,w28,w10,w1,w0,w4],[w9,w28,w10,w1,w2,w4],[w10,w1,w36,w0,w4],[w115,w1,w2,w5,w3,w0],[w8,w102,w1,w2,w3,w0],[w7,w102,w1,w2,w0,w4],[w8,w28,w1,w2,w3,w6],[w7,w28,w1,w15,w0,w4],[w7,w28,w1,w54,w0,w4],[w28,w2,w3,w25,w0,w4],[w28,w1,w2,w5,w3,w6],[w55,w1,w2,w6,w0,w20],[w7,w55,w1,w2,w6,w0],[w17,w55,w1,w2,w3,w0],[w55,w1,w2,w6,w0,w88],[w24,w55,w1,w2,w6,w0],[w7,w293,w1,w2,w0,w4],[w7,w1,w2,w294,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 129 [4921641958893736696,6558631231494665327,582361512308901312,5094755289487058160,12848493698414374763,13073726467078676415,1184977730650728118,16355894602089385752,17343738955971904756,4268065484131151664,13597408629329671859,15253991821365458614,12356388331533955313,13015365320419914587,228125788659]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := [[w8,w12,w1,w2,w0,w27],[w24,w8,w12,w1,w2,w0],[w12,w1,w2,w6,w0,w31],[w86,w1,w2,w0,w20,w4],[w9,w12,w1,w2,w0,w31],[w12,w1,w2,w0,w31,w14],[w22,w12,w1,w2,w0,w31],[w10,w1,w15,w0,w4],[w7,w295,w1,w2,w0,w4],[w7,w295,w39,w2,w0,w4],[w22,w12,w1,w2,w6,w0],[w9,w12,w1,w2,w0,w27],[w7,w86,w1,w2,w0,w4],[w12,w2,w3,w25,w6,w0],[w139,w1,w2,w3,w0,w4],[w12,w1,w2,w3,w6,w14],[w1,w214,w2,w3,w0,w4],[w1,w2,w5,w3,w0,w108],[w12,w2,w5,w25,w6,w0],[w47,w12,w2,w0,w14,w4],[w47,w12,w2,w5,w6,w0],[w12,w1,w2,w5,w6,w14],[w139,w12,w1,w2,w0,w4],[w12,w1,w2,w6,w0,w14],[w12,w1,w2,w6,w14],[w1,w214,w2,w5,w0,w4],[w17,w12,w1,w2,w5,w6],[w12,w1,w2,w5,w0,w108],[w1,w2,w5,w0,w108],[w86,w1,w2,w3,w6,w0],[w22,w86,w1,w2,w0,w4],[w146,w86,w1,w2,w0,w4],[w40,w86,w1,w2,w0,w4],[w1,w2,w3,w222,w6,w0],[w10,w1,w2,w0,w119,w4],[w8,w1,w2,w5,w0,w119],[w8,w1,w2,w3,w0,w296],[w17,w1,w2,w5,w119,w4],[w8,w1,w2,w3,w103,w0],[w7,w1,w15,w107,w0,w4],[w7,w223,w1,w2,w0,w4],[w7,w8,w1,w2,w30,w0],[w7,w1,w15,w30,w0,w4],[w7,w1,w2,w182,w0,w4],[w22,w7,w1,w2,w30,w0],[w7,w1,w2,w30,w0,w27],[w7,w1,w2,w30,w6,w0],[w7,w9,w1,w2,w30,w0],[w24,w1,w2,w30,w6,w0],[w24,w1,w2,w30,w0],[w9,w35,w2,w3,w30,w0],[w35,w2,w3,w30,w0],[w9,w89,w2,w3,w30,w0],[w7,w1,w2,w30,w0,w16],[w1,w2,w3,w398,w30,w0],[w10,w1,w2,w30,w0],[w399,w1,w2,w3,w30,w0],[w7,w13,w1,w2,w30,w0],[w7,w1,w39,w2,w30,w0],[w120,w7,w1,w2,w30,w0],[w7,w1,w15,w30,w0],[w7,w1,w2,w30,w400,w0],[w7,w1,w2,w182,w30,w0],[w7,w1,w2,w103,w30,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 136 [5695398888213413245,6273139740576598789,17626967953631408595,5763594811618439014,18387918342157440240,9286248705298217780,2109082239995200951,8040532545169227999,14952510094030239479,7740468892374421515,12825917336695412160,16055187831060364751,2088811738829795831,13057259499503310131,13452333795761140442,9286401490466549828,6562944373839]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := [[w7,w1,w2,w30,w0,w190],[w7,w111,w1,w2,w30,w0],[w7,w191,w1,w2,w30,w0],[w24,w1,w2,w103,w30,w0],[w111,w1,w2,w3,w103,w0],[w1,w2,w3,w103,w0,w190],[w111,w35,w2,w3,w30,w0],[w111,w71,w2,w3,w30,w0],[w111,w1,w265,w3,w30,w0],[w111,w191,w1,w2,w3,w0],[w19,w8,w1,w2,w0,w27],[w8,w1,w2,w3,w0,w183],[w24,w19,w8,w1,w2,w0],[w7,w224,w1,w15,w0,w4],[w224,w1,w15,w0,w4],[w7,w266,w1,w2,w0,w4],[w22,w19,w1,w15,w0,w4],[w19,w1,w15,w0,w27,w4],[w7,w126,w1,w2,w0,w4],[w7,w19,w43,w2,w0,w4],[w22,w19,w1,w2,w0,w27],[w22,w126,w1,w2,w0,w4],[w22,w19,w43,w2,w0,w4],[w22,w19,w71,w2,w0,w4],[w22,w19,w1,w72,w0,w4],[w22,w19,w1,w2,w14,w4],[w22,w19,w1,w2,w6,w0],[w9,w19,w1,w2,w0,w27],[w7,w127,w1,w2,w0,w4],[w7,w19,w35,w2,w0,w4],[w1,w2,w5,w401,w0,w4],[w19,w1,w2,w5,w6,w14],[w19,w1,w2,w6,w0,w14],[w19,w1,w2,w6,w14],[w126,w1,w2,w5,w0,w4],[w19,w17,w1,w2,w5,w6],[w1,w2,w5,w0,w183],[w24,w268,w1,w2,w0,w4],[w24,w19,w1,w75,w0,w4],[w127,w1,w2,w3,w6,w0],[w19,w35,w2,w3,w6,w0],[w22,w127,w1,w2,w0,w4],[w127,w1,w2,w3,w103,w0],[w22,w19,w35,w2,w0,w4],[w9,w19,w40,w2,w0,w4],[w19,w40,w2,w0,w4],[w22,w19,w89,w2,w0,w4],[w37,w1,w2,w3,w0,w141],[w1,w140,w2,w3,w162,w4],[w83,w1,w2,w3,w0,w141],[w402,w1,w2,w3,w0,w141],[w1,w138,w2,w3,w147,w4],[w1,w2,w3,w6,w192],[w1,w193,w2,w68,w3,w0],[w51,w1,w2,w3,w6,w14],[w32,w2,w3,w0,w4],[w10,w1,w48,w0,w4],[w64,w48,w3,w0,w16,w4],[w32,w48,w3,w0,w16,w4],[w32,w48,w3,w0,w4],[w29,w269,w3,w0,w16,w4],[w8,w1,w48,w3,w6,w0],[w48,w3,w57,w0,w4],[w44,w1,w48,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 122 [3768114140544697759,16115563274061348803,6563358874540833056,10878338818479457524,8750346720482492111,18045919325879993333,3057667034737360822,8427184611343661935,14399056229783518495,1439345348254351839,17525932833388165279,17520114955540078489,15381800590273087913,13425130432914257807,15761035010382647120,1322757272562]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := [[w7,w1,w403,w3,w0,w4],[w22,w1,w48,w3,w0,w4],[w1,w48,w3,w0,w27,w4],[w7,w1,w48,w5,w0,w4],[w48,w5,w3,w25,w0,w4],[w48,w3,w25,w0,w4],[w1,w48,w3,w0,w14,w4],[w1,w48,w5,w3,w6,w0],[w24,w1,w48,w3,w0,w4],[w1,w48,w33,w3,w0,w4],[w148,w64,w3,w0,w16,w4],[w148,w32,w3,w0,w4],[w225,w1,w2,w3,w6,w0],[w125,w1,w2,w5,w6,w0],[w10,w1,w131,w2,w0,w4],[w270,w2,w3,w0,w4],[w32,w64,w2,w3,w0,w4],[w297,w1,w2,w3,w6,w0],[w64,w2,w5,w3,w0,w16],[w404,w1,w2,w3,w0,w4],[w64,w1,w2,w3,w0,w27],[w7,w64,w1,w2,w5,w0],[w64,w2,w5,w3,w25,w0],[w24,w64,w1,w2,w3,w0],[w32,w29,w132,w3,w0,w4],[w128,w32,w29,w3,w0,w4],[w164,w32,w3,w0,w16,w4],[w32,w132,w3,w0,w4],[w69,w32,w3,w0,w4],[w32,w2,w63,w3,w0,w4],[w128,w32,w3,w0,w4],[w164,w32,w3,w0,w4],[w271,w32,w2,w3,w0,w4],[w32,w272,w2,w3,w0,w4],[w405,w32,w2,w3,w0,w4],[w32,w215,w2,w3,w0,w4],[w32,w2,w5,w3,w0,w4],[w29,w132,w63,w3,w0,w4],[w163,w29,w2,w3,w0,w4],[w1,w131,w15,w3,w0,w4],[w1,w131,w406,w3,w0,w4],[w1,w298,w2,w3,w0,w4],[w1,w131,w2,w5,w0,w4],[w1,w407,w2,w3,w0,w4],[w1,w2,w3,w226,w6,w0],[w29,w2,w3,w25,w6,w0],[w408,w1,w2,w3,w0,w4],[w29,w1,w2,w3,w6,w14],[w29,w2,w5,w3,w0,w77],[w184,w2,w3,w0,w4],[w1,w409,w2,w3,w0,w4],[w41,w2,w5,w3,w0,w16],[w8,w2,w23,w3,w0,w16],[w8,w2,w174,w3,w0,w4],[w8,w2,w3,w78,w0,w16],[w46,w8,w2,w3,w6,w16],[w17,w8,w2,w3,w0,w16],[w163,w8,w2,w5,w3,w0],[w99,w2,w3,w0,w16,w4],[w18,w2,w5,w0,w16,w4],[w18,w2,w3,w0,w73,w4],[w1,w2,w5,w299,w0,w4],[w1,w2,w5,w45,w0,w73],[w1,w2,w3,w300,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelN true s15_T 5 s15_d_5_4 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 113 [8018361180503892342,13398445278369544052,12804762102048151280,6632443940423393146,8838089913572474677,11505140044937525159,13261812959933032957,1948759338041879216,16101564922926930847,821137255079828128,17677389110116828146,7236152099186437044,23918749878534047]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_5 : List (List Nat) := [[w410,w1,w2,w3,w0,w4],[w1,w2,w3,w50,w0,w73],[w1,w2,w3,w300,w50,w0],[w52,w1,w2,w5,w0,w73],[w1,w2,w68,w3,w0,w73],[w69,w1,w174,w3,w0,w4],[w69,w1,w23,w3,w0,w4],[w44,w69,w1,w3,w0,w4],[w17,w69,w1,w3,w0,w4],[w69,w1,w5,w3,w6,w0],[w69,w1,w33,w3,w0,w4],[w273,w1,w2,w3,w0,w4],[w44,w1,w2,w3,w0,w73],[w84,w1,w2,w11,w16,w4],[w1,w2,w411,w3,w0,w4],[w412,w1,w2,w63,w0,w4],[w1,w2,w63,w0,w31],[w1,w413,w3,w0,w4],[w1,w2,w414,w3,w0,w4],[w301,w1,w2,w3,w0,w4],[w1,w2,w3,w78,w0,w73],[w415,w1,w2,w3,w0,w4],[w302,w1,w2,w3,w6,w0],[w1,w2,w63,w5,w6,w0],[w1,w2,w274,w3,w0,w4],[w1,w2,w194,w3,w6,w0],[w1,w2,w33,w3,w0,w73],[w1,w2,w195,w3,w6,w0],[w32,w2,w3,w0,w185],[w303,w2,w3,w0,w38],[w13,w32,w2,w3,w0,w38],[w32,w2,w3,w0,w38],[w26,w13,w10,w2,w0,w38],[w1,w2,w23,w3,w0,w38],[w44,w1,w2,w3,w0,w38],[w17,w1,w2,w3,w0,w38],[w35,w2,w3,w0,w38],[w1,w2,w33,w3,w0,w38],[w10,w1,w2,w0,w38],[w215,w1,w2,w3,w0,w38],[w301,w1,w2,w3,w0,w38],[w1,w2,w149,w3,w0,w38],[w1,w2,w194,w3,w0,w38],[w10,w304,w1,w2,w0,w4],[w26,w32,w10,w2,w0,w4],[w26,w128,w32,w3,w0,w4],[w32,w2,w76,w0,w4],[w32,w10,w2,w3,w0,w4],[w32,w10,w2,w0,w4],[w164,w13,w32,w3,w0,w4],[w26,w13,w10,w36,w0,w4],[w26,w58,w2,w5,w3,w0],[w13,w2,w3,w116,w0,w4],[w26,w41,w2,w5,w3,w0],[w26,w8,w2,w23,w3,w0],[w8,w2,w5,w3,w116,w0],[w8,w2,w3,w116,w0],[w26,w17,w8,w2,w3,w0],[w1,w2,w3,w116,w6,w0],[w1,w2,w416,w3,w0,w4],[w10,w1,w36,w76,w0,w4],[w10,w1,w2,w97,w0],[w13,w1,w15,w76,w0,w4],[w7,w13,w1,w2,w97,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_5 : LevelN true s15_T 5 s15_d_5_5 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 117 [14559558928792510646,10451463009522561803,6550192130096214075,11578744680441993813,11889657683756760943,792193177583530380,5716184455424183799,14770768099840941948,13041667602662028351,16094753802945631920,7202885340320763424,16480710851195827209,35888404523995856,127]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_6 : List (List Nat) := [[w1,w2,w3,w97,w87,w0],[w66,w1,w2,w3,w97,w0],[w1,w2,w97,w87,w76,w0],[w66,w1,w2,w97,w76,w0],[w13,w10,w1,w2,w0,w31],[w13,w10,w1,w15,w0,w4],[w10,w186,w1,w36,w0,w4],[w13,w10,w18,w36,w0,w4],[w13,w10,w1,w62,w36,w0],[w10,w1,w2,w62,w3,w0],[w10,w18,w36,w3,w0,w4],[w142,w10,w36,w3,w0,w4],[w10,w1,w62,w36,w3,w0],[w10,w1,w36,w0,w20,w4],[w46,w10,w1,w36,w0,w4],[w66,w1,w2,w45,w0,w4],[w66,w1,w2,w0,w20,w4],[w66,w1,w2,w3,w6,w0],[w95,w1,w2,w45,w0,w4],[w95,w1,w2,w0,w20,w4],[w10,w18,w2,w0,w4],[w91,w10,w1,w2,w0,w4],[w10,w1,w2,w50,w0,w4],[w10,w1,w2,w50,w0],[w60,w10,w2,w0,w4],[w10,w1,w2,w6,w20,w4],[w9,w10,w1,w2,w20,w4],[w10,w1,w2,w0,w31,w4],[w10,w1,w2,w0,w31],[w10,w1,w417,w2,w0,w4],[w10,w1,w2,w78,w0,w4],[w47,w10,w2,w0,w4],[w10,w1,w2,w0,w14,w4],[w10,w1,w2,w5,w6,w0],[w66,w1,w2,w36,w0,w4],[w95,w1,w2,w36,w0,w4],[w10,w1,w2,w62,w0,w4],[w10,w1,w2,w62,w0],[w66,w1,w36,w0,w4],[w95,w1,w36,w0,w4],[w10,w18,w36,w0,w4],[w142,w10,w36,w0,w4],[w10,w1,w275,w36,w0,w4],[w91,w10,w1,w36,w0,w4],[w10,w1,w62,w36,w0,w4],[w10,w1,w62,w36,w0],[w418,w10,w1,w36,w0],[w10,w1,w36,w6,w0,w4],[w9,w10,w1,w36,w0,w4],[w173,w10,w1,w6,w0,w4],[w9,w173,w10,w1,w0,w4],[w10,w1,w227,w0,w4],[w10,w1,w419,w0,w4],[w66,w10,w1,w2,w6,w0],[w420,w10,w1,w2,w0,w4],[w10,w1,w2,w0,w81,w4],[w121,w10,w2,w0,w4],[w10,w1,w2,w68,w0,w4],[w10,w1,w421,w2,w0,w4],[w228,w10,w2,w0,w4],[w10,w1,w2,w0,w147,w4],[w10,w1,w2,w0,w276,w4],[w10,w422,w1,w2,w0,w4],[w70,w1,w2,w0,w20,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_6 : LevelN true s15_T 5 s15_d_5_6 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 195 [4851859704407962963,12325779660518959991,13814416983595133771,12389965213449801658,6195705075893121019,1115402972261194549,15760535439534987257,12696005826347010,17867169760245927816,13094242268173040528,9840289000347844538,18112071363087532127,6883883263831945263,1582863217529389298,3435027621379273311,69659248525280241,13898015726955573263,13897830237191747574,16915449488856519413,9199547113114665968,2878058228131882420,17473954392288440807,9185856337101895511,5385989]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_7 : List (List Nat) := [[w70,w1,w165,w0,w4],[w1,w277,w2,w3,w0,w4],[w58,w1,w2,w5,w0,w20],[w58,w1,w2,w3,w0,w31],[w278,w1,w2,w3,w0,w4],[w58,w1,w15,w3,w0,w4],[w7,w58,w1,w2,w5,w0],[w47,w58,w2,w5,w3,w0],[w18,w65,w2,w3,w0,w4],[w305,w1,w2,w3,w0,w4],[w1,w65,w2,w3,w50,w0],[w1,w65,w2,w3,w0,w81],[w121,w65,w2,w3,w0,w4],[w1,w65,w2,w68,w3,w0],[w60,w65,w2,w3,w0,w4],[w1,w65,w2,w3,w0,w31],[w1,w65,w15,w3,w0,w4],[w1,w65,w2,w3,w0,w27],[w82,w65,w2,w3,w0,w4],[w423,w1,w2,w3,w0,w4],[w186,w1,w2,w5,w0,w4],[w13,w18,w2,w5,w0,w4],[w1,w2,w87,w45,w0,w4],[w305,w1,w2,w3,w50,w0],[w52,w1,w2,w87,w0,w4],[w44,w13,w1,w2,w20,w4],[w1,w2,w87,w0,w20,w4],[w13,w1,w2,w5,w6,w20],[w13,w1,w2,w33,w20,w4],[w1,w298,w2,w3,w0,w31],[w13,w1,w15,w5,w0,w4],[w79,w13,w1,w15,w0,w4],[w7,w1,w2,w87,w0,w4],[w7,w47,w13,w2,w0,w4],[w1,w2,w3,w87,w6,w0],[w13,w1,w2,w3,w6,w14],[w150,w1,w424,w0,w4],[w306,w150,w1,w2,w0,w4],[w306,w150,w1,w0,w4],[w425,w150,w1,w2,w0,w4],[w1,w229,w15,w3,w0,w4],[w1,w229,w54,w3,w0,w4],[w8,w1,w2,w151,w0,w27],[w307,w8,w1,w2,w5,w0],[w24,w8,w1,w2,w151,w0],[w426,w8,w1,w2,w3,w0],[w8,w1,w80,w5,w3,w0],[w8,w1,w80,w5,w0],[w8,w1,w80,w3,w6,w0],[w8,w1,w2,w5,w0,w152],[w8,w42,w1,w2,w0,w31],[w8,w42,w1,w2,w0,w27],[w24,w8,w42,w1,w2,w0],[w42,w1,w2,w308,w3,w0],[w1,w80,w3,w0,w152,w4],[w175,w1,w80,w3,w0,w4],[w427,w42,w80,w3,w0,w4],[w42,w1,w308,w80,w3,w0],[w42,w1,w80,w0,w20,w4],[w42,w1,w80,w3,w6,w0],[w196,w1,w3,w0,w152,w4],[w196,w175,w1,w3,w0,w4],[w196,w42,w1,w3,w6,w0],[w42,w1,w2,w3,w0,w96]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_7 : LevelN true s15_T 5 s15_d_5_7 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 125 [6569335530972362871,2518415935329083574,4183618628434014963,5191349331456921844,10445025399861880331,4928415410345044987,17603193555789411075,3482958561668036693,13306887097691096560,13453864772914821813,11945437922362088330,18107649649931938635,750970204084530027,524527966109518691]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_8 : List (List Nat) := [[w428,w1,w2,w3,w0,w4],[w42,w1,w2,w3,w0,w81],[w1,w429,w2,w3,w0,w4],[w279,w42,w1,w2,w0,w4],[w42,w1,w2,w6,w0,w20],[w42,w1,w2,w0,w31],[w7,w42,w1,w2,w6,w0],[w42,w1,w2,w6,w0,w88],[w24,w42,w1,w2,w6,w0],[w430,w8,w1,w2,w3,w0],[w1,w2,w149,w45,w0,w4],[w1,w2,w3,w431,w0,w4],[w1,w2,w3,w50,w0,w74],[w46,w1,w2,w3,w6,w74],[w1,w2,w149,w3,w6,w0],[w8,w1,w133,w5,w3,w0],[w8,w1,w133,w3,w6,w0],[w117,w8,w1,w2,w5,w0],[w117,w1,w133,w3,w0,w4],[w41,w1,w133,w5,w3,w0],[w187,w117,w1,w3,w0,w4],[w187,w41,w1,w5,w3,w0],[w41,w1,w2,w5,w309,w0],[w41,w1,w2,w3,w432,w0],[w117,w41,w1,w2,w5,w0],[w280,w1,w2,w3,w0,w4],[w41,w1,w2,w5,w45,w0],[w41,w1,w2,w3,w50,w0],[w52,w41,w1,w2,w5,w0],[w41,w1,w2,w5,w0,w20],[w41,w1,w2,w3,w0,w31],[w41,w1,w15,w3,w0,w4],[w7,w41,w1,w2,w5,w0],[w41,w2,w5,w3,w25,w0],[w47,w41,w2,w5,w3,w0],[w230,w1,w2,w5,w0],[w230,w1,w2,w3,w6,w0],[w8,w18,w2,w5,w0],[w8,w18,w2,w3,w6,w0],[w91,w8,w1,w2,w5,w0],[w8,w1,w2,w3,w112,w0],[w8,w1,w2,w3,w0,w310],[w176,w8,w1,w2,w3,w0],[w189,w8,w1,w2,w3,w0],[w311,w1,w2,w5,w3,w0],[w8,w1,w2,w231,w3,w0],[w232,w8,w1,w2,w3,w0],[w312,w8,w1,w2,w3,w0],[w233,w1,w2,w5,w3,w0],[w233,w1,w2,w3,w6,w0],[w8,w121,w2,w3,w6,w0],[w8,w1,w104,w2,w5,w0],[w7,w1,w2,w118,w0,w4],[w1,w2,w23,w3,w118,w0],[w1,w2,w118,w0,w20,w4],[w1,w2,w5,w3,w118,w0],[w1,w2,w3,w118,w6,w0],[w197,w1,w2,w23,w3,w0],[w8,w2,w23,w3,w57,w0],[w7,w60,w8,w2,w0,w4],[w60,w8,w2,w23,w3,w0],[w60,w8,w2,w3,w6,w0],[w7,w8,w1,w2,w23,w0],[w24,w8,w1,w2,w11,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_8 : LevelN true s15_T 5 s15_d_5_8 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 126 [15528186507875628555,7749756365118706128,17616786469061588665,4769557491525672805,17616823835244754355,17598738808482524039,6878672749301807922,3678995617853175283,484801121063336704,12684036176935076971,13865240842405427975,12611702459552829765,4247058648183533651]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_9 : List (List Nat) := [[w17,w8,w1,w2,w11,w3],[w1,w2,w23,w3,w67,w0],[w8,w2,w23,w3,w234,w0],[w177,w8,w2,w23,w3,w0],[w24,w8,w1,w2,w23,w0],[w17,w8,w1,w2,w23,w3],[w8,w1,w2,w23,w0,w20],[w84,w8,w1,w2,w0,w4],[w188,w1,w2,w5,w0],[w188,w1,w2,w3,w6,w0],[w8,w2,w5,w25,w0,w20],[w17,w8,w1,w2,w0,w20],[w98,w1,w15,w3,w0,w4],[w98,w1,w54,w3,w0,w4],[w7,w98,w1,w2,w5,w0],[w98,w1,w2,w5,w3,w0],[w98,w1,w2,w5,w0],[w166,w1,w15,w3,w0,w4],[w7,w166,w1,w2,w5,w0],[w8,w1,w15,w3,w0,w27],[w7,w8,w1,w15,w5,w0],[w8,w1,w15,w5,w3,w0],[w8,w1,w15,w5,w0],[w8,w1,w15,w3,w6,w0],[w8,w1,w54,w3,w0,w27],[w7,w8,w1,w54,w5,w0],[w7,w235,w1,w2,w0,w4],[w7,w8,w82,w2,w0,w4],[w7,w8,w1,w2,w78,w0],[w7,w17,w8,w1,w2,w3],[w7,w8,w2,w5,w25,w0],[w7,w47,w8,w2,w5,w0],[w7,w8,w1,w2,w5,w14],[w7,w17,w8,w1,w2,w5],[w7,w17,w8,w1,w2,w0],[w235,w1,w2,w3,w6,w0],[w8,w82,w2,w3,w6,w0],[w8,w2,w3,w78,w313,w0],[w24,w46,w8,w1,w2,w0],[w8,w2,w23,w3,w25,w0],[w17,w8,w2,w3,w25,w0],[w167,w8,w2,w5,w3,w0],[w8,w2,w5,w3,w0,w198],[w8,w1,w2,w23,w3,w14],[w433,w1,w2,w5,w3,w0],[w8,w1,w72,w5,w3,w0],[w17,w8,w314,w2,w3,w0],[w17,w8,w315,w2,w3,w0],[w8,w1,w144,w3,w6,w0],[w8,w2,w23,w3,w0,w77],[w105,w8,w2,w23,w3,w0],[w316,w1,w2,w3,w6,w0],[w8,w317,w2,w3,w6,w0],[w1,w2,w3,w67,w6,w0],[w177,w8,w2,w3,w6,w0],[w8,w1,w2,w23,w0,w88],[w434,w1,w2,w3,w6,w0],[w8,w1,w75,w3,w6,w0],[w24,w8,w1,w75,w3,w0],[w24,w8,w1,w236,w3,w0],[w199,w1,w2,w3,w6,w0],[w8,w237,w2,w3,w6,w0],[w318,w1,w2,w3,w0,w4],[w9,w109,w1,w2,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_9 : LevelN true s15_T 5 s15_d_5_9 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 95 [7740447457457272079,796920531244486451,17678333888387023353,6875736558108634023,12989525884175252024,14366378307338226619,1119772583499658693,7735917144256787910,10949342367609486428,6613519319338049759,5832180668789568656,6657]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_10 : List (List Nat) := [[w99,w1,w2,w3,w6,w0],[w18,w2,w5,w25,w0,w4],[w85,w18,w2,w5,w0,w4],[w18,w1,w2,w5,w6,w0],[w319,w1,w2,w3,w0,w4],[w109,w2,w3,w0,w100,w4],[w99,w2,w3,w0,w100,w4],[w18,w2,w5,w0,w100,w4],[w18,w2,w3,w6,w100,w4],[w9,w18,w2,w3,w100,w4],[w18,w2,w3,w0,w281,w4],[w435,w18,w2,w3,w0,w4],[w109,w10,w18,w2,w0,w4],[w282,w18,w2,w3,w0,w4],[w18,w318,w2,w3,w0,w4],[w109,w18,w2,w5,w0,w4],[w109,w18,w2,w3,w6,w4],[w9,w109,w18,w2,w3,w4],[w99,w18,w2,w5,w0],[w99,w18,w2,w3,w6,w0],[w18,w2,w5,w283,w0,w4],[w18,w2,w23,w5,w0,w4],[w18,w2,w5,w0,w14,w4],[w22,w18,w2,w5,w0,w4],[w17,w18,w2,w5,w0,w4],[w18,w2,w5,w6,w0],[w18,w2,w3,w0,w284,w4],[w9,w18,w2,w3,w6,w0],[w18,w319,w2,w3,w0,w4],[w9,w178,w2,w3,w6,w0],[w1,w436,w2,w5,w0,w4],[w437,w1,w2,w5,w0,w4],[w1,w2,w5,w45,w6,w14],[w43,w2,w5,w45,w0,w4],[w1,w2,w5,w438,w0,w4],[w91,w17,w1,w2,w5,w4],[w17,w1,w2,w5,w45,w6],[w189,w1,w2,w5,w0],[w1,w2,w3,w112,w320,w0],[w1,w2,w3,w50,w439,w0],[w440,w1,w2,w3,w50,w0],[w1,w2,w3,w50,w0,w441],[w1,w442,w2,w3,w50,w0],[w200,w1,w2,w3,w112,w0],[w176,w200,w1,w2,w3,w0],[w179,w1,w2,w3,w112,w0],[w1,w2,w3,w112,w0,w238],[w179,w176,w1,w2,w3,w0],[w443,w2,w3,w50,w0],[w1,w2,w3,w201,w6,w0],[w1,w2,w3,w112,w201,w0],[w52,w1,w2,w5,w6,w14],[w17,w52,w1,w2,w5,w6],[w321,w1,w2,w3,w6,w0],[w44,w1,w2,w3,w0,w81],[w1,w2,w33,w3,w0,w81],[w1,w239,w2,w3,w6,w0],[w1,w104,w2,w5,w6,w0],[w2,w68,w444,w3,w0,w4],[w322,w1,w2,w3,w6,w0],[w1,w2,w68,w3,w0,w27],[w7,w1,w2,w68,w5,w0],[w24,w1,w2,w68,w3,w0],[w1,w2,w3,w240,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_10 : LevelN true s15_T 5 s15_d_5_10 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 186 [14101821363747617665,6906259815783186353,13799002864962820089,3778378680372270582,4111582027788470967,10446909535284375775,7731257014538907935,482200940195366576,6851594411322640624,2031214751279695609,6554623545329366171,2449068363491263664,5403896318064008333,7130105108726301124,8387554041981743647,7129701009291785059,2291653538385080123,2057356934266162674,12291183140803644987,6131916490853205691,809270472675638169,459569995]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_11 : List (List Nat) := [[w37,w1,w2,w3,w6,w14],[w227,w3,w57,w0,w4],[w323,w2,w3,w57,w0,w4],[w323,w2,w3,w0,w4],[w1,w15,w3,w57,w0,w4],[w44,w1,w2,w3,w324,w0],[w84,w1,w2,w57,w0,w4],[w7,w1,w2,w67,w0,w4],[w44,w1,w2,w3,w67,w0],[w7,w1,w2,w11,w67,w0],[w7,w1,w2,w67,w0],[w197,w1,w2,w3,w67,w0],[w7,w60,w39,w2,w0,w4],[w7,w60,w1,w54,w0,w4],[w24,w60,w1,w2,w0,w4],[w9,w1,w2,w3,w67,w0],[w1,w2,w3,w103,w67,w0],[w93,w1,w2,w3,w67,w0],[w60,w35,w2,w3,w0,w4],[w44,w1,w2,w3,w241,w0],[w1,w39,w15,w11,w0,w4],[w1,w39,w15,w3,w0,w4],[w24,w177,w1,w2,w0,w4],[w143,w1,w2,w0,w4],[w84,w44,w1,w2,w0,w4],[w44,w445,w2,w3,w0,w4],[w44,w446,w2,w3,w0,w4],[w84,w1,w447,w2,w0,w4],[w448,w84,w1,w2,w0,w4],[w285,w84,w1,w2,w0,w4],[w84,w1,w2,w449,w0,w4],[w450,w1,w2,w3,w0,w4],[w1,w2,w11,w3,w6,w14],[w325,w1,w2,w3,w14,w4],[w326,w1,w2,w3,w6,w0],[w134,w2,w5,w25,w0,w4],[w134,w1,w2,w5,w6,w0],[w1,w451,w2,w5,w0,w4],[w143,w1,w2,w5,w0,w4],[w17,w1,w2,w5,w6,w20],[w40,w1,w2,w0,w20,w4],[w1,w452,w2,w3,w0,w4],[w1,w35,w2,w3,w0,w31],[w325,w1,w2,w33,w0,w4],[w1,w2,w33,w0,w31],[w242,w42,w1,w2,w0,w31],[w243,w1,w2,w3,w0,w31],[w1,w43,w2,w3,w0,w31],[w43,w2,w3,w0,w31],[w1,w54,w3,w0,w202],[w327,w39,w2,w3,w0,w4],[w327,w2,w3,w0,w4],[w1,w328,w3,w0,w4],[w329,w39,w15,w3,w0,w4],[w142,w39,w15,w3,w0,w4],[w10,w1,w39,w15,w0,w4],[w1,w244,w15,w3,w0,w4],[w46,w1,w39,w15,w0,w4],[w1,w39,w15,w5,w0,w4],[w79,w1,w39,w15,w0,w4],[w1,w39,w72,w3,w0,w4],[w1,w244,w2,w3,w0,w27],[w84,w1,w39,w2,w0,w4],[w7,w82,w39,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_11 : LevelN true s15_T 5 s15_d_5_11 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 83 [6557286114628688651,5832225698499170219,5382004577603136095,10563179404210426104,2259567924464142065,3459786999696708186,15541704748147470803,12360317652121978207,9825547643050810126,701195]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_12 : List (List Nat) := [[w7,w304,w1,w2,w0,w4],[w7,w47,w39,w2,w0,w4],[w1,w328,w15,w3,w0,w4],[w135,w1,w54,w3,w0,w4],[w61,w1,w54,w5,w0,w4],[w61,w43,w2,w3,w0,w4],[w135,w1,w2,w3,w0,w27],[w61,w1,w2,w5,w0,w27],[w7,w135,w1,w2,w5,w0],[w135,w1,w2,w3,w6,w0],[w61,w2,w5,w25,w0,w4],[w61,w1,w2,w5,w6,w0],[w61,w35,w2,w3,w0,w4],[w43,w2,w15,w3,w0,w4],[w1,w2,w122,w3,w0,w27],[w1,w2,w15,w5,w0,w27],[w7,w1,w2,w122,w5,w0],[w1,w43,w15,w3,w0,w4],[w43,w15,w3,w0,w4],[w1,w453,w15,w3,w0,w4],[w1,w122,w15,w3,w0,w27],[w1,w15,w5,w0,w27],[w7,w1,w122,w15,w5,w0],[w84,w1,w15,w0,w4],[w1,w15,w3,w25,w0,w4],[w17,w1,w15,w3,w0,w4],[w1,w15,w5,w3,w6,w0],[w1,w15,w5,w25,w0,w4],[w17,w1,w15,w5,w0,w4],[w1,w15,w5,w6,w0],[w1,w35,w15,w3,w0,w4],[w71,w54,w3,w0,w4],[w7,w47,w1,w54,w0,w4],[w1,w43,w2,w3,w0,w27],[w43,w2,w3,w0,w27],[w1,w2,w3,w27,w14],[w71,w43,w2,w3,w0,w4],[w1,w43,w72,w3,w0,w4],[w43,w2,w72,w3,w0,w4],[w43,w72,w3,w0,w4],[w43,w2,w3,w6,w0],[w71,w1,w245,w3,w0,w4],[w71,w245,w3,w0,w4],[w22,w203,w1,w2,w0,w4],[w1,w2,w3,w25,w0,w27],[w1,w35,w2,w3,w0,w27],[w7,w199,w1,w2,w0,w4],[w1,w2,w3,w330,w0,w4],[w17,w143,w1,w2,w3,w4],[w1,w2,w5,w330,w0,w4],[w7,w47,w1,w2,w14,w4],[w7,w454,w1,w2,w0,w4],[w7,w17,w1,w2,w5,w6],[w17,w143,w1,w2,w5,w4],[w24,w82,w1,w2,w0,w4],[w82,w35,w2,w3,w0,w4],[w1,w2,w3,w78,w0,w77],[w1,w2,w455,w3,w0,w4],[w46,w40,w1,w2,w0,w4],[w129,w3,w25,w0,w4],[w1,w129,w3,w0,w14,w4],[w17,w1,w129,w3,w0,w4],[w1,w129,w5,w3,w6,w0],[w1,w2,w5,w3,w6,w246]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_12 : LevelN true s15_T 5 s15_d_5_12 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 122 [14318544895281245099,4903042871792449205,10878596011974673588,9652821548043305400,13023078318415841348,4952754474281632691,17560067802029043643,4577913368949275506,14337352466679235920,15129876284374282120,1005348554504915336,6611548710028395326,7799870005447519]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_13 : List (List Nat) := [[w168,w2,w3,w25,w0,w4],[w168,w1,w2,w5,w3,w6],[w456,w2,w3,w0,w4],[w113,w2,w3,w25,w6,w0],[w286,w1,w2,w3,w0,w4],[w113,w1,w2,w3,w6,w14],[w1,w457,w2,w3,w0,w4],[w458,w1,w2,w3,w0,w4],[w1,w2,w3,w247,w14,w4],[w1,w2,w3,w25,w6,w14],[w1,w72,w3,w25,w0,w4],[w1,w2,w3,w459,w0,w4],[w167,w17,w1,w2,w3,w4],[w17,w1,w2,w3,w25,w6],[w114,w2,w3,w25,w6,w0],[w17,w1,w2,w3,w198,w4],[w1,w2,w3,w248,w14,w4],[w47,w204,w2,w3,w0,w4],[w47,w1,w2,w3,w6,w14],[w1,w2,w5,w3,w0,w460],[w1,w2,w5,w3,w6,w192],[w1,w204,w2,w5,w3,w6],[w85,w1,w2,w3,w6,w14],[w17,w85,w1,w2,w3,w6],[w1,w2,w3,w331,w14,w4],[w1,w2,w3,w90,w6,w14],[w43,w2,w3,w90,w0,w4],[w332,w17,w1,w2,w3,w4],[w1,w2,w5,w3,w6,w333],[w1,w2,w334,w5,w3,w6],[w136,w1,w2,w3,w6,w14],[w145,w1,w2,w3,w0,w4],[w1,w2,w23,w3,w6,w14],[w145,w1,w2,w3,w14,w4],[w145,w1,w2,w3,w4],[w1,w2,w23,w3,w31,w14],[w17,w1,w2,w3,w6,w14],[w1,w287,w3,w0,w14,w4],[w335,w1,w2,w3,w6,w14],[w243,w1,w2,w3,w6,w14],[w336,w1,w2,w3,w6,w14],[w114,w1,w2,w3,w6,w14],[w58,w1,w2,w3,w6,w14],[w153,w1,w2,w3,w6,w14],[w267,w1,w2,w3,w14],[w17,w43,w2,w3,w0,w4],[w43,w2,w5,w3,w6,w0],[w17,w71,w2,w3,w0,w4],[w71,w2,w5,w3,w6,w0],[w17,w1,w72,w3,w0,w4],[w1,w72,w5,w3,w6,w0],[w22,w17,w1,w2,w3,w6],[w17,w145,w1,w2,w3,w4],[w17,w1,w2,w3,w6,w31],[w17,w1,w2,w5,w6,w88],[w24,w17,w1,w2,w5,w6],[w17,w199,w1,w2,w3,w0],[w1,w144,w5,w3,w6,w0],[w337,w1,w2,w5,w6,w0],[w249,w1,w5,w3,w6,w0],[w1,w2,w250,w5,w6,w0],[w1,w2,w3,w461,w6,w0],[w105,w58,w2,w5,w3,w0],[w70,w1,w2,w5,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_13 : LevelN true s15_T 5 s15_d_5_13 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 92 [10350393512732768831,9750076746500978164,8430668530437572593,10312428759462916092,12966348013181063108,17563740441370557247,2160880093611753229,17694638607114946735,12805112201809440797,9435518098944136437,9813259963764054792,891549154150691251,17931396632582338735,364322]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_14 : List (List Nat) := [[w58,w1,w2,w5,w0,w88],[w24,w58,w1,w2,w5,w0],[w1,w338,w2,w5,w6,w0],[w339,w1,w2,w5,w6,w0],[w1,w75,w5,w3,w6,w0],[w205,w1,w2,w5,w6,w0],[w1,w75,w5,w6,w0],[w24,w1,w144,w3,w0,w4],[w216,w2,w3,w0,w4],[w1,w462,w2,w3,w0,w4],[w249,w1,w23,w3,w0,w4],[w1,w2,w463,w3,w0,w4],[w70,w1,w2,w0,w88,w4],[w70,w1,w165,w6,w0,w4],[w464,w70,w1,w6,w0,w4],[w66,w70,w1,w2,w6,w0],[w70,w1,w2,w0,w154,w4],[w58,w1,w75,w3,w0,w4],[w465,w1,w2,w0,w4],[w24,w237,w1,w2,w0,w4],[w1,w340,w75,w3,w0,w4],[w205,w1,w236,w3,w0,w4],[w24,w135,w1,w2,w3,w0],[w24,w1,w2,w122,w3,w0],[w24,w1,w122,w75,w3,w0],[w9,w40,w1,w2,w6,w0],[w9,w341,w1,w2,w6,w0],[w40,w1,w2,w3,w6,w0],[w40,w1,w2,w6,w0],[w342,w2,w3,w0,w4],[w1,w2,w466,w3,w0,w4],[w218,w35,w2,w3,w0,w4],[w40,w1,w2,w110,w0,w4],[w170,w35,w2,w3,w0,w4],[w206,w40,w1,w2,w0,w4],[w71,w35,w2,w3,w0,w4],[w1,w35,w72,w3,w0,w4],[w251,w35,w2,w3,w0,w4],[w40,w1,w2,w155,w0,w4],[w1,w467,w2,w3,w0,w4],[w146,w40,w1,w2,w0,w4],[w203,w35,w2,w3,w0,w4],[w9,w40,w1,w169,w0,w4],[w9,w468,w40,w1,w0,w4],[w9,w40,w1,w2,w217,w4],[w9,w28,w40,w1,w2,w4],[w9,w181,w40,w2,w0,w4],[w40,w1,w169,w0,w4],[w40,w1,w2,w0,w217,w4],[w28,w40,w1,w2,w0,w4],[w1,w343,w33,w3,w0,w4],[w89,w342,w2,w3,w0,w4],[w43,w2,w110,w3,w0,w4],[w344,w2,w33,w3,w0,w4],[w170,w2,w33,w3,w0,w4],[w1,w2,w345,w0,w4],[w22,w251,w1,w2,w0,w4],[w1,w2,w33,w345,w0,w4],[w1,w2,w33,w3,w67,w0],[w469,w2,w33,w3,w0,w4],[w470,w2,w33,w3,w0,w4],[w1,w2,w33,w3,w241,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_14 : LevelN true s15_T 5 s15_d_5_14 := levelStep_fast (nl := 165) (nx := s15_x_4) (decHints s15_P 100 [5420992054245956339,12948352158117088059,12319240244312650932,10588577491453213615,11166758370622251765,4562778759071423304,6164435016635700210,2371975176131697397,17509189733472325295,18207869457039777697,17706033359068422008,14624803444763654138,126835231]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := (((s15_d_5_0 ++ (s15_d_5_1 ++ s15_d_5_2)) ++ ((s15_d_5_3 ++ s15_d_5_4) ++ (s15_d_5_5 ++ s15_d_5_6))) ++ (((s15_d_5_7 ++ s15_d_5_8) ++ (s15_d_5_9 ++ s15_d_5_10)) ++ ((s15_d_5_11 ++ s15_d_5_12) ++ (s15_d_5_13 ++ s15_d_5_14))))
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append (LevelN_append s15_l_5_0 (LevelN_append s15_l_5_1 s15_l_5_2)) (LevelN_append (LevelN_append s15_l_5_3 s15_l_5_4) (LevelN_append s15_l_5_5 s15_l_5_6))) (LevelN_append (LevelN_append (LevelN_append s15_l_5_7 s15_l_5_8) (LevelN_append s15_l_5_9 s15_l_5_10)) (LevelN_append (LevelN_append s15_l_5_11 s15_l_5_12) (LevelN_append s15_l_5_13 s15_l_5_14))))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 958 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := [[w1,w2,w471,w3,w0,w4],[w472,w1,w2,w3,w0,w4],[w1,w2,w473,w3,w0,w4],[w7,w1,w2,w106,w0,w4],[w1,w2,w106,w5,w0,w4],[w1,w2,w106,w3,w6,w0,w4],[w9,w1,w2,w106,w3,w0,w4],[w346,w1,w2,w130,w3,w0,w4],[w346,w1,w2,w3,w0,w4],[w1,w2,w213,w3,w0,w4],[w347,w1,w2,w130,w3,w0,w4],[w347,w1,w2,w3,w0,w4],[w7,w1,w2,w130,w3,w0,w4],[w1,w2,w130,w5,w3,w0,w4],[w9,w1,w2,w130,w3,w0,w4],[w171,w1,w2,w348,w3,w0,w4],[w1,w2,w348,w3,w0,w4],[w474,w1,w2,w3,w0,w4],[w1,w2,w3,w0,w288,w4],[w171,w1,w2,w11,w3,w0,w4],[w171,w1,w2,w5,w3,w0,w4],[w1,w2,w92,w11,w3,w0,w4],[w7,w1,w2,w92,w3,w0,w4],[w1,w2,w92,w5,w3,w0],[w9,w1,w2,w92,w3,w0],[w2,w56,w11,w3,w57,w0,w4],[w60,w2,w56,w11,w3,w0,w4],[w219,w1,w2,w11,w3,w0,w4],[w219,w1,w2,w3,w0,w4],[w7,w1,w2,w56,w11,w0,w4],[w1,w2,w56,w23,w3,w0,w4],[w44,w1,w2,w56,w3,w0,w4],[w7,w1,w2,w220,w3,w0,w4],[w1,w2,w220,w3,w0,w4],[w22,w1,w2,w56,w3,w0,w4],[w1,w2,w56,w3,w0,w27,w4],[w7,w1,w2,w56,w5,w0,w4],[w47,w2,w56,w5,w3,w0,w4],[w221,w1,w2,w5,w3,w0,w4],[w221,w1,w2,w3,w0,w4],[w1,w2,w56,w3,w0,w14,w4],[w17,w1,w2,w56,w3,w0,w4],[w1,w2,w56,w5,w3,w6,w0],[w289,w1,w2,w3,w0,w4],[w24,w1,w2,w56,w3,w0,w4],[w9,w1,w2,w56,w3,w6,w0],[w9,w1,w2,w349,w3,w0,w4],[w1,w2,w349,w3,w0,w4],[w1,w2,w56,w33,w3,w0,w4],[w1,w2,w252,w3,w6,w0,w4],[w9,w1,w2,w252,w3,w0,w4],[w1,w2,w11,w3,w0,w253,w4],[w1,w2,w475,w3,w0,w4],[w1,w2,w5,w3,w0,w253,w4],[w1,w2,w3,w0,w290,w4],[w476,w1,w2,w3,w0,w4],[w477,w1,w2,w3,w0,w4],[w7,w1,w2,w158,w3,w0,w4],[w1,w2,w158,w5,w3,w0,w4],[w9,w1,w2,w158,w3,w0,w4],[w291,w1,w2,w3,w0,w4],[w1,w2,w3,w0,w478,w4],[w292,w1,w2,w3,w0,w4],[w1,w2,w101,w11,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 915 [7256999993591693489,11061092165010286603,7255493660682767195,13373454810921089126,6128133603566111621,6133422652765025803,5414035616237846968,4925676063950156902,3766337559924591411,13133829444790813987,11049664602670646852,13271072427482091339,9821026434389658500,12773357224898031284,3703287151182898352,13279849646065949062,3125697499567428948,9417795032311836854,10571447025599338547,7352990750943068139,13066397626382104587,5437624523478998014,3113949680691192704,13741938083244341304,6968769848298668946,1750593595056207032,6355565019944520459,6968769933658378677,6239339195878573356,4071735784606341915,17692226377406476537,18243894655573775745,17461093837483246852,5432114431177085476,7161676405167340619,356716023376728885,17489278724139470667,12772454744141950724,2598002306206404094,17774485286951142023,5407527975299101154,4970170923603938150,7002586743324946251,17705453469215713291,5466587399709219729,6968770517403373745,7148984361228770891,6999924364388441391,6558641527453018123,2271140615891684187,18025008038174829402,10608618491013514253,10838206511144022193,5428308230111173419,16210650848242847502,3403372175034838811,13076216869939099215,3528766086760985074,6967362240914605935,6168059461835653302,14944773933643429621,13083720232706214797,13117684651647505758,11054141927945093630,8029583231422929238,5435853102881207733,8602075448637400064,17100317343295747683,2387356880943052664,13289902840185490295,12980015629673600659,3704053122829018288,2454603092337596806,8545976338324283569,8475617751567379230,5407496679398029368,3134989637052495462,13337716784502434198,13164504892536392544,13373845264701743329,4038334094015925010,13168385532492150659,25930364341024434]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w7,w1,w2,w101,w3,w0,w4],[w1,w2,w101,w5,w3,w0],[w1,w2,w101,w3,w6,w0],[w1,w2,w11,w3,w479,w0,w4],[w59,w2,w11,w3,w57,w0,w4],[w7,w59,w1,w2,w11,w0,w4],[w59,w1,w2,w23,w3,w0,w4],[w44,w59,w1,w2,w3,w0,w4],[w7,w480,w1,w2,w3,w0,w4],[w22,w59,w1,w2,w3,w0,w4],[w59,w1,w2,w3,w0,w27,w4],[w7,w59,w1,w2,w5,w0,w4],[w1,w2,w5,w3,w481,w0,w4],[w59,w2,w5,w3,w25,w0,w4],[w59,w1,w2,w3,w0,w14,w4],[w17,w59,w1,w2,w3,w0,w4],[w59,w1,w2,w5,w3,w6,w0],[w24,w59,w1,w2,w3,w0,w4],[w9,w59,w1,w2,w3,w6,w0],[w9,w482,w1,w2,w3,w0,w4],[w59,w1,w2,w33,w3,w0,w4],[w1,w21,w3,w0,w34,w4],[w28,w1,w21,w3,w0,w4],[w55,w1,w21,w3,w0,w4],[w7,w12,w1,w21,w0,w4],[w12,w1,w21,w5,w0,w4],[w12,w1,w21,w3,w6,w0,w4],[w9,w12,w1,w21,w3,w0,w4],[w1,w21,w3,w0,w16,w4],[w13,w1,w21,w3,w0,w4],[w8,w1,w21,w3,w0,w4],[w1,w21,w11,w3,w0,w4],[w7,w1,w21,w3,w0,w4],[w1,w21,w5,w3,w0,w4],[w1,w21,w5,w0,w4],[w79,w1,w21,w0,w4],[w1,w21,w3,w6,w0,w4],[w9,w1,w21,w3,w0,w4],[w53,w1,w3,w0,w34,w4],[w53,w28,w1,w3,w0,w4],[w53,w55,w1,w3,w0,w4],[w7,w53,w12,w1,w0,w4],[w53,w12,w1,w5,w0,w4],[w53,w12,w1,w3,w6,w0,w4],[w9,w53,w12,w1,w3,w0,w4],[w28,w1,w2,w3,w0,w4],[w483,w1,w2,w3,w0,w4],[w7,w124,w1,w2,w0,w4],[w9,w124,w1,w2,w3,w0,w4],[w28,w1,w2,w3,w0,w34,w4],[w55,w1,w2,w3,w0,w34,w4],[w7,w12,w1,w2,w0,w34,w4],[w7,w12,w1,w2,w34,w4],[w120,w12,w1,w2,w0,w34,w4],[w12,w1,w2,w5,w0,w34,w4],[w12,w1,w2,w3,w6,w34,w4],[w9,w12,w1,w2,w3,w34,w4],[w12,w1,w2,w3,w0,w96,w4],[w172,w12,w1,w2,w3,w0,w4],[w13,w1,w2,w3,w0,w34,w4],[w8,w1,w2,w3,w0,w34,w4],[w1,w2,w11,w3,w0,w34,w4],[w1,w2,w11,w3,w34,w4],[w7,w1,w2,w3,w34,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 1037 [11062237748957460342,3912227751758667697,6881746501550409270,6996790961294524912,13165740675749968070,8098977841426117041,7002005998344208561,13119662422183601783,12683837950257489760,4123449752858614612,17729394607784966256,14467708023628850179,284932733543168216,1985127517739444086,4688539782704842251,17614704069501952321,7766159863401484454,4644449558259900267,13166729883271861492,11457169142421988342,4904784616326472954,7753492408418350182,12730020394020814111,7731007035003595525,9532009862074507016,4637311919324259419,17340811878046629934,968110095830024356,6489113898581952628,17427225745478513736,4945198394566733721,8883382287894432248,1663831673377780031,68807465420343111,5072204878969893136,8554325301355889783,4715269845331415055,1231373220205327462,306080993080971639,1006679055395327472,5216494701715194298,8162853783039555652,11592067006488857367,12971569485114000524,13040297259135420484,7257070312997548289,17940643578968228939,8017612694733997286,17298049385128265151,1080880438325407754,14175154553954855680,13532108223917311163,5498760177898997428,5466198652974251332,13645426788143512766,13650816380079795051,17619355167374352607,17777603131958345206,8583103787625737172,17777599183683219121,13641330416293719252,4691074746813955030,17370511256530714945,2268542811915570951,4644356128103964863,17849939122474916596,1580868974810239255,8378737188763908619,6557770386165381391,8649013020467408640,17293855830499148807,8626432106320736500,506778136399527792,17378382872872232944,8864755872231939085,2264200042035822639,3536194314422667295,1234596745930565131,14029469303558674731,12725203005418346781,12875797588629174674,15878287887109202050,1190061981698915307,9152920947730592176,4540245453710510067,16166659566073840312,216506668671861746,9475357013194308207,18117802908893508125,1310411698576494855,16124854578378436993,6005536577059232432,1089820477222666463,12833894107761021231,9225961332500263446,4036170296376426771,798035471686992136,550619841976]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w1,w2,w63,w3,w0,w34,w4],[w1,w2,w63,w3,w0,w4],[w1,w2,w5,w3,w0,w34,w4],[w1,w2,w5,w0,w34,w4],[w79,w1,w2,w0,w34,w4],[w1,w2,w3,w6,w34,w4],[w9,w1,w2,w3,w34,w4],[w1,w2,w3,w0,w96,w4],[w172,w1,w2,w3,w0,w4],[w1,w2,w3,w0,w34,w4],[w1,w2,w3,w0,w202,w4],[w1,w2,w3,w0,w202],[w180,w1,w2,w5,w0,w4],[w28,w12,w10,w1,w2,w0,w4],[w12,w10,w1,w2,w0,w4],[w115,w12,w1,w2,w3,w0,w4],[w12,w102,w1,w2,w3,w0,w4],[w28,w55,w1,w2,w3,w0,w4],[w7,w28,w12,w1,w2,w0,w4],[w7,w28,w12,w1,w2,w4],[w28,w12,w1,w2,w5,w0,w4],[w28,w12,w1,w2,w3,w6,w4],[w9,w28,w12,w1,w2,w3,w4],[w28,w1,w2,w3,w0,w16,w4],[w28,w1,w2,w0,w20,w4],[w28,w10,w1,w2,w3,w0,w4],[w28,w10,w1,w2,w0,w4],[w10,w1,w2,w3,w0,w4],[w10,w1,w2,w0,w4],[w115,w1,w2,w3,w0,w4],[w28,w102,w1,w2,w3,w0,w4],[w102,w1,w2,w3,w0,w4],[w8,w28,w1,w2,w3,w0,w4],[w28,w1,w2,w11,w3,w4],[w7,w28,w1,w2,w3,w0,w4],[w7,w28,w1,w2,w3,w4],[w7,w28,w1,w2,w0,w4],[w28,w1,w2,w5,w3,w0,w4],[w28,w1,w2,w3,w6,w4],[w9,w28,w1,w2,w3,w0,w4],[w9,w28,w1,w2,w3,w4],[w1,w2,w3,w0,w246,w4],[w168,w1,w2,w3,w0,w4],[w7,w113,w1,w2,w0,w4],[w55,w12,w1,w2,w5,w0],[w55,w12,w1,w2,w3,w6,w0],[w115,w55,w1,w2,w3,w0,w4],[w1,w2,w3,w0,w484,w4],[w172,w55,w1,w2,w3,w0,w4],[w485,w1,w2,w3,w0,w4],[w55,w1,w2,w0,w20,w4],[w7,w55,w1,w2,w0,w4],[w55,w1,w2,w5,w3,w0],[w55,w1,w2,w3,w6,w0],[w486,w1,w2,w0,w4],[w350,w12,w1,w2,w0,w4],[w293,w1,w2,w3,w0,w4],[w7,w12,w1,w2,w0,w16,w4],[w1,w2,w3,w294,w0,w4],[w7,w13,w12,w1,w2,w0,w4],[w7,w8,w12,w1,w2,w0,w4],[w8,w12,w1,w2,w5,w0],[w8,w12,w1,w2,w3,w6,w0],[w12,w2,w3,w57,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 1047 [13117615873955234576,396415264516940384,11596827902118835592,13020662141475132463,4259856263573389012,16184032229414166331,12947854102837068722,13407084381008370067,1016524249201591795,12806295128248490905,17560117796117000419,12983654754104511282,6967950646107541907,12804772648948277430,2307544368991514897,11041448851931378467,11964763152149745947,12806297328756494366,714384582110523827,14172828145096014686,43069726046879755,17515333152410088896,17800231382606262164,5787172805254702985,2538666061842612770,17418195018187864479,10748743656405040931,540198220613373979,576605823228878635,13453343369253652488,6885381847402893779,9213257654946698166,1584034634429521799,2317946652694745890,531190571596283691,2305992547855499824,12634051610582628098,3098524372546048243,825960284616276751,8206219967829451275,17830280910923630622,11394640507218392833,821356292007155175,13673177723411051186,12947716960927412914,7352990750291530418,15864821501155030283,9653606385263180415,1309257949758237483,3464124846545993618,3664247534785757571,3484520060470427784,3462282118039789699,5959302447258316803,13357544680080150355,1237250933035438770,15894877332692500444,7740328170194983979,11074623471822276625,1369938737611453409,801097272463045553,3103349764704439142,15864821391374277785,409875317679719688,30212325550063696,14988963657169696192,1225811020372873344,7739423872398128255,10995644825219469611,10500442758478237211,11066102307981095601,795777477903429931,11030074941458977464,12913705479333655217,8417793833566898,3110636435091234395,833522831503913440,16147680335625818137,1496771226506888577,1255126725727203643,17869860331429170680,16221479736717730645,3842470020129316421,795856276853621763,3680041448524965542,2451375399563008337,1230348089810784035,3387588943701653003,7129767316162687062,4637793168217797154,19129028429173556,1570635890420789145,1981361670685630687,2315544799403770399,357359223472]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := [[w7,w12,w1,w2,w0,w4],[w12,w1,w2,w6,w0,w20,w4],[w9,w12,w1,w2,w0,w20,w4],[w12,w1,w2,w0,w31,w4],[w12,w1,w2,w0,w31],[w12,w39,w2,w3,w0,w4],[w7,w10,w1,w2,w0,w4],[w7,w12,w1,w39,w2,w0,w4],[w7,w12,w39,w2,w0,w4],[w7,w12,w61,w2,w0,w4],[w7,w12,w1,w15,w0,w4],[w7,w12,w1,w54,w0,w4],[w22,w12,w1,w2,w0,w4],[w12,w1,w2,w0,w27,w4],[w7,w12,w1,w2,w6,w0,w4],[w7,w9,w12,w1,w2,w0,w4],[w12,w2,w3,w25,w0,w4],[w12,w1,w2,w3,w0,w14,w4],[w17,w12,w1,w2,w3,w0,w4],[w12,w1,w2,w5,w3,w6,w0],[w12,w2,w5,w25,w0,w4],[w47,w12,w2,w5,w0,w4],[w12,w1,w2,w5,w0,w14,w4],[w12,w1,w2,w0,w14,w4],[w17,w12,w1,w2,w5,w0,w4],[w12,w1,w2,w5,w6,w0],[w12,w1,w2,w0,w207,w4],[w12,w1,w2,w3,w0,w108,w4],[w1,w2,w3,w0,w108,w4],[w12,w1,w2,w6,w0,w88,w4],[w24,w12,w1,w2,w6,w0,w4],[w24,w12,w1,w2,w0,w4],[w9,w12,w1,w2,w3,w6,w0],[w9,w86,w1,w2,w3,w0,w4],[w12,w86,w1,w2,w3,w0,w4],[w86,w1,w2,w3,w0,w4],[w9,w487,w1,w2,w3,w0,w4],[w22,w9,w12,w1,w2,w0,w4],[w146,w9,w12,w1,w2,w0,w4],[w1,w2,w3,w488,w0,w4],[w351,w1,w2,w3,w254,w0,w4],[w351,w1,w2,w3,w0,w4],[w9,w1,w2,w3,w254,w0,w4],[w489,w1,w2,w3,w0,w4],[w1,w2,w3,w0,w490,w4],[w1,w2,w3,w352,w6,w0],[w491,w1,w2,w3,w0,w4],[w9,w1,w2,w3,w156,w6,w0],[w9,w89,w2,w3,w156,w0,w4],[w9,w1,w2,w3,w222,w0,w4],[w1,w2,w3,w222,w0,w4],[w13,w1,w2,w3,w0,w119,w4],[w8,w1,w2,w3,w0,w119,w4],[w492,w1,w3,w0,w119,w4],[w1,w2,w5,w0,w119,w4],[w1,w2,w3,w0,w296,w4],[w111,w1,w2,w3,w0,w4],[w1,w2,w3,w107,w0,w16,w4],[w8,w1,w2,w3,w107,w0,w4],[w7,w1,w2,w107,w0,w4],[w1,w2,w3,w103,w0,w4],[w223,w1,w2,w3,w107,w0,w4],[w223,w1,w2,w3,w0,w4],[w9,w1,w2,w3,w107,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelN true s15_T 6 s15_d_6_3 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 969 [6594172004339819048,12701376916192510003,1006905387022545586,289129293310820383,17878479364012786750,4630877107233037715,4566163901620019268,12837231506411563257,2305983962293732609,9225474881559955202,6594035116848405333,612491918793420834,9802084881541836672,12648434449163597824,4925673436005238918,9996502125821948648,5023840462632945527,2901544718926644356,13284354264402135074,13093578266079141513,2432442657978574264,6380298142408701362,6868991633015967517,2315544777543689211,10305682021108733936,8990866125873979220,1350781781304144728,14947185465464090451,6890777978440906129,17613441476577675513,431013528844011530,22592985458738462,17777330471677326784,13060275474126082077,3675464516086240179,17425129933007996869,15577819317796618269,3590268918194596081,13473851234068531631,6885269325823855755,13343949933747213506,6862155370197898739,4995997186753937862,17510522275239640884,231191766294237058,1034476907137342980,14119403537966291448,16082972610245894947,1808541852420521968,12541947386569398587,12622230261186532344,13273102619397726852,2043376950871362437,4327708364040526620,10361359060162051407,18347661703037441015,821356292008471565,13950201350591753647,15654758131722008989,18288496034274213855,4452225956028669139,6596664651108708821,6968566235964961167,5960886520545248779,10629401167132299809,2472851315080112953,6161830336780767666,6134220817782101275,10634559168685585931,4149013874355149651,2401915815497250099,10608654673980558098,122227618580683157,4062447022804948467,17536277362410885944,2428120915618370026,2182288687229247851,12949049849835416075,3337078517346188209,3842434557546904635,4260723640817826590,13309125935549690047,1955154951847252883,9273107029711063825,4693227672021612595,2501383122422140970,4482296718328983585,2405236604218393056,4062447026107354913,13310585179273397035,1287919072817295586,13141698472567814582,17992639945738040192,10572681072119341341]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := [[w8,w1,w2,w3,w30,w0],[w7,w1,w2,w30,w0,w4],[w1,w2,w3,w103,w30,w0,w4],[w1,w2,w3,w0,w190,w4],[w111,w1,w2,w3,w30,w0,w4],[w191,w1,w2,w3,w0,w4],[w1,w2,w3,w30,w6,w0],[w9,w1,w2,w3,w30,w0],[w1,w2,w3,w30,w0,w16],[w13,w1,w2,w3,w30,w0],[w7,w1,w2,w30,w0],[w1,w2,w3,w103,w30,w0],[w1,w2,w3,w30,w0,w190],[w111,w1,w2,w3,w30,w0],[w191,w1,w2,w3,w30,w0],[w7,w19,w1,w2,w0,w16,w4],[w19,w10,w1,w2,w0,w4],[w7,w19,w13,w1,w2,w0,w4],[w7,w19,w8,w1,w2,w0,w4],[w19,w8,w1,w2,w5,w0],[w19,w8,w1,w2,w3,w6,w0],[w7,w224,w1,w2,w0,w4],[w7,w19,w1,w39,w2,w0,w4],[w120,w7,w19,w1,w2,w0,w4],[w7,w19,w1,w15,w0,w4],[w22,w7,w19,w1,w2,w0,w4],[w22,w19,w1,w2,w0,w4],[w7,w19,w1,w2,w0,w27,w4],[w19,w1,w2,w0,w27,w4],[w7,w19,w1,w2,w6,w0,w4],[w7,w9,w19,w1,w2,w0,w4],[w19,w1,w2,w23,w5,w0,w4],[w19,w1,w2,w5,w0,w14,w4],[w19,w1,w2,w0,w14,w4],[w22,w19,w1,w2,w5,w0,w4],[w19,w17,w1,w2,w5,w0,w4],[w19,w1,w2,w5,w6,w0],[w1,w2,w3,w0,w183,w4],[w24,w19,w1,w2,w6,w0,w4],[w24,w19,w1,w2,w0,w4],[w9,w19,w1,w2,w3,w6,w0],[w9,w127,w1,w2,w3,w0,w4],[w127,w1,w2,w3,w0,w4],[w9,w19,w35,w2,w3,w0,w4],[w19,w35,w2,w3,w0,w4],[w9,w19,w89,w2,w3,w0,w4],[w22,w9,w19,w1,w2,w0,w4],[w37,w1,w2,w3,w0,w162,w4],[w83,w1,w2,w3,w0,w162,w4],[w1,w2,w3,w0,w141,w4],[w1,w2,w3,w0,w141],[w493,w1,w2,w3,w0,w4],[w1,w138,w2,w3,w0,w49,w4],[w83,w1,w138,w2,w3,w0,w4],[w9,w1,w138,w2,w3,w0,w4],[w1,w2,w3,w0,w192,w4],[w1,w204,w2,w3,w0,w4],[w85,w1,w2,w3,w6,w0],[w1,w193,w2,w3,w0,w49,w4],[w37,w1,w193,w2,w3,w0,w4],[w51,w1,w2,w3,w0,w81,w4],[w51,w1,w2,w68,w3,w0,w4],[w51,w1,w2,w3,w0,w147,w4],[w51,w1,w140,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelN true s15_T 6 s15_d_6_4 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 1032 [6247918763439203349,6909630793590591851,3717993984465696446,49854021193306591,3687088129094649808,15263013562450973151,6969629466498281911,16264381587722049035,10028190450283418416,12732005560144194331,12912586538707805794,3687209130746100114,1021028063307852651,10059252268354607467,17374322290183583923,11183479712512866483,16074849766159594267,1306570906467782689,12912680616349878948,7722495912730515634,5859483629794241387,3472871182148346964,4706568053635276592,6134429380881941674,1247801736163095915,658052770513832944,18019429068480569156,16443552780640956957,17307929238391782657,2160197103886132299,6884021501250625522,2159673431857711694,2440685514279477011,3593606882992004605,11863696728532393459,3593708904062291836,16092978947803965107,3593662586951782689,16112528833809001126,17446375094648091185,12786596712499261919,13450681164393466966,13604467047343543366,18002780892299833574,2533048149508555549,2315495897512670767,23925557950349799,5996449591926595061,16078497116229476389,936832632798689329,7733582435966448896,1577941237058241797,2158547062579476159,15212582503865074883,17879817772904614287,17951875307741137786,16477452516174639901,16089196744409292273,11681765764112860433,8954475559567507935,1287884322842227167,2460163725088529914,14942781265893736927,15721955916486769655,17982653131077656055,9016802987831177501,13804691708035215839,13915545276992051639,16085241447625651099,6612443125650492225,2161551054061935515,8959203906235945940,17820665657488515708,5707041994615813149,6596441603266699063,8936772447402942303,6391105712462880595,4290588100602869941,17555862076646352187,18027896242999120925,3593656041144128797,4063291448801603769,10643046409113930552,17517660706351330195,3827494611046837154,13381093637104804491,2159424244196489352,16076536882011274737,5899489784272975441,1306373287292303799,4157815666697266699,2159926389904085891,11207482833542785925,2157535501563023839,13763596354970451349,18254526467972476888,18433845219655032309,2427816583768683549,17668221530243092959,16112600863444426612,17345185360453171537,8890226962343885723,149199372609777846,5899528098284964638,6141547773423715087,11236957952326754331,4277857116405578636,3461972936299205915,13115173892403073539,16307734546879475815,9837562946059899409,13065613080731460483,6967669034478571521,9759468627055313078,17416832647326084696,7304879715677185565,7473934825886441296,13169477347830792827,13115047272504499697,11876321009143]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := [[w51,w1,w15,w3,w0,w4],[w51,w1,w2,w3,w0,w14,w4],[w17,w51,w1,w2,w3,w0,w4],[w51,w1,w2,w5,w3,w6,w0],[w9,w51,w1,w2,w3,w6,w0],[w9,w494,w1,w2,w3,w0,w4],[w29,w2,w3,w0,w16,w4],[w26,w13,w2,w3,w0,w4],[w26,w64,w2,w3,w0,w4],[w1,w2,w3,w0,w38],[w13,w1,w48,w3,w0,w4],[w64,w1,w48,w3,w0,w4],[w29,w48,w3,w0,w16,w4],[w9,w29,w1,w48,w3,w0,w4],[w1,w48,w3,w0,w16,w4],[w8,w1,w48,w3,w0,w4],[w1,w48,w11,w3,w0,w4],[w7,w1,w48,w3,w0,w4],[w1,w48,w5,w3,w0,w4],[w1,w48,w3,w6,w0,w4],[w9,w1,w48,w3,w0,w4],[w148,w64,w1,w3,w0,w4],[w148,w29,w3,w0,w16,w4],[w9,w148,w29,w1,w3,w0,w4],[w225,w1,w2,w3,w0,w4],[w125,w1,w2,w11,w0,w4],[w125,w1,w2,w5,w0,w4],[w125,w1,w2,w3,w6,w0,w4],[w9,w125,w1,w2,w3,w0,w4],[w10,w29,w1,w2,w0,w4],[w7,w13,w1,w2,w3,w0,w4],[w114,w2,w3,w0,w16,w4],[w64,w29,w2,w3,w0,w16,w4],[w225,w64,w1,w2,w3,w0,w4],[w297,w1,w2,w3,w0,w4],[w64,w2,w3,w0,w16,w4],[w64,w1,w2,w11,w3,w0,w4],[w7,w64,w1,w2,w3,w0,w4],[w64,w1,w2,w5,w3,w0],[w64,w1,w2,w3,w6,w0],[w32,w1,w2,w3,w0,w4],[w32,w1,w2,w3,w4],[w32,w29,w2,w3,w0,w16,w4],[w32,w29,w2,w3,w0,w4],[w32,w2,w3,w0,w16,w4],[w32,w2,w3,w0,w4],[w29,w132,w3,w0,w16,w4],[w69,w29,w3,w0,w16,w4],[w29,w2,w63,w3,w0,w16,w4],[w29,w2,w5,w3,w0,w16,w4],[w8,w29,w1,w2,w3,w6,w0],[w29,w2,w3,w57,w0,w4],[w44,w29,w1,w2,w3,w0,w4],[w7,w1,w131,w2,w3,w0,w4],[w1,w131,w2,w3,w0,w4],[w7,w29,w1,w15,w3,w0,w4],[w7,w29,w1,w54,w3,w0,w4],[w22,w29,w1,w2,w3,w0,w4],[w29,w1,w2,w3,w0,w27,w4],[w7,w29,w1,w2,w5,w0,w4],[w1,w2,w5,w3,w226,w0,w4],[w1,w2,w3,w226,w0,w4],[w29,w2,w5,w3,w25,w0,w4],[w29,w2,w3,w25,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelN true s15_T 6 s15_d_6_5 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 1036 [10146471114015402564,15313510063422159035,5908884640469389345,6139639803307642005,2672149564875673891,2454779925646938386,77319931062997521,4277867600401314480,8574985247091283227,2170584074058866160,8206088428497367319,1230255340191091302,8154658832138508991,1828988690810106128,8926681033183460031,8606785096809651743,535928799773331322,7381812567576813329,1256806350003925114,8172826188491432215,7255306765470916395,16081064726884431435,7257295098674679137,17293870127086550886,2161853025531721245,8142914803854389323,16172709073101418975,12712270088574297265,773377032134130,17686162431476330975,16092191316933439826,8205280027544304481,16937522883892207366,17755185830754478891,7743691001174286144,16999929700000934763,12295031540926868267,17372489857699676641,8174792742632785693,2157671851442507799,155407981035327879,180621207692249873,3675272316633005854,1490691869649147920,423353050667417,6608783894864485341,10048057471722784770,8840720489229321520,2443033601756307456,1261986469638374658,12389713002746564945,5965843220951519,795877533964933400,17332104922891130888,13786944891612034845,1550763454785851742,16091853705125922091,3550130872574816897,9358220289327169843,3099985077542584340,2160812586023383083,3103747143233147383,1301915604234658481,51345409275531538,2387225946124849203,16654629322897821985,549974745851174401,12042068945982842142,1902803769803005713,7052535731058761490,1301557993780769049,1308438488650211093,17470071542294992158,2670918439893182493,9043755451331508005,1234822055318159839,12080652141905088991,16069318646977505191,7052385594093404817,6449681497851896442,8823997125040665205,16080765097583223330,17001811931199044481,13122912831756901874,33713354228994444,7052378988002419232,12886366296118769357,121599604569949362,795779676991774475,17380255385162379743,10511123077882542365,11733148388836892424,17843588905111669695,6562237727367820829,9880319797132786681,2158825128008217948,801958493498314808,11039028239102730422,2818675233528552947,3971602031287597184,17416020436560380023,375069]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := [[w29,w1,w2,w3,w0,w14,w4],[w29,w1,w2,w5,w3,w6,w0],[w29,w2,w3,w0,w77,w4],[w24,w29,w1,w2,w3,w0,w4],[w29,w1,w2,w33,w3,w0,w4],[w1,w2,w3,w0,w38,w16],[w94,w2,w11,w3,w0,w16,w4],[w41,w2,w3,w0,w16,w4],[w8,w2,w11,w3,w0,w16,w4],[w46,w8,w2,w3,w0,w16,w4],[w8,w2,w5,w3,w0,w16],[w8,w2,w3,w6,w0,w16],[w18,w2,w3,w0,w16,w4],[w1,w2,w5,w45,w0,w16,w4],[w1,w2,w3,w123,w0,w16,w4],[w1,w2,w3,w299,w0,w4],[w1,w2,w3,w50,w0,w16,w4],[w1,w2,w3,w50,w0,w16],[w1,w2,w3,w45,w0,w73,w4],[w52,w1,w2,w5,w0,w16,w4],[w52,w1,w2,w3,w0,w73,w4],[w159,w2,w3,w0,w16,w4],[w1,w2,w11,w3,w16,w49,w4],[w1,w2,w63,w3,w0,w49,w4],[w1,w2,w137,w3,w0,w16,w4],[w1,w104,w2,w3,w0,w16,w4],[w1,w2,w68,w3,w0,w16,w4],[w37,w1,w2,w11,w3,w16,w4],[w7,w37,w1,w2,w3,w16,w4],[w37,w1,w2,w63,w3,w0,w4],[w37,w1,w2,w3,w6,w16,w4],[w9,w37,w1,w2,w3,w16,w4],[w37,w1,w2,w3,w0,w73,w4],[w1,w132,w11,w3,w0,w16,w4],[w1,w132,w63,w3,w0,w4],[w69,w1,w11,w3,w0,w16,w4],[w46,w69,w1,w3,w0,w16,w4],[w69,w1,w63,w3,w0,w4],[w69,w1,w11,w3,w0,w4],[w7,w69,w1,w3,w0,w4],[w69,w1,w5,w3,w0,w4],[w69,w1,w3,w6,w0,w4],[w9,w69,w1,w3,w0,w4],[w1,w255,w2,w3,w0,w16,w4],[w1,w140,w2,w3,w0,w16,w4],[w83,w1,w2,w63,w3,w0,w4],[w1,w2,w23,w3,w0,w16,w4],[w44,w1,w2,w3,w0,w16,w4],[w1,w2,w11,w16,w20,w4],[w1,w2,w11,w3,w0,w73,w4],[w93,w1,w2,w11,w3,w0,w4],[w134,w2,w3,w0,w16,w4],[w1,w2,w63,w0,w20,w4],[w1,w2,w3,w0,w16,w31],[w61,w2,w3,w0,w16,w4],[w1,w15,w3,w0,w16,w4],[w1,w2,w11,w3,w0,w16,w4],[w7,w1,w2,w63,w0,w4],[w1,w2,w174,w3,w0,w16,w4],[w1,w2,w174,w3,w0,w4],[w1,w2,w3,w78,w0,w16,w4],[w46,w1,w2,w3,w6,w16,w4],[w9,w46,w1,w2,w3,w16,w4],[w46,w1,w2,w3,w0,w73,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelN true s15_T 6 s15_d_6_6 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 803 [16074131150586802655,12186161997055724945,10511218698322754751,2822588314096836091,2157828263863329458,17843684631347533289,6349501197604120349,1263740410074198495,3361127171166916945,12684024771593458656,2473031577415393906,14916684280323219935,13015929948368485200,1881927285030395378,17352121285869132181,6141567733501094429,14940001526474937600,14212046894635660208,11664066928960426937,8289568314486114936,13234423376184483315,16135635845727248246,7215184186040466337,12068092783188666234,12873442391459149579,16096170782415063840,5744941564073450913,13808563927331249654,18135919467974080439,2158071973534912212,3071982345234660107,7308675752832923147,17632994713615180255,1275045662445738781,8536124111675920913,4928699428953462538,9674896975413162566,14950588489672326052,7496347563566593969,17966683534466270987,4734162040765351181,8120643483371446850,12818733395314439947,4259826615795929521,5452253166646552420,11720450240114962917,12884611565137211826,11989836151221499060,12949346123766676002,7450277255910110394,17574499482024064183,5428164325956852723,6298114586393793851,12949185107329690156,8510429257130170612,12817045850477963879,8908442585376339288,13149216218364005154,12817231284167183207,16085499932381348793,12947849113374145201,266751120652632497,17603351713661126686,12986993402914655005,3612785271863747649,4251542856027282931,4251873154534650335,1946876328607957428,1962162269617828319,728240711922686779,11653814362766902192,7669544262234782235,1962349234024368234,4073543796186684347,3495694203852366002,2535873065201612216,819852639994032163,11028222517326263078,5423637830863798751,14640109459839435231,13970048605929217525,46260048]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := [[w93,w46,w1,w2,w3,w0,w4],[w1,w2,w63,w3,w495,w0,w4],[w1,w2,w496,w3,w0,w4],[w302,w1,w2,w3,w0,w4],[w1,w2,w63,w5,w0,w4],[w79,w1,w2,w63,w0,w4],[w1,w2,w63,w3,w6,w0,w4],[w9,w1,w2,w63,w3,w0,w4],[w17,w1,w2,w3,w0,w16,w4],[w163,w1,w2,w5,w3,w0,w4],[w163,w1,w2,w3,w0,w4],[w1,w2,w5,w3,w6,w0,w16],[w1,w2,w5,w3,w0,w73],[w1,w2,w208,w3,w0,w16,w4],[w1,w2,w497,w3,w0,w4],[w93,w1,w2,w3,w6,w0],[w89,w2,w3,w0,w16,w4],[w1,w2,w33,w3,w0,w16,w4],[w9,w1,w2,w3,w0,w73],[w1,w2,w194,w3,w0,w4],[w1,w2,w195,w3,w0,w4],[w7,w1,w2,w209,w0,w4],[w1,w2,w209,w3,w6,w0,w4],[w9,w1,w2,w209,w3,w0,w4],[w26,w13,w2,w3,w0,w185],[w26,w8,w2,w3,w0,w38],[w26,w13,w2,w3,w0,w38],[w8,w1,w2,w3,w0,w38],[w1,w2,w11,w3,w0,w38,w4],[w1,w2,w195,w3,w0,w38,w4],[w353,w1,w2,w3,w0,w4],[w1,w2,w5,w3,w0,w38],[w1,w2,w3,w6,w0,w38],[w9,w1,w2,w3,w0,w38],[w13,w1,w2,w3,w0,w38],[w1,w2,w11,w3,w0,w38],[w7,w1,w2,w3,w0,w38],[w1,w2,w195,w3,w0,w38],[w353,w1,w2,w3,w0,w38],[w1,w2,w3,w0,w38,w74],[w93,w1,w2,w3,w0,w38],[w26,w10,w1,w2,w0,w4],[w26,w13,w32,w2,w3,w0,w4],[w26,w32,w2,w3,w0,w4],[w13,w32,w2,w3,w0,w4],[w26,w13,w2,w76,w0,w4],[w26,w13,w10,w2,w3,w0,w4],[w26,w13,w10,w2,w0,w4],[w26,w58,w2,w3,w0,w4],[w26,w65,w2,w3,w0,w4],[w26,w13,w2,w5,w3,w0,w4],[w26,w256,w2,w3,w0,w4],[w26,w8,w1,w2,w3,w6,w0],[w26,w303,w2,w3,w0,w4],[w26,w41,w2,w3,w0,w4],[w26,w8,w2,w11,w3,w0,w4],[w26,w8,w2,w5,w3,w0],[w26,w8,w2,w3,w6,w0],[w1,w2,w11,w174,w3,w0,w4],[w26,w1,w2,w23,w3,w0,w4],[w26,w44,w1,w2,w3,w0,w4],[w26,w39,w2,w3,w0,w4],[w1,w2,w5,w3,w116,w0,w4],[w1,w2,w3,w116,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelN true s15_T 6 s15_d_6_7 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 1077 [2381110216284684767,12761043418013717793,821356292013798786,6573945051535321490,5428282529725669208,11047394935788924235,5774271963400798648,9912427953989681179,2159481252050350976,2158661317596852572,10550559523815415660,821356154533116211,2158237112525886265,977030789985396041,3010856195175699739,4907549189835005522,3725518280259738453,158241714732634965,5985621013101764789,8943571500395070873,11895433873543467957,16099336299456643573,13313167280694122673,10761564473578431061,12835877093683830962,6455127330362100576,149205360479393819,9634201809416751902,13731194338634572416,3533939818889283605,16785848749023834592,11649719274607486985,406824874197209360,12950471614970853041,13970081318687473942,12948164221686060317,1636244078085448019,16110934493574271313,13741556032401857,795877533964933400,4795589111953672,1159311522598925199,4925823691679961088,3466960212051595013,1842934334143607089,12752217479041357077,6155043132799880963,11651123753506525617,10760574083461658826,16867485954363429041,7732984926794231297,47873910164495861,7785412256923989,1945675014463027440,10095850601128722448,266194741497017631,14042241300036583856,7726192957804154024,12682168565178824944,12754218052900794371,483327222974424758,13165023494807859637,10110952065736572934,12803763461014135226,14243378546639593046,5887767247577240056,8216828317131728187,5556866897019937310,2450558541107800834,1232422436384846581,16091662803770219026,15123048094934047425,2821260060073779627,16131082366282227458,3445780884142235345,2810284431845228818,8794916403037733378,16091975897475371487,1017238609299779265,2466655585179739063,2466658808755462834,10511211003153290165,13785833048307015154,6036324476134692125,7714967501004739857,8464807812121055,12877681060823067451,7722383900591329826,4324948907742437855,1526164890910072304,13852542428552063745,4253616722279264341,2159113943013211195,13169052189929585486,2159857641547888885,153124589874928412,1576786694850609237,16275729854941598608,13866053280030720002,2368635078726869173,265716310562889630,2158079199228404352,237035406]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := [[w26,w17,w1,w2,w3,w0,w4],[w26,w1,w2,w5,w3,w6,w0],[w26,w35,w2,w3,w0,w4],[w26,w1,w2,w33,w3,w0,w4],[w10,w1,w2,w76,w0,w4],[w7,w13,w1,w2,w76,w0,w4],[w13,w1,w2,w3,w97,w0],[w13,w1,w2,w97,w76,w0],[w1,w2,w76,w6,w0,w4],[w9,w1,w2,w76,w0,w4],[w13,w10,w1,w36,w3,w0,w4],[w13,w1,w36,w3,w0,w4],[w13,w10,w1,w2,w0,w20,w4],[w7,w13,w10,w1,w2,w0,w4],[w13,w10,w1,w36,w0,w4],[w10,w1,w2,w36,w3,w0,w4],[w10,w1,w36,w3,w0,w4],[w173,w10,w1,w3,w0,w4],[w66,w1,w2,w3,w0,w4],[w95,w1,w2,w3,w0,w4],[w10,w1,w2,w45,w0,w4],[w52,w10,w1,w2,w0,w4],[w10,w1,w2,w3,w0,w49,w4],[w37,w10,w1,w2,w3,w0,w4],[w83,w10,w1,w2,w3,w0,w4],[w10,w1,w2,w11,w0,w4],[w10,w1,w2,w0,w20,w4],[w46,w10,w1,w2,w0,w4],[w10,w1,w2,w5,w0,w4],[w79,w10,w1,w2,w0,w4],[w10,w1,w2,w3,w6,w0,w4],[w9,w10,w1,w2,w3,w0,w4],[w10,w1,w2,w36,w0,w4],[w10,w1,w36,w0,w4],[w498,w10,w1,w2,w0,w4],[w173,w10,w1,w0,w4],[w124,w10,w1,w2,w0,w4],[w66,w10,w1,w2,w0,w4],[w95,w10,w1,w2,w0,w4],[w10,w1,w2,w0,w49,w4],[w37,w10,w1,w2,w0,w4],[w83,w10,w1,w2,w0,w4],[w10,w1,w2,w6,w0,w4],[w9,w10,w1,w2,w0,w4],[w70,w1,w2,w3,w0,w4],[w70,w1,w2,w0,w4],[w58,w1,w2,w3,w0,w20,w4],[w7,w58,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelN true s15_T 6 s15_d_6_8 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 1095 [2158663611025306079,17670783434712276862,2016899194730585629,1234598854542447906,17705930392916532005,13235549289538862365,16293548681882519412,16275815573675435780,17332048318934896651,3688452856660483613,16095550467704217349,202662326914912225,17673615052510453509,16275733209544986397,23309647882506251,12991553768604426719,16513386298141782708,4158031142540411569,6148176120026323379,8621687283845560139,8914777614308559691,17298232124547506191,5976803425040401152,5453329146413260272,13234800512143636343,2157240718336200565,17794248854442469215,8252753348306364160,826313200549093159,16094611318492150391,12360036236895582449,10084086806119309175,16674707055009657311,13238380877009155905,9635501442754049463,9684569548587684187,17502537920871205643,6165130881602739997,5911931134125757391,17678179618474042777,6162526291021725741,17428779972268044469,2450766370397236733,17306114536646321959,5777542190154657837,8577985864325420288,6581310158021265186,461631493312837643,13150519717783799816,9225626565712706224,2558241540656509110,8241637861399495472,2158127699422381995,18370709557688151487,9995465732529328173,206892916313959920,206884472965049849,17316481788640502283,13267097476812226605,5995018538975542212,6137565026129676441,13321698242326985399,8080026204518608898,6571684426972950619,12788864603351879243,16071104701200542467,38333948650977026,8680547741799530168,12891291347370303278,12355751413557505530,206887108845730487,5986092188327129779,17903913772056794539,6575587475471253277,8508108572950656440,12356390474610505643,10461293177949091255,6583050091359297451,6583085275742474975,141730495388848863,9761681614054326992,9188144639664682843,13768312607619963785,206884657674712501,12715632150984700022,2667628379089077506,3313163322943014946,9419525108557908002,9818179171776431445,17724854789601161695,12347586094787015213,16094551530505876151,206984555644449042,3312406849052313009,3130766413361805122,15036205592353405623,13560183112443855538,8842574735967221618,8695186639522573086,3131569842032419367,8609395341059039967,1360035607844583339,13187348037005139727,12354871321391410674,3312444935167627959,6159440735560040642,3310184071068251435,806746132619923328,3112974844358518376,15145033931560212885,16297954695020696248,2442406258093819767,16128003737776416670,17452257043377094434,73864716956461]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_9 : List (List Nat) := [[w58,w1,w2,w5,w3,w0],[w1,w65,w2,w3,w45,w0,w4],[w52,w1,w65,w2,w3,w0,w4],[w1,w65,w2,w3,w0,w49,w4],[w37,w1,w65,w2,w3,w0,w4],[w1,w65,w2,w11,w3,w0,w4],[w1,w65,w2,w3,w0,w20,w4],[w7,w1,w65,w2,w3,w0,w4],[w46,w1,w65,w2,w3,w0,w4],[w1,w65,w2,w3,w6,w0],[w186,w1,w2,w3,w0,w4],[w13,w18,w2,w3,w0,w4],[w13,w1,w2,w5,w45,w0,w4],[w91,w13,w1,w2,w3,w0,w4],[w13,w1,w2,w3,w50,w0,w4],[w13,w1,w2,w3,w50,w0],[w52,w13,w1,w2,w5,w0,w4],[w13,w1,w2,w11,w3,w49,w4],[w7,w13,w1,w2,w3,w49,w4],[w13,w1,w2,w137,w3,w0,w4],[w13,w1,w2,w3,w6,w49,w4],[w9,w13,w1,w2,w3,w49,w4],[w13,w1,w2,w3,w0,w81,w4],[w13,w121,w2,w3,w0,w4],[w13,w1,w104,w2,w3,w0,w4],[w13,w1,w2,w68,w3,w0,w4],[w7,w37,w13,w1,w2,w3,w4],[w9,w37,w13,w1,w2,w3,w4],[w13,w228,w2,w3,w0,w4],[w13,w1,w255,w2,w3,w0,w4],[w13,w1,w2,w3,w0,w147,w4],[w60,w13,w2,w3,w0,w4],[w44,w13,w1,w2,w3,w0,w4],[w13,w1,w2,w11,w20,w4],[w13,w1,w131,w2,w3,w0,w4],[w13,w1,w2,w5,w0,w20,w4],[w13,w1,w2,w3,w6,w20,w4],[w9,w13,w1,w2,w3,w20,w4],[w13,w1,w2,w3,w0,w31,w4],[w13,w1,w2,w3,w0,w31],[w7,w13,w1,w15,w3,w0,w4],[w13,w1,w15,w3,w0,w4],[w7,w13,w1,w54,w3,w0,w4],[w22,w13,w1,w2,w3,w0,w4],[w13,w1,w2,w3,w0,w27,w4],[w7,w13,w1,w2,w5,w0,w4],[w7,w79,w13,w1,w2,w0,w4],[w13,w82,w2,w3,w0,w4],[w13,w1,w2,w3,w78,w0,w4],[w9,w46,w13,w1,w2,w3,w4],[w1,w2,w5,w3,w87,w0,w4],[w1,w2,w3,w87,w0,w4],[w47,w13,w2,w5,w3,w0,w4],[w47,w13,w2,w3,w0,w4],[w13,w1,w2,w3,w0,w14,w4],[w13,w1,w2,w5,w3,w6,w0],[w499,w1,w2,w3,w0,w4],[w13,w1,w2,w3,w0,w207,w4],[w105,w13,w2,w3,w0,w4],[w24,w13,w1,w2,w3,w0,w4],[w13,w1,w2,w33,w3,w0,w4],[w1,w2,w11,w3,w0,w354,w4],[w1,w2,w500,w3,w0,w4],[w150,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_9 : LevelN true s15_T 6 s15_d_6_9 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 745 [4347437456320447573,18094933292356939253,3665722486362691067,8299557827919263270,17673891132286661990,8460481325818200845,13138868380634788575,13050361754296704855,6023443414651100937,17689632319868522911,14074597855846789933,2683286337791272285,7396414125621022905,2481685045174821490,10895015735774459659,12080756086585699833,8387783087492317919,7741989037967618871,18048862817710452215,2158423648224949293,4818706444883719135,3471698501314433747,13200858836543483379,7370980280975734719,18109024614686601220,12320628832370408379,8393578884601181364,5921658154701567012,1698752026461050802,3665772987564914534,827372072828186922,16103590434298114667,538010931532430130,2644195402204127967,1236979365929714811,3310193007970554411,12910426169419698528,195698635895941558,193657738959532848,2157278853616295723,2159549547591924423,17487542554853498863,3022675870296700201,3311131085930507765,4254203528921461392,4950779809746755387,11542145505177056000,50716020522917632,1982846964511801776,16088068301875603018,13489175863466361841,16116724636379701179,2159558337932164162,10386911218621878985,17709330147622909360,4818670470401942573,306573759446441743,1298213112965673779,13673609255421162160,1303045769386640050,6968831000091424082,3311088236178159115,16075628648488689540,2667588878496644833,11606087750812301445,17317767527944704010,11033253950420481069,4391100754439626514,5971497512320819083,147323611091511793,1575948911781273,15849592447517962331,8800043932849279250,3311704525335857333,387509726870569124,797736919140479251,5851038279632709224,362549115990443417,5]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_10 : List (List Nat) := [[w150,w1,w2,w0,w4],[w7,w256,w1,w2,w3,w0,w4],[w1,w2,w11,w3,w501,w0,w4],[w94,w2,w11,w3,w57,w0,w4],[w7,w94,w1,w2,w11,w0,w4],[w7,w1,w229,w2,w3,w0,w4],[w7,w94,w1,w15,w3,w0,w4],[w7,w94,w1,w54,w3,w0,w4],[w7,w8,w1,w2,w151,w0,w4],[w8,w1,w2,w5,w151,w0],[w8,w1,w2,w3,w502,w0,w4],[w307,w8,w1,w2,w3,w0,w4],[w8,w1,w2,w3,w151,w6,w0],[w8,w1,w80,w3,w0,w4],[w8,w1,w2,w3,w0,w152,w4],[w8,w175,w1,w2,w3,w0,w4],[w8,w42,w1,w2,w0,w20,w4],[w7,w8,w42,w1,w2,w0,w4],[w8,w42,w1,w2,w5,w3,w0],[w8,w42,w1,w2,w5,w0],[w8,w42,w1,w2,w3,w6,w0],[w42,w1,w2,w80,w3,w0,w4],[w42,w1,w80,w3,w0,w4],[w196,w42,w1,w3,w0,w4],[w503,w1,w2,w3,w0,w4],[w42,w1,w2,w3,w0,w152,w4],[w1,w2,w3,w0,w152,w4],[w504,w1,w2,w3,w0,w4],[w175,w42,w1,w2,w3,w0,w4],[w175,w1,w2,w3,w0,w4],[w42,w1,w2,w3,w0,w49,w4],[w37,w42,w1,w2,w3,w0,w4],[w42,w1,w2,w0,w20,w4],[w7,w42,w1,w2,w0,w4],[w42,w1,w2,w3,w6,w0],[w8,w1,w2,w149,w3,w0,w4],[w8,w1,w2,w5,w3,w0,w74],[w8,w1,w2,w3,w6,w0,w74],[w8,w1,w2,w3,w6,w74],[w1,w2,w3,w45,w0,w74,w4],[w52,w1,w2,w3,w0,w74,w4],[w37,w1,w2,w3,w0,w74,w4],[w505,w1,w2,w3,w0,w74,w4],[w1,w2,w11,w3,w0,w74,w4],[w46,w1,w2,w3,w0,w74,w4],[w1,w2,w149,w3,w0,w74,w4],[w1,w2,w149,w3,w0,w4],[w506,w1,w2,w3,w0,w74,w4],[w1,w2,w3,w6,w0,w74],[w8,w1,w133,w3,w0,w4],[w117,w8,w1,w2,w3,w0,w4],[w8,w41,w1,w2,w5,w3,w0],[w8,w41,w1,w2,w3,w6,w0],[w8,w41,w1,w2,w3,w6],[w41,w1,w2,w133,w3,w0,w4],[w41,w1,w133,w3,w0,w4],[w187,w41,w1,w3,w0,w4],[w41,w1,w2,w3,w309,w0,w4],[w117,w41,w1,w2,w3,w0,w4],[w117,w1,w2,w3,w0,w4],[w41,w1,w2,w3,w45,w0,w4],[w52,w41,w1,w2,w3,w0,w4],[w41,w1,w2,w3,w0,w49,w4],[w41,w1,w2,w3,w0,w20,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_10 : LevelN true s15_T 6 s15_d_6_10 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 823 [3312438405341119824,136563192533016373,12877287035622458629,1007123948503379450,16073347694199320613,7290758492173760082,5827525232847783848,6791296652610259107,360293928656909376,9397650483344068816,2912467651610684267,6436452468574124410,3314191538836648012,7744067891383203765,18062380623400171191,17777604742724961581,16069461856014296365,2501383593762422610,2333672757212477729,3310145933104308002,483773386675260869,7770167265721321141,13072637723102124395,16069279861381181526,244002658555687522,5056971146784122746,16099142389093248504,7124531290844919394,5082148997271304328,7124565292785038455,16099110884385440907,7497113052649012322,1842301587845855334,13297549560859457579,802523699002417282,9816504899566330038,11029800997936107035,13296890043938799793,63532771444365329,2560449644930149874,2500397958397561650,7113483499403917442,6873302161027393547,3510133707908787702,8277382104040746483,131293641386885121,2486587877470953245,3111568659312017544,7124581752838682032,1953219989423402489,8277448087219396437,9707569136359910898,8277335281094070290,6032971195989322503,13072637680216795989,17548045007844717910,13428171542701184813,13148883936539381233,2157290320964225952,15122948679724621771,6968770029774050743,689105871183573727,5772269314240280603,13579161804318292373,7743015584685051473,12296928869506315959,12856623745858368223,16627134653638153094,17323958934911781200,17562163564573488941,6155108653562914605,7735373155544774325,3131461285700138615,589396183184619386,16101128119581588087,3347911161800995202,3132016243696121643,4048163406135131003,3117812765023742827,6572256185616097155,3310911158779675359,3641172831629353320,8482577755765575715,17468187718489125046,16088624069089396781,7469270493870339408,2534949532441229067,6357323055839]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_11 : List (List Nat) := [[w7,w41,w1,w2,w3,w0,w4],[w41,w1,w2,w5,w3,w0],[w230,w1,w2,w3,w0,w4],[w8,w18,w2,w3,w0,w4],[w8,w1,w2,w5,w45,w0],[w8,w1,w2,w3,w123,w0,w4],[w91,w8,w1,w2,w3,w0,w4],[w8,w1,w2,w3,w50,w0],[w8,w1,w2,w3,w45,w6,w0],[w52,w8,w1,w2,w5,w0],[w52,w8,w1,w2,w3,w6,w0],[w311,w1,w2,w3,w0,w4],[w8,w1,w2,w137,w3,w0,w4],[w8,w1,w2,w5,w3,w0,w49],[w8,w1,w2,w3,w6,w0,w49],[w8,w1,w2,w3,w0,w81],[w233,w1,w2,w3,w0,w4],[w8,w121,w2,w3,w0,w4],[w8,w1,w104,w2,w3,w0,w4],[w37,w8,w1,w2,w5,w3,w0],[w37,w8,w1,w2,w3,w6,w0],[w1,w2,w11,w3,w118,w0,w4],[w1,w2,w3,w118,w0,w4],[w197,w1,w2,w11,w3,w0,w4],[w8,w2,w11,w3,w57,w0,w4],[w60,w8,w2,w11,w3,w0,w4],[w60,w8,w2,w3,w0,w4],[w7,w8,w1,w2,w11,w0,w4],[w8,w1,w2,w23,w11,w3,w0],[w8,w1,w2,w23,w3,w0],[w8,w1,w2,w11,w0,w20,w4],[w8,w1,w2,w11,w5,w3,w0],[w8,w1,w2,w11,w3,w6,w0],[w188,w1,w2,w3,w0,w4],[w8,w1,w2,w5,w0,w20],[w8,w1,w2,w3,w6,w0,w20],[w8,w1,w2,w3,w0,w31],[w7,w98,w1,w2,w3,w0,w4],[w98,w1,w2,w3,w0,w4],[w7,w166,w1,w2,w3,w0,w4],[w7,w8,w1,w15,w3,w0,w4],[w8,w1,w15,w3,w0,w4],[w7,w8,w1,w54,w3,w0,w4],[w7,w8,w1,w2,w3,w0,w27],[w8,w1,w2,w3,w0,w27],[w7,w46,w8,w1,w2,w0,w4],[w7,w8,w1,w2,w5,w3,w0],[w7,w8,w1,w2,w5,w0],[w7,w8,w1,w2,w3,w6,w0],[w235,w1,w2,w3,w0,w4],[w8,w82,w2,w3,w0,w4],[w8,w1,w2,w3,w78,w0],[w46,w8,w1,w2,w3,w6,w0],[w8,w1,w2,w5,w3,w30,w0],[w8,w2,w5,w3,w25,w0],[w47,w8,w2,w5,w3,w0],[w8,w1,w2,w5,w3,w90,w0],[w136,w8,w1,w2,w5,w3,w0],[w8,w1,w2,w23,w5,w3,w0],[w8,w1,w2,w5,w3,w0,w14],[w22,w8,w1,w2,w5,w3,w0],[w17,w8,w1,w2,w5,w3,w0],[w17,w8,w1,w2,w3,w0],[w8,w1,w2,w3,w6,w0,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_11 : LevelN true s15_T 6 s15_d_6_11 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 1031 [4951065504476242655,16275896438444187448,8954343729095958339,6233790245251506077,6248375677892439541,9812768810249331167,9430458652266496735,13215366753812047534,11723346686071474976,12080756086586055313,10583177757489279143,231731379601241778,10489186661834651319,16068906340033013671,3772965410584310930,3314563095133073411,16094582504358024,8888994087529664763,17375646485610422016,17987959770642475309,7252965367321229613,18427065453118697542,11653936510645544749,6382409264773307131,10583270639137886943,2162971672466501110,18100886624473451929,15403946480271786719,9274994563236861600,8606828665655470131,12856555576200166010,10583270324960098340,13428622013870190074,13790830803072563123,11653937301832470961,7608437778547446495,802216341834262027,3312044114001205649,2383168395237878777,2644293622684453265,6190529678640392264,17955277512659623680,2495802938600120149,13117738391715422943,3039354303911835744,10454740544515318495,1654710808638069099,9825488287445387301,2788128022978994911,1237129804497131793,10861454005005594096,17304793096147608287,11736251083879561773,12857752944415793050,3310446369898960309,5628919881587880203,17632401556176422607,12889085541364195110,374737352021192181,6242798230375025115,4441358051091603280,795847846714717081,1842131687546430258,16068961315614482491,17308230861593163698,12889028011734785868,945197026389450502,54267062879826655,4286070001116541663,4950779818330600159,3976097955369399040,3679660995215732895,2202281868776177683,3312463165373754866,9455319950565151179,16072902021708063538,16072902777964510642,12889162233019596722,2030544055883194250,5234988902535847812,15577372431662374788,4336397631705297386,16073612118090182927,13436695294352881090,17908496708517244407,12857504904773573677,13264840297031894453,3593691020968792497,10434195685029163960,14042004572786601465,14042045186002660857,16072153959105269971,14042060820997127346,14178140163886936064,10970484849782261,3310202068559747931,16072435433455411011,18357480389505957314,14041972197113723949,10603426561195165893,2462100319134681913,2102610116900657432,2383163635578006379,3310156458687535377,1383470625679174445,11664042922188286763,16126224423281793284,16072706248850887122,1370452043358927730,6455153984097310387,3310151634914345695,16108019023967608669,22618087297604802,5993717915160466143,15865600968105169631,8864566828361052228,890918811592885700,12478894559976870623,10442772199437950725,13672278501948851536,17785523746258656569,15194888641928421244,14671370758859337212,7646545629911961497,17992689658185114079,7740303821445774381,156481813]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_12 : List (List Nat) := [[w8,w114,w1,w2,w3,w6,w0],[w8,w2,w3,w6,w0,w77],[w105,w8,w1,w2,w3,w6,w0],[w105,w8,w2,w3,w6,w0],[w8,w1,w2,w3,w6,w0,w154],[w153,w8,w1,w2,w3,w6,w0],[w8,w1,w2,w23,w3,w6,w0],[w8,w1,w2,w3,w6,w0,w88],[w24,w8,w1,w2,w3,w6,w0],[w24,w8,w1,w2,w3,w0],[w210,w8,w1,w2,w3,w6,w0],[w1,w2,w3,w0,w100,w4],[w109,w1,w2,w3,w0,w4],[w99,w1,w2,w3,w0,w4],[w18,w1,w2,w5,w0,w4],[w18,w1,w2,w3,w6,w0,w4],[w9,w18,w1,w2,w3,w0,w4],[w18,w2,w3,w0,w100,w4],[w109,w18,w2,w3,w0,w4],[w99,w18,w2,w3,w0,w4],[w18,w2,w5,w0,w4],[w18,w2,w3,w6,w0,w4],[w9,w18,w2,w3,w0,w4],[w178,w2,w3,w6,w0,w4],[w9,w178,w2,w3,w0,w4],[w1,w2,w5,w25,w45,w0,w4],[w85,w1,w2,w5,w45,w0,w4],[w1,w2,w23,w5,w45,w0,w4],[w1,w2,w5,w45,w0,w14,w4],[w22,w1,w2,w5,w45,w0,w4],[w17,w1,w2,w5,w45,w0,w4],[w91,w1,w2,w5,w0,w4],[w1,w2,w5,w45,w6,w0],[w1,w2,w3,w123,w507,w0,w4],[w1,w2,w3,w112,w0,w4],[w355,w1,w2,w3,w123,w0,w4],[w355,w1,w2,w3,w0,w4],[w9,w1,w2,w3,w123,w0,w4],[w91,w1,w508,w2,w3,w0,w4],[w179,w1,w2,w3,w0,w4],[w1,w2,w3,w0,w310,w4],[w200,w1,w2,w3,w50,w0,w4],[w1,w2,w3,w112,w50,w0,w4],[w1,w2,w3,w0,w238,w4],[w179,w1,w2,w3,w50,w0,w4],[w176,w1,w2,w3,w0,w4],[w1,w2,w3,w50,w6,w0],[w9,w1,w2,w3,w50,w0],[w1,w2,w3,w50,w320,w0],[w200,w1,w2,w3,w50,w0],[w1,w2,w3,w112,w50,w0],[w1,w2,w3,w50,w0,w238],[w179,w1,w2,w3,w50,w0],[w176,w1,w2,w3,w50,w0],[w189,w1,w2,w3,w0,w4],[w9,w1,w2,w3,w45,w6,w0],[w9,w1,w2,w3,w201,w0,w4],[w1,w2,w3,w201,w0,w4],[w52,w1,w2,w5,w25,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_12 : LevelN true s15_T 6 s15_d_6_12 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 1149 [5860745440398651707,13065997856342907166,6141849211236496723,4255389235561960373,12890110640159324757,16347890241570529191,3313717914304851444,16347873507741716318,9092191181653028342,30664158293974924,13172921355368324881,7124594752337852829,15721489827410944498,16347879378961879775,7016997115327790523,6967544411886129585,266595423462598155,1348295483379628817,3112834015423063569,3106607292954120482,11055050531485188113,12876410500197430881,7715099497865589169,14124193049841958929,4629868643206280267,17298095206833188910,1110981957186001437,2183054194254458887,4256683065404765035,1283212393714004657,3311909973582214935,7023100952360907039,17501389328447815348,5705481556604305197,787402489282251501,3310445202072892160,7740437812162518895,7224566821540197087,17343131212583487082,17777603230890532909,3247446272861392685,17500722013759644378,7666330193526468094,3312041227775588166,7715034695412575135,17441212151237905,4921242825728974592,3310162416093904368,12713932987585917023,13573369644542082550,17655200431232713695,13187629810080505917,16073842705275352758,16100137753007560707,7213712188030123762,4085540854197267556,13310111481924727691,13191020838338868920,16113947574448027318,11188186561494915570,12882832467184818995,13173014476807337678,13331745180655466190,7234001058461872374,12699576272011441035,5072225958555939301,16094461951087424411,18158001256677071619,16090030167107286196,279030560278383619,17706391234309540675,4286076334745337917,5408545935875507167,13169936943959588340,15421415269355177141,12682721352534277628,11041475516870999107,12989605279140461627,12912123456140287555,16108002774411170739,15623497004669777667,8902803431440009398,10025362406699381627,12948890251551279931,3521569859618121655,9275269767561293305,3110838413722094347,9274706796513243833,10573240137466603571,1306381454343053610,795871259918736139,12831337743253561784,4051094199812566515,11718680808476195723,12831338885899467451,16263504933427743584,5073616787894025136,3108084839582739499,13333763402786081553,11037023831558632242,15695810592297936427,13473544523437226937,7116684911923578447,13482400401076434491,14298564533876849531,7381046544091952198,3151318159705451563,11981347098280573610,18060282246077284358,4466362552430575933,11543575107267705697,12111270093959069626,16109725443266685627,16087207512507132435,13309134399502436627,1431879406803041784,7276598441448390140,16121540537009077348,18157295158191438867,12914551622530952010,1432069619110198777,18427527708167355323,7380191059763781949,14901200826855539899,11358427886450174910,2095263506027617723,13261758838667784482,10644569137007394992,4294514244357112761,12818285862357535518,4465604762027507185,1813808523373128624,832803942820786706,16098563937943810232,1432122252841889827,4017127628876221951]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_13 : List (List Nat) := [[w52,w1,w2,w5,w0,w14,w4],[w17,w52,w1,w2,w5,w0,w4],[w52,w1,w2,w5,w6,w0],[w9,w52,w1,w2,w3,w6,w0],[w321,w1,w2,w3,w0,w4],[w159,w1,w2,w3,w6,w0,w4],[w9,w159,w1,w2,w3,w0,w4],[w257,w1,w2,w11,w3,w0,w4],[w7,w257,w1,w2,w3,w0,w4],[w1,w2,w23,w3,w0,w49,w4],[w44,w1,w2,w3,w0,w49,w4],[w1,w2,w11,w3,w0,w81,w4],[w7,w1,w2,w137,w0,w4],[w1,w2,w231,w3,w0,w4],[w1,w2,w137,w3,w6,w0,w4],[w9,w1,w2,w137,w3,w0,w4],[w17,w1,w2,w3,w0,w49,w4],[w232,w1,w2,w5,w3,w0,w4],[w232,w1,w2,w3,w0,w4],[w1,w2,w5,w3,w6,w0,w49],[w1,w2,w5,w3,w0,w81],[w1,w2,w33,w3,w0,w49,w4],[w9,w1,w2,w3,w0,w81],[w509,w1,w2,w3,w0,w81,w4],[w1,w2,w231,w3,w0,w81,w4],[w312,w1,w2,w3,w0,w4],[w1,w258,w2,w11,w3,w0,w4],[w7,w1,w258,w2,w3,w0,w4],[w316,w1,w2,w3,w0,w4],[w121,w1,w2,w3,w6,w0,w4],[w9,w121,w1,w2,w3,w0,w4],[w1,w239,w2,w3,w0,w4],[w1,w104,w2,w11,w0,w4],[w1,w104,w2,w5,w0,w4],[w1,w104,w2,w3,w6,w0,w4],[w9,w1,w104,w2,w3,w0,w4],[w510,w1,w2,w68,w3,w0,w4],[w1,w239,w2,w68,w3,w0,w4],[w322,w1,w2,w3,w0,w4],[w1,w2,w68,w11,w3,w0,w4],[w7,w1,w2,w68,w3,w0,w4],[w1,w2,w68,w5,w3,w0],[w1,w2,w68,w3,w6,w0],[w44,w37,w1,w2,w3,w0,w4],[w22,w37,w1,w2,w3,w0,w4],[w37,w1,w2,w3,w0,w27,w4],[w7,w37,w1,w2,w5,w0,w4],[w1,w2,w5,w3,w240,w0,w4],[w1,w2,w3,w240,w0,w4],[w37,w1,w2,w3,w0,w14,w4],[w37,w1,w2,w5,w3,w6,w0],[w24,w37,w1,w2,w3,w0,w4],[w37,w1,w2,w33,w3,w0,w4],[w1,w259,w2,w11,w3,w0,w4],[w7,w1,w259,w2,w3,w0,w4],[w1,w2,w3,w0,w511,w4],[w512,w1,w2,w3,w0,w4],[w1,w2,w11,w3,w0,w147,w4],[w1,w2,w513,w3,w0,w4],[w514,w1,w2,w3,w0,w4],[w7,w1,w140,w2,w3,w0,w4],[w1,w2,w11,w3,w515,w0,w4],[w7,w83,w1,w2,w11,w0,w4],[w7,w516,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_13 : LevelN true s15_T 6 s15_d_6_13 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 819 [3797795836765639739,14461560683333929851,18103128289118472606,17375977198604553723,1843861257887359549,13236645759679859558,16068862622006186279,16111542004109194019,8177218292976546595,11581605968344954721,7585413808927418916,16103545467710881268,4855080734476157987,6566566339891441668,9562468068798206687,5224427023869458507,2052309598047060859,13141698472738109750,795777698451835792,16124309420421388600,13023518129936186514,14467729912312906676,13372511889046943176,4272568484039341239,2584865407550338227,17415901764728178101,13372888691194417725,9562465527283153809,795877533064827425,3313442720873485496,8506070737157929177,10824484904180531618,2484583124309511017,7718657320353390971,8151002925128946955,9374156248939799263,9684510560590370834,4488694105248151563,7136857703315780511,25759660216042292,4952909219933150122,5432671098828659094,6589397324097143908,17620678740223396667,8890589757496128061,5420001509836300961,9684059373581126587,13157658395785300747,8893405452894438580,9779139066644380427,12843690689992045716,13157630647706405740,7786244077859333828,13237288437804316214,14105188537115783860,7111947130164127058,835015575701760811,13556924679823391593,8960926610605434807,11690770363655960231,4464676592363572724,5430278556058967986,7593269131370766625,4464080090180553577,2584797247309930450,2584937792310337358,7226555832811967639,8892276934645756086,8514664547813648539,1240824897142401698,827274410093273521,12759545512377846651,51334780853664151,13020214083586166835,3798704970693480980,797736937847341926,3912355988668900939,8884338608774419555,13021607899795180363,71]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_14 : List (List Nat) := [[w1,w227,w11,w3,w0,w4],[w124,w2,w3,w57,w0,w4],[w1,w2,w3,w57,w157,w0,w4],[w356,w1,w2,w3,w57,w0,w4],[w7,w1,w2,w11,w57,w0,w4],[w7,w1,w2,w3,w57,w0,w4],[w1,w2,w23,w3,w57,w0,w4],[w44,w1,w2,w3,w57,w0,w4],[w1,w2,w11,w57,w0,w20,w4],[w1,w2,w11,w3,w324,w0,w4],[w1,w2,w11,w3,w57,w0,w4],[w1,w2,w11,w3,w67,w0,w4],[w1,w2,w11,w3,w67,w0],[w60,w161,w2,w3,w0,w4],[w7,w60,w1,w2,w11,w0,w4],[w7,w60,w1,w2,w0,w4],[w60,w1,w2,w23,w3,w0,w4],[w60,w44,w1,w2,w3,w0,w4],[w1,w2,w3,w67,w0,w4],[w1,w2,w3,w67,w0],[w60,w1,w2,w3,w6,w0,w4],[w9,w60,w1,w2,w3,w0,w4],[w161,w1,w2,w3,w157,w0,w4],[w517,w1,w2,w11,w3,w0,w4],[w7,w1,w2,w11,w157,w0,w4],[w1,w2,w23,w3,w157,w0,w4],[w44,w1,w2,w3,w157,w0,w4],[w1,w2,w11,w3,w241,w0,w4],[w1,w518,w2,w11,w3,w0,w4],[w1,w39,w2,w11,w3,w0,w4],[w1,w15,w11,w3,w0,w4],[w7,w1,w39,w2,w11,w0,w4],[w7,w61,w1,w2,w11,w0,w4],[w7,w1,w2,w15,w11,w0,w4],[w7,w1,w15,w11,w0,w4],[w7,w1,w54,w11,w0,w4],[w7,w1,w2,w23,w0,w4],[w7,w44,w1,w2,w0,w4],[w7,w1,w39,w2,w3,w0,w4],[w7,w1,w15,w3,w0,w4],[w7,w1,w2,w11,w0,w4],[w1,w2,w11,w3,w234,w0,w4],[w24,w1,w2,w11,w0,w4],[w17,w1,w2,w11,w3,w4],[w44,w1,w2,w23,w3,w0],[w1,w2,w23,w3,w234,w0,w4],[w177,w1,w2,w23,w3,w0,w4],[w1,w2,w23,w3,w519,w0,w4],[w24,w1,w2,w23,w0,w4],[w17,w1,w2,w23,w3,w4],[w1,w2,w23,w0,w20,w4],[w44,w1,w2,w11,w0,w20,w4],[w520,w44,w1,w2,w3,w0,w4],[w197,w44,w1,w2,w3,w0,w4],[w521,w44,w1,w2,w3,w0,w4],[w44,w1,w2,w0,w20,w4],[w44,w1,w2,w5,w3,w0],[w44,w1,w2,w3,w6,w0],[w84,w1,w2,w11,w0,w4],[w84,w1,w2,w0,w4],[w1,w2,w11,w3,w25,w0,w4],[w1,w2,w11,w3,w0,w14,w4],[w1,w2,w11,w3,w14,w4],[w1,w2,w11,w5,w3,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_14 : LevelN true s15_T 6 s15_d_6_14 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 671 [13135593846026926081,576561386474178660,16081807966128573936,16094460648598925363,2242805148323807808,9449421883283873827,2409244843104399875,17306026268741871888,3692376757374042941,6697581314268066080,4102796948080126827,9456979170299623674,17429092452265276879,12249812143322460989,17704032215584923400,18064117591851430717,3737706229462512445,3310193007994813941,18060243202412492186,7151141930698654525,6968769697300418907,2163192228942643690,13165115583427715627,17717335403730779638,3737824839481721661,12771696141462222527,9867882929344622066,7265218763807776530,8891348254491598251,5213783249937566534,4801598151762620601,18016689002697329426,9532823419142939453,17619353077167129668,3464123756279112765,9531338956570752576,811853390732245083,2199366598244825156,13270844141757016969,3460371672075711285,8305727406248999043,9274119460302594952,9530888421287625796,6594167069660624004,4072110825502484520,10205965290785601667,3135362078005037099,13092783159210522675,3110730054059628277,12832714328984384136,4917352118714719477,4465462725948476264,9418636692800101188,412229436184210187,1020992401263735728,12950245532072402747,6585175190465166835,17343766077203799825,13120179750936998973,17560294381954740229,4268052537079985197,9914033086450582613,6384744444326426675,11050576793533526453,16069937682826049579,2180511542228485171,16070606946100259635,17429808245836216643,2183194545418384445,5022321741405028784,17953635215571888990,6621485468338410557,8949597555392481411,4486675066405370203]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_15 : List (List Nat) := [[w1,w2,w11,w3,w0,w77,w4],[w1,w35,w2,w11,w3,w0,w4],[w1,w2,w11,w3,w522,w0,w4],[w326,w1,w2,w3,w0,w4],[w134,w1,w2,w5,w0,w4],[w134,w1,w2,w3,w6,w0,w4],[w9,w134,w1,w2,w3,w0,w4],[w1,w2,w5,w25,w0,w20,w4],[w85,w1,w2,w5,w0,w20,w4],[w1,w2,w23,w5,w0,w20,w4],[w17,w1,w2,w5,w0,w20,w4],[w17,w1,w2,w0,w20,w4],[w1,w2,w5,w6,w0,w20],[w1,w2,w3,w6,w0,w31],[w1,w35,w2,w3,w0,w20,w4],[w1,w2,w33,w0,w20,w4],[w9,w1,w2,w3,w0,w31],[w242,w1,w2,w3,w0,w31,w4],[w1,w2,w3,w0,w31,w523],[w242,w1,w2,w3,w0,w31],[w1,w2,w3,w0,w31,w14],[w22,w1,w2,w3,w0,w31],[w7,w1,w524,w3,w0,w4],[w7,w1,w2,w3,w0,w202],[w180,w39,w2,w3,w0,w4],[w180,w1,w54,w3,w0,w4],[w7,w1,w39,w15,w3,w0,w4],[w1,w39,w2,w15,w3,w0,w4],[w1,w39,w15,w3,w0,w4],[w357,w1,w39,w2,w3,w0,w4],[w7,w1,w39,w54,w3,w0,w4],[w22,w1,w39,w2,w3,w0,w4],[w1,w39,w2,w3,w0,w27,w4],[w7,w10,w1,w39,w2,w0,w4],[w7,w1,w244,w2,w3,w0,w4],[w7,w46,w1,w39,w2,w0,w4],[w7,w1,w39,w2,w5,w0,w4],[w7,w79,w1,w39,w2,w0,w4],[w7,w1,w525,w3,w0,w4],[w120,w61,w2,w3,w0,w4],[w120,w1,w2,w15,w3,w0,w4],[w120,w1,w15,w3,w0,w4],[w7,w61,w1,w15,w3,w0,w4],[w7,w61,w1,w54,w3,w0,w4],[w61,w1,w54,w3,w0,w4],[w22,w61,w1,w2,w3,w0,w4],[w61,w1,w2,w3,w0,w27,w4],[w7,w135,w1,w2,w3,w0,w4],[w7,w61,w1,w2,w5,w0,w4],[w135,w1,w2,w3,w0,w4],[w61,w1,w2,w5,w0,w4],[w61,w1,w2,w3,w6,w0,w4],[w9,w61,w1,w2,w3,w0,w4],[w22,w1,w2,w15,w3,w0,w4],[w1,w2,w15,w3,w0,w27,w4],[w7,w142,w1,w2,w3,w0,w4],[w7,w1,w2,w122,w3,w0,w4],[w7,w1,w2,w15,w5,w0,w4],[w22,w1,w15,w3,w0,w4],[w1,w15,w3,w0,w27,w4],[w7,w329,w1,w15,w3,w0,w4],[w7,w142,w1,w15,w3,w0,w4],[w7,w1,w122,w15,w3,w0,w4],[w7,w46,w1,w15,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_15 : LevelN true s15_T 6 s15_d_6_15 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 936 [17442515982409172148,6968081495239131784,12759290497645879478,231566305126256915,10377331630996212676,4611750895315534857,12788864405546595124,16074385369295204883,16076579544373727827,226039733077012819,12993974885477642323,16105913177288848057,3716508605173511507,16407373972665196347,4261880734638886129,13066032389285493572,10057650345938707388,13021115183712371632,12745666004929166136,6043579117150124739,6364676042360348470,10754018916786182912,16085466005496343323,123941207023925843,11176583091764638900,13344363130742526943,1284435815800969459,4877463267690274848,12682219268713264187,4259063109675662019,3459973200299622427,717043067975360307,16640062710029083,121733705295323195,13958841848694592479,12817731364135836474,16518637544932049331,4733534660246641435,4255369094435025332,12754217994158717535,13258606147579307588,1153211775810820998,645490237892110984,576469549932001280,1958504416407862768,16082909374544086352,13262673777160389219,4465222847848332789,821419188026640420,12341619944417364139,5072279527180962488,5369604975813288927,18099399261109346212,17898395043038905311,15958649607129241149,7196588387112010719,655473537731639418,6214387116969180658,16093444209663574919,8520243575931833187,7196486551671235551,16094595706733715288,3052092242834424002,1030058464432768930,5440599830055728472,9705257783269777160,16105791319663658596,13511283251984855155,4890728333054805432,9820284287479306403,4933768711363219640,15092652497689710071,4464674380403215837,11231310304366681383,13002982131777607864,10860526424941073845,3478817366915407778,7721208211854278136,7439372295840456555,13141698401813599664,1418935265226928896,30248930411353777,8349402786956333131,30218979372972808,4465637043182597087,1969083754428316535,7370905216820395505,8349502806864316340,11676448644338238908,834440018809539446,8349464478679818171,4960501665967131470,16138435927847367647,9777741262125301891,1985579321807870856,13471143851480692152,7213691236647100325,6594314071389232996,13274428027242394756,9559032809335243701,9994643374507179508,5236424652447675556,16087335623408184392,8520236016789992579,13007709930985219099,3]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_16 : List (List Nat) := [[w7,w1,w15,w5,w0,w4],[w7,w79,w1,w15,w0,w4],[w1,w15,w5,w3,w0,w4],[w1,w15,w5,w0,w4],[w79,w1,w15,w0,w4],[w1,w15,w3,w6,w0,w4],[w9,w1,w15,w3,w0,w4],[w7,w1,w526,w2,w3,w0,w4],[w22,w1,w54,w3,w0,w4],[w1,w54,w3,w0,w27,w4],[w7,w1,w54,w5,w0,w4],[w7,w1,w43,w2,w3,w0,w4],[w7,w43,w2,w3,w0,w4],[w7,w71,w2,w3,w0,w4],[w7,w1,w72,w3,w0,w4],[w7,w1,w2,w33,w0,w4],[w7,w1,w2,w3,w14,w4],[w22,w1,w2,w3,w0,w27],[w22,w1,w43,w2,w3,w0,w4],[w22,w43,w2,w3,w0,w4],[w43,w2,w3,w0,w4],[w22,w71,w1,w2,w3,w0,w4],[w22,w71,w2,w3,w0,w4],[w71,w2,w3,w0,w4],[w22,w1,w2,w72,w3,w0,w4],[w22,w1,w72,w3,w0,w4],[w22,w1,w245,w3,w0,w4],[w22,w1,w2,w33,w0,w4],[w22,w1,w2,w3,w14,w4],[w22,w1,w2,w3,w6,w0],[w7,w1,w2,w5,w0,w27],[w527,w1,w2,w3,w0,w27,w4],[w166,w1,w2,w3,w0,w27,w4],[w528,w1,w2,w3,w0,w27,w4],[w1,w2,w5,w3,w0,w27],[w9,w1,w2,w3,w0,w27],[w7,w84,w1,w2,w0,w4],[w7,w82,w1,w2,w0,w4],[w7,w1,w2,w78,w0,w4],[w7,w1,w2,w3,w25,w0,w4],[w7,w17,w1,w2,w3,w0,w4],[w7,w17,w1,w2,w3,w4],[w7,w1,w2,w5,w3,w6,w0],[w7,w1,w2,w5,w25,w0,w4],[w7,w47,w1,w2,w5,w0,w4],[w7,w47,w1,w2,w0,w4],[w7,w1,w2,w5,w90,w0,w4],[w7,w1,w2,w5,w14,w4],[w7,w17,w1,w2,w5,w0,w4],[w7,w17,w1,w2,w5,w4],[w7,w17,w1,w2,w0,w4],[w7,w1,w2,w5,w6,w0],[w7,w529,w1,w2,w0,w4],[w7,w358,w1,w2,w0,w4],[w7,w1,w2,w208,w0,w4],[w7,w1,w35,w2,w3,w0,w4],[w199,w1,w2,w3,w0,w4],[w82,w1,w2,w3,w6,w0,w4],[w9,w82,w1,w2,w3,w0,w4],[w1,w2,w3,w78,w313,w0,w4],[w530,w1,w2,w3,w78,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_16 : LevelN true s15_T 6 s15_d_6_16 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 1062 [1119289942653419000,13294924873093908609,3183470693924224501,4270603804198863839,14941701381591161691,5022740346285268556,9532020791650714715,4951227736225144667,8664354055201547444,9502388815948957764,9502467415737091512,14718571977692186057,5489308570699758517,14678554672335930552,4465384471810258107,13527608481958610088,14924449489170444559,13524608559948739516,13525349701718905083,16085506766648615867,17619352446034134466,12948899528680638525,16114367356509207483,9532127435112430723,3079070279603523099,9761420493719669540,1222385179955515615,12804216187235973256,16094587123068170693,9351078872360203970,9345449143347741828,1043581414784884616,13728061866435642440,12989428645670694389,17407120043428447667,4746670328822363965,4465445972039861121,1983984587478654903,16105034854999348616,1274999971863101761,16109954178723905792,9224982183586860419,4952422901805514752,13511050361226085990,9821085132244354488,25764313603509123,3688027745120958595,14418623807575558939,16105349136489591687,4463547614381342595,9345452734896519193,4465100493762936306,10655386667891685624,9824952182747662098,9264994442542614647,16645583643430109663,6238575299107756937,8736414290902192670,2491580782294829496,9889334276360153736,1969231889592072328,12804778141883949339,11580661789066391990,9991382643473202680,2159576634028985196,10655384190836218724,9347371001639943671,13261762254475806811,16724991986154101633,6881944293120979380,2169422838615826879,13905639768420195291,16106407046151518767,6594310989846281587,12948755494293659483,6596466227994156837,4463267022716157425,6164170775457019591,9337051761816651915,10978535898367089560,13266227371361689497,2160425552884502961,14284837696459356564,3595095425660174363,4259895089963446707,12325617564853198651,309785060413808180,3725519484881858603,4948380615226667955,7511423785341498040,9985570391816376967,9491481133192181939,13273017789600142303,2055961355470253557,9745213119281154331,14042216207719433183,17308940149619645196,17301209022247984173,12889557486430910013,1099686452997062706,16736301228778814720,3311747318877291313,6573948702369217772,9634092029469545439,9485671005493124923,18171450232365660990,6070274726427122637,16085507153295248955,4293968886622236882,12950544603634982797,3694151458944694979,5022417063950671675,412179640511847219,5021560871626059867,4899973101910711044,9976562952560818227,18128078493211029650,821356323952702493,16069372520807736114,12777112013665995923,15194911062246789810,11808177484437118770,89143810908544021,8211]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_17 : List (List Nat) := [[w1,w2,w23,w3,w78,w0,w4],[w1,w2,w3,w78,w6,w0],[w46,w1,w2,w3,w0,w77,w4],[w24,w46,w1,w2,w0,w4],[w46,w1,w35,w2,w3,w0,w4],[w1,w129,w5,w3,w0,w4],[w1,w2,w5,w3,w0,w246,w4],[w168,w1,w2,w5,w3,w0,w4],[w113,w2,w3,w25,w0,w4],[w113,w1,w2,w3,w0,w14,w4],[w17,w113,w1,w2,w3,w0,w4],[w113,w1,w2,w5,w3,w6,w0],[w1,w2,w3,w25,w90,w0,w4],[w136,w1,w2,w3,w25,w0,w4],[w1,w2,w23,w3,w25,w0,w4],[w1,w2,w3,w25,w0,w14,w4],[w22,w1,w2,w3,w25,w0,w4],[w17,w1,w2,w3,w25,w0,w4],[w1,w2,w5,w3,w247,w0,w4],[w167,w1,w2,w5,w3,w0,w4],[w1,w2,w5,w3,w25,w6,w0],[w1,w2,w3,w247,w0,w4],[w167,w1,w2,w3,w0,w4],[w1,w2,w3,w25,w6,w0],[w1,w2,w5,w3,w0,w198,w4],[w1,w2,w5,w3,w248,w0,w4],[w47,w85,w2,w3,w0,w4],[w47,w1,w2,w23,w3,w0,w4],[w47,w1,w2,w3,w0,w14,w4],[w22,w47,w1,w2,w3,w0,w4],[w47,w17,w1,w2,w3,w0,w4],[w47,w1,w2,w5,w3,w6,w0],[w1,w2,w3,w0,w198,w4],[w1,w2,w3,w248,w0,w4],[w1,w2,w5,w3,w0,w192,w4],[w1,w204,w2,w5,w3,w0,w4],[w85,w1,w2,w3,w90,w0,w4],[w85,w1,w2,w3,w0,w14,w4],[w17,w85,w1,w2,w3,w0,w4],[w85,w1,w2,w5,w3,w6,w0],[w1,w2,w23,w3,w90,w0,w4],[w1,w2,w3,w90,w0,w14,w4],[w22,w1,w2,w3,w90,w0,w4],[w17,w1,w2,w3,w90,w0,w4],[w1,w2,w5,w3,w331,w0,w4],[w332,w1,w2,w5,w3,w0,w4],[w1,w2,w5,w3,w90,w6,w0],[w1,w2,w5,w3,w0,w333,w4],[w1,w2,w334,w5,w3,w0,w4],[w136,w1,w2,w3,w0,w14,w4],[w17,w136,w1,w2,w3,w0,w4],[w136,w1,w2,w5,w3,w6,w0],[w1,w2,w23,w3,w0,w14,w4],[w1,w2,w23,w3,w14,w4],[w1,w2,w23,w5,w3,w6,w0],[w17,w1,w2,w3,w0,w14,w4],[w1,w2,w5,w3,w6,w0,w14],[w1,w2,w5,w3,w6,w14],[w1,w2,w5,w3,w0,w31,w14],[w335,w1,w2,w3,w0,w14,w4],[w243,w1,w2,w3,w0,w14,w4],[w336,w1,w2,w3,w0,w14,w4],[w1,w2,w3,w6,w0,w14],[w1,w2,w3,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_17 : LevelN true s15_T 6 s15_d_6_17 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 774 [4807209831872706875,13344925128445344148,16109992567392482192,3115166334025947043,4463827215317287903,2653428575963416650,4081351824155976671,5417268508167632897,11808298039069664438,17329860162409979786,4047365753683036733,5958740131515612661,17908597607418433363,3317362779898313277,18109231653397937653,8983060529677201493,4463132367938302943,16073906565339369547,4464772860842462371,4463097183820046298,821422830158614331,15194899381566173696,17853309085464346101,555032512462285629,16112540225250390053,16091398942228187795,16126171173284001490,9451766156756028339,3312601178265115065,17661778510632393597,14536280356352361866,9658920144018215692,1275048751917048707,11048775207799711243,5886857969364259257,6679927993681270981,13059125661608415711,16076526070976677201,9622375151580646835,5807585796918296050,12961166602757256159,9030151953417367567,17853696220856261500,14114000461028724765,12988627209357090560,12879648280267557305,2035060548286110172,882125342078504843,13448787642822013201,216180092339007920,13117681769867620627,12682192282979445344,1274668896416895234,4463788700370221099,17908722810599092731,12961110150233734205,17677389259088870900,4463845543227710525,7231723223117661500,13132978940771863404,12160808918152346720,12999089998544968774,4463269852745580018,9274183465107139436,10204098964077721987,9830385600715546436,12411348498466779572,12917082053875127956,4466686564760062279,12411344736965084364,4466660294212174815,6596467149423950044,14114149865232126687,2107113453881474559,17023035655874878299,3260034569845053499,3260027506918366109,12961143389897166395,3467196410243071479,16139911770315506143,12948169848113724611,16126260084629847539,2107110361401635539,15267091427125599515,15546510842116384707,6652906666120557073,17883595577874298379,1526141594440425400,4467047321537608789,4259063405154606052,288001661008022555,4746790693295046652,17560581492659592703,4463544095907745085,14543213067198463069,13746076147948564927,14105205527035233203,11353584]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_18 : List (List Nat) := [[w43,w2,w5,w3,w0,w4],[w71,w2,w5,w3,w0,w4],[w1,w72,w5,w3,w0,w4],[w22,w17,w1,w2,w3,w0,w4],[w22,w17,w1,w2,w3,w4],[w22,w1,w2,w5,w3,w6,w0],[w17,w1,w2,w5,w3,w6,w0],[w17,w1,w2,w5,w3,w6],[w17,w1,w314,w2,w3,w0,w4],[w17,w315,w1,w2,w3,w0,w4],[w17,w1,w2,w531,w3,w0,w4],[w114,w1,w2,w5,w3,w6,w0],[w1,w2,w5,w3,w6,w0,w77],[w1,w2,w5,w3,w0,w77],[w105,w1,w2,w5,w3,w6,w0],[w58,w1,w2,w5,w3,w6,w0],[w1,w2,w5,w3,w6,w0,w154],[w153,w1,w2,w5,w3,w6,w0],[w1,w2,w5,w3,w6,w0,w31],[w1,w2,w5,w6,w0,w88],[w24,w1,w2,w5,w3,w6,w0],[w24,w1,w2,w5,w6,w0],[w1,w2,w3,w0,w532,w4],[w533,w1,w2,w3,w0,w4],[w534,w1,w2,w3,w0,w207,w4],[w1,w2,w208,w3,w535,w0,w4],[w1,w144,w3,w6,w0,w4],[w337,w1,w2,w3,w6,w0,w4],[w114,w2,w3,w0,w77,w4],[w24,w114,w1,w2,w3,w0,w4],[w153,w1,w2,w3,w0,w77,w4],[w249,w1,w3,w6,w0,w4],[w1,w2,w23,w3,w0,w77,w4],[w210,w1,w2,w3,w0,w77,w4],[w1,w2,w250,w3,w6,w0,w4],[w1,w2,w250,w3,w0,w4],[w1,w2,w536,w3,w6,w0,w4],[w105,w58,w2,w3,w0,w4],[w105,w1,w2,w23,w3,w0,w4],[w1,w2,w537,w6,w0,w4],[w70,w1,w2,w3,w6,w0,w4],[w70,w1,w2,w6,w0,w4],[w58,w1,w2,w3,w0,w154,w4],[w58,w1,w2,w3,w0,w88,w4],[w24,w58,w1,w2,w3,w0,w4],[w538,w1,w2,w3,w6,w0,w4],[w1,w2,w23,w3,w0,w154,w4],[w1,w2,w539,w3,w6,w0,w4],[w317,w1,w2,w3,w6,w0,w4],[w1,w338,w2,w3,w6,w0,w4],[w24,w153,w1,w2,w3,w0,w4],[w177,w1,w2,w3,w6,w0,w4],[w1,w2,w23,w0,w88,w4],[w339,w1,w2,w3,w6,w0,w4],[w205,w1,w2,w3,w6,w0,w4],[w1,w75,w3,w6,w0,w4],[w24,w210,w1,w2,w0,w4],[w24,w1,w340,w2,w3,w0,w4],[w24,w205,w1,w2,w3,w0,w4],[w24,w1,w2,w75,w3,w0,w4],[w24,w1,w75,w3,w0,w4],[w24,w1,w236,w3,w0,w4],[w237,w1,w2,w3,w6,w0,w4],[w9,w1,w35,w2,w3,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_18 : LevelN true s15_T 6 s15_d_6_18 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 807 [17904275683067372837,16105356419271290941,15267067864137698259,12186986505083879772,17878024457602260864,15266930060049833277,6578501938858403262,9359806360511566559,9287759248253630539,16094473352600111947,4466959363327524291,17878795687575473661,4277098586335817277,1026256476056665592,2179163540362091292,16081577987710466843,4463810360280740323,17986450383650466861,5899639601594612541,18211626860316540401,16090866627760832061,12766810900269282787,15937666114906712834,10024025675300648491,12961172322009005247,13394795029555568396,10065050334120989619,6123764462417731413,3833499739039814980,17670783434762739609,16108035531084975677,17338803855903935971,2089175442100555069,16108032232556215115,13390291632691822835,4268062125659468216,2251235643411372745,16419907857119134779,1953488281520028852,12966953198958820153,4294528845593049299,13309178900088348462,1374461395350732275,12759580815577363377,2357177777178917267,2146407986629882672,17370418956094089985,7115356317903139297,16419849311392806444,3128642654693970679,16419852235729023531,13183126080565981880,18063841296267695442,16093646196716625725,11719146292954775376,16090019289423017298,3311185749148522979,17572864365032316157,4265255763245153785,12555464269742602539,1739058741105533731,3605225525885883057,2481270043178999439,6693439028094915509,63859605104096223,10030278006557463042,12881053482065680563,12627522243936355095,16122673317214548664,6399381471313759475,5960495681269736741,4464393770751644341,9168760341725360111,9219958074893067231,827275571923749045,17559881509068429234,2357717077490943658,16347832528198932401,5442945347878958002,2576690070933271519,16347832536788865713,6786348150828556036,12948605413615144491,12831794905889848194,2251220624548428115,4256947781095273393,4323242312250684383,9489865323185693407,17572829345111914571,13524560076441105332,4268005406648021947,1334104402458258227,12110895754394076383,9512973897188967647,11940455343053367387,13296890117022155999,2159576400271750324,6584348386569182021,14425115331739222968,9634405197119457377,1565066333914094364,3310904037724465938,5617964416623244222,128]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_19 : List (List Nat) := [[w1,w35,w2,w3,w6,w0],[w9,w89,w1,w2,w3,w6,w0],[w9,w1,w2,w110,w3,w6,w0],[w9,w1,w2,w3,w155,w6,w0],[w9,w1,w2,w33,w3,w6,w0],[w1,w2,w33,w3,w6,w0],[w9,w1,w2,w540,w3,w0,w4],[w211,w35,w2,w3,w0,w4],[w211,w1,w2,w33,w3,w0,w4],[w1,w35,w2,w110,w3,w0,w4],[w206,w1,w35,w2,w3,w0,w4],[w22,w1,w35,w2,w3,w0,w4],[w1,w35,w2,w3,w155,w0,w4],[w146,w1,w35,w2,w3,w0,w4],[w1,w35,w2,w33,w3,w0,w4],[w9,w40,w1,w2,w3,w0,w4],[w9,w40,w1,w2,w0,w4],[w9,w341,w1,w2,w0,w4],[w40,w1,w2,w3,w0,w4],[w40,w1,w2,w0,w4],[w9,w1,w343,w3,w0,w4],[w9,w1,w2,w194,w3,w0,w4],[w93,w89,w2,w3,w0,w4],[w93,w1,w2,w110,w3,w0,w4],[w93,w1,w2,w3,w155,w0,w4],[w93,w1,w2,w33,w3,w0,w4],[w22,w89,w1,w2,w3,w0,w4],[w89,w1,w2,w33,w3,w0,w4],[w9,w541,w1,w2,w3,w0,w4],[w22,w1,w2,w110,w3,w0,w4],[w1,w2,w110,w33,w3,w0,w4],[w9,w218,w1,w2,w3,w0,w4],[w9,w1,w542,w2,w3,w0,w4],[w9,w344,w2,w3,w0,w4],[w9,w170,w1,w2,w3,w0,w4],[w9,w170,w2,w3,w0,w4],[w9,w1,w2,w543,w3,w0,w4],[w206,w1,w2,w33,w3,w0,w4],[w9,w43,w2,w3,w0,w4],[w9,w71,w1,w2,w3,w0,w4],[w9,w71,w2,w3,w0,w4],[w9,w1,w72,w3,w0,w4],[w22,w1,w2,w155,w0,w4],[w9,w251,w1,w2,w3,w0,w4],[w9,w544,w1,w2,w3,w0,w4],[w146,w1,w2,w33,w0,w4],[w9,w203,w1,w2,w3,w0,w4],[w1,w2,w33,w3,w545,w0,w4],[w203,w1,w2,w33,w3,w0,w4],[w1,w2,w33,w3,w546,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_19 : LevelN true s15_T 6 s15_d_6_19 := levelStep_fast (nl := 958) (nx := s15_x_5) (decHints s15_P 531 [13059126454130150485,16813521040608386897,6161413245885306193,12804212799956392731,351089114596189621,15122895912935872379,1005377900767999314,13143674677656608518,2301425112636739056,1246919075809851588,5899637712668937712,3752869731273513865,4464497554183304156,8164448013584956805,16105221674265385777,13083042646691017748,16130478295522326462,16131979589871568404,351094974396592148,17948216161430191962,17708520950579831117,2450973713136709709,6161010006319385408,4043708364881190811,1950657531968120843,8271133592778282264,16540100718531311646,17833286052841803249,16108835867433881933,17680703200587308820,13215384445728956493,13050117813622322353,13969914840512288081,17678229761117445975,17849547748924464961,2657053746215453965,1536094678709896896,2545031996975366650,5616472529850947739,7473173256262609442,5895297608409881016,2495478300990027899,3624822332015994490,1707439669797788501,16074507471933165041,12805534857078882052,16263664694539796990,9820996973621261232,4464266033190199115,9735412737748641106,6238575450866064381,1503939608819618229,11651123472120222129,4255368934625250810,13410348934223302171,12745671053964916321,5618718692707721651,1852708837896624978,3901488450257228508,5616465584371932613,4464106139107516274,17397772542280794277,12831473542265608509,5618684598281194997,12848189978750279570,91]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := ((((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ (s15_d_6_3 ++ s15_d_6_4))) ++ ((s15_d_6_5 ++ s15_d_6_6) ++ (s15_d_6_7 ++ (s15_d_6_8 ++ s15_d_6_9)))) ++ (((s15_d_6_10 ++ s15_d_6_11) ++ (s15_d_6_12 ++ (s15_d_6_13 ++ s15_d_6_14))) ++ ((s15_d_6_15 ++ s15_d_6_16) ++ (s15_d_6_17 ++ (s15_d_6_18 ++ s15_d_6_19)))))
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_0 s15_l_6_1) (LevelN_append s15_l_6_2 (LevelN_append s15_l_6_3 s15_l_6_4))) (LevelN_append (LevelN_append s15_l_6_5 s15_l_6_6) (LevelN_append s15_l_6_7 (LevelN_append s15_l_6_8 s15_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_10 s15_l_6_11) (LevelN_append s15_l_6_12 (LevelN_append s15_l_6_13 s15_l_6_14))) (LevelN_append (LevelN_append s15_l_6_15 s15_l_6_16) (LevelN_append s15_l_6_17 (LevelN_append s15_l_6_18 s15_l_6_19)))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 1242 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := [[w1,w2,w106,w3,w0,w4],[w1,w2,w130,w3,w0,w4],[w171,w1,w2,w3,w0,w4],[w1,w2,w92,w3,w0,w4],[w1,w2,w56,w11,w3,w0,w4],[w7,w1,w2,w56,w3,w0,w4],[w1,w2,w56,w5,w3,w0,w4],[w1,w2,w56,w3,w6,w0,w4],[w9,w1,w2,w56,w3,w0,w4],[w1,w2,w252,w3,w0,w4],[w1,w2,w3,w0,w253,w4],[w1,w2,w158,w3,w0,w4],[w1,w2,w101,w3,w0,w4],[w59,w1,w2,w11,w3,w0,w4],[w7,w59,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 972 [3332861859874423782,12891003501657891490,5463135431564781120,10778575094368309006,5624789462386232139,16591531927821815582,11719105867173011873,12891003501657860642,4680337604412326128,2248619252174205926,10778681754809434615,17631961200395091247,2423868251672630564,12732492033086763531,16354099894002852081,14932693457816368742,3036167400780865131,2254926048606807594,2190264225206941018,3038287126046225050,821450317423061546,1589193313558066150,2257802405537076454,13064773629417313625,17507432831814165748,17376999383056531524,12973573884602493558,5435017387940988000,3694723483609920694,13021401082393572020,11481231208733602997,7255493759628080197,7255878766603318374,18410960794150134966,308108815196505265,4950664645888881732,12805054594509189999,4921061426347074804,17376331314298636367,7256999962792503929,4921102593224127499,286382467918657620,2662809646312740438,6168059463398171125,4921149896753383156,16535904001012811855,814355876261532177,17641380442203185862,6221320406869521904,10760143132708073275,6147764566807310169,6967387590615783759,17754709618272088246,6135015725193622921,16047923193036757327,6003115463875616437,10733653898514748699,3750165059897025877,821650844957139988,8576954865796822630,12246945482963121927,1663824075456207707,1328756671322198385,7378878945836295959,121654303985427979,4255179506949011959,1006302982414493280,2813362073769580362,1662234081461694641,8637447471855527703,8608180274732676919,11460991460831099257,13069691494496001806,8120437676926452722,7426841604496234265,3978780592794134027,8627223392697322999,18010093880234085879,17796766320313170640,12643299876989152597,3742565182983243376,2397046076841067184,6968769709788541151,6651610238854841524,15345558630842000373,5407435712243398775,4558844859876329062,12701052824738854231,4901317105201028865,5711766365560681536,78]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := [[w59,w1,w2,w5,w3,w0,w4],[w59,w1,w2,w3,w6,w0,w4],[w9,w59,w1,w2,w3,w0,w4],[w12,w1,w21,w3,w0,w4],[w1,w21,w3,w0,w4],[w53,w12,w1,w3,w0,w4],[w51,w12,w1,w2,w0,w4],[w51,w1,w2,w3,w0,w4],[w124,w1,w2,w3,w0,w4],[w12,w1,w2,w3,w0,w34,w4],[w1,w2,w3,w0,w34,w4],[w180,w1,w2,w3,w0,w4],[w28,w12,w1,w2,w3,w0,w4],[w28,w1,w2,w3,w0,w4],[w113,w1,w2,w3,w0,w4],[w55,w12,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 892 [466879985190584388,7999575204131010678,16643844730866540301,4620976338153587716,2181066325327481600,10445887245843907915,13461680696672449604,13162318329773643703,3130766329866598242,15188840189497391931,12475289256391866106,15432816358081760140,17651001966431228612,17679683875683806487,13218548078868830981,6730188398316885614,6869400054814149387,18354911442395183824,15680078420146645924,18076004926994339770,1225278938437833989,2004402163812476913,4904952231213719313,16068914314404855316,13276334642055628480,9155892894701713078,18007118581742272276,4841147447255555085,5042865912150029501,6850278568499634500,17370800551066800405,4928611330628510839,4248784197161732223,2315485881666941747,4930900705603170398,6289073776086828049,3509540390476919582,10561541468693078577,2387225759760770050,16221497342862418721,1202655808930779313,9158378878393061633,3317762172178325017,2880647966248102699,17393169908620458513,117559719808536416,6845482747640754657,3620346484294203384,6809326077598567551,1950341220146477045,2386680348337577745,17122878038361445297,7641231335044784570,17415429606053493485,3468250009749352546,1265234075284535615,11957536061431692049,8859065607513354043,12731981906926678497,10491449891859005712,16185565295748583185,17417303994243523570,165124867039097184,6574993522821755699,11606444338572103157,15861139191612053119,528872105774577,134832625853266095,1309184299836120563,2499694428178920115,14122074136587233520,3142893786163648815,1157453803600988921,15974019118794900209,12522871891325329570,18424202945278861099,6857589976710639627,1590297682926288334,795748869182917406,1287766840056025105,2164518385911906584,4113277763906832783,17308181238899163921,1007185734093728691,17413151472861450588,16213418122610343693,16069020620522806017,441105]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := [[w55,w1,w2,w3,w0,w4],[w12,w1,w2,w156,w0,w4],[w12,w1,w2,w3,w0,w16,w4],[w13,w12,w1,w2,w3,w0,w4],[w8,w12,w1,w2,w3,w0,w4],[w12,w1,w2,w11,w3,w0,w4],[w12,w1,w2,w0,w20,w4],[w7,w12,w1,w2,w3,w0,w4],[w7,w12,w1,w2,w0,w4],[w12,w1,w2,w5,w3,w0,w4],[w12,w1,w2,w5,w0,w4],[w79,w12,w1,w2,w0,w4],[w12,w1,w2,w3,w6,w0,w4],[w9,w12,w1,w2,w3,w0,w4],[w1,w2,w3,w254,w0,w4],[w350,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelN true s15_T 7 s15_d_7_2 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 1008 [7667953466846057777,16090353837325749099,2160903047492140049,11664869620861874145,5842595132532130209,11935887072320686683,81591850239914075,16090240812878782299,4702940212614222625,2181397268617433924,17429878619934429971,2166764813646254621,3391686751676352503,2387278687463404056,11706021069036004065,1226441595980631024,2828586166906922277,2675450848019165732,17375299753746046485,1230065529982726417,3224894375366426898,7719225987302696769,2411414967354791602,10489184639177854449,17298644005187297625,2157236461618897437,2183613459432945090,3470059801637552385,963536124430823168,2099204651110215771,4219653078446715408,4908422457911367043,3315497499961082944,157117876191371743,4219646231698334750,3675814645309841887,1225791788563902943,16080121230523121416,4043751189614961457,4805129984835672115,16929037798671921182,4624691341272223663,6627050715047232563,2157418767029828703,8295050143916482387,4121320636551133876,12906742279270299699,7346504317604152115,16107951690180702448,17703750847613890817,341996772501230109,13015998791210836447,13560865879691144010,3887736998959379893,167364471236334052,11065347659740561155,2159512597838034352,3667056008986952163,2159743331367994435,16083257188372984580,13552164451732795713,11046345307447886639,4540174743288948112,2159116520956909818,17328710417790616737,5786087927136465949,6648936497645560287,2158422549678277956,5490792027243935828,3617238450883092319,307145601877421934,10583486543423643892,6146391245661814928,4824138325852719948,17378007041279745836,17382516056986981405,10321080408606714803,14181376915731772338,3611311629236410772,5485702486053690396,12978797476429177311,2158301871691915139,6866885650850897906,6146371948727551183,5899702446314339215,16103464338996927984,2158537318138450513,6355499494090209333,12934192773540395253,17678273079063299582,134856913383415553,14525452478240071156,224605605113284292,6108491831011258847,2315430896907203044,7208928072288969218,17487547598851424436,2159003092099880221,2171025643101563765,13322504519146320912,5241974004928290289,2315415234268754718,4286923149178700290,6997]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := [[w1,w2,w3,w352,w0,w4],[w1,w2,w3,w156,w6,w0,w4],[w9,w1,w2,w3,w156,w0,w4],[w12,w1,w2,w3,w0,w4],[w1,w2,w3,w0,w119,w4],[w1,w2,w3,w107,w0,w4],[w1,w2,w3,w30,w0,w4],[w1,w2,w3,w30,w0],[w19,w51,w1,w2,w0,w4],[w19,w1,w2,w3,w0,w16,w4],[w19,w13,w1,w2,w3,w0,w4],[w19,w8,w1,w2,w3,w0,w4],[w7,w19,w1,w2,w0,w4],[w19,w1,w2,w5,w0,w4],[w19,w1,w2,w3,w6,w0,w4],[w9,w19,w1,w2,w3,w0,w4],[w161,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelN true s15_T 7 s15_d_7_3 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 906 [2490528596313321956,811179143107452960,10606983717941458020,5899527861812812259,6391423472462148953,11829924309393023262,13067391729348758692,5899499265945050610,11281329409596536124,1855234942310898069,13018288171834614309,3700078588452254521,6126617285300712245,16957595342217763263,6455155480969737676,7355516474654808511,3391512966897288292,5483441582458736919,3883261999756227556,6146320803416411934,16073658305396991052,2405448940665246049,13034576423256265649,3899543610137512768,13034338841151086150,1969794819516772787,16365595482079859641,13767823679766130961,4062773635437474074,4027453966362129438,4134831528685461342,10572632209194167150,13298896354554896863,10741399785896812018,5844763094589478161,7208932872250342335,7052423956878932452,7756920326732082751,13142030546742899167,5124529866325564918,2181274800558464197,7430360749749047779,17718108996087782897,2160812576994461469,3756528906634649527,4638179997147652883,1662129414303244574,2440706545426305559,16223779911600787736,8368853732269560097,374399317988602018,1231208790349915409,1237101634695337751,4788472606614688085,5913761901483078434,2157244086290026834,2409831594725541367,11029744425565036017,3612522917402506521,1306854692217815858,17298255048030032161,2157280854399068189,9358273327558160968,9358330620728788038,4215896570626299864,17646112820408068339,15848200385213756957,6795578928040189424,3731265241592070623,5052461766713553740,166666460284425187,5746400487999033381,9358453766204022718,1809875861949193727,14757263714071397171,12922370135464561803,12914973058023525170,3115148625913443000,5124529890055015628,9358422993367946635,2159673431857711682,13511326146080399177,16092994020713561288,1975142851239790225,1984150069197266739,10511141193899958171,4691503824514441001,4071781398306747562,13602720112919131035,13381698344556410057,13373945748591079857,11212649822938856649,14224933869631341023,2453096367232508508,2965939351014538303,5787214034170797605,30]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := [[w1,w2,w3,w0,w162,w4],[w120,w1,w2,w3,w0,w4],[w1,w138,w2,w3,w0,w4],[w85,w1,w2,w3,w0,w4],[w1,w193,w2,w3,w0,w4],[w51,w1,w2,w3,w0,w49,w4],[w37,w51,w1,w2,w3,w0,w4],[w83,w51,w1,w2,w3,w0,w4],[w51,w1,w2,w11,w3,w0,w4],[w7,w51,w1,w2,w3,w0,w4],[w51,w1,w2,w5,w3,w0,w4],[w51,w1,w2,w3,w6,w0,w4],[w9,w51,w1,w2,w3,w0,w4],[w26,w29,w2,w3,w0,w4],[w26,w1,w2,w3,w0,w4],[w29,w1,w48,w3,w0,w4],[w1,w48,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelN true s15_T 7 s15_d_7_4 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 923 [2450556469087577895,506408805753434640,13213573940651192759,247151049234019840,123096589364232961,10378827511499398640,2477655041408638985,10529981224320109323,578886756257125010,8295915428893754629,144713468463940210,216455044686416754,2157383169662394371,8463027916094506778,11664135205198995935,13988376578234195492,11664079104937763364,578886756257104422,227715339334780165,144678275509285673,13213666908980650498,2666136674681553152,2159346407650559778,811807195608340378,2819481454047071078,2159330270122485351,1299873726690784394,4846799306914808434,6951977183726935540,4944981124839516007,12991655532009112627,2159272659106817648,4943296489757784025,551170080648754292,5332721702594049654,15716994020586177332,5119197798430978532,6455692491246607863,3767899504657069124,1158130990741331523,4902176990620026928,3595054684336891937,9476474508287357828,153827322478321698,3711499262106043393,12174076297338377603,3477913642690150408,2675670562272131123,5788465830167128464,1320139905893503056,4918808478299128320,3678066475863504949,3179068211366015875,2675203059814782901,10407630908452831920,5913816413023000981,6132528249316198981,2157827977711525109,4693333711798337595,12818683754452321450,5340694230866426718,6133051335025383829,1144464026286887189,714501267264711920,1202990082288200542,1225314660430583318,2130092748040642066,12080808814674366398,1276018110052673447,17370402523471460910,2157524744416627485,11431791354208313755,16625915377652774368,12816994614796881937,16113437127497559832,54569929006845617,17667431061490959663,11293]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := [[w148,w29,w1,w3,w0,w4],[w125,w1,w2,w3,w0,w4],[w13,w29,w1,w2,w3,w0,w4],[w13,w29,w1,w2,w3,w4],[w13,w1,w2,w3,w0,w4],[w114,w1,w2,w3,w0,w4],[w64,w29,w1,w2,w3,w0,w4],[w64,w1,w2,w3,w0,w4],[w29,w1,w2,w3,w0,w16,w4],[w29,w1,w2,w3,w16,w4],[w29,w2,w3,w0,w16,w4],[w8,w29,w1,w2,w3,w0,w4],[w29,w1,w2,w11,w3,w0,w4],[w7,w29,w1,w2,w3,w0,w4],[w29,w1,w2,w5,w3,w0,w4],[w29,w1,w2,w3,w6,w0,w4],[w9,w29,w1,w2,w3,w0,w4],[w26,w1,w2,w3,w0,w16,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelN true s15_T 7 s15_d_7_5 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 977 [8825501086101103009,1256803449438083706,16086316642406045617,17489362697162986689,11578773540632091677,217019410648073894,1878010978986221312,4521260802441498,746381318793583114,2164192785245651423,4544884218646609551,13969886905624897327,2159213431068370219,2400789141126582667,1302073684330483986,6805150013235208459,2356053728301031904,1266351793331385118,1302123124357669409,16654629373899579666,1289442387532120761,795748869182917406,1423442120004415761,6776204873022168958,8838065886817178923,12816996130194006496,13970061700857045270,16077310882871250963,10741414049940905665,13165893769771291029,17776555481718847728,1425030001960750365,2098102450762947102,2014535448267529713,11935605658971011594,16085736168985121247,6183969212210676945,1282151466115777477,1644340672347570551,2458422315412755733,8224715462066381089,2675952989824540834,2167003380233219297,2440984128997171687,5484811615232565534,15122961233489297665,13969915157341347321,8823063904664809821,16100980897712077434,2157253920042941905,1229571746331370221,1340966739795203371,16225104628512092786,1689163985035794881,1303116000133255184,4613108915054383633,72413839749936304,17294723069799248179,3251018779709176861,3099057162574310177,17677385002161514240,17311306935009553949,12276282581256850973,17293870127131794938,12700160715392384541,4255620464962641396,15122812330207871792,2157224406195830787,3410636486738078,13699381489546887492,230528470285287681,4326157143696481776,16275954206351086047,2166180701496545309,17487569496599209895,16068846459249749533,3115644446772824545,12876285973891873595,12819763214396217266,3122442777117928210,2404110708866914603,12877235178387398443,196604158988467282,13066015512947978719,1306419180631929794,3395133610752178855,12817098420869868373,13096995392520584891,6539753993332192727,5959699486078505925,72463803252544811,2441301870909674769,3084722645861462546,2675952925949338226]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_6 : List (List Nat) := [[w26,w1,w2,w3,w16,w4],[w13,w2,w3,w0,w16,w4],[w94,w2,w3,w0,w16,w4],[w8,w2,w3,w0,w16,w4],[w1,w2,w3,w45,w0,w16,w4],[w52,w1,w2,w3,w0,w16,w4],[w1,w2,w3,w0,w16,w49,w4],[w37,w1,w2,w3,w0,w16,w4],[w1,w132,w3,w0,w16,w4],[w69,w1,w3,w0,w16,w4],[w69,w1,w3,w0,w4],[w83,w1,w2,w3,w0,w16,w4],[w1,w2,w11,w3,w0,w16,w4],[w1,w2,w3,w0,w16,w20,w4],[w7,w1,w2,w3,w0,w16,w4],[w46,w1,w2,w3,w0,w16,w4],[w1,w2,w63,w3,w0,w16,w4],[w1,w2,w63,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelN true s15_T 7 s15_d_7_6 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 941 [16655121959134898913,16006320970673896993,2731242829826371391,2171493347111331646,11609754157422944741,16507342030351958385,2474630858777502242,5781219983546099543,6422947880034652194,10531986749949730345,16077415135843787410,5900418228428191473,2158677510103560671,1689573515581318559,2196193602561842682,13117702285867753082,17428709764252526432,2159381582189813515,17428832109261629151,12938684905700606,11653758351948478391,6505245316894586605,826313199584968410,3311117172390715575,16680051001561640208,8219685243931715489,8505998660509755298,206914070345579126,8609205345801160517,2765603936771971899,1898895578251332363,12067116886058836258,12067254661524663543,824360468430168551,11542155210753794230,18159322363786363615,9090370154014953517,2731184844866114015,15110068243858880039,2185409257733807918,16308134936753384690,17573642165332106867,1237911427002588445,2527327678346763035,2675671622754847534,3038287262222787874,5849600545272048170,8155443559908171595,11576398534983999317,8548164119955051231,8804105952206135926,819856392108800542,11850291330502260342,16334603136366254423,18048869237846384112,5693358383623520301,12975678741286270027,3311654337124368817,9475604269939929297,2512827567542497283,1309967025394363904,12991549792420233746,1359835344307270068,3472330438056017934,1953219741829053184,12948414297032258288,5765490290127385521,4768732679294267653,1979080957321257399,12908023668629572655,12744048672746314545,17416461759902849793,17416743894266454061,3310629627199443245,4251463173660705650,34523643465390875,658334245759009520,193702063146983173,16090029637576946143,13563691404669458,13628701447464624863,16077324149171551420,1359843988644703953,13560094597655458336,4477054882195570705,2522704576613844304,144680475062051586,9275004153154466306,207012763081928822,12625879123728758139,10778605912023134965,3312435106634833755,3665654128704454770,1463309673115123]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_7 : List (List Nat) := [[w547,w1,w2,w3,w0,w16,w4],[w1,w2,w5,w3,w0,w16,w4],[w79,w1,w2,w3,w0,w16,w4],[w1,w2,w3,w6,w0,w16,w4],[w9,w1,w2,w3,w0,w16,w4],[w1,w2,w3,w0,w73,w4],[w93,w1,w2,w3,w0,w4],[w29,w1,w2,w3,w0,w4],[w1,w2,w209,w3,w0,w4],[w1,w2,w3,w0,w16,w4],[w211,w1,w2,w3,w0,w4],[w26,w1,w2,w3,w0,w185],[w26,w1,w2,w3,w0,w38,w4],[w26,w1,w2,w3,w0,w38],[w1,w2,w3,w0,w38,w4],[w1,w2,w3,w0,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_7 : LevelN true s15_T 7 s15_d_7_7 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 905 [14047038408717963809,2170772562785738528,3466369502690944032,1302193754409673266,2158601977525634386,1165864894816823183,6833670234989417556,7146633929373704021,8299555929617387352,16093678393006173685,16068849312506130994,6455235184191428914,16069318461538898465,16091416659464567602,17079062681677532210,17655148801812616276,5766014910853231405,2675469964330866073,13437186517954876085,5964266557403049459,4252436816914223839,16108062239243313887,4274401778106456370,1269827738065285605,8838282580196008485,10453335630583627803,16508882436018546066,13066584621635727795,16123500132138409822,17502425564667270450,5931929508609852461,2473084578237141586,8215374342454735397,825936332339410747,17560589459825055589,17669122400470815277,16507264203965702957,2765809082417032690,16078733724127113766,11420533072597229890,16564852895513584351,7354671890249882098,85903817166229857,17861623675620495889,8825501086245052915,1270473850394205706,72340237534105904,11559063516693397761,11754292908736358922,17307368553163332187,3759929409747821613,4818670573853733600,1293642577900343829,2356049399343551202,3395281075213328907,5990389083814238988,2965942657107431504,1229677730070208018,2130092746957918995,16220652196374112990,1225279269909893539,7218702725171233045,3315188758313812705,1878301990081126556,11264032173450072090,12961813186965910497,13105526213251968502,6778399788509581747,17370402523472072986,4818779143511555869,13105649356866792984,1157453803502875059,11263811979138110741,11898405371589031185,7641319295964805691,4818757714822111132,162938501496584970,4818741859573429939,6469061577828749325,11266253526658167385,1160268570677141307,11245579387609931536,2280263561158535665,95384442421714853,5971495285380240095,16112847222852476676,1618]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_8 : List (List Nat) := [[w26,w13,w1,w2,w3,w0,w4],[w26,w13,w1,w2,w3,w4],[w26,w13,w2,w3,w0,w4],[w26,w94,w2,w3,w0,w4],[w26,w8,w1,w2,w3,w0,w4],[w26,w8,w2,w3,w0,w4],[w26,w1,w2,w11,w3,w0,w4],[w26,w7,w1,w2,w3,w0,w4],[w26,w1,w2,w5,w3,w0,w4],[w26,w1,w2,w3,w6,w0,w4],[w26,w9,w1,w2,w3,w0,w4],[w13,w1,w2,w3,w76,w0,w4],[w13,w1,w2,w76,w0,w4],[w1,w2,w76,w0,w4],[w13,w10,w1,w2,w3,w0,w4],[w13,w10,w1,w2,w0,w4],[w10,w1,w2,w3,w0,w4],[w10,w1,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_8 : LevelN true s15_T 7 s15_d_7_8 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 962 [1159420791235927841,2329169496646947344,5971493967414896417,1302123111136960791,16509635376191709726,1297316070941466897,5971524641626135522,13627323281338347000,3311573038255927713,176329247453065572,15361211336892306143,5971582195987325201,196604200203483775,13065699326702776347,10453235035448873233,16905405888200630673,1241904135964155401,1844524355833393521,12826817379267914229,1234304199048653601,7124413209092628770,1664664742165179218,7751145330336473104,17468090932219298527,1244732884593141037,3313095142343866993,14197143587866783830,268462631916878601,2512874648958421824,987889259652330249,149200785293716976,1992745348714474240,748406046781730816,2892209480831926704,16068899751776793600,4251411633221075778,195394151696716511,1994240433217189649,12689786968508313600,4632867011414720947,132343801067798785,3475159332309301249,4818741691345293315,108710689116701,2259692634121625500,16076473626658888131,7124418634071412322,13237120300538313167,12948663959635081395,3106994319471122835,13065714732095971617,7124478170689156018,16069882054451034743,1276014999769431906,13957309012687040795,17418148436351301555,12806435357106459693,2338176492371193331,8277334758152147227,12948329766178633041,2171904085343293875,199266839281205811,16645834264975397458,361699136975843877,20035253665198123,17448108407845167189,2473076538056058669,11417155798149358162,392621653150789675,2314883408097857621,3312366044926124064,8224188815521043815,2314325135278072434,16102746771664540965,5961410213668878706,17488013662121943582,2458493411630491437,2482084225746105055,2172179938158559711,8277382432319266679,16104346585688124922,16298560405752393042,16658249266523501313,2453067578289383526,16106296800545276162,2817052100320120962,2515011834122465319,2895234529899847712,17818542465514076279,3312512072563513389,3310246849112043640,3310239531024644248,6906320560414973880,16134196207812473388,16075930883909877634,16121468019098382994,16079864189806793618,17808681152330804161,3312212160208656685,43116203212988281]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_9 : List (List Nat) := [[w58,w1,w2,w3,w0,w4],[w1,w65,w2,w3,w0,w4],[w13,w1,w2,w3,w45,w0,w4],[w52,w13,w1,w2,w3,w0,w4],[w13,w1,w2,w3,w0,w49,w4],[w37,w13,w1,w2,w3,w0,w4],[w83,w13,w1,w2,w3,w0,w4],[w13,w1,w2,w11,w3,w0,w4],[w13,w1,w2,w3,w0,w20,w4],[w7,w13,w1,w2,w3,w0,w4],[w46,w13,w1,w2,w3,w0,w4],[w13,w1,w2,w5,w3,w0,w4],[w79,w13,w1,w2,w3,w0,w4],[w13,w1,w2,w3,w6,w0,w4],[w9,w13,w1,w2,w3,w0,w4],[w548,w1,w2,w3,w0,w4],[w1,w2,w3,w0,w354,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_9 : LevelN true s15_T 7 s15_d_7_9 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 1073 [3594447711071416802,3139817807943967523,16349524573505594306,15649441987921944178,10746317575063205163,16092809684945676066,6219672443433594706,6139871976236583798,10583303141134275861,16100829223377362815,16085219551399604898,3339035253916169378,7449148085694779759,2486795166278971574,8692756140844803879,16114292853810101114,12067297856761964962,3101470374066890663,15721488435639889402,2623175758996723114,11725734777102344724,3708445351069822373,16102540921516456051,16874415484239835298,8121792642988603181,8472079350139143239,8188352777781574266,18048873110074169902,8118331162414473052,7663520376727497975,1203036563323685730,11576403554844942887,8625202138940093151,4933424060666638519,13233661676164931444,8824709111324270455,7616395297948562103,2481802761847143010,3312971997858623906,801203930316798651,17817444575111243367,8473938827858110509,14047491924343368238,3684844662390305972,9430399850906353921,2394276672354562055,193705030248501803,12894565177057847083,16080963055870356224,309423738108166066,613297735245706032,10583263539832303088,121597508537529276,12889067982561612304,16071991379812621839,16090286078512984770,17803328689770857922,10101004950516165677,17679376075255917431,17889622305464364077,6627248259657316141,6498119998283898624,1946031089407042015,3098524420402098911,3099360328412807903,1162526916036605199,5776710979957932767,309423738391899632,3098643866701214512,12889349441036692427,2617915564805190322,2675651509075440933,16106335946437484421,11050119544328686210,4408446597765157397,8824047430481020242,6148221232432688634,12275145193479979,16070339614496375519,246904084918130130,17293957427084993027,4993155345731845421,10736784019096285952,14041945255546191961,10040066539662934028,10583397749059121887,13047686341831501096,1320136810648147282,8454018827889598251,11325972706109487738,6149052722188135920,1306391697360545067,12478894067228310183,11192988095540964181,10583415341245231839,17856520864713227353,3169458762731723565,7641211170024133973,22518342020542570,1157884292082208800,11574251111078494465,5971955236711932607,1225262367325966816,5859505895516492053,1992667873724031199,18039826505624324954,3516517414364822829,6444177250354278485,601]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_10 : List (List Nat) := [[w256,w1,w2,w3,w0,w4],[w8,w94,w1,w2,w3,w0],[w94,w1,w2,w11,w3,w0,w4],[w7,w94,w1,w2,w3,w0,w4],[w8,w1,w2,w3,w151,w0,w4],[w8,w42,w1,w2,w3,w0,w4],[w42,w1,w2,w3,w0,w4],[w8,w1,w2,w3,w0,w74,w4],[w1,w2,w3,w0,w74,w4],[w8,w41,w1,w2,w3,w0,w4],[w41,w1,w2,w3,w0,w4],[w8,w1,w2,w3,w45,w0,w4],[w52,w8,w1,w2,w3,w0,w4],[w8,w1,w2,w3,w0,w49,w4],[w37,w8,w1,w2,w3,w0,w4],[w8,w1,w2,w11,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_10 : LevelN true s15_T 7 s15_d_7_10 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 1081 [7641299689556563345,17677476488616654186,10747014909874134317,6129681674346255765,16092792282480303889,6495613405676741200,361712743432239706,11069330671424607205,1230184277657808409,17298348179166463463,14361271396011565,3310741318544380639,6557328047485228318,15780616267744388864,17370386936195242905,1306344080226139693,17824734929801326071,11028189599919707661,259220878623244300,54321569272102963,12998357839512496,230213831016710336,10457923943941688322,16069443696468296337,16347785714315101922,10420132513335926536,2819854809709076249,1163813726858519079,2443130427505602969,1000607721343284914,5918410654722119953,5832970750184579807,2523475040646853343,3311257190831163689,795834410190005839,16104641331160121890,16118152142927137010,8247435316986711026,8215130877926056450,9075561926848641136,17500863850760129653,279025591305685007,7721183113749251408,2676201073193920178,2998389207729335074,17323941507750589730,4464527648221372477,8185671834468570432,2428045696849850994,8237744667145410226,17805955310745355231,4463268860928684093,12806271274342250112,13852504022916808177,4396603536007344923,16158338984485606812,5971609949138867612,2385669501524441541,7721054815784180843,7753388852892840482,12819479013268093377,6418028737773563910,1431953239428965785,13065808793807609681,5056969231733867026,7372742183496911729,17487671649143584299,4463959171210899245,6435972768207200129,12856412109125437113,2621903585333342754,1431997432298885714,12954418697431408507,17564810489267043826,6141831529536811325,13143580349612637244,12062370876438360944,1431991866021127135,8219652327302724218,8825501073360255602,4463069583828060026,2585044927133907506,8386387242593655445,12067290894301423460,7353102129225062925,4465143374822979339,970428582430484401,9384928601102868333,8121792642988603245,13924557320331910980,10537854089480794738,8621990995806353319,16071845291277920167,9294343173675481891,2785927844207755514,8152208528467949478,18017348440089010722,8122087831422567229,16081778430375065190,8824656627978223095,4400929393991985783,5425506822806189023,4845296178237745188,9724080315056733682,12691952510491080755,3737726433191137282,7124535309936836087,10609911701022202629,12915758282544447500,4466501963545681337,13705544226253435027,13]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_11 : List (List Nat) := [[w8,w1,w2,w3,w0,w20,w4],[w7,w8,w1,w2,w3,w0,w4],[w46,w8,w1,w2,w3,w0,w4],[w8,w1,w2,w5,w3,w0],[w8,w1,w2,w3,w6,w0],[w18,w1,w2,w3,w0,w4],[w18,w2,w3,w0,w4],[w178,w1,w2,w3,w0,w4],[w178,w2,w3,w0,w4],[w1,w2,w5,w45,w0,w4],[w1,w2,w3,w123,w0,w4],[w91,w1,w2,w3,w0,w4],[w1,w2,w3,w50,w0,w4],[w1,w2,w3,w50,w0],[w1,w2,w3,w45,w6,w0,w4],[w9,w1,w2,w3,w45,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_11 : LevelN true s15_T 7 s15_d_7_11 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 958 [16083251489271398459,2002182082362543842,3684841834872561435,2378940607893467243,3737717736722378785,54043487043857932,10539513482984899551,16099018733626329488,6070282694291063875,4465992197792211234,13345255825241668212,14502681075714670605,4950780194859531760,17941828488053796344,4463544133471960877,4268264531406291169,4463077349119428016,924431927946239924,17775762914431721228,153686582875124797,986288845182287345,4668848794676271504,11546651858231905099,35780238717625055,6043549999087935691,17672360212983028914,17316625354638439741,17500723367010074157,4464510056243846993,16091648462857428753,2440675386727662675,17334106428893032459,16072613961863095853,16072504998243653459,3737721274935334691,16119295628057483665,4466255675483093331,4463141856002432965,14234851036098715588,3399643422178439000,16080662481173742559,2185335546796637762,16158339335541767669,10101923549093501429,5945278569904036037,7196740376015557599,16091609817854238480,10112660198841514481,7196625220574692255,14709846601220618434,12915748016151019000,17826337380281705439,16074541131993417277,801193890194259523,3678087066891797734,11978995641712767249,5036913610422587665,1232563388405900102,16073653898540851935,16365628246322995491,7770466316192202226,17374381786467131243,17397670373938558525,3595634909234206525,17542610294326681390,6967603292175535984,2464325724894595886,16619006731294483106,2495595223277788725,2189283086739841698,16401663622258500067,14143119082850303477,9745209563630552139,208053154825518579,17040225309729485279,811844975246311104,17032134141186161604,16115917933168768947,15509821950871337843,16662754312383074787,1881996562174606203,17428827388953719775,3620325184977382316,3691234306243474150,17489278895108862731,4465648442464471101,3139868701235601176,2428082579990348767,807042309196658202,13079543051588939955,4820655066437983123,11797946880482845155,2189961510990914527,12804773757671306467,1885796177842954675,2808820229648909279,7287914829588495274,12939895476951845678,16107192210755893552,18051517576399007875,17034420854713964605,18360832353044825055,16734806797971806269,15721497014035824122,1818874342425901542,16090565668028715999,3193831926812298595,8879408273802228703,814319393062026061,13749140863071314102,4467228553858561975,6954647626120490215,7112953191908689467,9502573413223054123,10655371015562587292,8816145879703408325,12731876079030700967,16958372560976327481,4467208626622569318,16050483360895302521,16957305902529396213,16968258805642952373,8897965991105784685,13740959322653846764,18359379945706094286,532248484157]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_12 : List (List Nat) := [[w52,w1,w2,w5,w0,w4],[w52,w1,w2,w3,w6,w0,w4],[w9,w52,w1,w2,w3,w0,w4],[w159,w1,w2,w3,w0,w4],[w257,w1,w2,w3,w0,w4],[w1,w2,w11,w3,w0,w49,w4],[w7,w1,w2,w3,w0,w49,w4],[w1,w2,w137,w3,w0,w4],[w1,w2,w5,w3,w0,w49,w4],[w1,w2,w3,w6,w0,w49,w4],[w9,w1,w2,w3,w0,w49,w4],[w1,w2,w3,w0,w81,w4],[w1,w258,w2,w3,w0,w4],[w121,w1,w2,w3,w0,w4],[w1,w104,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_12 : LevelN true s15_T 7 s15_d_7_12 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 876 [833364131776973764,10705589285848921236,16094886264836162532,7889020024830411010,5459501048452312443,10655386511585436683,15544098882675618618,13240234092010850006,3118245093677869927,12022806511944446644,8875604764955957159,7862220864273910605,4465239551477781471,13588450222151658953,11992721052024620641,13238387732564195959,16964028366045396471,7884706854347701228,7885061309408701849,801191818719695839,1225314660430583014,17406853537518522545,3310445059918715197,3341971803381883184,17717194349175792655,2193134131341945149,3036309203262301707,2965939355277986594,7107492364043828842,5411706023383916446,17582861612338165221,819849350049214556,16436814023473448006,4873984943185346035,18113723185310745012,11868591080941270541,12731874498445359735,12927097171614572097,12341186480544264368,11808161902137045428,16436814023473448001,4878316777928258737,16594457630651128644,18022915649111896481,16115491467513454637,143658574634773027,11808239434887902260,16077363262752789686,17705259424528876963,5784248819257150013,6968770333574172496,5166950266574254820,13302012557669868511,16097636820806417908,4878599863043144355,4920099320940413763,4465335847498851295,12080011842883467738,13059135533692548023,6968769752911199731,12948098207295452715,13232665612023119347,3349336487689237427,1980311819125463835,7357487230178007355,16878915541428908470,10836146039238102651,14923625055112596235,8870819481911901687,13304723169670282523,12805899468070826417,13371673253072056759,4299426776191999585,4463527630184590842,4465336245026529803,17718862318272964306,17416509698182171197,5416491128097303101,9293095082693460211,827421741872134987,18031836453453921083,3326522033292322022,3035625048970239530,2355965492493165347,7434993415028812074,5425498297294118702,1229679399370909157,1202761409101828883,16230521930306361617,4463877962406748418,13165908332601009906,2644072899693723126,18045974259146834406,819712167832611629,3761643985748837606,10716679849716789428,12961157306886015819,12961111558789738057,872917874107]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_13 : List (List Nat) := [[w1,w2,w68,w3,w0,w4],[w37,w1,w2,w11,w3,w0,w4],[w7,w37,w1,w2,w3,w0,w4],[w37,w1,w2,w5,w3,w0,w4],[w37,w1,w2,w3,w6,w0,w4],[w9,w37,w1,w2,w3,w0,w4],[w1,w259,w2,w3,w0,w4],[w228,w1,w2,w3,w0,w4],[w1,w255,w2,w3,w0,w4],[w1,w2,w3,w0,w147,w4],[w1,w140,w2,w3,w0,w4],[w83,w1,w2,w11,w3,w0,w4],[w7,w83,w1,w2,w3,w0,w4],[w124,w1,w2,w11,w3,w0,w4],[w1,w2,w11,w3,w57,w0,w4],[w1,w2,w3,w57,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_13 : LevelN true s15_T 7 s15_d_7_13 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 994 [4463527630181656022,3313165113800499931,4443499954495683200,3343311283379658934,13309227525259716189,827531200187026228,4464868281162127739,4464145515614784268,14114067150565755692,12948938561152333747,7160920269029395204,4464275813923075083,4666819153633166491,6967834995485997643,4921102085459588683,5493819488811107371,11836633850274130756,12731874498445359735,4465239546864288834,3766329025819963500,4738876747671094339,5238495195644078923,8952580207903263556,12706076564699549172,4465534394347861572,4939109552967956124,13021114559040369459,5423112264880986516,798049676423887482,4952908872328897718,12411343005076571316,5171222281421439967,17677389243848017844,16081099912249043773,13372888859682761651,11066103736533301168,12079433564364422443,13993773920990277111,6967825869953873106,14717187623566912379,4407752429559102964,12067974073665944363,4464269838194009611,16093027414123969500,4467212109074249651,16959779500117949387,8889520291223241439,16607915858863029019,3039413176285521441,2357240120858060318,2461817710668096298,3343674649007526411,18175952771304336999,13156868335908283723,15266940022546436368,10489177178319556880,3310956078555881649,6320204623033590187,2189394944512337845,12372197043599286756,5086421492718615163,13236330782503888395,3341869473740833972,2196382536566087268,11653849215876702694,11707980414066668255,6968922449780390523,13020386677856607849,3798706791399636471,13035588196916480891,2860243949308319664,18035687144019884826,8908888214316177949,13237933740288337850,4465234691149510576,13365443104404301389,4496760555442167991,13022075540601785131,341925984337376439,8893832960366306379,17632774824189977782,12079978305391635773,12990082547760980151,12989644930287973444,7256562604645923229,13237408044436766198,12999188084656940644,14524324596707881136,3694160078119886592,12989609745923028148,16088066525566880436,17631662927285340115,2157226971430427965,9248992516797280380,625396166835229663,17329857655757343503,12483406432581941261,2174661044392699936,15267057411726652383,15267164519977470796,4464579969191776270,15266954513181325326,13092777614454747917,2440707395581853173,2172193118334443053,6806663837338247655,280313008242172402,1306661839031948255,533411627422258]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_14 : List (List Nat) := [[w60,w1,w2,w11,w3,w0,w4],[w60,w1,w2,w3,w0,w4],[w161,w1,w2,w11,w3,w0,w4],[w1,w2,w11,w3,w157,w0,w4],[w356,w1,w2,w11,w3,w0,w4],[w7,w1,w2,w11,w3,w0,w4],[w7,w1,w2,w11,w0,w4],[w7,w1,w2,w3,w0,w4],[w1,w2,w23,w11,w3,w0,w4],[w1,w2,w23,w3,w0,w4],[w44,w1,w2,w11,w3,w0,w4],[w44,w1,w2,w3,w0,w4],[w1,w2,w11,w0,w20,w4],[w1,w2,w11,w5,w3,w0,w4],[w1,w2,w11,w3,w6,w0,w4],[w9,w1,w2,w11,w3,w0,w4],[w134,w1,w2,w3,w0,w4],[w549,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_14 : LevelN true s15_T 7 s15_d_7_14 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 976 [3468866684990043136,61743076275843843,74150369431970783,17305926022694141953,16420022122692178749,7754703709529169671,1188455452856541035,1373897715353717534,11033277101142904851,1283031095916302737,3323008771689569818,10249614274001908703,16419960877450392288,1154130191147327374,6594879539619487624,16419973487495489568,9417127243610097791,18320074549908620464,7257021113872352432,2251224443949200452,13527457848874808388,2251223958483629023,5430016579439117364,811849356802997744,13093288223428179019,7257067756680357300,9531227301917000420,17572843713002200836,16070453548524183111,3761401001421573843,9476563053433960499,17572845582799139807,3692093934860713466,18095258485909566219,16420086024690959443,17487954209214971383,16089448178161233453,17607740509454352883,6594880430752890173,17366358114395157471,5617127009080770365,11309395232277423616,4667340588428591587,12893835428090147614,11309486726332548528,1971199202628256739,16140124777076510192,12991559136731433443,17908995484118409092,9635522106287992909,6595762840365731064,17901558414992278751,351041098322812100,1359853478703802391,6618985074238303740,7495360920524414939,16081097221405674268,10211267556483908259,14672813290716464351,351152736701833051,12877401412710485899,12971831336108929717,6573060321183483060,16419858425694421979,1034539558289913274,351099942976025567,13548199164652520885,12812826644644922805,12733577593794912037,890317838668324709,10787136898919151963,14822759105914321371,13382927564322855414,11974505241743597045,13095823083640369887,16099306805750249913,17993496474364523715,17706393364617429325,16130587488046223693,8529726494061076,1359835310845977567,265745636947602190,16365590540706395103,16081018697504869873,1504132241581914884,16364721066670149424,12936595516820882691,13295826998167551477,3513793733069412749,4040096058487445635,3136881720118534024,16084662385271637215,17320250290241648660,8927047046212391245,4263584230688914220,12910476084356428472,9373362856887161314,13309034435152720563,15784601965747368162,16114246635620096811,1504144296514945058,17488240095117151419,13240221946529838337,13671131577754694078,3869354809088913849,12732879314576520243,1234286958244617776,4482177573051273617,6791959637485870865,16234898192511922915,4662407860261448555,2315451808346752582,2539537785411477794,6791959500298265571,1988067]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_15 : List (List Nat) := [[w1,w2,w5,w0,w20,w4],[w1,w2,w3,w6,w0,w20,w4],[w9,w1,w2,w3,w0,w20,w4],[w1,w2,w3,w0,w31,w4],[w1,w2,w3,w0,w31],[w180,w7,w1,w2,w3,w0,w4],[w7,w1,w39,w2,w3,w0,w4],[w1,w39,w2,w3,w0,w4],[w120,w7,w1,w2,w3,w0,w4],[w7,w61,w1,w2,w3,w0,w4],[w61,w1,w2,w3,w0,w4],[w7,w1,w2,w15,w3,w0,w4],[w7,w1,w15,w3,w0,w4],[w1,w15,w3,w0,w4],[w357,w7,w1,w2,w3,w0,w4],[w7,w1,w54,w3,w0,w4],[w1,w2,w11,w3,w0,w4],[w22,w7,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_15 : LevelN true s15_T 7 s15_d_7_15 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 985 [2656842315069391332,15081978029489011457,305676055161274851,16078499333861684708,2656897615554394884,2656907385786059572,10608566694517650357,3310210634869759801,13105842095671688137,13021115166318607187,12704076998969373623,16335596779752600499,882207801692371120,4299876732375866139,11041583996537092891,5425500662723899451,2657012846297199028,13345040441431679416,17418146762077182865,13237516774911458349,12807305923865262001,5617028545619538867,2158101914075642258,1174364112642237203,14100773329412620859,3333194944029048842,10584407205077083147,4299877249863357235,12410621285089985465,16443549494986648635,3615810088330190641,5616184783145807344,7083588145811416002,180392809642927327,19141339106291776,14244892420759306975,3809772620064600064,16082909156171911169,9224982183586857524,155395412612644864,16087788000856994048,17831779383645173044,9461482304827264829,17893678697764151125,6564871137751163677,13801902141565351003,12894703498171637557,16092555494026851551,18245454020303915251,17789837681856013133,7089241005481965101,3612776611208896690,10561594382961742370,18392120813822797602,17572906108531527760,9531952119686674511,412179971225824760,4962833766942802472,6341218322304224753,13266197700759487925,16071096439056317941,5618990626721615940,44822644928798020,523789109138050544,229748516610657088,595846266252096304,16070444475359632880,12817536205876890099,85903817166951952,17406853537521021201,1450967294189610061,3317439959763312430,13167475135596938463,4962759316585336310,16071990575073871009,18139301127177652979,16070163179500794957,12991528422697775188,17596483156053347140,5400905892894545229,17524877963765800772,11764773473618514765,9168761441241576516,17875057071605384260,5428330637656283920,17602373979678760779,16076473385872812061,4890728168059434690,5617310023042745526,16482961297824762741,17619371804294729201,11666041962862716237,16115325185718083396,11414166408352737218,6115677208662504415,15370209456948596219,17676049159510971615,4949538480929639236,4919518347297555679,12133627558735076171,10067872044160541876,2543962353801119835,5617190361827325151,14933360649769448532,8901282962027282916,5274242028402958171,10100995284841651998,16466354263098254047,16444416799301123578,16073380337655329713,877922527501886435,812407928299827243,9359497019678384996,14924434065863564251,687039922433637945,16071241938560765432,5209387471174387300,10830578453725444228,9675103675594278328,17782607529229176312,9803311101583562317,9837974708113694555,7276443675]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_16 : List (List Nat) := [[w22,w1,w2,w3,w0,w4],[w7,w1,w2,w3,w0,w27,w4],[w1,w2,w3,w0,w27,w4],[w7,w46,w1,w2,w0,w4],[w7,w1,w2,w5,w3,w0,w4],[w7,w1,w2,w5,w0,w4],[w7,w79,w1,w2,w0,w4],[w7,w1,w2,w3,w6,w0,w4],[w7,w9,w1,w2,w3,w0,w4],[w1,w550,w2,w3,w0,w4],[w82,w1,w2,w3,w0,w4],[w1,w2,w3,w78,w0,w4],[w46,w1,w2,w3,w6,w0,w4],[w9,w46,w1,w2,w3,w0,w4],[w113,w1,w2,w5,w3,w0,w4],[w1,w2,w5,w3,w25,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_16 : LevelN true s15_T 7 s15_d_7_16 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 995 [5616769723516903192,17435208762420832470,8421475451724629837,795790567153239650,14228242433506233848,18167358223421404602,9358369642532858995,11253916789465276296,7820986428038011660,14246487359697656603,17561145025293196160,16094487433220679501,16094558248420882740,16076825217368719172,13300736857880244836,17703867530795699701,17705132135229200413,4255439076745057341,17705960980129576376,12804678443194677069,17704143263640963201,17706607682079404829,5619017749125369373,14021761663852982663,6603471057950131632,14114064882267294603,8421462315382124998,6573948189707799658,10786338507453062027,13092181501090783067,14245927114799012755,7268629235163706800,294105330732708042,5212036151954388191,3329199934895502148,16081854881651913951,265759664264597364,1957688336102147039,9359805272002135376,3714828168760754376,17345418207600154755,4890728339494406221,17417816162958519884,2904242887712085581,12935709440795883571,10686471077250088837,10758521531195409631,3913052741900230588,9454055042120748168,17615634185258077275,17619453490274127748,13394232535624407117,6560718867426833331,5208277588686135052,883931776571798587,9574521437075246328,4265818713924062713,16083393057474249951,4613302527599852932,3595232933342170612,17501933275509906227,879319366005680205,410052063766708708,6031364117987976204,6115655452983578101,12948608368426333118,7443873703662959299,9358413084109672889,4890693524312308491,4051215650636712782,4057165714433422123,13093569076192927547,10595874267209248993,4962778889671907721,1953424578729588669,13373753673442352507,1948174010345714609,9345869845000571712,15212583057354155231,12948334576509157855,4482176962759025075,7233919279056478722,153705274561933492,6188893950013772434,3509540390476919582,10453225206408352094,16230467161859944849,16358549334873878002,17502086898848587329,2180750331878254925,5616272724171227619,1063657696640565849,4747661788155268043,3716452957709165579,5617365286542107539,3732300590199069545,6137032776484781235,12877958140413514975,3110748440182860595,5619562945259121627,12839184952734904441,13021115170882046763,12941460709102005042,12745957396870378162,13384050148355388092,5422582638459543309,12879376540134650955,16999816704491346354,14670981405196622715,11176698407655580383,5405446325364534043,360328670374237407,16094472626387064031,3314932902268502561,9247493945441828776,576461460428788959,9291477277874188368,16536083489268602079,17817715614208105969,17830840791199066701,24030602744596797,7660048629696712177,17533520044859303135,5616082213228446285,3501994242711877002,95047155]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_17 : List (List Nat) := [[w1,w2,w3,w25,w0,w4],[w47,w1,w2,w5,w3,w0,w4],[w47,w1,w2,w3,w0,w4],[w85,w1,w2,w5,w3,w0,w4],[w1,w2,w5,w3,w90,w0,w4],[w136,w1,w2,w5,w3,w0,w4],[w1,w2,w23,w5,w3,w0,w4],[w1,w2,w5,w3,w0,w14,w4],[w1,w2,w3,w0,w14,w4],[w22,w1,w2,w5,w3,w0,w4],[w17,w1,w2,w5,w3,w0,w4],[w17,w1,w2,w3,w0,w4],[w1,w2,w5,w3,w6,w0],[w1,w551,w2,w3,w0,w4],[w358,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_17 : LevelN true s15_T 7 s15_d_7_17 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 980 [17790031195822780898,12834821204919639581,2965943505312753184,9574376920014072099,17447712750322386176,17668345444731898445,5782704659825547853,1055213443315112194,8787420734038189279,16068855899959070736,14699752288445006657,4903850739475239903,5616090733302733834,13033201052603965211,5616076719965274116,798850244864494683,7732101193017667985,1808495629585740049,3310956091447251761,5616517182415757629,5423843328972218472,6391979326376575045,5618243086859220191,4465453947799332107,17923004871029610631,382947963686669133,11719738027056936159,16135359870660162783,5458895344553051731,12989642787803935819,886645853977791984,4128555401874621663,3192476521142439412,11045415931269668683,4921032862952345075,13097839131583885492,11791795620978380276,5065252660621718664,8957088220720708654,17616749702266244600,5354208555842640973,16094695316573500639,14894775628674582611,903071903411068801,9301304714722806920,3136964183569260424,13295229591683204319,18416590361587480709,16121564995914783309,16117345474874045505,14186194770027071827,12991558449541627383,18069813361666344900,14186153343519865933,13307148213989276861,13345207588474534787,5618389809748427667,5619026478808149228,18045778818748723981,8958818540637355034,16276002585087958908,1284897316283724222,4299850041902871067,14114029560760413243,15338991068078192586,17732043563685620835,14396148593261769037,12950878618245077914,16085546486347184835,12410543285703722196,10498802384904104987,7876221254279736379,15339061888257224837,14473312303950628024,17772575819565063050,4464668746174708557,13203982825466755237,9616556411912042184,9490694844230259935,382906836941571512,11153953672579560628,11351491958803735775,5616170013982243123,4746736067950206842,18220248938107706870,14356904711579049037,16081088648725566431,16113120773044828676,16105757234964323028,16113051309666335108,3155840115259784404,2293703450362203633,13607111019303209771,12910470089762771632,3160295820175711420,18117925486623169715,2159996984782474640,3163266323713043211,15697820815034625739,2218915403466142396,16087506554320117547,12879033653384835460,14752863003048325612,16076247520581194737,5617594983747812004,13312463563536756699,2183667140600077816,17646474698633176287,16140371093765447245,17421562592902379826,17920326239677860941,4741045619203499837,17422145331038446815,16112080407458794045,17537665607394000068,14186119707536375117,5570389535162650108,17759065234778477791,10073512219114458445,13712892301324209651,17664489428716745611,3718170902821550157,2170785752062049859,4121676615304757428,2315448489362012563,16536714135626459433,3678110788225348401,1283048641618219923,4954401117340323313,6791959630455235390,14219204207626285539,4]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_18 : List (List Nat) := [[w1,w2,w3,w0,w207,w4],[w1,w2,w208,w3,w0,w4],[w114,w1,w2,w3,w6,w0,w4],[w1,w2,w3,w6,w0,w77,w4],[w1,w2,w3,w0,w77,w4],[w105,w1,w2,w3,w6,w0,w4],[w105,w1,w2,w3,w0,w4],[w58,w1,w2,w3,w6,w0,w4],[w1,w2,w3,w6,w0,w154,w4],[w153,w1,w2,w3,w6,w0,w4],[w1,w2,w23,w3,w6,w0,w4],[w1,w2,w3,w6,w0,w88,w4],[w24,w1,w2,w3,w6,w0,w4],[w24,w1,w2,w3,w0,w4],[w210,w1,w2,w3,w6,w0,w4],[w9,w1,w2,w3,w6,w0],[w211,w9,w1,w2,w3,w0,w4],[w9,w1,w35,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_18 : LevelN true s15_T 7 s15_d_7_18 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 990 [16069318589306319332,3379070880812435410,7208941673425667504,10606987449597313204,12736660995959928035,2179955221496705221,2175848918496370448,5598074403934121456,4027377185138697227,12818361978109270302,3332019106228846002,3124331745822868703,16081276177706900443,13308898687342260468,4335652878378028530,3103812332553621983,11726902697971624785,5616058339305433775,3122449454076345374,16513333300321710773,13039292509244964340,16095669308651556183,17644961837838743284,6031820933297648984,6141596334930088881,1089298135852079513,801836852379276770,1503954293359686242,11479097696769520569,2442426877465469490,10561594366301381161,4286084532604185378,4276490393750551435,4818635253475423161,3152323969002056478,4464105598647745323,14937870673309130518,16408112853793309616,12781603917831320912,1230073205055754512,16274031861248368153,16185560773878951418,6320006397072593845,18371554339862739125,17677687045318115149,13096271946233226518,16080994654591350098,6189317164233519365,4297791678068370261,13059122829172170234,13149188386183331315,12972019747198479202,10032677811257652148,12948044537400845535,12950021236036549523,3125601449631005075,13238056085745249083,4340893702091681975,17569309946099149901,8890869255074756157,13260250191315553579,4407752429555043828,10402740280057625387,12879438274855039669,3110715398606437885,12876832240138716639,1504161781703715634,5616754684194896050,16338422576911887248,12978796550518128048,12708578731028099211,12991553845329613749,6769676267885410228,4290556240883563424,10643044699792336095,10644647281227446587,4286230980153553849,13031081631371616044,4292972477831951026,16085618975290220347,12948962593461894209,12810036000522788339,10398233988909888435,17488249235461344059,12948899945292475981,17402953177051149749,828945309425135709,2046998324135925215,13332026540736845279,6560769644610959757,14938389325262731657,6421562116033077121,14542931592220712440,13291879454548739504,14754882249683667128,9489934197784425904,14247237530592534411,6770408546622616496,3115131375262137153,16126031111052319531,16126030203903215508,12910468508487993443,14666864078909993656,1957706614635695659,17410664789439747551,4319435921701957981,16076603127581957915,11065548354206169621,18126772928771322815,4268052475259510683,4464121847513557803,4268053215191482201,4268052536002030379,2691350662747990827,11176662260095073307,16085480547514965787,1232681271538335554,6768912096720562715,1968553640698009057,17804203025398586869,17376540410043691357,6143576140580594269,1005804743728371167,8887039511198913798,6207613206256770741,10761795260815112629,366499716953]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_19 : List (List Nat) := [[w1,w35,w2,w3,w0,w4],[w93,w9,w1,w2,w3,w0,w4],[w9,w89,w1,w2,w3,w0,w4],[w89,w1,w2,w3,w0,w4],[w9,w1,w2,w110,w3,w0,w4],[w206,w9,w1,w2,w3,w0,w4],[w22,w9,w1,w2,w3,w0,w4],[w9,w1,w2,w3,w155,w0,w4],[w146,w9,w1,w2,w3,w0,w4],[w9,w1,w2,w33,w3,w0,w4],[w1,w2,w33,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_19 : LevelN true s15_T 7 s15_d_7_19 := levelStep_fast (nl := 1242) (nx := s15_x_6) (decHints s15_P 569 [17501737048059572706,7089241056253970221,2965021680708231346,2461543893618078243,18020273880629324069,16548844001434759757,12818671374430199282,6464175624459279870,4818664255271937503,16103788008648615248,17419402048884030757,16508817399572984413,18169173813719276322,16068847172520487489,1953221321000571189,13380847463169780603,14525170485129600505,10511371972118528499,14227255999382794683,1228099607413776723,1234427825117802801,16213268918712766865,16185554181109788146,6773156414858023877,16696640102158416594,3881904190173081776,16959779397583746996,16046802342193214943,16961503923419591093,4438646242527669147,12731930906180720095,3881851465196589489,1989213609683803640,4464107029014394335,7041301167583656698,6770234815197721014,1980206401837562803,3881911227472616315,8927082228490378076,15542399223833029403,17560021763167728053,6769386491129612109,12805635565921704707,5138035545200680441,3827486240156618267,2728906156469424607,12804942427104370162,11230740739577372153,6772491443258510299,2011837909868066068,11082175169753238302,13957131250961866699,2011837054676455856,4259011183178881915,12970845377040819423,16112501998160135348,11188381781753705285,4782257749230292507,3881940234253837791,9345984949728271860,3773446604526482655,12780650293220039515,16968248680124666335,15837921680910183291,1576220128702094233,13848326921974035898,9323680423942680966,3665700427474377602,13095828706312007167,823146381694438837,14889990450277103720,17932026791394557430,4159507305484535629,17994373497607273912,13670847670019195469,13095084392720325509,900533]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := ((((s15_d_7_0 ++ s15_d_7_1) ++ (s15_d_7_2 ++ (s15_d_7_3 ++ s15_d_7_4))) ++ ((s15_d_7_5 ++ s15_d_7_6) ++ (s15_d_7_7 ++ (s15_d_7_8 ++ s15_d_7_9)))) ++ (((s15_d_7_10 ++ s15_d_7_11) ++ (s15_d_7_12 ++ (s15_d_7_13 ++ s15_d_7_14))) ++ ((s15_d_7_15 ++ s15_d_7_16) ++ (s15_d_7_17 ++ (s15_d_7_18 ++ s15_d_7_19)))))
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_0 s15_l_7_1) (LevelN_append s15_l_7_2 (LevelN_append s15_l_7_3 s15_l_7_4))) (LevelN_append (LevelN_append s15_l_7_5 s15_l_7_6) (LevelN_append s15_l_7_7 (LevelN_append s15_l_7_8 s15_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_10 s15_l_7_11) (LevelN_append s15_l_7_12 (LevelN_append s15_l_7_13 s15_l_7_14))) (LevelN_append (LevelN_append s15_l_7_15 s15_l_7_16) (LevelN_append s15_l_7_17 (LevelN_append s15_l_7_18 s15_l_7_19)))))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 327 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := [[w1,w2,w56,w3,w0,w4],[w59,w1,w2,w3,w0,w4],[w12,w1,w2,w3,w0,w4],[w1,w2,w3,w156,w0,w4],[w19,w1,w2,w3,w0,w4],[w51,w1,w2,w3,w0,w4],[w29,w1,w2,w3,w0,w4],[w1,w2,w3,w0,w16,w4],[w26,w1,w2,w3,w0,w4],[w13,w1,w2,w3,w0,w4],[w94,w1,w2,w3,w0,w4],[w8,w1,w2,w3,w0,w4],[w1,w2,w3,w45,w0,w4],[w52,w1,w2,w3,w0,w4],[w1,w2,w3,w0,w49,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelN true s15_T 8 s15_d_8_0 := levelStep_fast (nl := 327) (nx := s15_x_7) (decHints s15_P 1016 [11719004646716874251,13117590849555964578,3920050281962496736,17754932415788283494,5696857881699587638,829213560948475423,7574885675365873182,7594863715744034662,4687696772853747561,13145456944203526516,5003291718725886688,3689661602088547501,2253511338486636724,7417821066011127994,18288967391248252719,11495148985965998572,17308247952082445381,1495689796256657748,18035309340590818975,12029963399488729988,14180831458159770479,5710071536680227316,3509116786792472630,4129693337624185654,4123390289756331827,12944738662076457971,3689560676217796144,15488786462880807411,6489109695390064863,16857479307820048147,16083273400450957795,18216158484605319840,12998064772614441485,18010093864097238784,10560953164825159410,6120467151157136880,144680351448298291,4993453245679809346,5983018309322602047,18383441550913168627,11966485774110601498,221527880762441551,2734010361326202975,1639555850827274556,4033042816879827482,9156874685758042609,18032688064971292916,16069458121074133568,6862426087322553792,17494781374697206387,17483241137580293906,2676368893737955906,8529667608595625311,803365555477903487,1123638586444590951,13256450678157410811,6665103014453768754,10806966864252491765,2245423949756137301,1630498426225368849,5399870037440924582,17998124709008438063,17356754157030185306,17433716739046185201,1634707650969137967,12308268474506528687,11289063748493037472,702641740249609722,10323080150690417759,18108728598682077984,17521447039443922701,134879419076382749,9435795544182035956,3179302912164991637,10323079390340001183,8768352697480881650,4572694241519565743,16932795568043838205,10597496954546007893,12822042422072619417,2158673317269090608,16427267897109442897,17385571385872095769,726783775500834170,2205099216837414394,804148760749281759,11609700049389838951,3399111471204791075,17374656541723008504,2854789102075638045,6855744370980069159,8280400049222939381,2440795012866318815,17663644535951056755,2159900561472709149,12732214504049535378,7719696847803911008,10334953962325418463,2160299184818126762,3317851862576532242,2158036820923965622,16097659685399815154,3683366366269563185,18360830156686845590,13117655744728421149,7594868212540793312,12069546066431751273,1011940053425695663,3905147831891583158,3593711344515150900,6049541623646302392,16614656395987019258,806740244995664882,2158963697772443262,7868315647856211123,16191708349574542126,4746654335179628016,1804751184453472]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := [[w37,w1,w2,w3,w0,w4],[w83,w1,w2,w3,w0,w4],[w1,w2,w11,w3,w0,w4],[w1,w2,w3,w0,w20,w4],[w7,w1,w2,w3,w0,w4],[w46,w1,w2,w3,w0,w4],[w1,w2,w5,w3,w0,w4],[w79,w1,w2,w3,w0,w4],[w1,w2,w3,w6,w0,w4],[w9,w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelN true s15_T 8 s15_d_8_1 := levelStep_fast (nl := 327) (nx := s15_x_7) (decHints s15_P 635 [807303177324721766,12988908431160533174,13060966038184026336,9798360492791259616,12732839290893669114,7214191424084773728,4746587112817882612,2159025926433919961,6969614835276736180,10333066524736512870,821028144136808043,16849086161571017802,10655717027234230449,4706788552923352587,2674562193446356457,2158440140528023151,18108821398227115861,13113091610605728644,2440911258868645039,2157422581653637957,16090008928702908053,17924050668178064961,2159967723077099464,2161536367026887653,4363860432790696710,12925857861621652979,4007977049881705917,6205383562334695454,2440681344521335523,3509257434384571958,13789513405481295430,14439067330491133498,18041946994877790922,7052412274573817373,7052562238428641020,12976873769831229183,8205386386818670064,12733490200208416244,17524481545703754736,17945877810037884701,17596970085198716875,2519552077612466070,868237043516569103,6866918366824842431,14481534699227581519,16653745997207171555,868328310535303363,16083254227647020991,3328357364071609217,9358261468534370783,963500385889361476,16383604939816825035,14652494312395709939,17606530407438868427,9358348213047752733,14419958117131886073,12253717597746819247,12630622781043503231,9358210959427972766,2158146609189270637,5634530101394621426,2161589142257179183,10511147671686864869,5268634946940378610,18284522072952404281,10777641206777374493,2158125173007659806,4150360859063923577,11065871170511429427,15559969909427528851,2203074054794640112,5579559252074033635,16078972649621092127,16079533549029751712,2161043786545626001,10804891433183600617,5594066616276745311,16072024852020909503,5575915793000784033,17431626689097445855,2158132546935840524,2158185323348221770,10773137988224409398,8020506794396062175,16112223560068111856,14564061888554859169,17792066197561123295,16071972614881868317,2158100476898179441,2260121394939379515,11592170870492972280,18104444059520798204,6724751610220196125,16095025170017169887,10817070581206129217,16791375344985571263,2]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := (s15_d_8_0 ++ s15_d_8_1)
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := (LevelN_append s15_l_8_0 s15_l_8_1)
def s15_x_8 := toC16 s15_d_8
theorem s15_n_8 : 25 = s15_d_8.length := rfl
def s15_d_9 : List (List Nat) := [[w1,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelN true s15_T 9 s15_d_9 := levelStep_fast (nl := 25) (nx := s15_x_8) (decHints s15_P 40 [3959525037861310219,17879134347595939343,12776442783868989329,817105035330266352,17627015224049725625,17984684641425379233,242]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 10 := lowSearch s15_B s15_l_9 (by decide +kernel)

def s16_T : Nat := 6158495945798213452
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,10,[4,2,5,3,0],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,10,[4,2,5,3,0],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,3,6,8,20,23,25,33,41,48,53,56,60],[0,1,4,7,16,45,55,57,61])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,64,256,1048576,8388608,33554432,8589934592,2199023255552,281474976710656,9007199254740992,72057594037927936,1152921504606846976]
def s16_QM : List Nat := [1,2,16,128,65536,35184372088832,36028797018963968,144115188075855872,2305843009213693952]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 511 13 9 512 (ofL [18049651735527937,282025808367624]) (ofL [1152921504606846975,144115188075855871]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_10 : List (List Nat) := [[w1,w2,w3,w0,w4,w552]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_10 : LevelN true s16_T 10 s16_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [196576]) s16_cfg (LevelN_nil true s16_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 11 := lowSearch s16_B s16_l_10 (by decide +kernel)

def T_raw : Nat := 6158495945798213452
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [9]⟩, ⟨.and, [15, 4]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s16_T) (V := 13) (p0 := 2) (p1 := 7) (p2 := 23) (p3 := 55) (by decide +kernel) (by decide +kernel) s16_B (by change LowN true s16_R s16_T 11; exact s16_L) h hlt

end PEqualNP.Outside.V_meta_129481__k13

theorem PEqualNP.Outside.V_meta_129481__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158495945798213452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158495945798213452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129481__k13.upper, PEqualNP.Outside.V_meta_129481__k13.lower⟩
