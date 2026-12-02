import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129882__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 12731870419501494448
def w7 : Nat := 17072280789786094828
def w8 : Nat := 3038287259199220266
def w9 : Nat := 12153149036796881064
def w10 : Nat := 3617008641903833650
def w11 : Nat := 723401728380766730
def w12 : Nat := 5787213827046133840
def w13 : Nat := 2459565876494606882
def w14 : Nat := 11574427654092267680
def w15 : Nat := 18085043209519168250
def w16 : Nat := 3472328296227680304
def w17 : Nat := 4919131752989213764
def w18 : Nat := 17654379923751630080
def w19 : Nat := 18229723555195321596
def w20 : Nat := 6076574518398440532
def w21 : Nat := 720586935663331840
def w22 : Nat := 18374966859414961920
def w23 : Nat := 18377781652132396810
def w24 : Nat := 1080880403494997760
def w25 : Nat := 12249977906276641280
def w26 : Nat := 17721934948970067440
def w27 : Nat := 18374403900871474942
def w28 : Nat := 18230849472282295552
def w29 : Nat := 12322036599842974464
def w30 : Nat := 11577242446809702570
def w31 : Nat := 18158790778715962368
def w32 : Nat := 18014673391583296000
def w33 : Nat := 18082228416801733360
def w34 : Nat := 6124988953138320640
def w35 : Nat := 144680345676153346
def w36 : Nat := 216176080698999552
def w37 : Nat := 5497853135693827148
def w38 : Nat := 1148435428713435120
def w39 : Nat := 17294086455919964160
def w40 : Nat := 18442521884633399280
def w41 : Nat := 14973571339666640844
def w42 : Nat := 13892690936171643084
def w43 : Nat := 67555025218437360
def w44 : Nat := 12252792698994076170
def w45 : Nat := 14770906264011328764
def w46 : Nat := 14703351238792891404
def w47 : Nat := 14699973487531969536
def w48 : Nat := 3674993371882992384
def w49 : Nat := 18226345803934399728
def w50 : Nat := 281406257299440
def w51 : Nat := 9187099296422371874
def w52 : Nat := 11719107999768421026
def w53 : Nat := 18442240478376099840
def w54 : Nat := 18446744009285042160
def w55 : Nat := 11722767174466511522
def w56 : Nat := 18446462603027742720
def w57 : Nat := 1085367441729519600
def w58 : Nat := 11574438692158220970
def w59 : Nat := 10344636989198796936
def w60 : Nat := 3399973773903864354
def w61 : Nat := 12659524727630441130
def w62 : Nat := 13889326430589865164
def w63 : Nat := 11574427697041940650
def w64 : Nat := 13889313236450328780
def w65 : Nat := 2459809761917599730
def w66 : Nat := 6872211557990727680
def w67 : Nat := 2463225051192697378
def w68 : Nat := 4557361348983324672
def w69 : Nat := 13889313184910721216
def w70 : Nat := 4557430824374320944
def w71 : Nat := 13893535309562364096
def w72 : Nat := 4222124651642880
def w73 : Nat := 868082074056920076
def w74 : Nat := 12297641778301501450
def w75 : Nat := 17361376567555522560
def w76 : Nat := 12295014632705272490
def w77 : Nat := 18446727516610621680
def w78 : Nat := 1085086035472220160
def w79 : Nat := 14974412466062085324
def w80 : Nat := 9259550953726576776
def w81 : Nat := 2314887738431644194
def w82 : Nat := 9982941644041390216
def w83 : Nat := 3038278428746457634
def w84 : Nat := 12297923184558800890
def w85 : Nat := 14757451540219101180
def w86 : Nat := 14757170133961801740
def w87 : Nat := 4503530908942320
def w88 : Nat := 1085102528146640640
def w89 : Nat := 12299236757356915370
def w90 : Nat := 14754017559246326988
def w91 : Nat := 17365863605790044400
def w92 : Nat := 14758239683897969868
def w93 : Nat := 18442520853841248000
def w94 : Nat := 1085350949055099120
def w95 : Nat := 11574262083102968330
def w96 : Nat := 18374967890207113200
def w97 : Nat := 17578393774649966592
def w98 : Nat := 264913582878960
def w99 : Nat := 18429010879589711808
def w100 : Nat := 18446674533894045888
def w101 : Nat := 18446475848706886668
def w102 : Nat := 12297679264776069666
def w103 : Nat := 12297652773417781770
def w104 : Nat := 14757183328101338124
def w105 : Nat := 14757170082422194176
def w106 : Nat := 225176545447116
def w107 : Nat := 16204198715729174752
def w108 : Nat := 15914838024376868060
def w109 : Nat := 18433004580700631040
def w110 : Nat := 13527611517561453312
def w111 : Nat := 17361640450346250240
def w112 : Nat := 3458817291183992832
def w113 : Nat := 3472275313511104512
def w114 : Nat := 14974187289516638208
def w115 : Nat := 13511005043687472
def w116 : Nat := 18446515585744318512
def w117 : Nat := 52982716575792
def w118 : Nat := 71776325236359216
def w119 : Nat := 18433232179607633664
def w120 : Nat := 3472328090069250048
def w121 : Nat := 14974414888423640832
def w122 : Nat := 13775712468136176
def w123 : Nat := 18432388630850633676
def w124 : Nat := 13527405908887011328
def w125 : Nat := 18446742978492890880
def w126 : Nat := 71776119077928960
def w127 : Nat := 18388477864458649392
def w128 : Nat := 18432107379212156928
def w129 : Nat := 281251638476748
def w130 : Nat := 3689348595698578176
def w131 : Nat := 6148820867675914240
def w132 : Nat := 18446687779573189836
def w133 : Nat := 3689292520605548544
def w134 : Nat := 16927600444109941482
def w135 : Nat := 12259548201515919906
def w136 : Nat := 57421771435671756
def w137 : Nat := 18422818335611355050
def w138 : Nat := 10127624197330734220
def w139 : Nat := 9838338564826909900
def w140 : Nat := 11574515958619894000
def w141 : Nat := 18413248040372076424
def w142 : Nat := 18420003542893920160
def w143 : Nat := 12297641735351828480
def w144 : Nat := 18446743708637331370
def w145 : Nat := 281105609588650
def w146 : Nat := 18422817605466914560
def w147 : Nat := 14757245141270676548
def w148 : Nat := 17361464872083148880
def w149 : Nat := 18374967589559402410
def w150 : Nat := 18398892232440938240
def w151 : Nat := 18432387754677305088
def w152 : Nat := 6148914326164296960
def w153 : Nat := 18446650250148948650
def w154 : Nat := 187647121205930
def w155 : Nat := 8608480565726806016
def w156 : Nat := 18229723555192175820
def w157 : Nat := 31526271133417642
def w158 : Nat := 17325623722169662122
def w159 : Nat := 9838301035402668714
def w160 : Nat := 18432388626559008768
def w161 : Nat := 33496033329676288
def w162 : Nat := 17361641481122672640
def w163 : Nat := 13511009082863856
def w164 : Nat := 18446744073706209228
def w165 : Nat := 17361641481135255744
def w166 : Nat := 4291624908
def w167 : Nat := 17361652519188626090
def w168 : Nat := 17325612134347894784
def w169 : Nat := 18408462892744638208
def w170 : Nat := 8608480566872130628
def w171 : Nat := 13527462199873765376
def w172 : Nat := 14757432788391882478
def w173 : Nat := 18446744073692839680
def w174 : Nat := 71777214277877760
def w175 : Nat := 13527462203011117824
def w176 : Nat := 18446744069414584320
def w177 : Nat := 4919281870686178508
def w178 : Nat := 3689348813882916864
def w179 : Nat := 4919319400110419694
def w180 : Nat := 13698518765075194
def w181 : Nat := 3689573990428311552
def w182 : Nat := 18432388772587940522
def w183 : Nat := 13511009284979964
def w184 : Nat := 18446744072850558156
def w185 : Nat := 14355442855575552
def w186 : Nat := 9838263507979403212
def w187 : Nat := 262705969688302
def w188 : Nat := 14757395255531667456
def w189 : Nat := 18389322302270537472
def w190 : Nat := 14757395259809922816
def w191 : Nat := 3689292520602206208
def w192 : Nat := 18446518897164104448
def w193 : Nat := 8608630684569095372
def w194 : Nat := 3689348814738567936
def w195 : Nat := 9570298100361898
def w196 : Nat := 12288259084372672512
def w197 : Nat := 6158484985041911808
def w198 : Nat := 18432201129758315844
def w199 : Nat := 18446556422293422080
def w200 : Nat := 3472553472773127420
def w201 : Nat := 281397667343018
def w202 : Nat := 12297641881380760234
def w203 : Nat := 13902612259893473520
def w204 : Nat := 3689573990428363980
def w205 : Nat := 12297904441321516782
def w206 : Nat := 3689348818174541772
def w207 : Nat := 281255930036172
def w208 : Nat := 14757170082422246604
def w209 : Nat := 18432107379212222412
def w210 : Nat := 12288259230401604266
def w211 : Nat := 14757451553103989964
def w212 : Nat := 2459715993618918058
def w213 : Nat := 17307611531273370828
def w214 : Nat := 3472553472769981644
def w215 : Nat := 8608480567723325184
def w216 : Nat := 17940362863835674760
def w217 : Nat := 18389323178443865856
def w218 : Nat := 14356319028903936
def w219 : Nat := 18446518896305111040
def w220 : Nat := 3689573991284014848
def w221 : Nat := 18432388630837264128
def w222 : Nat := 3689292519746568192
def w223 : Nat := 14757170083281174528
def w224 : Nat := 14757432788964536046
def w225 : Nat := 3746769709148602368
def w226 : Nat := 3674993590070673408
def w227 : Nat := 56294136361728
def w228 : Nat := 14757170082425536512
def w229 : Nat := 17216923606038006988
def w230 : Nat := 4919319402401033966
def w231 : Nat := 12297829379609722880
def w232 : Nat := 6144129546477961164
def w233 : Nat := 12288259087233755784
def w234 : Nat := 9838263506551089834
def w235 : Nat := 9838263505980655786
def w236 : Nat := 18432388627414659840
def w237 : Nat := 18445899632408014896
def w238 : Nat := 18432388629994982604
def w239 : Nat := 2459715994191571626
def w240 : Nat := 14757170083277897676
def w241 : Nat := 18441958924659370666
def w242 : Nat := 18432107374920597504
def w243 : Nat := 14355228107145216
def w244 : Nat := 18446743854666153984
def w245 : Nat := 281251638411264
def w246 : Nat := 9757799192636074
def w247 : Nat := 14771525521841848320
def w248 : Nat := 3675218548428439500
def w249 : Nat := 3675218547572736000
def w250 : Nat := 18445899635641872624
def w251 : Nat := 14757395259823292364
def w252 : Nat := 17348130476094714048
def w253 : Nat := 14636694493986816
def w254 : Nat := 18446462598732840960
def w255 : Nat := 281470681743360
def w256 : Nat := 14771750483638865100
def w257 : Nat := 17307598285594226688
def w258 : Nat := 3472540227090837504
def w259 : Nat := 18229710309513031680
def w260 : Nat := 17307597460960505856
def w261 : Nat := 15987178197770895104
def w262 : Nat := 9838301035975322282
def w263 : Nat := 14757451553946271488
def w264 : Nat := 17207390986251857646
def w265 : Nat := 3472328296224534528
def w266 : Nat := 9838301035404896938
def w267 : Nat := 2459715994189343402
def w268 : Nat := 8102099357864587376
def w269 : Nat := 18446744071705233544
def w270 : Nat := 18389322297992282112
def w271 : Nat := 18446744072850505728
def w272 : Nat := 2459565879930580718
def w273 : Nat := 17216961132026274338
def w274 : Nat := 17361641477904543792
def w275 : Nat := 18374966859428331468
def w276 : Nat := 18446462599591821312
def w277 : Nat := 18374967950353367040
def w278 : Nat := 14757395258954271744
def w279 : Nat := 262709978263278
def w280 : Nat := 14757395259826621644
def w281 : Nat := 14757395255531719884
def w282 : Nat := 17216961131453673198
def w283 : Nat := 47851476196393130
def w284 : Nat := 12731729132257292336
def w285 : Nat := 18394108034009071564
def w286 : Nat := 18398893327652028160
def w287 : Nat := 17307597460963651632
def w288 : Nat := 3472328299461538032
def w289 : Nat := 12297641736497188044
def w290 : Nat := 4919131755279862988
def w291 : Nat := 9982943851654580874
def w292 : Nat := 187650557144814
def w293 : Nat := 14757395259540303598
def w294 : Nat := 14757395256676992068
def w295 : Nat := 3472328298383585456
def w296 : Nat := 18432388630841720644
def w297 : Nat := 18432388627989550404
def w298 : Nat := 18446744072901033984
def w299 : Nat := 3472556783384395776
def w300 : Nat := 71777214281023536
def w301 : Nat := 3435973836
def w302 : Nat := 12297829380182385186
def w303 : Nat := 14974415777468305152
def w304 : Nat := 12297829379609766570
def w305 : Nat := 2459565878785256106
def w306 : Nat := 187649984473770
def w307 : Nat := 3472540227093983472
def w308 : Nat := 18432388626559074252
def w309 : Nat := 17216961134316923562
def w310 : Nat := 3689348817318890700
def w311 : Nat := 2459565875921944576
def w312 : Nat := 18446687778714209484
def w313 : Nat := 12249978636421081770
def w314 : Nat := 14771750482783227084
def w315 : Nat := 14699974363705298124
def w316 : Nat := 225179981368524
def w317 : Nat := 3746769709131890688
def w318 : Nat := 18432388849038314700
def w319 : Nat := 2459565876492378624
def w320 : Nat := 17216961134889594606
def w321 : Nat := 17216961135748574958
def w322 : Nat := 17216961134316941038
def w323 : Nat := 3472328299461488688
def w324 : Nat := 18432388630837264332
def w325 : Nat := 4294901760
def w326 : Nat := 15987178193492639744
def w327 : Nat := 18384537154654240546
def w328 : Nat := 18446744069987246626
def w329 : Nat := 6149102336926023680
def w330 : Nat := 18446744072277852160
def w331 : Nat := 17216961134889585868
def w332 : Nat := 2863311530
def w333 : Nat := 18446744070223048752
def w334 : Nat := 14974415773995368448
def w335 : Nat := 14757451549668016128
def w336 : Nat := 3674993375305596672

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w3,w6,w4],[w3,w7,w2],[w8,w4,w2],[w9,w4,w2],[w10,w3,w2],[w11,w12,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w13,w3,w4,w2],[w14,w3,w4,w2],[w3,w4,w2,w15],[w11,w3,w4,w2],[w16,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 10995706271387654296
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,128]
def s1_QM : List Nat := [1,2,4,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,2,1]]
def s1_d_1 : List (List Nat) := [[w10,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w3,w4,w15],[w16,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 13744632839234567870
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,128]
def s2_QM : List Nat := [1,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 6 2 4 1365 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w17,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w3,w4,w15],[w17,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 2 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 695816759749904808
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[2,0,1],true),(12297829382473034410,3,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(2,0,1),(3,3,2)]),(2,[(3,0,1)]),(2,[(3,0,1),(1,0,2)]),(1,[(3,0,2)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,3,1)]),(0,[(3,0,2)]),(2,[(1,0,2)]),(0,[(1,1,2)]),(1,[(3,1,2)]),(0,[(3,1,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5,7,8,11],[0,1,2,4,6,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,128,256,2048]
def s4_QM : List Nat := [1,2,4,16,64,512,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 18 18 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,0,2,3,7,18,19,14,9,10,8,25,20,21,22,23],[24,27,6,30,11,26,28,31,17,5,29,13,35,12,15,16],[4,32,33,34,36,37,38]]
def s4_d_2 : List (List Nat) := [[w9,w18,w19],[w20,w18,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [8]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w21,w3,w19,w22],[w11,w3,w19,w23],[w11,w3,w18,w19],[w3,w18,w19,w22],[w3,w18,w19],[w11,w9,w19,w22],[w11,w20,w19,w22],[w24,w25,w3,w19],[w3,w26,w19,w22],[w9,w2,w27,w22],[w3,w2,w19,w28],[w3,w29,w2,w19],[w30,w3,w19,w22],[w24,w3,w31,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 12 [79600333389892]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 14 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w3,w4,w2,w32,w22],[w21,w3,w4,w2,w22],[w11,w3,w4,w2,w23],[w11,w3,w4,w2,w18],[w3,w4,w2,w18,w22],[w3,w4,w2,w18],[w11,w3,w19,w22],[w11,w24,w3,w4,w22],[w3,w4,w2,w33,w22],[w25,w3,w2,w19,w22],[w24,w25,w3,w4,w2],[w3,w4,w2,w26,w22],[w34,w3,w2,w19,w22],[w9,w3,w2,w19,w22],[w3,w2,w19,w27,w22],[w35,w3,w2,w19,w22],[w20,w3,w2,w19,w22],[w24,w3,w19,w22],[w3,w2,w31,w19,w22],[w36,w3,w2,w19,w22],[w30,w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 14) (nx := s4_x_3) (decHints s4_P 73 [10707919030677030208,4263531593127183419,12685320928054762315,7740362919085034160,13068315202665573243,14749578824965423384,570563]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 21 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w3,w4,w2,w15,w22],[w11,w3,w4,w2,w22],[w25,w3,w4,w2,w22],[w34,w3,w4,w2,w22],[w3,w2,w19,w22],[w24,w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 21) (nx := s4_x_4) (decHints s4_P 128 [16938900240403923712,222848677418509616,13593516379611574,12763776448774306730,7724203533493344697,85780747833160347,2957891948110873595,7749705865502241248,8618794770789141367,16150431472837408428,148057765572227249,0]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 6 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 6) (nx := s4_x_5) (decHints s4_P 19 [12759456552057111009,20134776339]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[1,0,3,2]]
def s5_d_1 : List (List Nat) := [[w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w4,w1,w2],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [801]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 13599952493558414524
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,128]
def s6_QM : List Nat := [1,2,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,0,2,3]]
def s6_d_1 : List (List Nat) := [[w37,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w4,w2],[w17,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12801]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 7378697629483820646
def s7_R : List Nat := [0,1]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4]
def s7_QM : List Nat := [1,8]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 2 2 4 5 15 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_1 : List (List Nat) := [[w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 2 := lowSearch s7_B s7_l_1 (by decide +kernel)

def s8_T : Nat := 10372511163747569650
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,5,[2,3,1],true) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (6148914691236517205,2,[2,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,5,[2,3,1],true),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(6148914691236517205,2,[2,3],false)]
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
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(0,0,1),(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1),(1,3,2)]),(0,[(2,0,1),(3,3,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[2]],[1,4,5,6,7,8,9,10,11,15],[0,2,3,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,16,32,64,128,256,512,1024,2048,32768]
def s8_QM : List Nat := [1,4,8,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 11 11 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,11,6,4,8,5,12,13,20,14,19,3,7,21],[23,9,10,15,25,17,18,28,16]]
def s8_d_3 : List (List Nat) := [[w38,w3,w4,w2],[w38,w3,w4,w39],[w38,w3,w4,w40],[w30,w41,w2,w22],[w30,w42,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 5 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w43,w3,w4,w39,w22],[w3,w4,w39,w2,w40],[w3,w4,w39,w40],[w43,w3,w4,w2,w40],[w43,w44,w4,w2,w22],[w30,w4,w2,w22],[w43,w3,w45,w2,w22],[w43,w3,w46,w2,w22],[w43,w24,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 5) (nx := s8_x_3) (decHints s8_P 21 [12878635773272224624,3480988268210]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 9 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w3,w4,w39,w2,w22],[w3,w4,w2,w22,w40],[w43,w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 9) (nx := s8_x_4) (decHints s8_P 60 [9491972974203699429,9372571779256170827,4903089257472637259,13478757677069283552,14635303733211910929]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 3 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 3) (nx := s8_x_5) (decHints s8_P 14 [15823452343960214496]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 2170205185142300190
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16]
def s9_QM : List Nat := [1,32,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,1,2,5]]
def s9_d_1 : List (List Nat) := [[w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w3,w1,w2],[w1,w2],[w13,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 3 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 3) (nx := s9_x_2) (decHints s9_P 5 [274960]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 10087091182199671804
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (3689348814741910323,2,[2,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,3,[2,1,0],true),(3689348814741910323,2,[2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(1,[(3,0,2),(1,0,1)]),(1,[(3,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,256,512,2048,32768]
def s10_QM : List Nat := [1,2,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 9 9 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,5,1,4,9,10,6,11,3,7,8]]
def s10_d_3 : List (List Nat) := [[w3,w47,w19,w22],[w48,w3,w19,w22],[w3,w4,w49,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 3 [2596]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 3 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w3,w4,w19,w22],[w3,w47,w4,w2,w22],[w48,w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 3) (nx := s10_x_3) (decHints s10_P 22 [9441322828711600706,101385041]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 17 [10812602919042429664,123273]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 287671815721845758
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s11_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2272]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 1148998387256922098
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,16,32,64,128,256,512,1024,2048]
def s12_QM : List Nat := [1,4,8,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2784]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 3381691970726276846
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s13_QM : List Nat := [1,16,256,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 9263904375528488946
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,7,[4,3,2,1],true) := mkSlice (w := 1) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (47851476196393130,5,[2,4,1],true) := mkSlice (w := 1) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (723401728380766730,4,[3,4,1],true) := mkSlice (w := 1) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (18446462603027742720,4,[3,2,0,1],true) := mkSlice (w := 16) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (14757170082422194176,3,[3,2,0],true) := mkSlice (w := 18) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,7,[4,3,2,1],true),(71777214294589695,7,[0,1,2,4],false),(14757395258967641292,6,[0,2,3,4],false),(47851476196393130,5,[2,4,1],true),(3689348814741910323,5,[0,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(1229782938247303441,4,[2,3,4],false),(57421771435671756,4,[0,2,4],false),(14355442858917939,4,[0,2,4],false),(217020518514230019,4,[0,3,4],false),(723401728380766730,4,[3,4,1],true),(9838263505978427528,4,[2,3,4],false),(4919131752989213764,4,[2,3,4],false),(18446462603027742720,4,[3,2,0,1],true),(12297641735351828480,3,[3,2,1],true),(14757170082422194176,3,[3,2,0],true)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(2,[(3,1,3)]),(6,[(1,0,1)]),(2,[(1,1,2),(3,1,3)]),(0,[(1,1,2)]),(2,[(1,1,2)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(2,[(0,0,1),(1,1,2)]),(3,[(3,0,2)]),(1,[(0,2,3),(1,2,3)]),(1,[(1,2,3)]),(2,[(1,1,2),(0,1,3)]),(1,[(3,2,3)]),(1,[(2,2,3),(3,2,3)]),(1,[(0,2,3),(3,2,3)]),(12,[(1,0,1)]),(1,[(3,2,3),(3,4,0)]),(10,[(1,1,2)]),(0,[(1,1,2),(2,0,2)]),(1,[(3,2,3),(3,4,1)]),(3,[(3,0,1),(3,3,2)]),(0,[(1,1,2),(0,4,0)]),(11,[(3,0,2),(1,0,1)]),(3,[(2,0,1)]),(1,[(1,2,3),(2,4,3)]),(0,[(1,1,2),(1,4,0)]),(11,[(1,0,1)]),(1,[(2,2,3),(3,4,0)]),(3,[(1,0,1)]),(2,[(0,1,3),(1,4,2)]),(0,[(1,0,2)]),(1,[(3,2,3),(1,2,3)]),(0,[(2,0,2)]),(1,[(3,2,3),(1,4,1)]),(0,[(2,0,2),(3,4,3)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,23,31],[0,2,3,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,8388608,2147483648]
def s14_QM : List Nat := [1,4,8,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 51 51 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[5,4,9,8,6,10,2,17,1,7,0,3,28,32,25,13],[21,31,18,15,26,36,22,65,16,20,51,53,54,58,59,12],[57,62,63,64,34,19,23,60,42,66,67,29,70,71,52,55],[56,61,68,87,48,44,69,75,80,83,84,86,11,30,72,73],[74,76,77,78,35,89,90,115,14,49,27,79,82,85,100,101],[113,114,116,117,119,120,121,50,37,41,38,81,91,94,95,96],[97,99,102,107,112,39,118,123,88,92,93,98,103,104,105,106],[108,109,110,111,43,122,124,125,126,127,47,46,24,33,40,45],[128]]
def s14_d_2 : List (List Nat) := [[w50,w51,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [7]) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w52,w4,w53,w54],[w55,w4,w40,w56],[w57,w3,w4,w53],[w58,w4,w53,w54],[w59,w58,w40,w56],[w60,w58,w40,w56],[w61,w62,w53,w40],[w50,w61,w62,w40],[w3,w62,w53,w54],[w60,w3,w53,w40],[w50,w60,w3,w40],[w11,w0,w53,w54],[w13,w14,w53,w54],[w63,w4,w53,w54],[w3,w64,w53,w54],[w65,w14,w40,w56],[w50,w13,w66,w40],[w67,w14,w40,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 1) (nx := s14_x_2) (decHints s14_P 2 [4023]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 18 = s14_d_3.length := rfl
def s14_d_4_0 : List (List Nat) := [[w68,w3,w4,w53,w40],[w50,w68,w3,w4,w40],[w3,w69,w4,w53,w54],[w70,w3,w4,w40,w56],[w3,w71,w4,w40,w56],[w52,w4,w53,w40,w56],[w52,w4,w40,w56,w54],[w50,w52,w4,w40,w56],[w72,w52,w4,w40,w56],[w73,w3,w4,w53,w54],[w57,w3,w4,w40,w56],[w74,w4,w75,w40,w56],[w76,w4,w75,w40,w56],[w58,w4,w40,w56,w77],[w78,w58,w79,w40,w56],[w78,w58,w62,w40,w56],[w58,w4,w40,w56,w54],[w78,w80,w58,w40,w56],[w78,w81,w58,w40,w56],[w78,w58,w4,w53,w40],[w50,w78,w58,w4,w40],[w58,w4,w53,w40,w56],[w50,w58,w4,w40,w56],[w78,w61,w79,w40,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 18) (nx := s14_x_3) (decHints s14_P 38 [5763407130069776181,14087175781416680561,14221711545983544176,188478041575873]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w78,w82,w3,w40,w56],[w78,w3,w79,w53,w40],[w50,w78,w3,w79,w40],[w78,w61,w62,w40,w56],[w61,w62,w40,w56],[w3,w62,w40,w56,w54],[w78,w83,w3,w40,w56],[w78,w3,w62,w53,w40],[w50,w78,w3,w62,w40],[w3,w62,w53,w40,w56],[w50,w3,w62,w40,w56],[w78,w3,w4,w53,w54],[w50,w78,w3,w4,w53],[w78,w61,w4,w53,w40],[w78,w0,w3,w53,w40],[w78,w13,w3,w53,w40],[w78,w74,w4,w40,w56],[w50,w57,w3,w4,w40],[w78,w57,w3,w4,w40],[w50,w78,w84,w4,w40],[w50,w78,w74,w4,w40],[w50,w78,w3,w85,w40],[w50,w78,w3,w86,w40],[w50,w78,w61,w4,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 18) (nx := s14_x_3) (decHints s14_P 30 [8625451866110211955,14085987172016702300,17433653496258806721,184095]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w50,w78,w0,w3,w40],[w50,w78,w13,w3,w40],[w87,w3,w4,w2,w40],[w87,w3,w4,w2,w56],[w0,w3,w2,w53,w54],[w13,w3,w2,w53,w54],[w14,w3,w4,w53,w54],[w11,w3,w4,w53,w54],[w88,w3,w4,w53,w54],[w87,w3,w4,w2,w53],[w87,w3,w4,w2,w54],[w63,w4,w40,w56,w54],[w3,w64,w40,w56,w54],[w84,w86,w2,w40,w56],[w50,w11,w0,w40,w56],[w65,w3,w2,w40,w56],[w50,w13,w14,w40,w56],[w50,w66,w3,w4,w40],[w89,w90,w2,w40,w56],[w76,w4,w91,w40,w56],[w3,w92,w91,w40,w56],[w3,w90,w91,w40,w56],[w72,w11,w0,w40,w56],[w67,w3,w2,w40,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 18) (nx := s14_x_3) (decHints s14_P 29 [13314549009214791455,14898712458653385660,14342834976926600062,32045]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_3 : List (List Nat) := [[w72,w13,w14,w40,w56],[w76,w4,w2,w93,w56],[w94,w95,w4,w22,w56],[w78,w58,w4,w96,w56],[w94,w58,w4,w22,w56],[w59,w58,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_3 : LevelN true s14_T 4 s14_d_4_3 := levelStep_fast (nl := 18) (nx := s14_x_3) (decHints s14_P 4 [81450877]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := ((s14_d_4_0 ++ s14_d_4_1) ++ (s14_d_4_2 ++ s14_d_4_3))
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append (LevelN_append s14_l_4_0 s14_l_4_1) (LevelN_append s14_l_4_2 s14_l_4_3))
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 78 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w68,w3,w4,w40,w56],[w3,w69,w4,w53,w40,w56],[w3,w69,w4,w40,w56,w54],[w50,w3,w69,w4,w40,w56],[w72,w3,w69,w4,w40,w56],[w52,w4,w40,w56],[w3,w4,w97,w40,w56],[w73,w3,w4,w53,w40,w56],[w73,w3,w4,w40,w56,w54],[w50,w73,w3,w4,w40,w56],[w72,w73,w3,w4,w40,w56],[w3,w4,w75,w40,w56,w54],[w50,w3,w4,w75,w40,w56],[w72,w3,w4,w75,w40,w56],[w78,w3,w4,w40,w56,w77],[w3,w4,w2,w53,w40,w77],[w50,w3,w4,w2,w40,w77],[w78,w58,w4,w2,w40,w56],[w58,w4,w2,w40,w56],[w78,w3,w79,w2,w40,w56],[w78,w3,w4,w2,w53,w40],[w50,w78,w3,w4,w2,w40],[w78,w58,w4,w40,w56],[w58,w4,w40,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 78) (nx := s14_x_4) (decHints s14_P 178 [3461457095310137173,279138753731604709,10903429728635690937,8318961690113987472,6655682731080606558,13500440383308643372,4122426198489324851,6022090706564218057,3391048151238689687,2936584653680431320,8552530135128011704,3122533125609452940,4288049934670452933,13222217653247497472,15121917485042024386,1151849445996199538,692]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w78,w3,w79,w40,w56],[w78,w3,w62,w40,w56],[w3,w62,w40,w56],[w78,w3,w4,w40,w56,w54],[w78,w3,w4,w53,w40,w56],[w78,w3,w4,w53,w40],[w50,w78,w3,w4,w40,w56],[w50,w78,w3,w4,w40],[w50,w3,w4,w2,w53,w56],[w72,w3,w4,w2,w53,w40],[w3,w4,w2,w53,w40,w54],[w3,w4,w2,w53,w56,w54],[w3,w4,w2,w53,w54],[w88,w3,w4,w40,w56,w54],[w50,w3,w4,w2,w40,w54],[w72,w3,w4,w2,w56,w54],[w50,w84,w4,w2,w40,w56],[w50,w74,w4,w2,w40,w56],[w74,w4,w2,w40,w56],[w50,w3,w85,w2,w40,w56],[w50,w3,w86,w2,w40,w56],[w50,w0,w3,w2,w40,w56],[w50,w13,w3,w2,w40,w56],[w50,w14,w3,w4,w40,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 78) (nx := s14_x_4) (decHints s14_P 182 [11038928202930392939,9293020558226345250,15215331621288812459,17082698946484343037,18293575383921160675,17352386466277822241,15202129306559511856,2373413496600006429,1366117966956001807,3450593845870391931,17930289456039797503,17739658526601527072,4268149901712972593,4571980519943827983,4308832429470065649,4567764100212461371,12743000074862756855,802473113684920195,3404285015860967275,17957749201608418042,14208614483289714672,2261639476935068477,806702950179605398,3394681798684848]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w50,w11,w3,w4,w40,w56],[w50,w72,w3,w4,w2,w40],[w50,w72,w3,w4,w2,w56],[w72,w89,w4,w2,w40,w56],[w72,w76,w4,w2,w40,w56],[w76,w4,w2,w40,w56],[w72,w3,w92,w2,w40,w56],[w72,w3,w90,w2,w40,w56],[w72,w3,w4,w91,w40,w56],[w72,w0,w3,w2,w40,w56],[w72,w13,w3,w2,w40,w56],[w72,w14,w3,w4,w40,w56],[w72,w11,w3,w4,w40,w56],[w72,w3,w4,w2,w93,w56],[w94,w3,w4,w22,w56],[w58,w4,w2,w22,w56,w77],[w78,w58,w4,w22,w56,w77],[w78,w3,w62,w22,w56,w77],[w78,w3,w4,w96,w56],[w78,w94,w3,w4,w22,w56],[w98,w78,w58,w4,w22,w56],[w78,w58,w79,w2,w22,w56],[w78,w58,w62,w2,w22,w56],[w78,w80,w58,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 78) (nx := s14_x_4) (decHints s14_P 101 [17590868771158929589,13463546117685194548,8947292632056297136,17976152624363985963,4290276306868743585,13376811431692907484,17490979000660503920,17704198153436597186,2489298677078970291,5908767504386312389,1224204921974023157,9055424928958561460]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3 : List (List Nat) := [[w78,w81,w58,w2,w22,w56],[w78,w61,w79,w2,w22,w56],[w78,w82,w3,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 78) (nx := s14_x_4) (decHints s14_P 11 [2670541450131864607,215224561]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := ((s14_d_5_0 ++ s14_d_5_1) ++ (s14_d_5_2 ++ s14_d_5_3))
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append (LevelN_append s14_l_5_0 s14_l_5_1) (LevelN_append s14_l_5_2 s14_l_5_3))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 75 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[w3,w4,w2,w99,w56],[w3,w4,w2,w22,w56,w100],[w68,w3,w4,w2,w22,w56],[w3,w69,w4,w40,w56],[w52,w4,w2,w22,w56],[w3,w4,w2,w22,w56,w101],[w3,w4,w2,w97,w22,w56],[w73,w3,w4,w40,w56],[w102,w4,w2,w22,w56],[w3,w4,w75,w40,w56],[w3,w4,w2,w40,w56,w77],[w78,w3,w4,w2,w40,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 75) (nx := s14_x_5) (decHints s14_P 361 [44497115820409313,5340777806049607688,4036920842005122586,7904114492984004920,4675162166339702294,1131249158436622350,3460423907070379358,4121897104780953856,16234663070638751417,3802974475291345217,4692242709005849379,1589230468432241828,1406114869033510070,432651323390444558,3537634141329015590,16394010329367304014,8463800213534094786,14896000137663058741,1865638265103369154,16289012098152665646,16502629404881591857,12685426314732314117,816564580146136497,12745251856258826421,1984320507265927948,2106511983809090816,9347704866252955321,121599526490362368,3363714419470]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w78,w3,w4,w40,w56],[w3,w4,w2,w53,w40,w56],[w3,w4,w2,w40,w56,w54],[w50,w3,w4,w2,w40,w56],[w72,w3,w4,w2,w40,w56],[w3,w4,w2,w93,w56],[w3,w4,w75,w22,w56,w77],[w78,w3,w4,w2,w22,w56,w77],[w78,w3,w4,w22,w56,w77],[w103,w4,w2,w22,w56],[w3,w104,w2,w22,w56],[w3,w4,w2,w96,w56],[w98,w78,w3,w4,w22,w56],[w78,w58,w4,w2,w22,w56],[w58,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 75) (nx := s14_x_5) (decHints s14_P 369 [5834203283788158876,8138955546164034354,13983122805550544923,6468748349118643033,17848463683651052956,17415735331630603521,10604918341895659217,1034567564866728083,13824853341032623596,16284979800379957745,10633909167581083422,2004930556968319803,1995369579622232607,1011923396041882383,18008648266592255535,17077786188903883570,285186116111961947,18430924007223182895,3601208362918752048,17803838599862383647,17452644406912086819,17708111657288047490,13174392577005600595,17518915688276214193,2163387113072091713,1034453559128622562,5905538847793817903,10043578025356512059,13906287777449757442,13623337170483224459,424497266938672116,17632923154202879006,11391261650024784275,16509635834696054752,3316901675412889093,18099698298179532831,6102624343782776913,2254630308805130527,7060535103527642314,3133875295779888683,5269031309928477711,13065209407509695742,50763663364322]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := [[w78,w3,w79,w2,w22,w56],[w78,w3,w62,w2,w22,w56],[w3,w62,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 75) (nx := s14_x_5) (decHints s14_P 76 [14180180522004332364,11389569345035899428,1138813610206445346,12376442129511276798,2261611050983668767,13974918378432820007,1308048362402975986,1094994413536678942,129685921335]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := (s14_d_6_0 ++ (s14_d_6_1 ++ s14_d_6_2))
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append s14_l_6_0 (LevelN_append s14_l_6_1 s14_l_6_2))
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 30 = s14_d_6.length := rfl
def s14_d_7_0 : List (List Nat) := [[w3,w69,w4,w2,w22,w56],[w73,w3,w4,w2,w22,w56],[w3,w105,w4,w2,w22,w56],[w106,w3,w4,w2,w22,w56],[w3,w4,w2,w40,w56],[w3,w4,w75,w2,w22,w56],[w3,w4,w2,w22,w56,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 30) (nx := s14_x_6) (decHints s14_P 394 [2162262280983650529,2284188682265126372,16576639806715562014,14055178165309138449,1880993783080377857,1014180806242225473,2189142772967869976,2189169850665141312,4116325489410060848,4748507738955374905,1733901327246169758,3342003393947766291,4123360071975671393,1591525768630542817,7497951423687954958,7020655976543838494,2563553013712173358,5817173025076546476,841060063969545132,3364754904412326828,7911699645761237739,2175184523711989440,6796460291562463269,16167396959874736144,12684531151664775297,2165057008336309761,145514544338443867,6104014623262093397,2315424515584511247,7255625220900827787,699096351971379986,12885275527905020880,5448031203363173555,235518392]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := [[w98,w3,w4,w2,w22,w56],[w78,w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 30) (nx := s14_x_6) (decHints s14_P 136 [72918786688852448,584909464344594016,3003910305363327920,6782949209501869342,5322046073005201888,8139237052791826901,140295168599251730,3322391784684903889,6125632008607632904,2451538581326090672,1949410868155570976,15118584918411320172,8082214914]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := (s14_d_7_0 ++ s14_d_7_1)
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append s14_l_7_0 s14_l_7_1)
def s14_x_7 := toC16 s14_d_7
theorem s14_n_7 : 9 = s14_d_7.length := rfl
def s14_d_8 : List (List Nat) := [[w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := levelStep_fast (nl := 9) (nx := s14_x_7) (decHints s14_P 23 [873282976181391338,14251026292035576262,1999810]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 9 := lowSearch s14_B s14_l_8 (by decide +kernel)

def s15_T : Nat := 9868230257313775394
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,16,20),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,7,[0,1,3,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,8,9,10,11,12,13,14,15,17,20,21,22,23,27,31],[0,2,3,4,6,7,16,18,19,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,32,256,512,1024,2048,4096,8192,16384,32768,131072,1048576,2097152,4194304,8388608,134217728,2147483648]
def s15_QM : List Nat := [1,4,8,16,64,128,65536,262144,524288,16777216,33554432,67108864,268435456,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_7 : List (List Nat) := [[w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [118752]) s15_cfg (LevelN_nil true s15_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 44942022399732360
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,7,[0,1,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,7,9,11,13,15,16,17,18,19,20,23],[0,1,2,4,5,6,8,10,12,14,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,8388608]
def s16_QM : List Nat := [1,2,4,16,32,64,256,1024,4096,16384,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_7 : List (List Nat) := [[w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [118752]) s16_cfg (LevelN_nil true s16_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 2893606913523066920
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [8,32]
def s17_QM : List Nat := [1,2,4,16,64,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 63 2 6 64 65 4095 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,3,2]]
def s17_d_1 : List (List Nat) := [[w0,w14],[w11,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w0,w3,w2],[w11,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [16]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 4 [4896]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 3182967604875373612
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32]
def s18_QM : List Nat := [1,2,16,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 3 5 32 1057 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3]]
def s18_d_1 : List (List Nat) := [[w4,w107],[w108,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 2 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w4,w1,w2],[w13,w4,w2],[w14,w4,w2],[w12,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 2) (nx := s18_x_1) (decHints s18_P 2 [16]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 4 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 4) (nx := s18_x_2) (decHints s18_P 4 [12816]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 210546495264129772
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,128,512]
def s19_QM : List Nat := [1,2,16,256,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2]]
def s19_d_5 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 9 [530506187805152]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 12604078830129950442
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,6,7,9,10,11,13,15],[0,2,4,8,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,32768]
def s20_QM : List Nat := [1,4,16,256,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [2016]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 12461650318627745008
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,64,128,1024,2048,8192,32768]
def s21_QM : List Nat := [1,2,4,8,256,512,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [1504]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 9870352142957185274
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s22_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 9851774511022115000
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,128,2048,32768]
def s23_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12442509728149187756
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,128]
def s24_QM : List Nat := [1,2,16,64]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 15 4 4 16 4369 65535 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 3 := lowSearch s24_B s24_l_2 (by decide +kernel)

def s25_T : Nat := 9851902140270312652
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (71777214294589695,5,[0,2,1,4],false) := mkSlice (w := 0) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (3689348814741910323,4,[2,3,4],false) := mkSlice (w := 0) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (23925738098196565,4,[2,1,4],false) := mkSlice (w := 0) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_13 : SliceProp true s25_R s25_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_14 : SliceProp true s25_R s25_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,6,[2,1,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(71777214294589695,5,[0,2,1,4],false),(3689348814741910323,4,[2,3,4],false),(1229782938247303441,4,[2,3,4],false),(2459565876494606882,4,[2,3,4],false),(5787213827046133840,4,[1,3,4],false),(11574427654092267680,4,[1,3,4],false),(23925738098196565,4,[2,1,4],false),(67555025218437360,4,[0,1,4],false),(18374966859414961920,4,[1,0,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(17361376567555522560,3,[3,1,0],true),(71776119077928960,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_14
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(1,[(1,1,2)]),(6,[(0,0,1)]),(5,[(0,0,1)]),(1,[(3,1,3)]),(1,[(3,1,3),(1,1,2)]),(6,[(0,0,1),(0,0,2)]),(1,[(0,1,3),(1,1,2)]),(6,[(2,0,1)]),(5,[(2,0,1)]),(6,[(2,0,2),(2,0,1)]),(6,[(0,0,2)]),(6,[(2,0,2)]),(0,[(1,2,3),(0,4,0)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,6,7,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,4,5,8,9,16,17,18,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,64,128,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def s25_QM : List Nat := [1,2,16,32,256,512,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 28 28 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[5,3,2,10,0,4,6,1,11,8,12,7,15,9,28,29],[30,22,13,18,36,16,31,32,33,23,34,35,37,39,14,19],[17,38,40,20,21,24,25,26,27,41,42,43,44,45]]
def s25_d_3 : List (List Nat) := [[w3,w4,w109,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w110,w4,w2,w22,w56],[w17,w4,w111,w22,w56],[w112,w113,w3,w4,w56],[w112,w3,w4,w114,w56],[w115,w3,w4,w56,w116],[w117,w115,w3,w4,w56],[w118,w16,w3,w4,w56],[w16,w3,w4,w119,w56],[w120,w3,w4,w22,w56],[w3,w4,w121,w22,w56],[w122,w3,w4,w22,w56],[w122,w3,w4,w123,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 1) (nx := s25_x_3) (decHints s25_P 8 [264670295394913356]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 12 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w124,w4,w2,w22,w56],[w17,w4,w2,w22,w56,w125],[w126,w17,w4,w2,w22,w56],[w112,w16,w3,w4,w56],[w16,w3,w4,w22,w127,w56],[w115,w16,w3,w4,w22,w56],[w115,w16,w3,w4,w56],[w113,w16,w3,w4,w22,w56],[w16,w3,w4,w22,w56,w116],[w117,w16,w3,w4,w22,w56],[w16,w3,w4,w114,w22,w56],[w16,w3,w4,w22,w56,w125],[w126,w16,w3,w4,w22,w56],[w3,w4,w2,w22,w128,w56],[w3,w4,w2,w128,w123,w56],[w129,w3,w4,w2,w123,w56],[w130,w3,w4,w2,w22,w56],[w3,w4,w111,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 12) (nx := s25_x_4) (decHints s25_P 103 [813809207431471684,3701021126698086835,440133803104254811,3741201624387203555,8864891575389117387,13308259715093609563,6925580960772373709,9252694045007202084,13239075189621758786,137900937]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 18 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w17,w4,w2,w22,w56],[w131,w4,w2,w22,w56],[w16,w3,w4,w22,w56],[w3,w4,w2,w22,w123,w56],[w3,w4,w2,w123,w56],[w48,w3,w4,w2,w56],[w3,w4,w2,w22,w56,w132],[w133,w3,w4,w2,w22,w56],[w3,w4,w2,w22,w56,w125],[w126,w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 18) (nx := s25_x_5) (decHints s25_P 312 [10428540020031627492,12877113706647621817,6946240456097607205,13372982134833178118,11723073861285099920,13488534931390872619,486891995772214219,3657905888435703301,2748361272469837180,3977016287595397216,16163571408479719447,1014401056364748880,12905963824337760736,3666218037743778865,9081066666628284897,2604211320895394275,1704346908121948198,12728368876371314712,1010301658923054968,5416576405970542694,9422418981079960107,3978698837293074433,4324619205154967063,3124138106047394568,307945154265916]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 10 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 10) (nx := s25_x_6) (decHints s25_P 25 [1563566332883219172,16648699174745852859,29465367]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 4220999370211066
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s26_B s19_B s19_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19],[0,2,8,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288]
def s26_QM : List Nat := [1,4,256,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [126944]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 9404222468949967490
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [2,128]
def s27_QM : List Nat := [1,4,8,16,32,64]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 63 2 6 64 65 4095 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,3,2,1]]
def s27_d_1 : List (List Nat) := [[w11,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 1 = s27_d_1.length := rfl
def s27_d_2 : List (List Nat) := [[w0,w3,w2],[w11,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 1) (nx := s27_x_1) (decHints s27_P 2 [0]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 2 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 2) (nx := s27_x_2) (decHints s27_P 4 [12816]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 9425614893602472654
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true),(18374966859414961920,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,6,7,9,15],[0,4,5,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,64,128,512,32768]
def s28_QM : List Nat := [1,16,32,256,1024,2048,4096,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,4,5,3,2,6]]
def s28_d_3 : List (List Nat) := [[w3,w4,w2,w31],[w52,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 2 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w3,w4,w2,w19,w22],[w73,w3,w4,w2,w22],[w3,w47,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 2) (nx := s28_x_3) (decHints s28_P 8 [289681426]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 3 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 3) (nx := s28_x_4) (decHints s28_P 10 [103448937913312]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 9260191170141802190
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,6,7,9,10,11,14,15,17,23,31],[0,4,5,8,12,13,16,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,64,128,512,1024,2048,16384,32768,131072,8388608,2147483648]
def s29_QM : List Nat := [1,16,32,256,4096,8192,65536,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := [[w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [135136]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 1880844493789993498
def s30_R : List Nat := [0,1,2]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide)) (by decide +kernel)
def s30_PM : List Nat := [2,8,16]
def s30_QM : List Nat := [1,4,32,64,128]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 31 3 5 32 1057 32767 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3]]
def s30_d_1 : List (List Nat) := [[w3,w6],[w134,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_1 : LevelN true s30_T 1 s30_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 0) rfl rfl (by decide +kernel)
def s30_x_1 := toC16 s30_d_1
theorem s30_n_1 : 2 = s30_d_1.length := rfl
def s30_d_2 : List (List Nat) := [[w3,w1,w2],[w17,w3,w2],[w3,w69,w2],[w16,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 2) (nx := s30_x_1) (decHints s30_P 2 [16]) s30_cfg s30_l_1 s30_n_1 rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 4 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 4) (nx := s30_x_2) (decHints s30_P 4 [12816]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 9868100308783237362
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s31_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s31_B s24_B s24_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true),(1085102592571150095,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,4,5,6,7,11,15],[0,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,16,32,64,128,2048,32768]
def s31_QM : List Nat := [1,4,8,256,512,1024,4096,8192,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,4,5,3,2,6]]
def s31_d_3 : List (List Nat) := [[w3,w4,w49,w22],[w135,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 2 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w3,w47,w4,w2,w22],[w136,w3,w4,w2,w22],[w3,w4,w22,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 2) (nx := s31_x_3) (decHints s31_P 8 [289681426]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 3 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 3) (nx := s31_x_4) (decHints s31_P 13 [1015017815576288224]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 9259558624538169218
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(281470681808895,6,[0,1,3,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,7,8,9,10,11,15,23,31],[0,2,3,4,5,6,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,128,256,512,1024,2048,32768,8388608,2147483648]
def s32_QM : List Nat := [1,4,8,16,32,64,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := [[w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [126944]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 9272490169774014638
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s33_B s3_B s3_L (by decide +kernel)
def s33_Z : List SliceD := [(14757395258967641292,3,[3,2,0],true)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,7,15],[0,4,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,32,128,32768]
def s33_QM : List Nat := [1,16,64,256,512,1024,2048,4096,8192,16384]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 772942080207620794
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide)) (by decide +kernel)
def s34_PM : List Nat := [2,8,16,32,128,512,2048]
def s34_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_3 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 9259681958819069870
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s35_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s35_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (57421771435671756,3,[4,2,0],true) := mkSlice (w := 2) s35_B s3_B s3_L (by decide +kernel)
def s35_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false),(14757395258967641292,4,[4,3,2,0],true),(17361641481138401520,4,[0,1,3,4],false),(57421771435671756,3,[4,2,0],true)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,5,7,8,9,10,11,12,13,14,15,23,31],[0,4,6,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,4,8,32,128,256,512,1024,2048,4096,8192,16384,32768,8388608,2147483648]
def s35_QM : List Nat := [1,16,64,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 4 4 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,2,5,4,6,7,8,3,17,10,12,13,14,15,16],[9,11,18,19,20,26,27,28,29,21,22,23,24,25,30,31],[32,33]]
def s35_d_3 : List (List Nat) := [[w73,w0,w137,w56],[w17,w69,w137,w56],[w138,w2,w137,w56],[w139,w2,w137,w56],[w140,w4,w137,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 5 = s35_d_3.length := rfl
def s35_d_4_0 : List (List Nat) := [[w3,w4,w2,w141,w56],[w0,w4,w2,w137,w56],[w73,w0,w3,w22,w56],[w17,w4,w2,w137,w56],[w17,w3,w69,w22,w56],[w3,w4,w2,w142,w56],[w14,w4,w2,w137,w56],[w138,w3,w2,w22,w56],[w12,w4,w2,w137,w56],[w143,w4,w2,w137,w56],[w131,w4,w2,w137,w56],[w3,w69,w4,w137,w56],[w73,w3,w4,w137,w56],[w3,w4,w2,w56,w144],[w145,w3,w4,w2,w56],[w3,w4,w2,w146,w56],[w3,w147,w2,w22,w56],[w3,w4,w148,w22,w56],[w3,w4,w2,w149,w56],[w139,w3,w2,w22,w56],[w140,w3,w4,w22,w56],[w3,w4,w2,w150,w56],[w106,w3,w69,w22,w56],[w3,w69,w4,w56,w125]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4_0 : LevelN true s35_T 4 s35_d_4_0 := levelStep_fast (nl := 5) (nx := s35_x_3) (decHints s35_P 14 [33218653442093892]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_d_4_1 : List (List Nat) := [[w73,w3,w105,w22,w56],[w73,w3,w4,w56,w125],[w3,w4,w2,w151,w56],[w3,w4,w2,w93,w56],[w3,w104,w2,w22,w56],[w152,w3,w4,w2,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4_1 : LevelN true s35_T 4 s35_d_4_1 := levelStep_fast (nl := 5) (nx := s35_x_3) (decHints s35_P 0 []) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_d_4 : List (List Nat) := (s35_d_4_0 ++ s35_d_4_1)
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := (LevelN_append s35_l_4_0 s35_l_4_1)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 30 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w0,w3,w4,w2,w22,w56],[w17,w3,w4,w2,w22,w56],[w14,w3,w4,w2,w22,w56],[w12,w3,w4,w2,w22,w56],[w3,w4,w2,w137,w56],[w143,w3,w4,w2,w22,w56],[w3,w4,w2,w22,w56,w153],[w154,w3,w4,w2,w22,w56],[w131,w3,w4,w2,w22,w56],[w3,w69,w4,w2,w22,w56],[w3,w69,w4,w22,w56],[w73,w3,w4,w22,w56],[w3,w105,w4,w2,w22,w56],[w106,w3,w4,w2,w22,w56],[w3,w4,w75,w2,w22,w56],[w98,w3,w4,w2,w22,w56],[w3,w4,w2,w56,w125]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 30) (nx := s35_x_4) (decHints s35_P 82 [3510188261869245188,13351830576592587686,18152648563385632951,13191653549362252816,1216688483301659267,272708693853410594,13526219928101497803,13]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 17 = s35_d_5.length := rfl
def s35_d_6 : List (List Nat) := [[w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 17) (nx := s35_x_5) (decHints s35_P 40 [6561189405353390356,16146444882413663930,183283854761071793,919984]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 549447538443290528
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s36_B s0_B s0_L (by decide +kernel)
def s36_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [32,128,256,512,1024]
def s36_QM : List Nat := [1,2,4,8,16,64,2048,4096,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_5 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [53216]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T : Nat := 49168012521942540
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s37_B s12_B s12_L (by decide +kernel)
def s37_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[2,3,9,10,11,13,15,17,18,19,21,23],[0,1,4,5,6,7,8,12,14,16,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [4,8,512,1024,2048,8192,32768,131072,262144,524288,2097152,8388608]
def s37_QM : List Nat := [1,2,16,32,64,128,256,4096,16384,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_5 : List (List Nat) := [[w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [736]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T : Nat := 11022728281475029240
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s38_B s17_B s17_L (by decide +kernel)
def s38_Z : List SliceD := [(17361641481138401520,4,[3,0,1],true)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[3,4,5,6,7,11,12,15],[0,1,2,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [8,16,32,64,128,2048,4096,32768]
def s38_QM : List Nat := [1,2,4,256,512,1024,8192,16384]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 1079191527864536826
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s39_B s18_B s18_L (by decide +kernel)
def s39_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s39_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [1504]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 9260105081817301122
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s40_B s5_B s5_L (by decide +kernel)
def s40_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,7,15],[0,2,3,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [2,128,32768]
def s40_QM : List Nat := [1,4,8,16,32,64,256,512,1024,2048,4096,8192,16384]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 8191 3 13 8192 67117057 549755813887 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [2016]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T : Nat := 1074687859516641002
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s41_B s17_B s17_L (by decide +kernel)
def s41_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [2,8,32,64,128,512,1024,2048]
def s41_QM : List Nat := [1,4,16,256,4096,8192,16384,32768]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 5 := lowSearch s41_B s41_l_4 (by decide +kernel)

def s42_T : Nat := 863015447165537274
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s42_B s30_B s30_L (by decide +kernel)
def s42_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [2,8,16,32,64,128,256,512,2048]
def s42_QM : List Nat := [1,4,1024,4096,8192,16384,32768]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [1504]) s42_cfg (LevelN_nil true s42_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 5 := lowSearch s42_B s42_l_4 (by decide +kernel)

def s43_T : Nat := 790393795055717112
def s43_R : List Nat := [0,1,2,3]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s43_B s5_B s5_L (by decide +kernel)
def s43_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [8,16,32,64,128,512,2048]
def s43_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_4 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_4 : LevelN true s43_T 4 s43_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [1504]) s43_cfg (LevelN_nil true s43_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 5 := lowSearch s43_B s43_l_4 (by decide +kernel)

def s44_T : Nat := 211109453807616750
def s44_R : List Nat := [0,1,2,3]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
def s44_Z : List SliceD := []
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := fun _ h => by cases h
def s44_C : List (Nat × List (Nat × Nat × Nat)) := []
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide)) (by decide +kernel)
def s44_PM : List Nat := [2,4,8,32,64,128,512]
def s44_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := []
def s44_d_3 : List (List Nat) := [[w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_3 : LevelN true s44_T 3 s44_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 0 []) s44_cfg (LevelN_nil true s44_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 4 := lowSearch s44_B s44_l_3 (by decide +kernel)

def stop_T : Nat := 9851624403862617838
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[0,4,1,3,5],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,8,[0,4,2,1,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[5,3,2,1,4],true) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (67555025218437360,7,[0,4,1,5],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (11574427654092267680,7,[5,3,1,4],true) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (281470681808895,7,[0,2,1,3,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,1,4,3,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,4,1,2,3],false) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18374966859414961920,7,[1,0,4,2,5],false) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17361376567555522560,6,[0,1,3,5],false) := mkSlice (w := 20) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71777214277877760,6,[0,4,2,1],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4222189076152335,6,[0,1,4,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (6148820867675914240,6,[2,1,3,5],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (93823560602965,6,[2,1,3,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (47851476196393130,6,[5,2,1,4],true) := mkSlice (w := 1) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (45036683478958240,5,[1,5,4],true) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689348814741910323,6,[2,0,4,3,5],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (2459565876494606882,5,[3,5,4,2],true) := mkSlice (w := 1) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1095216660735,5,[0,2,1,5],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (71776119077928960,5,[0,2,1,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1085102592318504960,5,[0,1,4,3],false) := mkSlice (w := 32) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (264913582878960,5,[0,1,3,5],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1080880403494997760,5,[1,0,4,5],false) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (56294136361779,5,[0,2,3,5],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3472328296227680304,5,[0,4,3,5],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (12297829379609722880,5,[3,2,1,4],true) := mkSlice (w := 33) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (12297641735351828480,5,[1,2,3,5],false) := mkSlice (w := 17) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (723401728380766730,5,[5,3,4,1],true) := mkSlice (w := 1) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (88304527626320,4,[1,3,5],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (2814792717434890,4,[5,4,1],true) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (2459528347070365696,4,[2,3,5],false) := mkSlice (w := 17) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1229764173535182848,4,[2,3,5],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (47851476185251840,4,[1,2,4],true) := mkSlice (w := 33) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (365072220245,4,[2,1,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (11574251045037015040,4,[1,3,5],false) := mkSlice (w := 21) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (723401728212336640,4,[3,1,4],true) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (23925373025976320,4,[2,1,5],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (18764712120593,4,[2,3,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,5,4],true) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (52982716575792,4,[0,3,5],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (1030792151280,4,[0,1,5],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (67553994426286080,4,[0,1,5],false) := mkSlice (w := 20) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (4222189075169280,4,[0,1,4],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (12249977906276641280,4,[5,2,4,1],true) := mkSlice (w := 9) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,1,2,3],false) := mkSlice (w := 48) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (18374686483949813760,4,[1,0,2,5],false) := mkSlice (w := 24) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (17361641477096079360,4,[3,1,0,4],true) := mkSlice (w := 36) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (16557098929935,4,[0,1,3,5],false) := mkSlice (w := 0) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (11574427651397386240,3,[3,1,4],true) := mkSlice (w := 37) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (720586935663331840,3,[5,4,1],true) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (64424509455,3,[0,1,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (17361376563513262080,3,[3,1,0],true) := mkSlice (w := 52) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (71776119061217280,3,[0,2,1],false) := mkSlice (w := 48) stop_B s24_B s24_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[0,4,1,3,5],false),(71777214294589695,8,[0,4,2,1,5],false),(12297829382473034410,8,[5,3,2,1,4],true),(18446462603027742720,8,[0,1,2,3,5],false),(67555025218437360,7,[0,4,1,5],false),(11574427654092267680,7,[5,3,1,4],true),(281470681808895,7,[0,2,1,3,5],false),(1085102592571150095,7,[0,1,4,3,5],false),(18446744069414584320,7,[0,4,1,2,3],false),(18374966859414961920,7,[1,0,4,2,5],false),(17361376567555522560,6,[0,1,3,5],false),(71777214277877760,6,[0,4,2,1],false),(4222189076152335,6,[0,1,4,5],false),(6148820867675914240,6,[2,1,3,5],false),(93823560602965,6,[2,1,3,5],false),(47851476196393130,6,[5,2,1,4],true),(45036683478958240,5,[1,5,4],true),(3689348814741910323,6,[2,0,4,3,5],false),(2459565876494606882,5,[3,5,4,2],true),(1095216660735,5,[0,2,1,5],false),(71776119077928960,5,[0,2,1,5],false),(1085102592318504960,5,[0,1,4,3],false),(264913582878960,5,[0,1,3,5],false),(1080880403494997760,5,[1,0,4,5],false),(56294136361779,5,[0,2,3,5],false),(3472328296227680304,5,[0,4,3,5],false),(12297829379609722880,5,[3,2,1,4],true),(12297641735351828480,5,[1,2,3,5],false),(723401728380766730,5,[5,3,4,1],true),(88304527626320,4,[1,3,5],false),(2814792717434890,4,[5,4,1],true),(2459528347070365696,4,[2,3,5],false),(1229764173535182848,4,[2,3,5],false),(47851476185251840,4,[1,2,4],true),(365072220245,4,[2,1,5],false),(11574251045037015040,4,[1,3,5],false),(723401728212336640,4,[3,1,4],true),(23925373025976320,4,[2,1,5],false),(18764712120593,4,[2,3,5],false),(2314885530818453536,4,[3,5,4],true),(52982716575792,4,[0,3,5],false),(1030792151280,4,[0,1,5],false),(67553994426286080,4,[0,1,5],false),(4222189075169280,4,[0,1,4],false),(12249977906276641280,4,[5,2,4,1],true),(18446462598732840960,4,[0,1,2,3],false),(18374686483949813760,4,[1,0,2,5],false),(17361641477096079360,4,[3,1,0,4],true),(16557098929935,4,[0,1,3,5],false),(11574427651397386240,3,[3,1,4],true),(720586935663331840,3,[5,4,1],true),(64424509455,3,[0,1,5],false),(17361376563513262080,3,[3,1,0],true),(71776119061217280,3,[0,2,1],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(0,[(2,0,2)]),(2,[(2,2,3),(1,1,3)]),(2,[(1,1,3)]),(5,[(1,1,2)]),(36,[(1,0,1)]),(9,[(2,1,2),(3,0,3)]),(9,[(2,1,2),(1,0,4)]),(9,[(2,1,2),(3,0,4)]),(2,[(2,0,3),(1,1,3)]),(2,[(1,0,3)]),(0,[(0,0,2),(1,5,4)]),(2,[(2,0,3)]),(9,[(0,0,1),(3,5,4)]),(5,[(2,0,2)]),(15,[(2,1,2),(2,0,2)]),(13,[(2,0,1)]),(33,[(3,0,1)]),(5,[(2,0,2),(1,1,2)]),(16,[(3,0,1)]),(13,[(1,1,2)]),(5,[(1,1,2),(1,4,0)]),(11,[(2,0,1),(1,2,3),(3,0,3)]),(3,[(1,3,4),(0,5,2)]),(9,[(2,1,2)]),(13,[(1,2,3),(0,4,0)]),(30,[(2,0,2)]),(3,[(3,1,2)]),(3,[(3,3,4),(3,1,2)]),(3,[(1,1,3)]),(9,[(2,1,2),(0,0,1)]),(3,[(1,1,3),(0,5,4)]),(4,[(2,0,1),(0,2,3)]),(3,[(1,1,3),(1,1,4)]),(5,[(1,1,2),(0,4,0)]),(5,[(1,1,2),(2,4,0)]),(3,[(3,1,3)]),(0,[(2,0,1),(1,2,4)]),(3,[(1,1,4)]),(0,[(2,0,1),(3,2,4)]),(3,[(3,1,4)]),(3,[(1,3,4)]),(9,[(0,0,1)]),(3,[(3,3,4)]),(0,[(1,2,3)]),(0,[(1,2,3),(2,0,2)]),(0,[(1,2,3),(0,5,4)]),(1,[(0,3,4),(2,0,3)]),(4,[(0,2,3)]),(0,[(1,2,3),(1,2,4)]),(0,[(1,2,4)]),(0,[(1,2,4),(2,0,2)]),(0,[(3,2,4)]),(0,[(3,2,4),(2,0,2)]),(9,[(3,0,4)]),(0,[(3,2,4),(1,3,4)]),(0,[(3,2,4),(1,3,4),(2,0,2)]),(0,[(3,3,4),(3,2,4)]),(0,[(3,3,4),(3,2,4),(2,0,2)]),(0,[(1,3,4),(2,0,2)]),(0,[(1,3,4),(2,5,2)]),(1,[(3,3,4),(2,0,3)]),(0,[(1,2,4),(1,5,3)]),(0,[(1,2,3),(1,5,4)]),(9,[(1,0,3)]),(0,[(3,3,4),(2,0,2)]),(9,[(1,0,1)]),(3,[(3,1,4),(1,0,1)]),(9,[(0,0,2),(1,0,1)]),(3,[(1,0,1)]),(4,[(3,2,3),(3,4,3)]),(13,[(1,1,2),(0,4,3)]),(16,[(0,0,1)]),(9,[(3,0,2),(1,0,1)]),(11,[(2,0,3)]),(0,[(0,2,4),(1,2,3)]),(3,[(0,1,4),(1,1,3)]),(0,[(3,2,4),(1,2,3)]),(3,[(3,1,4),(1,1,3)]),(9,[(3,0,4),(1,0,1)]),(46,[(3,0,3)]),(1,[(2,0,3)]),(0,[(2,2,3),(3,5,4)]),(3,[(2,1,3),(3,5,4)]),(0,[(2,2,3),(3,2,4)]),(3,[(2,1,3),(3,1,4)]),(3,[(2,1,3)]),(3,[(3,1,4),(2,0,1)]),(3,[(1,3,4),(2,5,1)]),(4,[(3,2,3)]),(13,[(1,2,3),(2,4,1)]),(3,[(1,0,1),(1,3,4)]),(49,[(3,1,2)]),(3,[(3,3,4),(1,0,1)]),(0,[(0,2,4),(1,2,4)]),(3,[(0,1,4),(1,1,4)]),(3,[(3,1,4),(0,1,4)]),(0,[(0,2,4)]),(3,[(0,1,4)]),(2,[(0,0,3)]),(9,[(0,0,4)]),(0,[(0,2,4),(1,0,2)]),(0,[(2,2,4)]),(3,[(2,1,4),(3,5,2)]),(0,[(2,2,4),(1,5,3)]),(3,[(2,1,4),(1,5,3)]),(3,[(2,1,4)]),(3,[(1,1,4),(2,5,1)]),(3,[(3,1,4),(1,3,4)]),(3,[(3,3,4),(3,1,4)]),(3,[(3,1,4),(1,5,3)]),(13,[(3,1,3),(1,4,2)]),(14,[(3,1,3),(1,4,2)]),(3,[(3,1,4),(2,5,3)]),(13,[(3,2,3),(2,4,1)]),(13,[(3,1,3)]),(3,[(1,3,4),(0,5,1)]),(24,[(1,2,3)]),(24,[(1,2,3),(0,4,1)]),(14,[(1,2,3),(0,4,0)]),(9,[(1,0,1),(0,2,4)]),(24,[(3,2,3)]),(9,[(3,0,1),(0,1,2)]),(13,[(3,2,3),(2,0,1)]),(9,[(3,0,1)]),(13,[(1,1,2),(2,4,3)]),(9,[(3,0,1),(3,0,4)]),(4,[(2,0,2),(0,2,3)]),(7,[(2,0,1)]),(3,[(3,0,1),(3,5,4)]),(3,[(3,0,1)]),(3,[(3,1,4),(3,0,1)]),(3,[(3,0,1),(1,3,4)]),(3,[(3,3,4),(3,0,1)]),(3,[(3,0,4)]),(9,[(0,1,2)]),(6,[(1,2,3),(2,5,4)]),(9,[(3,0,4),(0,1,2)]),(9,[(2,1,4),(0,1,2)]),(23,[(3,0,3)]),(0,[(0,0,1),(1,2,4)]),(9,[(2,1,2),(0,1,4)]),(32,[(2,1,2)]),(3,[(1,1,3),(2,5,4)]),(9,[(0,1,4)]),(0,[(2,0,4),(3,5,2)]),(12,[(3,2,3)]),(3,[(3,1,2),(1,1,3)]),(11,[(1,2,3)]),(9,[(3,0,3),(1,0,2)]),(9,[(2,0,2),(3,0,3)]),(9,[(3,0,3),(2,0,4)]),(23,[(2,0,2)]),(24,[(2,2,3)]),(13,[(2,0,1),(1,2,3)]),(3,[(3,1,2),(1,3,4)]),(3,[(3,1,2),(3,1,4)]),(11,[(0,1,3),(3,4,0)]),(9,[(0,0,2),(3,5,1)]),(0,[(0,1,2),(3,5,0)]),(11,[(0,1,3)]),(9,[(0,0,2),(3,5,4)]),(0,[(0,1,2),(3,5,4)]),(20,[(3,2,3)]),(9,[(0,0,2)]),(0,[(0,1,2)]),(11,[(2,1,3),(3,4,0)]),(9,[(3,0,2),(3,5,1)]),(0,[(2,1,2),(3,5,0)]),(11,[(2,1,3)]),(9,[(3,0,2)]),(0,[(2,1,2)]),(9,[(2,1,4)]),(12,[(0,1,3),(3,4,0)]),(9,[(2,3,4),(1,2,4)]),(9,[(3,2,4),(2,3,4)]),(9,[(0,2,4)]),(9,[(2,2,4),(3,5,1)]),(9,[(2,2,4)]),(0,[(1,2,3),(2,5,4)]),(4,[(3,1,2),(0,2,3)]),(12,[(2,1,2)]),(0,[(0,1,2),(1,2,3)]),(9,[(0,0,2),(1,0,3)]),(0,[(2,1,2),(1,2,3)]),(9,[(1,0,4)]),(9,[(3,0,2),(1,0,3)]),(9,[(2,3,4),(2,0,4)]),(9,[(2,0,4)]),(4,[(0,2,3),(1,2,3)]),(4,[(2,2,3),(3,2,3)]),(12,[(1,1,2)]),(3,[(3,1,3),(3,1,4)]),(0,[(0,1,2),(1,5,3)]),(0,[(0,1,2),(1,5,4)]),(9,[(0,0,2),(1,5,3)]),(13,[(3,1,3),(1,2,3)]),(13,[(3,2,3),(3,1,3)]),(0,[(2,1,2),(3,5,4)]),(0,[(0,2,4),(3,5,0)]),(0,[(0,2,4),(1,5,3)]),(0,[(2,2,4),(3,5,0)]),(0,[(2,2,4),(3,5,1)]),(9,[(3,0,4),(0,5,1)]),(9,[(3,0,4),(3,5,1)]),(9,[(0,2,4),(2,5,0)]),(9,[(3,0,4),(3,5,2)]),(0,[(0,1,4),(3,5,0)]),(0,[(0,1,4)]),(0,[(2,1,4),(3,5,0)]),(0,[(2,1,4),(1,5,2)]),(0,[(2,1,4),(3,5,2)]),(0,[(2,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,5,6,9,10,12,28,29,33,36,51,52,53,59,63],[0,4,8,17,20,21,24,25,32,34,35,38,39,49,54,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,32,64,512,1024,4096,268435456,536870912,8589934592,68719476736,2251799813685248,4503599627370496,9007199254740992,576460752303423488,9223372036854775808]
def stop_QM : List Nat := [1,16,256,131072,1048576,2097152,16777216,33554432,4294967296,17179869184,34359738368,274877906944,549755813888,562949953421312,18014398509481984,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 266 266 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[18,17,24,11,15,13,16,26,6,19,31,21,33,8,25,5],[14,9,32,4,12,2,1,36,23,3,34,28,7,22,41,10],[20,30,29,43,0,40,39,127,72,50,65,27,44,53,93,45],[213,78,48,107,46,42,58,87,84,67,35,77,188,82,61,66],[222,214,57,37,141,56,177,219,47,76,210,114,161,162,178,175],[38,52,85,123,94,96,80,132,201,217,49,71,83,95,120,266],[88,220,166,119,196,223,152,268,272,291,91,70,280,294,106,118],[105,273,274,276,277,292,296,89,215,267,271,275,283,288,299,328],[189,100,163,130,269,282,287,289,290,170,172,311,312,314,323,324],[325,346,348,351,81,98,134,97,54,278,281,284,286,293,295,300],[304,305,309,310,313,318,319,176,321,322,327,206,352,357,112,131],[150,270,279,285,195,297,298,308,315,316,320,329,335,338,339,344],[349,358,360,361,370,381,399,90,68,74,60,62,301,302,303,307],[317,326,331,332,340,347,350,354,355,359,362,363,371,372,174,380],[385,386,393,398,413,418,425,433,444,445,229,333,334,336,337,342],[343,345,353,356,364,365,366,367,373,378,379,382,384,394,395,397],[403,404,412,414,415,417,432,434,438,446,467]]
def stop_d_3 : List (List Nat) := [[w154,w155,w156,w123],[w157,w155,w4,w158],[w159,w156,w160,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [108]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 3 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w154,w161,w155,w4,w162],[w154,w155,w4,w162,w123],[w154,w155,w19,w160,w123],[w154,w163,w155,w4,w123],[w154,w155,w19,w123,w164],[w154,w155,w4,w165,w123],[w166,w154,w155,w19,w123],[w155,w4,w167,w22],[w154,w155,w4,w156,w22],[w155,w3,w156,w123,w56],[w154,w161,w155,w4,w168],[w154,w155,w4,w168,w123],[w155,w4,w158,w22,w169],[w155,w4,w158,w22],[w154,w170,w2,w160,w123],[w171,w172,w2,w22,w173],[w174,w171,w172,w2,w22],[w175,w172,w2,w22,w176],[w177,w172,w162,w22,w176],[w177,w4,w167,w22,w176],[w163,w143,w172,w123,w176],[w178,w179,w2,w160,w123],[w180,w3,w172,w123,w176],[w181,w172,w2,w22,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 3) (nx := stop_x_3) (decHints stop_P 21 [4826522755882828534,4827612449608789180,18392946356881993580,3323940067]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w181,w4,w2,w22,w182],[w183,w159,w123,w56,w176],[w159,w19,w160,w56,w164],[w159,w156,w123,w56,w176],[w106,w163,w159,w123,w176],[w181,w4,w172,w162,w22],[w181,w4,w167,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 3) (nx := stop_x_3) (decHints stop_P 5 [7058038776374950959]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 31 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w154,w174,w155,w4,w2,w169],[w154,w161,w155,w4,w2,w173],[w154,w174,w16,w155,w4,w22],[w154,w155,w4,w2,w123,w173],[w154,w174,w155,w4,w2,w123],[w154,w155,w4,w2,w22,w160],[w154,w155,w2,w123,w184],[w154,w155,w4,w2,w160,w123],[w154,w155,w4,w2,w123,w164],[w166,w154,w155,w4,w2,w123],[w154,w185,w155,w4,w2,w123],[w154,w155,w4,w162,w22],[w155,w1,w2,w160,w123,w56],[w155,w3,w19,w160,w123,w56],[w163,w155,w3,w4,w123,w56],[w166,w155,w3,w19,w123,w56],[w155,w3,w4,w156,w22,w56],[w154,w161,w155,w4,w2,w169],[w154,w16,w155,w4,w22,w169],[w154,w155,w4,w2,w169,w123],[w154,w155,w4,w168,w22,w169],[w154,w155,w4,w168,w22],[w154,w161,w16,w155,w4,w22],[w154,w161,w155,w4,w2,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 111 [14826980220522421429,13960529931457586173,13596369137770826935,13617692241844486588,13533105621140879695,14631753034726363889,4823832074836031039,16126012697333249855,3428644233453440112,14751609965996110845,849280222554162171,9208469726617390687,4576780706585033911,17956999972256951,3885399243853757]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w154,w155,w186,w4,w2,w123],[w154,w0,w2,w160,w123,w184],[w154,w163,w0,w4,w123,w176],[w0,w4,w167,w22,w176],[w154,w0,w4,w156,w22,w176],[w170,w3,w2,w160,w123,w56],[w181,w1,w2,w22,w160,w56],[w187,w178,w4,w2,w22,w160],[w187,w178,w2,w22,w160],[w181,w4,w1,w162,w22,w56],[w106,w133,w1,w162,w22,w176],[w187,w178,w188,w2,w22,w189],[w187,w185,w178,w188,w2,w22],[w187,w178,w4,w190,w2,w22],[w191,w1,w2,w22,w192,w176],[w13,w143,w2,w160,w123,w184],[w163,w13,w143,w4,w123,w176],[w13,w143,w4,w156,w22,w176],[w154,w171,w4,w2,w22,w173],[w154,w174,w171,w4,w2,w22],[w154,w178,w193,w2,w22,w176],[w154,w175,w4,w2,w22,w176],[w154,w194,w177,w2,w22,w176],[w154,w177,w4,w162,w22,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 66 [1437125184664427547,1139675416526548070,7204834563061106381,4605195381017354092,3245602000485738743,123146264063515438,1994277757728313776,18036905506318386958,1089739101577890580]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w154,w163,w143,w4,w123,w176],[w195,w163,w143,w4,w22,w176],[w178,w143,w1,w2,w160,w123],[w178,w143,w3,w19,w160,w123],[w166,w178,w143,w3,w19,w123],[w195,w163,w143,w4,w123,w176],[w154,w163,w196,w4,w22,w176],[w166,w154,w197,w4,w2],[w154,w178,w17,w2,w160,w123],[w154,w178,w3,w19,w160,w123],[w166,w154,w178,w3,w19,w123],[w154,w163,w196,w4,w123,w176],[w154,w180,w3,w4,w123,w176],[w154,w163,w3,w172,w123,w176],[w154,w163,w3,w147,w123,w176],[w154,w163,w3,w4,w198,w176],[w154,w163,w3,w4,w123,w199],[w200,w3,w160,w123,w56,w176],[w166,w200,w3,w123,w56,w176],[w154,w181,w4,w2,w22,w160],[w201,w178,w4,w2,w22,w160],[w178,w172,w2,w22,w160,w56],[w178,w4,w2,w22,w182,w56],[w163,w202,w4,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 51 [13650656125699187055,18094648681461370564,17019650355885775643,10948252067268839807,16051479900352613878,17483231958681145195,11361207285575572493,40219]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w181,w3,w19,w160,w123,w56],[w166,w181,w3,w19,w123,w56],[w163,w181,w3,w4,w123,w56],[w181,w3,w203,w4,w123,w56],[w204,w3,w2,w160,w123,w56],[w183,w3,w105,w123,w56,w176],[w159,w19,w160,w123,w56,w176],[w159,w19,w123,w56,w176,w164],[w166,w159,w19,w123,w56,w176],[w185,w159,w19,w123,w56,w176],[w159,w2,w160,w123,w56,w184],[w163,w159,w4,w123,w56,w176],[w183,w133,w3,w123,w56,w176],[w106,w163,w133,w3,w123,w176],[w187,w178,w3,w2,w160,w123],[w183,w178,w3,w4,w123,w56],[w183,w178,w3,w160,w123,w56],[w178,w205,w2,w160,w123,w56],[w178,w206,w3,w19,w123,w56],[w207,w163,w3,w4,w56,w176],[w163,w202,w4,w123,w56,w176],[w163,w3,w208,w123,w56,w176],[w163,w3,w4,w209,w56,w176],[w163,w210,w4,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 24 [14010597260684934317,17455736832512926715,273271317287877858]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w180,w3,w4,w123,w56,w176],[w163,w3,w172,w123,w56,w176],[w163,w3,w147,w123,w56,w176],[w163,w3,w4,w198,w56,w176],[w163,w3,w4,w123,w56,w199],[w163,w102,w4,w123,w56,w176],[w163,w3,w211,w123,w56,w176],[w154,w181,w4,w162,w22],[w181,w3,w4,w156,w22,w56],[w181,w3,w4,w162,w22,w132],[w159,w4,w156,w22,w56,w176],[w174,w212,w4,w2,w189,w56],[w178,w3,w213,w22,w56,w176],[w178,w190,w172,w2,w22,w56],[w214,w194,w3,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 20 [17641956446783376267,13899475415703833910,991037276431045571]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4)))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 111 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w154,w16,w4,w141,w176],[w154,w4,w2,w141,w176,w184],[w154,w178,w4,w2,w141,w176],[w154,w155,w4,w2,w22,w169,w176],[w154,w161,w155,w4,w2,w22,w176],[w154,w16,w155,w4,w22,w176],[w154,w155,w4,w2,w22,w123,w176],[w154,w155,w4,w2,w123,w176],[w154,w48,w155,w4,w2,w176],[w154,w155,w4,w2,w22,w184],[w154,w155,w4,w2,w22,w173],[w154,w174,w155,w4,w2,w22],[w174,w16,w155,w3,w4,w22,w56],[w155,w3,w4,w2,w22,w160,w56],[w155,w3,w2,w123,w56,w184],[w155,w3,w4,w2,w160,w123,w56],[w166,w155,w3,w4,w2,w123,w56],[w155,w3,w4,w162,w22,w56],[w154,w155,w4,w2,w22,w169],[w16,w155,w3,w4,w22,w169,w56],[w155,w3,w4,w168,w22,w56],[w154,w161,w155,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 445 [13898284416695577212,7685334111139383975,53036852155542574,17055991541995995238,1011720382753467581,14297832611070918076,5765122211774929766,14296325290381584986,1080893795020380998,6066343736493551859,16932377851240363383,8956335467985152514,17026785334147673264,13659151642706305260,1946386552557075644,9169161714372967195,16429611234129522119,7615218334830081,2214869189733986075,210125400774538815,2169550962348372970,1057151506652192836,1953162562752552608,1012517284452545248,13218548448728232375,4547504601212186545,504888385615986622,8968799875416923100,1972290015189907399,8992296206509757947,14050599392100424572,10017123485520868991,12808025141909306415,3395960483111181491,16570638251056030653,1951171068324439024,8362933776162954091,18210955540145825739,12974618801828731712,17019368797527299055,18284862638776908780,15923562830385151750,15887797321928372171,7999505354894343036,18108812811864964544,18285156261883268004,12689766401085257024,12776654403403451841,12776461372262248895,13816004777161503167,3535]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w161,w16,w155,w3,w4,w22,w56],[w154,w16,w155,w4,w22],[w154,w155,w4,w2,w22,w123],[w154,w155,w4,w2,w123],[w154,w48,w155,w4,w2],[w155,w186,w3,w4,w2,w123,w56],[w154,w174,w16,w0,w4,w22,w176],[w154,w0,w4,w2,w22,w160,w176],[w154,w0,w2,w123,w176,w184],[w154,w0,w4,w2,w160,w123,w176],[w166,w154,w0,w4,w2,w123,w176],[w154,w178,w0,w4,w2,w22,w173],[w154,w174,w178,w0,w4,w2,w22],[w154,w215,w4,w2,w22,w176],[w154,w194,w0,w4,w2,w22,w176],[w154,w0,w4,w162,w22,w176],[w0,w3,w2,w160,w123,w56,w184],[w163,w0,w3,w4,w123,w56,w176],[w3,w4,w216,w22,w56,w176],[w0,w3,w4,w156,w22,w56,w176],[w181,w1,w2,w22,w123,w56,w176],[w105,w1,w2,w22,w160,w56,w176],[w133,w1,w2,w22,w160,w56,w176],[w178,w4,w1,w2,w22,w160,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 341 [12284734555016728639,13970353496516242044,850260917645462183,850261944446005372,17460181966435257520,11936015244576678104,8196476896607711259,12804824468962729180,8992557869018323727,714416493051280587,8358049701766943472,16141740820273625151,12379475959722266547,18094332022324584606,14698372577917341616,1445403958543368672,14267473902586122011,13039034012860662526,12745290989450494148,12726920815411138049,4674811299773181116,11814880194162212635,13055659280923902255,8084230557681521393,13456675539523416308,1365067551905987770,12767647615837141787,2193736579419987057,14326284514223213324,7857668811242137299,15451021343115865462,874816803612096105,17415904400480035119,4579154122424643638,10312148162158261953,13170248712514356942,17455852034526654668,12969365133019239656,17848234940795887005,167]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w178,w1,w2,w22,w160,w56],[w181,w4,w1,w2,w22,w56,w173],[w174,w181,w4,w1,w2,w22,w56],[w181,w4,w1,w2,w22,w217,w56],[w218,w181,w4,w1,w2,w22,w56],[w178,w1,w2,w22,w56,w219,w176],[w178,w105,w1,w2,w22,w56,w173],[w174,w178,w105,w1,w2,w22,w56],[w220,w4,w1,w2,w22,w56,w176],[w194,w105,w1,w2,w22,w56,w176],[w105,w4,w1,w162,w22,w56,w176],[w133,w178,w1,w2,w22,w56,w173],[w174,w133,w178,w1,w2,w22,w56],[w133,w194,w1,w2,w22,w56,w176],[w133,w4,w1,w162,w22,w56,w176],[w178,w188,w1,w2,w22,w189,w56],[w185,w178,w188,w1,w2,w22,w56],[w187,w188,w2,w22,w221,w176],[w178,w4,w190,w1,w2,w22,w56],[w222,w1,w2,w22,w189,w56,w176],[w223,w1,w2,w22,w189,w56,w176],[w185,w222,w1,w2,w22,w56,w176],[w185,w223,w1,w2,w22,w56,w176],[w178,w224,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 122 [12805898755180063980,13626687351053991111,1005099155157480657,13029279951711370072,5584323759526605521,15515703693398046573,11464947796769394004,13549055333341704625,13529290125523136992,16262500160524565452,16081559571297056624,12887795394031756448,8970138211624809169,2859818890018106669,2896984999]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w178,w225,w1,w2,w22,w56,w176],[w226,w178,w1,w2,w22,w56,w176],[w194,w1,w2,w22,w56,w132,w176],[w106,w194,w1,w2,w22,w56,w176],[w191,w194,w1,w2,w22,w56,w176],[w194,w1,w2,w22,w56,w192,w176],[w227,w194,w1,w2,w22,w56,w176],[w194,w228,w1,w2,w22,w56,w176],[w4,w1,w162,w22,w56,w132,w176],[w106,w4,w1,w162,w22,w56,w176],[w174,w13,w16,w143,w4,w22,w176],[w13,w143,w4,w2,w22,w160,w176],[w13,w143,w2,w123,w176,w184],[w13,w143,w4,w2,w160,w123,w176],[w166,w13,w143,w4,w2,w123,w176],[w13,w178,w143,w4,w2,w22,w173],[w174,w13,w178,w143,w4,w2,w22],[w13,w194,w143,w4,w2,w22,w176],[w13,w143,w4,w162,w22,w176],[w13,w3,w2,w160,w123,w56,w184],[w163,w13,w3,w4,w123,w56,w176],[w13,w3,w4,w156,w22,w56,w176],[w13,w178,w4,w2,w22,w160,w56],[w13,w178,w4,w190,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 130 [2097398512648071725,15514086106150862415,17437010686060091124,17820151050537868571,16077123715045652493,17734345141164932000,5423748795189931334,13596897531698212876,14790067759406839404,4630248187928932100,5407824814200173871,6971790385463902708,885510200940564077,7811052887358202911,13731275142966948319,179576577]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w194,w3,w229,w2,w22,w56,w176],[w3,w4,w229,w162,w22,w56,w176],[w3,w171,w4,w2,w22,w56,w173],[w174,w3,w171,w4,w2,w22,w56],[w178,w193,w3,w2,w22,w56,w176],[w3,w175,w4,w2,w22,w56,w176],[w194,w177,w3,w2,w22,w56,w176],[w177,w3,w4,w162,w22,w56,w176],[w163,w143,w3,w4,w123,w56,w176],[w143,w3,w4,w156,w22,w56,w176],[w194,w143,w3,w229,w2,w22,w176],[w143,w3,w4,w229,w162,w22,w176],[w143,w3,w171,w4,w2,w22,w173],[w174,w143,w3,w171,w4,w2,w22],[w178,w193,w143,w3,w2,w22,w176],[w143,w3,w175,w4,w2,w22,w176],[w194,w177,w143,w3,w2,w22,w176],[w177,w143,w3,w4,w162,w22,w176],[w16,w143,w3,w4,w22,w160,w176],[w16,w143,w3,w4,w160,w123,w176],[w174,w16,w178,w143,w3,w4,w22],[w178,w143,w3,w4,w2,w22,w160],[w195,w143,w4,w2,w22,w160,w176],[w163,w143,w3,w4,w22,w160,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 105 [11592096909469576568,9726569510756414139,7016444923608154207,8029188844547805101,7809802202840523721,11592016310576183421,430216117014527867,18306958071428303628,13577575070663773425,17035937341229022918,13452769333286561718,17417598439128767233,14325613410262973197,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w143,w3,w4,w2,w160,w123,w184],[w178,w143,w3,w4,w2,w160,w123],[w166,w178,w143,w3,w4,w2,w123],[w195,w143,w4,w2,w160,w123,w176],[w163,w143,w3,w4,w160,w123,w176],[w163,w143,w3,w4,w123,w176],[w178,w143,w3,w4,w190,w2,w22],[w143,w3,w4,w156,w22,w176],[w230,w4,w2,w22,w176],[w154,w174,w16,w231,w4,w22],[w154,w232,w4,w2,w123,w176],[w154,w231,w4,w2,w160,w123,w176],[w154,w16,w3,w4,w22,w160,w176],[w154,w16,w3,w4,w160,w123,w176],[w154,w174,w16,w178,w3,w4,w22],[w154,w178,w3,w4,w2,w22,w160],[w154,w196,w4,w2,w22,w160,w176],[w154,w163,w3,w4,w22,w160,w176],[w154,w197,w4,w2,w123,w176],[w166,w154,w233,w4,w2,w176],[w154,w3,w4,w2,w160,w123,w184],[w154,w178,w3,w4,w2,w160,w123],[w166,w154,w178,w3,w4,w2,w123],[w154,w196,w4,w2,w160,w123,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 234 [1044583607525246575,18218216796453975455,14327936131337755574,14321700170541807350,13993211173980729536,9037612167217329862,10312694429991083788,13771992227821434574,16896564388521883340,1980487741042859637,14731252407906827467,16630468836348644534,12684361648348903105,13599940348111767479,7764693760818524593,13746882634498931948,13452768887162340967,13240441600543005953,14898135712970575345,12746448202466049734,14391166516235354577,17415931795895927262,4907531894267256790,1022862538059770988,2097299952794064175,14519354223620878107,17416575396511674814,6888239900554293478,1004783614948088644,44]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w154,w163,w3,w4,w160,w123,w176],[w154,w163,w3,w4,w123,w176],[w154,w234,w4,w2,w22,w189,w176],[w154,w185,w234,w4,w2,w22,w176],[w154,w178,w234,w4,w2,w22,w173],[w154,w174,w178,w234,w4,w2,w22],[w154,w178,w3,w4,w190,w2,w22],[w154,w194,w235,w4,w2,w22,w176],[w3,w4,w167,w22,w176],[w154,w3,w4,w156,w22,w176],[w16,w178,w3,w4,w22,w160,w56],[w16,w3,w22,w160,w56,w132,w176],[w106,w16,w3,w22,w160,w56,w176],[w16,w3,w4,w160,w123,w56,w184],[w16,w3,w160,w123,w56,w184],[w16,w3,w236,w123,w56,w176],[w16,w178,w3,w4,w160,w123,w56],[w166,w16,w178,w3,w4,w123,w56],[w3,w4,w160,w123,w237,w56,w176],[w16,w3,w160,w238,w123,w56,w176],[w16,w3,w160,w123,w56,w132,w176],[w106,w16,w3,w160,w123,w56,w176],[w166,w16,w3,w123,w56,w132,w176],[w166,w106,w16,w3,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 186 [7637767103434417951,18357885903189466988,1036081670658178312,15478527541262421100,15878198997864736459,12902531667855703243,18287384687289281281,923508269294488594,1089322226090273870,17430832630125216237,2290975877356022992,17735159896999063750,2237202654898646113,16785162981053948111,14695807569521003372,12397831005216164716,1241635308470090988,10127678281499753435,459899019817181098,10127507644779467038,10147170405258082335,1005042588402289627,16080819457656070060,11474073165685795776,577224]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w16,w181,w3,w4,w22,w56,w173],[w174,w16,w181,w3,w4,w22,w56],[w16,w181,w3,w4,w22,w217,w56],[w218,w16,w181,w3,w4,w22,w56],[w16,w220,w3,w4,w22,w56,w176],[w16,w159,w4,w22,w56,w176,w173],[w174,w16,w159,w4,w22,w56,w176],[w16,w178,w3,w4,w190,w22,w56],[w16,w194,w3,w22,w56,w132,w176],[w106,w16,w194,w3,w22,w56,w176],[w239,w4,w2,w22,w160,w56,w176],[w181,w3,w4,w2,w22,w160,w56],[w181,w3,w240,w4,w2,w22,w56],[w159,w4,w2,w22,w160,w56,w176],[w178,w4,w2,w22,w160,w241,w56],[w195,w178,w4,w2,w22,w160,w56],[w178,w4,w2,w22,w160,w56,w153],[w154,w178,w4,w2,w22,w160,w56],[w178,w3,w2,w22,w160,w56,w132],[w106,w178,w3,w2,w22,w160,w56],[w163,w178,w3,w4,w22,w160,w56],[w163,w196,w3,w4,w22,w56,w176],[w4,w2,w22,w242,w241,w56,w176],[w243,w4,w2,w22,w241,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 86 [2034566542062730109,4394402711447112524,12732735854320208428,6560407223247637948,11319251899706544319,3388909020128449837,1953420609038964102,10304722695362383344,3250221439044627441,6881478909788626139,42309693597]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w195,w163,w3,w4,w22,w56,w176],[w163,w3,w4,w22,w56,w244,w176],[w245,w163,w3,w4,w22,w56,w176],[w246,w4,w2,w22,w160,w56,w176],[w210,w4,w2,w22,w160,w56,w176],[w224,w2,w22,w123,w56,w176],[w166,w197,w3,w4,w2,w56],[w3,w4,w247,w2,w123,w56,w176],[w248,w3,w4,w2,w160,w56,w176],[w3,w240,w4,w2,w123,w56,w176],[w181,w3,w19,w123,w56,w176],[w181,w3,w2,w123,w56,w184],[w181,w3,w4,w2,w160,w123,w56],[w166,w181,w3,w4,w2,w123,w56],[w249,w181,w3,w4,w2,w123,w56],[w181,w3,w240,w4,w2,w123,w56],[w3,w105,w2,w160,w123,w56,w184],[w3,w105,w19,w160,w123,w56,w176],[w163,w3,w105,w4,w123,w56,w176],[w166,w3,w105,w19,w123,w56,w176],[w159,w19,w123,w56,w176],[w159,w2,w123,w56,w176,w184],[w159,w4,w2,w160,w123,w56,w176],[w166,w159,w4,w2,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 225 [13766426805999075083,12329534226788366771,7930268468305115605,14614101292406766424,3255351761633683399,807248359407164699,8012450064232291083,17524299642822236157,6678290637765844493,4268005488305295641,17429970558772227501,13371492763852574504,7753678980534302395,11912547934295229327,3282158074073371353,16203860301276561197,14847790340202244345,11094840749193993133,2369067829321920941,14612716012802665002,12442527320326676011,7347270162130789052,14682555024831031967,3030405349517949483,14343384909089909262,12179474646658959199,7130693275142284793]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w133,w3,w2,w160,w123,w56,w184],[w133,w3,w19,w160,w123,w56,w176],[w163,w133,w3,w4,w123,w56,w176],[w166,w133,w3,w19,w123,w56,w176],[w163,w3,w188,w4,w123,w56,w176],[w3,w4,w19,w160,w123,w56,w184],[w3,w4,w160,w123,w250,w56,w184],[w163,w3,w4,w160,w123,w56,w184],[w178,w3,w4,w251,w2,w160,w56],[w178,w3,w19,w160,w123,w56,w176],[w163,w178,w3,w4,w123,w56,w176],[w178,w3,w1,w2,w160,w123,w56],[w178,w17,w3,w2,w160,w123,w56],[w178,w3,w4,w19,w160,w123,w56],[w178,w3,w19,w160,w123,w56],[w178,w3,w2,w160,w238,w123,w56],[w178,w3,w2,w160,w123,w56,w132],[w106,w178,w3,w2,w160,w123,w56],[w178,w3,w4,w160,w123,w250,w56],[w163,w178,w3,w4,w160,w123,w56],[w178,w3,w4,w252,w2,w160,w56],[w178,w206,w3,w4,w2,w123,w56],[w166,w178,w3,w4,w19,w123,w56],[w166,w178,w3,w19,w123,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 114 [3143296660697724767,9652779071381048826,10127594975074921002,4313195557989485579,1084787761772223372,4283470302089229275,836275198851096460,13722329472162070143,15127905323982986680,1045384179383011359,18239527879484505247,15819881042368263041,17356604526743910431,2295455644200254898,2251533719506553853,8041169987238068733,185288186]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w166,w178,w3,w2,w123,w56,w132],[w166,w106,w178,w3,w2,w123,w56],[w166,w253,w3,w4,w2,w56],[w163,w196,w3,w4,w123,w56,w176],[w195,w163,w3,w4,w123,w56,w176],[w163,w3,w4,w242,w123,w56,w176],[w163,w3,w4,w123,w56,w244,w176],[w245,w163,w3,w4,w123,w56,w176],[w163,w243,w3,w4,w123,w56,w176],[w154,w163,w3,w4,w123,w56,w176],[w163,w3,w4,w123,w56,w132,w176],[w106,w163,w3,w4,w123,w56,w176],[w163,w3,w4,w123,w254,w56,w176],[w255,w163,w3,w4,w123,w56,w176],[w207,w3,w4,w2,w160,w56,w176],[w210,w4,w2,w160,w123,w56,w176],[w3,w256,w2,w160,w123,w56,w176],[w239,w178,w4,w2,w22,w56,w173],[w174,w239,w178,w4,w2,w22,w56],[w239,w194,w4,w2,w22,w56,w176],[w239,w4,w162,w22,w56,w176],[w181,w3,w4,w257,w22,w56,w176],[w194,w181,w3,w4,w2,w22,w56],[w181,w3,w4,w162,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 136 [15407923591192064127,6120586177379031449,16097359978967367581,16108369083800272240,1005006048881737072,7563455566855515470,14186584762369351579,18012363248489789123,17927352216636665755,13793570441738450619,18281175623784402428,14379953933025140519,9870422706816266419,1007336135795118879,7858729631502904655,11236747030902068166,14271646393659505771,4358778505372066035,8205344068851715919,4331042023659116785,61144399164]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w181,w3,w4,w257,w22,w56],[w178,w220,w3,w4,w2,w22,w56],[w258,w220,w3,w4,w22,w56,w176],[w3,w4,w259,w22,w56,w176],[w3,w105,w4,w156,w22,w56,w176],[w178,w159,w4,w2,w22,w56,w173],[w174,w178,w159,w4,w2,w22,w56],[w194,w159,w4,w2,w22,w56,w176],[w159,w4,w162,w22,w56,w176],[w133,w3,w4,w156,w22,w56,w176],[w163,w3,w188,w4,w221,w56,w176],[w178,w3,w188,w4,w260,w22,w56],[w178,w3,w4,w261,w2,w22,w56],[w262,w4,w2,w22,w189,w56,w176],[w212,w4,w2,w22,w189,w56,w176],[w178,w3,w260,w22,w56,w132,w176],[w106,w178,w3,w260,w22,w56,w176],[w255,w178,w3,w4,w260,w22,w56],[w185,w262,w4,w2,w22,w56,w176],[w185,w212,w4,w2,w22,w56,w176],[w178,w262,w4,w2,w22,w56,w173],[w174,w178,w262,w4,w2,w22,w56],[w178,w3,w4,w263,w2,w22,w56],[w212,w178,w4,w2,w22,w56,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 111 [10373183881386266428,4358777712029005785,14924713922209225742,14107790673778110963,12541958778401902835,5606433951620766683,9056472712339910879,16105117883584499756,14328163799502609114,9019292606343766979,14400211184450258479,12875523522985784291,13887332274007834041,16081366005183269057,2160796224911570336,8760302089597123943]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w174,w212,w178,w4,w2,w22,w56],[w178,w264,w2,w22,w56,w176],[w178,w4,w190,w2,w22,w56,w153],[w154,w178,w4,w190,w2,w22,w56],[w265,w3,w4,w22,w56,w192,w176],[w227,w265,w3,w4,w22,w56,w176],[w265,w194,w3,w22,w56,w132,w176],[w106,w265,w194,w3,w22,w56,w176],[w194,w266,w4,w2,w22,w56,w176],[w267,w194,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 111) (nx := stop_x_5) (decHints stop_P 45 [2860590740472184697,13459790028215922718,11221859707879808807,1007575823896271835,14665723631317868460,5586032299905966043,30255]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 296 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w268,w3,w4,w123,w56,w176],[w178,w268,w3,w4,w22,w56,w176],[w154,w4,w2,w141,w176],[w16,w3,w4,w141,w56,w176],[w3,w4,w2,w141,w56,w176,w184],[w178,w3,w4,w2,w141,w56,w176],[w16,w3,w4,w22,w56,w269],[w3,w4,w2,w123,w56,w269],[w155,w3,w4,w2,w22,w169,w56,w176],[w161,w155,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 330 [2021724306648288923,16075143047622204315,16167929285206677296,16222265928732509728,12808767712248338626,11173630010497025204,12817626436640431067,1153499852499386544,5911972915012374817,301666850882717438,15491189683143066781,18130924094922100585,10077763704449294493,6944662836096364251,1586962803293292032,2004912316398069937,17441879583176448782,4310983749899976931,7904011623262260755,2480153762882238171,12761886624704738651,13066548267340117613,3395960482823209237,797448369440100364,797665046476033803,16338527147538505905,16221468741598568625,4254559273853455923,3594468652192828219,12951430380508617566,1975949643576852735,4215338623]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w154,w155,w4,w2,w22,w176],[w16,w155,w3,w4,w22,w56,w176],[w155,w3,w4,w2,w22,w123,w56,w176],[w155,w3,w4,w2,w123,w56,w176],[w48,w155,w3,w4,w2,w56,w176],[w155,w3,w4,w2,w22,w56,w184],[w155,w3,w4,w2,w22,w56,w173],[w174,w155,w3,w4,w2,w22,w56],[w155,w3,w4,w2,w22,w169,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 426 [14675841160958767077,15658764989349251964,17112553668111853561,1947314064102522032,13821476888988616511,9141383433622637745,4575571149321066364,12809558718053874552,5405644121802740660,13672287130031808971,63333049882165960,12745504781107458574,16572328251151490236,12877123304602419682,18094085627542707014,4681341726109971471,10059709041891083056,10792253387613445003,7201834151855460369,1304651979728556512,6862987813764143886,13524839924675592447,2169392770394995633,11208205596605285168,2368908866174174665,2171266857084782399,1234579051018005291,1013398222013521936,4283170721404930875,8598978466441272126,12974794778726837035,4610329769618160027,8150179404916478040,8336531782399802817,13068163811879663419,368093797126241109,12948900823105122640,12876268203618449265,13527435871652526514,14501585363173841817,13816113133654107645,1088740656633934271,17271392883809771956,8213229781481424625,1653964328795094465,4683659723419667259,392274115579]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w161,w155,w3,w4,w2,w22,w56],[w154,w155,w4,w2,w22],[w16,w155,w3,w4,w22,w56],[w155,w3,w4,w2,w22,w123,w56],[w155,w3,w4,w2,w123,w56],[w48,w155,w3,w4,w2,w56],[w154,w16,w0,w4,w22,w176],[w154,w0,w4,w2,w22,w123,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 335 [12772474287076743963,6150785972640658364,13672280921242073947,14650014953272721649,16519484632019707133,8970305209721880655,15546702668229508077,12746028411362720782,9002112351007908863,2586105478301883963,18270837729658003486,16149364979797217159,12761827125712670503,14127635624258126079,12814133050523065869,4259032720696476403,2163334575682621790,1142821644433178385,13691471861726003444,4472126360664466162,18094159436128051707,2586106302935661339,1288625682637774878,2172952779355054110,11736556593947126284,8983129461241831648,6971790754432568234,17295527137654917900,17579203423502316301,1012378493996002383,12270726377757437110,4629716240685488724,7876746205289398429,5072180948167311390,1365737426253472950,318206831]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w154,w0,w4,w2,w123,w176],[w154,w48,w0,w4,w2,w176],[w154,w0,w4,w2,w22,w176,w184],[w154,w178,w0,w4,w2,w22,w176],[w154,w0,w4,w2,w22,w176,w173],[w154,w174,w0,w4,w2,w22,w176],[w174,w16,w0,w3,w4,w22,w56,w176],[w0,w3,w4,w2,w22,w160,w56,w176],[w0,w3,w2,w123,w56,w176,w184],[w0,w3,w4,w2,w160,w123,w56,w176],[w166,w0,w3,w4,w2,w123,w56,w176],[w178,w0,w3,w4,w2,w22,w56,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 436 [16891429960939342336,5621024500203130443,461354393445529151,917623865541135936,18050264332832394182,4022305910652690,4922050551724256778,16595278841367535856,3315465867600289282,11922619338518995430,3318659360851013856,917802904431101175,14749771496080228123,7678171944809648,536055804685100453,4696993775758297868,14047588215699829216,14631640133788484320,8052359147640016843,7228195445287484411,9202952224009616142,13121791648194844735,4800563438599541500,4951227736222822886,11511118301564978958,2016235287511235579,3394312920234662741,12746926679485888001,2016235062107656127,5112065045508876607,17427677187220442724,2593614938607673603,3834460726955931339,4859202242290332715,14101017828294462539,12759807911264328472,12988393691098909169,1288667327595176883,16095638243266903249,17750640293712984908,15803962397123817318,1968912510457541403,3526527198022300207,14218543795]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w174,w178,w0,w3,w4,w2,w22,w56],[w215,w3,w4,w2,w22,w56,w176],[w194,w0,w3,w4,w2,w22,w56,w176],[w0,w3,w4,w162,w22,w56,w176],[w105,w1,w2,w22,w123,w56,w176],[w133,w1,w2,w22,w123,w56,w176],[w188,w1,w2,w22,w123,w56,w176],[w178,w4,w1,w2,w22,w123,w56,w176],[w178,w1,w2,w22,w123,w56,w176],[w4,w1,w2,w22,w160,w56,w176],[w4,w1,w2,w22,w270,w56,w176],[w136,w178,w1,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 464 [14830178610040737588,6537737125389086968,11248897630340328363,7763004107821718748,6897522226211762735,18104047978006936501,14347099506829914527,16653180142607970749,15884230265619840944,2518250504139795211,16072341138919913069,13175476155593048625,4372341288797429990,7883011250677754743,14168106684993899622,1686270466322735856,9291279266886025456,13898201911908163873,1008720696658081221,14250118257195308439,4994742822621043877,14252305286108422421,2495575976473972661,17901621211758125051,4905459908895500045,16079785926444822849,2427917529300316544,4735328425008896798,13188224295105534737,12988869642830661559,1043446577541265217,13237345036235638704,2383456107960717751,6853284505954922930,17072050407820696433,8570829564151929627,12780963979844499567,13454429977809369783,14173052129028722913,12804210109425042608,16229583350343775573,2166819775786860976,9286177105975619611,1964892926083575816,1306349235485073844,1302016634578338075,2469163620296759058,12947860477305741329,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w4,w1,w2,w22,w56,w271],[w181,w4,w1,w2,w22,w56,w176],[w181,w4,w1,w2,w22,w56],[w178,w105,w1,w2,w22,w56,w176],[w105,w4,w1,w2,w22,w56,w176,w173],[w174,w105,w4,w1,w2,w22,w56,w176],[w133,w178,w1,w2,w22,w56,w176],[w133,w4,w1,w2,w22,w56,w176,w173],[w174,w133,w4,w1,w2,w22,w56,w176],[w272,w4,w2,w22,w56,w176],[w188,w1,w2,w22,w56,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 342 [517370685490794075,6585685378973195102,12818284564550234592,3670804362103255525,13021230015485531505,12890908888116567363,3404176947043663635,16407141471612155315,1289632993624129459,9212112702304018462,6579217756915613630,6574511099032756254,4275347195485175355,16237050117829484347,2239328307172663040,229421309105347356,8045385737421705742,17705721163986039339,4316407555562303479,1123381962319141723,13184693487820816856,505012641359657820,2385265313121975714,8133284578080727666,11682638761239711230,6857332667798168530,6593188235611096563,6192790269950141879,12275499491170623324,18112428062398083419,6648987128928079351,16145874270211406843,1241636780888493751,4259881758571094476,1233460419716309566,16161464074017160720,8206189894652126130,123422]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w178,w188,w1,w2,w22,w56,w176],[w178,w188,w1,w2,w22,w56],[w272,w188,w2,w22,w56,w176],[w188,w1,w2,w22,w221,w56,w176],[w4,w273,w2,w22,w56,w176],[w4,w1,w274,w22,w56,w176],[w4,w1,w2,w275,w56,w176],[w4,w1,w2,w22,w276,w176],[w178,w4,w1,w2,w22,w189,w56,w176],[w185,w178,w4,w1,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 256 [80539096575095264,2385519880520839628,4259848417315971105,16147394651781274430,2428654021095187377,10439110704992620830,3017429436514319109,14330959863649014496,12817875913079514044,1419139662770976625,2801268732644629278,2427917529300316303,12326821745053342494,16999682230139752417,16302532701764956896,16176614306272648817,16302532770093129515,1233460624472794033,16793345483509726736,16302532701764956896,6583718283980185201,6558056576722329886,6574757506139001055,16551264223127026462,17804719151508476337,428321453708365814,493725096733]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w178,w4,w1,w2,w22,w56,w173],[w174,w178,w4,w1,w2,w22,w56],[w178,w1,w2,w22,w189,w56,w176],[w185,w178,w1,w2,w22,w56,w176],[w222,w178,w1,w2,w22,w56,w176],[w178,w223,w1,w2,w22,w56,w176],[w126,w178,w1,w2,w22,w56,w176],[w178,w1,w2,w22,w254,w56,w176],[w4,w1,w2,w22,w277,w56,w176],[w278,w1,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 410 [2161657127163576807,12807318938091124644,5566010533399734001,4702121361368051999,8622835808783675825,4907729474485492507,13676800671102270459,1965253267031835121,13957144191581498638,11461128621502086862,8865248875127998967,15856641527122026928,17418831660589988811,12787719536864074689,12948900850738639281,17418831726731051516,13555584107795913493,2169403450592063713,155985313237774125,17495116425280860679,8960856669523391169,2535283800204091260,12442455639754874686,2015536190259419946,16103500558775824162,1957974214828566688,4405962042195996962,3396333084200434555,12828224416141983523,2814233188610286295,11592884404629755163,12401641767863169578,2689227437185753772,2842336385853137711,3220556920921399373,16292741537687849787,1302144704571732592,13239096028413713186,14610158526861260218,9292405676568528048,1953298837975407429,6582885234966338395,1005074604164517905,4484210993470300314,8088613346]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w194,w4,w1,w2,w22,w56,w176],[w194,w1,w2,w22,w56,w176],[w4,w1,w162,w22,w56,w176],[w4,w1,w2,w22,w254,w56,w173],[w174,w4,w1,w2,w22,w254,w56],[w279,w4,w2,w22,w56,w176],[w280,w1,w2,w22,w56,w176],[w281,w1,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 298 [885884268142310775,1459548176406131124,18261848115840249887,10445209724846837544,8434811295836609399,16112175093549675790,16028643632043783505,2002727561925824333,16682163020900015819,16641335114841948007,13971923573165257871,14270937922590846560,12891323483378574304,16715964397645614975,8558745595108163508,5149118484758770759,16076719389639655653,12867030405516213664,14249870539726315967,4734685389674820021,8969863506511485815,8888886367693470588,13106173616857000875,12805091508866459061,8985215309157545932,13092447290686552007,13106129012141218677,8279224593481277925,13241059757094813019,2187375518552673457,16221503367470756327,9286241024663216242,4259942620376991153,534027226209054]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w4,w282,w2,w22,w56,w176],[w13,w16,w143,w4,w22,w176],[w13,w143,w4,w2,w22,w123,w176],[w13,w143,w4,w2,w123,w176],[w13,w48,w143,w4,w2,w176],[w13,w143,w4,w2,w22,w176,w184],[w13,w178,w143,w4,w2,w22,w176],[w13,w143,w4,w2,w22,w176,w173],[w174,w13,w143,w4,w2,w22,w176],[w174,w13,w16,w3,w4,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 423 [13106138289280454235,13452504660681040357,13957132327431416693,16552898747500900791,16649345457807105648,13970199353502314930,2171263198392371972,891924686089621067,7072355666597973195,1012378493995999714,4611937102322429110,2676618275972668085,7367918875838775782,2252960074483256164,16429727393657629172,7065587468212397568,4613488184026754598,14270988087669489678,4752862674817933515,4637614709758098335,7125824788697835022,7053233367841505764,12344894482152611886,14631634791961733813,1977206544792662219,13003048212230769867,31527442412425217,17585513430671381029,8277653507096715073,14965883250176471264,13812628395965222469,18209756812108626767,16593441388996031553,1028147049876201329,363961803615782727,1028901767188061979,1949771786296253691,16591682257293370870,5439358793073706816,14336751332863447103,1739]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w13,w3,w4,w2,w22,w160,w56,w176],[w13,w3,w2,w123,w56,w176,w184],[w13,w3,w4,w2,w160,w123,w56,w176],[w166,w13,w3,w4,w2,w123,w56,w176],[w13,w178,w3,w4,w2,w22,w56,w173],[w174,w13,w178,w3,w4,w2,w22,w56],[w13,w194,w3,w4,w2,w22,w56,w176],[w13,w3,w4,w162,w22,w56,w176],[w13,w178,w4,w2,w22,w123,w56,w176],[w13,w4,w2,w22,w160,w56,w176],[w13,w4,w2,w22,w270,w56,w176],[w13,w4,w274,w22,w56,w176],[w13,w4,w2,w275,w56,w176],[w13,w178,w4,w2,w22,w189,w56,w176],[w185,w13,w178,w4,w2,w22,w56,w176],[w13,w178,w4,w2,w22,w56,w173],[w174,w13,w178,w4,w2,w22,w56],[w13,w194,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 448 [18065533847628632251,554253980663067817,12971571656034812467,16175522993202559751,15705860308231014320,14786456331701863451,13793856145399018619,12916740739080892664,1088554975601226166,603341336362036091,1968002336390448131,13072603551684579711,13763554015068314298,13889314285054439671,10046241511479937889,7886562397545934140,3343589459837895398,9180420056799813485,7410125683309998274,17582606292767322551,12705131448132123405,5711019100208428289,14343397949957058886,14632024724475681740,1498655299319415984,2259493489080684308,1225014580528284148,1013786082339461908,17582603024185626171,81646827217817089,2586119385878011393,2429541099084069662,1144246369104494878,12817875913079514032,17302578096664328049,12978636213036381249,18087005992932567281,5099982911974985959,18212862900547076020,4614690774877984269,1007892698363937089,1958270951598303958,4620476673826778139,1004337055402016692,1043346011333910518,17585513430678719821,1459548176406028033,17874223425065709599,13844035499536927607,12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w13,w4,w162,w22,w56,w176],[w154,w283,w16,w4,w22,w176],[w154,w283,w178,w4,w2,w22,w176],[w178,w3,w229,w2,w22,w56,w176],[w3,w4,w229,w2,w22,w56,w176,w173],[w174,w3,w4,w229,w2,w22,w56,w176],[w3,w171,w4,w2,w22,w56,w176],[w178,w177,w3,w2,w22,w56,w176],[w177,w3,w4,w2,w22,w56,w176,w173],[w174,w177,w3,w4,w2,w22,w56,w176],[w174,w16,w143,w3,w4,w22,w56,w176],[w143,w3,w4,w2,w22,w160,w56,w176],[w143,w3,w4,w2,w160,w123,w56,w176],[w166,w143,w3,w4,w2,w123,w56,w176],[w178,w143,w3,w4,w2,w22,w56,w173],[w174,w178,w143,w3,w4,w2,w22,w56],[w194,w143,w3,w4,w2,w22,w56,w176],[w143,w3,w4,w162,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 485 [17788390986933649638,12496764829581053136,16072445983487536493,7839858807714739632,14733470058451230543,16099537852610035910,8126095578593543600,14731080645469847782,2514817803237464935,8980296457860639756,8969898855586313824,12818940427766233979,2189000871629250788,12716760061977586700,6262173348151369319,12716893231392309684,9061718434383376817,295860165514932423,9606654879813056432,2819500218383870763,14029323209961284129,17319805927823682250,12876402546958908280,7725561811562983634,11036980132996691331,12744941617222998709,14540365937404248070,1795787861735685041,13772582703456795518,1319017033417381145,4290538403268833969,3119788075668325435,1008730171780046751,12928476409910729115,3119788075668325430,13415266349983183023,17344420740304388813,12742950031409268373,13742752886105562458,8205397819308747150,11144601081478752912,1085637232313152287,11765392317694680721,940550967610919322,10326066470416855240,1085641355007605751,9868454229992337849,10043520578130591548,13215403450042182539,17564854437637681842,4350775259618473696,4495402520098700815,779517244]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w178,w143,w3,w229,w2,w22,w176],[w143,w3,w4,w229,w2,w22,w176,w173],[w174,w143,w3,w4,w229,w2,w22,w176],[w143,w3,w284,w4,w22,w176],[w143,w3,w4,w2,w285,w176],[w143,w3,w171,w4,w2,w22,w176],[w178,w177,w143,w3,w2,w22,w176],[w177,w143,w3,w4,w2,w22,w176,w173],[w174,w177,w143,w3,w4,w2,w22,w176],[w143,w3,w4,w2,w286,w176],[w16,w143,w3,w4,w22,w123,w176],[w16,w143,w3,w4,w123,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 355 [729592496091660968,2482049033454133920,10305859904850209964,1941282828583902537,14194099235340736556,156538295626971893,16150684708521520158,9081474290112835631,10561665235660316268,16158919899673170578,17505439867844218833,7714085764787543312,16189133019519395880,2107900905948446849,15848923544082580509,9253857213706719,14684181056899726855,8082544343418075979,17364641773199498736,2097273115693254429,16130758352505862976,15640316376331819696,977519771427343760,14978385968978125017,15110069192806621136,7405818733901058303,3198160477067371702,5432664850954592962,14333937682620506214,7350405573504658430,7835257006635892320,6944023822448206012,434041423595101958,14969699130300032518,969694]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w16,w48,w143,w3,w4,w176],[w16,w178,w143,w3,w4,w22,w176],[w174,w16,w143,w3,w4,w22,w176],[w178,w143,w3,w4,w2,w22,w123,w176],[w143,w3,w4,w2,w22,w160,w176],[w143,w3,w4,w2,w123,w176,w184],[w178,w143,w3,w4,w2,w123,w176],[w143,w3,w4,w2,w160,w123,w176],[w166,w143,w3,w4,w2,w123,w176],[w143,w3,w4,w287,w22,w176],[w143,w3,w4,w2,w22,w270,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 412 [2192213300939375078,7053232978119755750,12737499992846917662,12694559022541114548,2307792359054312628,57225236671766560,11727591986612711371,1062918808325022410,12954206240074098379,7255241201352597356,4735328425038898891,8831535839418789659,6529967729520679901,18220074309746629547,13442993375491640811,2157440536811719633,76284236663557367,15110052903242105268,2162451922055864753,13671817979200669535,14752861849286214064,2108164129129131110,7403947492474235136,2314885410508719814,16141740828850253826,17703592732957278640,6412240326845521258,5166615994370413691,2085643489169620941,5196580878765442479,2012243433198289375,10507374084068613403,7403992587277154730,1986916131303175878,17415907526048871199,14752867342331133266,443060243598991806,6926080900742636062,16144947706637732814,152667055400427105,16189133018949888040,14173052060091564099,969389327536]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w48,w178,w143,w3,w4,w2,w176],[w288,w143,w3,w4,w22,w176],[w143,w3,w4,w2,w221,w176],[w289,w3,w4,w2,w22,w176],[w143,w3,w4,w274,w22,w176],[w143,w3,w4,w2,w275,w176],[w178,w143,w3,w4,w2,w22,w189,w176],[w185,w178,w143,w3,w4,w2,w22,w176],[w178,w143,w3,w4,w2,w22,w173],[w174,w178,w143,w3,w4,w2,w22],[w194,w143,w3,w4,w2,w22,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 282 [12807306810261979572,7380275745920721553,16148501034929619052,5405643227910898100,18304284947747692736,16185412456823024646,13550412215953145999,1133811012135029948,16943070573096972721,2169452164674363872,2513044182316555261,9080576282868048030,712182277301812748,12736658996908525822,15111238985683354033,4647346340484553537,2195946485698957083,8151364150732549228,8575077836275447719,12803980762441336603,7812750411891832577,12804331067954367988,2011717003124676593,6537737373946006299,5425672390980717431,4630176570353654540,1983587118571130628,15856743000483791071,8582483274472951755,7850779]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w143,w3,w4,w162,w22,w176],[w154,w290,w4,w2,w22,w176],[w154,w16,w231,w4,w22,w176],[w154,w231,w4,w2,w22,w123,w176],[w154,w231,w4,w2,w123,w176],[w154,w48,w231,w4,w2,w176],[w154,w178,w231,w4,w2,w22,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 383 [8205343132549046518,16581821157777596617,868225374413572593,16578021124299260383,1033433593539862128,5408261026708200944,770924893574574155,1980487741042895630,14395676703775489227,11540412230755927984,13242753875070115964,14751453476302604215,895104036233525184,14389014762936649228,16480495662328930311,8865248435448281952,8905788753808506038,8887771721139467899,4934710748009332750,5167392877652170677,309451733432787972,8192822736608041796,8908163744827941303,8910292382158322442,13239029825634024059,16696646674264076295,8897819520197209331,17729670042170884324,12956682089175321712,11593526873485603249,12891002668251249531,8889621568909179815,6919701319085482724,8865248434607678494,8351840261197484518,12738279057744688507,8578798854655231156,137272791848695664,1888898217735]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w154,w231,w4,w2,w22,w173],[w154,w174,w231,w4,w2,w22],[w154,w16,w291,w4,w22,w176],[w154,w16,w3,w4,w22,w123,w176],[w154,w16,w3,w4,w123,w176],[w154,w16,w48,w3,w4,w176],[w154,w16,w178,w3,w4,w22,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 350 [12992800151419196135,4748516390919933519,2180277811945858638,2016255953627899510,18099511634679263671,16263812491658984260,2190749918911798881,16088118952534624068,899325797449220800,7478146667922457182,5439076749557857388,4488714492135392830,899325797993734342,12716765420413437518,11964483578857155687,1037734530352041066,352974801790725228,13021678268539449830,17032720156358348391,7848872326696140486,11592442325332574442,895159041001545886,6946240284543708348,12683832526006968070,17357080771824738407,16630223789103115340,7199599965992560224,2192142953158675486,2190916444699887078,11574297551012798944,916394885568465950,13236214606159945419,8866659542898755084,39121379843694715]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w154,w174,w16,w3,w4,w22,w176],[w154,w178,w3,w4,w2,w22,w123,w176],[w154,w3,w4,w2,w22,w160,w176],[w154,w233,w4,w2,w123,w176],[w154,w3,w4,w2,w123,w176,w184],[w154,w178,w3,w4,w2,w123,w176],[w154,w3,w4,w2,w160,w123,w176],[w166,w154,w3,w4,w2,w123,w176],[w154,w3,w4,w287,w22,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 461 [6876035652543070028,7812633291910474857,453539083431898124,1037729961148858431,7471413638188699244,4676648913557221062,122753275980272763,8903388802935881851,16046800526286592989,1953215327168749245,12344526966956865311,16100915888469949109,10311906415870016641,885927047460540859,17312328194577240543,1945820784490135552,178921017754459419,8897819522995627962,12085333164590348218,13143668532866743163,13115205452599856711,14389136053212248935,17036772628785164542,15406533881303466230,46665868693774369,13236889073809886015,1948892885210382407,14298026990186377696,13835572743790579558,16429200300250389669,5099876603324467120,8865248589488856347,1946030990169981664,7574480155180780288,15950867367964036573,16103691013778690063,17298129169238439825,4629785065857208064,15450822406831020827,15463423748989742188,12745698981775854555,13959240592683368689,4646442796696319925,12803750351071505412,15361658452918899441,13510678974026416379,5976806351475634609,14752867216987659197,443042651412947390,16620077993436122142,8889649117559930528,64746274270000102,136829877193139742]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w154,w3,w4,w2,w22,w270,w176],[w154,w48,w178,w3,w4,w2,w176],[w154,w288,w3,w4,w22,w176],[w154,w3,w4,w2,w221,w176],[w292,w3,w4,w2,w22,w176],[w154,w3,w4,w274,w22,w176],[w154,w3,w4,w2,w275,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 272 [66124280092035586,8888611064526174990,1949500105501948597,1964049146932038844,721321178889322510,12689871622293373418,12716773640879848625,12804824921723896247,16197772255472340487,11594176857732153856,13856173832508989502,14690877226232973280,1146744491466686950,332711887323762176,13892421504467066944,1953155944681683915,8784867043416506397,8072617534299179566,13194362863481806816,909939067945246332,733647925848861710,12961482901913865342,425376913184567300,8898561108460842498,288311604452766432,13194152843869428542,24188]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w154,w178,w234,w4,w2,w22,w176],[w154,w178,w3,w4,w2,w22,w189,w176],[w154,w185,w178,w3,w4,w2,w22,w176],[w154,w178,w3,w4,w2,w22,w173],[w154,w174,w178,w3,w4,w2,w22],[w154,w194,w3,w4,w2,w22,w176],[w154,w3,w4,w162,w22,w176],[w174,w16,w231,w3,w4,w22,w56],[w232,w3,w4,w2,w123,w56,w176],[w231,w3,w4,w2,w160,w123,w56,w176],[w16,w3,w293,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 408 [12683798679320745909,2157713194004297594,539039981005561769,18193135648795769799,14973285069901167612,4742777018273995511,518190813923487771,13339083459203398404,2265558139520359197,2265788967970148849,17601974725443909489,32008756874508172,17417420281807100935,13987936289574494000,1963640088454701565,12805827327171625392,3527563621248506609,12807605884292121627,13596844132626267585,10445977260097507582,10445847551763400975,14751388133061733237,4733499488923332800,3021990134389207476,14689747042666590951,1979080364046528527,12529289964148914123,11664055720164249103,3346428377016950976,8639606534694727183,7353829178455671270,16576657734281093135,13021748529164159863,12731929702577518788,10055250133725989728,12666075875997305660,1998385708220509895,14252058266611452827,12884620942490645653,12805906086698791143,17848921370737948593,2164824801984370236,13870169909466172316,8897995449771785223,792827095893391296,795730294597230203,403919645308]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w3,w293,w2,w123,w56,w176],[w16,w3,w294,w22,w56,w176],[w3,w294,w2,w123,w56,w176],[w295,w3,w294,w22,w56,w176],[w3,w294,w2,w296,w56,w176],[w3,w4,w2,w297,w123,w56,w176],[w16,w3,w4,w119,w56,w176],[w16,w3,w4,w22,w56,w298]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 255 [12716766427370467451,16695937865917905415,4015706442322656049,8916014061364939806,6789100192691092394,16149375965654094304,16149369368598461979,2175767546112843323,3594500372019481403,12757310024807735838,12818016516383316960,3738302408206194144,4268017420401238286,6787454732737854219,12746100070193785723,11208222583075093307,7752319801532124299,3188156231642213171,16316149523923307419,14034657959343156657,13670885291396155079,16839770635535304893,802252664015547825,14751472284070521918,2164873296508800183,2504529926160565218,403913753228]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w16,w299,w3,w4,w22,w56,w176],[w16,w299,w3,w4,w22,w56],[w300,w16,w3,w4,w56,w176],[w16,w178,w3,w4,w22,w123,w56,w176],[w16,w3,w4,w22,w160,w56,w176],[w16,w3,w4,w123,w56,w176,w184],[w16,w3,w123,w56,w176,w184],[w301,w16,w3,w123,w56,w176],[w16,w178,w3,w4,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 390 [4470715482128534556,10037435381400161148,814109243254496219,12733871536477051932,12732733924194528432,809252802469742784,796622816194267963,13885172949352921867,16085765125348046786,13983126247439202240,2462566833115115042,13988957531628888620,12965221972244478386,12950076208228908472,13598281235702200297,12889497725034346188,15842409547666940083,13897981507391949707,13672285391213538032,15819979507119553976,13784247748157828110,13315087516861734398,5340692609697025048,14461580777721106060,5497818566571776792,12948043203950140204,3314930906916501939,1784517409781847558,13311999177306267532,4290869418228006445,14101818004336688012,12950321402728395704,12735512055427827640,2740359042412556295,10029107807597937322,11721227857816161420,16215225798676818474,11664074640140066656,16407141810428841495,10096555656191090209,1421089885475955230,13863772573205049391,1288746219778837528,1264404462120599809,149165744607]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w16,w3,w4,w160,w123,w56,w176],[w166,w16,w3,w4,w123,w56,w176],[w16,w3,w4,w22,w270,w56,w176],[w16,w48,w178,w3,w4,w56,w176],[w16,w3,w4,w151,w56,w176],[w16,w3,w4,w22,w56,w271],[w16,w181,w3,w4,w22,w56,w176],[w16,w181,w3,w4,w22,w56],[w16,w3,w105,w4,w22,w56,w176,w173],[w174,w16,w3,w105,w4,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 336 [12950841661290434011,7475639768088886712,11664194481417877115,2161086568319424699,16108349052053217226,11735127778880177825,15842409889271831338,10127207482136099723,17127939446193359755,17072262021284319984,11664282957438114749,575245923168951806,12812105083631930587,12703248332457816520,10022964112114392580,15819979506410328353,802222565581663246,12948195874462997259,10127496933895882931,16145423485232744032,3175565649200812321,12884157234048187825,2008638496158436797,3197012637232732337,2504612853809208283,16149375965654094304,2044083565052608027,5405414327866629196,13672287130239680587,16230411287212114632,14749074086902882592,1351394356651764770,2166759375898426939,2462409320868663100,13988963163324932396,13614584798444509906,15121834194337992881,66842319699386]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w16,w159,w4,w22,w56,w176],[w16,w133,w3,w4,w22,w56,w176,w173],[w174,w16,w133,w3,w4,w22,w56,w176],[w16,w3,w4,w221,w56,w176],[w16,w302,w4,w22,w56,w176],[w16,w3,w4,w275,w56,w176],[w16,w3,w4,w22,w276,w176],[w16,w178,w3,w4,w22,w189,w56,w176],[w185,w16,w178,w3,w4,w22,w56,w176],[w16,w178,w3,w4,w22,w56,w173],[w174,w16,w178,w3,w4,w22,w56],[w16,w3,w4,w22,w277,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 332 [14612704021203511932,13991604471269608139,14602851569231383498,8983128937883110055,17437975141144469674,14024820706075497485,3232726662963477538,6565674567147334690,18017507018020805515,14824209829114678541,10804333202590974658,13311991628032916540,63333067749113277,3319735164317929918,1288062641678377356,13698789111498846475,797331876550324706,135545644026366859,17129407695138001342,13694057444849082545,12880896143294071265,1006763118057207520,15820207576541367052,4259855337254525836,4340497570180352971,13911633253505675743,1779356414307774648,12252899412266778763,18189769565545470875,13312852564850183110,1006747253169440952,15788736128039554060,17459185044077599516,13026858606204738385,13461520646963508429,3209812149468321981,36482318]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w3,w4,w303,w22,w56,w176],[w16,w194,w3,w4,w22,w56,w176],[w16,w3,w4,w22,w254,w56,w173],[w174,w16,w3,w4,w22,w254,w56],[w16,w304,w4,w22,w56,w176],[w16,w3,w280,w22,w56,w176],[w16,w3,w281,w22,w56,w176],[w239,w4,w2,w22,w123,w56,w176],[w181,w3,w4,w2,w22,w123,w56,w176],[w181,w3,w4,w2,w22,w123,w56],[w3,w105,w4,w2,w22,w160,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 362 [14684864661544443451,836611849574927212,4255510065422507019,11172194391637756702,2026069795637431054,836786193837071371,827619219105057756,3209675495533415435,1065972918328773708,12817117128684194779,854430533384084984,2218879385893288974,13309208163529325067,11872826395923100616,14462404982180196538,13380388766699799752,4340055378361775049,10033047162204701615,16347515982585760572,8867062957516240833,3180152932384246572,16191052159354936843,13384892404547500226,2462527584372403680,12880896100350692140,2163382254387249632,16266440973176475825,91204355084133067,11031881832198066256,3187189794208870641,16106376661610588433,12771379507427867313,17710039078557628091,17969636693514682311,6733714691735019360,6741059581968256913,6558844008265348911,11032011357808171264,10453632857635633979,8573360412450986014,14427341594730421584,16280931895904165685,2283]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w159,w4,w2,w22,w123,w56,w176],[w133,w3,w4,w2,w22,w160,w56,w176],[w305,w4,w2,w22,w123,w56,w176],[w178,w3,w4,w2,w22,w160,w56],[w196,w3,w4,w2,w22,w160,w56,w176],[w4,w2,w22,w160,w241,w56,w176],[w195,w3,w4,w2,w22,w160,w56,w176],[w195,w4,w2,w22,w160,w56,w176],[w163,w3,w4,w22,w160,w56,w176],[w3,w4,w2,w22,w242,w160,w56,w176],[w243,w3,w4,w2,w22,w160,w56,w176],[w306,w4,w2,w22,w123,w56,w176],[w207,w3,w4,w2,w22,w56,w176],[w197,w3,w4,w2,w123,w56,w176],[w166,w233,w3,w4,w2,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 504 [11936116440909800906,649120650051078720,14495978347207131881,43396264408947403,9899749134274502889,18162948022307478104,8014344372375759202,13304461769668662536,4277294091034772494,16406924682064933345,14246387265683202323,16625281831263848316,6853118999160105776,16073011726396626416,18126720348086800305,3653419488174349341,10174689147422110507,14601576897031567391,5886726652093493756,1980277744939864543,1973968292159013087,14173044290947759823,5889795381604139454,2124606044345123295,1971084719191563803,1980330521498013467,2003086920014487775,1980452969503370011,16077303099226709964,16203806521547014880,13604468140484443330,13195490811861906773,13970126305395601901,18406738397023301829,11172193774532761885,14533377379381927820,2159438331944745400,17419287531085750172,8213956276307082269,17004177273613266139,12911200135722622365,16110076446524579326,2511915619463301088,11059613937832778107,2966969647786368658,5969366104576020713,14538121780759210923,16972863092254552521,18127602795157567723,12437016986684881817,13000541288199934697,11208205596626718257,6655357359842832820,1958638304479274937,1953978312207137659,4735455563127659293,15842330998103284494,3599254659492159083,17419573572692417307,15361599053251877681,944282005947]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w307,w3,w4,w123,w56,w176],[w248,w3,w4,w2,w123,w56,w176],[w3,w4,w2,w123,w56,w271],[w181,w3,w4,w2,w123,w56,w176],[w181,w3,w4,w2,w123,w56],[w3,w105,w2,w123,w56,w176,w184],[w3,w105,w4,w2,w160,w123,w56,w176],[w166,w3,w105,w4,w2,w123,w56,w176],[w159,w4,w2,w123,w56,w176],[w133,w3,w2,w123,w56,w176,w184],[w133,w3,w4,w2,w160,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 398 [2021724306648288923,1013329082904779675,1784235934526061536,2965935758193309966,10059664685739869248,6682052582578428811,15254041587160833843,16406944470070267418,3255272528047529105,3738302408206196255,4268017420401238286,4117013415965833995,11172888847413690462,15122924182592785291,17559884596128592785,17713186343705718045,1102570417109918204,2162451944291769846,15122839312722284305,10532086771218342134,16407142951339033057,1014682214624469651,14942114609473096763,10168551486825389343,15838334552912337245,5556864752907830065,16085605653830816223,1377289994350734033,17713184218985869201,11674071365637225757,12403480629874843806,2449974212720120287,15933157179659252224,11226007997803840032,11592999686109841698,3457953032093638137,15933165995450507926,11699272802477618082,16275905953618856490,11945167582922363120,17553549124714680602,17559783298720931357,43749289501]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w166,w133,w3,w4,w2,w123,w56,w176],[w288,w3,w4,w123,w56,w176],[w3,w188,w2,w123,w56,w184],[w3,w188,w4,w2,w160,w123,w56,w176],[w3,w4,w2,w160,w123,w56,w184],[w302,w4,w2,w123,w56,w176],[w3,w4,w274,w123,w56,w176],[w3,w4,w2,w236,w123,w56,w176],[w3,w4,w2,w236,w56,w176],[w3,w4,w2,w123,w276,w176],[w178,w3,w4,w251,w2,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 302 [18238999845628623547,5715341908434089651,11208223120263193333,1256111893254970382,16222265928830684688,2166761792771856578,3594169593601342432,3594468652190939953,6200885850232573278,11481631816863166691,6781850146651828237,17646064441928032735,16275790048134139165,11593351262480768502,1635768972343184890,16216956350175633438,4254559397759098417,12817629582813180386,13310874347347247593,11177426167856150969,12818140208161331996,1432215325148852717,12950960785535744782,13382650471503762235,7752319800905491384,135422663398767547,13489331137663853502,14101810312276488673,3594468659992339377,16374544965008744798,12948887639450394128,16398214402993722288,17515598522386986678,36381]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w178,w3,w4,w2,w160,w123,w56,w176],[w178,w3,w4,w2,w160,w123,w56],[w166,w178,w3,w4,w2,w123,w56],[w253,w3,w4,w2,w123,w56,w176],[w166,w3,w4,w2,w128,w56,w176],[w196,w3,w4,w2,w160,w123,w56,w176],[w195,w3,w4,w2,w160,w123,w56,w176],[w3,w4,w2,w160,w238,w123,w56,w176],[w163,w3,w4,w160,w123,w56,w176],[w163,w3,w4,w123,w56,w176],[w3,w4,w2,w242,w160,w123,w56,w176],[w243,w3,w4,w2,w160,w123,w56,w176],[w3,w4,w2,w160,w123,w254,w56,w176],[w207,w3,w4,w2,w123,w56,w176],[w304,w4,w2,w123,w56,w176],[w3,w280,w2,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 448 [2178020243622030267,12960193275572117307,10240606001348131766,17703369545483018719,16275870505756481821,4603205591037346302,17428683296404004638,11761384562175712754,12165086685212827450,13165907833842938083,7574481382162297265,17866306658665689567,16109127322643152653,4934692881956911601,13310864864776409467,13450517842408884664,3440667785780704054,6705469650263484818,18283974136115687903,6655355931642866322,6121270617979663695,5733912665211271471,13672278316688541685,17428752014477948598,16103690417489165530,13897857482744453009,14787602348258898357,11664074605151973855,14815589322705845051,17681378269665027035,2223524553871283725,16099470495544242655,14534490247625831553,17428787750223006136,17428894402633119939,14046076339232906750,13310873277118922168,17791947282865832169,2157767065794997350,16073397607984127751,16840868612747479441,3471696981929041392,16108404234335216095,18280319454127438561,13606785008328785965,15421133664043268813,207110585699882233,12942101247438327,3313180244526863695,3312038701642987840,12807035675841377120,14081466555040315577,2473024834475833013,17726976934403646105,10930485429093393146,16398214334186169059,2493517252201069249,8871572174329683513,16398214993574340538,10532154873388146209,11151118057348973027,1657591778130210]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w3,w281,w2,w123,w56,w176],[w3,w4,w2,w308,w123,w56,w176],[w178,w135,w4,w2,w22,w56,w176],[w178,w3,w4,w287,w22,w56,w176],[w48,w181,w3,w4,w2,w56,w176],[w48,w181,w3,w4,w2,w56],[w48,w159,w4,w2,w56,w176],[w239,w4,w2,w22,w56,w176,w184],[w239,w178,w4,w2,w22,w56,w176],[w239,w4,w2,w22,w56,w176,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 374 [1216884570876412385,12732718143016919838,13106480045876650643,13478765869784136519,13382650462117510067,3943301058515356360,15785597473968985779,6581266789742992230,1234285373670494225,2463736242915447067,12810692213642823264,16145423485352982200,797430777232034577,10491623084317707310,13380532112847923515,16230411314841368760,1288133474111447440,2166759317673535769,9085414243043974715,9122818301761266665,4515325979075936800,2315008576799769120,1886616589219578345,17429476947830768129,3187189600941568496,2517787005080895247,78549132248176728,10642783015189671938,1753458525250769119,3311187724359110945,18157139592195792784,17361816565717075205,16136663425512123889,3355959913619835906,690604943996854031]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w174,w239,w4,w2,w22,w56,w176],[w307,w178,w3,w4,w22,w56,w176],[w3,w4,w2,w151,w56,w176,w184],[w178,w3,w4,w2,w151,w56,w176],[w181,w3,w4,w2,w22,w217,w56,w176],[w218,w181,w3,w4,w2,w22,w56,w176],[w181,w3,w4,w2,w22,w56,w184],[w181,w3,w4,w2,w22,w56,w173],[w174,w181,w3,w4,w2,w22,w56],[w181,w3,w4,w2,w22,w217,w56],[w218,w181,w3,w4,w2,w22,w56],[w178,w3,w4,w2,w22,w56,w219,w176],[w178,w3,w105,w4,w2,w22,w56,w173],[w174,w178,w3,w105,w4,w2,w22,w56],[w220,w3,w4,w2,w22,w56,w176],[w194,w3,w105,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 513 [4329033327071809541,11062345499884137516,17363976968638280164,16857247244789351135,12731870849284751810,11230811554825220101,2382932037473715400,2162303467200252689,1572566829350891611,10316861832098941789,9639992847872162047,14821730494082388316,6655345443806753474,16222303481376080152,2526291726292817360,3229131473042500498,3429132381407699193,17368710241915068663,6566281322363326456,1302099899988379056,3187189600926436849,3169402912679761369,16842161865749142315,2278744032143972081,10813068985430115761,4367931845762978079,14034275058178809148,10068246222127141571,17713038866519931067,10994926898739659122,13518569316206508937,11507365111769306639,10813084378622566329,1150950903613329951,15560756265232481715,17566730542148205051,11385908092749615052,4335841838164294716,9914843221432482860,13939474076188826521,13301814023914963651,1125264058677264319,2158290334373588630,15393055808905678651,17943149558215938740,17488375588543602598,16076604730019746093,3528796541684218370,18352927963649649491,11284961407467790637,13505136357428410652,17923090358935142072,13335052641264860151,1125371364374728639,1025854325376487065,17804074943899882217,854643314416136237,3975697377964907]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w3,w105,w4,w162,w22,w56,w176],[w159,w4,w2,w22,w56,w176,w184],[w178,w159,w4,w2,w22,w56,w176],[w159,w4,w2,w22,w56,w176,w173],[w174,w159,w4,w2,w22,w56,w176],[w133,w178,w3,w4,w2,w22,w56,w173],[w174,w133,w178,w3,w4,w2,w22,w56],[w133,w194,w3,w4,w2,w22,w56,w176],[w133,w3,w4,w162,w22,w56,w176],[w4,w309,w2,w22,w221,w56,w176],[w305,w4,w2,w22,w221,w56,w176],[w305,w178,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 479 [7783028556675925564,4354202924418924143,2066374740893634364,2034567313587244860,10055196625661102876,206986620399459900,16209526118477278719,2476168615275863612,1020727610874790378,17303076208700685327,3218994754784129728,13905357513301830828,6510050192885203193,3183108341880235264,2370486141874010540,11529753953821130888,621742077647923874,3310887530500590607,13098097253394079569,18113407010338345199,17984614230341701557,17348129996085661568,17357938944499085613,14106052224225566656,1089479750726930066,18111671757554682248,14034272395184768507,6161194257286755266,18107163136041011608,17984614787980443572,9291991875415969664,1102990547235357641,6888866207680113560,1359835486430106099,9131307188596636054,12775724142344737503,7188810499209125774,14615245199130835982,7749440674109116657,3110595620829358908,15260403216478237967,15641809908376257478,15259266526520058615,2166016264175339479,770303612916339758,13020949619486085646,1954036335406814131,2307255881891322692,1251502691110167521,8632375007932894242,8071014680765990348,6174924151710671793,14101809570856900021,142540]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w288,w3,w4,w221,w56,w176],[w288,w178,w3,w4,w22,w56,w176],[w178,w3,w4,w2,w221,w56,w176],[w3,w188,w4,w2,w160,w221,w56,w176],[w178,w3,w188,w4,w2,w22,w189,w56],[w185,w178,w3,w188,w4,w2,w22,w56],[w310,w3,w4,w2,w22,w56],[w178,w3,w4,w2,w275,w56],[w178,w310,w3,w4,w2,w22,w56],[w311,w3,w4,w2,w22,w189,w56,w176],[w185,w311,w3,w4,w2,w22,w56,w176],[w311,w178,w3,w4,w2,w22,w56,w173],[w174,w311,w178,w3,w4,w2,w22,w56],[w234,w3,w4,w2,w22,w189,w56,w176],[w185,w234,w3,w4,w2,w22,w56,w176],[w178,w234,w3,w4,w2,w22,w56,w173],[w174,w178,w234,w3,w4,w2,w22,w56],[w222,w3,w4,w2,w22,w189,w56,w176],[w3,w223,w4,w2,w22,w189,w56,w176],[w178,w3,w4,w260,w22,w56,w176],[w185,w222,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 417 [2079496569945461216,12762040320088174299,1015775988150808857,1202954445179215579,13671152805166047409,2382932037466991037,2162303467200252689,3942536277982436147,2535825863547752930,3714690347959378705,4265908525912690162,18406172315486917343,7724583418036693808,801125191639882803,279537782765599547,1383696910279369502,12829401504072732899,795745337510847264,16221440166861683515,3738271631037111811,16366276806685352222,4254541737168646833,2173831374553942843,3522132530294759987,17855855262270435507,7732886904226906141,286959421768974771,8443913005233934,4680202823092581147,2159419648030737691,10511150021075093264,3460962449160732603,11164899572839023375,15537238855107403547,16225890809895842503,4101577729264384159,17699391917742421839,868292531440857117,10095956607000841163,9050945985809456027,13596572964764884381,15131163126284726460,3312618324574936843,7929626379776352241,832334202242043276,17417860394399113951,51328524845]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w185,w3,w223,w4,w2,w22,w56,w176],[w178,w262,w4,w2,w22,w56,w176],[w178,w3,w2,w22,w56,w312,w176],[w222,w178,w3,w4,w2,w22,w56,w173],[w174,w222,w178,w3,w4,w2,w22,w56],[w212,w178,w4,w2,w22,w56,w176],[w178,w3,w223,w4,w2,w22,w56,w173],[w174,w178,w3,w223,w4,w2,w22,w56],[w178,w225,w3,w4,w2,w22,w56,w176],[w226,w178,w3,w4,w2,w22,w56,w176],[w178,w313,w4,w2,w22,w56,w176],[w178,w3,w314,w2,w22,w56,w176],[w178,w3,w315,w2,w22,w56,w176],[w178,w3,w4,w2,w22,w277,w56],[w178,w3,w4,w190,w2,w22,w56],[w306,w178,w4,w2,w22,w56,w176],[w316,w178,w3,w2,w22,w56,w176],[w4,w264,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 463 [3394574075251370076,3174852720052350775,16127722290949139628,12837653735932465698,2862644150252179239,4768743329203228494,12878186403873497823,176205886394637442,12745769881197915306,2512812063730379554,15358082988931355126,6422688459943784690,18049055263939077499,1359975773771580144,1093856107336707582,3310844086638527023,1295201668578860914,11723768067148361207,2276903991922193306,12766440640551449010,10170153869570653970,1970245351020584028,3246650636019068338,2860393252385175620,8897741393421214431,3253774635801621218,13166511566473404958,11540227902745182934,3083490965372087850,1263377803149173458,1310005234998777616,12912614888319398577,9299512327595941309,1382077329285107935,1024801651755110623,17523700428157692715,16098149784910537757,17488246061486897698,8888516471629668225,12859951908153520763,8901695812400235212,14684868886793822437,2657528494130605389,5557688306078788369,16509734568457485115,13242772827274161697,13453759196806899143,16527273978937375578,6637839429237654962,124190]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w317,w3,w4,w2,w22,w56,w176],[w3,w4,w2,w22,w318,w56,w176],[w319,w194,w3,w4,w2,w22,w56,w176],[w194,w235,w3,w4,w2,w22,w56,w176],[w265,w194,w3,w4,w22,w56,w176],[w191,w194,w3,w4,w2,w22,w56,w176],[w194,w3,w228,w4,w2,w22,w56,w176],[w3,w4,w156,w22,w56,w176],[w3,w4,w2,w22,w56,w312,w173],[w174,w3,w4,w2,w22,w56,w312],[w4,w224,w2,w22,w56,w176],[w4,w320,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 403 [11249009673373399733,13742940332964387996,16213060208975536526,13090647047424685509,1090123726412733482,13527056028067874245,6659518434036813302,3137016537257723151,13244160125611718699,13238274717552152439,14951320413790788722,16072796888466399993,921863582781404528,15824412741479418636,15145038348625484574,15784776994695875453,18312444827747994571,795971153688261165,14399894001910937579,9073525067275112338,6625132462228867372,3113870521470728463,885512648366359263,12739855469174112895,17397932693782393321,14631259462502742045,16112642576750480139,17734965523179484272,12735370307961020257,6272935842199622128,1139681322234945435,15059226861290065405,1005122632349068955,13713287076751220567,12320717517954726303,11212640690890493756,5590334636795051085,16811280297711184683,16121192979912913712,4509140319661440948,13527048898318408508,2158036194239074994,8870106519628210908,6173121950898683004,14614101315578866603,12428998317957630663,5643819250988737916,6175963903707469282,1953188354135381419,2194857092123925372,2185852322506453733]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w280,w321,w2,w22,w56,w176],[w281,w322,w2,w22,w56,w176],[w323,w3,w281,w22,w56,w176],[w3,w281,w2,w324,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 296) (nx := stop_x_6) (decHints stop_P 116 [1017850786268450395,16670985908620998375,16552924019087749553,1505805256630148721,16552382789477882718,4259848557468539650,16653848657461664574,13694057444848821681,12880896143294071265,3738302408206194144,4268017420401238286,4117013415965833995,94]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)))) ++ (((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12)) ++ ((stop_d_7_13 ++ stop_d_7_14) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17))))) ++ ((((stop_d_7_18 ++ stop_d_7_19) ++ (stop_d_7_20 ++ stop_d_7_21)) ++ ((stop_d_7_22 ++ stop_d_7_23) ++ (stop_d_7_24 ++ (stop_d_7_25 ++ stop_d_7_26)))) ++ (((stop_d_7_27 ++ stop_d_7_28) ++ (stop_d_7_29 ++ stop_d_7_30)) ++ ((stop_d_7_31 ++ stop_d_7_32) ++ (stop_d_7_33 ++ (stop_d_7_34 ++ stop_d_7_35))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12)) (LevelN_append (LevelN_append stop_l_7_13 stop_l_7_14) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_18 stop_l_7_19) (LevelN_append stop_l_7_20 stop_l_7_21)) (LevelN_append (LevelN_append stop_l_7_22 stop_l_7_23) (LevelN_append stop_l_7_24 (LevelN_append stop_l_7_25 stop_l_7_26)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_27 stop_l_7_28) (LevelN_append stop_l_7_29 stop_l_7_30)) (LevelN_append (LevelN_append stop_l_7_31 stop_l_7_32) (LevelN_append stop_l_7_33 (LevelN_append stop_l_7_34 stop_l_7_35))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 407 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w268,w3,w4,w22,w56,w176],[w3,w4,w2,w141,w56,w176],[w3,w4,w2,w22,w56,w269],[w155,w3,w4,w2,w22,w56,w176],[w155,w3,w4,w2,w22,w56],[w154,w0,w4,w2,w22,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 284 [13698907301209718347,11181957769973800523,1202775908351750043,5645841843266108991,17731487308406136427,7762916492508509808,13780758119793933163,15789152665150599622,17513922692370886070,4256432393702749413,7202167501353926879,3508835303410258147,16527695091182252517,18170752023621491376,14103518876498833707,5722795276359552185,6824619575077877424,16538326276427759192,16569187178944215830,17803044136272205695,14644521934394233333,8337217190279592907,5728492628651752429,17722120080736385914,504331499751789052,12777115689360013439,14191492354509840083,15257878542735966129,3335828499600752350,1089401501067688677,16479075124132561648,2590698364160238322,12102436962257876720,47092]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w16,w0,w3,w4,w22,w56,w176],[w0,w3,w4,w2,w22,w123,w56,w176],[w0,w3,w4,w2,w123,w56,w176],[w48,w0,w3,w4,w2,w56,w176],[w0,w3,w4,w2,w22,w56,w176,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 401 [16407143827547524683,18280419532944905393,1495443065737187732,17429443964118835532,17482493343722852243,1301001592114138082,17783415728274262830,13158186215848141364,7717968770808615144,1217304212316533099,2665672555583607132,1029835212242292964,1310056302225302514,4703084345804865819,13066545809928962626,1217098976914261749,17992189158626104987,2166809841426883650,4955357615135745011,4629777684540530929,1442282345981674496,2382654966263248406,4279461643204293345,2172489169696597563,4747395386944189087,7946089450294611732,10045482062446992961,1805404418785123094,16489069388883899166,1361826799388582929,1756649050568255086,12767899218330204958,3103298044709398513,63349217659154702,16261190612990489102,1670291886853370800,8366409047950287799,304957000655284]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w178,w0,w3,w4,w2,w22,w56,w176],[w0,w3,w4,w2,w22,w56,w176,w173],[w174,w0,w3,w4,w2,w22,w56,w176],[w4,w1,w2,w22,w123,w56,w176],[w136,w4,w1,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 389 [13020946066607658775,13066547956070433716,15253998775533833749,2251673455276634398,18163266547325473585,810402604696473852,17560573854358838800,12989365730534649686,18139263018399075177,8744966400385486443,13211127329405854391,2530451223785198258,13061749535957908292,1544580890828909402,7258816826585685783,18119231329588786763,12928522487554856375,12370072419262229297,5144435368446073621,4919044578039518555,13527047188741928603,10792253890200921791,4706010900713904923,5720780439713370036,8362731951378146035,4892679818170052836,9723854847508103470,12558691175929415153,4760124753764963499,16594373077604124270,12863110547375395909,1956242495438693797,2182603321491943863,5072379513806741313,8133882548114010433,1217166398864224481,13713037751239971044,5036790672787562332,123486]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w105,w4,w1,w2,w22,w56,w176],[w133,w4,w1,w2,w22,w56,w176],[w188,w4,w1,w2,w22,w56,w176],[w188,w1,w2,w22,w56,w176],[w4,w1,w2,w22,w56,w176,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 437 [13093289804339459301,16551870316695053747,6588668337737539444,5828070178327040270,16210692433457647185,6623646087634073013,16408220197089161696,8069279551117940145,13455276520874137022,5408361270325131957,16553559164565801819,1217556182755859264,6566838072235923394,1306509045302093147,13092140726811768306,723491758975347541,13068104356555631867,6574037453372087123,6916198617325090213,11457968502302160309,17384240996686695958,6563175214874681730,12745533352020409361,2369204626191748627,4968000314789667041,12889435234348433551,8192577954071323619,1958964811418968503,2387219065750139195,8864122538151179343,18021169236368558000,8102108830432812978,4261457191077982640,10439189706399796010,2819736540667323322,12770822821288926986,1294493595857918737,8102040635126563047,536195488947832608,12806742380959461495,13198426682638316465,12949947568640965491,4676784920116505124,12850840299592163767,922997]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w301,w4,w1,w2,w22,w56,w176],[w178,w4,w1,w2,w22,w56,w176],[w178,w1,w2,w22,w56,w176],[w126,w4,w1,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 349 [12817677678655238369,1445865740800038068,1250615594707579313,1265330150256872949,17491425703597445489,4259881758404704525,8867149932326412862,12739759445663329029,13781490727981921459,6567404405862138610,18173132864654301786,12811399454595988657,1275009622619395569,1395873094600437631,12716882318297351409,14626583015819606787,1947726607624164319,12872328129846918091,2951857950689031100,8501857295850336695,17419007323157811143,17523308176623132569,14678058633681813298,14410670473012280503,9207468457800749295,17134819769374853915,12911569217396665803,17831649899303356657,2187360622739348274,13097694065575308203,12746706147159093477,16577282244660130789,6582945808325551169,16957659773347099362,6175673020500929349,1032931465229982550,12805241232396600404,21941]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w4,w1,w2,w22,w56,w176,w173],[w174,w4,w1,w2,w22,w56,w176],[w4,w1,w2,w22,w254,w56,w176],[w325,w4,w1,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 328 [16129345077538732020,10321815347502379152,8500281408860133234,13250876488538151159,17842809145299504714,3333990057641293497,16683012473447401519,1274769758393562546,5382052319463411227,8387474251860821163,5021994188434420148,16465991751493238558,6857027243112130288,1961583406461596085,9107519677629058020,1979076888091718884,1563327806235010331,13775989772531338843,16552834709533259702,8932247427108682416,13051254378157812571,14662817804147080894,6560719135093521611,6592275669857950539,6581182215646359310,1034446866345228059,17446482428642947813,12330393821398326217,6596638050966264747,1034434125657492238,16302556648626346779,13093907152013448629,12819315933159222101,14651819052502598065,6580239933522687413,512941646425548635]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w3,w4,w326,w2,w22,w56,w176],[w13,w143,w4,w2,w22,w176],[w13,w16,w3,w4,w22,w56,w176],[w13,w3,w4,w2,w22,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 322 [3337355676907143397,12694242057735103915,5621026276882000650,52637747408125980,6366888862919191403,8992310829401421291,14374307700114508747,13106912488901728203,13713993788823038814,17593297533464288843,17332367568216694632,5448216502123514873,16478968229432892430,13844218557772106593,3111650938866692,14100988197991034443,881311486942798016,2370221304347446075,27554550389191295,8074882141130849,1885366395658970790,13527486963459404004,6610075251546437296,13165910308514675643,1167411993055574970,16430336165626012644,12346536650756946769,13005070006641380020,1948420646639887943,5350633382032467520,17705151771980795714,185563067]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w13,w3,w4,w2,w123,w56,w176],[w13,w48,w3,w4,w2,w56,w176],[w13,w3,w4,w2,w22,w56,w176,w184],[w13,w178,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 397 [627842484106313953,2358486184642720923,1153769261104144608,19782098079522369,4613069144160732283,7426260280352733952,13763282047907807238,7088889864958771228,8205323923173588074,11719123731415544048,2180106932886326196,16181604335183686070,16429184425428649408,16457248250314023941,3342203616462606115,11719032947050811408,2556640527836184593,13075372490106106016,1923225242786509498,8865248159080711936,508351547479486976,12730364818715531088,57405161907883530,13207664398672359681,6581371427993426804,3124005806513279253,12685355925464197931,3100641070304396035,12730456811127234574,14174148267890686650,1564250680132833088,265848700561784846,12727189723060613243,6492220496219655,187032832822219]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w13,w3,w4,w2,w22,w56,w176,w173],[w174,w13,w3,w4,w2,w22,w56,w176],[w13,w4,w2,w22,w327,w56,w176],[w13,w4,w2,w22,w56,w176,w328]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 350 [13495520861921273083,14252128565838179259,6281161877141060501,12713709213137940567,12890652395121815119,8381118938460982015,12346436635474744571,8185564224505473716,13135834592569469681,9202902490347228004,3474163634875512155,13453471562207768683,12750166999157156682,5023015192968776545,13518552138200797108,2016369934904028011,16499811532022688763,18105767924473291874,13791424053455297348,8362731624960667898,7950635948381810916,4640397449698297172,6534741386179133664,18087789153914839070,13577158692194747574,18088116345940242006,16502684638130450656,16149440835296748802,8992311502246162452,14374307700114508747,16522315071246567371,14700890494015599025,611323327973]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w13,w4,w326,w2,w22,w56,w176],[w13,w4,w2,w22,w123,w56,w176],[w136,w13,w4,w2,w22,w56,w176],[w13,w188,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 314 [1031586343470428245,2185900219219750928,1082002730995988192,13581938364853259787,14683929186056633532,16558886787739441099,322852074884369987,11943593148661019732,4877932829876924508,9291349283429421377,17611077839276002322,13161200773236745893,6875415857181206004,4766112705208278890,6510845033146272607,17061730918876951130,1247015691799708145,12800902582751683766,1016899690007172373,4612818927960486367,1459481156977541600,4675242386430968129,4279464345864988219,80551067091354182,16152688597693204977,17384240996686708242,6563175214874681776,16270430210742238993,17429561931506901937,33177654512740]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w13,w4,w2,w22,w56,w176,w184],[w301,w13,w4,w2,w22,w56,w176],[w13,w178,w4,w2,w22,w56,w176],[w13,w4,w2,w22,w56,w176,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 405 [2340472884835104624,8863207244990096592,12771024483827297029,1302029307837422771,14714369307192377618,11795556120510843675,13285864964711759026,12260121690089944243,14357964627232190898,6569241845367420028,16242777611810746967,8205341991552464052,6864015710763422745,6582874321349335835,16152687898274094865,13603933891004673554,8192577954071323619,395097432353808823,554007658385883307,12684300654300110971,17527875669383233543,3743405307624897331,12751009619732545567,16238614274794209311,140006441724089265,1237505693364313889,4266020727382199500,3743234226191070015,14700297471271321403,11721217057038137999,5746510435247132234,8579070716960111611,14631286376226344187,17874781753328323430,14596109753631177600,13039924217489704732,9208573396245067372,14973404419628463971,5420069740023860065,5531628774330711236,18157330914864841140,6590303096013847415,14964751]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w174,w13,w4,w2,w22,w56,w176],[w154,w283,w4,w2,w22,w176],[w283,w16,w3,w4,w22,w56,w176],[w283,w178,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 313 [12811704859740976635,4558752349064842433,14707423713506511716,1970341680590599039,13813740682767230043,1079558770351930191,4897211869996718875,9295355709349756100,18213045908345436175,17796893391574004748,7223522444697663104,14719113899647127476,9295343532900334431,71585786275136229,16479847861525406900,7707824689789557490,14044952392762678859,10044956873706236081,1037171845762550603,13381008914828551899,12818570454834459880,16478926899308442807,10037251633288247219,8865266185173457803,12087917301327247280,13165177601254668924,1980311783568262839,50581592308022139,15868346299778771491,13381097568594473397,13488534565609388216,12805905483769928635,12618658664970656631,3493521385931677238,2732837662]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w3,w4,w229,w2,w22,w56,w176],[w177,w3,w4,w2,w22,w56,w176],[w329,w3,w4,w2,w22,w56,w176],[w16,w143,w3,w4,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 424 [6535474432501424357,9596755077442221547,2315415546438884952,17438536477010569474,3009189339348482077,9852634302849464604,16333305384023927723,18243234989014196912,14975260207118584317,16110644564219943042,12370004901993809281,1279319775397632693,12762106306020100545,13527425057377661211,12370131346796153528,16530495353910374625,9777560554125845776,3319971309523177957,9888562467986440671,16109912618749934366,12348506371026557057,2364629554056354485,13896352297040068817,7713939844280204177,13324841416312729817,16504941730328131726,2586627152774770312,6380073083560184364,18243235031166689512,14976488555228858877,2199179943365648002,16479282485871647788,5486165051141000292,14631292542403003594,6990198096446311499,1030070243051811467,2183016613258404396,2755723249685357746,156505319596369410,13124270296595325442,5486169724440203116,10]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w143,w3,w4,w2,w22,w123,w56,w176],[w143,w3,w4,w2,w123,w56,w176],[w48,w143,w3,w4,w2,w56,w176],[w143,w3,w4,w2,w22,w56,w176,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 404 [11208205595899419721,5095463899434302388,9707627106662923195,5900881695221222825,4783984958233032107,5432579514268050436,2182717377922098358,16980973100907689001,17830823535375727339,185246862090545424,2493220180553276305,4121401750347757931,5353168374652354722,334572875961475598,2954398739189605926,2981605905284210720,11684988109717938790,17640336942130211234,1030115548360485136,331828635950769339,10045479747314094737,16476763593942911414,2514765939138356257,11089586456824391936,12763787208277531150,3108046910322844592,3135264770367320590,16209284580335736616,2314885522406091600,5407744131245765232,2428693760296232119,2948589710461773682,15433400]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w178,w143,w3,w4,w2,w22,w56,w176],[w143,w3,w4,w2,w22,w56,w176,w173],[w174,w143,w3,w4,w2,w22,w56,w176],[w143,w3,w4,w229,w2,w22,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 405 [13080741206710986882,17585513430673480378,13469118219553935120,2040376518085455550,13223095249934606114,3108046910322844592,15177696098341528078,161320492087774723,17485826617509720583,6650024627977031562,10059783854979816953,7740446117618555787,9739926528152126651,4672370451063945609,6536146141423265019,9293194959693592235,16591421414314651513,4951227736188378997,8136162230032988478,13301640428934164713,10859185340644911998,1088469969812357995,12806136480153253377,5279494878570593982,10059769404005939548,16808765779296885643,1031240868472525488,10669294489738453497,5648843180968310799,1949661777514230500,16721170561589216648,12962803270599737554,12348507250740079454,2450556480866126309,13988903780069016208,2365033075122029746,14977016390233236626,17955004184094826450,7141724]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w177,w143,w3,w4,w2,w22,w176],[w143,w3,w4,w2,w22,w146,w176],[w143,w3,w4,w2,w22,w176,w330],[w329,w143,w3,w4,w2,w22,w176],[w16,w143,w3,w4,w22,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 377 [6536319185225209864,339091447834656437,17294954593080049739,8133575822781046544,8867013207858737376,16207980131588243688,11520158161986723326,17985439542919638269,16721170529197271325,1045073177283586146,13108670877782660181,652540654666522202,5052557376902697177,1045369798565081318,9621954960192082404,8685031905980583230,16959067367755634517,10568429499545561781,11128438041934460714,8587517289867979803,10714845767496943404,8207840508453885847,15001127156383607640,5416718801340009888,1084537692652129068,9529855461604007409,8928401142166975790,3216347412710117608,15684395324223957418,15505046882880574159,16479247876889219791,14749506534688689252,11962159069729701040,16479373754596762210,14630171403336798054,177980973686000]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w143,w3,w4,w2,w22,w123,w176],[w143,w3,w4,w2,w123,w176],[w136,w143,w3,w4,w2,w22,w176],[w48,w143,w3,w4,w2,w176],[w143,w3,w188,w4,w2,w22,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 333 [11593424740873937140,12181577907202245668,5383028491185939625,2181940342602115909,5048054485275921984,2190069821957104710,17370117960379547716,1220993486866263824,3055164727787200762,16857150375250766378,8883267231588574308,64346700846790148,896485301915197919,17757964295746646262,76396395519498781,5384814514129469960,5425463577594365099,1098957069641344182,4776245384211533322,2180466324895850976,64177273991245376,11600116084407133214,6958629613881025252,7414183866877454622,137002379089858350,2368930652102885378,12704743244361126046,5425436764765363722,18201444079371440,13836256388640010511,14680832202649353743,2002901681750875083,7031]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w143,w3,w4,w2,w22,w176,w184],[w301,w143,w3,w4,w2,w22,w176],[w178,w143,w3,w4,w2,w22,w176],[w143,w3,w4,w2,w22,w176,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 359 [3038287216113087223,970569116760045354,506381209892226816,12323390853161709575,1949140203315526832,8072420973502243295,3346663470295153678,8192864981691447052,17438080556711808628,13452257621052541469,339094747551410954,12683277439465160779,2337372887598112241,2169452095954887392,11590719933322304459,6321559275545788941,13023219058144489703,14920706636178895052,1135991284760776955,3037838335661383154,18190050588654971434,8865248435725005052,1070661406615340976,12702998662004461515,14749771467239504625,8195627168093224123,17962923003496594607,1089380618537400668,15531076222298069313,12341271445885623872,4688041376563770452,17798479748023904014,2159298331579530013,4486911562248140363,14971975]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w174,w143,w3,w4,w2,w22,w176],[w154,w231,w4,w2,w22,w176],[w154,w16,w3,w4,w22,w176],[w154,w3,w4,w2,w22,w123,w176],[w154,w3,w4,w2,w123,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 361 [12994161514252147593,1220723645506431818,5135903159168688155,12186170413168598830,2180227755384127974,4902764073437776319,14923646821469143311,2181728229273247308,71585786275136229,16501458775353700831,2158593057194306224,13380721467028791163,16101633431214880631,12825060751552760753,5497683434805333068,17747755923680265418,2283875639302507697,13890805819897996475,5461473039342420166,14937115443148930607,6988212227033654461,13122396334285963743,1125972540154568556,1027400356881958338,68080341650915343,2373878323691252572,7342173561440833372,12992901777956336612,5166155759522366794,352408753581254174,4928170425627570203,306779459676319974,17298045728370782436,11533469544959659037,2373575191627362831,70404989665087338,1090146129230668303,17583221657948000162,8882719005648242336,17616754296185659636,5742617000149999776,1115799726124298254,1109872741501067463,17996910781215661927,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w154,w136,w3,w4,w2,w22,w176],[w154,w48,w3,w4,w2,w176],[w154,w3,w188,w4,w2,w22,w176],[w154,w3,w4,w2,w22,w176,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 334 [11530380532337217200,11943797606056878304,12341177193090164170,13135675332002862251,724868754854338660,6791511534117717774,1026871713020468806,4748559952876932672,6674418481738039102,6684452035066015328,7125997488372448319,16472793008264442596,2157253911577046625,16936365497790883532,767766629955183072,16189045037897286917,34672032719352565,864773612039102587,13969885599986729439,16175769859572112910,14749777773405712817,3418715291276527483,13599403012577206399,17502988282515889068,17362212102399244274,8102199441725906998,3521656609001898423,12356382418222282111,16076457299388464304,1040339210958735041,877764032635975676,8390684287234372791,3759895566]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w301,w154,w3,w4,w2,w22,w176],[w154,w178,w3,w4,w2,w22,w176],[w154,w3,w4,w2,w22,w176,w173],[w154,w174,w3,w4,w2,w22,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 391 [16941996173569298096,5767616524156162283,17347870919855132165,131131171231763741,8784884609381843998,8072617534299179566,13194362863481802720,4461839986210791036,11804114780300761661,13419950238626147772,394976726470861777,3251026887231384572,13530145617270073173,16069124736083348660,810399460931728593,15546356077464154119,16100486280156052238,15834934449103964849,17564565220362275598,8575078119494417437,12807318955113953024,1978718368915306364,14492403595028648415,16429400050903716341,9130424956520723904,6794382939879552455,6292624596679495238,14640756762828163764,6709786094042353476,7053900484020594439,1037154531411451492,13899362199308383819,68045157235277493,7646932542981186036,8485032390715645742,12994322305010850843,1016408019056637002,7371095926057840655,13178770442606011508,4810371267329055473,17417420258991669492,8134695427797970205,484]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w3,w4,w331,w2,w22,w56,w176],[w290,w3,w4,w2,w22,w56,w176],[w16,w231,w3,w4,w22,w56,w176],[w231,w3,w4,w2,w22,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 349 [6536881755845390565,352811428117959979,12716893245887511420,8196805340946126775,13216793557835827100,13224234672848223094,8942771906372709242,8206999370482895643,6537732777828490030,1232878974450488747,13479768194801573020,6610071589120338705,1767018451324286296,5840705483724468651,6476508684726764030,16407146972935545118,8870977590864059985,13136519881943681851,13240787462498858688,14391165767988326880,15815757315084191671,8956670426875414710,15922398300065817778,556113513501371979,11996182790426724278,11321482900300064710,12788950889357052796,7744990396995385529,8888904668821551979,10888427051198147445,13057135416342830172,16391728218406955866,13129791590307968576,16086356163687566180,228323715787896256]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w231,w3,w4,w2,w123,w56,w176],[w48,w231,w3,w4,w2,w56,w176],[w178,w231,w3,w4,w2,w22,w56,w176],[w231,w3,w4,w2,w22,w56,w173],[w174,w231,w3,w4,w2,w22,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 381 [7617751916460703971,13164276495641261707,2207462750827296439,5064210349403554427,13437412778582506310,4903914444529989559,11574266674810354528,824429260809155376,12284521496716142518,8888995102854340475,8889608345396918835,6990122844233622243,14598340910818834075,5166161160524487845,16592355357819370382,6787459130921191346,5884985400660284795,12876553672840623886,6581266615696143536,824571808460104368,3099223257569246011,12330283698275159664,12716893422786453035,1021088630934548962,12941953801375429095,12982629675183050299,12962518831417990722,12878802565025439231,12821662256071600818,2176332298647908834,4303958772233188139,9095779944687711147,1977556199085903403,13491008663261281051,8194178282517750643,12962518831417990729,17526270181375269631,3899609232884063245,1978854]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w3,w4,w293,w2,w22,w56,w176],[w3,w293,w2,w22,w56,w176],[w3,w294,w4,w2,w22,w56,w176],[w3,w294,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 259 [12356658493162762725,6044690929357074917,8938239958661868382,17345526793103047803,4454586936730045725,14393997771478000958,3941699921240508361,13285255973193888619,2175998084905611490,16335087042161431307,6900330451007580978,8938306241433953038,16365565505133808508,3106975642649178289,6535538532317979998,13106915515957440798,1855936715569239266,12928544887786291649,6824619575078531894,1347344515336299192,16071972778275715870,4485534510415232721,2185102468585797093,12895307540180704811,4256432393702749413,17523754498178597087,16365565505117036061,3106975642649178289,94]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w332,w16,w3,w4,w22,w56,w176],[w332,w3,w4,w2,w123,w56,w176],[w16,w291,w3,w4,w22,w56,w176],[w16,w3,w4,w114,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 339 [5407498361992059915,12735284604069153552,12734129075915918080,814041075393015997,6981899617603554124,13237738149535686155,6952286114450290148,7665320127205777531,2164978026376377980,16419312766141299507,4085762180271693585,3323079741873906587,7206886279209001187,8909381909218833508,4014878233835351604,10115287905961287694,13449914402466149899,2044153865012207159,11262266947093154750,908385289093466955,13025450516099571355,809252907066307779,5407710701098306316,8885122244717263646,13382926438716718767,12685236830858176947,2025670613267769779,2039035639154744379,12836035065676581998,13991591794663258916,867799981146371268,11212727282497757484,2462426817034774962,16112517965214255883,13898610620626482145,795815649660242722,5520126843231002402,1011986294187445403,76]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w16,w3,w4,w22,w56,w176,w333],[w16,w3,w4,w334,w22,w56,w176],[w16,w3,w4,w22,w123,w56,w176],[w16,w3,w4,w123,w56,w176],[w136,w16,w3,w4,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 373 [16004837660673392156,2205389681466285067,3317759619913010123,11212638220960074619,4264358121634175803,11212849338709487883,11208068158866557806,802450763998497691,2034340724502039372,814620036225043228,5407480696526278172,922053881042243083,13384892903857114059,1052500477437807376,11208222776119467579,831911519746497291,16267196144435904690,16767439837865568688,16769648992294844851,16768696254131190208,13149344929431653120,14962784192074464692,16767216471766367086,1336458520510198292,10055286852413394060,16770755101058984113,5538070459522268592,13671206492003060955,700919067953905072,11230601548873284507,17299374775225981755,15782784839671902989,554218860334133024,17405301993197056123,13699381489548037133,13464405959099948529,3296601803842264573,1492463206804273706,5480348993237149872,2157471659107423425,11208222859285404431,432379148289597790,1218418375229726816,16311627793043743009,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w16,w48,w3,w4,w56,w176],[w16,w3,w105,w4,w22,w56,w176],[w16,w133,w3,w4,w22,w56,w176],[w16,w3,w188,w4,w22,w56,w176],[w16,w3,w4,w22,w56,w176,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 394 [1047964991696412299,1578718786650594971,13117892775960847878,2157659705727941479,16407990863766135327,1013841748079985347,14178422471693238603,18280419511201709572,16222274514302611229,5700978653049778353,1217310332500177375,17428715243903396926,5488845799852733382,14538958548001496108,14103808112884690951,2505342473853975242,13020471861684485036,1030355773674375940,16252133926275025708,7354301503644352,742051750751242177,5481199682745516156,5488798474461036814,17566837762624242890,16187277111003492125,798176967335688977,2355957903284452107,12745480768651475723,2008620895979638804,2169593589264386846,1234351424895290251,2441244765516076351,2355578919665241118,14907122089198288907,14634940333792280753,11586390179122891520,554136271165894859,16275881598821010251,1301796211126040778,816260805318193426,831771252875799202,2358247983336360718,247716769385483]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w301,w16,w3,w4,w22,w56,w176],[w16,w178,w3,w4,w22,w56,w176],[w126,w16,w3,w4,w22,w56,w176],[w16,w3,w4,w22,w56,w176,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 352 [12775387360548293393,1264137230073397524,16252236641764237275,17428685455979836609,15999900454062436638,2159688097112064481,2048587104526262734,3268002431343675,809252703907429179,12731871907881368331,12703255659503726771,2159679159867520948,2934321313078041599,914263787631692962,18017159522682387633,16073347826128526365,2242221701039257825,1234497429371412257,832086906615433995,12835309484413879007,2030731029163674528,3205396676662975276,13026857480002219441,12732451017693774312,11191035087631166973,7079266417598307211,13991574136179886946,13309962533890815172,3191966654777572792,13669243682051109602,11190357419798741224,2057753103663270686,836432700613794971,12819697324128469727,12733589070999763133,813858166336588652,17359333364770059787,16072517973102784285,12757308158991448561,12891752957284651232,17343565268381853885,16191778431812984877,15250624]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w174,w16,w3,w4,w22,w56,w176],[w16,w3,w4,w22,w254,w56,w176],[w325,w16,w3,w4,w22,w56,w176],[w3,w105,w4,w2,w22,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 359 [13176366048890002587,13316495229438348132,5480559186797072621,12819972327766445275,17741077415317845224,6963091883021612715,11321482897633704287,1048172730679607478,12618515919895261663,12827060481286736780,8083390417916179688,14393708967841499915,13456950002726252772,13885209100095791552,14590570023626130628,14173610545867009191,11580939118695959586,3175286307519900171,795767332812407490,14822129994136335042,6930460056450548930,16483421712807857163,16190934018001264818,13020105210899509698,12731970266708029616,206903764756651808,13308384004198150330,1030231447594344624,16302480122362744331,14649167400239146945,5497817890619788076,3192080494684408620,12818582304649830578,17367199774411068432,1121924417767608694,1853707397661045010,12784429712519838651,1216835640337636283,1424177414862013151,4292314249898858814,3355486028151634235,3312656922865278495,60655754720]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w133,w3,w4,w2,w22,w123,w56,w176],[w3,w188,w4,w2,w22,w123,w56,w176],[w178,w3,w4,w2,w22,w123,w56,w176],[w3,w4,w2,w22,w160,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 408 [13099265071451792537,13166761400006654137,13527559544123386774,13527664869597998059,11570354850590046481,2467035990830633040,5832741585278636433,13027441247368526738,17988205847400485267,3312656923412171170,1448639758165413633,1226651473298714884,16767353531641376771,7740310877552483088,6634052646556055217,3679816988461445521,3725518206170967601,3616728305241897739,5166520662044581426,13491017262294054836,12928545410433912251,12910530592365034427,1827437372744316598,1974579918773023155,9199992550011927299,3424125724972031476,3545333590905554160,10176760979983204142,3619259348623274163,2390834764834835774,17416668405669475115,2007228257341783845,13056267311705339679,6130207969430600369,12318417739593421535,3584254807606418715,13195324866827377438,12910469031254695421,15987180740336102203,3941233373664514783,1007054928136052331,17421914432977214518,15796129247205760113,7726966289745752547,13679825902550561694,3523706692145429982,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w3,w4,w2,w22,w123,w254,w56,w176],[w233,w3,w4,w2,w123,w56,w176],[w3,w105,w4,w2,w123,w56,w176],[w133,w3,w4,w2,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 388 [13012191624698766114,2376206914205966231,10561259083454948003,11190331595342662339,10861472542670691211,10633961440290257771,12640362498478502883,16999697190267051935,7751226645107387192,13669634008587898894,7730070034926963561,8876849619303047803,5165764290643097523,12084419645493954118,5166890212036410235,11559410623552322400,16624773503761494176,16624716338750516657,16260170018897079797,1143929767523844416,1779356757200150032,18379998297137740209,3531435580016693699,12745506001149681425,4472656706777517555,10532017626942743263,16281676896476405307,2317428743120167647,16312651352629092596,13518032069161294736,3614435688061834930,11545833206712476217,2454638408690208928,1229079049157009324,1667140145460154658,2971158234916498466,11100855467784252562,11743455847252501215,10654249]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w3,w188,w4,w2,w123,w56,w176],[w3,w4,w2,w123,w56,w176,w184],[w301,w3,w4,w2,w123,w56,w176],[w178,w3,w4,w2,w123,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 365 [16144859380460896481,10055149950735680316,1289052236704454833,12745614591360111118,1301837374678371827,4256239963209929486,12948379146886265611,4333271112024830771,7302007892807155,554078009942547647,16358975862679936498,16085604512386495234,2159699092785796704,16078170777367667646,5705562798884468514,12842871459291040824,10020008564999729827,4301751085945793186,16367104568434865003,3310178960830423970,4085762716578427874,17308141732137662899,17446437047054308141,4314466164339319597,1217042952358256926,4268017420719764014,2171266338748775179,4014875522226435555,17920870424291856142,16099116784668613508,135426978762961714,8864122534089523359,13970060809316992944,17892584784522345223,16005216588774526722,3535967759058997475,12734160702349979918,12259839665060330275,3311048643657805298,731120831843]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w3,w4,w2,w128,w123,w56,w176],[w3,w4,w2,w160,w123,w56,w176],[w166,w3,w4,w2,w123,w56,w176],[w3,w4,w2,w123,w254,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 377 [12844875109863633378,10745322807918769303,1814300713294477947,16327441371437804466,11078213735655072400,13392343127548521355,2962923418943339213,12834814130488752434,11468743467814745062,14829750821635095762,3665733111111671771,18195069291295725498,18219525459771480605,6980524291371810077,2027428996068523219,12928632825103200991,17880099614607158774,4840793258532782637,1006762160093999839,3313579361811794742,16623737162252930515,12915687925240159665,15937732066468609245,12942900229570538970,4675824049323898550,3547626747463184611,3941612413294709518,1961863986316982798,13671751706473492959,2158577850982149622,16364845323529427818,15803967687099612593,17663926340073546207,3310958893046771602,13055894768461769571,3665766399331226365,2171266352595265208,4767526099928726139,4015330637812897714,1216562398134184506,841085928755570985,12865422637946088620,3002831867828865945,10532067475218966194,11682588100360422111,35709731]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w325,w3,w4,w2,w123,w56,w176],[w135,w4,w2,w22,w56,w176],[w3,w4,w287,w22,w56,w176],[w3,w4,w2,w22,w270,w56,w176],[w136,w178,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 352 [4818705496063033827,16073878358310657586,16400764811783058498,3617327482042791600,8910295428033012238,4479443603096134298,12397191645074985187,2491022285816466348,3340181821122047545,7002638606038015595,14704786827968429494,5901610380213628401,1289540683806726942,11664078843213366790,13117692373916056167,13310592970437281976,3310439373334440118,10042495602880580468,16072642290122797662,8871645979562678385,9952377567903984389,9286347793604546032,12787986482216493832,12951001427891658237,2175575148201229106,13385738014486344555,16369937848008421837,3019306968658196145,3328413803359169448,4818571362187677242,3310340472076047158,3103844437114958196,10059690286012084915,14252128565833997195,3606821582062760341,2535862050792356624,2260020093713]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w48,w3,w105,w4,w2,w56,w176],[w48,w133,w3,w4,w2,w56,w176],[w48,w3,w188,w4,w2,w56,w176],[w48,w178,w3,w4,w2,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 301 [12891862973678162400,135460937437109907,10022964041492849086,3545210424689138449,10800076306570731281,11219285937783477729,16798682798829976334,18057534844146981570,13369948940181021741,1915035957332122520,723549677012689152,1806393224417386762,16806215806753870354,16362475965727892386,1243276350301548722,12761425968634007056,13898561015358625976,3522138032704130581,16409830835582017854,12890292741491866544,8897776134494322224,14462105910471344355,3546907732599187896,17438976224890198785,12755006738598437050,2386659260028685811,16362463587632279775,716775766818]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w48,w3,w4,w2,w254,w56,w176],[w239,w4,w2,w22,w56,w176],[w307,w3,w4,w22,w56,w176],[w3,w4,w2,w151,w56,w176],[w3,w4,w2,w22,w56,w271],[w181,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 348 [12746237188222690275,1052289423118605883,11737400640329579412,1049935273708852194,11004998244707832291,13090650839844250398,1289589394067975770,2200319592093692204,1007051693301706225,17431345982556875853,2198535969486687501,13972668730033057273,2199130774719546337,12819529990888168988,13696255276202482565,10323058558670635241,16624446151774346014,16081248047771360897,13165907312576763632,1218259951071704763,12810121159589778143,15793238917436786358,6582888823602145324,9634017769333044639,799372300189295288,9287269252945146335,12819549879887866654,6174971780371743202,6767526348515421019,3178648527864282411,16121639601824345244,10068196318112035410,8024107416611777294,6594352165534885306,5700980648411578718,3312697842388184561,3311782980136831108,4336073608678674757,14036945793112907071,15677567054281700818,9679044142270066165,94]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w181,w3,w4,w2,w22,w56],[w3,w105,w4,w2,w22,w56,w176,w184],[w178,w3,w105,w4,w2,w22,w56,w176],[w3,w105,w4,w2,w22,w56,w176,w173],[w174,w3,w105,w4,w2,w22,w56,w176],[w159,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 450 [15272055178722877019,3312207171323636780,16553947293491825029,2158264170309566088,17947445809690571103,17564827169612928045,4818588203850041811,5787142216260521499,3508498845941833232,1234323921070585297,15407171863911140907,1300998382853885459,14102108417444371758,16970167961393681876,17407870464966074040,2275360993942003186,1156889555828859390,2269550450785063164,12759772035984526849,10165737262054186707,16334857197086397151,1572003809876327696,3121803392254718897,8020140039641273490,18127544834158469053,1048100344334452219,13526858811120925113,6137832179770269339,17715334336748427416,18005944303896806701,1572219361745234321,5971594015363912415,6714467662996686030,25225789990082009,9815236308073219765,15259537782488561105,18107075148686211221,18129798744326286841,10059271121829339641,13334713863270676750,3311791755877063611,11671608364338461797,10440410141172289769,10008664538902358365,17492612453213186830,16111893609886571789,9962771145502359298,445279073031324958,11371834508654218745,1005091963836204424,1598207283551546589,356082134521]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w3,w4,w335,w2,w22,w56,w176],[w133,w3,w4,w2,w22,w56,w176,w184],[w133,w178,w3,w4,w2,w22,w56,w176],[w133,w3,w4,w2,w22,w56,w176,w173],[w174,w133,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 470 [6605473685773638491,9825498164658615733,16979330270256832091,16764977996056273602,3214492733051939363,13432948694598142620,10284228196806933142,17356657651790772526,14695491595775633563,17950928977176514802,11675302912226031952,11748523294736732895,9406508953453596978,3367262618093562859,5832410028631403038,1085950328972976863,5524830128049557285,5834783805686828204,16973706530243367161,13324792213012553402,18023682795040861058,3508931979131356717,408174874253660970,17990838503627624272,1765990409191436194,2170737914700755617,12442356502046253345,2621903356875153979,1598214613060131342,13527574924389627337,13342809567335463275,13270748661367763634,11509506600692939138,16085737492321116089,5834855256133138929,10764411340909142751,7124502131067403324,1102982527293048006,16972247437472501653,10630865229234437816,1086775265241831091,5833222291751805685,16829598564138846361,13099042970189499969,11220356439031199929,13069253646963256110,17428716135903115679,16091635942521676538,1050398407173903458,43474916623]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w188,w4,w309,w2,w22,w56,w176],[w305,w188,w4,w2,w22,w56,w176],[w305,w4,w2,w22,w56,w176],[w288,w3,w188,w4,w22,w56,w176],[w288,w3,w4,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 281 [4257222483688882913,2369246216068133185,3386955396459602145,3161560023320149531,12817875913346093279,1288622641751401443,16149375202744183568,1418881527182450729,1563306583631519502,9086402433405097237,2171829798459682322,16509670584735645243,16567439806727674544,18091261927441382162,16139658813686682085,13614627753926311152,6033912817032044115,2162261964675152670,12948043215320912817,12948044689553207472,2166249073361006768,15785568722529291792,2369345969500873439,1323525451956691169,795883820206328622,2061591019957301900,17446552499531947164,12716773099142425117,1218709833123601152,6817242769389195794,10530994]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w3,w188,w4,w2,w22,w221,w56,w176],[w3,w188,w4,w2,w221,w56,w176],[w3,w4,w2,w221,w56,w176],[w336,w3,w188,w4,w2,w56,w176],[w178,w3,w188,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 356 [1757212066423107841,3624838049438342928,15842275175504785683,1304833206883389667,3112747178885960466,12732585696918647075,16366964036173279411,72305201900625441,1022374075284128225,18280640710601585121,1013888378206397997,1228980091639165202,12732715257593794066,3691609320194094003,16083434187090180923,4255251836798445968,2160051761138755248,16072770586743910636,7762916493215268273,14280337385796516715,4313158837942819947,3685605529553318619,3509961156266638906,1013328887049937246,1781368376532023264,1014929366252720523,2395405795368972601,12745945472623162142,1157955198504907696,1463406105137713404,1216728548795092481,1420373244268958641,1013892734156942835,3110644886930632995,9766627632657211]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w178,w3,w188,w4,w2,w22,w56],[w3,w188,w4,w2,w22,w56,w184],[w302,w4,w2,w22,w56,w176],[w3,w4,w274,w22,w56,w176],[w3,w4,w2,w275,w56,w176],[w3,w4,w2,w22,w276,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 337 [16406862729943626208,2171850122724564787,16215475457326059537,16334595294257946113,2369228861630266896,3522132535140234977,1157745212947373627,2170575660968259807,1504958893625586144,3102437058303570750,1005341622368334513,16407226914486477113,12818136323703513361,2173896301554567984,16549420990579519971,3125134609741061682,2157419861799842078,12818667574415799247,2173864587154043362,2157237347297702371,15716984486092718487,10439076883680792048,2025665576954637068,2387204941813855132,1577018411238301227,12698744338468838384,12578799013184086502,1288786958389203423,13686965981389315899,12831348759895717558,7740311630842295010,13669183580327865116,17705257495328895458,13296084610280479512,16071974814598566370,2198006358391078641,16335092619290025515,2096450182785]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w301,w178,w3,w4,w2,w22,w56],[w311,w178,w3,w4,w2,w22,w56,w176],[w178,w234,w3,w4,w2,w22,w56,w176],[w178,w3,w4,w2,w22,w189,w56,w176],[w185,w178,w3,w4,w2,w22,w56,w176],[w222,w178,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 435 [3100497387800439595,3311111282343718926,3106922866097924887,16360182420375014158,2175766458664033825,16216953404362073056,2175813805044080177,12948043436945812224,1009556335857840307,8992412289995882748,5129023225339825020,13819215193769859867,8865265290504469367,17686444753021857854,13859119402683361069,2002831334727744527,6150539983510270687,8134265849893290075,4015191112992623473,18229580692470180514,8934152085067253687,13821476920720744238,10893640961133839335,1953215534013772511,4448938290270663391,3313436441667407118,16586190572983524791,15212029215909867955,17820737257023932344,2161306570145091580,5725467877632609791,17929033328173133303,15271017196214277933,12912570173921398072,13489253896252616930,12948887627397529723,2390834764834814160,3712986933882024671,3942541743875742939,17811166815455469326,6133326269669925599,5556869299650540719,12946203416999727,16426367230556697485,157267714462595281,3310744422537961724,16299245241695406872,14610329157471943328,16658247067509637826,2674894671766692825,17645853366403605695,3310852573257015888,8760]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w178,w3,w223,w4,w2,w22,w56,w176],[w126,w178,w3,w4,w2,w22,w56,w176],[w178,w3,w4,w2,w22,w56,w173],[w174,w178,w3,w4,w2,w22,w56],[w178,w3,w4,w2,w22,w254,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 442 [14610343405752658523,17811169671628112578,13979421995579901993,13773449139618523071,3107952397454876197,10173827524891316750,2581637969708393010,2371921621438053694,1019646261414720061,6663126182342966589,13844729944446715944,3310745613560689167,12842871648049767080,14424452504105444128,13518552138203223109,16950858210771626893,11683620708208378382,2526002843061711395,2874179653889811246,18129009366025990879,11172266140674756139,2275024659203111859,9430304065882886641,12175920473683980989,12649188460881211575,1294171223947812732,14727016917672059575,11902435347741405373,3103740330442354975,16338426944384262942,13489305502968651315,3545179409280482227,7434866436483197822,16338982975655582715,13491017352825387200,10629304067937941715,13145891326151225887,1984991278171896049,17419025852001360860,13957252748688891681,207038988262702536,2448641940375786290,10104056538070905375,12877329903134739676,15601065253704876210,4399596736258948787,2791993360309685995,2371195723296022542,2391660590563217906,4480944049101483506,16366278617324523051,2174010131248526001,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w313,w4,w2,w22,w56,w176],[w3,w4,w314,w2,w22,w56,w176],[w3,w315,w4,w2,w22,w56,w176],[w3,w4,w2,w22,w277,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 350 [9596725840076529493,15809564465313843896,3310758299726261867,1046392152665123736,13097002843153217243,6580293084764642950,12347557040781745323,9634018031217352283,12880907203585893816,16081830800275696429,14539248823232219778,13168163256427524549,10284175957924628158,3124419916259375339,6667612694782893148,7727757830594081000,12347557025963269150,13094978657059191473,9634017770245872405,13912112991977191516,13504918814480669129,12784570815973387115,13298770069543422907,10583198201484811195,2198054041931169297,2191947261367153377,7718750631339340264,5646218663828776990,6581371720066342507,15789119313638779051,16623633810032733484,13933056624550829106,3310958327584294341,14249888132566838216,4445930834221974985,7776427840454224670,12915878560332690363,13298770070080292534,131050933179]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w3,w278,w4,w2,w22,w56,w176],[w194,w3,w4,w2,w22,w56,w176],[w3,w4,w162,w22,w56,w176],[w3,w4,w2,w22,w254,w56,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 317 [1923407927068766545,2191878637075689729,11245800620548957152,13526193976580358556,16942174018972890342,3151160449573989249,16222268560292844209,2355917738361545392,12819128976760025611,18066096950178870754,6426056885836007725,13938886985329155100,7763004226288007625,18354718826989337406,13478758596051200912,8500391048658008875,8122100580038145423,656947093820869579,15122965473113911775,1008173761846284535,3883990752590289943,13070254390957134559,854570254569223138,16335090981720173532,14275563918758168567,1809876088825361377,15123053455517987295,3310640239570510072,1048049585371356297,7362820309973357279,4475605082587209259,18099451431356165771,863407689080473079,2278738853507273187,796640202254592921,11066153083132576479,10512279125490212654,13489374566956112283,13343650242694986547,16160665809122]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w174,w3,w4,w2,w22,w254,w56],[w306,w4,w2,w22,w56,w176],[w3,w4,w2,w22,w56,w312,w176],[w316,w3,w4,w2,w22,w56,w176],[w304,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 373 [13489140888599843299,4517360819602963435,13816957341284381675,12891868607343083441,17502054274412793503,16111924808579772461,13971026524144310930,4301833306847689011,6128883620467948345,9995927975941083871,11614213531929158629,18007693628740331666,16759022171651325981,5589503889514455537,9864486664265433817,12333870320036895534,13996725483443959131,2803535908834520098,12442368990205108014,3178461353467846281,13515839235280383132,10583262958983026354,16783524424658660761,2500108222702980784,12347651554658311147,11245800603463801691,1277634443155718556,1048137707558103915,1347116225715211953,16757431412293808427,16221503580004124082,17883216744051445385,14101307629346407353,16730191850991961010,16725864227627988305,13886055790612417200,4036033455159516658,2173864784051842547,2173847211814728163,3111568626873697160]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w3,w4,w280,w2,w22,w56,w176],[w3,w280,w2,w22,w56,w176],[w3,w281,w4,w2,w22,w56,w176],[w3,w281,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 407) (nx := stop_x_7) (decHints stop_P 284 [13093457647786663515,6605473702141995818,3326902674946908958,16081266580426647643,206896342948300545,16734869627660799545,14035963851094483637,12928487300864786617,12745952818539204235,9442674246808416958,1045829201632856776,16094557934897540651,16335655489837055378,12819529533816488113,2173864793312473570,13093471678235849192,6605473702141995802,3351209729586753822,1232878987117299803,13488775394056314012,10068838439436643091,13740731745403726606,134875021518749362,3534826541538811416,3882865837827441375,12819529509854448414,13732283797269807586,16336954651731440869,10583189847082478609,3107062505548935999,9359238586436805406,8189258526]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ (stop_d_8_6 ++ stop_d_8_7)) ++ (stop_d_8_8 ++ (stop_d_8_9 ++ stop_d_8_10)))) ++ (((stop_d_8_11 ++ (stop_d_8_12 ++ stop_d_8_13)) ++ (stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16))) ++ ((stop_d_8_17 ++ (stop_d_8_18 ++ stop_d_8_19)) ++ (stop_d_8_20 ++ (stop_d_8_21 ++ stop_d_8_22))))) ++ ((((stop_d_8_23 ++ (stop_d_8_24 ++ stop_d_8_25)) ++ (stop_d_8_26 ++ (stop_d_8_27 ++ stop_d_8_28))) ++ ((stop_d_8_29 ++ (stop_d_8_30 ++ stop_d_8_31)) ++ (stop_d_8_32 ++ (stop_d_8_33 ++ stop_d_8_34)))) ++ (((stop_d_8_35 ++ (stop_d_8_36 ++ stop_d_8_37)) ++ (stop_d_8_38 ++ (stop_d_8_39 ++ stop_d_8_40))) ++ ((stop_d_8_41 ++ (stop_d_8_42 ++ stop_d_8_43)) ++ (stop_d_8_44 ++ (stop_d_8_45 ++ stop_d_8_46))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 (LevelN_append stop_l_8_6 stop_l_8_7)) (LevelN_append stop_l_8_8 (LevelN_append stop_l_8_9 stop_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_11 (LevelN_append stop_l_8_12 stop_l_8_13)) (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16))) (LevelN_append (LevelN_append stop_l_8_17 (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append stop_l_8_20 (LevelN_append stop_l_8_21 stop_l_8_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_23 (LevelN_append stop_l_8_24 stop_l_8_25)) (LevelN_append stop_l_8_26 (LevelN_append stop_l_8_27 stop_l_8_28))) (LevelN_append (LevelN_append stop_l_8_29 (LevelN_append stop_l_8_30 stop_l_8_31)) (LevelN_append stop_l_8_32 (LevelN_append stop_l_8_33 stop_l_8_34)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_35 (LevelN_append stop_l_8_36 stop_l_8_37)) (LevelN_append stop_l_8_38 (LevelN_append stop_l_8_39 stop_l_8_40))) (LevelN_append (LevelN_append stop_l_8_41 (LevelN_append stop_l_8_42 stop_l_8_43)) (LevelN_append stop_l_8_44 (LevelN_append stop_l_8_45 stop_l_8_46))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 213 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w3,w4,w2,w22,w56,w176],[w4,w1,w2,w22,w56,w176],[w13,w3,w4,w2,w22,w56,w176],[w13,w4,w2,w22,w56,w176],[w283,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 213) (nx := stop_x_8) (decHints stop_P 351 [2182854575583311275,4824680437170019484,13066831359563357109,2186601754518903739,7492106682325806891,16915308398029119147,1675167489567417522,13348414479711667444,16534953825394383844,1437807491392338609,8133403130530320223,13038325025859376378,12388254404170805839,15345073508740647726,12037543940337230580,12820259038110282303,13498612693098676452,13108668291300939445,12929643993268901982,12342975332605668186,12967304423229011214,13046553534562377387,5744328851906149050,11457613757497668611,6265696702223344818,6728179155166999013,6191146245765944943,5425665422719594975,13501641034726505823,8004568205797733717,13645860643081803257,15417155641379435956,6856162394714233675,7714309188521547771,10059931658890949646,13288921471747066780,3102535419774287542,3362871615253326699,12325995573520608139,16769913175501436222,16505335755744958962,13513928898163980209,3823199202972491403,83]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w143,w3,w4,w2,w22,w56,w176],[w143,w3,w4,w2,w22,w176],[w154,w3,w4,w2,w22,w176],[w231,w3,w4,w2,w22,w56,w176],[w332,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 213) (nx := stop_x_8) (decHints stop_P 307 [16768855145737612203,5448312782838298608,16914307337803249739,2210096372330991232,16479773566443449013,6193615378887010034,17794401567993936107,3335811537123884619,645216463580215531,16981926216643557611,2182972553203415211,12329721135150696952,1797750692727439134,11473188507451599860,9100468578772393465,16981925941413693684,13021572004739482878,16912810641564627690,17694491154645705905,18203404496011654329,12333094986516941785,16857225644128709419,12919503090697899595,6824507849473092443,6871625195890378219,17502319362893343414,5813926940113433464,4315778573641939742,6611058555655763253,17429698784676621099,1665753393122107339,13022656099602708879,13524558955304170164,16913316689644039042,16911912338941979476,3335811261704940372,3107009729540600239,3112799546124421918,30]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w16,w3,w4,w22,w56,w176],[w3,w4,w2,w22,w123,w56,w176],[w3,w4,w2,w123,w56,w176],[w136,w3,w4,w2,w22,w56,w176],[w48,w3,w4,w2,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 213) (nx := stop_x_8) (decHints stop_P 360 [14461315473373612828,2067699548217788849,16076855740299899359,13309467854682388593,2254923519501228532,5411906971459365371,17924256062181072779,16072497283727003466,2273028040375992177,13006922987857639611,16118935578994023928,13254444749276968833,13504904104434683007,16625801864704408427,2373976732927916720,16768083975911569247,5673245935343705586,14950528059801371103,10068794287304012594,11245078821965904827,7714309283117751947,1061559848193953467,9709398776882948971,12877676682428931947,1113499679989757622,1120142249679598842,13782697178770934522,18012726534314369267,6884814133152905743,13326410501883033788,1809867134577209871,2073334573952045535,2375855921979747211,10511273737703939979,17777556967852668597,16078123975114979613,7758482930210503057,1061628083312487339,7749459707262934667,14266197162048216971,7748089901030488171,17588754928915655438,2444242835796848885,1007574500597777039,13816813357459027128,3680023709398511851,13107933117395220911,13530488849271301611,4931230826629925678,6900627579533729419,17631362241841377096,729013385445523340,4554171621349969715,12]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w3,w105,w4,w2,w22,w56,w176],[w133,w3,w4,w2,w22,w56,w176],[w3,w188,w4,w2,w22,w56,w176],[w3,w4,w2,w22,w56,w176,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 213) (nx := stop_x_8) (decHints stop_P 429 [4187776288243233000,14221060691789044408,16973703836132029636,13972434247929410894,9557165197900941769,13483361264678439099,11664088970156370875,13945992145516043910,16076319304704658932,9506739065068255361,12469897452300909297,17433069990778453068,17200595875283119373,17202802658409308049,16093765794167201409,9928356964644863393,10285008686313879580,6818976564230809835,13025753018427068251,13060134967587461973,12415313725857356629,14957027336765018319,17508339427362705081,16203736281653311932,17636343391361873088,11290410118124670477,18064027298625928399,2158545694106532637,9795452003853971803,217211252373554928,9198480051541058427,3099235995593805297,13951197647251554574,13490446780631675833,12817081378486661599,9348271863873366810,4605772499197304498,4571680541614488341,1198484377825047247,17488173403825835506,6337667475924986860,3043064833904795451,3726024090106459519,18026549363528643130,8121966988300318595,8453783621673880523,16336793319200980783,16337567089436069362,14481149641098312368,17357762597426941707,17491877460956884922,801133537750035436,14042993910658691251,2177985963542299313,13524558976778448427,12878091456922957490,15581791879870]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w301,w3,w4,w2,w22,w56,w176],[w178,w3,w4,w2,w22,w56,w176],[w126,w3,w4,w2,w22,w56,w176],[w3,w4,w2,w22,w56,w176,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 213) (nx := stop_x_8) (decHints stop_P 402 [3110768171681521195,14030260037540847093,12878538712652362417,3110785761190736322,13527601492940414827,3164671455420689282,5692846982559561771,2441799477599756043,1007855993022776511,1986332880466522361,1301790280666951435,12818136501627052722,13334580918220426032,5484810275202997803,13068353181519101893,11307866781593628898,17777609745754080575,15603879775816088605,15778532947133718195,2666077967684730543,14906861755680029775,18405994454734327519,18429817776127212635,15366278613611326363,4391971663188415486,15754118905433093839,1021168115825570275,6052509416642822623,6052507903246415167,4233910538396838699,18213083777054400299,16734599046297803805,17014024934617954993,945176380270571752,13514048611328724619,16072927816452062187,10041720250474123729,13324760120634882846,9358249726764602606,9434672795817327539,13513928898250666802,13540932901722074859,18354454276261767982,16768069040896931045,4940243164141317041,17488763750538410271,12745955172118571947,7763004301117679802,17951227149660655291,2157993612811316170,13308677582903716653,11280194482701199547,7723316692018531979,16080994979755540155,13270959299089315281,15449778]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w174,w3,w4,w2,w22,w56,w176],[w3,w4,w2,w22,w254,w56,w176],[w325,w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 213) (nx := stop_x_8) (decHints stop_P 286 [16623749033544584811,14463803783946070832,7748086585265535161,8642666862241082347,12819695178938819572,11671675772997267947,3653188677647069823,7763004369837156531,18023302340179594939,13532223910580499404,3120637743998929694,3687088467586784955,5497863484029203893,9995927451770139483,17201757898692222853,17636759537863830356,14931264412261830685,16072936605203635700,9434681171458885841,5773038424079643314,11245071301265538124,13042951319736582600,9852616737781236402,17522201158422306539,16999828478791216413,2158781866742297064,10147137438786644141,13900620962947260190,1046727078886022281,5926556042098437051,16942037898726038363,17636295920695111352,17525619269902831645,3594631091323115805,16336859236414469315,16973701056485846705,46]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 26 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w22,w56,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 26) (nx := stop_x_9) (decHints stop_P 55 [12363784159657374767,17580846229829131932,12388105145785433391,4552748531655030591,4592396179443284920,8004297658911684081,13743785300498286576,5747995767692047611,3957522109]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 9851624403862617838
def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 17) (p2 := 29) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129882__k13

theorem PEqualNP.Outside.V_meta_129882__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9851624403862617838 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9851624403862617838 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129882__k13.upper, PEqualNP.Outside.V_meta_129882__k13.lower⟩
