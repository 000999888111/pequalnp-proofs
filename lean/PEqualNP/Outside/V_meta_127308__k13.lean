import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127308__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 15046755950319947984
def w7 : Nat := 17651002172490708212
def w8 : Nat := 12731870419501494448
def w9 : Nat := 17072280789786094828
def w10 : Nat := 5497853135693827148
def w11 : Nat := 14468034567615334600
def w12 : Nat := 3617008641903833650
def w13 : Nat := 723401728380766730
def w14 : Nat := 5787213827046133840
def w15 : Nat := 16927600444109941482
def w16 : Nat := 3038287259199220266
def w17 : Nat := 12153149036796881064
def w18 : Nat := 6076574518398440532
def w19 : Nat := 868082074056920076
def w20 : Nat := 3472328296227680304
def w21 : Nat := 2459565876494606882
def w22 : Nat := 4919131752989213764
def w23 : Nat := 11574427654092267680
def w24 : Nat := 18085043209519168250
def w25 : Nat := 13889313184910721216
def w26 : Nat := 18229723555195321596
def w27 : Nat := 18374966859414961920
def w28 : Nat := 2497847057451721386
def w29 : Nat := 18226345803934399728
def w30 : Nat := 12288259087233755784
def w31 : Nat := 1084258154755919628
def w32 : Nat := 57421771435671756
def w33 : Nat := 3674993371882992384
def w34 : Nat := 14699973487531969536
def w35 : Nat := 18432388630850633676
def w36 : Nat := 264913582878960
def w37 : Nat := 6872211557990727680
def w38 : Nat := 18374686483949813760
def w39 : Nat := 18446727516610621680
def w40 : Nat := 18419899089289257120
def w41 : Nat := 18446462603027742720
def w42 : Nat := 723671108729634570
def w43 : Nat := 18062513142518968320
def w44 : Nat := 17361376567555522560
def w45 : Nat := 1085086035472220160
def w46 : Nat := 18226291996584102912
def w47 : Nat := 67818908009165040
def w48 : Nat := 6845575888801652480
def w49 : Nat := 11574251045037015040
def w50 : Nat := 12297641735351828480
def w51 : Nat := 17723071912712929280
def w52 : Nat := 280375465148160
def w53 : Nat := 12249977906276641280
def w54 : Nat := 5787390436101386480
def w55 : Nat := 6125175870115086080
def w56 : Nat := 17294086455919964160
def w57 : Nat := 14757245141270676548
def w58 : Nat := 17361464872083148880
def w59 : Nat := 4557361348983324672
def w60 : Nat := 11719107999768421026
def w61 : Nat := 17578393774649966592
def w62 : Nat := 3526372316402430192
def w63 : Nat := 3746713415867891712
def w64 : Nat := 3472540227093983472
def w65 : Nat := 17361429550272098352
def w66 : Nat := 768438411859724970
def w67 : Nat := 1152640029898506240
def w68 : Nat := 11577242446809702570
def w69 : Nat := 17365598692207165440
def w70 : Nat := 723578337436019370
def w71 : Nat := 868294004923223244
def w72 : Nat := 1081144286285725440
def w73 : Nat := 12297818344407081120
def w74 : Nat := 14757382013288497344
def w75 : Nat := 18374950366740541440
def w76 : Nat := 12297652773417781770
def w77 : Nat := 11574438692158220970
def w78 : Nat := 48038393173158570
def w79 : Nat := 12297642465496268970
def w80 : Nat := 17361377598347673840
def w81 : Nat := 187647121205930
def w82 : Nat := 14757170082422194176
def w83 : Nat := 225176545447116
def w84 : Nat := 1080880403494997760
def w85 : Nat := 17339123139398922400
def w86 : Nat := 18422818335611355050
def w87 : Nat := 18422801799987261600
def w88 : Nat := 17339139675023015850
def w89 : Nat := 18446500132451983906
def w90 : Nat := 17361652519204354810
def w91 : Nat := 9847833801217706154
def w92 : Nat := 47851476196393130
def w93 : Nat := 18446687779573189836
def w94 : Nat := 1085102592318504960
def w95 : Nat := 17361570837516300464
def w96 : Nat := 18446462598732840960
def w97 : Nat := 18446656872735879344
def w98 : Nat := 18446537657581323332
def w99 : Nat := 18446727516357980400
def w100 : Nat := 18374967735349211328
def w101 : Nat := 18446650250148948650
def w102 : Nat := 281474724065520
def w103 : Nat := 18374967735601659852
def w104 : Nat := 18446462602775101440
def w105 : Nat := 18446533246397202496
def w106 : Nat := 18446744069414584320
def w107 : Nat := 18446462598985482240
def w108 : Nat := 1085086039514480640
def w109 : Nat := 18446537661876225092
def w110 : Nat := 18446744073456906480
def w111 : Nat := 1085102596360827120
def w112 : Nat := 17361641477096079360
def w113 : Nat := 18446669014608425136
def w114 : Nat := 75058848482372
def w115 : Nat := 1085173235940607044
def w116 : Nat := 264917625139440
def w117 : Nat := 17361447208213299264
def w118 : Nat := 18446537658726630468
def w119 : Nat := 4042322160
def w120 : Nat := 18429010879589711808
def w121 : Nat := 18446550907555369040
def w122 : Nat := 14757324615345540236
def w123 : Nat := 154536359267468
def w124 : Nat := 225179981368524
def w125 : Nat := 18446655768929280160
def w126 : Nat := 1085190896846131280
def w127 : Nat := 14757240722608373824
def w128 : Nat := 88304527626320
def w129 : Nat := 868152717679021132
def w130 : Nat := 18428940235967610752
def w131 : Nat := 14757320200119158920
def w132 : Nat := 70647664406768
def w133 : Nat := 18374742555620291328
def w134 : Nat := 18446742978476179200
def w135 : Nat := 14757324615345539208
def w136 : Nat := 868152717476906052
def w137 : Nat := 281470681743360
def w138 : Nat := 280379743338240
def w139 : Nat := 187651416107690
def w140 : Nat := 14757245137834755140
def w141 : Nat := 17361464868040888400
def w142 : Nat := 868223364534930572
def w143 : Nat := 18446533246649843776
def w144 : Nat := 14757395255531667456
def w145 : Nat := 4557361352217133056
def w146 : Nat := 18446462601966649344
def w147 : Nat := 18446533245588750400
def w148 : Nat := 4629771061636907072
def w149 : Nat := 18446533243432878144
def w150 : Nat := 13816973011819999408
def w151 : Nat := 18432388630849847232
def w152 : Nat := 18446537661876224064
def w153 : Nat := 57421771434885312
def w154 : Nat := 18429010879590498252
def w155 : Nat := 18446533246649844804
def w156 : Nat := 1085190898193551440
def w157 : Nat := 13892690936170856640
def w158 : Nat := 18446533263829712960
def w159 : Nat := 17361570836438364336
def w160 : Nat := 14757395258765525184
def w161 : Nat := 5714873653955412032
def w162 : Nat := 17361658034195005440
def w163 : Nat := 18446656871657943216
def w164 : Nat := 12731870420832071856
def w165 : Nat := 17361447211177623616
def w166 : Nat := 18446537661623582784
def w167 : Nat := 17361447211430265924
def w168 : Nat := 1085367505901322240
def w169 : Nat := 4294901760
def w170 : Nat := 17361641477096141040
def w171 : Nat := 868294008157031628
def w172 : Nat := 5714861512335508548
def w173 : Nat := 18446744069667225600
def w174 : Nat := 18446537661690954820
def w175 : Nat := 75058915853380
def w176 : Nat := 5714873654022784068
def w177 : Nat := 10127624197330734220
def w178 : Nat := 4539697694678990592
def w179 : Nat := 14757240726044295232
def w180 : Nat := 3689292524041469952
def w181 : Nat := 18374966859428331468
def w182 : Nat := 67555025218437360
def w183 : Nat := 1085174339999846480
def w184 : Nat := 18374686483966525440
def w185 : Nat := 18446462599591821312
def w186 : Nat := 18442433580105772960
def w187 : Nat := 18442240478376099840
def w188 : Nat := 71777214293606640
def w189 : Nat := 18446462603011031040
def w190 : Nat := 18446550903260467280
def w191 : Nat := 225178903432396
def w192 : Nat := 18446462600080261120
def w193 : Nat := 13889326430589865164
def w194 : Nat := 225176747560140
def w195 : Nat := 18446550904607887440
def w196 : Nat := 14757240723686309952
def w197 : Nat := 4629771063994892352
def w198 : Nat := 13889242541288620160
def w199 : Nat := 70643622101056
def w200 : Nat := 17361553176610775200
def w201 : Nat := 4557430887737720832
def w202 : Nat := 18446674532832952512
def w203 : Nat := 17578572591318409890
def w204 : Nat := 18446650249896304800
def w205 : Nat := 17361553176863419050
def w206 : Nat := 3472398939849781360
def w207 : Nat := 18229705894087663776
def w208 : Nat := 17361641481340517628
def w209 : Nat := 17361641477904543792
def w210 : Nat := 18374966855992357632
def w211 : Nat := 1152657617521213440
def w212 : Nat := 1148435428713435120
def w213 : Nat := 4503595332403200
def w214 : Nat := 18442428082547632800
def w215 : Nat := 281410551218160
def w216 : Nat := 18442240478376165360
def w217 : Nat := 18379189044211875840
def w218 : Nat := 13892690936171643084
def w219 : Nat := 18446744073456885920
def w220 : Nat := 1085190896846110720
def w221 : Nat := 18446744069616716876
def w222 : Nat := 17578591351937695744
def w223 : Nat := 18442521541036015520
def w224 : Nat := 14757395258765508736
def w225 : Nat := 18374966859163299840
def w226 : Nat := 18442521540784332960
def w227 : Nat := 17361641481122672640
def w228 : Nat := 1085102592570167040
def w229 : Nat := 57496538226377932
def w230 : Nat := 14757320199917043840
def w231 : Nat := 75058848481344
def w232 : Nat := 75059050597452
def w233 : Nat := 18446655769181924010
def w234 : Nat := 14757382013086384320
def w235 : Nat := 18392981532806545216
def w236 : Nat := 13763210471169638144
def w237 : Nat := 13889101254044418048
def w238 : Nat := 13889313181676863488
def w239 : Nat := 18446744072648442048
def w240 : Nat := 3233857728
def w241 : Nat := 13889382721492353024
def w242 : Nat := 18446462599793934336
def w243 : Nat := 16927529800487840426
def w244 : Nat := 6148891511298015296
def w245 : Nat := 18446674533894045888
def w246 : Nat := 18446674529599094784
def w247 : Nat := 18428798948723408640
def w248 : Nat := 18446744069414633664
def w249 : Nat := 18446532138548330496
def w250 : Nat := 13816949832134142634
def w251 : Nat := 4539697697912848320
def w252 : Nat := 6148914690882814016
def w253 : Nat := 281470681792704
def w254 : Nat := 18429010876355854080
def w255 : Nat := 13816973011718941354
def w256 : Nat := 18084954904991541930
def w257 : Nat := 6148909172203540560
def w258 : Nat := 18446727512315658240
def w259 : Nat := 18446744069414646000
def w260 : Nat := 18446479155831767040
def w261 : Nat := 12659524727630441130
def w262 : Nat := 6148914691152302160
def w263 : Nat := 281470681805040
def w264 : Nat := 12659530246579202730
def w265 : Nat := 18446650248717314730
def w266 : Nat := 12297829383904668330
def w267 : Nat := 14757395255531719884
def w268 : Nat := 4557573279849627840
def w269 : Nat := 4557430890971578560
def w270 : Nat := 17216886076613765802
def w271 : Nat := 18374967735588290508
def w272 : Nat := 18374742559042843392
def w273 : Nat := 72001514665722096
def w274 : Nat := 18446518892869189632
def w275 : Nat := 18446687775278288076
def w276 : Nat := 4340410373316342000
def w277 : Nat := 3689517700586864640
def w278 : Nat := 1152657617536942320
def w279 : Nat := 18379189048238469120
def w280 : Nat := 18445242875265067690
def w281 : Nat := 1085350949055099120
def w282 : Nat := 289431336052343876
def w283 : Nat := 1085367509943644400
def w284 : Nat := 868280759244079296
def w285 : Nat := 1085367505901383920
def w286 : Nat := 18446479159874027520
def w287 : Nat := 18374967684062052300
def w288 : Nat := 18442520853825519360
def w289 : Nat := 14757382009852575936
def w290 : Nat := 18429010931129319372
def w291 : Nat := 4539684500539454208
def w292 : Nat := 4629775476863288388
def w293 : Nat := 1148435432724299520
def w294 : Nat := 1085350953097297920
def w295 : Nat := 10127619783182289032
def w296 : Nat := 13889326427356056780
def w297 : Nat := 4919131752921841728
def w298 : Nat := 6144129543616615744
def w299 : Nat := 18432107379211370496
def w300 : Nat := 281251638476736
def w301 : Nat := 13522827173167808426
def w302 : Nat := 17216886076546394794
def w303 : Nat := 6148895926524395584
def w304 : Nat := 18374967735588290496
def w305 : Nat := 18374742559042846464
def w306 : Nat := 13527593556075588266
def w307 : Nat := 18422724877122972330
def w308 : Nat := 18432332555756814528
def w309 : Nat := 57646071807000768
def w310 : Nat := 18446742974197923840
def w311 : Nat := 12321754755499010730
def w312 : Nat := 18374967735589076940
def w313 : Nat := 18374742558841516800
def w314 : Nat := 4539697694477660928
def w315 : Nat := 13889313185112837324
def w316 : Nat := 4629771061704279108
def w317 : Nat := 18084954905075755690
def w318 : Nat := 868294004721110220
def w319 : Nat := 88305875046480
def w320 : Nat := 4630896978723618880
def w321 : Nat := 868152718756957260
def w322 : Nat := 75059993789508
def w323 : Nat := 5497853134615891020
def w324 : Nat := 12731870420579430576
def w325 : Nat := 10127624198408670348
def w326 : Nat := 17650807902529930308
def w327 : Nat := 17361376563513262080
def w328 : Nat := 1085086035219578880
def w329 : Nat := 17361376567808163840
def w330 : Nat := 17361641481391042800
def w331 : Nat := 4669178159680995532
def w332 : Nat := 5836472698242334720
def w333 : Nat := 3435973836
def w334 : Nat := 18446744073692839680
def w335 : Nat := 71777214277877760
def w336 : Nat := 18442521884633399280
def w337 : Nat := 14757395256609620032
def w338 : Nat := 4629771063994928332
def w339 : Nat := 17578661995559780352
def w340 : Nat := 15914683491453522000
def w341 : Nat := 14757170078986272768
def w342 : Nat := 3472328299461538032
def w343 : Nat := 18442521880339415040
def w344 : Nat := 18378908608601456640
def w345 : Nat := 18374966855136706560
def w346 : Nat := 17365863666171248640
def w347 : Nat := 18442520853841248000
def w348 : Nat := 868082077290777804
def w349 : Nat := 14757395255733783564
def w350 : Nat := 18397292786619535440
def w351 : Nat := 57646071807790284
def w352 : Nat := 72057589742960640
def w353 : Nat := 5836471947981967440
def w354 : Nat := 18442521884381737200
def w355 : Nat := 67555029245030640
def w356 : Nat := 17361641477111808240
def w357 : Nat := 17294086455935693040
def w358 : Nat := 5787213829993615440
def w359 : Nat := 18446654665375329966
def w360 : Nat := 868082073854803968
def w361 : Nat := 18229723554993205488
def w362 : Nat := 17365775344212091050
def w363 : Nat := 1080968364425240320
def w364 : Nat := 4278255360
def w365 : Nat := 13889317600137102532
def w366 : Nat := 17361646996129054720
def w367 : Nat := 18374873400926579200
def w368 : Nat := 71776849222369450
def w369 : Nat := 18446650245854003200
def w370 : Nat := 4294945450
def w371 : Nat := 18442505391958978800
def w372 : Nat := 18442516387075259120
def w373 : Nat := 67642986148679920
def w374 : Nat := 71870672766238720
def w375 : Nat := 17361641481390063600
def w376 : Nat := 18446462598749552640
def w377 : Nat := 17365863670213570800
def w378 : Nat := 75062284438732
def w379 : Nat := 18446738554423931120
def w380 : Nat := 88308569927920
def w381 : Nat := 14757395255531684932
def w382 : Nat := 17361641481391045370
def w383 : Nat := 17361641477096099920
def w384 : Nat := 211930866303168
def w385 : Nat := 18446744073709486080
def w386 : Nat := 4557642818603974656
def w387 : Nat := 14757183328101338124
def w388 : Nat := 18429010879577128704
def w389 : Nat := 4539697697900265216
def w390 : Nat := 211934100111552
def w391 : Nat := 13889313184910671872
def w392 : Nat := 4557430888798814208
def w393 : Nat := 14757395258967588864
def w394 : Nat := 13889313185971814592
def w395 : Nat := 13889313181676912832
def w396 : Nat := 13889382724726210752
def w397 : Nat := 13889101254044467392
def w398 : Nat := 17361658038237327600
def w399 : Nat := 17361376567555584240
def w400 : Nat := 12587190073825341102
def w401 : Nat := 18446744069616700428
def w402 : Nat := 17578675241238921216
def w403 : Nat := 18157293974023023274
def w404 : Nat := 868350298857406464
def w405 : Nat := 18446475844614097932
def w406 : Nat := 17578661999652569088
def w407 : Nat := 868082078149708812
def w408 : Nat := 868350299059522572
def w409 : Nat := 16204128072107073696
def w410 : Nat := 18229710305271742464
def w411 : Nat := 14974203843129114624
def w412 : Nat := 3472540230327791856
def w413 : Nat := 13889101254852931824
def w414 : Nat := 17361654722775220224
def w415 : Nat := 17361429546229825536
def w416 : Nat := 1085314523184758784
def w417 : Nat := 211934908575984
def w418 : Nat := 17361654722775272652
def w419 : Nat := 18446518896911462448
def w420 : Nat := 225180587719932
def w421 : Nat := 1085314523184811212
def w422 : Nat := 6076574518331068496
def w423 : Nat := 12587190073757969066
def w424 : Nat := 17216886075468458666
def w425 : Nat := 18446687779573137408
def w426 : Nat := 14757170082422246604
def w427 : Nat := 225176545394688
def w428 : Nat := 13527593557153524394
def w429 : Nat := 13889366164393488624
def w430 : Nat := 18229670572276580352
def w431 : Nat := 868294004721057792
def w432 : Nat := 14757382009852526592
def w433 : Nat := 3689345506758095088
def w434 : Nat := 14757448238248292592
def w435 : Nat := 14757183324665413632
def w436 : Nat := 14974412462828224512
def w437 : Nat := 13889326427356004352
def w438 : Nat := 264916816687344
def w439 : Nat := 17361376567757688012
def w440 : Nat := 18446727513174650928
def w441 : Nat := 264917018803452
def w442 : Nat := 1085086038706080972
def w443 : Nat := 18379172491392184320
def w444 : Nat := 18446726485550100480
def w445 : Nat := 17294086456188334080
def w446 : Nat := 6147507294877799760
def w447 : Nat := 18442256971050520320
def w448 : Nat := 1080880407537319920
def w449 : Nat := 281406257299440
def w450 : Nat := 18442521880591077120
def w451 : Nat := 18446744073708503040
def w452 : Nat := 18442521884633333760
def w453 : Nat := 18442521880339480560
def w454 : Nat := 67835465092300800
def w455 : Nat := 18446463629540720880
def w456 : Nat := 18379189048491048960
def w457 : Nat := 67555029497610480
def w458 : Nat := 67835465108029680
def w459 : Nat := 12658122850304700330
def w460 : Nat := 18446479091658919680
def w461 : Nat := 1080880407538241280
def w462 : Nat := 18446744073456844800
def w463 : Nat := 14467963923993233544
def w464 : Nat := 289431334974407748
def w465 : Nat := 17578450064693526528
def w466 : Nat := 13889101254246583500
def w467 : Nat := 17361656943020670720
def w468 : Nat := 18446463693949501440
def w469 : Nat := 18442520853589524480
def w470 : Nat := 1085367506153045760
def w471 : Nat := 17361376567807246080
def w472 : Nat := 17365599787422842880
def w473 : Nat := 17361658038237265920
def w474 : Nat := 1085086039514542320
def w475 : Nat := 18446727512568299520
def w476 : Nat := 18446727516593909760
def w477 : Nat := 18374950366757253360
def w478 : Nat := 13249115114700
def w479 : Nat := 211934302227660
def w480 : Nat := 18446743042900688640
def w481 : Nat := 71776183485726720
def w482 : Nat := 18446479160109960960
def w483 : Nat := 72041097068605680
def w484 : Nat := 18446727512315719920
def w485 : Nat := 18379188984066604800
def w486 : Nat := 10127619782104352904
def w487 : Nat := 4557417642058579968
def w488 : Nat := 17294102948594384640
def w489 : Nat := 13889326430791978188
def w490 : Nat := 868068831611636940
def w491 : Nat := 18379188980040007680
def w492 : Nat := 17361658038221602560
def w493 : Nat := 1085086039498817280
def w494 : Nat := 1152641125099438080
def w495 : Nat := 17294086451893370880
def w496 : Nat := 18442521884617670400
def w497 : Nat := 67555025202708480
def w498 : Nat := 1080880407521591040
def w499 : Nat := 18084954903644121770
def w500 : Nat := 1081144290312257280
def w501 : Nat := 18446727516610560000
def w502 : Nat := 264913582817280
def w503 : Nat := 12659524728977861290
def w504 : Nat := 18442505391943188480
def w505 : Nat := 67818907993374720
def w506 : Nat := 17361640446303928320
def w507 : Nat := 1085102532188962560
def w508 : Nat := 17361657969770561280
def w509 : Nat := 17361377594305413120
def w510 : Nat := 9838263506045799564
def w511 : Nat := 14699973487330639872
def w512 : Nat := 3674993372084322048
def w513 : Nat := 14757170082220081152
def w514 : Nat := 18446687779573186752
def w515 : Nat := 225176545444032
def w516 : Nat := 3689292520807661568
def w517 : Nat := 18446742978492890880
def w518 : Nat := 71776119077928960
def w519 : Nat := 72057589758750960
def w520 : Nat := 18446742978240245760
def w521 : Nat := 18446463697991762160
def w522 : Nat := 18446650250064734890
def w523 : Nat := 18446742978491907840
def w524 : Nat := 280375716806400
def w525 : Nat := 225179779255500
def w526 : Nat := 18374686483965604080
def w527 : Nat := 18446742974450568960
def w528 : Nat := 280379507408880
def w529 : Nat := 18379189048490131200
def w530 : Nat := 10127624197263362184
def w531 : Nat := 17294086456171626240
def w532 : Nat := 18446479160126668800
def w533 : Nat := 18378925165699399680
def w534 : Nat := 17361640450598895360
def w535 : Nat := 1085366475109236480
def w536 : Nat := 1085102596613406720
def w537 : Nat := 17339035178468679840
def w538 : Nat := 18442505387664998400
def w539 : Nat := 22606302669721680
def w540 : Nat := 18378925161421209600
def w541 : Nat := 17293822573145026800
def w542 : Nat := 1085103623110656000
def w543 : Nat := 17361641541520588800
def w544 : Nat := 1034834473200
def w545 : Nat := 17361657969770496000
def w546 : Nat := 1085366475109171200
def w547 : Nat := 263886832988400
def w548 : Nat := 17365863601746739200
def w549 : Nat := 1152656586729062400
def w550 : Nat := 67553998452879600
def w551 : Nat := 18442240478124441600
def w552 : Nat := 264913598607600
def w553 : Nat := 67818907993436400
def w554 : Nat := 14757320198973851784
def w555 : Nat := 17361553175263355040
def w556 : Nat := 17361429547038289968
def w557 : Nat := 14757183324867529740
def w558 : Nat := 868082074056969420
def w559 : Nat := 13889313184910724300
def w560 : Nat := 9838263507123734664
def w561 : Nat := 11574427655439687840
def w562 : Nat := 4919131751843906628
def w563 : Nat := 3472328299461488688
def w564 : Nat := 13889313185112834240
def w565 : Nat := 5787213825698713680
def w566 : Nat := 868082077290728460
def w567 : Nat := 13889326430589862080
def w568 : Nat := 868294004923173900
def w569 : Nat := 18397485201154441040
def w570 : Nat := 12610271374108307200
def w571 : Nat := 18446744070762025040
def w572 : Nat := 12659530243715891200
def w573 : Nat := 1085097073538173450
def w574 : Nat := 868068828377776128
def w575 : Nat := 18446475848706886668
def w576 : Nat := 18229710309516177648
def w577 : Nat := 3689573990428311552
def w578 : Nat := 17361654726817545468
def w579 : Nat := 17361640450346250240
def w580 : Nat := 1085102528146640640
def w581 : Nat := 17361657973812822000
def w582 : Nat := 17365863605790044400
def w583 : Nat := 17294087486712115440
def w584 : Nat := 18374967950353367040
def w585 : Nat := 71776123356119040
def w586 : Nat := 17361641481138339840
def w587 : Nat := 1085102592571146240

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w3,w4,w6],[w3,w4,w7],[w3,w8,w4],[w3,w9,w2],[w10,w3,w2],[w3,w11,w2],[w12,w3,w2],[w13,w14,w4],[w4,w15,w2],[w16,w4,w2],[w17,w4,w2],[w18,w4,w2],[w19,w20,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w21,w3,w4,w2],[w22,w3,w4,w2],[w23,w3,w4,w2],[w3,w4,w2,w24],[w13,w3,w4,w2],[w14,w3,w4,w2],[w3,w25,w4,w2],[w3,w4,w2,w26],[w19,w3,w4,w2],[w20,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 18 [12734510242861429248,28423090]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 12 [204618808509216]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 550010496986777506
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(52428,5,[0,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,32,128,256,512,1024]
def s1_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [45024]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 7378697629483820646
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 5 15 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 1880844493789993498
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (51,3,[0,2],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(51,3,[0,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16]
def s3_QM : List Nat := [1,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 2893606913523066920
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (170,3,[1,2],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(170,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32]
def s4_QM : List Nat := [1,2,4,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [480]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 200413241481364168
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(43690,4,[1,2,3],false),(3855,4,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,64,128,512]
def s5_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 4095 4 12 4096 68736258049 281474976710655 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[1,0,2,3,4,5,6]]
def s5_d_3 : List (List Nat) := [[w28,w4,w2,w27],[w3,w4,w29,w27],[w30,w4,w2,w27],[w31,w3,w4,w27],[w32,w33,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 5 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w3,w34,w4,w2,w27],[w3,w4,w2,w27,w35],[w32,w3,w4,w2,w27],[w33,w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 10 [439430152993]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 4 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 4) (nx := s5_x_4) (decHints s5_P 14 [379184040090011105,30]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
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
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 166072770328658510
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (255,3,[1,0,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(255,3,[1,0,2],false),(3855,3,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,64,512]
def s7_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,1,3]]
def s7_d_3 : List (List Nat) := [[w13,w3,w4,w27],[w32,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 4 [12816]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 776882790012029640
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(52428,3,[0,2,3],false),(43690,3,[1,3,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,3]]
def s8_d_3 : List (List Nat) := [[w13,w4,w2,w27],[w32,w3,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 12442509728149187756
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128]
def s9_QM : List Nat := [1,2,16,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 200976200024851146
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (255,3,[1,0,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(43690,3,[3,2,1],true),(255,3,[1,0,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,64,128,512]
def s10_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1,3]]
def s10_d_3 : List (List Nat) := [[w13,w4,w2,w27],[w32,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 4 [12816]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 166316801780539456
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3435973836,6,[2,0,3,4],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (4278255360,6,[0,2,1,4],false) := mkSlice (w := 8) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (16711935,5,[1,4,0,2],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (4042322160,5,[1,3,0,4],false) := mkSlice (w := 4) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (2290649224,5,[2,3,4],false) := mkSlice (w := 3) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (1145324612,3,[2,4,3],false) := mkSlice (w := 2) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (61680,3,[3,1,0],false) := mkSlice (w := 4) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (16711680,3,[1,0,2],false) := mkSlice (w := 16) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (570434048,3,[2,4],false) := mkSlice (w := 9) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(3435973836,6,[2,0,3,4],false),(4278255360,6,[0,2,1,4],false),(4294901760,5,[0,1,2,3],false),(16711935,5,[1,4,0,2],false),(4042322160,5,[1,3,0,4],false),(2290649224,5,[2,3,4],false),(1145324612,3,[2,4,3],false),(252641280,3,[0,1,3],false),(61680,3,[3,1,0],false),(16711680,3,[1,0,2],false),(570434048,3,[2,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_10
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(9,[]),(0,[(0,0,2)]),(1,[]),(5,[(0,0,2)]),(5,[(1,0,2)]),(5,[(2,0,2)]),(1,[(2,1,3)]),(5,[(3,0,2)]),(0,[(2,2,3)]),(10,[]),(7,[]),(5,[(3,0,1)]),(3,[]),(2,[]),(0,[(0,2,3)]),(4,[]),(2,[(2,0,2)]),(3,[(2,1,3)]),(6,[]),(1,[(1,1,3),(0,0,4)]),(1,[(1,1,3)]),(5,[(1,0,2),(0,1,3)]),(1,[(3,1,3)]),(8,[]),(1,[(0,1,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[6,13,14,15,17,18,19,22,25],[0,1,2,3,4,5,7,8,9,10,11,12,16,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [64,8192,16384,32768,131072,262144,524288,4194304,33554432]
def s11_QM : List Nat := [1,2,4,8,16,32,128,256,512,1024,2048,4096,65536,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 26 26 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[10,11,24,13,14,16,0,1,19,4,3,8,27,6,29,18],[31,32,23,34,26,33,25,12,5,28,17,30,20,21,36,37],[38,39,42,7,15,35,40,41,43,51,52,66,69,71,72,9],[22,44,45,46,47,48,49,50,53,54,55,2,56,57,58,59],[60,61,62,63,64,65,67,68,70,73,74,75,76]]
def s11_d_5 : List (List Nat) := [[w36,w37,w3,w4,w27],[w23,w3,w4,w38,w27,w39],[w3,w4,w2,w27,w40,w41],[w42,w3,w4,w2,w27,w41],[w3,w4,w2,w43,w27,w41],[w28,w4,w44,w2,w27,w41],[w45,w28,w4,w2,w27,w41],[w3,w4,w2,w46,w27,w41],[w47,w45,w3,w4,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [737]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 9 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w10,w23,w3,w2,w27,w41],[w10,w3,w2,w27,w41],[w48,w23,w3,w4,w2,w27,w41],[w49,w3,w4,w2,w27,w41],[w37,w3,w4,w2,w27,w41],[w23,w50,w4,w2,w27,w41],[w23,w3,w4,w27,w41,w39],[w36,w23,w3,w4,w27,w41],[w23,w3,w4,w2,w38,w27,w41],[w3,w4,w2,w51,w27,w41],[w36,w13,w3,w4,w27,w41],[w52,w13,w3,w4,w2,w27,w41],[w53,w3,w4,w44,w2,w27,w41],[w45,w53,w3,w4,w2,w27,w41],[w54,w3,w4,w2,w27,w41],[w55,w50,w3,w4,w2,w27,w41],[w50,w3,w4,w56,w2,w27,w41],[w3,w57,w2,w27,w41],[w3,w4,w58,w2,w27,w41],[w59,w3,w4,w2,w27,w41],[w60,w4,w2,w27,w41],[w3,w4,w2,w61,w27,w41],[w28,w4,w2,w27,w41],[w62,w3,w4,w2,w27,w41],[w63,w3,w4,w2,w27,w41],[w3,w34,w4,w44,w2,w27,w41],[w45,w3,w34,w4,w2,w27,w41],[w64,w3,w4,w2,w27,w41],[w3,w4,w65,w2,w27,w41],[w66,w3,w4,w2,w27,w41],[w67,w3,w4,w2,w27,w41],[w68,w3,w4,w2,w27,w41],[w3,w4,w2,w69,w27,w41],[w70,w3,w4,w44,w2,w27,w41],[w70,w3,w4,w2,w27,w41],[w71,w3,w4,w44,w2,w27,w41],[w72,w3,w4,w44,w2,w27,w41],[w73,w3,w4,w2,w27,w41],[w73,w4,w2,w27,w41],[w3,w74,w2,w27,w41],[w3,w4,w2,w38,w27,w39],[w3,w4,w2,w75,w41],[w76,w3,w4,w2,w27,w41],[w3,w4,w44,w2,w27,w41],[w77,w3,w4,w2,w27,w41],[w45,w3,w4,w2,w38,w27],[w52,w45,w3,w4,w2,w27],[w78,w3,w4,w2,w27,w41],[w47,w3,w4,w2,w27,w41],[w79,w3,w4,w2,w27,w41],[w3,w4,w80,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 9) (nx := s11_x_5) (decHints s11_P 554 [16212991724954223078,9280562042732871171,3679687315292710478,16212994040841417442,16216970856375396480,4472604523480878726,12754213857302535131,2184264511257595409,12756939705555727329,16797883113425351454,1018060004546076201,153968990366666273,3323657492946963216,17284835212833853832,1013566162831236672,207831890784031488,9080068365636133454,13219667443996042985,76807682306088566,3692428190782055006,149516131205055929,16153879563576478512,6778163859046796818,1045362941442992608,2585961284676616707,2383123296044507918,8102582045374972128,16788030748647892775,1218520615393365652,12758716915995805841,16725879734199996036,3351210774973910610,8206999186715738341,18303161454362395080,16685311908113671184,5900874611408395524,16734890115712803614,1014692475308088866,16213108389874377472,135739213753692161,16324174430171607312,3352847115843943952,614706238349959270,1288889476342350114,5658969615810826302,1459168371210584354,3333758542305165440,65089761]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 51 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[w23,w3,w4,w2,w27,w41],[w13,w3,w4,w2,w27,w41],[w53,w3,w4,w2,w27,w41],[w50,w3,w4,w2,w27,w41],[w81,w3,w4,w2,w27,w41],[w3,w25,w4,w2,w27,w41],[w19,w3,w4,w2,w27,w41],[w3,w34,w4,w2,w27,w41],[w3,w82,w4,w2,w27,w41],[w83,w3,w4,w2,w27,w41],[w3,w4,w56,w2,w27,w41],[w84,w3,w4,w2,w27,w41],[w3,w4,w44,w2,w27,w41],[w3,w4,w2,w27,w41,w39],[w36,w3,w4,w2,w27,w41],[w45,w3,w4,w2,w27,w41],[w3,w4,w2,w38,w27,w41],[w52,w3,w4,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 51) (nx := s11_x_6) (decHints s11_P 705 [3534870194452062437,870342702799958496,72337306818074598,5769545544400310608,4676202122354990693,503947845266227429,232744947824182757,5755656399731163952,6981707398793098689,16155181681054298718,16025107533771717825,5180903206445777020,64296202745564608,8415792154948622,16161413969496530503,1288144804950050768,5971928137542852638,647966189108453406,779138570548827878,16160006990524123902,14375138170668715216,1010232374575761279,5622434201449521373,7485243225174573794,16167432144293989118,3316145984361205297,6125792721301934204,3596688287775465009,16227289903796204590,3607155565416558129,1023511403548297998,536524299098260239,16286112635095617104,17586443548887682610,1340869121312659792,10529865655079469601,12904011542136863212,1031642135057723883,7733223384219472100,5192419778600137189,14035220119516236047,7233595331450168434,4840877930177250277,1020978229154827023,15294260492552683764,16334806752116346433,5155650091400473361,1289288197063450910,796665324671083026,5769358173036147982,2164856297614113598,5913543759147483621,16510497549442612254,626528267617358407,3072549926085911298,16357180377302958148,4485320475049870339,3360498054956130986,16487927833315640291,3328475745483632640,5548967102196486880,3333194918471525136,178447421]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_7 : 18 = s11_d_7.length := rfl
def s11_d_8 : List (List Nat) := [[w3,w4,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 18) (nx := s11_x_7) (decHints s11_P 38 [4281356124192092646,13161395418671308998,14323070564531874920,46651657419]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 9 := lowSearch s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 549447538443290528
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(52428,5,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,128,256,512,1024]
def s12_QM : List Nat := [1,2,4,8,16,64,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [53216]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 781386458359925464
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(13107,5,[0,3,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,64,128,512,2048]
def s13_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [45024]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 3182967604875373612
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (170,3,[1,2],false) := mkSlice (w := 1) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(170,3,[1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32]
def s14_QM : List Nat := [1,2,16,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 3 5 32 1057 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [480]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 3382254929269763824
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (34952,3,[2,3],false) := mkSlice (w := 3) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(21845,4,[1,2,3],false),(65280,3,[0,1,2],false),(34952,3,[2,3],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(0,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,128,512,1024,2048,8192]
def s15_QM : List Nat := [1,2,4,8,256,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,3,0,4,5,2,6]]
def s15_d_4 : List (List Nat) := [[w3,w34,w2,w27],[w3,w4,w56,w2,w27],[w84,w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 5 [917776]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 13 [6143437880118094048,6]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 12172289627275438316
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 265695473085444256
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,24,26),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1431655765,6,[3,1,2,4],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3435973836,6,[2,0,4,3],false) := mkSlice (w := 2) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (858993459,6,[0,3,4,2],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (4294901760,4,[3,2,1,0],true) := mkSlice (w := 16) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (1426085120,4,[2,1,4],false) := mkSlice (w := 8) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (2852170240,4,[2,1,4],false) := mkSlice (w := 9) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(1431655765,6,[3,1,2,4],false),(3435973836,6,[2,0,4,3],false),(858993459,6,[0,3,4,2],false),(4294901760,4,[3,2,1,0],true),(1426085120,4,[2,1,4],false),(2852170240,4,[2,1,4],false),(13369548,3,[0,4,2],false),(3233857728,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(5,[]),(7,[]),(1,[(1,1,3)]),(2,[(1,0,1)]),(2,[(0,1,3)]),(3,[]),(2,[(2,1,3)]),(0,[(0,2,3)]),(1,[(0,0,2)]),(2,[(0,2,3)]),(0,[(1,2,3)]),(2,[(1,2,3)]),(0,[(2,2,3)]),(1,[(2,0,2)]),(2,[(3,2,3)]),(0,[(3,2,3)]),(2,[(2,2,3)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(1,[(2,0,1)]),(2,[(3,0,3)]),(1,[(2,0,2),(2,0,1)]),(1,[(1,1,3),(0,0,4)]),(2,[(1,0,1),(0,3,4)]),(0,[]),(4,[]),(6,[]),(2,[(0,1,2),(1,0,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[5,7,12,13,14,15,16,17,18,19,21,23,24,25],[0,1,2,3,4,6,8,9,10,11,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [32,128,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,16777216,33554432]
def s17_QM : List Nat := [1,2,4,8,16,64,256,512,1024,2048,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 30 30 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[2,3,28,7,27,10,5,30,33,36,31,37,14,22,32,34],[35,24,25,6,11,15,18,26,0,29,21,4,38,8,39,9],[13,40,16,17,42,43,19,1,23,12,41,44,45,20]]
def s17_d_3 : List (List Nat) := [[w45,w4,w85,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 1 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w4,w85,w44,w27,w41],[w45,w4,w85,w27,w41],[w4,w85,w2,w38,w41],[w4,w2,w38,w86,w39],[w4,w2,w27,w87,w41],[w4,w88,w2,w27,w41],[w45,w4,w2,w38,w86],[w47,w45,w3,w4,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 2 [231]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 8 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w14,w4,w44,w2,w27,w41],[w36,w14,w4,w2,w27,w41],[w4,w85,w2,w27,w41],[w4,w44,w2,w27,w86,w41],[w4,w2,w27,w86,w41,w39],[w36,w4,w2,w27,w86,w41],[w45,w4,w2,w27,w86,w41],[w4,w2,w38,w86,w41],[w67,w3,w4,w2,w27,w41],[w3,w4,w2,w69,w27,w41],[w3,w4,w2,w38,w27,w39],[w3,w4,w2,w75,w41],[w45,w3,w4,w2,w38,w27],[w52,w45,w3,w4,w2,w27],[w47,w3,w4,w2,w27,w41],[w3,w4,w80,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 8) (nx := s17_x_4) (decHints s17_P 85 [8893337592358703793,2322633917682135163,2747303544970815094,3364192133931705776,582672309566406715,291489548231303697,6666242957409]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 16 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w14,w4,w2,w27,w41],[w4,w2,w27,w86,w41],[w3,w4,w56,w2,w27,w41],[w84,w3,w4,w2,w27,w41],[w3,w4,w44,w2,w27,w41],[w3,w4,w2,w27,w41,w39],[w36,w3,w4,w2,w27,w41],[w45,w3,w4,w2,w27,w41],[w3,w4,w2,w38,w27,w41],[w52,w3,w4,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 16) (nx := s17_x_5) (decHints s17_P 278 [5632629824456603104,16148244831770174128,877749891934314689,16183039538896286432,5828236269065207985,2315566003032039051,16446585229425783566,14065341837842965184,4908381259741143315,5830387890508996172,16221968277360188315,1225347350399947568,1216839499523502428,1022334784842643137,167493537664536091,14396514552912744736,16771651376770857655,5845674383566302128,3594359705228069137,2612284477237669020,1211787965593964220,135686335739227138,1235712896464380942,203455890827829789,18307793123]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 10 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w3,w4,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 10) (nx := s17_x_6) (decHints s17_P 30 [13037000405785373876,12820848453884887533,126304591326217149,60]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 48096529850490762
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (858993459,6,[0,2,4,3],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(858993459,6,[0,2,4,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,7,8,9,10,11,12,14,15,17,19,21,23],[0,2,4,5,6,13,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,128,256,512,1024,2048,4096,16384,32768,131072,524288,2097152,8388608]
def s18_QM : List Nat := [1,4,16,32,64,8192,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_6 : List (List Nat) := [[w3,w4,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [147424]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 3053318021241082
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (2863311530,4,[4,3,2,1],true) := mkSlice (w := 1) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (65280,3,[1,2,0],false) := mkSlice (w := 8) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (13107,3,[2,0,3],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(858993459,5,[0,2,3,4],false),(2863311530,4,[4,3,2,1],true),(13369548,3,[0,2,4],false),(65280,3,[1,2,0],false),(13107,3,[2,0,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(3,[]),(4,[]),(0,[(2,1,3)]),(2,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,11,12,14,15,17,19],[0,2,8,9,10,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,2048,4096,16384,32768,131072,524288]
def s19_QM : List Nat := [1,4,256,512,1024,8192,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 7 7 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[6,3,1,0,8,9,5,7,10,11,12,2,4,13,14,15],[16]]
def s19_d_4 : List (List Nat) := [[w3,w2,w27,w41,w89],[w13,w21,w2,w27,w41],[w13,w53,w4,w2,w41],[w3,w4,w90,w27,w41],[w3,w4,w58,w27,w41],[w91,w3,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 6 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w21,w3,w2,w27,w41],[w23,w3,w4,w2,w27,w41],[w13,w3,w4,w2,w27,w41],[w53,w3,w4,w2,w41],[w92,w3,w4,w2,w41],[w81,w3,w4,w2,w27,w41],[w33,w3,w2,w27,w41],[w3,w2,w27,w41,w93],[w3,w4,w2,w27,w41,w39],[w36,w3,w4,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 6) (nx := s19_x_4) (decHints s19_P 53 [16145778645213315104,1216553541226008097,1225278208783942414,252947832307968]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 10 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w3,w4,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 10) (nx := s19_x_5) (decHints s19_P 36 [653444317955165750,1023358570741312033,50670760689936]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 623758066183571624
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,128,2048]
def s20_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 4095 4 12 4096 68736258049 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w3,w4,w2,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def stop_T : Nat := 3588311776014464
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,6,22),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[1,3,2,4,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,3,2,4,5],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,7,[2,0,1,5,4],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,7,[1,0,3,2,4],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4919131752989213764,6,[4,3,2,5],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (12297641735351828480,6,[1,2,3,5],false) := mkSlice (w := 17) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148820867675914240,6,[1,2,3,5],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (57421771435671756,6,[0,4,5,2],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14699973487531969536,6,[2,0,5,4],false) := mkSlice (w := 10) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (5787213827046133840,5,[3,4,1,5],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6148914689804861440,5,[1,3,2,4],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (93823560602965,5,[3,5,1,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14757395255531667456,4,[4,2,3,0],true) := mkSlice (w := 34) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1229782938247303441,4,[3,2,5,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4899991162510656512,5,[2,4,5],false) := mkSlice (w := 10) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (23925373025976320,4,[1,2,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4919056694140731392,4,[2,3,5],false) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (2449995581255328256,3,[2,5,4],false) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (876173328588,3,[0,5,2],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (93458488382720,3,[5,2,1],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (54044020174749888,3,[0,4,5],false) := mkSlice (w := 6) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (61680,3,[0,3,1],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (264913582817280,3,[0,3,1],false) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1347440720,3,[4,3,1],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (361700864106168320,3,[1,3,4],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (5764695485306654720,3,[5,1,4],true) := mkSlice (w := 12) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (93823560581120,3,[3,1,2],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (723401728212336640,3,[1,3,4],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (38280596841562112,3,[2,5],false) := mkSlice (w := 19) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[1,3,2,4,5],false),(14757395258967641292,8,[0,3,2,4,5],false),(18374966859414961920,7,[2,0,1,5,4],false),(18446744069414584320,7,[1,0,3,2,4],false),(4919131752989213764,6,[4,3,2,5],false),(12297641735351828480,6,[1,2,3,5],false),(6148820867675914240,6,[1,2,3,5],false),(57421771435671756,6,[0,4,5,2],false),(14699973487531969536,6,[2,0,5,4],false),(5787213827046133840,5,[3,4,1,5],false),(6148914689804861440,5,[1,3,2,4],false),(93823560602965,5,[3,5,1,2],false),(14757395255531667456,4,[4,2,3,0],true),(1229782938247303441,4,[3,2,5,4],false),(4899991162510656512,5,[2,4,5],false),(23925373025976320,4,[1,2,5],false),(4919056694140731392,4,[2,3,5],false),(2449995581255328256,3,[2,5,4],false),(876173328588,3,[0,5,2],false),(93458488382720,3,[5,2,1],false),(54044020174749888,3,[0,4,5],false),(61680,3,[0,3,1],false),(264913582817280,3,[0,3,1],false),(1347440720,3,[4,3,1],false),(361700864106168320,3,[1,3,4],false),(5764695485306654720,3,[5,1,4],true),(93823560581120,3,[3,1,2],false),(723401728212336640,3,[1,3,4],false),(38280596841562112,3,[2,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,4)]),(0,[(2,0,4)]),(0,[(0,1,2)]),(1,[(1,2,4)]),(0,[(0,1,4)]),(0,[(2,1,4)]),(0,[(0,0,3)]),(1,[(1,0,3)]),(1,[(0,2,3)]),(7,[(0,1,3)]),(1,[(3,2,3)]),(0,[(0,2,4)]),(1,[(0,2,4)]),(0,[(3,2,4)]),(0,[(1,2,4)]),(7,[]),(1,[(2,2,4)]),(0,[(2,2,4)]),(5,[(2,1,3)]),(1,[(3,2,4)]),(1,[(0,3,4)]),(1,[(2,3,4)]),(15,[]),(0,[(2,1,2)]),(1,[(2,2,4),(3,0,2)]),(0,[(2,3,4)]),(0,[(3,2,3)]),(0,[(0,1,3)]),(0,[(0,0,2),(2,3,5)]),(0,[(0,0,2),(0,0,4)]),(3,[]),(0,[(2,2,4),(0,0,2)]),(0,[(0,0,2),(0,3,4)]),(0,[(2,0,2),(2,4,5)]),(0,[(2,2,4),(2,0,2)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(0,[(2,0,3),(1,2,4)]),(0,[(2,2,4),(2,0,3)]),(0,[(2,0,3),(3,2,4)]),(0,[(0,0,4),(2,2,5)]),(0,[(2,0,4),(2,2,5)]),(0,[(2,0,4),(2,1,5)]),(0,[(0,1,2),(2,4,5)]),(0,[(2,1,2),(2,0,5)]),(0,[(2,1,2),(2,4,5)]),(0,[(0,3,4),(2,2,5)]),(0,[(0,2,3),(2,4,5)]),(6,[]),(0,[(3,2,3),(2,0,5)]),(0,[(0,2,4),(2,0,5)]),(0,[(0,2,4),(2,3,5)]),(3,[(2,2,4)]),(0,[(1,2,4),(0,1,5)]),(0,[(2,2,4),(2,0,5)]),(0,[(2,2,4),(2,1,3)]),(0,[(3,2,4),(2,0,5)]),(0,[(0,1,3),(2,0,5)]),(0,[(0,1,3),(2,2,5)]),(0,[(0,1,3),(2,4,5)]),(0,[(0,1,4),(2,2,5)]),(0,[(2,1,4),(2,2,5)]),(0,[(0,3,4),(2,0,5)]),(0,[(2,3,4),(2,2,5)]),(5,[(0,1,3)]),(0,[(0,0,2),(0,4,5)]),(1,[(3,0,2)]),(1,[(0,2,4),(3,0,2)]),(0,[(0,0,2),(1,2,4)]),(0,[(0,2,3)]),(14,[(0,0,1)]),(14,[(0,0,2)]),(7,[(0,0,3)]),(0,[(0,3,4)]),(14,[(0,1,2)]),(14,[]),(1,[(1,0,3),(0,2,4)]),(1,[(1,0,3),(1,2,4)]),(1,[(1,0,3),(2,2,4)]),(1,[(1,0,3),(3,2,4)]),(1,[(1,0,3),(0,3,4)]),(3,[(2,0,2),(2,0,1)]),(1,[(0,2,3),(2,4,5)]),(0,[(1,2,4),(0,3,5)]),(0,[(3,2,3),(2,4,5)]),(1,[(3,2,3),(2,4,5)]),(8,[(3,0,3),(2,2,4)]),(0,[(1,2,4),(0,0,5)]),(12,[]),(3,[(2,0,1)]),(0,[(0,3,4),(1,2,4)]),(1,[(0,3,4),(1,2,4)]),(1,[(1,2,4),(0,3,5)]),(0,[(3,2,4),(0,3,4)]),(1,[(3,2,4),(0,3,4)]),(1,[(2,3,4),(3,2,4)]),(1,[(0,3,4),(2,2,5)]),(8,[(0,2,3),(2,0,4)]),(1,[(2,3,4),(2,2,5)]),(16,[]),(3,[(3,1,3),(2,0,5)]),(9,[(2,1,3)]),(0,[(0,2,3),(2,0,5)]),(3,[(3,1,3)]),(3,[(1,1,4)]),(21,[]),(0,[(2,3,4),(2,0,2)]),(0,[(2,3,4),(3,2,4)]),(26,[]),(18,[]),(0,[(0,0,2),(2,1,5)]),(0,[(0,0,2),(2,4,5)]),(0,[(3,3,4),(0,0,2),(1,1,6)]),(2,[(2,0,4)]),(7,[(3,2,3)]),(8,[(1,0,3)]),(0,[(2,2,4),(0,0,2),(2,4,6)]),(3,[(2,0,2),(0,0,3)]),(0,[(0,0,2),(0,3,4),(1,2,4)]),(3,[(0,0,3)]),(0,[(0,0,2),(0,3,4),(1,5,6)]),(3,[(2,0,4),(2,2,5)]),(0,[(2,2,4),(2,0,3),(2,1,6)]),(0,[(2,0,3),(1,2,4),(3,5,6)]),(3,[(2,0,4)]),(0,[(2,0,3),(0,3,4),(1,2,4)]),(0,[(2,0,3),(3,2,4),(0,3,4)]),(3,[(2,0,3)]),(8,[(2,2,3)]),(8,[(1,2,3)]),(7,[(0,2,3)]),(0,[(3,2,4),(0,3,4),(2,2,6)]),(0,[(2,1,3),(0,2,3),(1,4,6)]),(3,[(1,2,4)]),(8,[(3,0,3)]),(0,[(1,2,4),(0,0,5),(2,1,6)]),(9,[]),(5,[(1,1,3)]),(5,[(1,1,3),(0,0,4)]),(5,[(3,1,3)]),(0,[(2,3,4),(2,0,5)]),(14,[(2,1,2)]),(14,[(1,0,2)]),(14,[(2,0,2)]),(3,[(2,0,1),(1,4,5)]),(14,[(3,0,2)]),(1,[(1,0,3),(0,2,5)]),(1,[(0,2,4),(1,0,3),(0,2,6)]),(1,[(3,2,4),(1,0,3),(0,2,6)]),(1,[(0,3,4),(1,0,3),(0,2,6)]),(1,[(1,0,3),(1,2,4),(0,5,6)]),(1,[(1,0,3),(0,3,4),(1,2,4)]),(1,[(1,0,3),(3,2,4),(2,5,6)]),(1,[(1,0,3),(3,2,4),(0,3,4)]),(27,[]),(4,[(1,2,3),(0,0,4)]),(1,[(3,2,4),(0,3,4),(2,2,6)]),(20,[]),(23,[]),(6,[(0,1,3)]),(8,[(2,0,1),(1,3,4)]),(25,[]),(10,[]),(11,[]),(19,[]),(28,[]),(11,[(2,1,3)]),(8,[(1,1,3),(2,2,3)]),(22,[]),(17,[]),(3,[(2,1,4),(2,2,4)]),(11,[(2,0,2)]),(2,[(2,0,4),(1,3,5)]),(2,[(2,0,4),(2,3,5)]),(0,[(2,0,3),(2,1,5),(1,2,4),(3,6,7)]),(3,[(2,0,4),(1,2,5)]),(5,[(3,1,3),(2,1,3)]),(5,[]),(1,[(3,2,4),(0,3,4),(1,0,3),(0,2,7)]),(24,[]),(13,[]),(3,[(2,2,4),(2,1,4),(2,3,6)]),(3,[(2,1,4),(2,3,5),(2,0,6)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[7,12,13,15,22,23,28,29,30,31,34,35,39,40,41,42,43,44,45,47,50,51],[0,1,2,3,4,5,6,8,9,10,11,14,16,17,18,19,20,21,24,25,26,27,32,33,36,37,38,46,48,49,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [128,4096,8192,32768,4194304,8388608,268435456,536870912,1073741824,2147483648,17179869184,34359738368,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,140737488355328,1125899906842624,2251799813685248]
def stop_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,16384,65536,131072,262144,524288,1048576,2097152,16777216,33554432,67108864,134217728,4294967296,8589934592,68719476736,137438953472,274877906944,70368744177664,281474976710656,562949953421312,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 187 187 4398046511103 22 42 4398046511104 (ofL [4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[169,109,158,167,161,79,140,173,181,168,172,34,113,19,162,165],[112,143,75,147,108,141,134,68,183,22,118,52,107,78,16,26],[93,149,74,20,123,146,103,128,70,12,24,23,15,7,166,1],[142,170,92,13,11,145,184,14,150,138,25,148,190,84,137,97],[95,187,132,131,191,221,86,89,83,98,135,39,40,188,210,222],[28,81,189,234,80,85,100,56,202,211,225,71,50,77,206,208],[215,223,224,230,232,240,246,82,295,73,17,194,196,200,155,209],[217,218,227,229,247,252,179,114,51,192,193,195,197,204,207,212],[213,214,220,226,228,235,236,237,238,239,241,242,245,248,256,276],[287,337,117,513,30,88,198,199,201,216,219,105,231,253,90,262],[264,282,286,290,294,298,299,301,302,309,163,339,357,451,494,512],[521,125,91,157,205,233,244,255,177,257,259,260,261,265,96,270],[280,292,293,296,297,305,307,308,310,312,313,316,326,328,329,334],[338,340,341,347,349,352,359,360,383,392,400,401,406,411,416,422],[423,424,425,446,457,115,459,463,481,498,522,528,587,29,203,243],[249,250,251,254,258,263,102,275,277,279,281,283,284,285,288,306],[106,315,317,319,330,331,332,333,335,336,344]]
def stop_d_4 : List (List Nat) := [[w32,w94,w95,w27,w96],[w94,w4,w27,w96,w97],[w94,w4,w27,w98,w99],[w4,w2,w100,w96,w101],[w102,w4,w2,w103,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 5 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w4,w2,w27,w104,w105,w106],[w4,w2,w27,w104,w97,w106],[w94,w8,w4,w27,w107,w41],[w108,w94,w4,w2,w27,w109],[w108,w4,w2,w27,w109,w110],[w111,w4,w2,w27,w41,w109],[w32,w95,w112,w27,w41,w106],[w32,w94,w95,w27,w41,w106],[w32,w95,w2,w27,w96,w106],[w94,w4,w95,w27,w96],[w4,w2,w27,w96,w97,w106],[w4,w95,w27,w96,w99,w106],[w32,w2,w27,w41,w113,w106],[w114,w32,w2,w27,w96,w110],[w32,w115,w2,w27,w41,w106],[w114,w32,w94,w2,w27,w96],[w94,w4,w2,w27,w96,w98],[w114,w94,w4,w27,w96,w99],[w4,w2,w27,w98,w99,w106],[w116,w32,w94,w22,w27,w41],[w4,w117,w27,w96,w41,w110],[w116,w94,w4,w27,w41,w118],[w4,w117,w27,w41,w99,w106],[w119,w4,w120,w41,w121,w106],[w122,w4,w2,w27,w96,w110],[w122,w4,w2,w27,w104,w106],[w122,w4,w2,w27,w107,w106],[w94,w122,w4,w2,w27,w96],[w123,w4,w2,w27,w96,w106],[w124,w122,w2,w27,w96,w106],[w4,w2,w27,w96,w125],[w126,w4,w2,w27,w96],[w127,w4,w2,w27,w96,w106],[w128,w4,w2,w103,w96,w106],[w14,w4,w120,w96,w41,w110],[w71,w14,w4,w27,w96,w110],[w129,w2,w120,w41,w106],[w4,w2,w130,w41,w106],[w32,w25,w27,w96,w101,w110],[w102,w25,w4,w27,w96,w101],[w111,w131,w4,w2,w27,w41],[w132,w129,w4,w27,w41,w106],[w129,w4,w2,w27,w96,w110],[w129,w94,w4,w2,w27,w96],[w4,w2,w103,w96,w101,w110],[w4,w2,w133,w96,w101,w110],[w124,w102,w4,w2,w27,w101],[w102,w4,w2,w27,w101,w134],[w94,w135,w4,w2,w27,w96],[w136,w94,w4,w2,w27,w96],[w137,w136,w4,w2,w27,w106],[w94,w4,w2,w103,w96,w101],[w94,w4,w2,w133,w96,w101],[w116,w138,w94,w4,w27,w101],[w139,w138,w94,w4,w2,w27],[w94,w140,w4,w2,w27,w96],[w138,w4,w141,w2,w27,w106],[w142,w4,w2,w27,w96,w106],[w19,w2,w120,w41,w143,w106],[w144,w2,w120,w41,w143,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 5) (nx := stop_x_4) (decHints stop_P 49 [63719954668892383,152878430519996639,8210659644909155855,2443499807204053026,1085633465157740302,16112487425513722105,2736]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w4,w120,w41,w143,w106,w110],[w119,w4,w120,w41,w143,w106],[w145,w4,w2,w27,w143,w106],[w4,w2,w27,w146,w143,w106],[w4,w2,w27,w41,w147,w106],[w148,w4,w120,w96,w41,w110],[w4,w2,w120,w41,w149,w106],[w4,w2,w27,w146,w147,w106],[w150,w25,w4,w27,w96,w41],[w2,w27,w151,w41,w152,w106],[w153,w2,w27,w41,w152,w106],[w3,w4,w2,w100,w96,w41],[w102,w3,w4,w2,w103,w41],[w4,w2,w154,w41,w155,w106],[w116,w94,w3,w4,w103,w41],[w116,w94,w3,w4,w133,w41],[w116,w156,w4,w27,w41],[w157,w2,w27,w41,w158,w106],[w4,w159,w2,w103,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 5) (nx := stop_x_4) (decHints stop_P 8 [2008330751905312]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 79 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w32,w148,w112,w2,w27,w41,w106],[w119,w32,w148,w2,w27,w41,w106],[w150,w4,w2,w27,w41,w106],[w148,w160,w2,w27,w41,w106],[w148,w4,w2,w27,w104,w106],[w161,w4,w2,w27,w41,w106],[w8,w4,w2,w162,w27,w41,w106],[w45,w8,w4,w112,w27,w41,w106],[w108,w8,w4,w2,w27,w41,w106],[w8,w160,w2,w27,w41,w106],[w8,w4,w2,w27,w96,w41,w110],[w8,w4,w2,w27,w104,w41,w106],[w8,w4,w2,w27,w104,w106],[w8,w4,w2,w27,w107,w41,w106],[w119,w94,w8,w4,w27,w41],[w94,w8,w4,w2,w27,w96,w41],[w4,w2,w27,w96,w41,w163,w106],[w4,w2,w27,w41,w163,w106],[w164,w4,w2,w27,w41,w106],[w4,w165,w27,w41,w106,w110],[w119,w4,w165,w27,w41,w106],[w108,w4,w112,w2,w27,w109,w106],[w108,w4,w2,w27,w109,w106],[w94,w4,w112,w2,w27,w41,w109],[w4,w112,w2,w27,w41,w109,w110],[w160,w2,w27,w41,w109,w106],[w4,w2,w27,w104,w109,w106],[w4,w2,w27,w41,w166,w106],[w119,w94,w4,w2,w27,w41,w109],[w4,w167,w2,w27,w41,w106],[w32,w95,w2,w27,w41,w106],[w4,w95,w112,w27,w41,w106],[w94,w4,w95,w27,w41,w106],[w4,w95,w2,w27,w96,w106],[w114,w32,w112,w2,w27,w41,w106],[w114,w32,w2,w27,w41,w106,w110],[w119,w114,w32,w2,w27,w41,w106],[w114,w32,w94,w2,w27,w41,w106],[w114,w32,w2,w27,w96,w106],[w4,w2,w27,w41,w113,w106],[w114,w160,w2,w27,w41,w106],[w114,w4,w2,w27,w96,w110],[w114,w4,w2,w27,w104,w106],[w114,w4,w2,w27,w107,w106],[w115,w4,w2,w27,w41,w106],[w114,w94,w4,w2,w27,w96],[w4,w2,w27,w96,w98,w106],[w114,w4,w2,w27,w96,w99,w106],[w32,w168,w22,w2,w27,w41,w106],[w32,w22,w2,w162,w27,w41,w106],[w32,w22,w2,w27,w96,w41,w110],[w32,w22,w2,w27,w104,w106],[w32,w94,w22,w2,w27,w96,w41],[w169,w32,w94,w22,w2,w27,w41],[w116,w32,w22,w2,w27,w41,w106],[w32,w22,w170,w2,w27,w41,w106],[w171,w22,w2,w27,w41,w106],[w172,w4,w2,w27,w41,w106,w173],[w172,w4,w2,w162,w27,w41,w106],[w108,w94,w22,w4,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 79) (nx := stop_x_5) (decHints stop_P 334 [12325861927850746854,2182941098641516459,12818370706804896226,2181384687737250022,2464347142692252450,2237984596350345759,16089969427400822311,3174517370780927152,12514691933115900494,2498278839074603234,1047946868927106731,1090602433082617890,5972891373927403769,12402389876083924597,13992190507563880286,288018574170129126,16353686873508872271,16078414592327163905,16290630819075324048,1509304349310389744,4539650358296047842,10378866368611901199,356031562845719903,65814507943792864,3067197387482763487,5829296063294349454,17357436957019016741,3616025334672211763,16263309909332964066,18199291345441857056,1018164389495366357,2665321223181706175,17298082195662168498,17388127130418929723,4751175419388953124,361184973841898388,76335952276292399]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w108,w22,w4,w2,w27,w41,w110],[w111,w22,w4,w2,w27,w41],[w22,w4,w112,w27,w41,w99,w106],[w4,w2,w27,w96,w41,w118,w110],[w4,w2,w27,w104,w174,w106],[w175,w4,w2,w27,w104,w106],[w94,w22,w4,w2,w27,w107,w41],[w94,w176,w4,w2,w27,w96,w41],[w94,w4,w2,w27,w96,w41,w118],[w94,w22,w4,w27,w96,w41,w99],[w116,w94,w22,w4,w27,w96,w41],[w116,w94,w22,w4,w27,w41],[w4,w2,w27,w41,w118,w99,w106],[w116,w4,w2,w27,w41,w118,w106],[w4,w117,w2,w27,w96,w41,w106],[w177,w25,w2,w120,w41,w106],[w178,w177,w25,w2,w41,w106],[w119,w177,w25,w27,w41,w106],[w119,w177,w4,w44,w27,w41,w106],[w108,w177,w4,w2,w27,w41,w106],[w124,w177,w2,w27,w41,w106],[w177,w4,w170,w2,w27,w41,w106],[w25,w4,w2,w120,w41,w121,w106],[w4,w2,w120,w41,w121,w106],[w119,w25,w4,w27,w41,w121,w106],[w179,w4,w112,w2,w27,w41,w106],[w119,w179,w4,w2,w27,w41,w106],[w180,w4,w2,w27,w121,w106],[w4,w2,w181,w41,w121,w106],[w119,w182,w4,w27,w41,w121,w106],[w71,w4,w44,w2,w27,w121,w106],[w183,w4,w44,w2,w27,w106],[w4,w2,w184,w27,w121,w106],[w25,w122,w2,w27,w41,w106],[w122,w4,w112,w2,w27,w41,w106],[w122,w4,w2,w27,w41,w106,w110],[w119,w122,w4,w2,w27,w41,w106],[w94,w122,w4,w2,w27,w41,w106],[w122,w4,w2,w27,w96,w106],[w128,w4,w2,w120,w41,w106],[w128,w4,w2,w181,w41,w106],[w128,w4,w2,w27,w185,w106],[w4,w2,w27,w186,w41,w106],[w128,w4,w2,w27,w187,w106],[w4,w2,w27,w41,w125,w106],[w128,w160,w2,w27,w41,w106],[w128,w188,w4,w2,w41,w106],[w128,w4,w2,w27,w96,w110],[w128,w4,w2,w27,w104,w106],[w128,w4,w2,w27,w107,w106],[w126,w4,w2,w27,w41,w106],[w128,w94,w4,w2,w27,w96],[w128,w4,w2,w27,w189,w106],[w4,w2,w27,w96,w190,w106],[w128,w124,w4,w2,w27,w96,w106],[w128,w4,w2,w27,w96,w134,w106],[w191,w14,w4,w2,w27,w192,w106],[w14,w4,w120,w41,w106,w110],[w119,w14,w4,w120,w41,w106],[w14,w4,w2,w120,w96,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 79) (nx := stop_x_5) (decHints stop_P 293 [2544327279905761551,2169378374141862320,17456779154608517618,5408246694347469348,4896308940112179423,2611821720031653555,1011875194756531023,16645554584495718882,17646424845875078945,8206176381644458801,16221404097010355006,2337898506232479234,2688367798884724743,16150562404955475758,8224382593896801776,153123359991934471,5649449151033827886,8583317593826320401,7454056485399631334,16281324154390766094,1306572917003391202,6121203405693448782,16226006625094340834,2760467149197763569,6862924127934931214,5976531989868663551,12818375619141500511,6785252418765729316,12745804806177743499,176962352232632]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w119,w32,w14,w25,w27,w41,w106],[w14,w25,w4,w27,w96,w41,w110],[w119,w14,w4,w27,w187,w106],[w182,w14,w4,w27,w96,w41,w110],[w71,w14,w4,w27,w41,w106,w110],[w119,w71,w14,w4,w27,w41,w106],[w71,w14,w4,w2,w27,w96,w106],[w171,w14,w2,w27,w41,w106],[w119,w168,w14,w4,w27,w41],[w14,w4,w44,w27,w96,w110],[w119,w14,w193,w4,w27,w41,w106],[w194,w14,w4,w2,w27,w104,w106],[w116,w94,w14,w4,w27,w41],[w124,w4,w2,w27,w41,w195,w106],[w196,w4,w2,w27,w96,w41,w106],[w196,w4,w2,w27,w41,w106],[w14,w4,w2,w103,w96,w41,w106],[w197,w4,w2,w27,w41,w106],[w198,w4,w2,w120,w41,w106],[w199,w4,w2,w120,w41,w106],[w4,w200,w2,w120,w41,w106],[w4,w2,w120,w96,w101,w106],[w137,w4,w2,w120,w101,w106],[w178,w198,w4,w2,w41,w106],[w178,w4,w200,w2,w41,w106],[w178,w4,w2,w96,w101,w106],[w129,w25,w2,w27,w41,w106],[w137,w198,w4,w2,w27,w106],[w201,w4,w2,w27,w96,w101],[w32,w25,w200,w2,w27,w41,w106],[w32,w25,w27,w41,w101,w106,w110],[w119,w32,w25,w27,w41,w101,w106],[w32,w25,w2,w27,w96,w101,w106],[w25,w4,w27,w96,w41,w101,w110],[w25,w4,w27,w96,w101,w110],[w4,w2,w27,w41,w101,w202,w106],[w25,w4,w27,w41,w101,w99,w106],[w4,w2,w27,w96,w101,w202,w106],[w25,w4,w27,w96,w101,w99,w106],[w137,w4,w2,w203,w27,w106],[w19,w4,w27,w96,w101,w110],[w34,w4,w200,w2,w27,w96,w106],[w34,w4,w2,w27,w96,w101,w110],[w34,w4,w2,w27,w41,w204,w106],[w34,w4,w205,w2,w27,w41,w106],[w94,w34,w4,w2,w27,w96,w101],[w32,w129,w2,w27,w41,w106],[w32,w4,w2,w27,w96,w101,w110],[w32,w94,w4,w2,w27,w96,w101],[w206,w4,w2,w27,w96,w106],[w94,w131,w4,w112,w2,w27,w41],[w131,w4,w112,w2,w27,w41,w110],[w131,w4,w112,w2,w27,w96,w106],[w137,w131,w4,w112,w2,w27,w106],[w131,w160,w2,w27,w41,w106],[w131,w4,w2,w27,w96,w110],[w119,w94,w131,w4,w2,w27,w41],[w94,w131,w4,w2,w27,w96,w106],[w94,w131,w4,w2,w27,w96],[w137,w94,w131,w4,w2,w27,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 79) (nx := stop_x_5) (decHints stop_P 284 [1781369254731260848,2756755068936566369,2572599794933113887,16303576979747353522,4273393002615628051,13972169384589046075,16289088085389476075,3356272945528249856,16653756662416539682,7129886377556184577,16289117305357373666,16149516429035589264,1012079424034435617,11385911426471654135,8133742661181104162,16365555373592486430,9797720687801142784,17433681487300928225,3746747722991014363,2173074625898881855,16366530755311671555,1386884332800577024,8587802532083953454,1012499730692767977,7886912217891602659,17430532418831065831,4552676797268561459,2307450160838485719,391417589022]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w4,w2,w207,w27,w41,w101,w106],[w4,w200,w2,w207,w27,w41,w106],[w4,w200,w208,w27,w41,w106],[w4,w200,w209,w27,w41,w106],[w4,w200,w2,w181,w41,w106],[w4,w200,w2,w210,w41,w106],[w211,w4,w2,w27,w96,w101],[w212,w4,w2,w41,w101,w106],[w213,w4,w2,w27,w101,w106],[w137,w4,w2,w27,w214,w106],[w215,w4,w2,w27,w101,w106],[w4,w2,w27,w216,w101,w106],[w4,w2,w27,w217,w96,w101],[w218,w200,w2,w27,w41,w106],[w218,w2,w27,w96,w101,w106],[w4,w200,w2,w27,w186,w41,w106],[w129,w4,w2,w27,w41,w106,w219],[w129,w220,w4,w2,w27,w41,w106],[w137,w129,w4,w200,w2,w27,w106],[w129,w4,w2,w27,w41,w106,w221],[w129,w4,w2,w222,w27,w41,w106],[w129,w4,w112,w2,w27,w41,w106],[w129,w4,w2,w27,w41,w106,w110],[w119,w129,w4,w2,w27,w41,w106],[w129,w94,w4,w2,w27,w41,w106],[w129,w4,w2,w27,w96,w106],[w137,w129,w4,w2,w27,w106],[w137,w4,w200,w2,w27,w223,w106],[w224,w4,w200,w2,w27,w41,w106],[w160,w4,w200,w2,w27,w41,w106],[w160,w200,w2,w27,w41,w106],[w4,w200,w2,w225,w41,w106],[w188,w4,w200,w2,w41,w106],[w4,w200,w2,w27,w96,w110],[w94,w4,w200,w2,w27,w96],[w4,w200,w2,w27,w226,w41,w106],[w4,w200,w227,w27,w41,w106],[w228,w4,w200,w27,w41,w106],[w111,w4,w2,w27,w41,w101],[w229,w112,w2,w27,w41,w101,w106],[w230,w160,w2,w27,w41,w106],[w231,w160,w2,w27,w41,w106],[w124,w4,w2,w27,w96,w101,w110],[w4,w2,w27,w96,w101,w134,w110],[w138,w4,w2,w27,w96,w101,w110],[w102,w4,w2,w27,w96,w101],[w232,w4,w2,w27,w41,w106],[w94,w4,w2,w27,w107,w101],[w94,w135,w4,w2,w27,w41,w106],[w94,w4,w2,w27,w96,w233],[w136,w94,w4,w2,w27,w41,w106],[w94,w4,w205,w2,w27,w96],[w136,w4,w2,w27,w41,w106],[w137,w4,w205,w2,w27,w106],[w229,w94,w2,w27,w41,w101,w106],[w116,w94,w4,w27,w41,w101],[w124,w94,w4,w2,w27,w96,w101],[w94,w4,w27,w96,w101,w99],[w116,w94,w4,w27,w96,w101],[w94,w4,w2,w27,w96,w101,w134]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 79) (nx := stop_x_5) (decHints stop_P 298 [7952080538069064539,16153889458491396327,1022564636003667472,4468383567313608927,1233425414572999145,1260447480024306147,231660923277677024,513536341527552800,2895601405470982000,3423846101560734494,13092210536771420216,1041143494734868085,16551327731954951137,2683904453255062513,16222265896019632142,8759750170124943616,16551259033515278114,17397161780292955685,16105429167349324690,6604512465273101984,16289057032998347243,2513332758528855602,1343464743929270062,17786635649486676526,8584423969155804596,7867792693406188787,5696573101922768865,5723298969205597437,1886747031172605650,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w138,w94,w4,w2,w27,w96,w101],[w139,w94,w4,w2,w27,w96],[w157,w2,w27,w41,w101,w106],[w4,w2,w103,w96,w101,w106],[w4,w2,w133,w96,w101,w106],[w234,w4,w2,w27,w96,w101,w106],[w116,w138,w4,w2,w27,w101,w106],[w139,w138,w4,w2,w27,w106],[w140,w4,w2,w27,w96,w106],[w4,w141,w2,w27,w96,w106],[w177,w25,w2,w235,w41,w106],[w177,w236,w25,w2,w41,w106],[w148,w177,w2,w120,w41,w106],[w19,w25,w2,w27,w41,w143,w106],[w25,w4,w2,w120,w41,w143,w106],[w4,w2,w120,w41,w143,w106],[w237,w4,w2,w27,w143,w106],[w238,w4,w2,w27,w41,w143,w106],[w4,w2,w27,w41,w143,w106,w239],[w240,w4,w2,w27,w41,w143,w106],[w201,w4,w2,w27,w41,w143,w106],[w25,w144,w2,w27,w41,w143,w106],[w25,w4,w27,w41,w143,w106,w110],[w119,w25,w4,w27,w41,w143,w106],[w19,w148,w2,w120,w41,w106],[w148,w144,w2,w120,w41,w106],[w148,w4,w120,w41,w106,w110],[w119,w148,w4,w120,w41,w106],[w148,w4,w2,w120,w96,w41,w106],[w148,w241,w4,w2,w27,w41,w106],[w119,w59,w148,w4,w27,w41,w106],[w145,w148,w4,w2,w27,w41,w106],[w148,w4,w2,w27,w96,w41,w239],[w148,w4,w2,w27,w146,w41,w106],[w148,w4,w2,w27,w146,w106],[w148,w4,w2,w27,w242,w41,w106],[w201,w148,w4,w2,w27,w96,w41],[w119,w32,w148,w25,w27,w41,w106],[w150,w25,w4,w27,w41,w106],[w148,w25,w4,w27,w96,w41,w110],[w25,w4,w2,w27,w41,w149,w106],[w4,w243,w2,w120,w41,w106],[w71,w3,w2,w120,w41,w106],[w244,w4,w2,w120,w41,w106],[w3,w144,w2,w120,w41,w245,w106],[w119,w3,w4,w120,w41,w245,w106],[w3,w4,w2,w120,w41,w246,w106],[w3,w4,w2,w247,w41,w106],[w3,w4,w2,w120,w41,w248],[w3,w4,w2,w120,w41,w249],[w250,w4,w2,w120,w41,w106],[w3,w241,w4,w2,w120,w41,w106],[w251,w3,w4,w2,w41,w106],[w252,w4,w2,w120,w41,w106],[w3,w160,w2,w120,w41,w106],[w3,w4,w2,w120,w96,w41,w239],[w3,w4,w2,w120,w146,w106],[w253,w3,w4,w2,w120,w106],[w3,w4,w2,w254,w41,w106],[w255,w4,w2,w120,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 79) (nx := stop_x_5) (decHints stop_P 395 [15782285373097353968,1233530996821188878,7970613875572707769,1031204403376157408,220995446522908144,2176574733051113369,16137803331665985553,4475204584596176544,1234751498366246717,1246354789358493986,16288968890073875941,2368926874147950162,16077322998375187794,12894901537680520352,2736287647237710047,1018060004527481055,2726295157406036512,2451260976964503231,11610511906038272,1582784534396690178,16695678494796030183,4774411893104512545,17523888616253759,12865392328560518130,13308744622539941368,867575302646592712,2791958810975165426,12835474728100684354,4759815396939271717,4595908280718402062,7967465887525662506,1009620103019505520,16285088882383274471,17127443516340167088,17127443516107132531,2842872105964872193,16433107282814745870,425940084937607974,2841786903594664974,8584456833191558414]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w201,w3,w4,w2,w120,w96,w41],[w3,w25,w4,w120,w96,w41,w110],[w4,w2,w256,w120,w41,w106],[w257,w4,w2,w120,w41,w106],[w119,w3,w4,w120,w41,w39,w106],[w3,w4,w2,w120,w41,w258,w106],[w3,w4,w2,w120,w41,w259],[w3,w4,w2,w120,w41,w260],[w261,w4,w2,w120,w41,w106],[w3,w4,w2,w162,w120,w41,w106],[w262,w4,w2,w120,w41,w106],[w3,w4,w2,w120,w96,w41,w110],[w3,w4,w2,w120,w104,w106],[w263,w3,w4,w2,w120,w106],[w264,w4,w2,w120,w41,w106],[w94,w3,w4,w2,w120,w96,w41],[w4,w2,w120,w41,w265,w106],[w3,w4,w120,w41,w99,w106],[w116,w3,w4,w120,w41,w106],[w266,w4,w2,w120,w41,w106],[w3,w267,w2,w120,w41,w106],[w178,w3,w241,w4,w2,w41,w106],[w178,w3,w160,w2,w41,w106],[w178,w3,w4,w2,w96,w41,w239],[w178,w3,w4,w2,w146,w106],[w178,w201,w3,w4,w2,w96,w41],[w178,w3,w25,w4,w96,w41,w110],[w178,w3,w4,w2,w162,w41,w106],[w178,w3,w4,w2,w96,w41,w110],[w178,w3,w4,w2,w104,w106],[w94,w178,w3,w4,w2,w96,w41],[w268,w3,w4,w2,w27,w106],[w269,w3,w4,w2,w27,w41],[w116,w201,w3,w4,w27,w41],[w32,w3,w25,w27,w96,w41,w110],[w116,w32,w3,w25,w27,w41,w106],[w25,w4,w27,w96,w41,w265,w110],[w102,w3,w25,w4,w27,w96,w41],[w4,w2,w27,w41,w265,w202,w106],[w25,w4,w27,w41,w265,w99,w106],[w116,w94,w3,w34,w4,w27,w41],[w83,w32,w3,w2,w27,w96,w110],[w83,w32,w94,w3,w2,w27,w96],[w116,w32,w94,w3,w4,w27,w41],[w160,w270,w2,w27,w41,w106],[w4,w270,w2,w27,w96,w110],[w94,w4,w270,w2,w27,w96],[w3,w160,w2,w271,w41,w106],[w3,w4,w2,w271,w104,w106],[w3,w160,w2,w272,w41,w106],[w273,w3,w4,w2,w41,w106],[w3,w4,w2,w272,w104,w106],[w3,w160,w2,w27,w41,w274],[w83,w111,w3,w4,w2,w27,w41],[w83,w94,w3,w4,w2,w27,w107],[w94,w3,w4,w2,w27,w96,w275],[w83,w94,w3,w4,w27,w96,w99],[w83,w116,w94,w3,w4,w27,w96],[w83,w3,w234,w2,w27,w96,w106],[w276,w3,w4,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 79) (nx := stop_x_5) (decHints stop_P 214 [6814194726420607527,298436188573680096,2306037481223352864,17446947296665198382,15560534993155227607,4746862468645408127,16167522319783338228,2612687982439817280,1049589739287601166,2185950002856994020,16799120431608898281,12852780951571153446,3295986620177460669,2485664991551557042,2592261607181709809,2176351194643103007,8592332075090063329,10512722807794114123,12745037293185917982,12854365663167987266,3325915875451460]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w277,w3,w4,w2,w27,w106],[w4,w2,w256,w181,w41,w106],[w71,w3,w2,w181,w41,w106],[w257,w4,w2,w181,w41,w106],[w3,w4,w2,w181,w41,w260],[w261,w4,w2,w181,w41,w106],[w3,w4,w2,w162,w181,w41],[w278,w3,w4,w2,w27,w96,w41],[w3,w4,w2,w27,w279,w96,w41],[w3,w4,w2,w27,w187,w259],[w3,w4,w2,w27,w187,w260],[w213,w4,w2,w27,w280,w106],[w116,w3,w4,w27,w217,w41],[w160,w2,w256,w27,w41,w106],[w188,w4,w2,w256,w41,w106],[w4,w2,w256,w27,w96,w110],[w94,w4,w2,w256,w27,w96],[w71,w281,w3,w4,w2,w27,w106],[w71,w4,w95,w2,w27,w41,w106],[w71,w3,w4,w2,w27,w96,w110],[w71,w94,w3,w4,w2,w27,w96],[w282,w171,w2,w27,w41,w106],[w283,w3,w4,w2,w27,w41],[w284,w281,w3,w4,w2,w27,w106],[w285,w3,w4,w2,w27,w96],[w3,w4,w2,w27,w96,w286],[w108,w3,w4,w2,w27,w260],[w3,w160,w4,w2,w27,w41,w260],[w3,w160,w2,w27,w41,w260],[w188,w3,w4,w2,w41,w260],[w3,w4,w2,w27,w104,w260],[w3,w4,w2,w184,w27,w260],[w3,w4,w2,w287,w41,w260],[w171,w3,w4,w2,w27,w41,w260],[w171,w3,w2,w27,w41,w260],[w3,w4,w2,w288,w41,w260],[w3,w289,w4,w2,w27,w96,w106],[w36,w3,w4,w2,w103,w96,w106],[w261,w4,w2,w290,w41,w106],[w3,w4,w2,w290,w41,w106,w173],[w291,w3,w4,w2,w41,w106,w173],[w3,w4,w2,w162,w290,w41,w106],[w291,w3,w4,w2,w162,w41,w106],[w292,w4,w2,w290,w41,w106],[w293,w3,w4,w2,w41,w106],[w294,w3,w4,w2,w27,w106],[w295,w4,w112,w2,w27,w41,w106],[w137,w3,w296,w4,w2,w27,w106],[w160,w4,w2,w27,w41,w152,w106],[w160,w2,w27,w41,w152,w106],[w297,w2,w27,w151,w41,w106],[w153,w297,w2,w27,w41,w106],[w298,w160,w2,w27,w41,w106],[w3,w160,w2,w27,w299,w106],[w300,w3,w160,w2,w27,w106],[w301,w160,w2,w27,w41,w106],[w160,w302,w2,w27,w41,w106],[w303,w160,w2,w27,w41,w106],[w3,w160,w2,w304,w41,w106],[w3,w160,w2,w305,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 79) (nx := stop_x_5) (decHints stop_P 260 [8575391412380503741,11736413936971322090,16876941537644306510,76565458568749059,11591999568971054608,8152237574105993707,6784023181368180247,2513063434748017377,1288507192812773134,2571588523201280894,2572928806699458846,1013840134764772142,1013840134402073147,15563735671771488512,12842862825105727712,207480196509539875,8454920329217668336,8876109989090821319,3888267969938120974,3888705797804162687,8598188894182433911,16221479692490669695,16221532454220064209,8206880028237831747,75168166973003]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w306,w160,w2,w27,w41,w106],[w160,w2,w27,w307,w41,w106],[w3,w2,w27,w308,w41,w106],[w309,w3,w2,w27,w41,w106],[w3,w160,w2,w27,w41,w310],[w311,w160,w2,w27,w41,w106],[w3,w4,w2,w103,w96,w41,w110],[w3,w4,w2,w133,w96,w41,w110],[w124,w102,w3,w4,w2,w27,w41],[w102,w3,w4,w2,w27,w41,w134],[w3,w4,w2,w312,w104,w106],[w3,w4,w2,w313,w104,w106],[w264,w4,w2,w154,w41,w106],[w116,w94,w264,w4,w27,w41],[w94,w3,w4,w2,w154,w96,w41],[w94,w314,w3,w4,w2,w96,w41],[w315,w4,w2,w27,w41,w155,w106],[w316,w4,w2,w154,w41,w106],[w94,w4,w2,w317,w27,w96],[w318,w94,w3,w4,w2,w27,w96],[w137,w318,w3,w4,w2,w27,w106],[w116,w94,w4,w27,w41,w265],[w94,w3,w4,w2,w103,w96,w41],[w94,w3,w4,w2,w133,w96,w41],[w124,w116,w94,w3,w4,w27,w41],[w116,w94,w3,w4,w27,w41,w134],[w116,w138,w94,w3,w4,w27,w41],[w116,w283,w3,w4,w27,w41],[w94,w283,w3,w4,w27,w41],[w319,w116,w94,w4,w27,w41],[w320,w157,w2,w27,w41,w106],[w178,w3,w157,w2,w41,w106],[w4,w2,w103,w41,w265,w106],[w321,w4,w2,w27,w41,w106],[w116,w3,w4,w2,w103,w41,w106],[w116,w3,w4,w2,w133,w41,w106],[w124,w4,w159,w2,w27,w41,w106],[w322,w4,w2,w103,w41,w106],[w323,w4,w2,w27,w41,w106],[w324,w267,w4,w2,w27,w41,w106],[w325,w4,w170,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 79) (nx := stop_x_5) (decHints stop_P 183 [1014508251196232164,17429343004026541284,17865941285428903702,12818565849710402175,5414421994984588257,16290122057652257310,645356298244720883,4472606739166818530,1307088299639235291,4271380911889569008,2574337851532450034,13456525730313383442,8462108552961700797,1051000697678939278,198597088988242400,10317307117511853808,16264470671156103026,16658319142469770786,3617]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4) ++ stop_d_6_5) ++ stop_d_6_6) ++ stop_d_6_7)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 461 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w32,w148,w2,w27,w41,w106],[w148,w4,w112,w2,w27,w41,w106],[w148,w4,w2,w27,w41,w106,w110],[w119,w148,w4,w2,w27,w41,w106],[w94,w148,w4,w2,w27,w41,w106],[w8,w4,w44,w2,w27,w41,w106],[w45,w8,w4,w2,w27,w41,w106],[w8,w4,w112,w2,w27,w41,w106],[w8,w4,w2,w27,w41,w106,w110],[w119,w8,w4,w2,w27,w41,w106],[w94,w8,w4,w2,w27,w41,w106],[w8,w4,w2,w27,w96,w41,w106],[w169,w8,w4,w2,w27,w41,w106],[w4,w165,w2,w27,w41,w106],[w4,w112,w2,w27,w41,w109,w106],[w4,w2,w27,w41,w109,w106,w110],[w119,w4,w2,w27,w41,w109,w106],[w94,w4,w2,w27,w41,w109,w106],[w4,w95,w2,w27,w41,w106],[w114,w32,w2,w27,w41,w106],[w114,w4,w112,w2,w27,w41,w106],[w114,w4,w2,w27,w41,w106,w110],[w119,w114,w4,w2,w27,w41,w106],[w114,w94,w4,w2,w27,w41,w106],[w114,w4,w2,w27,w96,w106],[w32,w22,w44,w2,w27,w41,w106],[w32,w45,w22,w2,w27,w41,w106],[w32,w22,w112,w2,w27,w41,w106],[w32,w22,w2,w27,w41,w106,w110],[w119,w32,w22,w2,w27,w41,w106],[w32,w94,w22,w2,w27,w41,w106],[w32,w22,w2,w27,w96,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 800 [6985118070030229472,14654192469391188468,383054874346008350,4677746748354076363,2612121048652334879,1057028577314398788,8071824984783360242,2171269515835691234,10055167911554653931,16285172719291346610,13164635542005080641,5827779399331735494,2469114026355985989,233975122024612064,12963530576899662878,9100718542139628,16912193216714776655,2180093162547311137,17662638630101073445,2891349194347770388,17294391364012408910,16767163889840349731,640762331950685731,2180338437993012768,13599745194552448498,12550556064600617919,2174343554458075714,1020486489221490722,282532729761967789,1008340681447353614,3396345792312517608,9113911831338110755,3399878100484419599,2788606811392179380,13989058956430926322,13839281229230307050,16283532681473106154,13835321942211616783,69048234788172522,69329709781659663,10016020968476684303,69223817175085071,13309068782865002511,13988197291502010616,16623321412161040870,4498105582487563046,7710432144286490402,2163678171153489214,560630955597921404,3318975964771197928,4579599968988855330,17739469999486205445,2963124329848954994,17503556040130969438,13178129316955873952,7057849742816652837,17448984714235999775,13052876487053676129,12331563805940731690,16935030907268817422,12889965199849632302,2409265435943813880,16354243578336175794,382843484076304048,12817933920656039531,8427053000432365350,2260280286349096424,9363549610732036351,3322410718888665650,8943586905579072546,5738142411542290462,16144934614344470026,2279367770179235539,16694859494760690938,2279377829269037305,18023139940464977850,1057294798352565409,16870276305169073183,11105811763172482624,10020124274188408052,10378832707801718606,7129735536828123972,337326464949156383,1039280910312164928,734057027198666543,5713363636334767214,1021192198991841615,10517838991584]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w169,w32,w22,w2,w27,w41,w106],[w4,w44,w2,w326,w27,w41,w106],[w45,w22,w4,w44,w2,w27,w106],[w22,w4,w327,w2,w27,w41,w106],[w168,w22,w4,w2,w27,w41,w106],[w22,w4,w44,w2,w27,w96,w106],[w45,w172,w4,w2,w27,w41,w106],[w328,w22,w4,w2,w27,w41,w106],[w45,w22,w4,w2,w27,w41,w106,w173],[w45,w22,w4,w2,w162,w27,w41,w106],[w22,w4,w2,w162,w27,w41,w106],[w45,w22,w4,w112,w2,w27,w41,w106],[w119,w45,w22,w4,w2,w27,w41,w106],[w108,w22,w4,w112,w2,w27,w41,w106],[w108,w22,w4,w2,w27,w41,w106],[w94,w22,w4,w112,w2,w27,w41],[w22,w4,w112,w2,w27,w41,w110],[w22,w4,w112,w2,w27,w96,w41,w106],[w22,w160,w2,w27,w41,w106],[w22,w4,w2,w27,w96,w41,w110],[w22,w4,w2,w27,w104,w41,w106],[w22,w4,w2,w27,w104,w106],[w22,w4,w2,w27,w107,w41,w106],[w119,w94,w22,w4,w2,w27,w41],[w94,w176,w4,w2,w27,w41,w106],[w94,w316,w4,w2,w27,w41,w106],[w22,w4,w329,w2,w27,w41,w106],[w94,w22,w4,w2,w27,w96,w41,w106],[w94,w22,w4,w2,w27,w96,w41],[w169,w94,w22,w4,w2,w27,w41],[w4,w2,w27,w96,w41,w118,w106],[w22,w4,w2,w27,w96,w41,w99,w106],[w22,w4,w2,w27,w41,w99,w106],[w116,w22,w4,w2,w27,w96,w41,w106],[w116,w22,w4,w2,w27,w41,w106],[w22,w4,w2,w330,w27,w41,w106],[w22,w4,w170,w2,w27,w41,w106],[w177,w25,w2,w27,w41,w106],[w177,w4,w44,w2,w27,w41,w106],[w177,w4,w112,w2,w27,w41,w106],[w119,w177,w4,w2,w27,w41,w106],[w177,w4,w2,w27,w96,w41,w106],[w169,w177,w4,w2,w27,w41,w106],[w331,w14,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 857 [4638501530239914985,3432288405579236329,3316586321805287930,135994065067064859,3678915208982618670,12803784434699253026,148144769847741425,135704684146069040,17777592441998689365,1955099067082756016,2453955892960043598,3557627648157828320,16623038073770614403,2513485671859195456,3615459625860803455,3368960719419591454,2454157421438892879,17541295280979529956,10073149383995241270,3111743538428624562,12826302432498355795,13596455009166079201,17960111882921264124,17430635196590109618,17358046344893448753,2491599872826860257,3595755839278686815,17441986046285168491,5718760577140056592,3333194089858594260,2442128014301400748,4277958351282644004,5705686258023377723,5835626140071742137,3340662800828974351,13112990209342856427,13453746661139655595,2608433617573741562,2958619640850062875,16079028868885536526,10317222983407239056,4764323398989182179,12913198656751002162,3413424313266283518,2807363389435077048,17357477636197862939,5980040480090677798,1018984375425044034,1020275472181436900,2191861319773228613,16624231202188632804,3324749104053885730,2792480389244658244,6655312598214754882,17776749731249266283,18307012582235209681,16713480484398436324,2223374012527815103,10239957343942962027,3177562332411264895,2161977539877664447,9366008928109756643,2209915249411435691,1057094965725409508,4515804494977941316,647034770754899691,2675735127169118434,16298222509564784642,17360004286752152322,16299466094335287284,7733312139670232049,16623036973995910251,13596971061210197537,12706077455894363132,31496945684850412,2594208348123887374,5918539586587222062,154213302143033915,9659649870725334078,16406616257425587003,4259845582059988512,4296466961202697518,17317752012441722750,16942086730192815629,10343376798009860075,12889317810399077298,4259844375103725667,1010745511507591647,16407141783852048607,16077294765130849792,4255343921094477920,8000348015388909627,792079796623773168,44475133724590822]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w14,w332,w4,w2,w27,w41,w106],[w25,w4,w2,w27,w41,w121,w106],[w179,w4,w2,w27,w41,w106],[w144,w4,w2,w27,w41,w121,w106],[w333,w4,w2,w27,w41,w121,w106],[w182,w4,w2,w27,w41,w121,w106],[w4,w44,w2,w27,w121,w106],[w4,w112,w2,w27,w41,w121,w106],[w119,w4,w2,w27,w41,w121,w106],[w4,w2,w27,w41,w121,w106,w334],[w335,w4,w2,w27,w41,w121,w106],[w122,w4,w2,w27,w41,w106],[w128,w25,w4,w2,w27,w41,w106],[w128,w19,w4,w2,w27,w41,w106],[w128,w144,w4,w2,w27,w41,w106],[w333,w128,w4,w2,w27,w41,w106],[w128,w4,w2,w27,w336,w41,w106],[w128,w182,w4,w2,w27,w41,w106],[w128,w4,w112,w2,w27,w41,w106],[w128,w4,w2,w27,w41,w106,w110],[w119,w128,w4,w2,w27,w41,w106],[w128,w94,w4,w2,w27,w41,w106],[w128,w4,w2,w27,w41,w106,w334],[w128,w335,w4,w2,w27,w41,w106],[w128,w4,w2,w27,w96,w106],[w14,w337,w4,w2,w27,w41,w106],[w14,w4,w2,w27,w192,w106],[w338,w14,w4,w2,w27,w41,w106],[w14,w25,w4,w2,w120,w41,w106],[w14,w4,w2,w120,w41,w106],[w178,w14,w25,w4,w2,w41,w106],[w178,w14,w4,w2,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 661 [8782052348497106144,5255929592155214094,1036296387321406944,1081390775817802464,16095884718183941438,1576310516268163345,16221408283810930161,16000373599673323012,5620740266272099841,2383634961742699169,2456115592879140878,2765524588660306656,4296502468206716462,3361009898047410655,1878016506665811515,1233413384124491310,16230196122715709286,16144859335962648611,16149555393767793853,6408657317585243671,14919570626400268256,17428986074718236161,17297799395521208408,1009623254176227446,3346427471172432354,1432195335815304928,4906028953903584,387031263979049447,16150486652564777582,17830047802040782448,17297890631364317725,16149385859329876102,13784991029358759446,8583323233125355055,17446570083742591722,72363872837841437,8714871067745587745,2314319346720665361,1153450880815661134,17199495522156644593,17480988193848430880,63613417326436892,2453900060016906359,17431760773333264608,207550418337786550,9812484766615857022,77192915203341955,1301542633275851054,1213422848934768462,8552995155415585,2198355715135767782,16069157938941299174,1174043011812429601,6128966873616015809,5828236745763613920,14996407202505258846,4486115468379029991,17314352714190438626,4612253359211151478,17862730291243769634,16164964998829843020,16293462580639345649,18304051645138476609,503439880]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w14,w237,w4,w2,w27,w41,w106],[w59,w14,w4,w2,w27,w41,w106],[w14,w238,w4,w2,w27,w41,w106],[w201,w14,w4,w2,w27,w41,w106],[w32,w14,w25,w2,w27,w41,w106],[w14,w25,w144,w2,w27,w41,w106],[w14,w25,w4,w27,w41,w106,w110],[w119,w14,w25,w4,w27,w41,w106],[w14,w25,w4,w2,w27,w96,w41,w106],[w14,w4,w2,w61,w27,w41,w106],[w14,w4,w2,w339,w27,w41,w106],[w119,w19,w14,w4,w27,w41,w106],[w14,w34,w4,w112,w2,w27,w41,w106],[w119,w14,w34,w4,w2,w27,w41,w106],[w32,w14,w4,w112,w2,w27,w41,w106],[w119,w32,w14,w4,w2,w27,w41,w106],[w4,w340,w2,w27,w41,w106],[w14,w341,w4,w2,w27,w41,w106],[w14,w82,w4,w2,w27,w96,w106],[w342,w14,w4,w2,w27,w41,w106],[w180,w14,w4,w2,w27,w41,w106],[w14,w4,w209,w2,w27,w41,w106],[w14,w4,w2,w181,w41,w106],[w14,w4,w2,w210,w41,w106],[w14,w4,w2,w27,w185,w41,w106],[w211,w14,w4,w2,w27,w41,w106],[w335,w14,w4,w56,w2,w41,w106],[w119,w14,w4,w27,w336,w41,w106],[w14,w4,w2,w27,w187,w41,w106],[w14,w4,w2,w27,w187,w106],[w14,w4,w2,w27,w343,w41,w106],[w14,w4,w2,w27,w344,w41,w106],[w14,w4,w2,w27,w217,w41,w106],[w182,w14,w4,w27,w41,w106,w110],[w119,w182,w14,w4,w27,w41,w106],[w182,w14,w4,w2,w345,w41,w106],[w182,w14,w4,w2,w27,w96,w41,w106],[w14,w218,w2,w27,w41,w106],[w14,w4,w2,w346,w27,w41,w106],[w71,w14,w4,w44,w2,w27,w41,w106],[w71,w14,w4,w2,w27,w41,w106],[w14,w4,w44,w2,w27,w347,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 640 [6301063773471920384,16144949333280755205,8147544018673221148,536180204342731070,16429270254561945569,1237963098888089105,16442084671461671648,7453760722761420289,16288974502570629090,4625723544614080101,144190084284161556,2449976890835636000,134922124636594404,1308500817428422191,4264928333203967521,4728798455328993830,16168732170731440370,211968584939740698,1720426865183580207,1036360208230274398,1248048085756065970,2666730304812634214,13326748394664764943,16153879565236723680,16653774249941403162,16221403874211679745,2171262983811096833,2178377593999384832,16234914695600989986,2157225381216718338,12267277821794181153,12563048812117221423,16509668491428413184,6187979590169698335,6989899845559472096,1216057746663470560,279608035573555310,1433567526325734190,1038282788233448206,16509666746427815521,14846238244862963297,17430811091661640929,16642460889959032454,7355194159346572886,3337415134389626341,3323058520799990753,4675051019113993445,4675385210504614014,4921907615484731662,16446618094561456640,13308666937011277344,16153942252427960104,4766525921385603347,1220440788800952562,16171888464309772334,8587810180771410027,13550769574762257957,16786940971821572622,76580207570423671]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w14,w4,w327,w2,w27,w41,w106],[w168,w14,w4,w2,w27,w41,w106],[w14,w4,w44,w27,w41,w106,w110],[w119,w14,w4,w44,w27,w41,w106],[w14,w4,w44,w2,w38,w27,w106],[w14,w4,w44,w2,w27,w96,w106],[w14,w193,w4,w2,w27,w41,w106],[w14,w4,w2,w162,w27,w41,w106],[w119,w45,w14,w4,w27,w41,w106],[w348,w14,w4,w2,w27,w41,w106],[w108,w14,w4,w2,w27,w41,w106],[w14,w160,w4,w2,w27,w41,w106],[w14,w160,w2,w27,w41,w106],[w14,w4,w2,w225,w41,w106],[w188,w14,w4,w2,w41,w106],[w14,w4,w2,w27,w96,w41,w110],[w14,w4,w2,w27,w104,w41,w106],[w14,w4,w2,w27,w104,w106],[w14,w349,w4,w2,w27,w41,w106],[w14,w4,w2,w27,w107,w41,w106],[w14,w315,w4,w2,w27,w41,w106],[w14,w4,w329,w2,w27,w41,w106],[w94,w14,w4,w2,w27,w96,w41],[w169,w94,w14,w4,w2,w27,w41],[w4,w2,w27,w350,w41,w106],[w351,w14,w2,w27,w41,w106],[w47,w14,w4,w2,w27,w41,w106],[w352,w14,w4,w2,w27,w41,w106],[w353,w4,w2,w27,w41,w106],[w14,w4,w27,w354,w41,w106],[w355,w14,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 558 [1018061106881618866,1032135355319545872,351843793406660609,14928889484426519888,2157528694726730006,17429287766567096691,17459910414224843017,10081573155844727336,3459079736183218571,16434010048868778014,2454041661908451605,1216465455438553697,2163529783492779918,2399861509302677990,6804015237841366594,16241702783382785739,14944701287057237334,2227987600673126583,11594322222962877415,3321123322899523246,2069969039429341269,8351370761885960974,1505361649989480719,2454870913559171328,16676379238028349281,1474613516804626242,1224423735180976577,10312786574031323873,6790209558651694695,1281542440242353905,16215760084657037739,3393009228995537675,1177657953228357917,18223412330821761713,5634530079591032530,16267305641828556316,1290032881491594868,9869056624947882894,391283963571858411,8207280849763313377,2382405320733615134,7054523667251783470,1217191524459143454,16505127832675816558,17392404142471774689,4444517160103358886,1080302189092667422,16214363856388885990,13835870310938955266,1864540912926724836,16189991922986770446,16153954878323822831,2328326297150841023,33169497537326]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w355,w14,w4,w27,w41,w106],[w14,w4,w227,w2,w27,w41,w106],[w14,w4,w2,w27,w189,w41,w106],[w14,w4,w356,w2,w27,w41,w106],[w14,w4,w357,w2,w27,w41,w106],[w14,w4,w2,w184,w27,w41,w106],[w4,w2,w27,w96,w41,w195,w106],[w4,w2,w27,w41,w195,w106],[w124,w14,w4,w2,w27,w96,w41,w106],[w124,w14,w4,w2,w27,w41,w106],[w116,w14,w4,w2,w27,w41,w106],[w14,w4,w2,w27,w96,w41,w134,w106],[w358,w4,w2,w27,w41,w106],[w14,w267,w4,w2,w27,w41,w106],[w14,w4,w170,w2,w27,w41,w106],[w19,w25,w2,w27,w41,w101,w106],[w25,w4,w2,w120,w41,w101,w106],[w4,w2,w120,w41,w101,w106],[w178,w25,w4,w2,w41,w101,w106],[w178,w4,w2,w41,w101,w106],[w59,w25,w4,w2,w27,w41,w101,w106],[w198,w25,w4,w2,w27,w41,w106],[w198,w4,w2,w27,w41,w106],[w199,w25,w4,w2,w27,w41,w106],[w238,w4,w2,w27,w41,w101,w106],[w201,w4,w2,w27,w41,w101,w106],[w32,w25,w2,w27,w41,w101,w106],[w25,w144,w2,w27,w41,w101,w106],[w45,w25,w4,w2,w27,w41,w101,w106],[w25,w4,w200,w2,w27,w41,w106],[w25,w4,w27,w41,w101,w106,w110],[w119,w25,w4,w27,w41,w101,w106],[w25,w4,w2,w27,w96,w41,w101,w106],[w25,w4,w2,w27,w96,w101,w106],[w137,w25,w4,w2,w27,w101,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 723 [6796389097875038242,8535381774034346,16523165938732097633,3326999103243566612,2480948916357321450,17002179725472190689,63400051917854688,16406967345685217759,2198004137153594553,2602507043309231675,3314684398458114534,4291511419581104358,296661087984763359,2195072839140755191,12690577365429809681,1364838206076414912,639886084326564414,17501307083853783986,4746618157713607564,14258429834697965156,4468944957366755809,148915797236965479,2160796404914594462,1228959259589266368,4492588019996774882,64490909119422945,1019293317282660878,16289050254788927903,10376867479298391633,16514180241887075833,2171754276842344479,16329192580546719973,12986224463454208,2171263528766267426,3612060309931225568,8071048700076978656,14919991541307073038,2370879259941208185,15916598552784134658,3315179420011400685,17294704695019018530,63629235593224280,16153972066819637663,1186432767378271776,15055782241889346094,1009898154394575150,1235359720277087010,5841420565026315727,1009341778936061982,35747708427767503,136548455934565239,218946858065604112,8367117619498507537,2823230369039183913,135931513649892559,17753015964805554750,144368209400045409,44516610821547552,3413202049584726033,10055150122187053564,3459066214300649762,988152159480519171,3156744692575625745,12817949198441852879,17442175416137820601,5899435008093982471,10236046100949577257,17447472970856521762,16150471343089967689,1042288161]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w19,w4,w2,w27,w41,w359,w106],[w19,w4,w2,w203,w27,w41,w106],[w4,w2,w203,w27,w41,w106],[w360,w4,w2,w27,w41,w101,w106],[w4,w2,w339,w27,w41,w101,w106],[w19,w4,w200,w2,w27,w41,w101,w106],[w19,w4,w200,w2,w27,w41,w106],[w19,w4,w27,w41,w101,w106,w110],[w119,w19,w4,w27,w41,w101,w106],[w19,w4,w2,w27,w96,w101,w106],[w137,w19,w4,w2,w27,w101,w106],[w34,w4,w200,w2,w27,w41,w106],[w34,w4,w112,w2,w27,w41,w101,w106],[w34,w4,w2,w27,w41,w101,w106,w110],[w119,w34,w4,w2,w27,w41,w101,w106],[w94,w34,w4,w2,w27,w41,w101,w106],[w34,w4,w2,w27,w96,w101,w106],[w32,w4,w200,w2,w27,w41,w106],[w32,w4,w112,w2,w27,w41,w101,w106],[w32,w4,w2,w27,w41,w101,w106,w110],[w119,w32,w4,w2,w27,w41,w101,w106],[w32,w94,w4,w2,w27,w41,w101,w106],[w32,w4,w2,w27,w96,w101,w106],[w131,w4,w112,w2,w27,w41,w101,w106],[w94,w131,w4,w2,w27,w41,w101,w106],[w206,w4,w2,w27,w41,w106],[w131,w4,w112,w2,w27,w41,w106],[w131,w4,w2,w27,w41,w106,w110],[w119,w131,w4,w2,w27,w41,w106],[w94,w131,w4,w2,w27,w41,w106],[w131,w4,w2,w27,w96,w106],[w137,w131,w4,w2,w27,w106],[w4,w2,w361,w27,w41,w101,w106],[w342,w4,w2,w27,w41,w101,w106],[w144,w4,w200,w2,w27,w41,w101,w106],[w144,w4,w200,w2,w27,w41,w106],[w144,w4,w2,w27,w96,w101,w106],[w137,w144,w4,w2,w27,w101,w106],[w4,w2,w208,w27,w41,w101,w106],[w4,w209,w2,w27,w41,w101,w106],[w4,w2,w181,w41,w101,w106],[w4,w2,w210,w41,w101,w106],[w4,w2,w27,w185,w101,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 748 [16230414372922974242,16221529214475625394,9218256975853448662,8070730043912297984,1229054240372961552,8205900953982734823,9120336673605627415,4260018224477067233,690141604601663502,2513393425455740385,4521265069160417,16163035202244907238,4306281473017785873,16734831514686197550,2373694013294326544,16072811192351982095,2157252671668358752,8943589076435722661,8944762391334294048,73465815532560462,2157254569564861713,23955175804043493,16339359480187671007,16090847043685376432,16144872131021179985,10511439003336650386,5769281413500199391,522969919652208880,72189056852811664,17975836586221197817,5628110990938857330,17977836483443303145,16804651986440882673,3674993371868496130,8061502569424167680,2441028092544687649,3355729080843513906,9164828563056843723,1726485827097186545,3595474363774270367,17705808538291412571,2157477243861571101,5790228055474461542,6603998844738165584,13186625861721633566,6557256841545421301,3412421258902877019,2187542283730399468,6582889163114286594,16326095652763403600,13502318740170204849,17788481716912781013,3774543352195245597,10384774019783200702,13430261148850184969,1023932718360436213,5328286331990741136,7052455991273631712,16582142876324404750,4841416342650387,5828254690384786401,2513306297577909781,16285860897071685406,1196020239255936496,1014963642045658942,16226472622967349538,10233252597202821363,1288048657603568145,2157754593347428430,63669686475350551,6137883925820613601,8871566188442690282,16078389464741765755,11236009252393984881,2441029191955636350,359761265091797022,3320064359898421104,13118677795321059]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w333,w4,w200,w2,w27,w41,w106],[w211,w4,w2,w27,w41,w101,w106],[w4,w56,w2,w336,w41,w101,w106],[w4,w56,w200,w2,w27,w41,w106],[w335,w4,w56,w2,w41,w101,w106],[w4,w56,w2,w27,w96,w101,w106],[w4,w200,w2,w27,w336,w41,w106],[w4,w2,w27,w187,w101,w106],[w4,w2,w27,w214,w41,w106],[w4,w2,w27,w343,w41,w101,w106],[w4,w2,w27,w336,w96,w101,w106],[w137,w4,w2,w27,w336,w101,w106],[w4,w2,w27,w217,w41,w101,w106],[w182,w84,w4,w2,w41,w101,w106],[w182,w4,w200,w2,w27,w41,w106],[w182,w4,w2,w345,w41,w101,w106],[w182,w4,w2,w27,w96,w101,w106],[w137,w182,w4,w2,w27,w101,w106],[w218,w2,w27,w41,w101,w106],[w4,w2,w362,w27,w41,w106],[w4,w2,w346,w27,w41,w101,w106],[w84,w4,w200,w2,w27,w41,w106],[w84,w4,w2,w27,w96,w101,w106],[w71,w4,w2,w27,w41,w101,w106],[w168,w4,w2,w27,w41,w101,w106],[w193,w4,w2,w27,w41,w101,w106],[w4,w2,w162,w27,w41,w101,w106],[w129,w4,w2,w27,w41,w101,w106],[w220,w4,w2,w27,w41,w101,w106],[w129,w4,w200,w2,w27,w41,w106],[w129,w4,w2,w27,w41,w106],[w4,w200,w2,w27,w223,w41,w106],[w363,w4,w200,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 659 [2157472810425180689,2157269538213274151,2481732103904436807,207480052376407584,16309537501268337102,16325010377594125905,1154296160494706177,2585468615591338720,11186417976698331166,4476824481035133595,16795295606783400923,6116311473639202304,16514158353986030334,12674569949786615355,16357916441363619376,1361650695635672566,16406869629005259057,3740624392230920897,9289009486249193705,10495390378843804641,8205278292674600974,16532175355463675400,13194967557152583186,16234920792859746529,4477114320196362242,1009156583581426665,2657438248696938978,2371629990226570270,16293620060658277874,16289851913936047762,17365845245594504709,2160848409704056605,2168448097158422743,16180895663023742944,2157239467870527006,1225297819160408263,4472320831716725728,12758934267921228303,1576292936533837025,2177736771119369744,1009718920327860704,6125706933076942898,7716040612220679146,6158441605430829854,63369329929762016,8075007871312360254,14645324803664366384,8782070242792827198,3593909963902082366,3472331251212366304,16397143713981268087,149146888894098977,2306092676218237081,15704864471692384526,16363862166489013747,8295070755073101312,15911063010160050655,536050251494979053,16093646204396580867,3965170997171975809,425530249439284895,10656376577536974480,3317606872858628489,3810213656145760515,14885406]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w4,w200,w2,w27,w41,w106,w219],[w220,w4,w200,w2,w27,w41,w106],[w4,w200,w112,w2,w27,w41,w106],[w4,w200,w2,w27,w41,w106,w110],[w119,w4,w200,w2,w27,w41,w106],[w94,w4,w200,w2,w27,w41,w106],[w4,w200,w2,w345,w27,w41,w106],[w4,w200,w2,w27,w41,w106,w334],[w364,w4,w200,w2,w27,w41,w106],[w335,w4,w200,w2,w27,w41,w106],[w4,w200,w2,w27,w96,w106],[w137,w4,w200,w2,w27,w106],[w365,w4,w2,w27,w41,w101,w106],[w4,w2,w366,w27,w41,w101,w106],[w348,w4,w2,w27,w41,w101,w106],[w94,w4,w112,w2,w27,w41,w101],[w4,w112,w2,w27,w41,w101,w110],[w4,w112,w2,w367,w27,w41,w101,w106],[w368,w4,w112,w2,w27,w41,w101,w106],[w4,w112,w2,w27,w96,w101,w106],[w137,w4,w112,w2,w27,w101,w106],[w160,w4,w2,w27,w41,w101,w106],[w160,w2,w27,w41,w101,w106],[w4,w2,w225,w41,w101,w106],[w188,w4,w2,w41,w101,w106],[w4,w2,w27,w96,w41,w101,w110],[w4,w2,w27,w96,w101,w110],[w4,w2,w27,w104,w101,w106],[w4,w2,w27,w41,w369,w101,w110],[w4,w2,w27,w41,w204,w106],[w349,w4,w2,w27,w41,w101,w106],[w4,w2,w27,w107,w101,w106],[w119,w94,w4,w2,w27,w41,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 749 [2209862428041140722,11593278237154893403,351843798871040782,3320754372100381593,2630628995340571107,16904593395931025824,2157546936212054308,12384072219165061576,4473681613437164318,17878711701315116816,1020098383058018065,3537720313239183616,6565943771041493218,2531549717318525246,2411710526717466882,76754080950706446,11042274198911311790,17448045696487244513,1017893908746746141,16306980228164395241,3017427293833797125,281789513962781710,16361032355057507964,11080295383721830897,3524086641867722975,18010196051723129566,16722184347327704849,16075631787769016367,3315248757168277889,2585384143079244255,2176610872068279826,1023410244186677728,3379306484473032738,16870046504523524622,2371622299312459380,16097569453279156210,6421553497442756193,3994722526750991330,11033304099708802307,17055815771239621354,16077324195291857176,16289992782759459744,16660909591805034769,6714429512335128320,8354431940706136413,13381997451971469943,16100752797618802985,2387602183256766353,7562156760126120311,16581861501872575202,1045361848306100656,5757129314118328606,2850535538198453777,12326750168588281134,16261279643812082091,8787104548569469907,16083473156437221137,17983400201250140769,6599165617849195315,2520311746176106139,12186161815846267247,4413135500590387887,1235369193916832526,2443681652105506331,3666278844235702681,12764021261330193230,6782507192082468389,10439231670597062944,10529023667581443642,11190939165554585113,1290050485620171630,16407424294454421278,12935167038868623648,4075509391675695593,2205460065356295835,4473642192160273891,16225169693981184479,98]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w315,w4,w2,w27,w41,w101,w106],[w94,w4,w2,w27,w41,w233,w106],[w94,w4,w205,w2,w27,w41,w106],[w4,w205,w2,w27,w41,w106],[w94,w4,w2,w367,w27,w41,w101,w106],[w368,w94,w4,w2,w27,w41,w101,w106],[w94,w4,w2,w27,w96,w41,w101],[w94,w4,w2,w27,w96,w101,w106],[w94,w4,w2,w27,w96,w101],[w169,w94,w4,w2,w27,w41,w101],[w137,w94,w4,w2,w27,w101,w106],[w94,w4,w2,w27,w41,w369,w101],[w370,w94,w4,w2,w27,w41,w101],[w351,w2,w27,w41,w101,w106],[w4,w2,w27,w371,w41,w101,w106],[w47,w4,w2,w27,w41,w101,w106],[w352,w4,w2,w27,w41,w101,w106],[w229,w2,w27,w41,w101,w106],[w4,w2,w27,w372,w41,w101,w106],[w373,w4,w2,w27,w41,w101,w106],[w374,w4,w2,w27,w41,w101,w106],[w4,w2,w27,w354,w41,w101,w106],[w355,w4,w2,w27,w41,w101,w106],[w4,w2,w345,w27,w96,w101,w106],[w4,w227,w2,w27,w41,w101,w106],[w228,w4,w2,w27,w41,w101,w106],[w4,w2,w27,w189,w101,w106],[w4,w2,w375,w27,w41,w101,w106],[w4,w356,w2,w27,w41,w101,w106],[w4,w2,w27,w376,w101,w106],[w4,w2,w377,w27,w41,w101,w106],[w4,w357,w2,w27,w41,w101,w106],[w335,w4,w2,w27,w96,w101,w106],[w137,w335,w4,w2,w27,w101,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 659 [2377918706779152998,7125308639996338738,3319283771047416358,1253775512487010866,16213207225773986735,1306503346665892240,17429962080721889806,11093806182603897373,208029941239681247,1306341000085056483,17510126419154247217,3459370167922974672,7718624670102184301,5626314378257551723,6980568487200648043,16215650323665052607,1352801663880138371,1301859223322616098,2421699795276063246,17447981856566284577,9798319345511836189,17703518131654451679,7895639373463383431,17444604193603981842,16116727138134991370,11664161875409312673,1090505475989310972,1087872957397417492,2306373051142504468,5633547794867953138,16315747752467423899,1086460761594720532,7714145895896002084,207447118787371115,2167131791637472206,1288045100821000672,2166759316216886062,1288045036395443168,16158383162711400494,12610094561056788020,4530721667742545329,1023134181724446750,16155306942617498080,2369770822362476076,16279952869153694510,76568759753827760,1360143243629617470,16153884165980175150,16252929076125244964,1218699655098130871,2690304973784550913,9102378839077101042,2514466695386366945,18325678711892418034,13539278516968088328,225828705618757609,3323691572438163758,3994319050384874,16073599333308433121,5972143510018661793,4268867093596922174,3320654729911723278,3172760777880944866,78778466522620190,8449616366461198]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w124,w4,w2,w27,w41,w101,w106],[w4,w2,w27,w41,w101,w99,w106],[w116,w4,w2,w27,w41,w101,w106],[w124,w4,w2,w27,w96,w101,w106],[w4,w2,w27,w96,w101,w99,w106],[w116,w4,w2,w27,w96,w101,w106],[w4,w2,w27,w96,w101,w134,w106],[w138,w4,w2,w27,w96,w101,w106],[w139,w4,w2,w27,w96,w106],[w267,w4,w2,w27,w41,w101,w106],[w4,w2,w330,w27,w41,w101,w106],[w4,w170,w2,w27,w41,w101,w106],[w378,w4,w2,w27,w41,w101,w106],[w4,w2,w27,w41,w101,w379,w106],[w380,w4,w2,w27,w41,w101,w106],[w381,w4,w2,w27,w41,w101,w106],[w4,w2,w382,w27,w41,w101,w106],[w4,w383,w2,w27,w41,w101,w106],[w148,w177,w25,w2,w27,w41,w106],[w148,w25,w4,w2,w235,w41,w106],[w148,w236,w25,w4,w2,w41,w106],[w25,w4,w2,w27,w41,w143,w106],[w19,w148,w25,w2,w27,w41,w106],[w148,w25,w4,w2,w120,w41,w106],[w148,w4,w2,w120,w41,w106],[w178,w148,w25,w4,w2,w41,w106],[w178,w148,w4,w2,w41,w106],[w148,w237,w4,w2,w27,w41,w106],[w59,w148,w4,w2,w27,w41,w106],[w148,w238,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 807 [16379034744030040295,216426899019623940,1259515958542664494,3823841824375445904,148933983511568734,17200059851385867792,3594169998670573074,2441248875838651923,17357364041304906513,2170999878377536029,1959996140990631680,6555431122916020507,9363855889657815811,1383416082820280799,3522112021842014046,144424948383383870,9376744142602767888,16799291380713763297,2157640884361043472,3273889803377258779,1993438747091213209,2386397829113373486,4467889718403612162,2157979599338599185,12817019212865265850,16081848158433194034,4426505247263700145,2157474724967947038,9431614226783396810,6773663970324713000,220116871523065890,6137880601499468050,2171545491107361761,12746099631677648913,8583338489459644140,4170401656058303202,78570078216270818,2312003921031078377,16212974197368021790,3380864321182586112,16216954185593258721,4468388171252588068,11172871165287981090,3738363165935735326,3490322846366722830,3594592456175604194,17356941485291746274,2513126368412195613,2157274940367100958,22766926625628283,16505254892672496095,2368944462599704067,382923744651371790,2171262915995260190,16077297279804776932,16069439451694041521,12817013663566007217,70683173093842428,1009019481362051551,2171511134339592674,16324174200178616293,8031977392807509825,16688965813385254260,4747427335039821808,8871511707936154174,12816963906161603301,2878052079438503690,2594117251143432677,9102456672745168370,4499629351048298975,16149415705369636869,18303162278190784033,5926176229991253253,16645509960018306272,135745765709778464,4660734045693411872,16455594546781347618,3220600460388309744,9138102625007390,2368442384863]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w148,w4,w2,w27,w41,w106,w239],[w240,w148,w4,w2,w27,w41,w106],[w201,w148,w4,w2,w27,w41,w106],[w32,w148,w25,w2,w27,w41,w106],[w148,w25,w144,w2,w27,w41,w106],[w148,w25,w4,w27,w41,w106,w110],[w119,w148,w25,w4,w27,w41,w106],[w148,w25,w4,w2,w27,w96,w41,w106],[w3,w25,w2,w339,w27,w41,w106],[w19,w3,w25,w2,w120,w41,w106],[w19,w178,w3,w25,w2,w41,w106],[w119,w19,w3,w25,w27,w41,w106],[w3,w237,w4,w2,w120,w41,w106],[w3,w4,w2,w120,w41,w245,w106],[w384,w3,w4,w2,w120,w41,w106],[w59,w3,w4,w2,w120,w41,w106],[w3,w238,w4,w2,w120,w41,w106],[w3,w4,w2,w120,w41,w106,w239],[w240,w3,w4,w2,w120,w41,w106],[w201,w3,w4,w2,w120,w41,w106],[w3,w25,w144,w2,w120,w41,w106],[w3,w25,w4,w120,w41,w106,w110],[w119,w3,w25,w4,w120,w41,w106],[w3,w25,w4,w2,w120,w96,w41,w106],[w137,w3,w25,w4,w2,w120,w41,w106],[w3,w4,w44,w2,w120,w41,w106],[w3,w4,w2,w120,w41,w39,w106],[w36,w3,w4,w2,w120,w41,w106],[w45,w3,w4,w2,w120,w41,w106],[w3,w4,w112,w2,w120,w41,w106],[w3,w4,w2,w120,w41,w106,w110],[w119,w3,w4,w2,w120,w41,w106],[w94,w3,w4,w2,w120,w41,w106],[w3,w4,w2,w120,w96,w41,w106],[w3,w4,w2,w120,w41,w106,w385],[w169,w3,w4,w2,w120,w41,w106],[w137,w3,w4,w2,w120,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 896 [12317594411586413122,12663630736034504932,156994726300606251,146209642000082690,12614062972108283376,568646583846374952,2157754469079588416,16451089559502865147,4468104359827538005,8448226036757186375,2370882364278316535,16316790001679589234,17447760794631544400,1027415679426501661,16304189691564245471,16297715551745082433,17357451591006953478,17429542015005454161,12619802402321117777,12907893904314932777,558973166917907139,16079199751943373378,1216647544372601553,2461203874146805550,16438717467881001191,1436000042805759493,15793597127006957121,8279812654610112350,2165059143248821534,2162823080364089577,2159163789312728581,17448040676107740285,1869240483321126173,2369028445812433376,2309451464879886815,8584439241054883442,16451906574683793698,1050434845168249242,2444276913909167332,2814231899274338162,16275803353412159346,17307303522060001856,2315481456766496285,2159232442154934751,12747195165371795294,16316011420431839725,2307019951285987008,2180272383634695182,8224911983781601759,8223832256935804174,16505172626104635871,16455060063222911523,16304207274084064033,10240607394931796673,4479025679964656866,10077889529856311775,2934291843331782834,2316301296985487538,5179666435616708900,8133259190208437746,11393528845062767108,17446518545940642850,10520938962877570333,2157752338746327614,16275743250141405358,1009418615107239499,6869434456431595013,4030971110109617671,2315941430664569344,16275743599228843506,17428687125859339935,2659288620361924160,8887024982764452731,8897738644620742658,5425433603292312036,12618595713027467970,12962571544251080269,4548057911535148610,2810332088062910498,3353812349420786958,2158043025006897394,6853900431084675774,4675299699293864162,8006821674691637822,2159790671919112898,13900687874517145983,2159802515604120802,7968822534700439967,16093628601993273856,4492355960842356096,16334307302507023904,10584232209695369936,3355784156531052606,10439377406694551042,31796841262669568,16172697906258510751,32]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w178,w3,w237,w4,w2,w41,w106],[w178,w59,w3,w4,w2,w41,w106],[w178,w3,w238,w4,w2,w41,w106],[w178,w3,w4,w2,w41,w106,w239],[w240,w178,w3,w4,w2,w41,w106],[w178,w201,w3,w4,w2,w41,w106],[w178,w3,w25,w144,w2,w41,w106],[w178,w3,w25,w4,w41,w106,w110],[w119,w178,w3,w25,w4,w41,w106],[w178,w3,w25,w4,w2,w96,w41,w106],[w178,w3,w4,w44,w2,w41,w106],[w45,w178,w3,w4,w2,w41,w106],[w178,w3,w4,w112,w2,w41,w106],[w178,w3,w4,w2,w41,w106,w110],[w119,w178,w3,w4,w2,w41,w106],[w94,w178,w3,w4,w2,w41,w106],[w178,w3,w4,w2,w96,w41,w106],[w169,w178,w3,w4,w2,w41,w106],[w25,w4,w243,w2,w27,w41,w106],[w71,w3,w25,w2,w27,w41,w106],[w3,w237,w4,w2,w27,w245,w106],[w386,w3,w4,w2,w27,w41,w106],[w137,w3,w237,w4,w2,w27,w106],[w244,w25,w4,w2,w27,w41,w106],[w3,w238,w4,w2,w27,w41,w245,w106],[w240,w3,w4,w2,w27,w41,w245,w106],[w3,w25,w144,w2,w27,w41,w245,w106],[w119,w3,w25,w4,w27,w41,w245,w106],[w3,w25,w4,w2,w27,w41,w246,w106],[w3,w25,w387,w2,w27,w41,w106],[w3,w25,w4,w2,w27,w41,w248],[w3,w25,w4,w2,w27,w41,w249],[w384,w59,w3,w4,w2,w27,w106],[w250,w25,w4,w2,w27,w41,w106],[w3,w25,w241,w4,w2,w27,w41,w106],[w119,w59,w3,w25,w4,w27,w41,w106],[w3,w241,w4,w2,w27,w41,w106],[w36,w59,w3,w4,w2,w27,w106],[w348,w3,w25,w2,w27,w41,w106],[w145,w3,w25,w4,w2,w27,w41,w106],[w3,w238,w4,w2,w27,w41,w239],[w201,w3,w238,w4,w2,w27,w41],[w348,w3,w238,w2,w27,w41,w106],[w342,w3,w238,w4,w27,w41,w106],[w3,w238,w4,w2,w388,w41,w106],[w389,w3,w238,w4,w2,w41,w106],[w252,w25,w4,w2,w27,w41,w106],[w3,w25,w144,w2,w27,w41,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 785 [5908809000524123762,4476615542304547040,2157826783483088096,16072908236600239311,153663144690873825,2670312606340620720,16491933295351840798,3454787724998811127,2659372410039894530,15784592119750045698,4647227878059664398,17450971033514336768,16072991988645306951,3983728748256753,2223409203690488034,17272398060785524260,13813380063059509794,16355908206171501103,16078486471522143379,14834901561654116081,135586148678238692,3310748279495347326,2876586309134443552,12682385103584484174,2442166937718115873,17428682343679594203,1955409821052182093,8578829662573047282,2427441171694477909,3440114257789647630,22031060749771806,5777540999698858466,14928953644031795419,16078486471941866699,16263026167390270210,7927146912688508421,6774291730929660130,2171544323040075639,8206136872274915808,2223439152078056478,2449974290118680055,17302302995958063684,16221597469350322221,354114341884507474,2368912296417223182,5638509078180388926,16437614035656430047,8578787913612135971,17592512260191870880,4271895002951744797,2442116541036961264,5626088978024308340,16988107762821890279,8583300060201229825,8482595012334047,2162268522658267879,15122937044498493666,209136037130145404,16297970710905676302,6043864493241540163,3314900964086178846,2158108507532837346,14924364917519810956,4087491148889777185,6125715729671786270,5035321276802069994,12961938581315773460,94591676325995245,2427926027266028320,11665016959252161562,16230480880215449378,1052960575198205808,8278028630138540263,1362090927510810903,14042317363032979246,16144913053028073963,12961997505048092194,31040810511134957]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w3,w25,w160,w2,w27,w41,w106],[w3,w25,w4,w2,w27,w96,w41,w239],[w3,w25,w4,w2,w27,w146,w41,w106],[w3,w25,w4,w2,w27,w146,w106],[w253,w3,w25,w4,w2,w27,w106],[w3,w25,w349,w2,w27,w41,w106],[w3,w25,w4,w2,w27,w242,w41,w106],[w240,w201,w3,w4,w2,w27,w41],[w255,w25,w4,w2,w27,w41,w106],[w201,w3,w25,w144,w2,w27,w41],[w119,w201,w3,w25,w4,w27,w41],[w201,w3,w25,w4,w2,w27,w96,w41],[w201,w255,w4,w2,w27,w41,w106],[w201,w3,w4,w112,w2,w27,w41],[w119,w201,w3,w4,w2,w27,w41],[w201,w3,w4,w2,w27,w96,w41],[w169,w201,w3,w4,w2,w27,w41],[w32,w3,w25,w44,w2,w27,w41,w106],[w32,w3,w25,w112,w2,w27,w41,w106],[w32,w3,w25,w27,w41,w106,w110],[w119,w32,w3,w25,w2,w27,w41,w106],[w119,w32,w3,w25,w27,w41,w106],[w32,w3,w25,w2,w27,w96,w41,w106],[w169,w32,w3,w25,w2,w27,w41,w106],[w3,w25,w144,w361,w27,w41,w106],[w342,w3,w25,w144,w27,w41,w106],[w25,w4,w2,w256,w27,w41,w106],[w257,w25,w4,w2,w27,w41,w106],[w119,w3,w25,w4,w27,w41,w39,w106],[w3,w25,w4,w2,w27,w41,w258,w106],[w3,w25,w4,w2,w27,w41,w259],[w3,w25,w4,w2,w27,w41,w260],[w261,w25,w4,w2,w27,w41,w106],[w3,w25,w4,w2,w162,w27,w41,w106],[w119,w45,w3,w25,w4,w27,w41,w106],[w108,w3,w25,w4,w2,w27,w41,w106],[w262,w25,w4,w2,w27,w41,w106],[w3,w25,w4,w2,w27,w96,w41,w110],[w3,w25,w4,w2,w27,w104,w41,w106],[w3,w25,w4,w2,w27,w104,w106],[w263,w3,w25,w4,w2,w27,w106],[w3,w25,w4,w27,w96,w41,w110],[w3,w25,w4,w2,w27,w107,w41,w106],[w264,w25,w4,w2,w27,w41,w106],[w94,w3,w25,w4,w2,w27,w96,w41],[w25,w4,w2,w27,w96,w41,w265,w106],[w25,w4,w2,w27,w41,w265,w106],[w3,w4,w2,w27,w96,w41,w202,w106],[w3,w4,w2,w27,w41,w202,w106],[w390,w3,w4,w2,w27,w96,w41,w106],[w390,w3,w4,w2,w27,w41,w106],[w3,w25,w4,w27,w96,w41,w99,w106],[w3,w25,w4,w27,w41,w99,w106],[w116,w3,w25,w4,w27,w96,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 906 [16433179972401578982,1315577885857471218,17704287912669220385,2174941610920243898,15791041695257238561,1019012262905622969,13669021138336816675,17428664767662210637,4675367811555599391,16099878151961447972,1018908758753821921,4477396894847590980,17014022223614071265,1203042880052761168,16434165516635135778,4624675983890242341,2171544322269372238,16243995545055405028,17902054526486523457,2442318632137819917,2158010319452769092,16429270276776427390,4472885929989910033,16232184805261239398,1027068236271580231,16276288394467739361,16217146633393860897,1007083892399681009,6124983652047707958,1004835479158385152,2182950544115768983,1005850378537796324,5444723452422467223,2201129113157836539,13310588393417996465,12628220932671800399,16068971389348304895,1362075997131209072,4800952578085095,2442940076660732642,1043113138607489806,2314327833073033952,1036368615782144782,16144924048141205991,10016643348747787810,1210938268078448114,16293464813015786532,1000325792439332272,16144876907668824670,15784590990452211232,2172388926132707358,2189279387298308608,16500659022368494048,2612336540896079360,206900729206545587,94834574946735170,383896795993649952,4751824402900280878,4903896506918166542,12622621803269501874,63646395083533822,1226134803848694451,16469932248605541412,1027931080826611233,4485833792108626655,4747038906520977634,16437610935607222126,15122989752074374691,16118433596911848946,16103173108202863216,6885473801652464240,1105621680948048424,16846843463937577205,1234016103132359472,2765738204849115314,1028494030780032542,17457093602908709600,8006822254900219728,15000912054546924255,16081794476623986962,9159749285605169922,135721529767756007,18190284284162494064,8133497613210079277,7286245733721707020,16434055329751003359,649365108308587543,1019236480091992612,4634502997614192,8137354588434129425,16831392128527364366,3343731267073589777,4688776851503570756,3292866076838465822,4585]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w116,w3,w25,w4,w27,w41,w106],[w3,w391,w4,w2,w27,w41,w106],[w392,w3,w4,w2,w27,w41,w106],[w3,w25,w393,w2,w27,w41,w106],[w266,w25,w4,w2,w27,w41,w106],[w3,w394,w4,w2,w27,w41,w106],[w3,w395,w4,w2,w27,w41,w106],[w3,w25,w267,w2,w27,w41,w106],[w3,w396,w4,w2,w27,w41,w106],[w3,w397,w4,w2,w27,w41,w106],[w3,w25,w4,w398,w27,w41,w106],[w3,w25,w4,w399,w27,w41,w106],[w400,w4,w2,w61,w27,w41,w106],[w400,w4,w2,w27,w41,w106,w401],[w400,w4,w2,w339,w27,w41,w106],[w119,w19,w400,w4,w27,w41,w106],[w400,w4,w112,w2,w27,w41,w106],[w119,w400,w4,w2,w27,w41,w106],[w3,w4,w2,w402,w27,w41,w106],[w19,w4,w2,w403,w27,w41,w106],[w404,w3,w4,w2,w27,w41,w106],[w137,w3,w4,w2,w61,w27,w106],[w19,w4,w2,w256,w27,w41,w106],[w19,w3,w4,w2,w27,w41,w259],[w19,w3,w4,w2,w27,w41,w260],[w19,w3,w4,w27,w96,w41,w110],[w3,w4,w2,w27,w41,w405,w106],[w19,w4,w2,w27,w41,w265,w106],[w124,w19,w3,w2,w27,w41,w106],[w116,w19,w3,w4,w27,w41,w106],[w3,w4,w2,w406,w27,w41,w106],[w407,w3,w4,w2,w27,w41,w106],[w19,w266,w4,w2,w27,w41,w106],[w408,w3,w4,w2,w27,w41,w106],[w19,w3,w4,w399,w27,w41,w106],[w168,w3,w34,w4,w2,w27,w41,w106],[w3,w34,w4,w2,w162,w27,w41,w106],[w3,w34,w160,w2,w27,w41,w106],[w3,w34,w4,w2,w27,w96,w41,w110],[w3,w34,w4,w2,w27,w104,w106],[w94,w3,w34,w4,w2,w27,w96,w41],[w169,w94,w3,w34,w4,w2,w27,w41],[w116,w3,w34,w4,w2,w27,w41,w106],[w3,w34,w4,w170,w2,w27,w41,w106],[w32,w3,w65,w2,w27,w41,w106],[w83,w32,w3,w112,w2,w27,w41,w106],[w83,w32,w3,w2,w27,w41,w106,w110],[w119,w83,w32,w3,w2,w27,w41,w106],[w83,w32,w94,w3,w2,w27,w41,w106],[w83,w32,w3,w2,w27,w96,w106],[w32,w71,w3,w2,w27,w41,w106],[w32,w168,w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 753 [17573611032433132002,2159794724459454385,17871091523136924063,2162538162250821553,10285096259511407991,207796779375007200,4476580114243707438,17297799395301019139,209136037180518173,15790152465280918030,1027069277684425947,16992330394829476066,13911620380417920545,15051724013459087849,16699098890512838891,16285049585317044752,16189950184225237953,16154027997700042403,16144951537792538481,1233424517490017345,3314952654299079396,4675299509193998370,1009340739343482916,1226352448828968454,2657473776847298086,16577209157010476562,16460275476359676656,5905941052869709411,1013556408917829137,6125142883846187605,3319752236852208865,1363481340324266227,3996346664182502734,5624997110873986528,16552227132306157795,3360496422077182197,2588374479445111008,16158376565799182366,2372201698624012561,1432248104347860482,16248426846016823358,14042505185601654785,17382506226173034009,2283879033151480201,16942279364124356123,1402833934370557458,8164590130449080382,16171880937960647726,12824878522255429136,4468100992539361297,17676925430823518433,13543978867368206011,65081677566581695,3319680957509919086,3315459666318729184,383053762187681809,13651611030121803856,13988485925766981150,1958576705717092842,136253825457841198,1154416865925003935,14402547961033666034,1056674242905374951,10430213613248250911,13867410201754147072,13028666599430761972,10453662927595542241,16153978518600146974,17303410941329858993,164]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w32,w3,w193,w2,w27,w41,w106],[w32,w3,w4,w2,w162,w27,w41,w106],[w32,w3,w160,w2,w27,w41,w106],[w32,w3,w4,w2,w27,w96,w41,w110],[w32,w3,w4,w2,w27,w104,w106],[w32,w3,w315,w2,w27,w41,w106],[w32,w94,w3,w4,w2,w27,w96,w41],[w169,w32,w94,w3,w4,w2,w27,w41],[w124,w32,w3,w2,w27,w41,w106],[w116,w32,w3,w4,w2,w27,w41,w106],[w32,w3,w267,w2,w27,w41,w106],[w32,w3,w4,w170,w2,w27,w41,w106],[w4,w409,w2,w27,w41,w106],[w4,w270,w112,w2,w27,w41,w106],[w4,w270,w2,w27,w41,w106,w110],[w119,w4,w270,w2,w27,w41,w106],[w94,w4,w270,w2,w27,w41,w106],[w4,w270,w2,w27,w96,w106],[w3,w4,w2,w410,w27,w41,w106],[w3,w4,w411,w2,w27,w41,w106],[w64,w3,w4,w2,w27,w96,w106],[w412,w3,w4,w2,w27,w41,w106],[w3,w413,w4,w2,w27,w41,w106],[w3,w82,w160,w2,w27,w41,w106],[w3,w82,w4,w2,w27,w96,w110],[w94,w3,w82,w4,w2,w27,w96],[w3,w4,w2,w414,w27,w41,w106],[w3,w4,w415,w2,w27,w41,w106],[w416,w3,w4,w2,w27,w41,w106],[w3,w4,w65,w2,w27,w96,w106],[w3,w4,w112,w2,w271,w41,w106],[w3,w4,w2,w271,w41,w106,w110],[w119,w3,w4,w2,w271,w41,w106],[w94,w3,w4,w2,w271,w41,w106],[w3,w4,w112,w2,w272,w41,w106],[w3,w4,w2,w272,w41,w106,w110],[w119,w3,w4,w2,w272,w41,w106],[w94,w3,w4,w2,w272,w41,w106],[w417,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w41,w274,w110],[w94,w3,w4,w2,w27,w41,w274],[w3,w4,w2,w418,w27,w41,w106],[w83,w348,w3,w2,w27,w41,w106],[w83,w94,w3,w4,w112,w2,w27,w41],[w83,w3,w4,w112,w2,w27,w41,w110],[w83,w3,w4,w112,w2,w27,w96,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 785 [306278249120284896,13039241524986111022,2384446400787529291,16442162252246093378,861734705399877376,10440507419613474448,7369178599829853428,3335887767735440100,16133284296712782052,11741467927783535457,281859923626586592,17982881512525270537,8578857154855809012,6781137773730362336,17136204781336924448,567903300064510031,2587634103621853726,1361810772284531022,2441248286830695135,1517995665572094514,135444307328758037,8467703615455458,2308342331263226641,4472167948917800990,1247829114427079951,4483025764170588687,3310449272382429584,16581692055383585105,2214646207763004931,9574668299202860768,135404859925192974,153159900394950160,8150991331298119184,16285295558250324254,16674422670258290194,2193781945646071312,1359838989785318113,6780931068778309044,17786632613684728048,7723143461002367277,17009829796240909793,17055379955993890320,16226999086494971633,3319692851316908465,6781030916599923797,12708625083420646171,12817282039309803745,16698429015630591207,12820817848054035441,14391169850606350564,12892328997524123882,5431673154548976314,16478929693623364683,1359888138862767107,10020144068257166519,12821380802243411790,13742937392072406196,12967195109383256254,5641689184485445259,12746507350604822784,12747074480252434102,17253232771006397371,12820541422561389488,13034657529908314604,1359874069615689962,2179995653021638216,16087115949573873216,4054934101445138,12715838486481072053,16998570710617309678,17761984707088350187,10251692685126005863,16459367178457848576,17505127961071413234,12821904361326255793,1093831692744792863,3310442941979382005,1154013813055152561,18059911392649084431,12964207579168980726,1040945537332717025,1884380917517938922,13920050626670494795,7020194]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w3,w4,w2,w27,w41,w419,w106],[w83,w3,w160,w2,w27,w41,w106],[w83,w3,w4,w2,w27,w96,w110],[w83,w3,w4,w2,w27,w104,w106],[w420,w3,w4,w2,w27,w41,w106],[w83,w3,w4,w2,w27,w107,w106],[w119,w83,w94,w3,w4,w2,w27,w41],[w421,w3,w4,w2,w27,w41,w106],[w83,w94,w3,w4,w2,w27,w96,w106],[w83,w94,w3,w4,w2,w27,w96],[w3,w4,w2,w27,w96,w275,w106],[w83,w3,w4,w2,w27,w96,w99,w106],[w83,w116,w3,w4,w2,w27,w96,w106],[w348,w3,w144,w2,w27,w41,w106],[w3,w238,w4,w361,w27,w41,w106],[w422,w144,w4,w2,w27,w41,w106],[w3,w4,w112,w361,w27,w41,w106],[w423,w144,w4,w2,w27,w41,w106],[w3,w315,w144,w2,w27,w41,w106],[w360,w342,w3,w4,w27,w41,w106],[w342,w3,w4,w112,w27,w41,w106],[w94,w342,w3,w4,w27,w41,w106],[w144,w4,w424,w2,w27,w41,w106],[w124,w3,w144,w2,w27,w41,w106],[w3,w341,w4,w2,w27,w425,w106],[w3,w426,w144,w2,w27,w41,w106],[w427,w180,w3,w4,w2,w27,w106],[w428,w144,w4,w2,w27,w41,w106],[w3,w429,w4,w2,w27,w41,w106],[w137,w180,w3,w4,w2,w27,w106],[w144,w4,w2,w256,w27,w41,w106],[w3,w4,w2,w430,w27,w41,w106],[w431,w3,w4,w2,w27,w41,w106],[w257,w144,w4,w2,w27,w41,w106],[w3,w432,w4,w2,w27,w41,w106],[w433,w3,w4,w2,w27,w41,w106],[w3,w74,w144,w2,w27,w41,w106],[w3,w4,w434,w2,w27,w41,w106],[w3,w435,w4,w2,w27,w41,w106],[w3,w144,w4,w2,w27,w41,w260],[w261,w144,w4,w2,w27,w41,w106],[w3,w4,w436,w2,w27,w41,w106],[w3,w437,w4,w2,w27,w41,w106],[w3,w193,w144,w2,w27,w41,w106],[w3,w144,w4,w2,w162,w27,w41],[w264,w144,w4,w2,w27,w41,w106],[w144,w4,w2,w27,w41,w265,w106],[w3,w4,w44,w2,w181,w41,w106],[w3,w4,w2,w181,w41,w39,w106],[w36,w3,w4,w2,w181,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 776 [1005968199740496667,12818371542104346359,17060834873073081089,8530353654365382515,1042041113012211982,16075354840015311583,4696821029750143762,2426196591015414980,1103659865161657010,17402154888562478581,14703110275082164237,12818314274364222412,1950377134828812986,11614203866288152350,12370035446888799003,2169379233788362267,16220588298935054817,16970392353360687537,16999735863894192673,2386359227268214299,2615226688480219871,16263028348344494930,2585542146251234853,13343917666416209966,17779669128134205974,16212412204690712589,1092138262915612895,157062018544774654,2467439917282132867,123883343284723581,13768312206798029595,157046452844896490,3319407385439252028,1011589945550125943,16704157644726870497,9291746327369601025,7926864356066750011,16306985723589230609,3310558172110331411,801098570679771426,1856293875657637131,1434130501908750862,5973829261375103006,2167048830634626581,16227082922477097703,3310427536469134851,3314896915528548658,16704157644726870753,17374362900687294465,16213062104178106043,3960336998917560,2162038845994049761,1513457403881915617,8710249007834627390,7932935579840405822,1255943412534612960,17150236757994235648,16149362914065514977,3367722760087281168,135389537315709184,2441301450189323246,2657543798269156882,16144859311118491154,4906028955217428,9011161773177819623,16226037216291512590,8349963365584344946,1040578951475830295,2022046902792393441,16216959726335879726,2166832721790492929,12538550564578989792,2443133391949914129,8943762827259421407,16879088854658576926,2163135327554903701,11809761940979720927,5918820995013039438,514218644780826277,45648735904]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w45,w3,w4,w2,w181,w41,w106],[w3,w4,w44,w2,w210,w41,w106],[w45,w3,w4,w2,w210,w41,w106],[w438,w3,w4,w2,w27,w41,w106],[w36,w3,w4,w2,w27,w185,w106],[w3,w4,w439,w2,w27,w41,w106],[w333,w4,w2,w256,w27,w41,w106],[w333,w71,w3,w2,w27,w41,w106],[w3,w4,w2,w27,w41,w440,w106],[w333,w257,w4,w2,w27,w41,w106],[w441,w3,w4,w2,w27,w41,w106],[w333,w3,w4,w2,w27,w41,w260],[w442,w3,w4,w2,w27,w41,w106],[w333,w261,w4,w2,w27,w41,w106],[w333,w3,w4,w2,w162,w27,w41],[w211,w3,w4,w112,w2,w27,w41],[w119,w211,w3,w4,w2,w27,w41],[w211,w3,w4,w2,w27,w96,w41],[w169,w211,w3,w4,w2,w27,w41],[w212,w3,w4,w2,w41,w106],[w3,w4,w56,w2,w343,w41,w106],[w3,w4,w2,w27,w443,w41,w106],[w3,w4,w56,w2,w162,w27,w41,w106],[w3,w160,w56,w2,w27,w41,w106],[w278,w3,w4,w2,w27,w41,w106],[w3,w4,w56,w2,w27,w96,w41,w110],[w3,w4,w56,w2,w27,w104,w106],[w3,w4,w2,w27,w279,w41,w106],[w94,w3,w4,w56,w2,w27,w96,w41],[w3,w4,w2,w27,w41,w444,w106],[w3,w4,w445,w2,w27,w41,w106],[w446,w4,w112,w2,w27,w41,w106],[w119,w446,w4,w2,w27,w41,w106],[w4,w2,w256,w27,w336,w41,w106],[w3,w4,w2,w27,w447,w41,w106],[w3,w4,w2,w27,w336,w41,w259],[w3,w4,w2,w27,w336,w41,w260],[w36,w3,w4,w2,w27,w187,w106],[w448,w3,w4,w2,w27,w41,w106],[w3,w4,w112,w2,w27,w187,w106],[w449,w3,w4,w112,w2,w27,w106],[w3,w4,w2,w27,w450,w41,w106],[w119,w3,w4,w2,w27,w187,w106],[w119,w449,w3,w4,w2,w27,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 629 [2228526354459916714,17705251989164215883,5623190445985862189,208767084541255244,11593459903708062912,63332015824495438,14917013910334267733,16216900067123072515,18060809655416720900,2843717523317329584,16155299032932937838,1022565665202114161,2187393124649628130,2206766157753393639,207744466610464224,13555275135397012191,16149378162481291294,12240909328822706453,2208857299994402878,4501042992100257877,282211684446044898,13371800793842311454,3367322542313370085,16288987061971301345,1963012955733437970,1288125279520284942,2166479583457450798,1306342966051332352,16541271120638011621,16479767310054563349,1215991339601108552,16457809101761155362,6782671856875197912,12834769526484003556,11686263633228985581,1954076124013268544,13970779851272086046,16081826507546060266,5404335131276028706,3089484857340452939,4502295631891718158,13396613560468484833,2442680398108304616,1009060364213562898,279555242529775665,16234916888228929120,13970288091204217045,2458426498694906340,279504712475270929,6773745900209693616,1017007432315839457,4469944676194115840,17357367941449985537,63435231922803245,13105807497765797435,16695378245655072999,18349161184868638227,5827955314528254721,16983376449086639781,1578711647609642518,16641133273687386289,12760361004267637521,13310583374715163112,483]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w213,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w187,w106,w385],[w137,w3,w4,w2,w27,w187,w106],[w4,w2,w27,w187,w280,w106],[w3,w4,w2,w27,w187,w106,w451],[w213,w3,w4,w2,w27,w187,w106],[w4,w2,w27,w336,w41,w265,w106],[w116,w3,w4,w27,w336,w41,w106],[w215,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w452,w41,w106],[w266,w4,w2,w27,w336,w41,w106],[w3,w4,w2,w27,w453,w41,w106],[w3,w4,w2,w27,w216,w41,w106],[w36,w3,w4,w2,w27,w344,w106],[w454,w3,w4,w2,w27,w41,w106],[w3,w4,w112,w2,w27,w217,w41],[w119,w3,w4,w2,w27,w217,w41],[w3,w4,w2,w27,w217,w96,w41],[w169,w3,w4,w2,w27,w217,w41],[w182,w3,w4,w2,w346,w41,w106],[w182,w4,w2,w256,w27,w41,w106],[w182,w257,w4,w2,w27,w41,w106],[w119,w182,w3,w4,w27,w41,w39,w106],[w182,w3,w4,w2,w27,w41,w258,w106],[w182,w3,w4,w2,w27,w41,w259],[w182,w3,w4,w2,w27,w41,w260],[w182,w261,w4,w2,w27,w41,w106],[w182,w3,w4,w2,w162,w27,w41,w106],[w182,w262,w4,w2,w27,w41,w106],[w182,w3,w160,w2,w27,w41,w106],[w182,w3,w4,w2,w27,w96,w41,w110],[w182,w3,w4,w2,w27,w104,w106],[w263,w182,w3,w4,w2,w27,w106],[w182,w264,w4,w2,w27,w41,w106],[w182,w94,w3,w4,w2,w27,w96,w41],[w3,w4,w2,w27,w41,w455,w106],[w182,w4,w2,w27,w41,w265,w106],[w182,w3,w4,w27,w41,w99,w106],[w116,w182,w3,w4,w27,w41,w106],[w3,w4,w2,w27,w456,w41,w106],[w457,w3,w4,w2,w27,w41,w106],[w182,w266,w4,w2,w27,w41,w106],[w458,w3,w4,w2,w27,w41,w106],[w459,w4,w112,w2,w27,w41,w106],[w119,w459,w4,w2,w27,w41,w106],[w3,w218,w44,w2,w27,w41,w106],[w3,w218,w112,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 637 [16226030696072752699,8583283857003847218,207447461863034675,1360226017008083310,1228920917056413726,9724928606732358624,4477386369226059283,1004552503972388654,6561278524091612760,4493278709589413790,1095467821362648847,3596474049701482983,1218626201530626784,6980313967228935966,3170790689723331557,1021241863615668526,4472849489427560849,6344995600378945792,2080723986584887630,1057569738293635358,16226096785520847569,16406615508904668821,16649545855328706308,10250721678206209557,16370145884148612667,2180271569851478259,16221538208983367905,4688779452527547460,8205445331784220974,17450872279061499547,1218524385052077073,5655146763398327566,16285031804270676193,3324184626760654338,4765108444726174182,2170981371527306818,16167394913551442432,12745750024812498450,1018632988145091565,1027384836985098724,2189560987414445643,1235130771366216162,3310747041706950882,10728750927515062194,16289029371736416814,4478517628798889473,4746844867749872868,2179991405830660638,5621094768562816233,11037794929275185385,16433235097551802596,17357440183037733265,11466972869257221645,15267745920798612258,10512542973296526826,1017814487766589518,6558083287150887145,1576932676709966894,2173525946212084657,2172492117009555712,16153959827164491697,1014408033550241309,156840677682875]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w119,w3,w218,w2,w27,w41,w106],[w3,w218,w2,w27,w96,w41,w106],[w169,w3,w218,w2,w27,w41,w106],[w3,w4,w2,w27,w41,w460,w106],[w461,w3,w4,w2,w27,w41,w106],[w71,w4,w2,w256,w27,w41,w106],[w4,w2,w256,w27,w347,w41,w106],[w4,w2,w256,w27,w41,w106,w462],[w168,w4,w2,w256,w27,w41,w106],[w463,w4,w2,w27,w41,w106],[w4,w112,w2,w256,w27,w41,w106],[w4,w2,w256,w27,w41,w106,w110],[w119,w4,w2,w256,w27,w41,w106],[w94,w4,w2,w256,w27,w41,w106],[w4,w2,w256,w27,w41,w106,w334],[w335,w4,w2,w256,w27,w41,w106],[w4,w2,w256,w27,w96,w106],[w71,w3,w4,w2,w27,w41,w106,w462],[w71,w168,w3,w4,w2,w27,w41,w106],[w71,w3,w4,w44,w2,w27,w39,w106],[w137,w71,w3,w4,w44,w2,w27,w106],[w464,w71,w4,w2,w27,w41,w106],[w3,w4,w2,w465,w27,w41,w106],[w71,w3,w4,w112,w2,w27,w41,w106],[w71,w3,w4,w2,w27,w41,w106,w110],[w119,w71,w3,w4,w2,w27,w41,w106],[w71,w94,w3,w4,w2,w27,w41,w106],[w71,w3,w4,w2,w27,w96,w106],[w137,w71,w3,w4,w2,w27,w106],[w3,w4,w2,w27,w347,w41,w106,w462],[w168,w3,w4,w2,w27,w347,w41,w106],[w137,w3,w4,w44,w2,w27,w347,w106],[w72,w3,w4,w2,w27,w41,w106,w462],[w72,w168,w3,w4,w2,w27,w41,w106],[w3,w4,w44,w2,w162,w27,w106],[w171,w3,w4,w2,w27,w41,w106],[w171,w3,w2,w27,w41,w106],[w3,w4,w327,w2,w27,w41,w110],[w94,w3,w4,w327,w2,w27,w41],[w52,w3,w4,w44,w2,w27,w106,w462],[w52,w168,w3,w4,w44,w2,w27,w106],[w3,w466,w4,w2,w27,w41,w106],[w168,w3,w4,w112,w2,w27,w41],[w119,w168,w3,w4,w2,w27,w41],[w281,w3,w4,w44,w2,w27,w106],[w281,w3,w4,w2,w27,w106],[w3,w4,w44,w2,w27,w258,w106],[w52,w3,w4,w44,w112,w2,w27,w106],[w3,w160,w4,w44,w2,w27,w41,w106],[w3,w160,w44,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 782 [16221678958787890794,8466169503808355,14803858840080100923,1288118583420650692,12889616597697749118,17469048812864481,5626649661480501985,207480047022378976,16365525659583373742,5620742070430965249,16150471449393684530,2454708306801540761,2318836905058381977,16213273328795979282,2175307508886675456,16623036275122648546,7926878165222305329,12066800206952333795,1225874038603846382,1153451679170826256,3665667395775721744,16212974189640097298,16298826126694231584,279786256066566928,6786277992591012384,2585085097622445675,1792487627787984974,2382410667577043246,2456117354353066001,3665734493408861744,2449975665780191506,3678897878855778321,17308180134245704208,3310231744648790829,2428046639959769171,4259027566685793794,16226999095088205870,2744347710642577776,17298732030899526306,7146639764991734557,16785239273911750659,3310747163849794066,3612786175097123699,12839229421394653979,16264524514294886833,279801570676399616,2315379214760676288,135584147501485714,137678939300700313,2177932305633455651,16937877785808892023,1234961791263695632,9452477150484590107,17501852511682367779,1024535342203773725,16126849178036736545,16230449350482729266,12889733202035470578,8134959048881225334,1288657512511957511,17501616377250897774,4504462746381849196,13020434576842953446,734895464933089540,9812889357853404688,2513340928607784678,2739066678981568018,16077329601077395559,2168273081223749682,2355488679031]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w285,w3,w4,w2,w27,w41,w106],[w3,w4,w44,w2,w225,w41,w106],[w188,w3,w4,w44,w2,w41,w106],[w3,w4,w44,w2,w27,w96,w110],[w119,w52,w3,w4,w44,w2,w27,w106],[w3,w4,w2,w27,w41,w286,w106],[w94,w3,w4,w44,w2,w27,w96],[w352,w3,w4,w44,w2,w27,w106],[w3,w4,w44,w2,w467,w27,w106],[w3,w4,w44,w2,w27,w468,w106],[w3,w4,w2,w27,w469,w41,w106],[w470,w3,w4,w2,w27,w41,w106],[w3,w4,w471,w2,w27,w41,w106],[w3,w4,w2,w472,w27,w41,w106],[w3,w4,w44,w2,w473,w27,w106],[w257,w4,w112,w2,w27,w41,w106],[w119,w257,w4,w2,w27,w41,w106],[w257,w4,w2,w27,w41,w106,w334],[w335,w257,w4,w2,w27,w41,w106],[w3,w74,w4,w112,w2,w27,w41,w106],[w119,w3,w74,w4,w2,w27,w41,w106],[w474,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w41,w475,w106],[w3,w4,w2,w27,w41,w476,w106],[w3,w4,w2,w477,w27,w41,w106],[w478,w3,w4,w2,w27,w41,w106],[w3,w387,w4,w2,w27,w96,w106],[w479,w3,w4,w2,w27,w41,w106],[w3,w4,w112,w2,w27,w41,w260],[w3,w4,w2,w27,w41,w260,w110],[w119,w3,w4,w2,w27,w41,w260],[w94,w3,w4,w2,w27,w41,w260],[w3,w4,w2,w27,w41,w260,w334],[w335,w3,w4,w2,w27,w41,w260],[w3,w435,w4,w2,w27,w41,w260],[w479,w3,w4,w2,w27,w41,w260],[w3,w4,w327,w2,w27,w41,w260],[w116,w3,w4,w2,w27,w41,w260],[w3,w4,w2,w27,w41,w260,w480],[w481,w3,w4,w2,w27,w41,w260],[w36,w3,w4,w2,w162,w27,w106],[w36,w108,w3,w4,w2,w27,w106],[w36,w3,w160,w4,w2,w27,w41,w106],[w36,w3,w160,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 700 [5777572994724095522,16221444763607055893,16595202893236080963,2803421365810609666,16699594938901410527,16294918389367553552,16223710641512385011,12817929225494539766,2469237112034976746,2169665054133084385,16301656382659059216,8299554751720402416,16217054537232996577,9876743914884620724,63417669810724376,1290512058311631262,13970832974717811790,3233635813834236135,16700448102686654494,16239456124626611732,8205963215945993891,1688865322177830567,207484514817958478,1216005030236015630,63435244870230046,535936061466076942,3319160821168606736,2213059744311940432,7930935569558857262,570407164980619776,8782158135537427376,16735001144645052942,1011305567175646720,1032135816289197756,4255342988584955360,9212097514165900770,16212974795579412141,135684331474396083,80839252181704466,15560235849757106433,16218638674953514481,5625576537123512833,1207563797843272251,16301691514940088832,4512608961208208913,1576346322441479648,63371649496571950,13568783693916660030,78496463283544382,16289834320774827536,17127438551177420547,8016067841533026306,17385070970644861423,17744991600378991661,2657637449396650455,1301555754228968204,1306345218553035598,16163096966393171758,16485391380749762081,4818589084343672320,3959204973904146,1305554480697337313,16298883491279593358,3310340633734182754,2778477316830266339,795798029579719746,2611544498147352337,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w36,w188,w3,w4,w2,w41,w106],[w36,w3,w4,w2,w27,w96,w110],[w36,w3,w4,w2,w27,w104,w106],[w36,w3,w4,w2,w27,w107,w106],[w119,w36,w94,w3,w4,w27,w41],[w36,w94,w3,w4,w2,w27,w96],[w36,w352,w3,w4,w2,w27,w106],[w3,w4,w2,w27,w41,w482,w106],[w36,w3,w4,w2,w27,w189,w106],[w483,w3,w4,w2,w27,w41,w106],[w36,w3,w4,w2,w184,w27,w106],[w3,w4,w2,w27,w96,w484,w106],[w124,w36,w3,w4,w2,w27,w96,w106],[w36,w3,w4,w2,w27,w96,w134,w106],[w261,w193,w4,w2,w27,w41,w106],[w261,w4,w2,w27,w485,w41,w106],[w261,w4,w2,w27,w41,w106,w173],[w261,w4,w2,w162,w27,w41,w106],[w486,w4,w2,w27,w41,w106],[w261,w4,w112,w2,w27,w41,w106],[w119,w261,w4,w2,w27,w41,w106],[w261,w4,w2,w27,w41,w106,w334],[w335,w261,w4,w2,w27,w41,w106],[w3,w193,w4,w2,w27,w41,w106,w173],[w3,w193,w4,w2,w162,w27,w41,w106],[w45,w3,w4,w2,w290,w41,w106],[w45,w291,w3,w4,w2,w41,w106],[w292,w193,w4,w2,w27,w41,w106],[w3,w193,w4,w2,w290,w41,w106],[w291,w3,w193,w4,w2,w41,w106],[w487,w3,w4,w2,w27,w41,w106],[w3,w193,w4,w112,w2,w27,w41,w106],[w119,w3,w193,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w485,w41,w106,w173],[w3,w4,w2,w162,w27,w485,w41,w106],[w3,w4,w488,w2,w27,w41,w106,w173],[w3,w4,w488,w2,w162,w27,w41,w106],[w3,w489,w4,w2,w27,w41,w106],[w490,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w162,w27,w41,w334],[w335,w3,w4,w2,w162,w27,w41],[w3,w4,w2,w27,w491,w41,w106],[w3,w4,w2,w492,w27,w41,w106],[w493,w3,w4,w2,w27,w41,w106],[w494,w3,w4,w2,w27,w41,w106],[w3,w4,w112,w2,w388,w41,w106],[w389,w3,w4,w112,w2,w41,w106],[w355,w3,w4,w112,w27,w41,w106],[w3,w4,w495,w2,w496,w41,w106],[w3,w4,w357,w112,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 727 [5919857611634709570,4630508631183023637,5625724852780524132,16222213377353331423,2509334165466255905,1202658882026004804,16289837740497055217,16224375017165561361,1009898261014687924,4688851947751411473,16224902782920089378,279520065993188280,207462454773420334,3449807968874155038,12732205074229540592,16239422686946725376,5902549013481254401,2607004870500232709,4474379204993081600,3539419058081231080,15491469878430543344,1005201980751086351,64339219826617939,16153921348824080686,2527118684953079370,690424179343024926,80558909684113698,63435942998745367,11385634285035251230,11432231392165060134,2760169391664398818,2729214703181046046,352608844860416030,16078697186526880078,12906773515337464386,5567258123060912156,5830354117644064526,14136229288927140068,13898229513447878217,17415911357161554148,16149375293710914605,4818691355524214320,8071264318808657486,16462877848859268976,8390735727842943409,342809407043244772,16461912143384233038,16433126026535792640,7209719724784070662,16212974789217775650,4912899121636766304,2348980219051791650,4819864259700272658,3477998606838079040,5652546596100640542,17968983586952344042,4892232385475766838,17575635225058160148,280434922186989878,11042346820085811710,13610104965464542957,4484228714444243685,16279831923684744941,5827955314742585267,12760072334590482357,13525120068504916203,1215991397385047595,16114127222156093361,8867050794056855362,60487426334]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w497,w498,w3,w4,w2,w41,w106],[w4,w112,w2,w499,w27,w41,w106],[w171,w3,w4,w112,w2,w27,w41,w106],[w171,w3,w112,w2,w27,w41,w106],[w116,w3,w4,w112,w27,w41,w106],[w3,w4,w112,w2,w288,w41,w106],[w500,w3,w4,w112,w2,w41,w106],[w3,w4,w327,w2,w27,w501,w106],[w3,w4,w399,w112,w27,w41,w106],[w502,w108,w3,w4,w2,w27,w106],[w503,w4,w112,w2,w27,w41,w106],[w3,w296,w4,w112,w2,w27,w41,w106],[w108,w94,w3,w4,w2,w27,w41],[w3,w296,w4,w2,w27,w41,w106],[w108,w3,w4,w2,w27,w41,w110],[w137,w108,w3,w4,w2,w27,w106],[w264,w4,w112,w2,w27,w41,w106],[w111,w3,w4,w112,w2,w27,w41],[w111,w3,w4,w2,w27,w41],[w4,w112,w2,w27,w307,w41,w106],[w351,w3,w112,w2,w27,w41,w106],[w3,w4,w2,w27,w504,w41,w106],[w505,w3,w4,w2,w27,w41,w106],[w352,w3,w4,w112,w2,w27,w41],[w3,w4,w506,w2,w27,w41,w106],[w507,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w508,w27,w41,w106],[w3,w4,w509,w2,w27,w41,w106],[w311,w4,w112,w2,w27,w41,w106],[w3,w4,w112,w27,w354,w41,w106],[w3,w4,w112,w377,w27,w41,w106],[w4,w112,w2,w27,w41,w265,w106],[w124,w3,w4,w112,w2,w27,w41,w106],[w3,w4,w112,w27,w41,w99,w106],[w3,w4,w112,w398,w27,w41,w106],[w510,w4,w2,w27,w41,w106],[w297,w160,w4,w2,w27,w41,w106],[w297,w160,w2,w27,w41,w106],[w3,w511,w160,w2,w27,w41,w106],[w3,w160,w2,w27,w151,w41,w106],[w153,w3,w160,w2,w27,w41,w106],[w512,w3,w160,w2,w27,w41,w106],[w3,w513,w160,w2,w27,w41,w106],[w3,w160,w2,w27,w41,w514,w106],[w515,w3,w160,w2,w27,w41,w106],[w516,w3,w160,w2,w27,w41,w106],[w3,w160,w2,w38,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 735 [12961847618478930865,8601351579026460903,1919135636210740458,16895005606449652283,12254613698623090876,16695373020842226913,5630603138581204496,17410392490712677137,1054143451132658989,17429217727941249803,1526140703192765229,7704101083689326050,17325311120620169762,521909449375379378,5900190509706998647,16086324606128031605,17325228952387457618,5971510382747967750,1037484195899973138,1576944772832958209,1018915549819574849,17502727691364602954,2181121389983557157,4950266529394646849,6830559104770947857,11913676123359918049,13478733828297833358,135827142099657054,1998388639133535904,13483244827367794270,12817612305443381534,1014683965938602465,11810608528776388219,16879134400529021230,16983379732645699219,5655199601442496016,7559948443396321761,13394038147706382011,12760870039647555815,8583337180520124900,13236365325616685802,7557508764614485771,7052793841335733963,4497372123986124942,32901916733398852,16586332416799682173,15125094428250804000,15409226513576701429,3311365281861082661,2603612947921269861,4892983271345102372,2384046683804581236,8511323174992209682,8422872920376925982,9038975561223704135,5971594179790106894,5037006851253539913,16102354669872300334,2193503906014971474,1245085069160895199,8423059573212196477,1218056003596000884,16231783527872558894,2188012633668718913,8639045778038084319,9880318034184366039,16705308905493828071,8133695428247236080,16671613051236068849,5971507418357318674,1289206077780452799,445282098918724638,4711573643838511963,1014486513391906292]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w3,w160,w2,w27,w41,w517,w106],[w52,w3,w160,w2,w27,w41,w106],[w518,w3,w160,w2,w27,w41,w106],[w4,w2,w27,w307,w41,w106,w110],[w351,w3,w2,w27,w41,w106,w110],[w47,w3,w4,w27,w41,w106,w110],[w519,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w104,w517,w106],[w3,w4,w2,w27,w41,w310,w110],[w3,w4,w2,w27,w41,w520,w106],[w3,w4,w2,w27,w41,w468,w110],[w3,w4,w2,w27,w41,w521,w106],[w52,w3,w4,w2,w27,w104,w106],[w311,w4,w2,w27,w41,w106,w110],[w4,w2,w27,w96,w41,w265,w110],[w124,w3,w4,w2,w27,w96,w41,w110],[w116,w3,w4,w2,w27,w41,w110],[w3,w4,w2,w27,w96,w41,w134,w110],[w138,w3,w4,w2,w27,w96,w41,w110],[w102,w3,w4,w2,w27,w96,w41],[w194,w3,w4,w2,w27,w41,w106],[w4,w2,w27,w104,w522,w106],[w194,w3,w4,w2,w27,w104,w106],[w3,w4,w2,w27,w104,w523,w106],[w524,w3,w4,w2,w27,w104,w106],[w525,w3,w4,w2,w27,w41,w106],[w94,w3,w4,w2,w27,w107,w41],[w3,w4,w2,w526,w27,w41,w106],[w119,w4,w2,w27,w307,w41,w106],[w119,w351,w3,w2,w27,w41,w106],[w119,w3,w4,w27,w371,w41,w106],[w119,w47,w3,w4,w27,w41,w106],[w119,w352,w3,w4,w2,w27,w41],[w3,w4,w2,w27,w41,w527,w106],[w528,w3,w4,w2,w27,w41,w106],[w119,w311,w4,w2,w27,w41,w106],[w264,w315,w4,w2,w27,w41,w106],[w264,w4,w2,w27,w529,w41,w106],[w264,w4,w329,w2,w27,w41,w106],[w94,w264,w4,w2,w27,w96,w41],[w169,w94,w264,w4,w2,w27,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 717 [16479206766564559735,3311007143029695954,17833765129286782774,6579272890286612161,12891378998061489950,4696816674575094756,4926392764505186110,3557468986464869952,16439878023879131617,4472107807534080257,1161386773832417348,19208555141874718,16429150497922036449,16237697673986452976,3321092537405595907,12889780299418513843,1218999830115684836,16479624172655258670,5668640688158531927,1013559571032796844,16221473422250730255,10512546142842043969,1050442757314438222,4750206031882005282,16217088501050383134,7124431735954336448,16915538059161420052,12695067976153636370,12890917185844390673,3313158048946461113,1842499648479223638,2171773363372305905,2238023010867028193,3094120476039044894,6582888397544652304,1279072827512492511,9668649927648436959,1950373582011773153,8281209188923168030,16262800398909929271,1842568849593933366,13034312409218671406,3580892968050897385,3310675351722408511,13957141654009682838,1960159980608500204,16263592591460912238,2175769749878858930,3322282418599049444,1945588507408740836,8583522369848956190,2808244720924440435,3310394117463289403,13816959964787368401,2232411128446653411,16550822149773833697,3340297613589213111,423689088748613553,16221679014634733072,18157156978828386309,16283884984255755233,13037552484733939633,18108476427073361121,18099438832382830926,13033792315840836065,6927633737371750632,13127413352213111326,2370914448371155172,3319872307666805774,7071748995665814016,5107379152464474134,2168117851485920827,16243101454996302699,499932728163446257,438754]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w530,w4,w2,w27,w41,w106],[w335,w264,w4,w2,w27,w41,w106],[w94,w3,w4,w2,w154,w41,w106],[w94,w314,w3,w4,w2,w41,w106],[w94,w3,w315,w4,w2,w27,w96,w41],[w316,w315,w4,w2,w27,w41,w106],[w3,w315,w4,w2,w154,w41,w106],[w314,w3,w315,w4,w2,w41,w106],[w3,w315,w4,w2,w27,w96,w41,w106],[w137,w3,w315,w4,w2,w27,w41,w106],[w94,w3,w4,w2,w27,w529,w96,w41],[w94,w3,w4,w531,w2,w27,w96,w41],[w94,w3,w4,w2,w27,w96,w532],[w94,w4,w2,w317,w27,w41,w106],[w318,w94,w3,w4,w2,w27,w41,w106],[w94,w3,w4,w329,w2,w27,w96],[w318,w3,w4,w2,w27,w41,w106],[w52,w3,w4,w329,w2,w27,w106],[w137,w3,w4,w329,w2,w27,w106],[w3,w4,w2,w27,w533,w41,w106],[w94,w4,w2,w27,w307,w41,w106],[w351,w94,w3,w2,w27,w41,w106],[w3,w4,w534,w2,w27,w41,w106],[w94,w3,w4,w2,w27,w41,w310],[w535,w3,w4,w2,w27,w41,w106],[w94,w3,w4,w2,w27,w41,w468],[w94,w311,w4,w2,w27,w41,w106],[w355,w94,w3,w4,w27,w41,w106],[w94,w3,w4,w357,w27,w41,w106],[w94,w4,w2,w27,w41,w265,w106],[w124,w94,w3,w4,w2,w27,w41,w106],[w116,w94,w3,w4,w27,w41,w106],[w94,w4,w2,w27,w96,w41,w265],[w124,w94,w3,w4,w2,w27,w96,w41],[w94,w3,w4,w27,w96,w41,w99],[w116,w94,w3,w4,w2,w27,w41],[w116,w94,w3,w4,w27,w96,w41],[w116,w94,w3,w4,w27,w41],[w94,w3,w4,w2,w27,w96,w41,w134],[w138,w94,w3,w4,w2,w27,w96,w41],[w94,w536,w3,w4,w2,w27,w41],[w94,w3,w4,w170,w2,w27,w41],[w94,w3,w4,w399,w27,w41,w106],[w4,w537,w2,w27,w41,w106],[w3,w4,w2,w27,w538,w41,w106],[w539,w47,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w540,w41,w106],[w3,w4,w541,w2,w27,w41,w106],[w542,w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 712 [18303445195873980011,16162938588902843906,3310675821464657428,16303679650280825526,3310678043905900096,5639846079831622358,3310970026143638016,7124455688761039846,17429526917939604989,16431152299602277933,14042802478974501376,16992712790548365798,4676775062993382977,135754632476377630,16303032721771143652,4684042684076531767,508660683148364226,12817872421182938146,351599474071236845,4472205285317951008,1257312513967907547,3310747644886131214,1670255891268821543,2176330603340829410,12682539088182407287,1955158801241288929,1963025942497648398,63646721700652062,2462978481767445217,1289174627303641632,4819189297620509822,16453075369776636238,5426393495628467732,5436092339735894846,16315997083280501534,16470194460075732545,1433286055708077588,3320530290895544366,2167045119698603628,1641211187328901444,2803121843247120430,7071749508760801586,3319765221011376934,16222547646512570939,17429329935849099270,4256216387176974125,482280082194489195,6876255660869096879,16073644408170473171,3665681740449324818,17374589329820319257,287687295271833996,4271433284220518203,16072810160802697019,16073523951722950816,16255511925119455266,2229558286345514481,1302123114825282271,1305779058988937790,11237306868450857490,3310408575078362895,11592020447069265904,16073711068373901072,18059961177379566768,1833773988752426797,3319683832421147182,1216075338893430283,16072804064632577569,287751117936258112,12759795861863842529,1023408993734629355,3319965181028909280,568612529069236964,5633932442457752545,16630070854467973041,351578103704052917]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w3,w4,w2,w543,w27,w41,w106],[w544,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w545,w27,w41,w106],[w546,w3,w4,w2,w27,w41,w106],[w547,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w548,w27,w41,w106],[w549,w3,w4,w2,w27,w41,w106],[w550,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w551,w106],[w552,w3,w4,w2,w27,w41,w106],[w3,w157,w2,w27,w41,w106],[w553,w3,w4,w2,w27,w41,w106],[w137,w3,w4,w2,w184,w27,w106],[w335,w4,w2,w27,w41,w265,w106],[w124,w4,w2,w27,w41,w265,w106],[w4,w2,w27,w41,w265,w99,w106],[w116,w4,w2,w27,w41,w265,w106],[w4,w2,w27,w41,w265,w134,w106],[w554,w4,w2,w27,w41,w106],[w4,w555,w2,w27,w41,w106],[w3,w4,w2,w103,w96,w41,w106],[w3,w4,w2,w133,w96,w41,w106],[w124,w3,w4,w2,w27,w41,w99,w106],[w124,w116,w3,w4,w2,w27,w41,w106],[w322,w124,w4,w2,w27,w41,w106],[w3,w4,w556,w2,w27,w41,w106],[w124,w3,w4,w2,w103,w41,w106],[w124,w3,w4,w2,w133,w41,w106],[w3,w234,w4,w2,w27,w96,w41,w106],[w3,w234,w4,w2,w27,w41,w106],[w116,w3,w4,w2,w27,w41,w134,w106],[w116,w138,w3,w4,w2,w27,w41,w106],[w319,w116,w4,w2,w27,w41,w106],[w3,w557,w4,w2,w27,w41,w106],[w558,w3,w4,w2,w27,w41,w106],[w3,w559,w4,w2,w27,w41,w106],[w560,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 685 [5972123280193818235,10238178261075709605,16625991168427105931,6819950537387740691,4472606791609630267,13249905642322264802,6918058025796112623,13107390128774832190,16214082380377228772,7553349188784941233,16216899857574912926,1153519786541770962,1288645692703072014,2160011308164113934,8367251460581811930,3320531086205023249,8498539887534940387,6778447614519271726,1009105391898726880,135422942548721889,16262798314238566878,2176047921176718833,16154427745682487008,11025119386823306736,13106443655153136353,1153503277977841891,1364222227185627150,4472324150420119598,8583914140669866719,135953504738193633,16077351354501895678,3315249032046194818,16222561826940455651,17950833767097623234,11664071307604653869,17963478124355576254,16813958265760089133,16162308604202053640,16149429950925169861,3310175698594775475,16144871667379920742,1316372367738515888,2387753405070246657,1157428575338595039,16156714173050876639,5201079096424730225,2169450921671527963,16299619630506450978,16311504785330254192,12819294226595570368,3170567238996571316,1979646984867407662,16263695515995390014,504938886914891856,12686961210682205955,296788361067066368,2454743471423386084,1154416872449864676,218866278291413787,3312839194054295569,2445088521411683223,2382976917289623808,8074456908577301426,2193782030424139607,16861510715541714657,1028199563319590503,16144877891721945173,7926878165222301233,11837]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w561,w4,w2,w27,w41,w106],[w562,w267,w4,w2,w27,w41,w106],[w563,w3,w4,w2,w27,w41,w106],[w3,w564,w4,w2,w27,w41,w106],[w565,w4,w170,w2,w27,w41,w106],[w566,w3,w4,w2,w27,w41,w106],[w3,w567,w4,w2,w27,w41,w106],[w568,w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 461) (nx := stop_x_6) (decHints stop_P 158 [3459841852727832125,1842005496781935278,469182557654737022,2458410013100281376,1959947706409931488,12745801011396551198,7070158979356042209,2382405320733418574,3614001120782903086,16246487308149115678,1216630991659864069,4497373605433304862,1504296207550530016,16252932396672017442,6164481]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((((((((((((((((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9) ++ stop_d_7_10) ++ stop_d_7_11) ++ stop_d_7_12) ++ stop_d_7_13) ++ stop_d_7_14) ++ stop_d_7_15) ++ stop_d_7_16) ++ stop_d_7_17) ++ stop_d_7_18) ++ stop_d_7_19) ++ stop_d_7_20) ++ stop_d_7_21) ++ stop_d_7_22) ++ stop_d_7_23) ++ stop_d_7_24) ++ stop_d_7_25) ++ stop_d_7_26)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16) stop_l_7_17) stop_l_7_18) stop_l_7_19) stop_l_7_20) stop_l_7_21) stop_l_7_22) stop_l_7_23) stop_l_7_24) stop_l_7_25) stop_l_7_26)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1093 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[w148,w4,w2,w27,w41,w106],[w8,w4,w2,w27,w41,w106],[w4,w2,w27,w41,w109,w106],[w114,w4,w2,w27,w41,w106],[w32,w22,w2,w27,w41,w106],[w22,w4,w44,w2,w27,w41,w106],[w45,w22,w4,w2,w27,w41,w106],[w22,w4,w112,w2,w27,w41,w106],[w22,w4,w2,w27,w41,w106,w110],[w119,w22,w4,w2,w27,w41,w106],[w94,w22,w4,w2,w27,w41,w106],[w22,w4,w2,w27,w96,w41,w106],[w169,w22,w4,w2,w27,w41,w106],[w14,w177,w4,w2,w27,w41,w106],[w177,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 724 [1107565406583118984,17446697017987755462,9585069480303726449,13827474190565238046,17316063487080326128,10114956529817964307,6854058890779217893,3338829944170992125,11362170089236978152,2197850106337898334,137414713737933647,17316311011659056389,19411762679637344,378273734947304783,16357344259427329326,16781530313293500032,14042345599190036171,13997735791623668199,9225561999389383717,2314437685955661614,9623945350849988546,9223916101306338622,6644435900882455055,10322020002064234831,2181691470411386302,4906377687324991736,2369405677313380832,4543606591225603360,18211817797045877536,7276941519797078836,13483349583154933308,12103757282840539835,14639997013292057074,17441980270420438987,8872860356247796609,16317089068707097423,15130611167120196848,9637736371442692011,15361635587161665116,1021523666459281634,4493647903673557476,208795929807182861,5718539932228397916,16558099056005670349,13844321113888807938,1047947127086130664,5718462029574765563,1018111624697931215,12952330448134676799,17791683508291978238,16946967026225548517,18112358342172176363,5472439101511429099,6655772180152996437,7747585548921603086,2370614697806656030,7714222102048286991,16315251937416204139,2442197901463838929,13861899728949552164,12895708044715584325,3350928172101282111,16283582857691958111,143829744380527336,17780002360206213824,17417758536892039035,17711900169109366898,373801804540493746,14188606415074778158,14262851539723628165,16558749629593415909,16731972523251526352,18299803071425332722,17502608729203986542,9358513586110128165,6919323498806918664,7349987558230982670,12538555738102097408,65370372209436040,6128816091303773702,502141033182717936,27419221493038]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w14,w4,w2,w27,w569,w41,w106],[w14,w570,w4,w2,w27,w41,w106],[w4,w2,w27,w41,w121,w106],[w128,w4,w2,w27,w41,w106],[w14,w4,w2,w27,w41,w106,w571],[w14,w572,w4,w2,w27,w41,w106],[w14,w25,w4,w2,w27,w41,w106],[w19,w14,w4,w2,w27,w41,w106],[w14,w34,w4,w2,w27,w41,w106],[w32,w14,w4,w2,w27,w41,w106],[w14,w82,w4,w2,w27,w41,w106],[w14,w144,w4,w2,w27,w41,w106],[w333,w14,w4,w2,w27,w41,w106],[w14,w4,w56,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 558 [143659921006552544,5651138266734280672,16577192153957912032,5755789374819966468,17861382048827080288,134837517005881384,14996415476985192459,134937079699329768,1233405760557736047,16781248399065206400,17355737032108854266,2197854469306212637,137391609232162751,16604355521502184143,14928901004931260041,14042228029208584643,2440781571555721697,9936663190423744097,9724975842383160878,16149460659453974758,1234599872196256277,15870157381232870120,8015845371219396126,3314902274086321925,8714559188240571893,2922627117054334704,15873622164840917391,16086537597348595214,9022867327798305,2462909168437621284,15881414465501142517,1009059204445562398,10308284078218223094,14404277393507146858,5971883948771380205,386711632771821072,503928192191442512,6908597458276250080,6124989699125675344,17933384658265895392,4960984262267363510,16167501413799034336,16168169858835406928,16216334166761990395,6989700137925705218,721102872751980252,10308987765621001663,2184274620773176857,13937779989268721920,16149027403574669549,207447413789431120,16270874089216919072,14938969656383118432,1016937333600814423,4529510841014403296,1287760121119506661,13843533773206855686,16167390696333530369,1009311955811295325,7926865781323743711,503398879]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w14,w4,w2,w27,w336,w41,w106],[w182,w14,w4,w2,w27,w41,w106],[w84,w14,w4,w2,w27,w41,w106],[w14,w4,w44,w2,w27,w41,w106],[w45,w14,w4,w2,w27,w41,w106],[w14,w4,w112,w2,w27,w41,w106],[w14,w4,w2,w27,w41,w106,w110],[w119,w14,w4,w2,w27,w41,w106],[w94,w14,w4,w2,w27,w41,w106],[w14,w4,w2,w38,w27,w41,w106],[w518,w14,w4,w2,w27,w41,w106],[w14,w4,w2,w345,w27,w41,w106],[w14,w4,w2,w27,w41,w106,w334]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 696 [13771562430757252688,9107375073561767534,17528537095849787871,4746528305570989085,16577277306634767957,11479922008410443776,16533873052457111121,2307407665831018603,17448070995392849182,2187006891920060969,16202876158885374671,16148956090539752690,6980544712207813872,10267959252948488928,17719472008246210334,5327772855061499933,16150496365319818703,7345668272782961907,1036411041771950529,17372247505828405736,1608311806625966201,17730109771054745614,7522701216819082525,16581839298956237838,3335479702480764553,3316502131449922534,15690367800350794154,13598098056151048673,2768795402668558588,2160042201891533154,214922650027426213,1306356963663347311,6850156545528938945,2388703897449319190,2070724980565107681,7421059663135642145,2180277436845061606,14722793977263795009,17430861713432680945,7367357094657222185,2158915140489755313,17424235502014490341,2157718322587507881,1036920589948689446,7052374117740059649,63548534151781395,14150836815777173020,4426897019240390881,13763528140580348477,8009122096890973438,17663057218688053533,2387490457418801112,1630040530704670193,1280744250066198286,1004555940056394731,6045545873209878049,7052462085412094182,7048078892483073638,3333263055601656942,1234568400908437478,16155359650084101023,14330716251584077297,433469309702835725,16221411288625668575,16196666030273883649,641062424146735151,6260096941965575504,5787090534655844398,2157477237771878368,16185079304380346614,63547238124625426,3238089360172246350,11578725379904496128,14114388871063134062,2028623086160794593,122926]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w364,w14,w4,w2,w27,w41,w106],[w335,w14,w4,w2,w27,w41,w106],[w14,w4,w2,w27,w96,w41,w106],[w169,w14,w4,w2,w27,w41,w106],[w25,w4,w2,w27,w41,w101,w106],[w19,w4,w2,w27,w41,w101,w106],[w34,w4,w2,w27,w41,w101,w106],[w32,w4,w2,w27,w41,w101,w106],[w82,w4,w2,w27,w41,w101,w106],[w131,w4,w2,w27,w41,w101,w106],[w131,w4,w2,w27,w41,w106],[w144,w4,w2,w27,w41,w101,w106],[w333,w4,w2,w27,w41,w101,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 663 [16156415108608696288,16149382078185988186,10254712114292908487,5827726450226040406,16069017536981987807,18325397228949012753,7950789712497729281,16733265767944020252,6894597002699939317,17378829245293219461,16183436738878701800,14920436567171463408,7036625865348083994,1272813428924554744,364797853856439199,9350853933755640366,16268102220891298862,6981086786359135744,2040378907988790812,9477852864536383502,1301573399763555038,6781345770656111694,16091363572552015240,9358204398328565889,9358231549528628994,16170207393066381876,12892101707042397680,11465774977994890025,16113489862160804317,9013040442366849,14695858569881616863,213953911413666018,153315875370639982,16851800877854527967,1374125862384717825,10511243235027967747,12797842209782226740,18347060124064014105,9880319106196242437,2157471912007668191,2184340240123752873,133170584401550833,71497826660863498,10511170636328796245,11664106429251264014,16157259589369863665,23929762566112601,3388675090724880469,11664074565157371395,8862486391728065269,1023951003382397408,16212974262684758784,3674993843505458690,287670930945097696,12258221071001182344,143558541555227483,17518583842752954851,9502817443684313117,3358992534401463054,2161061376162989392,2162584469538725866,12816966370333766917,1419160680209115570,8532299115073967,11328556386227445809,698145808071122718,12817063248706753806,5766135860871032854,10024433196820459806,16072955221352356609,2205544587612240305,12816973717476941301,12817017944412383676,359897858545084861,12619906756801207963,11204396094259589672,33985455390]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w4,w56,w2,w27,w41,w101,w106],[w4,w2,w27,w336,w41,w101,w106],[w182,w4,w2,w27,w41,w101,w106],[w84,w4,w2,w27,w41,w101,w106],[w4,w44,w2,w27,w41,w101,w106],[w45,w4,w2,w27,w41,w101,w106],[w4,w200,w2,w27,w41,w101,w106],[w4,w200,w2,w27,w41,w106],[w573,w4,w2,w27,w41,w101,w106],[w4,w112,w2,w27,w41,w101,w106],[w4,w2,w27,w41,w101,w106,w110],[w119,w4,w2,w27,w41,w101,w106],[w94,w4,w2,w27,w41,w101,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 845 [1011533448433700832,16104310150194508255,13970075892238385601,17365850880095493634,2159790550434515997,16086546905261080652,13969939431027529153,16536124852277878358,17357308499090889136,16158440947896091034,11172959126215873360,13470442294249124069,6409234430893293605,17964399050886107874,3315180161961487389,15998193307640586397,16184545086864829960,16193520254493466096,18221614746652450291,15122858911324982557,2416196833229480757,10805229523945340418,11026731493609812195,1023128040373413888,16370167808599917544,3521871521070124544,11172936098180501045,80081690531066083,1268045457687372670,16153875855268807139,3462761136820686997,16179496053525565919,16150571397895062327,17357888629968352563,3594501320374005021,9821851137109780558,18290949732332439603,15572882211372776733,15990344928069803997,12817206641742356959,15122859850440834518,16083214651127619389,16076757690224689105,16731947799743952065,17573572610141040433,2158879945236106781,2158224905804570478,1009056653497612446,1023760637609516531,17357887874291174960,1765661184252628509,16251360411588821026,17378974125130931714,134578000895746025,16109938344067199250,11664073156671436193,2418981996087352826,1199388653134655762,1378643214815325363,15776723099794469759,1052714342491864866,2373923793118771185,17369852776516886002,16077324274728231402,4248618109682916993,12802514477233403423,16840564496164068853,16840632324307492338,2157837826620496642,11240454645827445294,2716140801640836926,13182563441151948210,11172982014089057001,4511374402834199007,9921481225289988531,16112528071310040987,17575781996698385649,12815469786497617602,13295164517342990569,17199503983238918633,17374748682748539664,6556166946763321130,18022831428322663471,16222284620424822562,11178511459210616610,12820599260067258142,16839209497446953509,12846502676266069783,16623648401008892345,16077877643703423761,2437431542966858242,7709334810694323985,16121230738852617487,2387502703559450801,2085770129955807521,13831081790047223586,16078484185734146841,6930460445654521090,1548976039063388895,13847990695779835823,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w4,w2,w38,w27,w41,w101,w106],[w518,w4,w2,w27,w41,w101,w106],[w4,w2,w367,w27,w41,w101,w106],[w368,w4,w2,w27,w41,w101,w106],[w4,w2,w345,w27,w41,w101,w106],[w4,w2,w27,w41,w101,w106,w334],[w364,w4,w2,w27,w41,w101,w106],[w335,w4,w2,w27,w41,w101,w106],[w4,w2,w27,w96,w41,w101,w106],[w4,w2,w27,w96,w101,w106],[w169,w4,w2,w27,w41,w101,w106],[w137,w4,w2,w27,w101,w106],[w4,w2,w27,w41,w369,w101,w106],[w370,w4,w2,w27,w41,w101,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 621 [18306291217367422688,5624717616645070601,16149362909792567523,18302838952646729814,16164826805776278273,18304124225305251319,3463233126912811792,77369395006660638,221484531694110718,6582871901587170190,3310392686435107551,386148613333442625,1144007765281080656,17705253162463530545,16149398295982854189,16168254647414157711,16167392645593439731,16841175966848917009,1145425064710061568,2508261373812809377,10461283475973660478,6002905976610076645,5993772478916858591,3310392777702694958,16199779855800590529,2441089665097261143,16532321835438301214,16569075016744906232,16155834635269508611,16221493900459114064,6044242948221165457,1013348257614896046,16145960954999415519,16730364791082716722,3538017354926009905,9431454809765064179,1265262941649953566,16730362464618021599,9421299733748526641,16078115305171247998,12619354032450894993,2374842720233660663,12817031369668107763,10096492567462525367,7074578102210183647,6883925881907520223,16112647042940972853,16105485741281113858,13382185567689849122,9421427263716601337,3311005548027282190,3310396149251236786,2517761784653341650,4026236899766235363,16370049802317826062,10531351446994663553,10511158471639457337,194181716562272002,11164434130104350848,2157761531011927215,11212606342174579519,16388037271917503199,2456858611506082560,17578162818151192832,13771428323163046701,16357166081485496081,16392683601639055875,1009900530348265091,16366975983419600371,16717611753347952112,9082073809969935158,3668913079941890275,7929716201475508254,36841398504495394]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w148,w25,w4,w2,w27,w41,w106],[w19,w3,w25,w2,w27,w41,w106],[w3,w25,w4,w2,w120,w41,w106],[w3,w4,w2,w120,w41,w106],[w178,w3,w25,w4,w2,w41,w106],[w178,w3,w4,w2,w41,w106],[w3,w237,w25,w4,w2,w27,w41,w106],[w3,w237,w4,w2,w27,w41,w106],[w3,w25,w4,w2,w27,w41,w245,w106],[w384,w3,w25,w4,w2,w27,w41,w106],[w59,w3,w25,w4,w2,w27,w41,w106],[w59,w3,w4,w2,w27,w41,w106],[w3,w238,w25,w4,w2,w27,w41,w106],[w3,w238,w4,w2,w27,w41,w106],[w3,w25,w4,w2,w27,w41,w106,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 804 [16516386227560055269,446664505551613953,16285148322555178480,17654144471734812096,3310239885456413485,16200342805261709491,16082128728497512257,13997995925769756738,4818639243124273645,8686434688167363,2684953666061992164,4818660436052689631,6982061763108143655,7508308919190740862,4818701334849888158,2171036594275743609,2454819233154590251,11758328199027512033,584893891365173477,2369653053053597157,4818619891547128543,16077941788236767054,6004106591750529362,6076164787191078686,16079349162902176382,16078542459959060050,9358302276567849042,11902443524534828625,18253898277659038431,16502928459176076589,3904042958463577591,18314826103855014623,3665845631717228290,8715287984966910972,5675646595035823167,7124450393194684203,8515728991099035141,3310873800157310450,17645871086364928934,16078483997506385453,3342479259487644770,17504435168128732674,14119772054802415510,3310162643449162590,8277377718408109831,8277340631060655603,1019258785936499206,15784597162658045555,8578802617360543758,1019910156754581333,528660518966406647,1017846652297900767,2175487402276167911,15200462296392732216,136046092055662051,14587967395046089515,39703604884868590,4520689533932736802,8277367647457526240,17302845493354647116,5580768303801997101,9101619676966712031,2414737687853433567,1019926635637706242,5827917540674629635,16300829369176338437,2440984791412649456,1027628859880553742,16645337369219629662,2368686841841978882,1009334223299423728,2368744067751488228,9358231871908955104,16497861864785579508,9430260831425539568,9430307001828942869,35691602953495368,4481082654940418275,4382815630130209547,16429411600260697902,2162538412511272497,3312254950430662921,17829945459681163251,13219561236635039789,16318527359137284130,8602683491338084208,16345865365508420319,8223826967563611632,4674521588946563298,16858069896969908965,1427503503150235871,5878006136216523487,85897157950797077,16013689665876996353,1997083714211682162,3310675953288352289,16077328465495450628,17358022150902260626,15577381307464975917,10583218211235438236,16452181985435337252,7578980810312490018,2315563988856417778,36279007]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w240,w3,w25,w4,w2,w27,w41,w106],[w201,w3,w25,w4,w2,w27,w41,w106],[w201,w3,w4,w2,w27,w41,w106],[w32,w3,w25,w2,w27,w41,w106],[w3,w25,w144,w2,w27,w41,w106],[w3,w25,w4,w44,w2,w27,w41,w106],[w3,w25,w4,w2,w27,w41,w39,w106],[w36,w3,w25,w4,w2,w27,w41,w106],[w45,w3,w25,w4,w2,w27,w41,w106],[w3,w25,w4,w112,w2,w27,w41,w106],[w3,w25,w4,w2,w27,w41,w106,w110],[w3,w25,w4,w27,w41,w106,w110],[w119,w3,w25,w4,w2,w27,w41,w106],[w119,w3,w25,w4,w27,w41,w106],[w94,w3,w25,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 911 [4334619181257573346,10583177798450761959,8580533707037548075,2679068993426018530,12098689465353892071,1020005039795646690,16346146843722391783,13989272078412096080,12318156421215882793,15842293377949103134,11974491847183430628,16072835259756200513,4675555746712013970,17447124039275246110,12649115030398873514,1432374384003175402,1373615560409081536,3362768218737246943,12320021051477785199,11736149808340929886,13914367628041559058,17371688741623697734,16021061271603468845,3338872890525541675,3161063502303353711,17502470793800320811,3311405963809942061,16520516447540273034,1004525015564692980,7931417236497968658,9358266797964141023,13083765570968620539,3312240181432230064,9183648311194646341,16073604100572290065,16075061046275022482,2173864331180318370,13047225659688137045,2531636598368547090,3432551118017579038,7927723811497173586,3414536669755531154,17446641689383014018,7651051446351333165,2306409129092403938,16160074365006922766,17502226250070091345,4741520947065169197,17358014260781878858,2462112139262040877,383616084804128992,2895234041091469854,17357500982364078624,1018341413372447533,2801438177131110672,9570209902374385,16582816923994947810,10250439389961989616,16466354748381930050,5971542487201226225,11822230567470960204,7472280335946945764,5630559197656392146,4520218892965829595,3313438195788412850,2355578460400562455,9430293406835944946,2856090563071720491,10028935836693732382,5124887358112248034,1005084410590268916,3311522981166206596,2383038789362705637,16088002521823841582,14141938477672842642,12889110698975445737,156696758631718698,2198897846312971762,16081560989114647263,16735622403336693824,17601565837520431561,11244730277647533613,16844556451369131565,209921803701773016,16847599927937477532,3354121940528541227,9100718586912625,2441831565621179103,17455444241324491023,17920422051516887766,12769725844667757869,4192273055621390014,11109809368369073804,2428248545161687266,16773061547091538655,11242086113889937858,16097041489344913230,16086349954603475744,13961031637346942849,3314570943981914920,14017504357733233366,16077442325582574313,13312555740614412962,2360694406554175679,2462920401656882446,1099412869835056284,445278999487323721,1018115062338810084,2432752085386535908]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w3,w25,w4,w2,w27,w96,w41,w106],[w3,w25,w4,w2,w27,w41,w106,w385],[w169,w3,w25,w4,w2,w27,w41,w106],[w137,w3,w25,w4,w2,w27,w41,w106],[w19,w400,w4,w2,w27,w41,w106],[w400,w4,w2,w27,w41,w106],[w574,w3,w4,w2,w27,w41,w106],[w19,w3,w4,w2,w27,w41,w575,w106],[w19,w3,w4,w2,w61,w27,w41,w106],[w3,w4,w2,w61,w27,w41,w106],[w360,w3,w4,w2,w27,w41,w106],[w19,w3,w4,w2,w27,w41,w106,w401],[w19,w3,w4,w2,w339,w27,w41,w106],[w3,w4,w2,w339,w27,w41,w106],[w19,w3,w4,w44,w2,w27,w41,w106],[w36,w19,w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 792 [14972344701907378399,4759740902145134079,17564846877540884703,2368624022023717389,8443669721542430196,3310398811244211705,6642234143247905367,3617313828006276594,1012018187314168323,18163303869735543519,2306146404824965116,14041988080115396084,11289167408955928058,5787156504961266399,16293465912493793314,171944934974238208,2440989258374439518,4785220647398898,16158387719403127519,16355998467899788834,2531600431522421840,3312152219446226418,2530512550988276269,18292455165474625566,3310191038793589262,3310745963920884071,1021370298413228122,16088511672131643840,3316704510396466130,16171632354435870196,17357079800986718148,9596591226144958749,13199470111180074480,1360104684132176608,2184824204430548993,16573262369344380006,3310399151433715200,7909137458371028621,53722818408472478,16214416639627491814,1003685788041604546,15194982221201965141,4048227988902436972,4201502043485486,3332051154781647843,713502564615317197,75547504155887406,16212991725723182670,10232712716995129346,7481287559680493025,16575940295022875406,1289978244130803216,571607375345013471,1243803898516529438,3328214959250129635,16144559057510141496,14065552037384165778,3310395363544793319,2175538305805968381,15448805121753932511,16573499533819657824,12654658461879789104,1261282664553229921,7553345149422997831,2285779880721399054,3321622686422132286,16217022177389101798,15194976784409094338,4818636187753188969,13509526818848490440,16230519810769904609,7763001555075851201,16086361227492647182,18150950018170938656,3311206639425517853,13141758864040803460,1612543819413289755,1157446114068260784,5627987824770879075,16215654524180127976,1433866714036497509,16453089868022475790,7980907700626136592,17392340176824369182,16145754506135678509,1153450910901388896,1041994198802494]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w19,w3,w4,w112,w2,w27,w41,w106],[w19,w3,w4,w27,w41,w106,w110],[w119,w19,w3,w4,w2,w27,w41,w106],[w119,w19,w3,w4,w27,w41,w106],[w19,w3,w4,w2,w27,w96,w41,w106],[w19,w3,w4,w2,w27,w41,w106,w385],[w169,w19,w3,w4,w2,w27,w41,w106],[w137,w19,w3,w4,w2,w27,w41,w106],[w3,w34,w4,w44,w2,w27,w41,w106],[w45,w3,w34,w4,w2,w27,w41,w106],[w3,w34,w4,w112,w2,w27,w41,w106],[w3,w34,w4,w2,w27,w41,w106,w110],[w119,w3,w34,w4,w2,w27,w41,w106],[w94,w3,w34,w4,w2,w27,w41,w106],[w3,w34,w4,w2,w27,w96,w41,w106],[w169,w3,w34,w4,w2,w27,w41,w106],[w83,w32,w3,w2,w27,w41,w106],[w32,w3,w4,w44,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 781 [2436697794243661371,16265730247626375442,1228985779479788645,13496906898641861692,9294557289990250939,16620848833167764814,1244314423714833114,16086436698938009615,10096617098387191010,14784744104391610654,18125734017832833254,14921523019272447457,18126016608107806996,17566306911817439409,1081682012157001344,2368724823006668008,2285779883589892294,7065571571442126638,11424592537779875646,16722233207111530673,3535493936787305232,1239353431133708049,3331534509137138056,16074385368559313631,9092188544270474385,16347804280167660561,16214381516285750808,4474291191696592392,3319163795381763590,16221408273826386144,7354713658017911094,16577182755258240497,9502882542250818846,11028754877938458382,17294108313243180560,2081471237692923520,16073644380070502401,16987824145509129698,135405054279147536,16145687071610110224,8966106003160456723,16144978126679629838,2241460272741466658,12746328302463943152,15555502301611048449,139645733892391406,4486394762518061791,16694859499300364768,16983610479762979064,8867909895873161136,17791384708236226830,4733285071974309633,17599693801900744462,1926052881095371834,9127738722820035105,1009356080466046452,140160104390722020,139682250041979931,18099556913446715406,7605715920232270,1881937911739008027,16999699810029276811,17582598437483520529,7783417415825638401,14390156398556103742,5638760457081668838,17358049905755646827,14114368290964037377,16484197041032674818,1021206616768319488,16339253726114885856,3310175713358725560,1009055630858837791,5480319865403215387,3311343871136279870,1432228579460101231,2246923626416761553,12961361858401349104,17500774860385550818,16070530129433329159,3313227518146640114,232182561243717823,9817285414536248350,14042299448074310400,17419345973789721063,2237887557198899757,137656720978547185]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w32,w45,w3,w4,w2,w27,w41,w106],[w32,w3,w4,w112,w2,w27,w41,w106],[w32,w3,w4,w2,w27,w41,w106,w110],[w119,w32,w3,w4,w2,w27,w41,w106],[w32,w94,w3,w4,w2,w27,w41,w106],[w32,w3,w4,w2,w27,w96,w41,w106],[w169,w32,w3,w4,w2,w27,w41,w106],[w82,w4,w270,w2,w27,w41,w106],[w4,w270,w2,w27,w41,w106],[w3,w4,w2,w576,w27,w41,w106],[w64,w3,w4,w2,w27,w41,w106],[w3,w341,w4,w2,w27,w41,w106],[w577,w3,w4,w2,w27,w41,w106],[w3,w82,w4,w112,w2,w27,w41,w106],[w3,w82,w4,w2,w27,w41,w106,w110],[w119,w3,w82,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 692 [4487238958456898352,4912870399236702953,1049585369631159007,5700994194925023519,16694844820702626885,13479590416675302327,12748479025488113934,2161287116613810103,17575217980993600346,657097912632708909,4892229842234303632,2256554248282784078,13458214870248080353,4901076018808965876,17602867659459306207,16433091830022934589,5265255537818330113,12961675304660829151,6177736999733605103,17271609035632214160,10020222344694065936,13309737620184391563,17647560348550180344,7787273588597305133,4892810139770028574,1009057151501156654,22029831604821612,17633498265899793225,16482943673842944874,16167990784801313264,1021224214576763283,676651413107577824,11736099681965321278,17501470854194363915,17335621869232705325,63824472508932157,15267292798190151950,16076473388274418154,4509405314856106243,16149365057226089696,5624049113575847409,16145951256160891167,14546552525742933,1179908047663783987,287840050030829614,9247297478203555320,279170666559954718,16106285148121611774,16163947441255514131,3342480500710170756,17149901857435287008,793194300883611141,18305139904236949180,2162594096680722713,3332598729871164131,17357823921132289679,3328161098525524285,512856072513253312,1431878625476346849,9214504184374689285,7783309849879653905,14645166133305151953,12889584789912359697,16225972676012521399,17705251993638839634,16225674606531039293,12889771694228197713,3535344622002652340,7007022063192035345,5841186604719156497,2167108930161807697,14056017080519878064,3535327774791242216,1429248284473372251,10055181302419786892,18108430843086180091,17]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w94,w3,w82,w4,w2,w27,w41,w106],[w3,w82,w4,w2,w27,w96,w106],[w137,w3,w82,w4,w2,w27,w106],[w3,w4,w2,w578,w27,w41,w106],[w3,w4,w65,w2,w27,w41,w106],[w3,w4,w2,w271,w41,w106],[w3,w4,w2,w272,w41,w106],[w3,w4,w2,w27,w41,w274,w106],[w83,w3,w4,w112,w2,w27,w41,w106],[w83,w3,w4,w2,w27,w41,w106,w110],[w119,w83,w3,w4,w2,w27,w41,w106],[w83,w94,w3,w4,w2,w27,w41,w106],[w83,w3,w4,w2,w27,w96,w106],[w3,w238,w144,w4,w2,w27,w41,w106],[w3,w144,w4,w2,w361,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 727 [1225281538784026641,16214454961219383568,940432184965984548,1217180585564746465,16249337036167582750,16428126693511597616,3548259140589844722,12608986251272607203,4464441177909739747,1225228791196881265,13972433445920444681,837119168744393707,16611560631277854432,16575778588692111557,16721413578890832008,16169623668640702308,16196606991855917730,14407823353281564294,2731433304932615918,1431899155590681567,10160650992396041259,14705342453010006504,16527793803864463072,16230406893902659631,895750142546613215,13393919593992194158,4463388146897276898,12819569173149769506,18339186309490328034,3175047628544936961,5926158086308754401,8232000771296530785,14753881440448687617,1065978497939177756,4465915838200591183,2383144440259595138,13598545492919962571,4328559282037603835,11737437176704495420,4330478082315592671,16077510943450123278,16126489431622728227,16126196462202370595,12370054446144678176,13696536407852585249,12892895621603609268,12892893047077199642,2368661603844226241,12370032006337260217,14708243022510755373,4463316668680905695,918809968743730354,14926019660177261829,13604459903409994956,14705165316609851626,5821971374880516894,14709668925234146053,4899563115972190156,17923973238982044651,12908407230055575869,11677262949972234175,10095648554540076779,13816132384431328270,12984967487337319631,7740314134653592038,13165183972285002527,4773239921739709940,2584809660074078532,2165403153736066743,2584818156133469388,1039119911983570106,11690765482552647437,4464954322369896396,2251378592119512915,6812842185583693454,14190773074076840927,16095579461695472352,1953203431035358450,2584815030347772895,17668711834435058892,14753845272241005373,17831508047001682636,1348670742507004733,1016463174056480062,4474130593613910751,2178424883163358135,4463486681761985503,4950777105476882867,799127087652893665,20232478600023597]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w3,w4,w2,w361,w27,w41,w106],[w360,w3,w144,w4,w2,w27,w41,w106],[w342,w3,w144,w4,w2,w27,w41,w106],[w342,w3,w4,w2,w27,w41,w106],[w3,w341,w144,w4,w2,w27,w41,w106],[w3,w144,w4,w2,w27,w41,w425,w106],[w427,w3,w144,w4,w2,w27,w41,w106],[w180,w3,w144,w4,w2,w27,w41,w106],[w180,w3,w4,w2,w27,w41,w106],[w3,w144,w4,w44,w2,w27,w41,w106],[w3,w144,w4,w2,w27,w41,w39,w106],[w36,w3,w144,w4,w2,w27,w41,w106],[w45,w3,w144,w4,w2,w27,w41,w106],[w3,w144,w4,w112,w2,w27,w41,w106],[w94,w3,w144,w4,w2,w27,w41,w106],[w3,w144,w4,w2,w27,w96,w41,w106],[w137,w3,w144,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 773 [4496930425480073958,6968447605980508639,15221597081853373707,64793010401313510,4949849663170859238,1044329198428203537,8149249498220314901,1041142122222379294,5625531466606645606,13884792693763358228,13971212647455068904,17357164531785281048,1674810989661455421,9042405513196643039,10583201738824360159,1158287198268695488,13983104997182673680,16086508284301926190,71648913975538865,16072803103337746962,8349992644751594051,279590918291734007,16221528120967290743,4890647404687189760,1504235330114620949,17370630251210661934,9020168067406189629,229249142067749230,12682388536681577968,16246504843676229138,8469829574020609,383096530900423143,351568095140019470,689861782633577731,9020172683942171409,15361277081327566894,4126386935730943471,9150474291380137230,4485852343104227,17429793713710162329,17366422136524350525,1238791430354613309,1374112723827966943,1157722987295709486,5637115359720920382,2180831964603358736,1293727098608823824,17294351456709710304,6775068605938668861,17378843126294467297,519389463098500413,6043567976972419358,7926864356066910228,16081856250784055313,4463369670793344339,16506103018187592037,16214454958655665936,4293405936668684466,16215653431122185518,4484244023233863941,1233489735606059233,8867943766562780127,3737725885699177339,16214456060462435866,4297909528511426744,1360319913731872014,13033704641533263351,1253708384768676323,819114495842599903,13817575480582463758,4252870550751146723,11037778088614895089,3537719212195966912,13912819774211998433,16216911475943280879,6128839518210838020,4268851562778189568,792786495114121278,1892601534110425355,19655080075310]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w3,w4,w2,w208,w27,w41,w106],[w3,w4,w209,w2,w27,w41,w106],[w3,w4,w2,w181,w41,w106],[w3,w4,w2,w210,w41,w106],[w3,w4,w2,w27,w185,w41,w106],[w333,w3,w4,w44,w2,w27,w41,w106],[w333,w3,w4,w2,w27,w41,w39,w106],[w333,w36,w3,w4,w2,w27,w41,w106],[w333,w45,w3,w4,w2,w27,w41,w106],[w67,w3,w4,w2,w27,w41,w106],[w211,w3,w4,w2,w27,w41,w106],[w3,w4,w56,w2,w336,w41,w106],[w3,w4,w56,w44,w2,w27,w41,w106],[w45,w3,w4,w56,w2,w27,w41,w106],[w3,w4,w56,w112,w2,w27,w41,w106],[w3,w4,w56,w2,w27,w41,w106,w110]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 631 [4496930425479942886,16575496286932414943,7137753571845517500,1244314345812156430,18081144222156344843,16117008624968064777,2729375300076236064,11538401653551130544,16191824376371732659,14955985836237880225,16071656415028002391,4467100101218532435,16335084403877088245,1008298201211604467,5684121058662104802,4463067659667439147,16365530594989181718,1024690105499926466,18373664198834994741,2755626154371682312,374693854051169251,2455273253645270576,2531598182370898467,449779600000416062,17357469913658222626,17446641760282498621,16862974410877986365,282056747246479576,11808450327761212383,5765146286591720954,11592285096874209760,10826075299572473918,4463135542529231650,5830532307410673893,16150539409494576645,16861659789860593844,11759147176837127683,6571783248349117946,17341661486690246942,16554216141587420733,12892122728217103696,14797656562259570864,373244950267692010,3459673673353409390,63915701875990019,12965617997833842192,1577021925997483490,17231017838583553539,2158331570900180466,1166400095246147579,1294290048721870638,8349410956969864747,5647727098097100049,16335246201428414437,135422876292468328,8943595319742844046,1032980385480499230,16289031532371525856,4932531475446115841,4917373838358102094,424669469292250848,16986941966980659984,1013846142484525242,16078425762110229451,9266344245472867,2370087615017837083,4464725302350767678,2385424230138373223,4921908706560696110,16078328438619184704,146062584179]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w119,w3,w4,w56,w2,w27,w41,w106],[w94,w3,w4,w56,w2,w27,w41,w106],[w335,w3,w4,w56,w2,w41,w106],[w3,w4,w56,w2,w27,w96,w41,w106],[w169,w3,w4,w56,w2,w27,w41,w106],[w446,w4,w2,w27,w41,w106],[w3,w4,w44,w2,w27,w336,w41,w106],[w36,w3,w4,w2,w27,w336,w41,w106],[w3,w4,w112,w2,w27,w336,w41,w106],[w119,w3,w4,w2,w27,w336,w41,w106],[w3,w4,w2,w27,w187,w41,w106],[w3,w4,w2,w27,w187,w106],[w449,w3,w4,w2,w27,w106],[w3,w4,w2,w27,w343,w41,w106],[w3,w4,w2,w27,w336,w96,w41,w106],[w3,w4,w2,w27,w336,w41,w106,w385],[w169,w3,w4,w2,w27,w336,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 620 [154567498399724258,2427442462517514722,4538462784192573362,795767219528864034,495975380958830370,136417773254627872,16289028241656926436,16437612071387456611,1348798588211105315,4746563491567428961,3314877908939306321,343364966103036082,11385351382001142846,122085870766079497,4463349670774574640,8349429902139588871,12817282003971292664,16078499403619238369,64526080588000627,2729196925727152910,2410515562930851330,5902035828749508832,4463603805255362670,13972521571525195495,7151269327719600615,3355428487523342366,16227570335126998544,4471721486987944320,4463877674912263681,13971855135520907560,17306900125533995492,16595337183441733693,8867058199352467920,11926621492203282798,4463368651009850190,16767712269205299560,16251307360963309845,7194045489831143603,10022172393217449758,16255810960594690318,4746669018896154096,3873622585682124371,16365524753940735246,18325957444095570784,4288516522226279172,4432631710500511502,16734799956394506213,4464835511545020389,4464015381668689512,16504001637124011000,4464888288232435331,16122417457449031336,2185217646138382273,1253092949728059569,16514982413173063254,2203120289517936144,10440128513286540952,1049776508028633567,3183502412909470433,16073877872444617038,12544792237098210195,6777970079356948736,3318172019348308191,5841696556524106721,16239607905148131297,7583482415408164498,10961360828689469921,2202789145442430222,1847070227]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w137,w3,w4,w2,w27,w336,w41,w106],[w3,w4,w2,w27,w344,w41,w106],[w3,w4,w2,w27,w217,w41,w106],[w182,w84,w3,w4,w2,w41,w106],[w182,w3,w4,w44,w2,w27,w41,w106],[w182,w3,w4,w2,w27,w41,w39,w106],[w36,w182,w3,w4,w2,w27,w41,w106],[w182,w45,w3,w4,w2,w27,w41,w106],[w182,w3,w4,w112,w2,w27,w41,w106],[w182,w3,w4,w2,w27,w41,w106,w110],[w119,w182,w3,w4,w2,w27,w41,w106],[w182,w94,w3,w4,w2,w27,w41,w106],[w182,w3,w4,w2,w345,w41,w106],[w182,w3,w4,w2,w27,w96,w41,w106],[w182,w3,w4,w2,w27,w41,w106,w385],[w169,w182,w3,w4,w2,w27,w41,w106],[w137,w182,w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 711 [1362074240016276993,13971203991157685745,17573500985406259684,6778727608502718064,16383629482920638693,17573937526703193685,1022369776780151101,10255228073808028427,18328174800252912095,16081815588927766803,2226205078110411411,14501011419028262931,2827686986487422737,17316312522451472870,13470519640818379069,615277678368282854,16699877630266239326,13988435263820652321,1050105695101133543,16248426576554886114,16475315824727690752,3314829504421371394,16436517894869615076,12839201935481315858,400554306502467074,2440998277274985022,3324962603316519903,9889325484570710752,1009349135469383201,3355428073676743170,11808263282843620580,11808194790900960869,16695143084499476038,1013850540463927481,16078425762110229451,2171552722655361683,8876076996152533221,16081827681675397346,5668944097820166771,16468043096563269108,4806544639026850497,12267227671493997854,12836699485671202850,76088277207810594,1306581230507000363,17447139235539631793,16767528074979555645,8349513324930501394,17573627542620089895,7795276748242995773,6794561726191764526,6260764218903884002,4492850519583483179,6995797797196644831,16339180583862491873,16803943244842131347,1021412483389251762,14528511103555783375,5632893308953923810,12961238829577619857,16850849098165594513,1015808152606511377,12961115902366851296,279787328905289730,2170735991141040816,2443997891778179621,4477399162430373362,16921116777180139749,10655272687096468001,279787288943192797,1031852472130608642,1015527171015591392,1010143327150608608,1009107720444185775,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w459,w4,w2,w27,w41,w106],[w3,w218,w2,w27,w41,w106],[w3,w4,w2,w69,w27,w41,w106],[w3,w4,w2,w346,w27,w41,w106],[w84,w3,w4,w44,w2,w27,w41,w106],[w84,w3,w4,w112,w2,w27,w41,w106],[w119,w84,w3,w4,w2,w27,w41,w106],[w84,w3,w4,w2,w27,w96,w41,w106],[w169,w84,w3,w4,w2,w27,w41,w106],[w4,w44,w2,w256,w27,w41,w106],[w4,w2,w256,w27,w41,w106],[w71,w3,w4,w44,w2,w27,w41,w106],[w71,w3,w4,w2,w27,w41,w106],[w3,w4,w44,w2,w27,w347,w41,w106],[w72,w3,w4,w44,w2,w27,w41,w106],[w45,w3,w4,w44,w2,w27,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 703 [215658135525080619,13149171665608765928,16154657321482356194,945179641035865330,4463155065839956191,12339289700684923019,14645126250267796150,16163665919638124000,3320118318559605151,136126150278854880,18216829677110223536,1373020444633731853,798932297381194574,4472846922245090150,12903340910031102230,3461159112992168674,10033441290564059360,1009107245627022107,16153959827433197059,16081856251807428125,12746243652651824819,9817268550803258299,1014408033631019233,4286158718864805563,1292447209639632702,16607936179208318897,4467500121914938320,2170654060562217899,3459019867220426491,1205625426518458592,16357093479944367617,16406615509195849728,5497854036137000962,16221408475959269856,14258450428191510791,2162820404465238244,16069122733761560712,16212974137060166835,4463915181302431233,16179197260667696123,16072842455214465557,3585955186504249539,689200406269779726,612507017458953856,16073244675949138210,16179181920065683938,16352665071013608949,17959775338196166670,16094807289782804096,16068860961649194691,9999081380482320579,1009617449050563358,16083231796155048369,3329460908571443123,1949498033366507244,16126332474153492286,16559714105693420995,2162540934950829556,17019947547692637932,12733658685566220094,17502623396000513521,16559556738091962332,17500811046958268100,14295515240987545293,16077074358672062222,10174990413895430867,419924617709260032,14114054628745404163,1954136645421220656,15266936869187629230,3796702771966893879,1263703008608315742,3665963742713059618,2450098948516942085,17574116678458138777,3521853104787270973,16365670803523561758,1093878640177723602,2456119990221704762,41132035919808529]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w3,w4,w327,w2,w27,w41,w106],[w3,w4,w44,w2,w27,w41,w106,w462],[w168,w3,w4,w44,w2,w27,w41,w106],[w168,w3,w4,w2,w27,w41,w106],[w3,w4,w44,w2,w27,w39,w106],[w3,w4,w44,w112,w2,w27,w41,w106],[w3,w4,w44,w2,w27,w41,w106,w110],[w119,w3,w4,w44,w2,w27,w41,w106],[w94,w3,w4,w44,w2,w27,w41,w106],[w3,w4,w44,w2,w38,w27,w106],[w52,w3,w4,w44,w2,w27,w106],[w3,w4,w44,w2,w345,w27,w41,w106],[w3,w4,w44,w2,w27,w41,w106,w334],[w364,w3,w4,w44,w2,w27,w41,w106],[w335,w3,w4,w44,w2,w27,w41,w106],[w3,w4,w44,w2,w27,w96,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 796 [3823054904778235449,15266979746080513870,7933954011618860861,16381032416224023073,5627690648386874113,1022614249591002079,2433033544242434593,13564270133525746642,16075550350157947261,2107418620620315347,1382852622048026510,1017814882257593102,4040025949336690955,17095420283934859806,1950001730251857424,2169560600656731918,3536139205666344467,1140604712250503443,1591477264655000043,3595758371863863320,17504717020857188158,17095502685935583065,18090940109423579428,2454861379653332781,16073714573053600033,3535925038877316579,1175411115205989137,12889339632438492660,9096697775704638644,1234551337581961954,16077337979703059423,16103483988585358531,1734221077126033875,3322451149695404849,11028775506409491211,11402543477646983658,4495196901261321745,16087282152443850879,16419872332418532051,16450324587918459163,1013504400821186832,16014220851865773023,18320063974187407633,1013315287046500833,1842220947945390355,16077329162218604574,1235850168278066883,13308665938788474763,16419861505546002360,2371178261970382357,153672001647542578,16312285656547271321,17586013275047083505,1217180585027718461,1476636079700196849,10248172824769281521,16142306845963204511,7197084863952129585,4557068778271239821,10189632566061940365,873280413801635726,10168565076980066382,16442147403969983278,10179277816535596529,1226947232591437870,16207915062081811423,8948107109896085552,2454035334787101214,16873748715656097404,7973609807242230837,9361067082291143321,2535528965123025888,14186376415913566254,10277460701779722724,11474593088598319584,1263293311669572881,14526857438053253123,4508349717253329127,3976447783461623777,3914155215686983454,16262799751808745726,5634203122685518358,1361038034449064715,16362408535595564529,9350447962320]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w137,w3,w4,w44,w2,w27,w106],[w257,w4,w2,w27,w41,w106],[w3,w74,w4,w2,w27,w41,w106],[w3,w4,w112,w2,w27,w41,w39,w106],[w119,w3,w4,w2,w27,w41,w39,w106],[w3,w4,w2,w27,w41,w39,w106,w334],[w335,w3,w4,w2,w27,w41,w39,w106],[w3,w4,w2,w27,w41,w258,w106],[w3,w387,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w41,w259],[w3,w4,w2,w27,w41,w260,w106],[w3,w4,w2,w27,w41,w260],[w36,w45,w3,w4,w2,w27,w106],[w36,w3,w4,w112,w2,w27,w41,w106],[w36,w3,w4,w2,w27,w41,w106,w110],[w119,w36,w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 696 [10186727328772388840,16743833995936055779,4467223243135311638,17501025616425721965,1306238553025518909,16720752910394342930,17789330726315679937,4464756657149240381,17572882966187509258,17239199790251827308,143560947257622028,16209649060349484645,95666024346419376,306250131826794398,16581521682400589454,2302429137307909617,5617372244340512689,16590724126721305104,5617362716858581153,16590528881853075744,351106716845161969,13149967357488707168,5765146284773650719,16176553694844547552,16116747327962222100,5972140667818862448,16212977626417009632,1504465324871798785,5626657781435793486,17320817907647131148,1099968023350029101,17366056153804758944,1765719895885031997,437237387571062283,18338968433485437502,3467736798152494086,16155887339797762272,647958157499170992,877645595383038689,17501192558549436446,16192375999201033005,2197820655892946689,9430756288089824779,1341522941707411656,5616551913956929025,4463630478069530736,3392920526582243494,1802811045108979217,2513038299809580255,1165311759943536645,902978313970844895,17314983704406059038,5616235360790003245,9244269301230141680,1504079464979816222,149989886901898737,16608780603608995039,17502688988245483137,1288291626068099405,2437029186860409890,12758713215117934350,12961677547150634160,1577064163643035824,138052443901401601,2174315997984321808,1300999616701866598,1802811015147765266,2360139221905128945,8164447099714347038,73286924844929041,5616296688228982545,16213488216424178065,166328832233509121,16073628674214071824,2364123876403583764,795798006494269970,1234300954619469585,2516135692785816034]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w36,w94,w3,w4,w2,w27,w41,w106],[w36,w3,w4,w2,w38,w27,w106],[w36,w3,w4,w2,w27,w41,w106,w334],[w36,w335,w3,w4,w2,w27,w41,w106],[w36,w3,w4,w2,w27,w96,w106],[w45,w261,w4,w2,w27,w41,w106],[w261,w4,w2,w27,w41,w106],[w45,w3,w193,w4,w2,w27,w41,w106],[w3,w193,w4,w2,w27,w41,w106],[w45,w3,w4,w2,w27,w485,w41,w106],[w45,w3,w4,w488,w2,w27,w41,w106],[w328,w3,w4,w2,w27,w41,w106],[w45,w3,w4,w2,w27,w41,w106,w173],[w45,w3,w4,w2,w162,w27,w41,w106],[w3,w4,w2,w162,w27,w41,w106],[w45,w3,w4,w112,w2,w27,w41,w106],[w119,w45,w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 803 [2085771780527742754,12732768103908328482,13988181416233267744,7738910470402342928,13929060669260697902,269654252104651073,16168274369046119678,6044078424885042708,814590935708791008,8498294884931674638,16144876963316572718,5616527556458073768,1230131347016772098,4469663261192639744,2091041391349816833,2471896838164059360,8499384372055572497,16086441563399446814,16731521275603224068,9358700507297788080,16069175527570541678,1589227578472858660,15081975817160298849,13912218551590379265,7360253298199114720,16086347757432135486,9812843468610746404,5332576444438427878,16215524931038078510,71641079017168770,383896056903348959,16745970969231516639,3316551815712099825,16365674384923108575,16164278815821024752,16086324736302517808,5207255197502521124,1027160323712475934,16225988151002412255,16095393437609823809,17502449262234796852,9015630194758612253,16149570774697849055,3809769605102362435,8448180325119634181,16592496113597771956,15262081208099728592,3595032270601057004,4936875328830043136,5616238337413116384,3593905719454262130,16445515122638905102,1022564704119434801,6045040381767095441,17632522678821598176,4487520568520000333,16361891923284234720,5616241626819257217,11957869553575519955,3883332381473829606,10456856846559494430,1427891230669491732,3809779336704130429,1013841109580046105,117443468669708895,5616989362057743898,18162947966312178578,4194222553224512333,1217041990277674207,1873745103157159438,11957304807356665505,11961506934579281710,12889107133308723134,18162864731117908246,16123163811154623168,12808501239671226338,7196658287527402684,8349504431974297885,1282749575888887653,6485571685743596767,13597461421359303249,310169684167074076,4301586295394865457,1257434447300599054,16265730247625934047,2169047137946972003,724633208313801369,14001117769300446736,1744264746126004454,12785524024097344270,8876015531667165413,1761]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w45,w3,w4,w2,w345,w27,w41,w106],[w45,w3,w4,w2,w27,w41,w106,w334],[w364,w45,w3,w4,w2,w27,w41,w106],[w335,w45,w3,w4,w2,w27,w41,w106],[w3,w238,w4,w112,w2,w27,w41,w106],[w348,w3,w4,w112,w2,w27,w41,w106],[w348,w3,w4,w2,w27,w41,w106],[w3,w4,w495,w112,w2,w27,w41,w106],[w3,w4,w112,w2,w27,w496,w41,w106],[w497,w3,w4,w112,w2,w27,w41,w106],[w498,w3,w4,w112,w2,w27,w41,w106],[w3,w4,w327,w112,w2,w27,w41,w106],[w3,w4,w112,w2,w27,w41,w501,w106],[w502,w3,w4,w112,w2,w27,w41,w106],[w108,w3,w4,w112,w2,w27,w41,w106],[w108,w3,w4,w2,w27,w41,w106],[w94,w3,w4,w112,w2,w27,w41,w106],[w94,w3,w4,w112,w2,w27,w41],[w3,w4,w112,w2,w27,w41,w110]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 758 [16073749495178911761,1010306333325463876,10655655376548938721,5830422424803937817,11592459956939071213,17983980329894104570,17208791969151132749,17599508693318131361,16455591063420417101,6597281855362688435,5827989987000378430,16803793674579533585,5618607857469615825,1031853312591325666,5616288561409108889,12708629116348193028,16073661788400264163,12788908260693446979,4335328116779273723,8582102641695125790,8867902552054161851,4350103095635798542,16075333487731728188,8914892361497300866,9430384676748369575,2196357207149999055,11402101855519127303,3521714981674823903,14188081414139671526,14493673896524918259,8627522756943934403,13509593448243590378,12760916622074357671,1918942794342536683,4962890983699373870,16697744860732582840,4962820617262316193,16866506862209656760,11643016634411968441,2167612109202861594,4962820645883809403,8897756871140998682,11564042881356337898,13447749493403098784,16077327018351676919,13941756167447522116,12254809492285574643,17848080079395029217,16214451776827159629,16072970559852264945,16216967413823873364,1219546279333066481,16072961836779704736,1921595791077187924,17371244301202350718,351050593834444109,11646838188959212472,1005957710844334110,12762764897785536371,8876049582225487799,17955696743112883067,11033285419674268429,16073687153932054762,16380404941705844308,16357323939567952640,3476268799954399408,11470169618870066958,1648793658232651320,1503936404610199978,7299755657842856245,6115640015240367665,2386078952551550505,16312566857717190177,796594117474856549,1306358400827045041,7502907243922777662,4714787503178219486,11868305591905166303,16601761298485493242,18295491899388349205,17588496788152057373,11868305935502193213,18051920378514456058,5411328687376610637,648724]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w3,w4,w112,w2,w38,w27,w41,w106],[w3,w4,w112,w2,w27,w41,w517,w106],[w52,w3,w4,w112,w2,w27,w41,w106],[w518,w3,w4,w112,w2,w27,w41,w106],[w3,w4,w112,w2,w345,w27,w41,w106],[w335,w3,w4,w112,w2,w27,w41,w106],[w3,w4,w112,w2,w27,w96,w41,w106],[w137,w3,w4,w112,w2,w27,w41,w106],[w262,w4,w2,w27,w41,w106],[w3,w160,w4,w2,w27,w41,w106],[w3,w160,w2,w27,w41,w106],[w3,w4,w2,w38,w27,w41,w106,w110],[w3,w4,w2,w27,w41,w517,w106,w110],[w52,w3,w4,w2,w27,w41,w106,w110],[w518,w3,w4,w2,w27,w41,w106,w110],[w3,w4,w2,w225,w41,w106],[w188,w3,w4,w2,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 775 [6115626739403176891,13491727557079454061,1161386557628014523,12758808653582388721,12732205817981178603,16695091737433862416,12902585290152275124,5618153805980934887,5419604902194084646,5418097598736241227,12835746825102084987,16984311006428378092,17055433128679890721,17055958001975497248,1034152394972457904,13394795200397381307,1013569077739528012,16695354987255226235,8897756135355297813,16226041876592440033,16409916038213182800,1517996617674460695,16217104978372639569,6779963488890932726,12876264653168786962,1015672625148465639,16235049213239051487,1346594864821888945,16409796783066975166,17375482452588776950,11983506523520295402,1056534886895972731,1765713630349852947,1973947788254187825,9087058664956906993,6850257515301248571,2046005382275525818,12892252651820211982,4548069086068927667,1011934088245922763,16073628676713836784,16081935222456588628,7616395929208130916,7468058211024334342,9173281783228183016,3278189489671763943,8645875403643681871,15052805081650028350,8089004517167096290,3310943837127471171,1093795141565427033,4463316618065153581,12745994141059394913,1504003143126369504,9177785685419887430,11093183368946119399,17647213711375722367,5616117237219219757,8421510636125871895,8596798245543824884,7540115832272002571,2164937385227051999,18047295447721604319,17705254203977086797,6580574576921265997,5581331322127663134,1589225440759045966,1174898851755544049,1014707730247586145,1161386773832417348,13453073172676012737,5425596537171667658,16478920690889330348,12334985553546111664,16912341170919525166,5417321215647756529,2175507676946292555,16442267516300889771,4057164100280576695,5210088912204013227,4486406243013538276,17014333585777915103,1057028577314287168,18167255550584704500,6981906004125305793,13839936456275734188,4515999992166486506,12398892794514418689,16226095627778777358,3521601788316868913,17575632758969856745,5756362187373244189,16335084395752734192,6868516157911064757,17167141374391164405,6462692740598]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w3,w4,w2,w27,w96,w41,w110],[w3,w4,w2,w27,w104,w41,w106],[w3,w4,w2,w27,w104,w106],[w263,w3,w4,w2,w27,w106],[w3,w349,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w107,w41,w106],[w119,w94,w3,w4,w2,w27,w41],[w119,w3,w4,w2,w38,w27,w41,w106],[w119,w3,w4,w2,w27,w41,w517,w106],[w119,w52,w3,w4,w2,w27,w41,w106],[w119,w518,w3,w4,w2,w27,w41,w106],[w94,w264,w4,w2,w27,w41,w106],[w264,w4,w2,w27,w41,w106],[w94,w3,w315,w4,w2,w27,w41,w106],[w3,w315,w4,w2,w27,w41,w106],[w94,w3,w4,w2,w27,w529,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 787 [17172471484865466591,8668853062642674162,17428806441756414175,18064746295534620153,16091630723837061933,17388664259722932722,8159943429934341968,16086307147387743147,18248006357600901235,1296541848453832465,5616282583858484447,800157153645354920,4038326854149791614,7940235229212331822,16406364899169865208,12761990641248177648,17502070406193034209,1954011602051003192,16084093903266058649,3328218618559412756,16191343930123519199,1007169343249576031,4500518737301941877,12889106923210573023,16084873194094786156,18412086612289188611,11808272694374173496,17518452150762431338,891162083844884813,3312089791734483966,4464758145169778395,10137219091612612282,3521592935884402911,13036285809456444394,2200854211052966112,10114534118218871047,9201048368418820831,3329533075879591447,4066245108522958671,16095371326822167822,5616836681625837490,12817441503441052457,17573910997279775121,16373203625829445965,16095970486917464912,17789418905704229972,18007086690852026701,3737777814001614621,5410724542847266371,16073631710455946004,18103930571770107028,6582378048089285115,13815006191679520091,10727311799623437823,2287747116003356951,1781618813386296094,12819698318995000078,17920155567325770222,5686654945911875917,5418097597779951243,18428642886506033935,13977929556405792304,13527721598638811934,18099662630257624411,18091558862645760286,17433347221963726843,13976008832248909629,10016304712806108923,10727414175053320590,10024470611231827388,2200868308686922123,16573499863855576033,16638916008242400752,8040296842043385344,18007282413967068662,2454861199318771333,2384293924542767844,1271386259105640722,17298300136533413368,13881569556975455277,5616525763611156481,5616483253040039589,1021636376218691642,16577258635020480735,17590605918468196800,11880230031108203703,16289841002554789444,1004908156418925634,16086309795251842755,17576477180457839664,2165402822457220935,5932800151541383782,4620767033952980468,4463877392520002595,4747039421130214720,5135245538861662750,11880252456874484295,3345064216458366507,3332912498424554982,2603891397738545634,749002542]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w94,w3,w4,w531,w2,w27,w41,w106],[w94,w3,w4,w2,w27,w41,w532,w106],[w94,w3,w4,w329,w2,w27,w41,w106],[w3,w4,w329,w2,w27,w41,w106],[w94,w3,w4,w2,w38,w27,w41,w106],[w94,w3,w4,w2,w27,w41,w517,w106],[w52,w94,w3,w4,w2,w27,w41,w106],[w518,w94,w3,w4,w2,w27,w41,w106],[w94,w3,w4,w2,w345,w27,w41,w106],[w335,w94,w3,w4,w2,w27,w41,w106],[w94,w3,w4,w2,w27,w96,w41,w106],[w94,w3,w4,w2,w27,w96,w41],[w169,w94,w3,w4,w2,w27,w41],[w137,w94,w3,w4,w2,w27,w41,w106],[w4,w2,w27,w307,w41,w106],[w351,w3,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 827 [3343146763428036834,4476828778924237028,5618489099589226054,16285034678518407898,6994950120569704960,7380110637409939938,5616799222580777505,2355630752452960746,16290103753801260830,7353836347709251840,1289756801733091937,5425480839721776142,1202708551792922852,17501851385861313630,2158600057971204885,1311439530285261670,1217716897929683377,1022385491530812976,3319402930613333311,16361896387208409315,16453075368250396145,4891820460806405,1310056091757708004,4671431149747614943,3320350413332106740,5641689184753888788,17632916244541412096,5650626016554224461,1038997872056147564,13020640231742663441,309258395421421744,12747077985709549124,6065904200325349600,12987059657613811269,16483725373044629067,7054537049440839344,6981912807357500174,7786166171229433452,1013563640836410190,5840608933275855980,4611990657522753093,1025464209229759828,16274687376293249249,1248307497168409669,1037770480324340779,5625247442315201355,16509657364855840620,13898405783102730256,1045364026078271174,1016305943611237391,3679723573417676953,4301765454844758033,1027088668381470510,16087389692780097009,1202656071587545284,16191532597010044446,823614132926565136,4680282009029774907,1012019424482287857,16073868573365915121,17370634309955259140,1088549432664517197,1133203842588209892,3311240904866395108,14041975427552173920,16132162089704812817,17565410603875497219,3737824325214794208,17374223116098854678,6651237534723542589,17572783496604599519,17925697684460400914,2164843198937144397,845636578536244447,16078442541743345470,2387201419927232352,6858689822271105809,17730105068645387762,17370963162680360766,16084058464898201101,1303430014402688515,4544414467163373074,16880650542284662461,11868306409067189857,4718085574758190,12713933392100173023,7726788600812081894,7716555945943984913,17872814582361273313,8421684359020993613,3125083302841110012,15208075880036034590,16086526976002744110,224664648963456258,10727529567399239472,13568947160567286]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w3,w4,w2,w27,w371,w41,w106],[w47,w3,w4,w2,w27,w41,w106],[w352,w3,w4,w2,w27,w41,w106],[w3,w4,w579,w2,w27,w41,w106],[w580,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w41,w310,w106],[w3,w4,w2,w581,w27,w41,w106],[w3,w4,w80,w2,w27,w41,w106],[w3,w4,w2,w27,w41,w468,w106],[w311,w4,w2,w27,w41,w106],[w3,w4,w2,w582,w27,w41,w106],[w3,w4,w583,w2,w27,w41,w106],[w3,w4,w2,w27,w584,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 403 [7387282566877486688,7353813229592511199,7846034056828382819,7981749692442502486,5684402487191538446,16335462821246518495,454284339283439647,4479688882757767345,3521733673373020383,13037411709649548270,5616291161480122338,16234961061035241959,5616373750408875506,16334869544048877830,1005114929094460212,4535984627317157619,503887826397294783,17374347360741572081,16334865450637792845,14879910645057262390,12837033491229130725,16730400020262685472,9245861097781927459,7193619757662266974,4503722660173440302,18339754368398414561,1325429579297318149,1751320907258060566,5755827807153610513,16338470445082634368,7269569451727413503,6967321911956500102,2165244638620148406,5616655593963175144,12857018213176750678,16196600888540693218,18314738900291078278,7268548013327251468,5616294501919168021,16784400259255046456,16718204441743740943,14505521025374375409,16509776105046848735,16508505219498581512,636379591990459909,16537303938817329934,16144153449504308738,3449808003243265520,12487901647879544400,16144895177388856288,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w3,w4,w2,w27,w354,w41,w106],[w355,w3,w4,w2,w27,w41,w106],[w585,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w345,w27,w96,w41,w106],[w3,w4,w227,w2,w27,w41,w106],[w228,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w189,w41,w106],[w3,w4,w2,w375,w27,w41,w106],[w3,w4,w356,w2,w27,w41,w106],[w3,w4,w2,w27,w376,w41,w106],[w3,w4,w2,w377,w27,w41,w106],[w3,w4,w357,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 435 [16638018815332654688,6801863562919994964,7268640507709816363,3919788323856133735,16596018099160601823,13105546242674811056,7012440099762741218,5621633575996952753,16159160684666380767,16335928317609848307,1676710225631055983,207533004924706574,3674993843560646686,136055781534677728,1009337921861392382,14344773153065037371,16179232289895350500,1156883047283428913,8205279238016806405,3610477705518071377,4513703443633406474,6354129239526415883,6776563828724729854,16527763212273084645,2167890631246897247,7951164400442669285,16360731191174835699,166056921010140000,3345014195575139859,3311243609521972779,819198490767386289,796681799619980043,1005396395451886414,4473215669124443668,18314818157673190111,16336210283865322001,3317866681955204771,16163665936817992928,2162626533931429363,16190510892474958563,17574600791822863962,3345564154275946797,5616804938809098213,16573499728702203526,2167891022083678896,3311242244655161317,1373615560435164657,17501338151816992272,5643550528058266701,481]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w3,w4,w2,w184,w27,w41,w106],[w335,w3,w4,w2,w27,w96,w41,w106],[w137,w335,w3,w4,w2,w27,w41,w106],[w4,w2,w27,w96,w41,w265,w106],[w4,w2,w27,w41,w265,w106],[w124,w3,w4,w2,w27,w96,w41,w106],[w124,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w96,w41,w99,w106],[w3,w4,w2,w27,w41,w99,w106],[w116,w3,w4,w2,w27,w96,w41,w106],[w116,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w96,w41,w134,w106],[w138,w3,w4,w2,w27,w96,w41,w106],[w3,w393,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 804 [12562846021628852453,5616939688620085731,3613258121837097965,16513308066066617057,16239465959010545207,1765658710476251841,16491933599443714097,10386109504042546096,3103510970636315662,16509636243228594665,16225062144052387328,15338997813881163266,16146018122909876511,77338406968905236,9503472958820115246,1268045457687372558,4482177701446475571,1694724626188218600,238213537194593777,3594086783140825059,4336391273607999262,26544374828379632,10655235909291859848,9720139286597746161,18108404252801294110,4316715970899588832,13169333512606063390,1016545014137861043,17276339241986090207,1024694118656229377,17513975643223745759,17276685697124880941,11407039174007698226,16087506519385105631,14699835062620125316,13712884593489556428,13241391538958909663,17798714893526591329,12749213289785187917,16104586523368735538,16303276491216708160,17277182838749408755,14340551031375408625,17277008696345116623,14746559735946835713,3474253531702419404,12890673423099622320,1577212243964289971,1485710637740600824,4147835040735704031,5498321067312210190,1238241515558487217,1228087753427772190,7143517830401437280,7620898909875758398,1102806085461468190,4464862615705755236,16624560797304022539,12255752951912180497,7506961830578447121,3310576811504962318,16384343491634856300,4287726671318057233,4268073576372091455,3310452639632777519,1954472413250916780,2175486071223694303,16077654894035465185,4561571245596742388,16942396859969929519,5931524602641833745,5616271529381409537,3425006543069451928,12042048027631219425,2657457216410607919,18095338155767743199,1954421766996582189,2971796453742210027,16074206970069597682,6651237316601781828,2215403214154613983,14659743514031428129,3522592490502697666,5418303331749077727,10499338647364564191,12806202005308436921,1009344051506374961,49734222598959843,10426029813896122750,14493391940772299529,4824726579966771428,3666101955425787651,18355602316492738846,6980803920098484225,1063657674055360480,16153872965426675966,188597]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w3,w4,w586,w2,w27,w41,w106],[w587,w3,w4,w2,w27,w41,w106],[w266,w4,w2,w27,w41,w106],[w3,w267,w4,w2,w27,w41,w106],[w3,w4,w2,w330,w27,w41,w106],[w3,w4,w170,w2,w27,w41,w106],[w3,w426,w4,w2,w27,w41,w106],[w3,w4,w2,w398,w27,w41,w106],[w3,w4,w399,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 1093) (nx := stop_x_7) (decHints stop_P 454 [17424006810769567244,1297141481194179629,22898430469434881,2198004150105585128,7380985138938658315,4496550518216199781,9432329872497184357,16190968830878060136,16191250167436435041,17644873026524626561,16347802502017646216,16093962844890689035,805583447914972339,15609280560509280110,18262623352777470959,652453648231434509,7449430777897476942,8634472244502299,3255539382538403123,18248550338294406909,806147663778745182,7547802519887601694,7792035764435314030,4692258429890518942,13107219729973186923,1036688166421012656,12760587466835693152,1007820253042701536,16375334041615826484,3311240018821324274,1284334193278509010,18140236653979295504,1999492947652865837,5931524649720597451,16099818032083972865,12902270946754214852,12762282915615601888,16069404221923641056,1009652931996026066,210154082371890693,16195199683482740382,5616804973161930373,16586205478909044463,1035878957378922630,796691140729904741,9117503090615050342,1154279260503424524,17372304468385723615,2671725440978181677,4544327055015051269,2688069665923604749,16222561800813408481,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26) ++ stop_d_8_27)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26) stop_l_8_27)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 425 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w22,w4,w2,w27,w41,w106],[w14,w4,w2,w27,w41,w106],[w4,w2,w27,w41,w101,w106],[w3,w25,w4,w2,w27,w41,w106],[w19,w3,w4,w2,w27,w41,w106],[w3,w34,w4,w2,w27,w41,w106],[w32,w3,w4,w2,w27,w41,w106],[w3,w82,w4,w2,w27,w41,w106],[w83,w3,w4,w2,w27,w41,w106],[w3,w144,w4,w2,w27,w41,w106],[w333,w3,w4,w2,w27,w41,w106],[w3,w4,w56,w2,w27,w41,w106],[w3,w4,w2,w27,w336,w41,w106],[w182,w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 425) (nx := stop_x_8) (decHints stop_P 854 [16510747662123273757,15385853308450240641,3122449669399049700,4541018481763061311,17666304902917985521,18288491431842937013,13802723071366094627,9452924329158572163,3602251055523623759,18287108475811930076,18329460258328534100,11598826814976704339,5731096569783186463,1655125106928612344,18003174272401969912,15608848460941335972,18001186270391293177,17635821236557684130,2736288104954552247,4574521149273703871,17536885866457147130,1797094546530601191,17894765868137415791,16107970552196364328,14996414884262939649,62853780308096527,12102265117048238818,2183481610725359839,80490780006099755,2386330219899202389,9660748475578842303,12740515119467396799,2183532179572333808,14933458445966562447,17488239669823005907,17766474159303365149,8041450431273594744,13183491118423823034,1005812826448339423,3593643864338063152,16488961697628818928,18054757950779894625,18333991972587989068,16037163370519333848,1005498084417729508,5570442625659387440,3126996443939001487,11486095954665238415,5959717434177846512,16070002324832171307,3598411171282940225,13065701976151749605,1033669758377939634,2157364843224836907,11480834284988596276,17358330927569444337,5959030749685149753,5959019756795388597,6417441788244414645,6872030477320855342,17297146866723442261,16169610205862338508,1004303262458777170,16861722719796792992,1005515678482822360,16739492846910783136,760886587310759728,3666688644460532191,15659542573440765903,3459614780951464420,11095833602468499935,2158156951013294771,9354232565515956453,12245542804742278958,7052445598730809576,1020969242783679826,884427297224962280,17718529723477035054,6125991508350684588,18131322903608630912,2159564326363642057,16090708633799747734,17574172605109429248,2157471289034465186,18186062743578505126,7052608557982668317,8205324510284657343,9399539644353215728,14924451182992912863,17488975666660369619,16102371936996120349,8205289190500202609,12731872627189830330,14347888629721980754,15037715852421959179,16072797138680078516,12733186460314812017,16192707900754227888,16086379641725001200,17574454080354575616,16193507013190279156,17474493406379707217,817436268355860509,6776557391941282590,16092196985777385003,13035107129348056576,17357638490993504226,16072831446614239261,9358249316842649473,2160463243852509193,12889557349039202248,49275300661293538,16090888493473331429,16857272357720773265,2158975872159364069,12562257855955990089,16105406119529648607,796673766650173841,18271631218102677333,6358610640028166429,17358292495130287886,16552967121705428282,16080698358022140079,5401401308494033825,11664092514052928943,16125734382343233114,3927834017]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w84,w3,w4,w2,w27,w41,w106],[w3,w4,w44,w2,w27,w41,w106],[w3,w4,w2,w27,w41,w39,w106],[w36,w3,w4,w2,w27,w41,w106],[w45,w3,w4,w2,w27,w41,w106],[w3,w4,w112,w2,w27,w41,w106],[w3,w4,w2,w27,w41,w106,w110],[w119,w3,w4,w2,w27,w41,w106],[w94,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w38,w27,w41,w106],[w3,w4,w2,w27,w41,w517,w106],[w52,w3,w4,w2,w27,w41,w106],[w518,w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 425) (nx := stop_x_8) (decHints stop_P 856 [18420249902458253397,3326837610432606477,13276096385720037855,3101588346676048098,12758121474396643086,17392689216092520238,11664050348142539021,5412752808021455537,7718595690453736950,18320413361398554096,3430368495146049250,3437077669969524974,12330291518821577966,17010691722760139231,14686216618464169871,2161381964063213630,6679365098964315176,10806579938341281619,806338680032271859,17978896568013668831,17886923272967108893,16090268522616252455,16084537759512786369,12658525584745859265,13969952472019246587,903022357767046030,9282445835266418718,131131596536835870,252728272882717160,17575341493590286176,449548480963016853,17315529060329728814,1046754720435166493,3353351235277350923,16781248423761219205,15122818505561401424,14614708131699220680,2440896580275438304,536455494344236803,11664121952842580447,14780243043234801668,10363310427059638751,2157464946349236703,10805227062904687662,10805791231355183583,17789745326482584382,6404645521694686749,16355014679197769555,806350912094084595,17503626834342633951,17575683976686297075,16126658441655181203,18219457212457997377,2160836675013281565,1047279561338648232,8061970426404524511,12618837601602713731,4552608723998023166,15546212735682011600,17565101153046099169,8715524963120930589,11474138438253858620,17564459920166613956,16072796472646342429,11465590221386725361,2160586387067182581,16108797384618795003,3424411922263310065,16089942625606966783,2158017928448832689,1011937922958720973,4624619586044949631,13187348263075119839,17343561724219748528,1215695865634676730,11814034809615938274,8047983046128963807,3249895583965958905,15447873583538429391,206897027914850482,7818775950087348413,7913351648404006319,861018625165942539,3310356764401992415,12831563527394036497,3310342619750159072,3310344818775690049,824490718690937697,16771652071279615806,800808452781633712,828909389512488206,5840589139737763598,17739448382896815918,5643307142971543821,16365509091723376783,16108510520436449164,16077300418802666577,16094490638675541377,2161395627917702849,3310350316333829118,1360035607922007985,18379998284551151806,16642558686126071794,802254197320785421,3311664367194519054,9593476095172553538,17617925809025245062,17235017332597661061,17235148178776355570,7345602572807743220,8205292207072714509,8860524532189933786,5185610326094913014,17346197663943190623,16114492964740235821,2512739262226365218,17343572321509715453,1005396392524317485,3107185835349323505,9191548931718394591,3120271249124691452,3310215969018928910,16083447962140617539,3471698129729882305,13268413404260729567,16072831446614233826,233671571992131122,18325252334853284035,3310964257460512778,1360069692647202691,16739409122366205436,3147594686883114484,12911240563318251358,3310394974644219435,16338188832664857539,17654918811497758799,5974203224110063371,3665664375118750392,16565134401417850461,796665112406732272,16538617394112622821,3310990360425346547,2512974704530349920,52990862091579]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w3,w4,w2,w345,w27,w41,w106],[w3,w4,w2,w27,w41,w106,w334],[w364,w3,w4,w2,w27,w41,w106],[w335,w3,w4,w2,w27,w41,w106],[w3,w4,w2,w27,w96,w41,w106],[w3,w4,w2,w27,w41,w106,w385],[w169,w3,w4,w2,w27,w41,w106],[w137,w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 425) (nx := stop_x_8) (decHints stop_P 432 [17816009778425684656,5656536522988355597,3310903576838929963,2157992375861783332,824209244682125484,9287179860866948875,3121753974711979563,12732875573455358782,16503709001871582464,16130474197619765663,3317838106813575665,816627125449016031,4470810956754247470,9524542439506378975,829756041685044779,17573803175197204238,4508118586860933133,359772636660494735,3106933896609841631,16509052878836337534,3310398080775630320,17574597126391551444,17430610740281075014,16081824261011921949,2512739261119067121,17343571359422971485,16298445631258620973,16070301379426457330,3411189467873210706,4179279774846744034,18433180288885825532,16086804831806629165,13194970309338893905,11664088837301996299,5971767736973073915,8443675712184200692,16107383680677060083,810979919763813345,3310906528805823199,4072189934724576645,856860340887241439,14448920623519557646,16072258411940446688,13426038827998117953,910254654589260512,3317944759441469928,16729498274163872479,17573240257519519826,1011970899929390891,17357082227024531197,16190549370549826861,9380728691430918992,17501761958819577614,17645876472602345362,18274762662181076422,788658471456198783,4013234870862844383,4072101983956284296,16072930967223299595,16072927481292554594,17503287293137290082,17791503367100304418,2602500965729345565,8205426583786091488,11664297874702774460,796005676060702734,4818582268954096351,736911]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 35 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w27,w41,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 35) (nx := stop_x_9) (decHints stop_P 51 [16141146671980478687,16100918286239080946,17643149838872010752,5714227852455398883,13111334553708131536,17563987957921348703,4558473294335541028,7274807930826732020,18401536507449308463,659316]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3588311776014464
def wit : Circuit := ⟨[⟨.or, [0,4]⟩, ⟨.and, [1,2]⟩, ⟨.or, [7,3]⟩, ⟨.not, [7]⟩, ⟨.or, [9,6]⟩, ⟨.or, [1,3]⟩, ⟨.and, [10,11]⟩, ⟨.or, [2,5]⟩, ⟨.and, [8,4]⟩, ⟨.and, [14,5]⟩, ⟨.not, [15]⟩, ⟨.and, [16,12]⟩, ⟨.and, [17,13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 12) (p1 := 14) (p2 := 15) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127308__k13

theorem PEqualNP.Outside.V_meta_127308__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3588311776014464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3588311776014464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127308__k13.upper, PEqualNP.Outside.V_meta_127308__k13.lower⟩
