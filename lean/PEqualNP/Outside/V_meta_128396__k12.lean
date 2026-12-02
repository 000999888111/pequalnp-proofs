import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128396__k12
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
def w3 : Nat := 18446744069414584320
def w4 : Nat := 18446462603027742720
def w5 : Nat := 14757395258967641292
def w6 : Nat := 3435973836
def w7 : Nat := 18374686483949813760
def w8 : Nat := 280375465148160
def w9 : Nat := 11574427654092267680
def w10 : Nat := 18374966855136706560
def w11 : Nat := 18446744072850558156
def w12 : Nat := 18374966859414896640
def w13 : Nat := 4278255360
def w14 : Nat := 18085043209519168250
def w15 : Nat := 723401728380766730
def w16 : Nat := 18446744073709486080
def w17 : Nat := 18446744072109465760
def w18 : Nat := 18446744072277895850
def w19 : Nat := 868082074056920076
def w20 : Nat := 281470681743360
def w21 : Nat := 11574427655372336364
def w22 : Nat := 2863311530
def w23 : Nat := 18446744073692774400
def w24 : Nat := 14699973487531969536
def w25 : Nat := 9838263505978427528
def w26 : Nat := 1085086035472220160
def w27 : Nat := 4294901760
def w28 : Nat := 1080880403494997760
def w29 : Nat := 14757170082422194176
def w30 : Nat := 18446744073456906480
def w31 : Nat := 187647121205930
def w32 : Nat := 12249977906276641280
def w33 : Nat := 12297641735351828480
def w34 : Nat := 14757395255531667456
def w35 : Nat := 18374966855992357632
def w36 : Nat := 225176545447116
def w37 : Nat := 18446462599591821312
def w38 : Nat := 5497853135693827148
def w39 : Nat := 1085102592318504960
def w40 : Nat := 18446650250148948650
def w41 : Nat := 18014673391583296000
def w42 : Nat := 1280068684
def w43 : Nat := 868082077290777804
def w44 : Nat := 57421774858276044
def w45 : Nat := 9838263507123752140
def w46 : Nat := 12297829383618359022
def w47 : Nat := 225179981368524
def w48 : Nat := 14757170082422246604
def w49 : Nat := 18374966858572680396
def w50 : Nat := 12297818344407081120
def w51 : Nat := 1085097073538173450
def w52 : Nat := 18446462598732840960
def w53 : Nat := 18084767257870336000
def w54 : Nat := 202116108
def w55 : Nat := 18446744069667225600
def w56 : Nat := 11574427654227011752
def w57 : Nat := 18374966855388368640
def w58 : Nat := 12297829380182385186
def w59 : Nat := 18374966857988876800
def w60 : Nat := 12297829379609722880
def w61 : Nat := 723401728448138766
def w62 : Nat := 18446744072277852160
def w63 : Nat := 17723342345244569840
def w64 : Nat := 4278190080
def w65 : Nat := 4210752250
def w66 : Nat := 18374686483963235532
def w67 : Nat := 3435921408
def w68 : Nat := 12250071364765024000
def w69 : Nat := 17361376567555522560
def w70 : Nat := 48038393173158570
def w71 : Nat := 72057589742960640
def w72 : Nat := 18446744069616700428
def w73 : Nat := 2290649224
def w74 : Nat := 18422724877122972330
def w75 : Nat := 13889313184910721216
def w76 : Nat := 17361641481273145592
def w77 : Nat := 12297829380317129258
def w78 : Nat := 18446744071705233544
def w79 : Nat := 6872316418017198080
def w80 : Nat := 18446744072837188608
def w81 : Nat := 11574427654260697770
def w82 : Nat := 18374966855136771840
def w83 : Nat := 57646071807790284
def w84 : Nat := 18420003541300060320
def w85 : Nat := 18374966857821102080
def w86 : Nat := 12295003594639319200
def w87 : Nat := 1081144286285725440
def w88 : Nat := 17294086455919964160
def w89 : Nat := 18442521884381737200
def w90 : Nat := 18446744072850505728
def w91 : Nat := 18446744072266711040
def w92 : Nat := 18446462603027795148
def w93 : Nat := 18446462598749552640
def w94 : Nat := 47851479048563370
def w95 : Nat := 18446744072266754560
def w96 : Nat := 18446744069414649600
def w97 : Nat := 18446727516610621680
def w98 : Nat := 280378901069772
def w99 : Nat := 18374686480527261696
def w100 : Nat := 1083689698654292490
def w101 : Nat := 4919131752989213764
def w102 : Nat := 6845575888801652480
def w103 : Nat := 18446462601596108800
def w104 : Nat := 18446462598985482240
def w105 : Nat := 6148820867675914240
def w106 : Nat := 6872316419297266764
def w107 : Nat := 14468034567615334600
def w108 : Nat := 18446744069414636748
def w109 : Nat := 13421772
def w110 : Nat := 3422604288
def w111 : Nat := 18374966859414909696
def w112 : Nat := 1080863910820577280
def w113 : Nat := 5787213827046133840
def w114 : Nat := 18446744069414628010
def w115 : Nat := 18374966859331010560
def w116 : Nat := 18446744073625272320
def w117 : Nat := 18446744073389534444
def w118 : Nat := 18446744073456844800
def w119 : Nat := 18374966857988833280
def w120 : Nat := 17361641481138404604
def w121 : Nat := 12297829382472999458
def w122 : Nat := 280378887700224
def w123 : Nat := 281474117717196
def w124 : Nat := 214748364
def w125 : Nat := 18082217421685453040
def w126 : Nat := 768614333720210090
def w127 : Nat := 18446744070694653004
def w128 : Nat := 18374873400926579200
def w129 : Nat := 18374702976624234240
def w130 : Nat := 3675217672255110912
def w131 : Nat := 14699749187159851008
def w132 : Nat := 52428
def w133 : Nat := 12249790989299875840
def w134 : Nat := 14699749187173272780
def w135 : Nat := 3675217672255058688
def w136 : Nat := 18446744069583014410
def w137 : Nat := 18374966857418442752
def w138 : Nat := 18374966855338036224
def w139 : Nat := 18446744073608952320
def w140 : Nat := 18374966855220593920
def w141 : Nat := 18374966855388364800
def w142 : Nat := 18374966858559258624
def w143 : Nat := 18374966855136758784
def w144 : Nat := 3422552064
def w145 : Nat := 1593859840
def w146 : Nat := 18419899089289257120
def w147 : Nat := 18084768331612160250
def w148 : Nat := 922337200464252108
def w149 : Nat := 18374742559042843392
def w150 : Nat := 18446744072837136384
def w151 : Nat := 18374686483949879040
def w152 : Nat := 18374966855992409856
def w153 : Nat := 2852170240
def w154 : Nat := 4557361348983324672
def w155 : Nat := 6872211557990727680
def w156 : Nat := 18446744069666246400
def w157 : Nat := 9838338564826909900
def w158 : Nat := 12659337080509235200
def w159 : Nat := 1152640029898506240
def w160 : Nat := 868294004923223244
def w161 : Nat := 14757395255733783564
def w162 : Nat := 280379743338240
def w163 : Nat := 4294945450
def w164 : Nat := 13889313185112837324
def w165 : Nat := 12297642465496268970
def w166 : Nat := 12297922840961417130
def w167 : Nat := 14757395255531719884
def w168 : Nat := 17361641477096079360
def w169 : Nat := 18442505391757652208
def w170 : Nat := 18446462599793934336
def w171 : Nat := 18446462601882435584
def w172 : Nat := 18446462599605190656
def w173 : Nat := 18374966859428331468
def w174 : Nat := 17361641481139191036
def w175 : Nat := 12297829382464086562
def w176 : Nat := 18374966859163299840
def w177 : Nat := 11574532107696930720
def w178 : Nat := 70644695842880250
def w179 : Nat := 18446463696812769450
def w180 : Nat := 280378328416170
def w181 : Nat := 18378925165699399680
def w182 : Nat := 4278203136
def w183 : Nat := 18446744069428006092
def w184 : Nat := 18446744072850505932
def w185 : Nat := 18374966856193687296
def w186 : Nat := 12249977907417509376
def w187 : Nat := 18374966858274093824
def w188 : Nat := 18446744069666242560
def w189 : Nat := 4539697694678990592
def w190 : Nat := 13527405908887011328
def w191 : Nat := 6124988953138320640
def w192 : Nat := 10127624197330734220
def w193 : Nat := 12610271374108307200
def w194 : Nat := 12321567108377804800
def w195 : Nat := 14757395257822316680
def w196 : Nat := 12249977907702726400
def w197 : Nat := 3746713415867891712
def w198 : Nat := 14757170958595522764
def w199 : Nat := 14757395255545037004
def w200 : Nat := 12297829383899119530
def w201 : Nat := 251662080
def w202 : Nat := 18446462603027808000
def w203 : Nat := 65280
def w204 : Nat := 6148914689804861440
def w205 : Nat := 3472328296227680304
def w206 : Nat := 18420003542378012896
def w207 : Nat := 18420003542642237600
def w208 : Nat := 18374966859414937600
def w209 : Nat := 18442521540784332960
def w210 : Nat := 18374966857427355784
def w211 : Nat := 18374966855338822668
def w212 : Nat := 18374966858572627968
def w213 : Nat := 18374966855136758988
def w214 : Nat := 280378887687168
def w215 : Nat := 48038395454859946
def w216 : Nat := 12249790990454148300
def w217 : Nat := 72057593178934476
def w218 : Nat := 18082228416801730800
def w219 : Nat := 768438411859765930
def w220 : Nat := 12295014589755596960
def w221 : Nat := 1083695196212431370
def w222 : Nat := 1056980736
def w223 : Nat := 18446744070475677696
def w224 : Nat := 18446744072648442048
def w225 : Nat := 18413248038375557256
def w226 : Nat := 9838394858963241096
def w227 : Nat := 17339035178468679840
def w228 : Nat := 3137387264
def w229 : Nat := 18446744072564178944
def w230 : Nat := 18446744070559908932
def w231 : Nat := 18378344606598958092
def w232 : Nat := 868350299059522572
def w233 : Nat := 18446744071014645760
def w234 : Nat := 18446744073709527200
def w235 : Nat := 281470681784480
def w236 : Nat := 17361657973812822000
def w237 : Nat := 3963228146148325120
def w238 : Nat := 18446744072783186120
def w239 : Nat := 17050888365133589664
def w240 : Nat := 18084822448200102450
def w241 : Nat := 3617008645272435450
def w242 : Nat := 4194368000
def w243 : Nat := 360568345738673920
def w244 : Nat := 70369822130240250
def w245 : Nat := 275955859520250
def w246 : Nat := 18085043209519104000
def w247 : Nat := 18084767257870400250
def w248 : Nat := 11574427655686127520
def w249 : Nat := 6872316419617259520
def w250 : Nat := 11574532515718799520
def w251 : Nat := 18446744072362065920
def w252 : Nat := 18374966855304481280
def w253 : Nat := 18446744073441177600
def w254 : Nat := 18446744073441116160
def w255 : Nat := 18446744069682954240
def w256 : Nat := 18446744072283422720
def w257 : Nat := 251723520
def w258 : Nat := 17361641481340517628
def w259 : Nat := 18422817604040785920
def w260 : Nat := 12297641736777957120
def w261 : Nat := 18374966855136710400
def w262 : Nat := 18374779942438196480
def w263 : Nat := 18374966855136750080
def w264 : Nat := 18446744072266776320
def w265 : Nat := 2852192000
def w266 : Nat := 18379188980040007680
def w267 : Nat := 1085086039498817280
def w268 : Nat := 18446744070286934016
def w269 : Nat := 14700030657841646592
def w270 : Nat := 855703296
def w271 : Nat := 18432387753821601792
def w272 : Nat := 14757170083277897472
def w273 : Nat := 18374967731310087372
def w274 : Nat := 14699973487531917312
def w275 : Nat := 57421771435723980
def w276 : Nat := 12297641736497135616
def w277 : Nat := 18374686483949865984
def w278 : Nat := 2863333290
def w279 : Nat := 18446744072277852330
def w280 : Nat := 11574427654260042400
def w281 : Nat := 723401728464654090
def w282 : Nat := 12249977906276597760
def w283 : Nat := 18422818335611333290
def w284 : Nat := 47851476196436650
def w285 : Nat := 1080880403494993920
def w286 : Nat := 14757395258954219520
def w287 : Nat := 18413117198488340616
def w288 : Nat := 9838394347862163336
def w289 : Nat := 13474975696904305408
def w290 : Nat := 18378077429350272012
def w291 : Nat := 868349255382531852
def w292 : Nat := 18422818334185269930
def w293 : Nat := 12898506148373639936
def w294 : Nat := 9857404096456984780
def w295 : Nat := 18446462602775101440
def w296 : Nat := 18085043206150566450
def w297 : Nat := 723401731681996494
def w298 : Nat := 922126094231669964
def w299 : Nat := 18377512271783528970
def w300 : Nat := 723671108729634570
def w301 : Nat := 12249977907430878924
def w302 : Nat := 1080880406729641932
def w303 : Nat := 17361641477904543792
def w304 : Nat := 12297641736497188044
def w305 : Nat := 14757320200119158920
def w306 : Nat := 18446650246712992290
def w307 : Nat := 14757183328101338124
def w308 : Nat := 187650557144814
def w309 : Nat := 1085086038706080972
def w310 : Nat := 1085086039514480640
def w311 : Nat := 18422724877111787520
def w312 : Nat := 12297922838098149120
def w313 : Nat := 72057589754145450
def w314 : Nat := 18374686483960998570
def w315 : Nat := 4539697694477660928
def w316 : Nat := 12297641736783462400
def w317 : Nat := 1085366475109236480
def w318 : Nat := 3689292524041469952
def w319 : Nat := 18432332555744182272
def w320 : Nat := 14757451330624749312
def w321 : Nat := 18446463693949501440
def w322 : Nat := 3435921612
def w323 : Nat := 12297829379620864170
def w324 : Nat := 14757395258967588864
def w325 : Nat := 57646075230342348
def w326 : Nat := 224303808040140
def w327 : Nat := 18374742555620291328
def w328 : Nat := 57421771435671756
def w329 : Nat := 70369817935872250
def w330 : Nat := 14757432788391882478
def w331 : Nat := 18374967589559402410
def w332 : Nat := 15987159432502824140
def w333 : Nat := 18398892232440938240
def w334 : Nat := 71777149870080240
def w335 : Nat := 47851476196393130
def w336 : Nat := 71776119077928960
def w337 : Nat := 9982943851654580874
def w338 : Nat := 18374966859029080064
def w339 : Nat := 18446744073322162408
def w340 : Nat := 18374966859096189952
def w341 : Nat := 281470681804012
def w342 : Nat := 11574427655304964328
def w343 : Nat := 280378887634944
def w344 : Nat := 18374966855150128332
def w345 : Nat := 280375478504652
def w346 : Nat := 18442521884432068848
def w347 : Nat := 47851478478138026
def w348 : Nat := 12249977907430870220
def w349 : Nat := 18374966859163238400
def w350 : Nat := 18446744072429436928
def w351 : Nat := 5498050715794276352
def w352 : Nat := 18396359281064299596
def w353 : Nat := 18446546489314135116
def w354 : Nat := 5498050717074345036
def w355 : Nat := 57421772710759628
def w356 : Nat := 225177825496268
def w357 : Nat := 14757170082422213708
def w358 : Nat := 11574427654294383788
def w359 : Nat := 12655291564912844960
def w360 : Nat := 11595820080019860716
def w361 : Nat := 11574511544673561836
def w362 : Nat := 17072196900484869356
def w363 : Nat := 723401731614624458
def w364 : Nat := 18017224301510003210
def w365 : Nat := 18379189022989683210
def w366 : Nat := 18442428082295972000
def w367 : Nat := 18379095564501322250
def w368 : Nat := 18446744070846218240
def w369 : Nat := 18442505391958978800
def w370 : Nat := 11574427655170220256
def w371 : Nat := 1152921500526628044
def w372 : Nat := 281472972392584
def w373 : Nat := 281470883859468
def w374 : Nat := 281474104347648
def w375 : Nat := 18374686480527274752
def w376 : Nat := 281474117664768
def w377 : Nat := 18374966859428318412
def w378 : Nat := 18374966855992344576
def w379 : Nat := 13369548
def w380 : Nat := 18446744069629332684
def w381 : Nat := 18446744073420983500
def w382 : Nat := 71777218556067840
def w383 : Nat := 11576679488400435368
def w384 : Nat := 724527645534850574
def w385 : Nat := 12297829381046949290
def w386 : Nat := 11574427655434465440
def w387 : Nat := 18446462598749617920
def w388 : Nat := 11574436484679772328
def w389 : Nat := 723406143674519054
def w390 : Nat := 922126094231719116
def w391 : Nat := 12153140206344120488
def w392 : Nat := 1012758004506693134
def w393 : Nat := 18446744070471565056
def w394 : Nat := 9800113166905048832
def w395 : Nat := 16915778314696714944
def w396 : Nat := 10342674360942759816
def w397 : Nat := 16927554084232937664
def w398 : Nat := 4557407708860328490
def w399 : Nat := 9838387132317104376
def w400 : Nat := 10344636989198796936
def w401 : Nat := 16927600443402535104
def w402 : Nat := 4557430888445127210
def w403 : Nat := 9838263507864844536
def w404 : Nat := 10344644715727063176
def w405 : Nat := 9838263507974946696
def w406 : Nat := 18446612718720419976
def w407 : Nat := 4557430888798814208
def w408 : Nat := 9838263507982715016
def w409 : Nat := 17510262536618963712
def w410 : Nat := 18446744072551971584
def w411 : Nat := 17578393774649966592
def w412 : Nat := 864971504121609984
def w413 : Nat := 12541590431802895884
def w414 : Nat := 5711777382218878788
def w415 : Nat := 12587011257156897804
def w416 : Nat := 13527600178847789232
def w417 : Nat := 868260890725363374
def w418 : Nat := 5714861512335508548
def w419 : Nat := 12587190071096773644
def w420 : Nat := 13527612320535064752
def w421 : Nat := 868082076785487534
def w422 : Nat := 5714873654022784068
def w423 : Nat := 868082078133845772
def w424 : Nat := 18446475844614097932
def w425 : Nat := 13527612320720289792
def w426 : Nat := 868082078149708812
def w427 : Nat := 18446546492328987724
def w428 : Nat := 12948693356635160576
def w429 : Nat := 12948890935000825856
def w430 : Nat := 18446744071008444160
def w431 : Nat := 11529495424217972480
def w432 : Nat := 14757395257687572608
def w433 : Nat := 18446462601427681280
def w434 : Nat := 1600061440
def w435 : Nat := 17365598692207165440
def w436 : Nat := 14757395258765525184
def w437 : Nat := 17072196900484849824
def w438 : Nat := 11574511543393512684
def w439 : Nat := 17072280788506026144
def w440 : Nat := 18446639210482933920
def w441 : Nat := 11574427655692329120
def w442 : Nat := 3673304496252531450
def w443 : Nat := 3617229403222899450
def w444 : Nat := 18085043205324800250
def w445 : Nat := 18085043205308480250
def w446 : Nat := 4251462920413657856
def w447 : Nat := 18446744071772605580
def w448 : Nat := 18446744072350641920
def w449 : Nat := 2936057600
def w450 : Nat := 720856316012199680
def w451 : Nat := 14846905667382070794
def w452 : Nat := 14901859258551110154
def w453 : Nat := 723618074473451214
def w454 : Nat := 14902075601342564874
def w455 : Nat := 17293822573129236480
def w456 : Nat := 17361377598347673840
def w457 : Nat := 18377781648021916170
def w458 : Nat := 723401732491247370
def w459 : Nat := 18446473636967221770
def w460 : Nat := 12659530246663372800
def w461 : Nat := 723401732507240970
def w462 : Nat := 723672160996559370
def w463 : Nat := 18446744069629283532
def w464 : Nat := 17207315197258934784
def w465 : Nat := 12250053549240676044
def w466 : Nat := 17207390839068731904
def w467 : Nat := 18062513142518968320
def w468 : Nat := 1152651755159227050
def w469 : Nat := 12250066897999035120
def w470 : Nat := 12614488001201809920
def w471 : Nat := 17294102948594384640
def w472 : Nat := 18062524867600773120
def w473 : Nat := 1152657617700129450
def w474 : Nat := 12249977907634567920
def w475 : Nat := 12614493563099589120
def w476 : Nat := 18446649518561733120
def w477 : Nat := 1152657617789583360
def w478 : Nat := 12249977907719416320
def w479 : Nat := 12250072459981662720
def w480 : Nat := 18446744071709690060
def w481 : Nat := 12657946198299774720
def w482 : Nat := 12321744061030441200
def w483 : Nat := 1081057055499923370
def w484 : Nat := 6849787018337015040
def w485 : Nat := 12658122847609163520
def w486 : Nat := 12321755120402473200
def w487 : Nat := 1080880406190534570
def w488 : Nat := 6849798077709047040
def w489 : Nat := 14973359357260730112
def w490 : Nat := 1081092385900908492
def w491 : Nat := 14973571336431996672
def w492 : Nat := 18446479091658919680
def w493 : Nat := 12321755120571187200
def w494 : Nat := 1080880407538241280
def w495 : Nat := 1081145381502324480
def w496 : Nat := 13474826163322893056
def w497 : Nat := 18446744069616749772
def w498 : Nat := 18446744069666307840
def w499 : Nat := 17197782431443897344
def w500 : Nat := 17216923604892647424
def w501 : Nat := 18084954904823070720
def w502 : Nat := 1085367506069793450
def w503 : Nat := 12297641736699310320
def w504 : Nat := 12659353637523947520
def w505 : Nat := 3746751529407685290
def w506 : Nat := 3675006566022528768
def w507 : Nat := 18446744072850540680
def w508 : Nat := 3689330053465746090
def w509 : Nat := 1085097077580475050
def w510 : Nat := 18446650249896304800
def w511 : Nat := 18446650246106647050
def w512 : Nat := 12297818345838735600
def w513 : Nat := 18446744073692817920
def w514 : Nat := 4278233600
def w515 : Nat := 71776853500603050
def w516 : Nat := 18446650245870715050
def w517 : Nat := 3675142905464404736
def w518 : Nat := 18446744072850508812
def w519 : Nat := 18446744073692778240
def w520 : Nat := 4278193920
def w521 : Nat := 14700011601071763114
def w522 : Nat := 14757432784955943594
def w523 : Nat := 12297917684137390320
def w524 : Nat := 18446479158695037450
def w525 : Nat := 187651163486970
def w526 : Nat := 1085279201373760170
def w527 : Nat := 18374967585281190570
def w528 : Nat := 67555029245030640
def w529 : Nat := 187651399417770
def w530 : Nat := 4539684500539454208
def w531 : Nat := 18446744071705251020
def w532 : Nat := 12659524724935557120
def w533 : Nat := 12297923205865206000
def w534 : Nat := 1085086038167104170
def w535 : Nat := 6872228114921226240
def w536 : Nat := 14920368394347727872
def w537 : Nat := 14974412462828224512
def w538 : Nat := 13474975694622569216
def w539 : Nat := 12587190074903293678
def w540 : Nat := 11719107997612515874
def w541 : Nat := 17510262533397689088
def w542 : Nat := 18446475848706936012
def w543 : Nat := 17578393771416158208
def w544 : Nat := 12250071361912897280
def w545 : Nat := 17197820544402115584
def w546 : Nat := 17216886076041068544
def w547 : Nat := 12297904438458240204
def w548 : Nat := 3746770585886794410
def w549 : Nat := 3689573991001008810
def w550 : Nat := 18446518895732466210
def w551 : Nat := 3674993372084322048
def w552 : Nat := 280375716806400
def w553 : Nat := 3674993374164728576
def w554 : Nat := 280378317274880
def w555 : Nat := 14699973488113544874
def w556 : Nat := 14757170082994891434
def w557 : Nat := 225179408723694
def w558 : Nat := 17940362863910386940
def w559 : Nat := 3038287259064476194
def w560 : Nat := 18446612720724724940
def w561 : Nat := 4557361348781211648
def w562 : Nat := 1081144286034067200
def w563 : Nat := 14920371757255805952
def w564 : Nat := 14974203846565036032
def w565 : Nat := 1085314523184811212
def w566 : Nat := 12150897202622933152
def w567 : Nat := 1011636502646099466
def w568 : Nat := 18446686902527511552
def w569 : Nat := 3746770586177568768
def w570 : Nat := 14699973488404319232
def w571 : Nat := 12153140206344118432
def w572 : Nat := 1012758004506692106
def w573 : Nat := 18446744070270287616
def w574 : Nat := 18446744073692787456
def w575 : Nat := 225180823650252
def w576 : Nat := 14700029559202447104
def w577 : Nat := 1080880406716272384
def w578 : Nat := 1085086038706028544
def w579 : Nat := 71776122500481024
def w580 : Nat := 18446744070273564672
def w581 : Nat := 1152921500311879680
def w582 : Nat := 14738179901698377864
def w583 : Nat := 4289374890
def w584 : Nat := 14703140132560309260
def w585 : Nat := 18446744069425769130
def w586 : Nat := 9857478863247690956
def w587 : Nat := 18442505391707320560
def w588 : Nat := 48038396025285290
def w589 : Nat := 14757395255545089228
def w590 : Nat := 280379760049920
def w591 : Nat := 9838338272769133704
def w592 : Nat := 868293180289502220
def w593 : Nat := 14757395255531719680
def w594 : Nat := 12316969974092459758
def w595 : Nat := 12259548199234183714
def w596 : Nat := 18446463479201123532
def w597 : Nat := 18389041704342847488
def w598 : Nat := 17361641477111808240
def w599 : Nat := 12297904442466823918
def w600 : Nat := 12297679262485455394
def w601 : Nat := 3674993371883044608
def w602 : Nat := 11574427654260695200
def w603 : Nat := 723401728464980490
def w604 : Nat := 3674993375305544448
def w605 : Nat := 17216886076613783278
def w606 : Nat := 2459715994191536674
def w607 : Nat := 264913582878960
def w608 : Nat := 1080880407521591040
def w609 : Nat := 4042322160
def w610 : Nat := 17197820544983690922
def w611 : Nat := 2497847057451721386
def w612 : Nat := 18446686903399861248
def w613 : Nat := 3746770585305219072
def w614 : Nat := 17216886076613765802
def w615 : Nat := 2459715994191571626
def w616 : Nat := 3689573990428311552
def w617 : Nat := 3674993375305596672
def w618 : Nat := 18374686479671623680
def w619 : Nat := 71776123356119040
def w620 : Nat := 12297829383904668330
def w621 : Nat := 12297829379609766570

def s0_T : Nat := 12604641788673437420
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,3,5,6,7,9,10,11,13,15],[0,1,4,8,12,14])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,64,128,512,1024,2048,8192,32768]
def s0_QM : List Nat := [1,2,16,256,4096,16384]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 10 6 64 18300341342965825 1152921504606846975 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_4 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 775061208482026
def s1_R : List Nat := [0,1,2,3,4]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (12297829382473034410,5,[4,3,1,2],true) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(12297829382473034410,5,[4,3,1,2],true)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,3,5,14,17],[0,2,4,9,10,11,12,13,16,19,21,25,30])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,16384,131072]
def s1_QM : List Nat := [1,4,16,512,1024,2048,4096,8192,65536,524288,2097152,33554432,1073741824]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 8191 5 13 8192 4504149450301441 (ofL [1152921504606846975,31]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [736]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 786453085251308266
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,32,64,128,512,2048]
def s2_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 38553859840866440
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[3,11,12,19],[1,2,4,5,6,8,24,27])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,2048,4096,524288]
def s3_QM : List Nat := [2,4,16,32,64,256,16777216,134217728]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 255 4 8 256 16843009 4294967295 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_4 : List (List Nat) := [[w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [0]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 209983536720642794
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,64,128,512]
def s4_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_4 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 210238623418346218
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,19,27),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,6,11,13,14,19,21,22,25],[0,2,4,10,20,27,29,30])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,64,2048,8192,16384,524288,2097152,4194304,33554432]
def s5_QM : List Nat := [1,4,16,1024,1048576,134217728,536870912,1073741824]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [736]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w0,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 200976200024851146
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,64,128,512]
def s7_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,1,3]]
def s7_d_3 : List (List Nat) := [[w15,w5,w1,w2],[w328,w0,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 4 [12816]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 12046979541159082
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,19,23),(3,1,9),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,7,11,14,19,21],[0,6,9,12,18,23,27,30])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,128,2048,16384,524288,2097152]
def s8_QM : List Nat := [1,64,512,4096,262144,8388608,134217728,1073741824]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 6 8 256 1103823438081 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [2528]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 49256669236887214
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,4,12),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,5,[1,3,2,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,7,9,10,12,14,17,18],[0,6,8,16,22,25,30])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,128,512,1024,4096,16384,131072,262144]
def s9_QM : List Nat := [1,64,256,65536,4194304,33554432,1073741824]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1504]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 17220338886723170042
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s10_QM : List Nat := [1,4,256,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 16927623353465503680
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,4,[2,0,3,4],false) := mkSlice (w := 2) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,4,[2,0,3,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[6,10,11,12,17,27,29],[1,2,4,26,28])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [64,1024,2048,4096,131072,134217728,536870912]
def s11_QM : List Nat := [2,4,16,67108864,268435456]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 31 7 5 32 1108378657 34359738367 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 211109453807616750
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,64,128,512]
def s12_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 3327647950551526958
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32]
def s13_QM : List Nat := [1,16,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_2 : List (List Nat) := [[w0,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 3 := lowSearch s13_B s13_l_2 (by decide +kernel)

def s14_T : Nat := 843248109289198
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(4222189076152335,3,[0,1,4],false)]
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
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[2]],[1,2,5,6,9,10,12,17],[0,4,8,16,18,19,21,25])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,32,64,512,1024,4096,131072]
def s14_QM : List Nat := [1,16,256,65536,262144,524288,2097152,33554432]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,0,2,4,5,12,6,7,8,9,14,13,3,10,19,18],[11]]
def s14_d_4 : List (List Nat) := [[w329,w0,w5,w1,w4],[w0,w330,w1,w2,w4],[w0,w5,w1,w331,w4],[w0,w332,w1,w2,w4],[w0,w5,w1,w333,w4],[w334,w0,w5,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 6 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w0,w5,w1,w14,w2,w4],[w335,w0,w5,w1,w2,w4],[w33,w0,w5,w1,w2,w4],[w0,w5,w1,w2,w4,w40],[w31,w0,w5,w1,w2,w4],[w105,w0,w5,w1,w2,w4],[w0,w5,w1,w2,w4,w97],[w336,w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 6) (nx := s14_x_4) (decHints s14_P 16 [10455152744865268785]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 8 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 8) (nx := s14_x_5) (decHints s14_P 28 [10985990679690421216,12770839316542467552,23316]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 9851774511022115000
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s15_B s13_B s13_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,128,2048,32768]
def s15_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12163282290579646668
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 646276407923050744
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s17_B s13_B s13_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,32,64,128,2048]
def s17_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 9851827253220522160
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (71777214294589695,4,[0,2,4,1],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (17361641481138401520,4,[3,4,1,0],true) := mkSlice (w := 4) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(71777214294589695,4,[0,2,4,1],false),(18446462603027742720,4,[0,1,2,3],false),(281470681808895,4,[0,2,3,1],false),(17361641481138401520,4,[3,4,1,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,7,11,12,19,20,31],[1,3,6,8,9,10,14,16,18,22,28])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,128,2048,4096,524288,1048576,2147483648]
def s18_QM : List Nat := [2,8,64,256,512,1024,16384,65536,262144,4194304,268435456]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 6 6 2047 7 11 2048 (ofL [36046397799139329,64]) (ofL [1152921504606846975,131071]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,5,3,4,6,7,8]]
def s18_d_4 : List (List Nat) := [[w25,w75,w1,w2,w4],[w205,w25,w1,w2,w4],[w337,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w25,w5,w1,w2,w4],[w0,w75,w5,w1,w2,w4],[w205,w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decHints s18_P 12 [131963978937856]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 3 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 3) (nx := s18_x_5) (decHints s18_P 28 [4923016207029624928,317910313800485]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 45317059016191212
def s19_R : List Nat := [0,1,2,3,4,5]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,19,27),(4,11,27),(5,2,34)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18446462603027742720,6,[1,0,2,5,3],false) := mkSlice (w := 16) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3689348814741910323,5,[0,2,5,3,4],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (4294967295,6,[1,0,2,3,4],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (1085102592571150095,6,[1,3,0,5,4],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (17361641481138401520,6,[0,1,5,3,4],false) := mkSlice (w := 4) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (12297829382473034410,6,[2,1,5,3,4],false) := mkSlice (w := 1) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (281470681808895,5,[3,0,2,1,5],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (6148914691236517205,6,[1,3,2,5,4],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (18374966859414961920,7,[1,5,0,2,4],false) := mkSlice (w := 8) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (14757395258967641292,7,[4,3,5,0,2],true) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(18446462603027742720,6,[1,0,2,5,3],false),(3689348814741910323,5,[0,2,5,3,4],false),(4294967295,6,[1,0,2,3,4],false),(1085102592571150095,6,[1,3,0,5,4],false),(17361641481138401520,6,[0,1,5,3,4],false),(12297829382473034410,6,[2,1,5,3,4],false),(281470681808895,5,[3,0,2,1,5],false),(6148914691236517205,6,[1,3,2,5,4],false),(18374966859414961920,7,[1,5,0,2,4],false),(14757395258967641292,7,[4,3,5,0,2],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,3)]),(1,[(0,0,1)]),(2,[(0,3,4)]),(3,[(2,0,3)]),(4,[(2,1,2),(1,5,0)]),(5,[]),(6,[(0,1,2)]),(4,[(2,3,4)]),(7,[(2,1,4),(0,1,2)]),(8,[(1,1,2),(1,1,3)]),(8,[(1,1,3)]),(8,[(2,0,1)]),(9,[]),(8,[(2,0,4),(1,5,1)]),(8,[(2,0,1),(1,1,4)]),(9,[(0,0,1),(0,1,2)]),(2,[]),(9,[(0,0,1),(3,1,2)]),(8,[(1,0,1)]),(8,[]),(6,[]),(1,[]),(7,[(2,0,3)]),(7,[(1,2,3)]),(7,[]),(8,[(0,0,2),(1,5,1)]),(4,[]),(3,[]),(2,[(2,3,4)]),(7,[(0,0,2)]),(7,[(2,2,3)]),(9,[(0,1,3),(1,5,2)]),(3,[(1,0,3)]),(4,[(2,1,2)]),(9,[(3,3,4)]),(7,[(2,0,2)]),(4,[(3,0,1)]),(9,[(2,3,4)]),(5,[(3,0,1)]),(7,[(0,1,4)]),(7,[(2,1,4)]),(4,[(0,3,4)]),(9,[(0,0,1)]),(9,[(3,0,1)]),(3,[(0,1,4)]),(3,[(2,1,4)]),(8,[(0,2,3),(3,5,0)]),(0,[]),(9,[(0,3,4),(1,5,2)]),(8,[(0,2,3),(1,5,1)]),(5,[(1,0,2)]),(4,[(1,0,2)]),(5,[(3,0,2)]),(4,[(3,0,2)]),(9,[(0,3,4),(1,3,4)]),(5,[(1,1,2)]),(7,[(0,1,2)]),(8,[(0,2,3),(1,2,3)]),(7,[(0,2,4)]),(3,[(3,2,4),(3,5,1)]),(7,[(1,2,3),(0,5,1)]),(7,[(1,0,3)]),(9,[(0,3,4),(3,5,2)]),(9,[(3,0,1),(0,0,1)]),(9,[(3,0,1),(1,5,4)]),(9,[(1,0,2),(0,5,1)]),(5,[(2,3,4)]),(8,[(3,1,3)]),(5,[(0,3,4)]),(8,[(1,1,2),(1,0,1)]),(9,[(0,1,3),(3,5,2)]),(7,[(3,2,4),(3,5,1)]),(0,[(1,0,3)]),(9,[(1,0,4),(0,5,3)]),(9,[(1,0,3),(2,5,4)]),(8,[(1,3,4),(0,5,2)]),(3,[(0,2,4)]),(8,[(1,2,4),(2,5,3)]),(7,[(3,2,4)]),(9,[(0,2,4)]),(8,[(1,1,2)]),(5,[(2,1,2)]),(3,[(2,2,3)]),(9,[(2,2,4)]),(8,[(2,0,1),(1,0,1)]),(9,[(3,0,1),(1,5,2)]),(0,[(0,0,3)]),(8,[(3,1,4),(1,0,1)]),(9,[(3,0,1),(3,5,2)]),(9,[(2,2,4),(3,5,3)]),(9,[(2,2,3),(1,5,4)]),(8,[(0,0,1)]),(9,[(1,0,2)]),(9,[(0,1,2)]),(9,[(1,1,2)]),(9,[(3,0,2)]),(9,[(2,1,2)]),(8,[(2,0,1),(2,1,4)]),(2,[(3,3,4)]),(9,[(3,1,2)]),(8,[(1,1,4)]),(8,[(2,1,4),(3,5,0)]),(8,[(0,3,4),(3,5,0)]),(8,[(0,2,4),(1,5,3)]),(8,[(0,3,4),(3,5,2)]),(8,[(0,2,4),(1,5,1)]),(8,[(2,1,4)]),(8,[(3,1,4)]),(8,[(0,1,4),(3,5,0)]),(9,[(2,1,4)]),(8,[(0,0,3)]),(9,[(2,0,4)]),(9,[(1,2,3)]),(7,[(2,1,2)]),(8,[(0,0,2)]),(9,[(0,1,3)]),(8,[(2,0,2)]),(9,[(0,0,3)]),(9,[(3,2,4)]),(3,[(2,0,2)]),(9,[(0,3,4)]),(8,[(2,0,3)]),(8,[(0,2,3)]),(8,[(0,2,3),(3,5,1)]),(8,[(2,2,3)]),(9,[(0,0,2)]),(9,[(2,0,2)]),(9,[(1,3,4)]),(8,[(1,2,3)]),(8,[(3,2,3)]),(4,[(1,1,2)]),(8,[(3,1,2)]),(9,[(0,1,4)]),(8,[(3,3,4)]),(9,[(2,1,3)]),(8,[(0,2,4)]),(9,[(0,0,4)]),(8,[(0,3,4)]),(9,[(3,0,3)]),(9,[(1,0,3)]),(9,[(1,0,4)]),(8,[(2,2,4)]),(8,[(1,2,4)]),(9,[(3,0,4)]),(8,[(2,3,4)]),(9,[(2,0,3)]),(8,[(3,2,4)]),(8,[(0,1,3),(3,5,0)]),(8,[(0,1,3)]),(8,[(0,1,2)]),(8,[(2,0,1),(1,1,2)]),(3,[(1,2,3)]),(8,[(2,1,3),(1,1,2)]),(9,[(3,2,3)]),(8,[(3,1,2),(1,0,1)]),(8,[(3,1,2),(2,0,1)]),(8,[(2,1,2),(1,5,3)]),(8,[(2,1,3),(3,5,2)]),(9,[(2,2,3)]),(8,[(2,1,2),(3,5,0)]),(8,[(2,1,2)]),(8,[(2,1,3)]),(8,[(0,0,4)]),(9,[(2,0,1)]),(8,[(3,0,4)]),(9,[(1,0,1)]),(8,[(2,0,4)]),(8,[(1,0,4)]),(8,[(3,0,1)]),(9,[(0,2,3)]),(8,[(0,1,4)]),(9,[(3,0,1),(1,5,3)]),(9,[(3,0,1),(3,5,3)]),(9,[(0,1,2),(1,5,4)]),(9,[(0,1,2),(3,5,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[0,1,0]],[2,3,5,6,10,11,13,14,18,19,21,22,23,26,37,39,40,41,42,43,44,46,47,53,55],[0,1,4,8,9,12,17,20,24,27,28,29,30,31,32,33,34,35,36,38,49,50,51,52,54,56,57,58,59,60,61,63])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,1024,2048,8192,16384,262144,524288,2097152,4194304,8388608,67108864,137438953472,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,140737488355328,9007199254740992,36028797018963968]
def s19_QM : List Nat := [1,2,16,256,512,4096,131072,1048576,16777216,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,274877906944,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,9223372036854775808]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 175 175 4294967295 25 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1048575]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[24,16,47,12,5,19,21,26,27,20,0,11,2,18,42,33],[39,40,43,28,22,3,7,41,72,55,32,44,81,100,14,61],[92,68,131,80,45,107,6,96,120,122,15,66,1,48,91,93],[95,162,130,170,124,37,65,126,23,125,128,166,10,106,115,117],[138,135,241,97,109,114,121,127,142,212,63,111,112,139,178,141],[179,185,198,54,67,86,149,153,181,182,184,219,35,57,133,161],[192,195,196,197,215,218,221,251,269,50,176,183,187,188,190,191],[199,200,248,266,49,56,58,175,177,180,189,193,194,206,211,222],[224,239,249,265,267,30,85,476,201,4,207,208,210,213,216,238],[240,361,260,263,264,370,271,29,372,421,434,442,451,471,531,169],[186,203,204,205,209,322,220,225,233,242,243,244,245,246,351,352],[250,252,256,362,258,259,262,368,268,270,376,377,272,378,273,380],[383,385,274,286,294,307,820,353,359,73,74,78,397,414,415,416],[447,448,88,474,526,546,563,577,607,101,146,158,202,214,326,223],[334,337,234,235,236,338,237,247,253,364,371,345,382,278,31,671],[46,51,288,297,298,302,304,305,62,328,335,360,381,384,388,396],[408,409,79,411,413,417,418,419,432,83,439]]
def s19_d_2 : List (List Nat) := [[w21,w338,w4],[w21,w115,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 2 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w21,w2,w4,w339],[w21,w14,w340,w4],[w341,w21,w14,w2],[w8,w21,w41,w3],[w21,w41,w10,w4],[w21,w2,w4,w116],[w20,w21,w53,w2],[w21,w14,w7,w10],[w21,w14,w12,w4],[w6,w9,w115,w4],[w6,w14,w7,w84],[w6,w0,w7,w206],[w61,w0,w7,w49],[w0,w7,w49,w169],[w6,w0,w7,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 2) (nx := s19_x_2) (decHints s19_P 3 [65228962879]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 15 = s19_d_3.length := rfl
def s19_d_4_0 : List (List Nat) := [[w6,w0,w1,w7,w137],[w21,w0,w2,w4,w72],[w6,w0,w1,w7,w138],[w42,w0,w1,w7,w10],[w42,w0,w1,w12,w4],[w6,w0,w1,w7,w85],[w42,w0,w1,w7,w85],[w42,w0,w1,w208,w4],[w9,w2,w4,w11,w139],[w8,w9,w41,w3,w11],[w21,w14,w2,w4,w11],[w342,w21,w2,w4,w3],[w21,w14,w2,w4,w117],[w21,w41,w2,w4,w3],[w21,w53,w2,w4,w3],[w65,w21,w2,w4,w3],[w21,w14,w7,w2,w3],[w8,w21,w14,w2,w3],[w21,w14,w10,w2,w4],[w13,w21,w14,w2,w4],[w21,w14,w2,w4,w16],[w20,w21,w14,w2,w4],[w6,w8,w9,w41,w3],[w6,w9,w41,w10,w4],[w6,w9,w2,w4,w116],[w6,w20,w9,w53,w2],[w6,w9,w14,w7,w10],[w6,w14,w2,w84,w4],[w6,w9,w14,w12,w4],[w9,w5,w115,w4,w3],[w9,w5,w7,w140,w3],[w5,w14,w7,w84,w3],[w21,w0,w2,w4,w55],[w106,w2,w4,w18,w30],[w21,w2,w4,w18,w30],[w21,w0,w1,w7,w10],[w21,w0,w1,w12,w4],[w6,w0,w1,w7,w84],[w6,w0,w1,w115,w4],[w6,w56,w2,w4,w118],[w6,w0,w1,w7,w119],[w6,w50,w1,w7,w10],[w6,w0,w2,w209,w4],[w6,w51,w0,w7,w10],[w6,w0,w1,w7,w141],[w86,w5,w7,w57,w3],[w6,w0,w1,w7,w142],[w6,w0,w1,w7,w143],[w98,w0,w1,w7,w11],[w6,w0,w76,w7,w10],[w6,w0,w76,w12,w4],[w6,w77,w1,w7,w10],[w6,w77,w1,w12,w4],[w6,w0,w1,w12,w170],[w6,w0,w1,w7,w210],[w6,w56,w1,w7,w10],[w6,w0,w2,w206,w4],[w6,w56,w1,w12,w4],[w6,w61,w0,w7,w10],[w61,w0,w49,w2,w4],[w6,w61,w0,w12,w4],[w0,w46,w1,w7,w49],[w6,w0,w1,w12,w171],[w6,w0,w1,w7,w211]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_0 : LevelN true s19_T 4 s19_d_4_0 := levelStep_fast (nl := 15) (nx := s19_x_3) (decHints s19_P 33 [17662891227339750463,2256852206550327267,16426069515464279038,17735001601691746079,2234909250847448835,1014424201751884278]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_1 : List (List Nat) := [[w54,w0,w1,w7,w49],[w6,w0,w1,w12,w172],[w6,w0,w1,w99,w12],[w0,w1,w66,w35,w23],[w6,w0,w1,w7,w212],[w67,w0,w1,w7,w49],[w6,w0,w120,w7,w10],[w6,w121,w1,w7,w10],[w6,w0,w1,w7,w213],[w6,w122,w0,w1,w12],[w0,w1,w7,w49,w37],[w6,w343,w0,w1,w12],[w6,w0,w1,w66,w12],[w123,w0,w1,w7,w173],[w6,w214,w0,w1,w7],[w144,w0,w1,w7,w49],[w6,w0,w174,w7,w10],[w6,w175,w1,w7,w10],[w6,w0,w1,w7,w344],[w6,w0,w7,w10,w169],[w6,w215,w1,w7,w10],[w0,w1,w99,w7,w49],[w216,w0,w1,w7,w10],[w124,w0,w1,w7,w10],[w6,w0,w125,w7,w10],[w6,w126,w1,w7,w10],[w6,w86,w1,w7,w10],[w6,w100,w0,w7,w10],[w217,w0,w1,w7,w173],[w6,w345,w0,w1,w7],[w6,w0,w174,w12,w4],[w6,w175,w1,w12,w4],[w6,w0,w12,w346,w4],[w6,w347,w1,w12,w4],[w348,w0,w1,w12,w4],[w124,w0,w1,w12,w4],[w6,w0,w218,w12,w4],[w6,w219,w1,w12,w4],[w6,w220,w1,w12,w4],[w6,w221,w0,w12,w4],[w124,w0,w1,w7,w349],[w0,w5,w7,w207,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_1 : LevelN true s19_T 4 s19_d_4_1 := levelStep_fast (nl := 15) (nx := s19_x_3) (decHints s19_P 11 [8573204381986716330,999338]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4 : List (List Nat) := (s19_d_4_0 ++ s19_d_4_1)
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := (LevelN_append s19_l_4_0 s19_l_4_1)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 106 = s19_d_4.length := by decide +kernel
def s19_d_5_0 : List (List Nat) := [[w222,w6,w0,w1,w2,w4],[w6,w0,w1,w2,w4,w223],[w6,w15,w0,w2,w4,w224],[w6,w0,w1,w7,w2,w78],[w6,w8,w0,w1,w2,w78],[w6,w0,w1,w137,w2,w4],[w0,w5,w1,w7,w137,w3],[w6,w25,w0,w1,w7,w10],[w6,w0,w1,w2,w225,w4],[w6,w25,w0,w1,w12,w4],[w6,w226,w0,w1,w2,w4],[w25,w5,w227,w7,w2,w3],[w228,w6,w0,w1,w2,w4],[w6,w0,w1,w2,w4,w229],[w19,w9,w2,w4,w3,w230],[w6,w9,w0,w2,w4,w72],[w6,w0,w1,w7,w2,w72],[w6,w8,w0,w1,w2,w72],[w6,w0,w1,w138,w2,w4],[w0,w5,w1,w7,w138,w3],[w19,w101,w9,w7,w2,w3],[w8,w19,w101,w9,w2,w3],[w19,w21,w0,w2,w4,w3],[w6,w19,w0,w1,w7,w10],[w6,w0,w1,w2,w231,w4],[w6,w19,w0,w1,w12,w4],[w6,w232,w0,w1,w2,w4],[w38,w0,w1,w2,w4,w350],[w38,w351,w0,w1,w2,w4],[w0,w1,w7,w2,w3,w127],[w8,w0,w1,w2,w3,w127],[w42,w0,w1,w7,w2,w3],[w42,w8,w0,w1,w2,w3],[w42,w0,w1,w10,w2,w4],[w42,w13,w0,w1,w2,w4],[w42,w0,w1,w2,w4,w16],[w42,w20,w0,w1,w2,w4],[w8,w38,w0,w1,w7,w3],[w38,w0,w1,w7,w10,w3],[w0,w1,w2,w352,w4,w3],[w0,w1,w2,w4,w353,w3],[w38,w0,w1,w12,w4,w3],[w354,w0,w1,w2,w4,w3],[w145,w6,w0,w1,w2,w4],[w102,w0,w1,w7,w3,w11],[w6,w102,w0,w1,w7,w3],[w6,w0,w1,w2,w4,w233],[w0,w1,w7,w2,w17,w11],[w8,w0,w1,w2,w17,w11],[w6,w0,w1,w7,w2,w17],[w6,w8,w0,w1,w2,w17],[w6,w0,w1,w85,w2,w4],[w0,w5,w1,w7,w10,w17],[w0,w5,w1,w7,w85,w3],[w44,w0,w1,w2,w4,w17],[w47,w0,w1,w2,w4,w17],[w0,w5,w1,w12,w4,w17],[w0,w48,w1,w2,w4,w17],[w0,w1,w7,w2,w17,w117],[w8,w0,w1,w2,w17,w117],[w42,w0,w1,w7,w2,w17],[w42,w8,w0,w1,w2,w17],[w42,w0,w1,w85,w2,w4],[w42,w145,w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_0 : LevelN true s19_T 5 s19_d_5_0 := levelStep_fast (nl := 106) (nx := s19_x_4) (decHints s19_P 20 [17424687817211046975,2247847203365396466,18320416777229824437,3523026769]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_1 : List (List Nat) := [[w42,w0,w1,w2,w4,w234],[w42,w235,w0,w1,w2,w4],[w8,w0,w5,w1,w7,w17],[w0,w5,w1,w7,w85,w17],[w8,w0,w5,w236,w2,w17],[w355,w0,w1,w2,w4,w17],[w356,w0,w1,w2,w4,w17],[w0,w5,w1,w208,w4,w17],[w0,w357,w1,w2,w4,w17],[w8,w79,w0,w5,w1,w7],[w237,w9,w5,w2,w4,w3],[w9,w5,w2,w4,w3,w238],[w9,w107,w5,w7,w2,w3],[w8,w9,w107,w5,w2,w3],[w5,w239,w14,w2,w4,w3],[w9,w5,w240,w2,w4,w3],[w241,w9,w5,w2,w4,w3],[w9,w41,w2,w4,w3,w11],[w9,w53,w2,w4,w3,w11],[w65,w9,w2,w4,w3,w11],[w9,w14,w7,w2,w3,w11],[w8,w9,w14,w2,w3,w11],[w21,w5,w14,w2,w4,w3],[w6,w21,w14,w2,w4,w3],[w21,w14,w2,w4,w3],[w6,w9,w41,w2,w4,w3],[w6,w9,w53,w2,w4,w3],[w6,w65,w9,w2,w4,w3],[w6,w9,w14,w7,w2,w3],[w6,w8,w9,w14,w2,w3],[w6,w9,w14,w10,w2,w4],[w6,w13,w9,w14,w2,w4],[w6,w9,w14,w2,w4,w16],[w6,w20,w9,w14,w2,w4],[w9,w5,w2,w4,w3,w139],[w242,w9,w5,w2,w4,w3],[w8,w9,w5,w41,w4,w3],[w8,w9,w5,w41,w3],[w9,w5,w41,w10,w4,w3],[w243,w9,w5,w2,w4,w3],[w9,w5,w2,w4,w3,w116],[w8,w9,w5,w53,w2,w3],[w20,w9,w5,w53,w2,w3],[w9,w5,w140,w2,w4,w3],[w65,w9,w5,w7,w2,w3],[w65,w8,w9,w5,w2,w3],[w5,w14,w2,w146,w4,w3],[w8,w9,w5,w14,w7,w3],[w5,w14,w7,w2,w146,w3],[w9,w5,w14,w7,w10,w3],[w9,w5,w147,w2,w4,w3],[w8,w9,w5,w147,w2,w3],[w5,w14,w2,w84,w4,w3],[w44,w9,w14,w2,w4,w3],[w244,w9,w5,w2,w4,w3],[w47,w9,w14,w2,w4,w3],[w245,w9,w5,w2,w4,w3],[w9,w5,w246,w2,w4,w3],[w9,w5,w14,w12,w4,w3],[w9,w48,w14,w2,w4,w3],[w9,w5,w247,w2,w4,w3],[w28,w21,w0,w2,w4,w3],[w9,w68,w5,w1,w7,w3],[w6,w9,w0,w2,w4,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_1 : LevelN true s19_T 5 s19_d_5_1 := levelStep_fast (nl := 106) (nx := s19_x_4) (decHints s19_P 81 [284239003447852575,17426150018073624351,4587782574795857249,3746519784972346610,17739420479591216191,4608298558443110258,5980023033480307701,18252933097593305135,4567766230046748436,9227308063999179840,4592623920678379294,9725645870522988277,17415345906849353404,16835818188580]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_2 : List (List Nat) := [[w26,w21,w0,w2,w4,w3],[w9,w2,w4,w18,w11,w30],[w6,w9,w2,w4,w18,w30],[w9,w5,w7,w2,w18,w30],[w8,w9,w5,w2,w18,w30],[w106,w0,w2,w4,w3,w30],[w21,w0,w2,w4,w3,w30],[w9,w0,w5,w7,w176,w3],[w42,w106,w0,w1,w2,w4],[w106,w0,w1,w7,w2,w3],[w8,w106,w0,w1,w2,w3],[w54,w21,w0,w2,w4,w3],[w21,w0,w1,w7,w2,w3],[w8,w21,w0,w1,w2,w3],[w21,w0,w1,w10,w2,w4],[w13,w21,w0,w1,w2,w4],[w21,w0,w1,w2,w4,w16],[w20,w21,w0,w1,w2,w4],[w6,w358,w0,w2,w4,w3],[w6,w9,w0,w1,w7,w10],[w6,w0,w1,w2,w84,w4],[w6,w248,w0,w1,w2,w4],[w6,w249,w0,w1,w2,w4],[w6,w9,w0,w1,w12,w4],[w6,w250,w0,w1,w2,w4],[w177,w0,w5,w1,w7,w3],[w0,w359,w5,w7,w2,w3],[w0,w5,w1,w7,w84,w3],[w360,w0,w1,w2,w4,w3],[w361,w0,w1,w2,w4,w3],[w0,w362,w1,w2,w4,w3],[w0,w1,w2,w4,w11,w139],[w8,w0,w1,w41,w3,w11],[w6,w363,w0,w2,w4,w3],[w6,w8,w0,w1,w41,w3],[w6,w0,w1,w41,w10,w4],[w6,w0,w1,w2,w4,w116],[w6,w20,w0,w1,w53,w2],[w6,w0,w1,w14,w7,w10],[w6,w0,w1,w14,w12,w4],[w0,w5,w1,w115,w4,w3],[w0,w5,w1,w7,w140,w3],[w8,w178,w0,w5,w1,w3],[w0,w5,w364,w7,w2,w3],[w6,w0,w1,w2,w4,w251],[w0,w5,w1,w7,w252,w3],[w15,w0,w2,w4,w11,w253],[w6,w15,w0,w2,w4,w118],[w6,w15,w0,w1,w7,w10],[w6,w15,w0,w1,w12,w4],[w15,w87,w0,w5,w7,w3],[w15,w0,w5,w7,w57,w3],[w15,w148,w0,w7,w2,w3],[w15,w0,w5,w7,w2,w254],[w6,w0,w1,w2,w4,w255],[w6,w56,w88,w2,w4,w3],[w6,w32,w0,w1,w12,w4],[w6,w0,w1,w2,w4,w256],[w6,w28,w0,w1,w12,w4],[w257,w6,w0,w1,w2,w4],[w87,w0,w1,w7,w3,w11],[w6,w87,w0,w1,w7,w3],[w6,w0,w258,w2,w4,w118],[w6,w0,w1,w7,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_2 : LevelN true s19_T 5 s19_d_5_2 := levelStep_fast (nl := 106) (nx := s19_x_4) (decHints s19_P 48 [62934878952685135,17424725909384922617,6846866916090593266,17426449187648509169,1944797595250663189,17460287483315289615,4571707981563969504,8572161901201401333,41362180494783071]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_3 : List (List Nat) := [[w6,w8,w0,w1,w2,w62],[w6,w0,w1,w119,w2,w4],[w45,w0,w1,w2,w4,w118],[w0,w5,w1,w7,w119,w3],[w6,w56,w69,w2,w4,w3],[w6,w33,w0,w1,w7,w10],[w6,w0,w1,w2,w259,w4],[w6,w260,w0,w1,w2,w4],[w50,w1,w7,w2,w3,w11],[w51,w0,w7,w2,w3,w11],[w6,w50,w1,w7,w2,w3],[w6,w50,w1,w10,w2,w4],[w6,w13,w50,w1,w2,w4],[w6,w51,w0,w7,w2,w3],[w6,w51,w0,w10,w2,w4],[w6,w13,w51,w0,w2,w4],[w6,w0,w1,w7,w10,w40],[w6,w0,w1,w128,w10,w4],[w50,w5,w1,w7,w10,w3],[w0,w5,w2,w209,w4,w3],[w44,w50,w1,w2,w4,w3],[w51,w0,w5,w7,w10,w3],[w0,w5,w2,w365,w4,w3],[w44,w51,w0,w2,w4,w3],[w0,w5,w1,w7,w261,w3],[w0,w5,w2,w366,w4,w3],[w0,w5,w2,w367,w4,w3],[w6,w0,w1,w129,w10,w4],[w0,w5,w262,w89,w4,w3],[w0,w5,w1,w7,w263,w3],[w6,w31,w0,w1,w7,w10],[w0,w1,w2,w4,w264,w11],[w265,w6,w0,w1,w2,w4],[w68,w0,w1,w7,w3,w11],[w6,w68,w0,w1,w7,w3],[w6,w13,w68,w0,w1,w4],[w6,w58,w1,w2,w4,w368],[w6,w0,w1,w7,w2,w55],[w6,w8,w0,w1,w2,w55],[w6,w0,w1,w141,w2,w4],[w0,w5,w1,w7,w141,w3],[w6,w26,w0,w1,w7,w10],[w6,w0,w1,w2,w266,w4],[w6,w267,w0,w1,w2,w4],[w8,w43,w0,w1,w7,w3],[w0,w1,w7,w59,w3,w11],[w6,w0,w1,w7,w59,w3],[w6,w13,w0,w1,w59,w4],[w6,w0,w1,w12,w4,w18],[w0,w5,w1,w7,w179,w3],[w70,w5,w1,w7,w59,w3],[w0,w5,w1,w7,w59,w23],[w71,w0,w5,w1,w7,w59],[w0,w5,w1,w12,w103,w3],[w0,w1,w7,w57,w3,w11],[w6,w0,w1,w7,w57,w3],[w6,w13,w0,w1,w57,w4],[w0,w5,w7,w57,w369,w3],[w0,w5,w1,w12,w104,w3],[w22,w6,w370,w2,w4,w3],[w22,w6,w0,w1,w12,w4],[w180,w0,w5,w1,w7,w3],[w22,w5,w227,w7,w2,w3],[w0,w5,w63,w2,w4,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_3 : LevelN true s19_T 5 s19_d_5_3 := levelStep_fast (nl := 106) (nx := s19_x_4) (decHints s19_P 27 [16084027393975712047,18045821427314455361,13416114498203224994,13405838462791299504,989509360]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_4 : List (List Nat) := [[w0,w5,w63,w2,w4,w23],[w8,w0,w5,w63,w7,w3],[w0,w5,w63,w7,w2,w23],[w8,w81,w5,w1,w7,w3],[w45,w0,w1,w2,w4,w23],[w8,w45,w0,w1,w7,w3],[w45,w0,w1,w7,w2,w23],[w8,w0,w5,w1,w181,w3],[w6,w0,w1,w2,w4,w268],[w6,w0,w24,w1,w12,w4],[w6,w0,w269,w1,w2,w4],[w270,w6,w0,w1,w2,w4],[w6,w130,w0,w1,w7,w3],[w6,w0,w1,w7,w2,w90],[w6,w8,w0,w1,w2,w90],[w6,w0,w1,w142,w2,w4],[w0,w5,w1,w7,w142,w3],[w6,w0,w29,w1,w7,w10],[w6,w0,w1,w2,w271,w4],[w6,w0,w272,w1,w2,w4],[w6,w182,w0,w1,w2,w4],[w6,w0,w1,w149,w10,w4],[w6,w0,w1,w7,w2,w108],[w6,w0,w1,w143,w2,w4],[w0,w5,w1,w7,w143,w3],[w6,w36,w0,w1,w7,w10],[w6,w0,w1,w2,w273,w4],[w0,w1,w7,w82,w3,w11],[w0,w125,w7,w2,w3,w11],[w126,w1,w7,w2,w3,w11],[w0,w1,w7,w2,w91,w11],[w371,w0,w1,w7,w2,w3],[w86,w1,w7,w2,w3,w11],[w100,w0,w7,w2,w3,w11],[w83,w0,w1,w7,w35,w3],[w0,w5,w1,w7,w35,w23],[w71,w0,w5,w1,w7,w35],[w6,w0,w5,w1,w12,w37],[w0,w5,w1,w12,w37,w3],[w98,w0,w5,w1,w7,w3],[w6,w0,w5,w1,w7,w12],[w0,w5,w1,w7,w66,w10],[w109,w0,w5,w1,w7,w10],[w6,w0,w1,w7,w2,w150],[w6,w0,w131,w1,w7,w10],[w6,w0,w1,w7,w2,w183],[w6,w83,w0,w1,w7,w10],[w6,w8,w0,w1,w2,w184],[w6,w0,w274,w1,w12,w4],[w6,w275,w0,w1,w12,w4],[w6,w0,w76,w7,w2,w3],[w6,w8,w0,w76,w2,w3],[w6,w0,w76,w10,w2,w4],[w6,w13,w0,w76,w2,w4],[w6,w0,w76,w2,w4,w16],[w6,w20,w0,w76,w2,w4],[w6,w77,w1,w7,w2,w3],[w6,w8,w77,w1,w2,w3],[w6,w77,w1,w10,w2,w4],[w6,w13,w77,w1,w2,w4],[w6,w77,w1,w2,w4,w16],[w6,w20,w77,w1,w2,w4],[w6,w0,w1,w7,w185,w3],[w6,w13,w0,w1,w185,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_4 : LevelN true s19_T 5 s19_d_5_4 := levelStep_fast (nl := 106) (nx := s19_x_4) (decHints s19_P 26 [16451380174646342067,13488228167306227616,17676413738852004593,17501233540857884500,736781]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_5 : List (List Nat) := [[w6,w0,w1,w2,w170,w16],[w73,w6,w0,w1,w7,w10],[w6,w0,w1,w210,w2,w4],[w73,w6,w0,w1,w12,w4],[w6,w372,w0,w1,w2,w4],[w6,w56,w1,w7,w2,w3],[w6,w8,w56,w1,w2,w3],[w6,w56,w1,w10,w2,w4],[w6,w13,w56,w1,w2,w4],[w6,w56,w1,w2,w4,w16],[w6,w20,w56,w1,w2,w4],[w6,w61,w0,w7,w2,w3],[w6,w8,w61,w0,w2,w3],[w6,w61,w0,w10,w2,w4],[w6,w13,w61,w0,w2,w4],[w6,w61,w0,w2,w4,w16],[w6,w20,w61,w0,w2,w4],[w6,w8,w186,w0,w1,w3],[w6,w186,w0,w1,w10,w4],[w6,w20,w276,w0,w1,w2],[w6,w0,w46,w1,w7,w10],[w0,w46,w1,w49,w2,w4],[w6,w0,w46,w1,w12,w4],[w6,w0,w1,w7,w187,w3],[w6,w13,w0,w1,w187,w4],[w6,w0,w1,w2,w171,w16],[w54,w6,w0,w1,w7,w10],[w6,w0,w1,w211,w2,w4],[w54,w0,w1,w49,w2,w4],[w54,w6,w0,w1,w12,w4],[w6,w373,w0,w1,w2,w4],[w6,w58,w0,w1,w7,w10],[w6,w58,w0,w1,w12,w4],[w6,w0,w1,w2,w172,w16],[w110,w6,w0,w1,w12,w4],[w6,w374,w0,w1,w2,w4],[w6,w0,w1,w99,w2,w16],[w6,w0,w1,w35,w4,w23],[w6,w0,w1,w7,w35,w16],[w6,w20,w0,w1,w7,w35],[w0,w1,w7,w66,w35,w3],[w109,w0,w1,w7,w35,w3],[w6,w0,w1,w7,w111,w3],[w6,w0,w1,w7,w35,w23],[w6,w71,w0,w1,w7,w35],[w6,w0,w1,w35,w12,w4],[w6,w0,w1,w375,w2,w4],[w6,w0,w1,w151,w35,w4],[w6,w0,w1,w7,w152,w3],[w6,w13,w0,w1,w152,w4],[w67,w6,w0,w1,w7,w10],[w6,w0,w1,w212,w2,w4],[w67,w0,w1,w49,w2,w4],[w6,w0,w1,w2,w92,w23],[w6,w0,w1,w7,w10,w92],[w6,w0,w1,w277,w10,w4],[w6,w0,w120,w7,w2,w3],[w6,w0,w120,w10,w2,w4],[w6,w13,w0,w120,w2,w4],[w6,w121,w1,w7,w2,w3],[w6,w121,w1,w10,w2,w4],[w6,w13,w121,w1,w2,w4],[w6,w0,w1,w10,w111,w4],[w6,w13,w0,w1,w111,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_5 : LevelN true s19_T 5 s19_d_5_5 := levelStep_fast (nl := 106) (nx := s19_x_4) (decHints s19_P 61 [1007752844082995423,12484505687669399390,7930265752195429807,12670586936251441375,17847720175946668792,5042816671882588058,17821271105869313615,16643892934984311637,8001672848769707787,809146034393384959,3140147211661695]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_6 : List (List Nat) := [[w6,w182,w0,w1,w111,w4],[w132,w6,w0,w1,w7,w10],[w6,w0,w1,w213,w2,w4],[w6,w122,w0,w1,w7,w3],[w6,w122,w0,w1,w2,w16],[w6,w0,w1,w2,w37,w23],[w6,w0,w1,w7,w10,w37],[w0,w1,w49,w2,w37,w4],[w6,w0,w1,w12,w37,w3],[w6,w0,w1,w12,w2,w37],[w6,w0,w1,w12,w37],[w6,w376,w0,w1,w2,w37],[w6,w0,w1,w66,w2,w16],[w6,w8,w0,w1,w7,w23],[w6,w0,w1,w12,w4,w23],[w6,w8,w71,w0,w1,w7],[w6,w98,w0,w1,w7,w3],[w6,w0,w1,w7,w49,w4],[w6,w0,w1,w7,w12],[w6,w0,w1,w7,w82,w3],[w6,w123,w0,w1,w7,w2],[w144,w6,w0,w1,w7,w10],[w6,w0,w1,w66,w2,w23],[w6,w0,w1,w7,w66,w10],[w6,w0,w174,w7,w2,w3],[w6,w175,w1,w7,w2,w3],[w109,w6,w0,w1,w7,w10],[w6,w0,w7,w2,w169,w3],[w6,w215,w1,w7,w2,w3],[w6,w0,w1,w99,w2,w23],[w6,w0,w1,w99,w7,w10],[w216,w0,w1,w7,w2,w3],[w124,w0,w1,w7,w2,w3],[w6,w0,w125,w7,w2,w3],[w6,w126,w1,w7,w2,w3],[w6,w0,w1,w7,w2,w91],[w6,w133,w0,w1,w7,w10],[w6,w86,w1,w7,w2,w3],[w6,w100,w0,w7,w2,w3],[w6,w0,w1,w7,w10,w74],[w6,w70,w0,w1,w7,w10],[w6,w0,w1,w7,w2,w188],[w6,w112,w0,w1,w7,w10],[w6,w0,w1,w7,w12,w23],[w6,w217,w0,w1,w7,w2],[w6,w0,w1,w7,w49],[w278,w6,w8,w0,w1,w2],[w6,w8,w0,w1,w2,w279],[w6,w13,w0,w1,w12,w4],[w6,w13,w0,w1,w82,w4],[w6,w13,w280,w1,w2,w4],[w6,w13,w281,w0,w2,w4],[w6,w64,w0,w1,w12,w4],[w144,w6,w0,w1,w12,w4],[w6,w0,w1,w12,w377,w4],[w109,w6,w0,w1,w12,w4],[w6,w0,w1,w378,w12,w4],[w6,w282,w0,w1,w12,w4],[w6,w0,w1,w12,w283,w4],[w6,w284,w0,w1,w12,w4],[w6,w285,w0,w1,w12,w4],[w123,w0,w1,w2,w173,w4],[w379,w123,w0,w1,w2,w4],[w6,w214,w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_6 : LevelN true s19_T 5 s19_d_5_6 := levelStep_fast (nl := 106) (nx := s19_x_4) (decHints s19_P 129 [18207850921028219775,8426703797181741770,17689982083184685306,5694795453772708546,12664422179001872295,17356788291548475578,11606022268281415422,16102609882582085855,9194082154647650288,10951206091054084346,5773041944104886751,134988113591532415,17418005423715239925,3387542823413235588,13806626538217648560,6912759304582143472,6894306315799277751,9184842925632196085,1797093742126027518,17550524067330194271,3167595263129935688,986035877148666428]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_7 : List (List Nat) := [[w8,w86,w5,w1,w7,w3],[w8,w100,w0,w5,w7,w3],[w8,w0,w134,w1,w7,w3],[w135,w0,w5,w1,w7,w3],[w135,w0,w48,w1,w7,w3],[w0,w1,w7,w2,w3,w380],[w148,w0,w1,w7,w10,w3],[w0,w5,w125,w7,w10,w3],[w126,w5,w1,w7,w10,w3],[w0,w5,w1,w7,w10,w91],[w0,w1,w7,w2,w91,w381],[w124,w0,w1,w7,w2,w254],[w0,w5,w1,w7,w119,w91],[w86,w5,w1,w7,w10,w3],[w100,w0,w5,w7,w10,w3],[w0,w5,w1,w7,w10,w188],[w0,w5,w1,w7,w10,w150],[w0,w286,w5,w1,w7,w10],[w382,w0,w5,w1,w7,w23],[w135,w0,w134,w1,w7,w3],[w44,w383,w1,w2,w4,w3],[w44,w384,w0,w2,w4,w3],[w385,w5,w1,w2,w4,w3],[w153,w386,w5,w2,w4,w3],[w0,w5,w1,w2,w387,w3],[w0,w5,w1,w12,w93,w3],[w47,w388,w1,w2,w4,w3],[w47,w389,w0,w2,w4,w3],[w390,w0,w1,w12,w4,w3],[w0,w5,w218,w12,w4,w3],[w219,w5,w1,w12,w4,w3],[w0,w5,w1,w12,w4,w91],[w220,w5,w1,w12,w4,w3],[w221,w0,w5,w12,w4,w3],[w391,w48,w1,w2,w4,w3],[w392,w0,w48,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_7 : LevelN true s19_T 5 s19_d_5_7 := levelStep_fast (nl := 106) (nx := s19_x_4) (decHints s19_P 15 [1287967892314651519,17888162422034753783,17622375463811932024,46092573]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5 : List (List Nat) := (((s19_d_5_0 ++ s19_d_5_1) ++ (s19_d_5_2 ++ s19_d_5_3)) ++ ((s19_d_5_4 ++ s19_d_5_5) ++ (s19_d_5_6 ++ s19_d_5_7)))
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := (LevelN_append (LevelN_append (LevelN_append s19_l_5_0 s19_l_5_1) (LevelN_append s19_l_5_2 s19_l_5_3)) (LevelN_append (LevelN_append s19_l_5_4 s19_l_5_5) (LevelN_append s19_l_5_6 s19_l_5_7)))
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 484 = s19_d_5.length := by decide +kernel
def s19_d_6_0 : List (List Nat) := [[w0,w5,w1,w2,w4,w3,w393],[w222,w0,w5,w1,w2,w4,w3],[w15,w189,w0,w5,w2,w4,w3],[w6,w189,w0,w1,w2,w4,w3],[w394,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w223],[w15,w154,w0,w5,w2,w4,w3],[w6,w154,w0,w1,w2,w4,w3],[w8,w154,w0,w5,w1,w2,w3],[w15,w0,w5,w2,w4,w3,w224],[w6,w0,w1,w2,w4,w3,w78],[w6,w0,w1,w2,w4,w78],[w0,w5,w1,w2,w4,w78,w30],[w39,w0,w5,w1,w2,w4,w78],[w0,w5,w1,w7,w2,w3,w78],[w8,w0,w5,w1,w2,w3,w78],[w0,w5,w1,w137,w2,w4,w3],[w6,w15,w0,w75,w2,w4,w3],[w15,w0,w75,w5,w7,w2,w3],[w8,w15,w0,w75,w5,w2,w3],[w6,w25,w0,w1,w7,w2,w3],[w6,w8,w25,w0,w1,w2,w3],[w6,w25,w0,w1,w10,w2,w4],[w6,w13,w25,w0,w1,w2,w4],[w6,w25,w0,w1,w2,w4,w16],[w6,w20,w25,w0,w1,w2,w4],[w0,w5,w395,w1,w2,w4,w3],[w396,w0,w5,w1,w2,w4,w3],[w0,w5,w397,w1,w2,w4,w3],[w398,w0,w5,w1,w2,w4,w3],[w399,w0,w5,w1,w2,w4,w3],[w400,w0,w5,w1,w2,w4,w3],[w0,w5,w401,w1,w2,w4,w3],[w402,w0,w5,w1,w2,w4,w3],[w403,w0,w5,w1,w2,w4,w3],[w404,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w287,w4,w3],[w8,w25,w0,w5,w1,w7,w3],[w0,w5,w1,w7,w2,w287,w3],[w25,w5,w1,w7,w2,w74,w3],[w25,w0,w5,w1,w7,w10,w3],[w288,w0,w5,w1,w2,w4,w3],[w8,w288,w0,w5,w1,w2,w3],[w0,w5,w1,w2,w225,w4,w3],[w25,w0,w5,w2,w89,w4,w3],[w94,w75,w5,w1,w2,w4,w3],[w405,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w406,w3],[w407,w0,w5,w1,w2,w4,w3],[w25,w0,w5,w1,w12,w4,w3],[w408,w0,w5,w1,w2,w4,w3],[w226,w0,w5,w1,w2,w4,w3],[w9,w0,w5,w409,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w410],[w228,w0,w5,w1,w2,w4,w3],[w6,w0,w289,w1,w2,w4,w3],[w9,w0,w5,w411,w2,w4,w3],[w412,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w229],[w6,w0,w190,w1,w2,w4,w3],[w8,w0,w190,w5,w1,w2,w3],[w19,w0,w1,w2,w4,w3,w230],[w9,w0,w5,w2,w4,w3,w72],[w6,w0,w1,w2,w4,w3,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0 : LevelN true s19_T 6 s19_d_6_0 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 85 [17434277687345806399,2258887238579807187,15972641898124759539,15130142973816337920,2236176024912744949,2273158871253767165,17436311777018053621,3793424295502673439,2247365708207838965,4701498473605111615,16137523026075991957,859783586]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1 : List (List Nat) := [[w6,w0,w1,w2,w4,w72],[w0,w5,w1,w7,w2,w3,w72],[w8,w0,w5,w1,w2,w3,w72],[w0,w5,w1,w138,w2,w4,w3],[w19,w101,w9,w2,w4,w3],[w19,w101,w0,w1,w7,w2,w3],[w8,w19,w101,w0,w1,w2,w3],[w19,w191,w9,w5,w2,w4,w3],[w19,w105,w9,w5,w2,w4,w3],[w19,w9,w5,w2,w4,w3,w18],[w6,w19,w9,w0,w2,w4,w3],[w19,w9,w0,w5,w7,w2,w3],[w8,w19,w9,w0,w5,w2,w3],[w0,w413,w5,w1,w2,w4,w3],[w414,w0,w5,w1,w2,w4,w3],[w0,w415,w5,w1,w2,w4,w3],[w0,w416,w5,w1,w2,w4,w3],[w417,w0,w5,w1,w2,w4,w3],[w418,w0,w5,w1,w2,w4,w3],[w0,w419,w5,w1,w2,w4,w3],[w0,w420,w5,w1,w2,w4,w3],[w421,w0,w5,w1,w2,w4,w3],[w422,w0,w5,w1,w2,w4,w3],[w6,w19,w0,w1,w7,w2,w3],[w6,w8,w19,w0,w1,w2,w3],[w6,w19,w0,w1,w10,w2,w4],[w6,w13,w19,w0,w1,w2,w4],[w6,w19,w0,w1,w2,w4,w16],[w6,w20,w19,w0,w1,w2,w4],[w0,w5,w1,w2,w290,w4,w3],[w8,w19,w0,w5,w1,w7,w3],[w0,w5,w1,w7,w2,w290,w3],[w83,w19,w0,w1,w7,w2,w3],[w70,w101,w5,w1,w7,w2,w3],[w19,w0,w5,w1,w7,w10,w3],[w291,w0,w5,w1,w2,w4,w3],[w8,w291,w0,w5,w1,w2,w3],[w0,w5,w1,w2,w231,w4,w3],[w19,w5,w1,w2,w292,w4,w3],[w94,w19,w5,w1,w2,w4,w3],[w423,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w424,w3],[w0,w425,w5,w1,w2,w4,w3],[w19,w0,w5,w1,w12,w4,w3],[w426,w0,w5,w1,w2,w4,w3],[w232,w0,w5,w1,w2,w4,w3],[w0,w293,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w127],[w38,w0,w5,w1,w7,w2,w3],[w8,w38,w0,w5,w1,w2,w3],[w38,w0,w293,w1,w2,w4,w3],[w38,w0,w1,w2,w4,w427,w3],[w38,w0,w428,w1,w2,w4,w3],[w38,w0,w1,w2,w4,w3,w127],[w0,w1,w2,w4,w3,w127],[w42,w0,w1,w2,w4,w3],[w38,w0,w429,w1,w2,w4,w3],[w38,w0,w1,w7,w2,w4,w3],[w38,w0,w1,w7,w2,w3],[w8,w38,w0,w1,w2,w4,w3],[w8,w38,w0,w1,w2,w3],[w38,w0,w1,w10,w2,w4,w3],[w13,w38,w0,w1,w2,w4,w3],[w38,w0,w1,w2,w52,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1 : LevelN true s19_T 6 s19_d_6_1 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 122 [17667414581456089958,5858949211200208644,1004671604383462703,15285462438828388130,17379217299302454010,17777448648908877586,1006606614904718450,13502622624596839266,17599799269135953787,5473878317548412017,4554671913981404154,12623696223252247429,18115281379090917105,17392786245074350671,16209105381347031860,6620570794155204459,1004407594367121519,17973626386049265762,1682]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_2 : List (List Nat) := [[w38,w0,w1,w2,w4,w3,w16],[w27,w38,w0,w1,w2,w4,w3],[w20,w38,w0,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w430],[w145,w0,w5,w1,w2,w4,w3],[w102,w0,w1,w2,w4,w3,w11],[w6,w102,w0,w1,w2,w4,w3],[w102,w0,w5,w1,w7,w4,w3],[w102,w0,w5,w1,w7,w3],[w431,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w233],[w155,w0,w1,w2,w4,w3,w11],[w6,w155,w0,w1,w2,w4,w3],[w8,w155,w0,w5,w1,w2,w3],[w0,w34,w5,w1,w2,w4,w17],[w0,w1,w2,w4,w3,w17,w11],[w0,w1,w2,w4,w17,w11],[w6,w0,w5,w1,w2,w4,w17],[w6,w0,w1,w2,w4,w3,w17],[w6,w0,w1,w2,w4,w17],[w0,w1,w2,w4,w3,w17,w117],[w42,w0,w1,w2,w4,w3,w17],[w0,w5,w1,w7,w2,w3,w17],[w8,w0,w5,w1,w2,w3,w17],[w0,w5,w1,w10,w2,w4,w17],[w13,w0,w5,w1,w2,w4,w17],[w0,w5,w1,w85,w2,w4,w3],[w0,w5,w1,w2,w52,w4,w17],[w0,w5,w1,w2,w4,w17,w16],[w27,w0,w5,w1,w2,w4,w17],[w20,w0,w5,w1,w2,w4,w17],[w0,w24,w5,w1,w2,w4,w17],[w0,w29,w5,w1,w2,w4,w17],[w36,w0,w5,w1,w2,w4,w17],[w0,w432,w5,w1,w2,w4,w17],[w0,w1,w2,w4,w17,w117],[w42,w0,w5,w1,w2,w4,w17],[w42,w0,w1,w2,w4,w17],[w0,w5,w1,w7,w2,w4,w17],[w0,w5,w1,w7,w2,w17],[w8,w0,w5,w1,w2,w4,w17],[w8,w0,w5,w1,w2,w17],[w0,w5,w1,w85,w2,w4,w17],[w145,w0,w5,w1,w2,w4,w17],[w0,w5,w1,w2,w433,w4,w17],[w0,w5,w1,w2,w4,w17,w234],[w434,w0,w5,w1,w2,w4,w17],[w235,w0,w5,w1,w2,w4,w17],[w79,w0,w24,w5,w1,w2,w4],[w79,w0,w29,w5,w1,w2,w4],[w36,w79,w0,w5,w1,w2,w4],[w79,w0,w5,w1,w7,w2,w4],[w79,w0,w5,w1,w7,w2],[w8,w79,w0,w5,w1,w2,w4],[w8,w79,w0,w5,w1,w2],[w9,w107,w5,w2,w4,w3],[w9,w24,w5,w14,w2,w4,w3],[w9,w29,w5,w14,w2,w4,w3],[w36,w9,w5,w14,w2,w4,w3],[w9,w34,w5,w14,w2,w4,w3],[w9,w14,w2,w4,w3,w11],[w6,w9,w5,w14,w2,w4,w3],[w6,w9,w14,w2,w4,w3],[w9,w5,w41,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_2 : LevelN true s19_T 6 s19_d_6_2 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 273 [17770375053799977311,824056412852858676,17968077196760298018,3255367694619979698,12392775098985033211,6121425413961921334,7690646433301396591,16079244529664062459,17631404390979204064,1005095340221627334,17671577348462370654,16203677878686463126,13769190915418485460,1005094404995550710,17500903295667097486,12745990352961777622,7274544554767780607,13190914654692504927,17900666001549158134,1125045546442219376,17496734114353182135,15303204013466169095,17780077531549931506,1005815417049530151,6564968392205135939,17777747439718764059,13900561154317959027,5700787739720988857,17426712969000766407,4952906055483293634,13817027023517708511,12754721822112608190,6892757821471325886,15284378215968273591,12359560435593245873,13022930970503486891,17632921091772381882,6910770535152045955,8642919876588935419,17838539303144409439,16087172273758211618,2290961]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_3 : List (List Nat) := [[w9,w5,w53,w2,w4,w3],[w65,w9,w5,w2,w4,w3],[w9,w5,w14,w7,w2,w4,w3],[w9,w5,w14,w7,w2,w3],[w8,w9,w5,w14,w2,w4,w3],[w8,w9,w5,w14,w2,w3],[w9,w5,w14,w10,w2,w4,w3],[w13,w9,w5,w14,w2,w4,w3],[w9,w5,w14,w2,w52,w4,w3],[w9,w5,w14,w2,w4,w3,w16],[w27,w9,w5,w14,w2,w4,w3],[w20,w9,w5,w14,w2,w4,w3],[w294,w9,w5,w1,w2,w4,w3],[w9,w0,w5,w435,w2,w4,w3],[w9,w0,w5,w2,w4,w3,w156],[w28,w105,w9,w5,w2,w4,w3],[w28,w9,w5,w2,w4,w3,w18],[w28,w9,w0,w2,w4,w3,w11],[w6,w28,w9,w0,w2,w4,w3],[w157,w9,w5,w1,w2,w4,w3],[w9,w68,w5,w1,w2,w4,w3],[w9,w0,w5,w2,w4,w3,w55],[w26,w9,w5,w2,w4,w3,w18],[w26,w9,w0,w2,w4,w3,w11],[w6,w26,w9,w0,w2,w4,w3],[w26,w9,w0,w5,w7,w2,w3],[w8,w26,w9,w0,w5,w2,w3],[w9,w5,w2,w4,w3,w18,w30],[w9,w5,w2,w4,w18,w30],[w9,w0,w2,w4,w3,w11,w30],[w6,w9,w0,w2,w4,w3,w30],[w9,w0,w436,w5,w2,w4,w3],[w9,w0,w5,w7,w2,w3,w30],[w8,w9,w0,w5,w2,w3,w30],[w9,w0,w5,w176,w2,w4,w3],[w9,w0,w5,w2,w295,w4,w3],[w0,w5,w239,w1,w2,w4,w3],[w0,w5,w437,w1,w2,w4,w3],[w438,w0,w5,w1,w2,w4,w3],[w0,w5,w439,w1,w2,w4,w3],[w106,w0,w1,w2,w4,w3],[w9,w0,w1,w7,w2,w3,w11],[w8,w9,w0,w1,w2,w3,w11],[w21,w0,w5,w1,w2,w4,w3],[w6,w21,w0,w1,w2,w4,w3],[w21,w0,w1,w2,w4,w3],[w54,w6,w9,w0,w2,w4,w3],[w6,w9,w0,w1,w7,w2,w3],[w6,w8,w9,w0,w1,w2,w3],[w6,w9,w0,w1,w10,w2,w4],[w6,w13,w9,w0,w1,w2,w4],[w6,w9,w0,w1,w2,w4,w16],[w6,w20,w9,w0,w1,w2,w4],[w0,w5,w1,w2,w146,w4,w3],[w8,w9,w0,w5,w1,w7,w3],[w0,w5,w1,w7,w2,w146,w3],[w112,w9,w0,w5,w7,w2,w3],[w9,w0,w5,w1,w7,w10,w3],[w177,w0,w5,w1,w2,w4,w3],[w8,w177,w0,w5,w1,w2,w3],[w8,w9,w0,w5,w236,w2,w3],[w0,w5,w1,w2,w84,w4,w3],[w44,w9,w0,w1,w2,w4,w3],[w248,w0,w5,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_3 : LevelN true s19_T 6 s19_d_6_3 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 346 [5697086453235182399,14683724760683903944,11887552344059092475,14560664780811655759,9509771857762733003,941779817621819871,14631732883287164092,9208668211581489631,18211626911530783994,4769166829997240605,13263627779631555039,6595787881585543419,18137824648626900587,12975397342776491893,2234667085007286507,17663644736122134008,2299074935185690909,18113403424622287096,2255109547896373789,2157663691656698872,8411635449627297681,5386108487240715767,16126171958397231083,15984625259548225811,18293111366377016829,4836287282785935211,5461724312404671423,2160797848497230068,1005447290163268451,4889485036886286275,8295067287449449520,18425406810610548214,5693379756169331485,5402770904104284596,4832492113312578443,18065347540142651824,16117223347774668674,13510539033567820337,15851036675215015417,13455269557763287859,4463933506753478137,2160245824950082449,16119260453908111346,2161219708573842481,4560761166460215283,2664778438864477683,12031734858305466123,15562395701416309215,3392127370474107359,4746678550774392573,11628280073043288820,296661086473896415,1287775443765556047,1144194746025989133,890570462362301431,18163366927811075877,12961605037382824543,16135270187794398193,7152597878009425984,4746523810309816799,289393518087036779,279007]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_4 : List (List Nat) := [[w0,w5,w1,w2,w4,w440,w3],[w47,w9,w0,w1,w2,w4,w3],[w249,w0,w5,w1,w2,w4,w3],[w9,w0,w5,w1,w12,w4,w3],[w441,w0,w5,w1,w2,w4,w3],[w250,w0,w5,w1,w2,w4,w3],[w9,w0,w48,w1,w2,w4,w3],[w237,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w238],[w0,w107,w5,w1,w7,w2,w3],[w8,w0,w107,w5,w1,w2,w3],[w442,w0,w5,w1,w2,w4,w3],[w443,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w240,w2,w4,w3],[w241,w0,w5,w1,w2,w4,w3],[w0,w1,w41,w2,w4,w3,w11],[w0,w1,w53,w2,w4,w3,w11],[w65,w0,w1,w2,w4,w3,w11],[w0,w1,w14,w7,w2,w3,w11],[w8,w0,w1,w14,w2,w3,w11],[w0,w5,w1,w296,w2,w4,w3],[w6,w58,w1,w14,w2,w4,w3],[w6,w0,w1,w296,w2,w4,w3],[w6,w0,w1,w41,w2,w4,w3],[w6,w0,w1,w53,w2,w4,w3],[w6,w65,w0,w1,w2,w4,w3],[w6,w0,w1,w14,w7,w2,w3],[w6,w8,w0,w1,w14,w2,w3],[w6,w0,w1,w14,w10,w2,w4],[w6,w13,w0,w1,w14,w2,w4],[w6,w0,w1,w14,w2,w4,w16],[w6,w20,w0,w1,w14,w2,w4],[w0,w5,w1,w2,w4,w3,w139],[w242,w0,w5,w1,w2,w4,w3],[w8,w0,w5,w1,w41,w4,w3],[w8,w0,w5,w1,w41,w3],[w0,w5,w1,w41,w10,w4,w3],[w243,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w116],[w8,w0,w5,w1,w53,w2,w3],[w20,w0,w5,w1,w53,w2,w3],[w0,w5,w1,w140,w2,w4,w3],[w65,w0,w5,w1,w7,w2,w3],[w65,w8,w0,w5,w1,w2,w3],[w178,w0,w5,w1,w2,w4,w3],[w8,w0,w5,w1,w14,w7,w3],[w70,w5,w1,w14,w7,w2,w3],[w178,w0,w5,w1,w7,w2,w3],[w0,w5,w1,w14,w7,w10,w3],[w0,w5,w1,w147,w2,w4,w3],[w8,w0,w5,w1,w147,w2,w3],[w44,w0,w1,w14,w2,w4,w3],[w244,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w444,w2,w4,w3],[w47,w0,w1,w14,w2,w4,w3],[w245,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w246,w2,w4,w3],[w0,w5,w1,w14,w12,w4,w3],[w0,w5,w1,w445,w2,w4,w3],[w0,w48,w1,w14,w2,w4,w3],[w0,w5,w1,w247,w2,w4,w3],[w446,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w447],[w192,w0,w5,w1,w7,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_4 : LevelN true s19_T 6 s19_d_6_4 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 141 [17396857764082217059,1005252408598458520,445926985135233918,10236108918979248607,18171802772902484977,17834253484987309927,9194082154655248730,18126895122204292602,3827488279389187989,5899597830812933617,13452202543277922293,5899634141541244400,6553739818665187574,11221053951295681172,18157312704742669069,3167520029765662383,8439168809728810489,2159777148327550789,17691579662352899909,17708468173971359005,16374513959666487051,1305469198997909695,17871446464469802485,2440794996124635677,2440841005295963128,875]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_5 : List (List Nat) := [[w8,w192,w0,w5,w1,w2,w3],[w0,w5,w1,w2,w4,w3,w448],[w449,w0,w5,w1,w2,w4,w3],[w0,w193,w1,w2,w4,w3,w11],[w6,w0,w193,w1,w2,w4,w3],[w450,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w251],[w0,w158,w1,w2,w4,w3,w11],[w6,w0,w158,w1,w2,w4,w3],[w8,w0,w158,w5,w1,w2,w3],[w0,w1,w2,w4,w3,w136,w11],[w6,w0,w1,w2,w4,w3,w136],[w0,w5,w1,w7,w2,w3,w136],[w8,w0,w5,w1,w2,w3,w136],[w0,w5,w1,w252,w2,w4,w3],[w0,w5,w451,w1,w2,w4,w3],[w0,w5,w452,w1,w2,w4,w3],[w453,w0,w5,w1,w2,w4,w3],[w0,w5,w454,w1,w2,w4,w3],[w15,w0,w88,w2,w4,w3,w11],[w15,w0,w69,w2,w4,w3,w11],[w22,w113,w1,w2,w4,w3,w11],[w15,w0,w1,w7,w2,w3,w11],[w8,w15,w0,w1,w2,w3,w11],[w297,w0,w5,w1,w2,w4,w3],[w6,w297,w0,w1,w2,w4,w3],[w6,w15,w46,w1,w2,w4,w3],[w73,w6,w113,w1,w2,w4,w3],[w6,w15,w0,w88,w2,w4,w3],[w6,w15,w0,w69,w2,w4,w3],[w22,w6,w113,w1,w2,w4,w3],[w6,w15,w0,w1,w7,w2,w3],[w6,w8,w15,w0,w1,w2,w3],[w6,w15,w0,w1,w10,w2,w4],[w6,w13,w15,w0,w1,w2,w4],[w6,w15,w0,w1,w2,w4,w16],[w6,w20,w15,w0,w1,w2,w4],[w15,w298,w0,w5,w2,w4,w3],[w15,w159,w0,w5,w2,w4,w3],[w15,w0,w5,w2,w4,w3,w253],[w15,w160,w0,w5,w2,w4,w3],[w15,w87,w0,w5,w2,w4,w3],[w15,w0,w5,w2,w4,w3,w118],[w15,w0,w5,w69,w7,w2,w3],[w8,w15,w0,w5,w69,w2,w3],[w15,w0,w161,w5,w2,w4,w3],[w15,w0,w5,w57,w2,w4,w3],[w15,w0,w5,w2,w104,w4,w3],[w22,w113,w5,w1,w7,w2,w3],[w22,w8,w113,w5,w1,w2,w3],[w0,w5,w1,w2,w299,w4,w3],[w8,w15,w0,w5,w1,w7,w3],[w0,w5,w1,w7,w2,w299,w3],[w15,w5,w1,w7,w2,w74,w3],[w15,w0,w5,w455,w7,w2,w3],[w15,w0,w5,w1,w7,w10,w3],[w300,w0,w5,w1,w2,w4,w3],[w8,w300,w0,w5,w1,w2,w3],[w8,w15,w0,w5,w456,w2,w3],[w0,w5,w1,w2,w457,w4,w3],[w44,w15,w0,w1,w2,w4,w3],[w458,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w459,w3],[w47,w15,w0,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_5 : LevelN true s19_T 6 s19_d_6_5 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 48 [2157704836862304149,5899509650280695237,18065384924792534045,9215805153051888568,18198998943860209651,17465486648020034845,17351564383424373821,16125406067485877533,310398940257]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_6 : List (List Nat) := [[w0,w460,w5,w1,w2,w4,w3],[w15,w0,w5,w1,w12,w4,w3],[w461,w0,w5,w1,w2,w4,w3],[w462,w0,w5,w1,w2,w4,w3],[w15,w0,w48,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w463],[w0,w5,w1,w2,w4,w3,w255],[w159,w0,w1,w2,w4,w3,w11],[w6,w159,w0,w1,w2,w4,w3],[w0,w1,w2,w4,w3,w95,w11],[w0,w1,w2,w4,w95,w11],[w6,w0,w1,w2,w4,w3,w95],[w0,w5,w1,w2,w4,w95,w30],[w39,w0,w5,w1,w2,w4,w95],[w0,w5,w1,w2,w4,w95,w16],[w20,w0,w5,w1,w2,w4,w95],[w0,w5,w464,w1,w2,w4,w3],[w465,w0,w5,w1,w2,w4,w3],[w0,w5,w466,w1,w2,w4,w3],[w301,w0,w5,w1,w2,w4,w3],[w6,w301,w0,w1,w2,w4,w3],[w6,w32,w46,w1,w2,w4,w3],[w6,w32,w0,w1,w2,w4,w16],[w6,w20,w32,w0,w1,w2,w4],[w0,w5,w1,w467,w2,w4,w3],[w468,w0,w5,w1,w2,w4,w3],[w469,w0,w5,w1,w2,w4,w3],[w0,w470,w5,w1,w2,w4,w3],[w32,w0,w5,w471,w1,w4,w3],[w0,w5,w1,w472,w2,w4,w3],[w43,w32,w0,w1,w2,w4,w3],[w473,w0,w5,w1,w2,w4,w3],[w32,w0,w5,w1,w176,w4,w3],[w474,w0,w5,w1,w2,w4,w3],[w0,w475,w5,w1,w2,w4,w3],[w45,w0,w88,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w476,w3],[w47,w32,w0,w1,w2,w4,w3],[w162,w32,w0,w5,w1,w4,w3],[w477,w0,w5,w1,w2,w4,w3],[w32,w0,w5,w1,w12,w4,w3],[w478,w0,w5,w1,w2,w4,w3],[w479,w0,w5,w1,w2,w4,w3],[w32,w0,w48,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w480],[w0,w5,w1,w2,w4,w3,w256],[w0,w194,w1,w2,w4,w3,w11],[w6,w0,w194,w1,w2,w4,w3],[w0,w1,w2,w4,w3,w156,w11],[w6,w0,w1,w2,w4,w3,w156],[w0,w481,w5,w1,w2,w4,w3],[w0,w482,w5,w1,w2,w4,w3],[w483,w0,w5,w1,w2,w4,w3],[w28,w0,w5,w1,w262,w4,w3],[w484,w0,w5,w1,w2,w4,w3],[w0,w485,w5,w1,w2,w4,w3],[w43,w191,w0,w1,w2,w4,w3],[w0,w486,w5,w1,w2,w4,w3],[w487,w0,w5,w1,w2,w4,w3],[w488,w0,w5,w1,w2,w4,w3],[w28,w45,w0,w1,w2,w4,w3],[w0,w5,w489,w1,w2,w4,w3],[w490,w0,w5,w1,w2,w4,w3],[w0,w5,w491,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_6 : LevelN true s19_T 6 s19_d_6_6 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 52 [7052449420330550399,5500036374803205141,4320006835310772447,4319017944858543692,11834886154285747697,16088899521477868943,7894558656122125360,4512353523]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_7 : List (List Nat) := [[w302,w0,w5,w1,w2,w4,w3],[w6,w302,w0,w1,w2,w4,w3],[w6,w28,w0,w303,w2,w4,w3],[w6,w28,w0,w1,w2,w4,w16],[w6,w20,w28,w0,w1,w2,w4],[w0,w5,w1,w2,w4,w492,w3],[w47,w28,w0,w1,w2,w4,w3],[w0,w493,w5,w1,w2,w4,w3],[w28,w0,w5,w1,w12,w4,w3],[w494,w0,w5,w1,w2,w4,w3],[w495,w0,w5,w1,w2,w4,w3],[w28,w0,w48,w1,w2,w4,w3],[w0,w496,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w497],[w160,w0,w5,w1,w7,w2,w3],[w8,w160,w0,w5,w1,w2,w3],[w0,w5,w1,w2,w4,w3,w498],[w257,w0,w5,w1,w2,w4,w3],[w87,w0,w1,w2,w4,w3,w11],[w6,w87,w0,w1,w2,w4,w3],[w87,w0,w5,w1,w7,w3],[w0,w34,w5,w1,w2,w4,w62],[w0,w1,w2,w4,w3,w62,w11],[w6,w0,w5,w1,w2,w4,w62],[w6,w0,w1,w2,w4,w3,w62],[w6,w0,w1,w2,w4,w62],[w0,w5,w1,w2,w4,w62,w30],[w39,w0,w5,w1,w2,w4,w62],[w0,w5,w1,w7,w2,w3,w62],[w8,w0,w5,w1,w2,w3,w62],[w0,w5,w1,w119,w2,w4,w3],[w0,w5,w499,w1,w2,w4,w3],[w0,w5,w500,w1,w2,w4,w3],[w33,w0,w1,w7,w2,w3,w11],[w8,w33,w0,w1,w2,w3,w11],[w304,w0,w5,w1,w2,w4,w3],[w6,w304,w0,w1,w2,w4,w3],[w6,w33,w46,w1,w2,w4,w3],[w6,w33,w0,w1,w7,w2,w3],[w6,w8,w33,w0,w1,w2,w3],[w6,w33,w0,w1,w10,w2,w4],[w6,w13,w33,w0,w1,w2,w4],[w0,w5,w1,w501,w2,w4,w3],[w43,w33,w0,w1,w2,w4,w3],[w502,w0,w5,w1,w2,w4,w3],[w503,w0,w5,w1,w2,w4,w3],[w0,w504,w5,w1,w2,w4,w3],[w45,w0,w69,w1,w2,w4,w3],[w33,w0,w5,w1,w7,w10,w3],[w0,w5,w1,w2,w259,w4,w3],[w44,w33,w0,w1,w2,w4,w3],[w33,w0,w5,w2,w89,w4,w3],[w94,w5,w69,w1,w2,w4,w3],[w260,w0,w5,w1,w2,w4,w3],[w505,w0,w5,w1,w2,w4,w3],[w50,w24,w5,w1,w2,w4,w3],[w51,w0,w24,w5,w2,w4,w3],[w506,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w507],[w0,w305,w5,w1,w7,w2,w3],[w508,w0,w5,w1,w2,w4,w3],[w50,w34,w5,w1,w2,w4,w3],[w51,w0,w34,w5,w2,w4,w3],[w50,w1,w2,w4,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_7 : LevelN true s19_T 6 s19_d_6_7 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 96 [9796795965414663665,16931422508939337515,13122922580541119317,1530646877630471855,16581675776376255387,15068556031640429023,11961105272178339853,17332041551223070197,6043570249958108069,2157316438945512945,16108239100886064102,4890741098850227569,15416297712310854910,13020863586922601972,10325587875327753652,14]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_8 : List (List Nat) := [[w51,w0,w2,w4,w3,w11],[w0,w1,w7,w2,w40,w3,w11],[w0,w1,w128,w2,w4,w3,w11],[w163,w0,w1,w2,w4,w3,w11],[w0,w5,w1,w2,w4,w306,w3],[w6,w50,w5,w1,w2,w4,w3],[w6,w51,w0,w5,w2,w4,w3],[w6,w0,w1,w2,w4,w306,w3],[w6,w50,w1,w2,w4,w3],[w6,w51,w0,w2,w4,w3],[w6,w0,w1,w7,w2,w40,w3],[w6,w0,w1,w128,w2,w4,w3],[w6,w0,w1,w10,w2,w4,w40],[w6,w13,w0,w1,w2,w4,w40],[w6,w163,w0,w1,w2,w4,w3],[w50,w5,w1,w7,w2,w3],[w50,w5,w1,w10,w2,w4,w3],[w13,w50,w5,w1,w2,w4,w3],[w51,w0,w5,w7,w2,w3],[w51,w0,w5,w10,w2,w4,w3],[w13,w51,w0,w5,w2,w4,w3],[w43,w0,w1,w2,w4,w40,w3],[w509,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w510,w3],[w0,w5,w1,w2,w4,w511,w3],[w45,w0,w1,w2,w4,w97,w3],[w512,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w7,w10,w40,w3],[w163,w0,w5,w1,w7,w2,w3],[w0,w5,w1,w2,w4,w3,w513],[w514,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w128,w10,w4,w3],[w44,w0,w1,w2,w4,w40,w3],[w0,w5,w2,w89,w4,w40,w3],[w94,w5,w1,w2,w4,w97,w3],[w515,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w516,w3],[w0,w5,w1,w261,w2,w4,w3],[w517,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w518],[w0,w307,w5,w1,w7,w2,w3],[w0,w1,w129,w2,w4,w3,w11],[w6,w0,w1,w129,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w519],[w520,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w129,w10,w4,w3],[w0,w1,w2,w4,w3,w114,w11],[w6,w0,w1,w2,w4,w3,w114],[w0,w5,w1,w2,w4,w114,w30],[w39,w0,w5,w1,w2,w4,w114],[w0,w5,w1,w7,w2,w3,w114],[w0,w5,w1,w263,w2,w4,w3],[w0,w521,w5,w1,w2,w4,w3],[w0,w5,w522,w1,w2,w4,w3],[w31,w0,w1,w7,w2,w3,w11],[w308,w0,w5,w1,w2,w4,w3],[w6,w308,w0,w1,w2,w4,w3],[w6,w31,w0,w1,w7,w2,w3],[w6,w31,w0,w1,w10,w2,w4],[w6,w13,w31,w0,w1,w2,w4],[w0,w523,w5,w1,w2,w4,w3],[w31,w43,w0,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w524,w3],[w31,w0,w5,w1,w2,w295,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_8 : LevelN true s19_T 6 s19_d_6_8 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 132 [18110064786937855871,16789296166513355767,2952682352890584027,11857955798479761887,5259452159935377871,14980447848592618895,13832029934539725041,17447102698199823793,16785028227604209512,10359420398054113759,14925572377255812598,717327441325198835,13780154832954195855,17694432146263133057,17675330973380597309,16098149816405546028,9243498417851758721,16114088041943368159,9980504497924180609,12798971546463694853,6977633776]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_9 : List (List Nat) := [[w525,w0,w5,w1,w2,w4,w3],[w526,w0,w5,w1,w2,w4,w3],[w31,w0,w164,w1,w2,w4,w3],[w31,w0,w5,w1,w7,w10,w3],[w0,w5,w1,w2,w527,w4,w3],[w31,w44,w0,w1,w2,w4,w3],[w31,w0,w5,w2,w89,w4,w3],[w31,w528,w0,w5,w2,w4,w3],[w529,w0,w5,w1,w2,w4,w3],[w530,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w531],[w157,w0,w5,w1,w7,w2,w3],[w8,w157,w0,w5,w1,w2,w3],[w0,w5,w1,w2,w4,w3,w264],[w265,w0,w5,w1,w2,w4,w3],[w68,w0,w24,w5,w1,w4,w3],[w68,w0,w1,w2,w4,w3,w11],[w6,w68,w0,w1,w2,w4,w3],[w68,w0,w5,w1,w7,w3],[w13,w68,w0,w5,w1,w4,w3],[w0,w34,w5,w1,w2,w4,w55],[w0,w1,w2,w4,w3,w55,w11],[w6,w0,w5,w1,w2,w4,w55],[w6,w0,w1,w2,w4,w3,w55],[w6,w0,w1,w2,w4,w55],[w0,w5,w1,w7,w2,w3,w55],[w8,w0,w5,w1,w2,w3,w55],[w0,w5,w1,w141,w2,w4,w3],[w0,w532,w5,w1,w2,w4,w3],[w43,w105,w0,w1,w2,w4,w3],[w0,w533,w5,w1,w2,w4,w3],[w534,w0,w5,w1,w2,w4,w3],[w535,w0,w5,w1,w2,w4,w3],[w26,w45,w0,w1,w2,w4,w3],[w0,w5,w536,w1,w2,w4,w3],[w0,w5,w537,w1,w2,w4,w3],[w26,w0,w1,w7,w2,w3,w11],[w8,w26,w0,w1,w2,w3,w11],[w309,w0,w5,w1,w2,w4,w3],[w6,w309,w0,w1,w2,w4,w3],[w6,w26,w0,w303,w2,w4,w3],[w6,w26,w0,w1,w7,w2,w3],[w6,w8,w26,w0,w1,w2,w3],[w6,w26,w0,w1,w10,w2,w4],[w6,w13,w26,w0,w1,w2,w4],[w26,w0,w5,w1,w7,w10,w3],[w0,w5,w1,w2,w266,w4,w3],[w26,w5,w1,w2,w292,w4,w3],[w94,w26,w5,w1,w2,w4,w3],[w44,w26,w0,w1,w2,w4,w3],[w267,w0,w5,w1,w2,w4,w3],[w0,w538,w5,w1,w2,w4,w3],[w43,w0,w5,w1,w7,w2,w3],[w8,w43,w0,w5,w1,w2,w3],[w43,w0,w539,w1,w2,w4,w3],[w43,w540,w0,w1,w2,w4,w3],[w43,w0,w1,w541,w2,w4,w3],[w43,w0,w1,w2,w4,w542,w3],[w43,w0,w1,w543,w2,w4,w3],[w43,w0,w1,w7,w2,w4,w3],[w43,w0,w1,w7,w2,w3],[w8,w43,w0,w1,w2,w4,w3],[w8,w43,w0,w1,w2,w3],[w544,w0,w5,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_9 : LevelN true s19_T 6 s19_d_6_9 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 100 [17540255968786651636,2157985049699805213,17878711125430628840,1953248498479632863,16071409703062413791,12913144710622560657,2158555451782282740,8349507811563134793,16093492181622190355,12716227975609972113,826197162768940530,17712405860320637919,2158859293272267037,1974615065637412777,5440534296050595279,11280655817051674575,804750758025042715,149]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_10 : List (List Nat) := [[w8,w310,w0,w5,w1,w2,w3],[w0,w5,w545,w1,w2,w4,w3],[w0,w5,w546,w1,w2,w4,w3],[w0,w547,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w311,w4,w3],[w8,w60,w0,w5,w1,w7,w3],[w0,w5,w1,w7,w2,w311,w3],[w0,w312,w5,w1,w2,w4,w3],[w8,w0,w312,w5,w1,w2,w3],[w0,w5,w1,w2,w4,w18,w80],[w548,w0,w5,w1,w2,w4,w3],[w0,w24,w5,w1,w59,w4,w3],[w549,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w550,w3],[w36,w0,w5,w1,w2,w103,w3],[w0,w1,w2,w4,w18,w11,w30],[w0,w1,w7,w2,w3,w18,w11],[w8,w0,w1,w2,w3,w18,w11],[w0,w1,w59,w2,w4,w3,w11],[w0,w1,w2,w103,w4,w3,w11],[w6,w58,w1,w2,w4,w3,w18],[w6,w0,w1,w2,w4,w18,w30],[w6,w0,w1,w7,w2,w3,w18],[w6,w8,w0,w1,w2,w3,w18],[w6,w13,w0,w1,w2,w4,w18],[w6,w0,w1,w59,w2,w4,w3],[w6,w0,w1,w2,w4,w18,w16],[w6,w0,w1,w2,w103,w4,w3],[w551,w0,w5,w1,w2,w4,w3],[w0,w195,w5,w1,w7,w2,w3],[w8,w0,w195,w5,w1,w2,w3],[w0,w5,w1,w7,w2,w18,w30],[w8,w0,w5,w1,w2,w18,w30],[w39,w0,w5,w1,w7,w2,w18],[w8,w39,w0,w5,w1,w2,w18],[w0,w5,w1,w2,w4,w18,w23],[w313,w0,w5,w1,w2,w4,w3],[w8,w0,w5,w1,w7,w3,w18],[w0,w5,w1,w7,w59,w4,w3],[w70,w5,w1,w7,w2,w3,w18],[w0,w5,w1,w7,w2,w18,w23],[w71,w0,w5,w1,w7,w2,w18],[w313,w0,w5,w1,w7,w2,w3],[w0,w5,w1,w7,w59,w3],[w0,w5,w1,w2,w4,w179,w3],[w8,w0,w5,w1,w2,w103,w3],[w8,w165,w5,w1,w2,w3,w18],[w8,w0,w5,w1,w2,w179,w3],[w13,w0,w5,w1,w59,w4,w3],[w0,w5,w1,w12,w4,w3,w18],[w0,w5,w1,w2,w103,w3,w16],[w552,w0,w5,w1,w2,w4,w3],[w553,w0,w5,w1,w2,w4,w3],[w0,w161,w5,w1,w7,w2,w3],[w8,w0,w161,w5,w1,w2,w3],[w0,w1,w57,w2,w4,w3,w11],[w6,w0,w1,w57,w2,w4,w3],[w0,w5,w1,w7,w57,w4,w3],[w0,w5,w1,w7,w57,w3],[w13,w0,w5,w1,w57,w4,w3],[w0,w1,w2,w104,w4,w3,w11],[w6,w0,w1,w2,w104,w4,w3],[w554,w0,w5,w1,w2,w4,w3],[w8,w0,w5,w1,w2,w104,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_10 : LevelN true s19_T 6 s19_d_6_10 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 102 [17511674571744301875,5481651031162747835,13388950641871458783,11468972593817186480,10329888781818895267,17457253036970063546,11618712186496208812,14492012717227863148,5329267781360822735,5340692598060435957,16073881370816552434,7052368909472495265,903567620356171250,13232102600295368991,38164]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_11 : List (List Nat) := [[w0,w5,w1,w2,w104,w3,w16],[w0,w555,w5,w1,w2,w4,w3],[w0,w556,w5,w1,w2,w4,w3],[w557,w0,w5,w1,w2,w4,w3],[w22,w0,w1,w7,w2,w3,w11],[w22,w8,w0,w1,w2,w3,w11],[w22,w6,w46,w1,w2,w4,w3],[w22,w6,w0,w1,w7,w2,w3],[w22,w6,w8,w0,w1,w2,w3],[w22,w6,w13,w0,w1,w2,w4],[w22,w6,w0,w1,w2,w4,w16],[w0,w5,w1,w314,w2,w4,w3],[w22,w8,w0,w5,w1,w7,w3],[w0,w5,w1,w7,w314,w2,w3],[w22,w5,w1,w7,w2,w74,w3],[w180,w0,w5,w1,w2,w4,w3],[w8,w180,w0,w5,w1,w2,w3],[w22,w8,w166,w5,w1,w2,w3],[w22,w0,w5,w1,w12,w4,w3],[w0,w24,w5,w63,w2,w4,w3],[w0,w29,w5,w63,w2,w4,w3],[w36,w0,w5,w63,w2,w4,w3],[w0,w5,w63,w7,w2,w4,w3],[w0,w5,w63,w7,w2,w3],[w8,w0,w5,w63,w2,w4,w3],[w8,w0,w5,w63,w2,w3],[w81,w24,w5,w1,w2,w4,w3],[w81,w29,w5,w1,w2,w4,w3],[w36,w81,w5,w1,w2,w4,w3],[w81,w5,w1,w7,w2,w4,w3],[w81,w5,w1,w7,w2,w3],[w8,w81,w5,w1,w2,w4,w3],[w8,w81,w5,w1,w2,w3],[w315,w0,w5,w1,w2,w4,w3],[w45,w0,w5,w1,w7,w2,w3],[w8,w45,w0,w5,w1,w2,w3],[w45,w0,w1,w558,w2,w4,w3],[w559,w0,w164,w1,w2,w4,w3],[w315,w0,w164,w1,w2,w4,w3],[w45,w0,w1,w2,w4,w560,w3],[w561,w0,w164,w1,w2,w4,w3],[w45,w0,w1,w7,w2,w4,w3],[w45,w0,w1,w7,w2,w3],[w8,w45,w0,w1,w2,w4,w3],[w8,w45,w0,w1,w2,w3],[w8,w196,w0,w5,w1,w4,w3],[w8,w196,w0,w5,w1,w3],[w562,w0,w5,w1,w2,w4,w3],[w8,w316,w0,w5,w1,w2,w3],[w0,w5,w563,w1,w2,w4,w3],[w39,w0,w5,w1,w2,w4,w80],[w0,w5,w564,w1,w2,w4,w3],[w565,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w181,w4,w3],[w39,w0,w5,w1,w2,w4,w23],[w8,w39,w0,w5,w1,w7,w3],[w0,w5,w1,w7,w2,w181,w3],[w39,w0,w5,w1,w7,w2,w23],[w317,w0,w5,w1,w2,w4,w3],[w8,w317,w0,w5,w1,w2,w3],[w566,w24,w5,w1,w2,w4,w3],[w567,w0,w24,w5,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w150],[w0,w5,w1,w2,w4,w3,w268]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_11 : LevelN true s19_T 6 s19_d_6_11 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 120 [11664208951745552863,9502325952189690042,3216097193570016427,2158871418719428389,2161028390757457866,14924825669792817082,12804261213549736381,8698910203688317153,1953188243712397535,17722141407132457931,13526764575696207711,17382520111666338680,17921144388737256221,2158545692989807389,13310823641629006667,2158128197201533272,4465200142508488043,2159638611354410825,4464637193391831403,26967955532764569]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_12 : List (List Nat) := [[w6,w197,w0,w1,w2,w4,w3],[w6,w0,w1,w2,w4,w3,w80],[w6,w0,w1,w2,w4,w80],[w0,w5,w1,w2,w52,w4,w80],[w27,w0,w5,w1,w2,w4,w80],[w6,w0,w24,w1,w2,w4,w16],[w6,w20,w0,w24,w1,w2,w4],[w0,w5,w1,w2,w4,w568,w3],[w569,w0,w5,w1,w2,w4,w3],[w0,w24,w5,w1,w12,w4,w3],[w0,w570,w5,w1,w2,w4,w3],[w0,w269,w5,w1,w2,w4,w3],[w571,w29,w5,w1,w2,w4,w3],[w572,w0,w29,w5,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w573],[w270,w0,w5,w1,w2,w4,w3],[w6,w130,w0,w1,w2,w4,w3],[w130,w0,w5,w1,w7,w3],[w6,w0,w1,w2,w4,w3,w90],[w6,w0,w1,w2,w4,w90],[w0,w5,w1,w7,w2,w3,w90],[w8,w0,w5,w1,w2,w3,w90],[w0,w5,w1,w142,w2,w4,w3],[w0,w5,w1,w152,w2,w4,w3],[w67,w8,w0,w5,w1,w2,w3],[w6,w0,w29,w1,w7,w2,w3],[w6,w8,w0,w29,w1,w2,w3],[w6,w0,w29,w1,w10,w2,w4],[w6,w13,w0,w29,w1,w2,w4],[w0,w29,w5,w1,w7,w10,w3],[w0,w29,w5,w2,w89,w4,w3],[w94,w29,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w271,w4,w3],[w0,w272,w5,w1,w2,w4,w3],[w6,w0,w1,w149,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w574],[w182,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w149,w10,w4,w3],[w6,w0,w1,w2,w4,w3,w108],[w6,w0,w1,w2,w4,w108],[w67,w0,w1,w2,w4,w3,w108],[w0,w5,w1,w7,w2,w3,w108],[w0,w5,w1,w143,w2,w4,w3],[w6,w36,w0,w1,w7,w2,w3],[w6,w36,w0,w1,w10,w2,w4],[w6,w13,w36,w0,w1,w2,w4],[w36,w0,w5,w1,w7,w10,w3],[w0,w5,w1,w2,w273,w4,w3],[w36,w0,w5,w2,w89,w4,w3],[w36,w94,w5,w1,w2,w4,w3],[w575,w0,w5,w1,w2,w4,w3],[w6,w0,w1,w2,w37,w4,w3],[w0,w576,w5,w1,w2,w4,w3],[w8,w318,w0,w5,w1,w2,w3],[w0,w5,w1,w2,w319,w4,w3],[w0,w34,w5,w1,w2,w4,w23],[w8,w0,w34,w5,w1,w7,w3],[w0,w34,w5,w1,w7,w2,w16],[w0,w5,w1,w7,w2,w319,w3],[w0,w34,w5,w1,w7,w2,w23],[w0,w5,w320,w1,w2,w4,w3],[w8,w0,w5,w320,w1,w2,w3],[w0,w34,w5,w1,w12,w2,w4],[w0,w34,w5,w1,w12,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_12 : LevelN true s19_T 6 s19_d_6_12 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 156 [16088280582091644879,17920350280950690896,2158221607193254685,17368984040257338523,17983350179552681734,12817019578700914672,1226947988423384572,15789045635304174047,17521629970594394923,17467758422473554717,17770942179004111645,2158185133208710173,2160064194324586268,7156866449333506636,8028825196819247926,1005065511135720241,7790650130398568400,16094772125681709703,17636622856716417217,2158222706673159197,1953221210864751516,12084092057655818763,476890112073499]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_13 : List (List Nat) := [[w0,w1,w2,w4,w3,w11,w23],[w64,w0,w1,w2,w4,w3,w11],[w8,w0,w1,w7,w3,w11],[w0,w1,w7,w2,w3,w11,w16],[w27,w0,w1,w7,w2,w3,w11],[w133,w0,w1,w7,w2,w3,w11],[w0,w1,w7,w2,w74,w3,w11],[w70,w0,w1,w7,w2,w3,w11],[w112,w0,w1,w7,w2,w3,w11],[w0,w1,w7,w2,w3,w11,w23],[w64,w0,w1,w7,w2,w3,w11],[w0,w1,w2,w4,w3,w96,w11],[w0,w1,w2,w4,w96,w11],[w27,w8,w0,w1,w2,w3,w11],[w8,w0,w166,w1,w2,w3,w11],[w8,w165,w0,w1,w2,w3,w11],[w8,w0,w1,w2,w3,w96,w11],[w8,w0,w1,w2,w96,w11],[w8,w0,w1,w2,w321,w11],[w0,w1,w2,w93,w4,w3,w11],[w0,w1,w12,w2,w4,w3,w11],[w0,w1,w12,w4,w3,w11],[w0,w1,w82,w2,w4,w3,w11],[w6,w56,w5,w1,w2,w4,w3],[w6,w61,w0,w5,w2,w4,w3],[w6,w0,w5,w1,w7,w35,w3],[w6,w13,w0,w5,w1,w35,w4],[w0,w5,w1,w7,w35,w4,w3],[w0,w5,w1,w7,w35,w3],[w13,w0,w5,w1,w35,w4,w3],[w6,w0,w5,w1,w2,w37,w16],[w122,w0,w5,w1,w2,w4,w3],[w8,w0,w5,w1,w2,w37,w3],[w0,w5,w1,w2,w37,w3,w16],[w0,w5,w1,w66,w2,w4,w3],[w6,w0,w5,w1,w2,w4,w23],[w6,w8,w0,w5,w1,w7,w3],[w6,w0,w5,w1,w7,w10,w4],[w6,w0,w5,w1,w7,w2,w16],[w6,w20,w0,w5,w1,w7,w2],[w0,w5,w1,w7,w66,w2,w3],[w109,w0,w5,w1,w7,w2,w3],[w6,w0,w131,w1,w7,w2,w3],[w6,w83,w0,w1,w7,w2,w3],[w6,w0,w5,w1,w7,w2,w23],[w6,w71,w0,w5,w1,w7,w2],[w6,w0,w5,w1,w7,w10],[w98,w0,w5,w1,w2,w4,w3],[w8,w98,w0,w5,w1,w2,w3],[w322,w8,w0,w5,w1,w2,w3],[w6,w8,w0,w198,w1,w2,w3],[w6,w13,w0,w199,w1,w2,w4],[w6,w0,w5,w1,w12,w4,w3],[w6,w0,w5,w1,w12,w2,w4],[w6,w0,w5,w1,w12,w4],[w6,w0,w5,w1,w151,w2,w4],[w6,w0,w76,w2,w4,w3],[w6,w77,w1,w2,w4,w3],[w6,w0,w1,w185,w2,w4,w3],[w6,w0,w1,w2,w170,w4,w3],[w73,w6,w0,w1,w7,w2,w3],[w73,w6,w8,w0,w1,w2,w3],[w73,w6,w0,w1,w10,w2,w4],[w73,w6,w13,w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_13 : LevelN true s19_T 6 s19_d_6_13 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 281 [15842285986428758811,2013373736830049051,2157711038322776619,13970153115995070396,17560624748863664573,14029189702832033053,5827424319305424371,1647151659131387319,18282565784785902475,13668901772495674292,16265553913944973224,2161079911323646929,16110798586594663852,15123083296893590096,3251020728501317809,6111911408550793695,18028843193670990761,16139891708788895005,11795612675825715393,14750897128152704283,18136522484090794576,17424954293607144329,17562117828743651268,16086043833947774758,17487777380656085201,17415906442723785953,13627329278193215789,12732153058903056380,2159369596768284897,13040066599503126381,1971765139425009138,15259260628741266365,17641127100951439099,14496520552044150257,16122320546277244861,13160541134246367457,17429457547379369577,16090831451945119261,9087700782100116961,18077976249442558431,2160671314512166429,18311057685918900190,15266934164930290143,16081824240073912817,15870108813363379395,10583189808898765279,4463276979198500339,45]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_14 : List (List Nat) := [[w73,w6,w0,w1,w2,w4,w16],[w73,w6,w20,w0,w1,w2,w4],[w0,w46,w1,w258,w2,w4,w3],[w54,w0,w46,w1,w2,w4,w3],[w6,w56,w1,w2,w4,w3],[w6,w61,w0,w2,w4,w3],[w6,w186,w0,w1,w2,w4,w3],[w6,w276,w0,w1,w2,w4,w3],[w6,w0,w46,w1,w7,w2,w3],[w6,w8,w0,w46,w1,w2,w3],[w6,w0,w46,w1,w10,w2,w4],[w6,w13,w0,w46,w1,w2,w4],[w6,w0,w46,w1,w2,w4,w16],[w6,w20,w0,w46,w1,w2,w4],[w6,w0,w1,w187,w2,w4,w3],[w6,w0,w1,w2,w171,w4,w3],[w54,w6,w0,w1,w7,w2,w3],[w54,w6,w8,w0,w1,w2,w3],[w54,w6,w0,w1,w10,w2,w4],[w54,w6,w13,w0,w1,w2,w4],[w54,w6,w0,w1,w2,w4,w16],[w54,w6,w20,w0,w1,w2,w4],[w6,w577,w0,w1,w2,w4,w3],[w6,w578,w0,w1,w2,w4,w3],[w6,w58,w0,w1,w7,w2,w3],[w6,w8,w58,w0,w1,w2,w3],[w6,w58,w0,w1,w10,w2,w4],[w6,w13,w58,w0,w1,w2,w4],[w6,w58,w0,w1,w2,w4,w16],[w6,w20,w58,w0,w1,w2,w4],[w6,w0,w1,w2,w172,w4,w3],[w110,w6,w0,w1,w2,w4,w16],[w110,w6,w20,w0,w1,w2,w4],[w6,w0,w1,w99,w2,w4,w3],[w6,w579,w0,w1,w2,w4,w3],[w6,w0,w1,w7,w35,w4,w3],[w6,w0,w1,w7,w35,w3],[w6,w13,w0,w1,w35,w4,w3],[w6,w13,w0,w1,w35,w4],[w6,w0,w1,w35,w2,w4,w16],[w6,w20,w0,w1,w35,w2,w4],[w6,w0,w1,w152,w2,w4,w3],[w67,w6,w0,w1,w7,w2,w3],[w67,w6,w8,w0,w1,w2,w3],[w67,w6,w0,w1,w10,w2,w4],[w67,w6,w13,w0,w1,w2,w4],[w6,w0,w1,w7,w2,w92,w3],[w6,w0,w1,w277,w2,w4,w3],[w6,w0,w1,w10,w2,w4,w92],[w6,w13,w0,w1,w2,w4,w92],[w6,w27,w0,w1,w2,w92,w3],[w6,w0,w120,w2,w4,w3],[w6,w121,w1,w2,w4,w3],[w6,w0,w1,w111,w2,w4,w3],[w6,w0,w1,w111,w4,w3],[w132,w6,w0,w1,w7,w2,w3],[w132,w6,w0,w1,w10,w2,w4],[w132,w6,w13,w0,w1,w2,w4],[w6,w122,w0,w1,w2,w4,w3],[w6,w0,w1,w7,w2,w37,w3],[w6,w8,w0,w1,w2,w37,w3],[w6,w0,w1,w10,w2,w37,w4],[w6,w13,w0,w1,w2,w37,w4],[w6,w0,w1,w2,w37,w4,w580]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_14 : LevelN true s19_T 6 s19_d_6_14 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 275 [4412959171171181023,4548058319361224186,18067965673349767647,5827459033377516516,5433062921019372745,17428904435743244207,9159748735836560884,13425476363687096799,14924361756434177534,18442768167152251359,206908026603372589,3471706804517158386,12682945512563397599,14924360528066260464,15266974235679064799,17230205736313626107,18442768090379125471,16095915582391197741,16072080630009296642,16092198209279228643,17345898599550941698,12458046923592371019,14772615744226108127,18230292976003292949,18228883738715041265,5447979103065019103,4696680559750878123,3311855326326550714,18433163665085751153,13480082518027440429,17370912289376420064,13920051484675070518,7002532352648883697,157062018544103691,16126015872100666123,3615821640331292962,2512739241531876063,13419409872106171888,12296554176470912496,6746592502692851185,9380428967187429027,12259607269136212703,17369164138856260319,3313843244824190742,3313120102600566498,16118468805434466258,17347308172417563170,16069738428930953517,5618278879307103236,16128003727355469808,3313810257023643698,16071941129605668802,13398827778163392034,5993712979408006646,18021825908003547707,45420467922621229]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_15 : List (List Nat) := [[w6,w0,w1,w2,w37,w3,w16],[w6,w0,w1,w2,w37,w16],[w6,w27,w0,w1,w2,w37,w3],[w6,w0,w1,w66,w2,w4,w3],[w6,w0,w1,w7,w2,w4,w23],[w6,w0,w1,w2,w4,w3,w23],[w6,w0,w1,w2,w4,w23],[w6,w64,w0,w1,w2,w4,w3],[w6,w71,w0,w1,w7,w2,w4],[w6,w8,w0,w1,w7,w3],[w6,w0,w1,w7,w10,w4],[w6,w0,w1,w7,w2,w3,w16],[w6,w0,w1,w7,w2,w16],[w6,w27,w0,w1,w7,w2,w3],[w6,w20,w0,w1,w7,w2],[w144,w6,w0,w1,w7,w2,w3],[w6,w0,w1,w7,w66,w2,w3],[w109,w6,w0,w1,w7,w2,w3],[w6,w0,w1,w99,w7,w2,w3],[w6,w133,w0,w1,w7,w2,w3],[w6,w0,w1,w7,w2,w74,w3],[w6,w70,w0,w1,w7,w2,w3],[w6,w112,w0,w1,w7,w2,w3],[w6,w0,w1,w7,w2,w3,w23],[w6,w0,w1,w7,w2,w23],[w6,w64,w0,w1,w7,w2,w3],[w6,w71,w0,w1,w7,w2],[w6,w0,w1,w7,w10],[w6,w98,w0,w1,w2,w4,w3],[w6,w0,w1,w2,w4,w3,w96],[w6,w27,w8,w0,w1,w2,w3],[w6,w8,w98,w0,w1,w2,w3],[w322,w6,w8,w0,w1,w2,w3],[w6,w8,w0,w166,w1,w2,w3],[w6,w8,w165,w0,w1,w2,w3],[w6,w8,w0,w1,w2,w3,w96],[w6,w0,w1,w49,w2,w4],[w6,w0,w1,w2,w93,w4,w3],[w6,w13,w0,w1,w2,w4,w16],[w6,w13,w27,w0,w1,w2,w4],[w153,w6,w13,w0,w1,w2,w4],[w6,w13,w0,w200,w1,w2,w4],[w201,w6,w13,w0,w1,w2,w4],[w6,w13,w323,w0,w1,w2,w4],[w6,w64,w13,w0,w1,w2,w4],[w6,w13,w0,w1,w2,w4,w202],[w203,w6,w13,w0,w1,w2,w4],[w6,w13,w0,w1,w2,w93,w4],[w6,w0,w1,w12,w2,w4,w3],[w6,w0,w1,w12,w4,w3],[w6,w0,w1,w12,w2,w4],[w6,w0,w1,w12,w4],[w6,w0,w1,w82,w2,w4,w3],[w6,w123,w0,w1,w2,w4],[w6,w0,w1,w151,w2,w4],[w86,w5,w1,w7,w2,w4,w3],[w100,w0,w5,w7,w2,w4,w3],[w8,w0,w5,w1,w7,w74,w3],[w8,w70,w0,w5,w1,w7,w3],[w8,w83,w0,w5,w1,w7,w3],[w0,w5,w1,w2,w4,w3,w183],[w8,w0,w5,w1,w7,w3,w23],[w0,w5,w1,w7,w10,w4,w23],[w0,w5,w1,w12,w4,w3,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_15 : LevelN true s19_T 6 s19_d_6_15 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 447 [16121184002069967583,11758329806744168498,3310624210995427898,16085744182365956803,14065923470654305298,1423624210271413187,3665836242009047473,795778073163410942,18316948663851659754,5921654217137390637,6853101302041293535,1953373932255926525,17398495209523270623,12803928053988309596,17343839014211951521,4274248046330491693,12306642595191171643,3759927045697433777,17431811991669801210,4818721854936033920,4296633343332658676,4818766174223523611,3310352592671092216,17961164009822244753,16115055923820487245,4818600067116957476,3696890432317566460,17317430541052564191,9461485929431246125,17821552301114217183,10749513659569887037,14136224472944549403,14064165164594421564,14554036264540773180,5971521576035545530,12952839693027832251,17923819502503574177,11519713010794827549,10389232473489620473,17744990965714842591,14208278194596844589,4464051659206192939,5971602878946795316,17813107884004953591,1987545367501054797,1204606942165376862,8789514359512706547,5759292448302904031,13312168669861509307,16420122308456406957,1005517535815151096,12264255259263819589,18181839854691963103,803344926512203021,445286866987563681,17465767858074780639,15706896363763148861,13410378357965983226,15506702388694741953,12807007945480057275,11651304284090809841,13410371886575181595,1237914661297270433,17884603000385649724,12987815368356281560,4330795752765733948,206935913558362618,7871728111510830581,17578639787055244255,16097604450031453741,16085443015995205474,9668652547380344401,12629465159882597087,4962918745795518238,12820281334420614654,17370492473292225040,16586188625270523437,9293798152991478495,17374345163593028319,13581662314196281984,6115614713132015563,3665738898526907891,9341971964]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_16 : List (List Nat) := [[w0,w134,w1,w7,w2,w4,w3],[w8,w71,w0,w5,w1,w7,w3],[w47,w0,w5,w1,w7,w2,w3],[w47,w0,w1,w7,w2,w3],[w162,w0,w5,w1,w7,w3],[w0,w324,w5,w1,w7,w2,w3],[w0,w5,w1,w7,w12,w3],[w0,w167,w5,w1,w7,w2,w3],[w0,w5,w1,w7,w82,w3],[w0,w48,w5,w1,w7,w2,w3],[w0,w48,w1,w7,w2,w3],[w148,w0,w5,w1,w7,w2,w3],[w148,w0,w1,w7,w2,w3],[w0,w5,w125,w7,w2,w3],[w126,w5,w1,w7,w2,w3],[w0,w5,w1,w7,w2,w3,w91],[w0,w5,w1,w7,w2,w91],[w581,w0,w5,w1,w7,w2],[w133,w0,w5,w1,w7,w10,w3],[w0,w582,w5,w1,w7,w2,w3],[w86,w5,w1,w7,w2,w3],[w100,w0,w5,w7,w2,w3],[w0,w5,w1,w7,w10,w74,w3],[w583,w0,w5,w1,w7,w2,w3],[w0,w584,w5,w1,w7,w2,w3],[w0,w5,w1,w7,w2,w3,w585],[w70,w0,w5,w1,w7,w10,w3],[w586,w0,w5,w1,w7,w2,w3],[w0,w5,w1,w7,w2,w3,w188],[w112,w0,w5,w1,w7,w10,w3],[w0,w5,w1,w7,w2,w3,w150],[w0,w131,w5,w1,w7,w10,w3],[w0,w5,w1,w7,w2,w3,w183],[w83,w0,w5,w1,w7,w10,w3],[w0,w5,w7,w2,w587,w3],[w588,w5,w1,w7,w2,w3],[w325,w0,w5,w1,w7,w2,w3],[w325,w0,w1,w7,w2,w3],[w0,w286,w5,w1,w7,w2,w3],[w0,w5,w1,w7,w10,w23],[w0,w5,w1,w7,w12,w3,w23],[w0,w589,w5,w1,w7,w2,w3],[w0,w134,w5,w1,w7,w2,w3],[w0,w134,w1,w7,w2,w3],[w0,w5,w1,w2,w4,w3,w184],[w47,w8,w0,w5,w1,w2,w3],[w47,w8,w0,w1,w2,w3],[w27,w590,w0,w5,w1,w2,w3],[w8,w0,w167,w5,w1,w2,w3],[w8,w591,w0,w5,w1,w2,w3],[w278,w8,w0,w5,w1,w2,w3],[w8,w592,w0,w5,w1,w2,w3],[w8,w0,w5,w1,w2,w3,w279],[w8,w0,w5,w1,w2,w3,w184],[w8,w0,w593,w5,w1,w2,w3],[w326,w8,w0,w5,w1,w2,w3],[w326,w8,w0,w1,w2,w3],[w44,w0,w594,w1,w2,w4,w3],[w44,w595,w0,w1,w2,w4,w3],[w44,w0,w1,w2,w4,w596,w3],[w44,w0,w1,w2,w597,w4,w3],[w153,w200,w5,w1,w2,w4,w3],[w13,w280,w5,w1,w2,w4,w3],[w13,w281,w0,w5,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_16 : LevelN true s19_T 6 s19_d_6_16 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 251 [16136663225125139167,11072393441990013298,1988650513814854427,1953193114134015771,11048777040722517845,12930643676022103893,16088878709895995570,17999085843472502594,17986450806724843309,8277452907740118045,1526153758356409846,2159582534217627321,16083284403334340572,16094557059924490354,11408989596440696899,2169492632306376555,17758502113027017161,1983604677117195597,14693325793416925919,16126189896040694239,7124440889547340608,2160391776117847743,16121487185073594125,5617768706480143730,5547137177033563910,16658243631533338101,3310629038239224287,16081098598386703335,8277364713312616306,1005072717518336447,18001414494106017744,16265202748551322909,11004839444222798737,16077317441703752121,12830503668815884418,13959561113125124801,3314261314761520466,16264945161174985512,2709208931059362288,17086092193198592735,804871067555275307,5619472948288691114,17690947566822416246,17393710427629643821,9773]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_17 : List (List Nat) := [[w201,w0,w5,w598,w2,w4,w3],[w13,w0,w5,w1,w82,w4,w3],[w64,w0,w5,w1,w2,w202,w3],[w13,w0,w5,w1,w12,w4,w3],[w203,w0,w5,w1,w2,w93,w3],[w0,w5,w1,w2,w93,w3,w16],[w0,w5,w1,w327,w2,w4,w3],[w47,w0,w599,w1,w2,w4,w3],[w47,w600,w0,w1,w2,w4,w3],[w47,w0,w1,w327,w2,w4,w3],[w64,w162,w0,w5,w1,w2,w3],[w601,w0,w5,w1,w2,w4,w3],[w282,w0,w5,w1,w12,w4,w3],[w0,w5,w1,w12,w283,w4,w3],[w284,w0,w5,w1,w12,w4,w3],[w285,w0,w5,w1,w12,w4,w3],[w0,w274,w5,w1,w12,w4,w3],[w275,w0,w5,w1,w12,w4,w3],[w64,w0,w5,w1,w12,w4,w3],[w27,w602,w5,w1,w2,w4,w3],[w27,w603,w0,w5,w2,w4,w3],[w604,w0,w5,w1,w2,w4,w3],[w135,w0,w5,w1,w2,w4,w3],[w0,w48,w605,w1,w2,w4,w3],[w606,w0,w48,w1,w2,w4,w3],[w135,w0,w48,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_17 : LevelN true s19_T 6 s19_d_6_17 := levelStep_fast (nl := 484) (nx := s19_x_5) (decHints s19_P 46 [8659841965945873631,17907121195648737059,7268547807766607917,17748118614716198397,13727779905364329183,3985115448344980977,11974493899868639967,2158001563849417439,2863223034171547406,17479278669841199839,14125]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6 : List (List Nat) := ((((s19_d_6_0 ++ s19_d_6_1) ++ (s19_d_6_2 ++ s19_d_6_3)) ++ ((s19_d_6_4 ++ s19_d_6_5) ++ (s19_d_6_6 ++ (s19_d_6_7 ++ s19_d_6_8)))) ++ (((s19_d_6_9 ++ s19_d_6_10) ++ (s19_d_6_11 ++ s19_d_6_12)) ++ ((s19_d_6_13 ++ s19_d_6_14) ++ (s19_d_6_15 ++ (s19_d_6_16 ++ s19_d_6_17)))))
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_6_0 s19_l_6_1) (LevelN_append s19_l_6_2 s19_l_6_3)) (LevelN_append (LevelN_append s19_l_6_4 s19_l_6_5) (LevelN_append s19_l_6_6 (LevelN_append s19_l_6_7 s19_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s19_l_6_9 s19_l_6_10) (LevelN_append s19_l_6_11 s19_l_6_12)) (LevelN_append (LevelN_append s19_l_6_13 s19_l_6_14) (LevelN_append s19_l_6_15 (LevelN_append s19_l_6_16 s19_l_6_17)))))
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 1114 = s19_d_6.length := by decide +kernel
def s19_d_7_0 : List (List Nat) := [[w189,w0,w5,w1,w2,w4,w3],[w154,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w78],[w15,w0,w75,w5,w2,w4,w3],[w6,w25,w0,w1,w2,w4,w3],[w25,w0,w5,w88,w1,w2,w4,w3],[w28,w25,w0,w5,w1,w2,w4,w3],[w25,w0,w5,w69,w1,w2,w4,w3],[w25,w0,w5,w1,w2,w4,w97,w3],[w31,w0,w75,w5,w1,w2,w4,w3],[w26,w25,w0,w5,w1,w2,w4,w3],[w25,w0,w5,w168,w1,w2,w4,w3],[w25,w0,w5,w1,w2,w4,w3,w30],[w22,w0,w75,w5,w1,w2,w4,w3],[w39,w25,w0,w5,w1,w2,w4,w3],[w25,w0,w5,w1,w7,w2,w4,w3],[w25,w0,w5,w1,w7,w2,w3],[w8,w25,w0,w5,w1,w2,w4,w3],[w8,w25,w0,w5,w1,w2,w3],[w25,w0,w5,w1,w10,w2,w4,w3],[w13,w25,w0,w5,w1,w2,w4,w3],[w25,w0,w5,w1,w2,w52,w4,w3],[w25,w0,w5,w1,w2,w4,w3,w16],[w27,w25,w0,w5,w1,w2,w4,w3],[w20,w25,w0,w5,w1,w2,w4,w3],[w0,w289,w5,w1,w2,w4,w3],[w0,w190,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w72],[w19,w101,w0,w1,w2,w4,w3],[w19,w9,w0,w5,w2,w4,w3],[w19,w32,w0,w5,w1,w2,w4,w3],[w19,w191,w0,w5,w1,w2,w4,w3],[w19,w33,w0,w5,w1,w2,w4,w3],[w19,w0,w5,w1,w2,w4,w40,w3],[w31,w19,w0,w5,w1,w2,w4,w3],[w19,w105,w0,w5,w1,w2,w4,w3],[w19,w60,w0,w5,w1,w2,w4,w3],[w19,w0,w5,w1,w2,w4,w3,w18],[w22,w19,w0,w5,w1,w2,w4,w3],[w19,w204,w0,w5,w1,w2,w4,w3],[w6,w19,w0,w1,w2,w4,w3],[w19,w0,w5,w1,w7,w2,w4,w3],[w19,w0,w5,w1,w7,w2,w3],[w8,w19,w0,w5,w1,w2,w4,w3],[w8,w19,w0,w5,w1,w2,w3],[w19,w0,w5,w1,w10,w2,w4,w3],[w13,w19,w0,w5,w1,w2,w4,w3],[w19,w0,w5,w1,w2,w52,w4,w3],[w19,w0,w5,w1,w2,w4,w3,w16],[w27,w19,w0,w5,w1,w2,w4,w3],[w20,w19,w0,w5,w1,w2,w4,w3],[w38,w0,w5,w1,w2,w4,w3],[w38,w0,w1,w2,w4,w3],[w102,w0,w5,w1,w2,w4,w3],[w155,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w17],[w0,w5,w1,w2,w4,w17],[w79,w0,w5,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0 : LevelN true s19_T 7 s19_d_7_0 := levelStep_fast (nl := 1114) (nx := s19_x_6) (decHints s19_P 1030 [2992700584919237696,7409538624783643026,1008349879756519695,6429032998938886374,17877570822345874933,286410555292346065,17727015857355091968,4832911354692236817,17579668663937790955,4897964622139487039,8682942910169112053,18239452319869846328,1591160791853881585,7257021067978425924,16098798590467552939,11175231054425755669,2270648945044231647,17871169386149008375,103827999821590691,6769034158200399327,2661768608466616418,8649486199060104199,15719215295582434872,17349545866278405133,17298958969397839637,12951806090670608436,6886221244542465459,4565419622908532146,6770517386160354751,18306959809149317041,7710784819620818848,11316968486583263010,13166194045399135922,1104966278230816439,7714239050461476538,11741010636892921707,3881824668786820112,2236606623280829174,3881823629432082183,704514965831111673,6005056847616019952,8610938580959976947,1005675865614488648,1006238815967666526,1467596247877607239,16092936482497692740,4681036191499567685,5034856218127996847,8133333200035887862,3922880708744601446,8139516596612186040,8586439653461024367,7232203965822664712,16074181165491585846,9184825294588409712,16102765909340788720,9765979890768638944,18284948587740169011,4596751554520887286,878017172068897527,6770056988425483903,17356594235658487669,6770114286610038910,6770145474544433301,8754730148655548341,8357930900883785264,3387942154355636323,9324832996317323073,3712769730660997224,5034849244089639366,5712242269321390688,17897225705868957286,9043079959206711189,7808066343554065049,14692986148847573963,14651894843066134777,4308761047067474715,7340809908565794590,10338874106963809018,3255913818083800871,7759980539404292575,6561479106690267917,17850223518000328949,9651750269926256407,3167457562790534647,8150942724669398883,8651942066978239967,16105984379992569393,17832478941817928209,14365460387774749,2480658620659020608,15880228976655372057,18286545701030358470,13790558749661851933,16096465261466607461,17749282015798059809,2160013536600907672,12834689113352880002,15140527726233777599,13815916802840720831,10377513201366488332,17294289802251671842,2161385345577337629,3899570608617414499,36906161551213667,18028435974862872049,17717375467583484701,17518437615692272413,7123127892832174559,11021506615780318707,4248374251750694531,16110500390809059807,2160111398830430529,2966135054851497908,10660818216047103968,12622750956776308525,4980404295912059606,17749213163111966765,17960220202726711187,2159827474705891083,5899668361642631093,9836292861291663374,18284394524281013729,14482942292614166285,3899539354545982911,17681659104277000415,46861]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1 : List (List Nat) := [[w9,w5,w14,w2,w4,w3],[w28,w9,w0,w5,w2,w4,w3],[w26,w9,w0,w5,w2,w4,w3],[w9,w0,w5,w2,w4,w3,w30],[w9,w0,w24,w5,w1,w2,w4,w3],[w9,w0,w29,w5,w1,w2,w4,w3],[w36,w9,w0,w5,w1,w2,w4,w3],[w9,w0,w34,w5,w1,w2,w4,w3],[w9,w0,w1,w2,w4,w3,w11],[w6,w9,w0,w5,w1,w2,w4,w3],[w6,w9,w0,w1,w2,w4,w3],[w9,w0,w5,w1,w7,w2,w4,w3],[w9,w0,w5,w1,w7,w2,w3],[w8,w9,w0,w5,w1,w2,w4,w3],[w8,w9,w0,w5,w1,w2,w3],[w9,w0,w5,w1,w10,w2,w4,w3],[w13,w9,w0,w5,w1,w2,w4,w3],[w9,w0,w5,w1,w2,w52,w4,w3],[w9,w0,w5,w1,w2,w4,w3,w16],[w27,w9,w0,w5,w1,w2,w4,w3],[w20,w9,w0,w5,w1,w2,w4,w3],[w0,w107,w5,w1,w2,w4,w3],[w0,w24,w5,w1,w14,w2,w4,w3],[w0,w29,w5,w1,w14,w2,w4,w3],[w36,w0,w5,w1,w14,w2,w4,w3],[w0,w34,w5,w1,w14,w2,w4,w3],[w0,w1,w14,w2,w4,w3,w11],[w6,w0,w5,w1,w14,w2,w4,w3],[w6,w0,w1,w14,w2,w4,w3],[w0,w5,w1,w41,w2,w4,w3],[w0,w5,w1,w53,w2,w4,w3],[w65,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w14,w7,w2,w4,w3],[w0,w5,w1,w14,w7,w2,w3],[w8,w0,w5,w1,w14,w2,w4,w3],[w8,w0,w5,w1,w14,w2,w3],[w0,w5,w1,w14,w10,w2,w4,w3],[w13,w0,w5,w1,w14,w2,w4,w3],[w0,w5,w1,w14,w2,w52,w4,w3],[w0,w5,w1,w14,w2,w4,w3,w16],[w27,w0,w5,w1,w14,w2,w4,w3],[w20,w0,w5,w1,w14,w2,w4,w3],[w192,w0,w5,w1,w2,w4,w3],[w0,w193,w5,w1,w2,w4,w3],[w0,w158,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w136],[w15,w0,w24,w5,w1,w2,w4,w3],[w15,w0,w29,w5,w1,w2,w4,w3],[w36,w15,w0,w5,w1,w2,w4,w3],[w15,w0,w34,w5,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1 : LevelN true s19_T 7 s19_d_7_1 := levelStep_fast (nl := 1114) (nx := s19_x_6) (decHints s19_P 1115 [2181538681186174432,17352230766460927375,16105426968978546561,17618641814060464993,17718557442471945757,12619924392162227399,17451262867212850687,18410564772214826781,6770955831802498824,9833734921459828829,17007102859396745301,1005867441964769260,5154348798666002199,10220320656644338759,718473848219450616,718559294486828511,17762723639192575932,8689728434179373085,16131181455232536456,15411280117841646165,15986514099879935455,9358227089939449677,10511130079751430014,4115710103314882417,10200442290106753888,9222235373836558087,169199379646575620,6902030663376144132,15212585806751457030,16982506330000977985,13813720791623924715,16365517759345196989,4453427948644413919,18428368562400590643,14615833687170463261,14827194563802586612,5545762790145064893,15900922712371813627,7149033674882227696,16929969843083428319,2160242172317093803,17717050620407101129,12343042615705139895,12369898552326556430,12029468508587504095,13646433861726481323,16564129192119745204,18065784922454253041,17554796029212063773,2158276246855405385,7142134584147046530,16079572459050734121,898519106749464945,6583028298357965279,6596646531441036859,6831619079227177228,17705258934915062613,17417026928587527197,18209658949254985245,18360824966092315557,11483323075904904797,9358459051104399554,1065279294997393615,11238654187378680287,16101809011738747499,17997481283654710369,7722162491007932445,6889586167825893087,12747358166213639886,6830208816913546230,13281642220432572101,6187782430644549302,17072138398350423733,17784647831546160607,17643344747960265785,4746530992543547933,15716997276833537815,16869904255198721183,18240106035111004815,12393583808893284843,16076234246170746352,16094888551535101809,12816965270859808545,17074825742094759921,13820835047898029552,5412746248375770619,17715038541087245314,4885546392275247051,14043401099353667,14922996664735061347,16108001437857313135,501103007819123121,16088031811829260495,16088006551518182577,2228074680625839537,18352927963585964973,17395715075814976345,13969915484235051968,1654024508866098354,13969916184169246383,13969995305755473076,15428756977002463477,13169052037900094283,1493589222877343920,2159970660238090059,13970108998276472748,6074900559736610301,16135023021166707796,1811173034704262849,17361324942804632031,18247774193915469085,7224904118767312756,8106628596012544867,15122828359544821143,4900602038089388437,6128587618919002976,14409060613698933215,2159327320419725796,5298207983958269853,13095429305663214047,16099466023754507772,16085673950681365969,16126083623217394113,6196283286571685686,14194424436618894333,16275802550749487101,2797262386080250608,17429457411676371890,14679128254324669892,16103671032151145401,18283325437182341825,13514173652619416031,18162740594420201631,2158377041229983261,16140089578695291966,17758220332301566161,16275939747340209181,16138634509022000149,10240609565282270657,13902769958962874877,2953202329709109727,307164181784609247,1811122454737018931,2368761592548286943,4991675166793785186,10532023993196820014,17428668813474209265,1004725889432231410,612598633677733912,6853899486120244569,17980761278950530841,16113630925034655517,2158495838708656881,7923484439319011263,1076886977054414260,542138336648069190,72865771325227743,554161]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_2 : List (List Nat) := [[w15,w0,w1,w2,w4,w3,w11],[w6,w15,w0,w5,w1,w2,w4,w3],[w6,w15,w0,w1,w2,w4,w3],[w15,w0,w5,w88,w2,w4,w3],[w15,w0,w5,w69,w2,w4,w3],[w22,w113,w5,w1,w2,w4,w3],[w15,w0,w5,w1,w7,w2,w4,w3],[w15,w0,w5,w1,w7,w2,w3],[w8,w15,w0,w5,w1,w2,w4,w3],[w8,w15,w0,w5,w1,w2,w3],[w15,w0,w5,w1,w10,w2,w4,w3],[w13,w15,w0,w5,w1,w2,w4,w3],[w15,w0,w5,w1,w2,w52,w4,w3],[w15,w0,w5,w1,w2,w4,w3,w16],[w27,w15,w0,w5,w1,w2,w4,w3],[w20,w15,w0,w5,w1,w2,w4,w3],[w298,w0,w5,w1,w2,w4,w3],[w159,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w95],[w32,w0,w29,w5,w1,w2,w4,w3],[w36,w32,w0,w5,w1,w2,w4,w3],[w32,w0,w34,w5,w1,w2,w4,w3],[w32,w0,w1,w2,w4,w3,w11],[w6,w32,w0,w5,w1,w2,w4,w3],[w6,w32,w0,w1,w2,w4,w3],[w32,w0,w5,w69,w1,w2,w4,w3],[w32,w0,w5,w1,w2,w4,w97,w3],[w31,w0,w5,w88,w1,w2,w4,w3],[w26,w32,w0,w5,w1,w2,w4,w3],[w32,w0,w5,w168,w1,w2,w4,w3],[w32,w0,w5,w1,w2,w4,w3,w30],[w22,w0,w5,w88,w1,w2,w4,w3],[w39,w32,w0,w5,w1,w2,w4,w3],[w32,w0,w5,w1,w2,w52,w4,w3],[w32,w0,w5,w1,w2,w4,w3,w16],[w27,w32,w0,w5,w1,w2,w4,w3],[w20,w32,w0,w5,w1,w2,w4,w3],[w294,w0,w5,w1,w2,w4,w3],[w0,w194,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w156],[w28,w33,w0,w5,w1,w2,w4,w3],[w28,w0,w5,w1,w2,w4,w40,w3],[w31,w28,w0,w5,w1,w2,w4,w3],[w28,w105,w0,w5,w1,w2,w4,w3],[w28,w60,w0,w5,w1,w2,w4,w3],[w28,w0,w5,w1,w2,w4,w3,w18],[w22,w28,w0,w5,w1,w2,w4,w3],[w28,w204,w0,w5,w1,w2,w4,w3],[w28,w0,w29,w5,w1,w2,w4,w3],[w36,w28,w0,w5,w1,w2,w4,w3],[w28,w0,w34,w5,w1,w2,w4,w3],[w28,w0,w1,w2,w4,w3,w11],[w6,w28,w0,w5,w1,w2,w4,w3],[w6,w28,w0,w1,w2,w4,w3],[w28,w0,w5,w1,w2,w52,w4,w3],[w28,w0,w5,w1,w2,w4,w3,w16],[w27,w28,w0,w5,w1,w2,w4,w3],[w20,w28,w0,w5,w1,w2,w4,w3],[w160,w0,w5,w1,w2,w4,w3],[w87,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w62],[w33,w0,w24,w5,w1,w2,w4,w3],[w33,w0,w34,w5,w1,w2,w4,w3],[w33,w0,w1,w2,w4,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_2 : LevelN true s19_T 7 s19_d_7_2 := levelStep_fast (nl := 1114) (nx := s19_x_6) (decHints s19_P 1010 [17488239091566501115,1177374487974036589,18135208092961993183,3312346960743885803,18076004519103003952,16071892098422362157,5978022075007264514,3311472287667367243,13464307907262651280,15307155350174874292,12618506805303360075,12695072003065164107,8533745926022553419,3310166479133866399,6163044384650747665,3310711833965230148,9661029690419738800,3312472784621837725,3312608829514112881,18019710838882924673,17295906615819546925,8935212611112302445,3313808058692268356,11025131703955021809,11514474091100784930,9542551138641823162,6474306210399649115,6564941758222154197,14629087643634223886,15903656002884797151,18003877933101136345,9728463686709633581,13524641674833109611,16121597111230737055,8893461836123994402,15373564916330323835,1039077434191640249,206989858494828475,3310329816933849567,3313280294936907938,18168329064213874433,3310164615240922221,146505676136190162,3665780705603454687,16070955156406995408,247565737375310386,2479006698356375620,9675999129824845593,5192081989024617183,4903029872043494902,1767475342053094240,3311573852161913567,16069740227537854307,17563762590801772662,13808931430771688237,10102382874808509283,15217088393762097031,3665648632752648927,11458899217009804815,13026626405787545868,679478110026120895,14179920837312640193,7923172114502316308,17514264943494310853,4639344091741489968,13129169349098484576,806411581654314489,11172194460627610379,1853850130270576554,16193168414349909915,12024336414386957809,3057364088158156801,3310150674899923008,44952630774204324,9026022004616505055,15611410379512688120,767546003177731085,290223988043673672,17301759805205902095,17673582834638402861,7921867054324340013,16070379685590261515,3526363944136513618,7218691735776023263,2739086356767847763,8205351910411989394,18018733337826358859,3910328260852994208,3310501990710605923,18006849251151124933,3313979999122476896,6365969542089684486,536652476498176287,5122578426681713375,8085700691832303092,308491549166415349,10443977702892486535,17493915287601399519,16070093160682911832,16109644649494167920,16102194281807641442,13885018089280974178,15186052949123972788,9068544837115821495,18121689923822260465,8026223196964073003,517340634683762807,10446397402892252342,813756302148443211,445277519327050315,16090810936656982347,1677359926024729202,967701243292940559,8277463794862682847,16109647624497231768,4073510536806791794,17398310659878639235,3312512428638914349,9286306332244150385,306498959372902248,16093537988458865462,9430527921433696640,3310571097550616592,4048166071540246568,17573106691327230175,16098167400521746477,9430315752577955714,18123293559005654521,16111080081687824429,2604375099958058370,3310150540376010752,1142677442865860856,17488239107217285045,5501197461901524333,15379217425445896433,3310307216549731307,1143059390926617]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_3 : List (List Nat) := [[w6,w33,w0,w5,w1,w2,w4,w3],[w6,w33,w0,w1,w2,w4,w3],[w33,w0,w5,w168,w1,w2,w4,w3],[w33,w0,w5,w1,w2,w4,w3,w30],[w22,w0,w5,w69,w1,w2,w4,w3],[w39,w33,w0,w5,w1,w2,w4,w3],[w33,w0,w5,w1,w7,w2,w3],[w8,w33,w0,w5,w1,w2,w3],[w33,w0,w5,w1,w10,w2,w4,w3],[w13,w33,w0,w5,w1,w2,w4,w3],[w0,w24,w5,w1,w2,w4,w40,w3],[w0,w305,w5,w1,w2,w4,w3],[w0,w34,w5,w1,w2,w4,w40,w3],[w0,w1,w2,w4,w40,w3,w11],[w6,w0,w5,w1,w2,w4,w40,w3],[w6,w0,w1,w2,w4,w40,w3],[w50,w5,w1,w2,w4,w3],[w51,w0,w5,w2,w4,w3],[w60,w0,w5,w1,w2,w4,w97,w3],[w0,w5,w1,w2,w4,w40,w3,w30],[w22,w0,w5,w1,w2,w4,w97,w3],[w39,w0,w5,w1,w2,w4,w40,w3],[w0,w5,w1,w7,w2,w40,w3],[w0,w5,w1,w128,w2,w4,w3],[w0,w5,w1,w10,w2,w4,w40,w3],[w13,w0,w5,w1,w2,w4,w40,w3],[w163,w0,w5,w1,w2,w4,w3],[w0,w307,w5,w1,w2,w4,w3],[w0,w5,w1,w129,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w114],[w31,w0,w24,w5,w1,w2,w4,w3],[w31,w0,w34,w5,w1,w2,w4,w3],[w31,w0,w1,w2,w4,w3,w11],[w6,w31,w0,w5,w1,w2,w4,w3],[w6,w31,w0,w1,w2,w4,w3],[w31,w0,w5,w168,w1,w2,w4,w3],[w31,w0,w5,w1,w2,w4,w3,w30],[w22,w607,w0,w5,w1,w2,w4,w3],[w31,w39,w0,w5,w1,w2,w4,w3],[w31,w0,w5,w1,w7,w2,w3],[w31,w0,w5,w1,w10,w2,w4,w3],[w13,w31,w0,w5,w1,w2,w4,w3],[w157,w0,w5,w1,w2,w4,w3],[w68,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w55],[w26,w60,w0,w5,w1,w2,w4,w3],[w26,w0,w5,w1,w2,w4,w3,w18],[w22,w26,w0,w5,w1,w2,w4,w3],[w26,w204,w0,w5,w1,w2,w4,w3],[w26,w0,w24,w5,w1,w2,w4,w3],[w26,w0,w34,w5,w1,w2,w4,w3],[w26,w0,w1,w2,w4,w3,w11],[w6,w26,w0,w5,w1,w2,w4,w3],[w6,w26,w0,w1,w2,w4,w3],[w26,w0,w5,w1,w7,w2,w3],[w8,w26,w0,w5,w1,w2,w3],[w26,w0,w5,w1,w10,w2,w4,w3],[w13,w26,w0,w5,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_3 : LevelN true s19_T 7 s19_d_7_3 := levelStep_fast (nl := 1114) (nx := s19_x_6) (decHints s19_P 1059 [16096768884063415792,11196954586727257730,13448891158976828127,7922026056292545722,16102671018104757197,7380829903366240386,7578983759099964059,7922019250703143647,9430442159570387007,2972619156000632857,10583190016709586416,3312668964658626685,13365960186319217064,10761801307641154716,13382496843916506639,10583258550546331057,12853542438267596272,7924004064682648646,17678334551786220429,17778160449810819936,17323427957231802221,1886432164267952685,18300059508119409375,16071894474735611979,35454451968141458,7527629218813289183,11736120045511106389,11721231515339858281,3311843233460253761,16135266200209583066,18027344949103474695,16945667907255317215,1347385439462690603,17601793551819289119,16176351652452121389,2447340120154944223,16116898848783839775,17920631765860659479,17346189744609598253,16114194668792560429,11736132621139189170,17429749673700092150,12889278141822913069,6805553108018212340,16139544206529736178,2173902571862620992,10338626463072154084,11736132343576137215,16094508269311097085,17429524491552749746,16085782534798912557,16248420661051927872,14042074383489298544,306265106775295814,3638332660343763487,17560144776088060024,1720129633340295981,4751897677680914984,13623296711205441778,3904134090366050081,8680876495573540662,14041965261588598596,3310676588132838908,18429537962011987948,16119084489595927341,3255526666409998615,15865607457028621023,1720316980903468868,8674836699131162106,207867025605975943,18280919213997679648,17874210794156244013,4550851506394597510,17449339034871468919,17583181581826586637,3311099478213069069,16086441727603433357,18073753537798819984,3310675729610554669,18289926494095466445,3314599706897083693,16347822430673729550,18650063688949586,1174927063220366832,15851504647593328058,17375448878767090475,13046703068263734573,1142610482092228285,463358321839722741,18043639881184273206,12343042404161752912,3310614339227005114,18054418510551587565,5178869825566383661,18243515716887181317,211156772618962689,17798492767094654943,2446263086336773677,877271824217553705,2174660560192458994,2946162701844627890,284534935273811442,17500795669885476689,8011329735644556788,6016237299732509407,9761627183590026736,3310430706416350550,16111137842528523935,5025786265008562576,5794800694173316692,17500934473209175967,18370991219791748893,12024329796389625849,18010180643821976053,290267711133448697,5782045794080144884,8590113194959569887,16109444002530424952,2893731361001003523,9074787367033630839,9358328834040464486,716150466271971205,89491584752975348,9619114202152957831,1370184002085713799,9069083398062689355,16077779997500058411,16069392333440275459,4466937227107620481,4465039706065985329,1514299516936222289,16090036995503382559,13020404258418325267,5450901396711859385,13187629738320245163,18022925738053801140,16114229081697911101,17959112562693548819,6456338143231755645,9240816568331612053,17515589441029009849,18164107061797355837,13524545771731137074,3396371068506061750,13526847215237264723,4464214982276947448,18308222203578939281,1431865671571992893,16073978154347001978,798227598289499991]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_4 : List (List Nat) := [[w43,w0,w5,w1,w2,w4,w3],[w43,w0,w1,w2,w4,w3],[w608,w0,w5,w1,w2,w4,w3],[w310,w0,w5,w1,w2,w4,w3],[w60,w0,w24,w5,w1,w2,w4,w3],[w60,w0,w29,w5,w1,w2,w4,w3],[w36,w60,w0,w5,w1,w2,w4,w3],[w60,w0,w5,w1,w7,w2,w4,w3],[w60,w0,w5,w1,w7,w2,w3],[w8,w60,w0,w5,w1,w2,w4,w3],[w8,w60,w0,w5,w1,w2,w3],[w0,w24,w5,w1,w2,w4,w3,w18],[w0,w29,w5,w1,w2,w4,w3,w18],[w36,w0,w5,w1,w2,w4,w3,w18],[w0,w1,w2,w4,w3,w18,w11],[w6,w0,w5,w1,w2,w4,w3,w18],[w6,w0,w1,w2,w4,w3,w18],[w0,w195,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w18,w30],[w0,w5,w1,w2,w4,w18,w30],[w22,w0,w5,w1,w2,w4,w3,w30],[w39,w0,w5,w1,w2,w4,w18],[w0,w5,w1,w7,w2,w4,w3,w18],[w0,w5,w1,w7,w2,w3,w18],[w8,w0,w5,w1,w2,w4,w3,w18],[w8,w0,w5,w1,w2,w3,w18],[w13,w0,w5,w1,w2,w4,w3,w18],[w0,w5,w1,w59,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w18,w16],[w27,w0,w5,w1,w2,w4,w3,w18],[w0,w5,w1,w2,w103,w4,w3],[w0,w161,w5,w1,w2,w4,w3],[w0,w5,w1,w57,w2,w4,w3],[w0,w5,w1,w2,w104,w4,w3],[w22,w0,w24,w5,w1,w2,w4,w3],[w22,w0,w29,w5,w1,w2,w4,w3],[w22,w36,w0,w5,w1,w2,w4,w3],[w22,w0,w1,w2,w4,w3,w11],[w22,w6,w0,w5,w1,w2,w4,w3],[w22,w6,w0,w1,w2,w4,w3],[w22,w609,w0,w5,w1,w2,w4,w3],[w22,w0,w5,w1,w7,w2,w4,w3],[w22,w0,w5,w1,w7,w2,w3],[w22,w8,w0,w5,w1,w2,w4,w3],[w22,w8,w0,w5,w1,w2,w3],[w22,w13,w0,w5,w1,w2,w4,w3],[w22,w0,w5,w1,w2,w4,w3,w16],[w22,w27,w0,w5,w1,w2,w4,w3],[w0,w5,w63,w2,w4,w3],[w81,w5,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_4 : LevelN true s19_T 7 s19_d_7_4 := levelStep_fast (nl := 1114) (nx := s19_x_6) (decHints s19_P 1047 [9076255745624245312,14951095837677201095,14945141933220161639,4463951096843849575,16745014492667967042,16097874835414245217,9309275888797313059,10439125193514475294,5489319029555736051,11421658345778242271,17550773704499799007,16229018113086046781,10991128925473620997,5264136772791925026,9670178670086754527,8225693364225661214,4463086962843682833,7160744564266065923,16085559362950741488,17952079303686423687,6561246970688330680,6614480913352718303,6174990734735571212,13093566885578259231,17343909425973883313,2789566413113811773,2824846769477156338,7740417186555727723,8682375447443082875,12823255705333775211,10055248702679518059,10609904879045697284,3004813495747883999,16081566880556250178,16938412092602365669,12818157070244245777,4890895167824772799,16945660279186001392,16941907099481530155,3459910149926228465,3764430685039828788,13963381916535492895,4463368063410572785,6070276955498524996,9529044257463485407,4890655499643198475,16088057726518303914,9076255763873417445,16096180834277664346,4619147166160387139,290342831086515167,18292357108304051668,17298766033480284429,10380226498310369387,18321732976988709624,4675572557452211261,3391509591140392256,10439195562106478366,17906620603901873655,2683565116353348925,16088333359144453265,14324232836459615571,6564941541031624182,16092555534797835803,16133087882100587587,4989421798474956883,10865362077197000588,4464976845153588191,2325466841697797541,6043625357466394436,6043783686964514092,16564210008708688068,16768793357484343514,15293650680984911344,1530660115353111931,8960128666887306140,4465112182032434283,10111782194115376629,14570234643405653060,17836374674310970872,5766175603859167853,1048394498797985676,7196633723369903071,19144705425930432,4901047578871894084,2611521758180893540,10972984859018544095,2615557703351369205,1005433053884838400,7508495138950186599,9473103161229565781,7196547961502240248,17537971342472830853,9840916622626219581,8599942973508155480,2276074798719144437,4675068434151502057,14284849999454287424,7196635091483071464,16071647491169659022,432754440823767155,13026626398796805087,15802018927618471119,17526918066578382811,5523961759617993921,3980614858993376945,3703140920759448543,5452470891680231494,12810452903611050827,6286446304721500841,1007965051004133275,16097903498786610105,114628452826421107,12051052769109898244,16070130075902539152,16085515759097592691,8349551413117173431,17853875676545586620,18379998613542222973,1949596278918469437,14660306846535087071,2788307010121613751,16081074296147705330,13237973898318233459,8979170209784626679,17775852725388147797,14393542752052492093,8349470565659109047,4463142855960188167,16086928515214996103,10538494029773797747,17475056300951856132,16115302220028683533,1005573613380563843,4464619602067055013,9502445946400726888,16646709423884537336,15640431206671597041,17965104827268157663,1866528849020303421,15640435823764585975,2130448881031218143,94]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_5 : List (List Nat) := [[w45,w0,w5,w1,w2,w4,w3],[w45,w0,w1,w2,w4,w3],[w196,w0,w5,w1,w2,w4,w3],[w316,w0,w5,w1,w2,w4,w3],[w39,w0,w24,w5,w1,w2,w4,w3],[w39,w0,w29,w5,w1,w2,w4,w3],[w36,w39,w0,w5,w1,w2,w4,w3],[w39,w0,w5,w1,w7,w2,w4,w3],[w39,w0,w5,w1,w7,w2,w3],[w8,w39,w0,w5,w1,w2,w4,w3],[w8,w39,w0,w5,w1,w2,w3],[w0,w24,w5,w610,w1,w2,w4,w3],[w611,w0,w24,w5,w1,w2,w4,w3],[w0,w131,w5,w1,w2,w4,w3],[w0,w24,w5,w1,w2,w4,w612,w3],[w197,w0,w24,w5,w1,w2,w4,w3],[w197,w0,w5,w1,w2,w4,w3],[w0,w24,w5,w1,w2,w4,w3,w80],[w0,w5,w1,w2,w4,w3,w80],[w110,w0,w5,w1,w2,w4,w3],[w613,w0,w24,w5,w1,w2,w4,w3],[w6,w0,w24,w1,w2,w4,w3],[w0,w24,w5,w1,w2,w52,w4,w3],[w0,w24,w5,w1,w2,w4,w3,w16],[w27,w0,w24,w5,w1,w2,w4,w3],[w20,w0,w24,w5,w1,w2,w4,w3],[w0,w29,w5,w614,w1,w2,w4,w3],[w615,w0,w29,w5,w1,w2,w4,w3],[w130,w0,w29,w5,w1,w2,w4,w3],[w130,w0,w5,w1,w2,w4,w3],[w0,w29,w5,w1,w2,w4,w3,w90],[w0,w5,w1,w2,w4,w3,w90],[w67,w0,w5,w1,w2,w4,w3],[w616,w0,w29,w5,w1,w2,w4,w3],[w6,w0,w29,w1,w2,w4,w3],[w0,w29,w5,w1,w7,w2,w3],[w8,w0,w29,w5,w1,w2,w3],[w0,w29,w5,w1,w10,w2,w4,w3],[w13,w0,w29,w5,w1,w2,w4,w3],[w0,w5,w1,w149,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w108],[w6,w36,w0,w1,w2,w4,w3],[w36,w0,w5,w1,w7,w2,w3],[w36,w0,w5,w1,w10,w2,w4,w3],[w13,w36,w0,w5,w1,w2,w4,w3],[w6,w0,w1,w2,w4,w3],[w617,w0,w5,w1,w2,w4,w3],[w318,w0,w5,w1,w2,w4,w3],[w0,w34,w5,w1,w7,w2,w4,w3],[w0,w34,w5,w1,w7,w2,w3],[w8,w0,w34,w5,w1,w2,w4,w3],[w8,w0,w34,w5,w1,w2,w3],[w13,w0,w34,w5,w1,w2,w4],[w0,w34,w5,w1,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_5 : LevelN true s19_T 7 s19_d_7_5 := levelStep_fast (nl := 1114) (nx := s19_x_6) (decHints s19_P 1134 [9076255763873412163,12637632731729241774,12637293384195682144,4463511292192272224,16708182629326906409,16100342139708301166,4697589839566956179,10439336299563507678,10101009446033829375,4463596101151967199,10655509081798991753,4998467343517040122,10532024552213657172,17357049843813713232,6936670552604002621,5257916648701527603,2275408050955231748,11808290355291192817,15960177749481895536,8518121793372455903,16135691546042541023,13583947180912556931,2996945707038899699,13093833145162391442,16094681766320535244,9078325441042627971,11808329082275880894,921904170174225591,17415680003486536671,1953306862089628221,2197183951441720367,9076248026481066975,7655549784595544943,3416611418557529586,13527457024184137396,12747363685341847403,18139292000381206011,9075931630695362370,12747633719064181631,4464484359552413931,7527633066295428298,4280133622460159597,3820249191438249366,4463461084921559123,18031836355329661418,16092312984965746169,3110650614464247859,3826720412400575158,11808202368916083499,4464533093981063041,4901713626122149675,13155619291941799520,1527477496659599538,7148995335045846630,7666035545338190620,12961090613345756127,4464390901494126177,1347666000895406427,17632682686498874979,4464925078410595133,4464815637618696507,5527006709080409691,3604076622147368288,6155668055151573027,13142043839125774099,882135352796377319,14124416762668497261,14114030809654259125,16102752674041414434,16092984207302587331,306357075768336051,10839106527101941862,11059782926397248966,2743363018613138268,12350196643227120482,4464777244906053814,10105498217337839388,12376982131811402719,10433093840399985818,4464995042256442195,12941429675875236108,2800328431442345459,15470100810665664735,15372713847126868512,13310322587541043382,17023033921452654071,18069531746620947953,17783657164626189373,847766821432921405,16085515530146112516,2545942204393161171,1086444890616623443,4629701468463504928,7871718014048851490,8680749664882117942,14991916914772071391,3612542020554970079,4136100398871487026,822670316960881763,17713747367940668918,4466072462045900093,2716352455801823165,6136049897503378217,4265783134217248783,2310308391989990367,10229033609758430175,16122110368647733139,16081742801885069267,14325174100354265571,819855979426782049,13022918304895727270,2166735725924498100,12817609213554138635,77019763215045600,2490798970544283716,77638513572664633,16092936482598379588,1253745699362771939,4463360875781045753,16075286469314974046,7807864676715444195,14684844251542133595,15371868665787840780,4431047200246719411,15263175998011270111,12734525054954757923,11671047507583824424,9096700269206303371,13310020185032198973,6042084382229967032,17569623759561143253,1882401226045360653,10495006975422958347,16114434599294312945,2279383141089148387,282]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_6 : List (List Nat) := [[w0,w1,w7,w2,w4,w3,w11],[w0,w1,w7,w2,w3,w11],[w8,w0,w1,w2,w4,w3,w11],[w8,w0,w1,w2,w3,w11],[w13,w0,w1,w2,w4,w3,w11],[w0,w1,w2,w4,w3,w11,w16],[w27,w0,w1,w2,w4,w3,w11],[w6,w0,w46,w5,w1,w2,w4,w3],[w6,w58,w0,w5,w1,w2,w4,w3],[w6,w0,w5,w1,w35,w2,w4,w3],[w0,w5,w1,w35,w2,w4,w3],[w6,w0,w5,w1,w2,w4,w92,w3],[w6,w0,w5,w1,w2,w37,w4,w3],[w0,w5,w1,w2,w37,w4,w3],[w6,w0,w5,w1,w7,w2,w4,w3],[w6,w0,w5,w1,w7,w2,w3],[w6,w8,w0,w5,w1,w2,w4,w3],[w6,w8,w0,w5,w1,w2,w3],[w6,w0,w5,w1,w10,w2,w4],[w6,w13,w0,w5,w1,w2,w4,w3],[w6,w13,w0,w5,w1,w2,w4],[w6,w0,w5,w1,w2,w4,w3,w16],[w6,w0,w5,w1,w2,w4,w16],[w6,w27,w0,w5,w1,w2,w4,w3],[w6,w20,w0,w5,w1,w2,w4],[w73,w6,w0,w1,w2,w4,w3],[w6,w0,w46,w1,w2,w4,w3],[w54,w6,w0,w1,w2,w4,w3],[w6,w58,w0,w1,w2,w4,w3],[w110,w6,w0,w1,w2,w4,w3],[w6,w0,w1,w35,w2,w4,w3],[w67,w6,w0,w1,w2,w4,w3],[w6,w0,w1,w2,w4,w92,w3],[w132,w6,w0,w1,w2,w4,w3],[w6,w0,w1,w2,w37,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_6 : LevelN true s19_T 7 s19_d_7_6 := levelStep_fast (nl := 1114) (nx := s19_x_6) (decHints s19_P 1124 [3310307216540363596,9078085310379908875,16114017983300337147,17369869033238560567,4265818216047050301,12804492351558585899,17572816214117495730,16095007108539593139,4467384872497705409,6403959507054223183,8349659681541710513,5251166988837040563,12818009747496472063,16407103583634947569,17572794143044661937,1957691702237937144,4254559273741921835,18148237641700338651,16118169751188810715,17848670982047120371,7925886605382588717,18280871834903370686,17573005661307608893,4466928374948280508,8470705470730918879,3107270380593143771,10077648926178271115,13970004355356624095,12818001445330628082,16697294028231949816,14402416491862549169,12733846456665356478,13247302796589315271,351241029858226463,1346873342275883698,15846843327385353409,12894895890281266155,12876922594060684797,6655226995707589309,14077185692818325777,18426433756220800692,12760110475772628797,4464179798200274205,15911531604914266063,10228012399932656924,3681134190562434822,15448212133720290913,290769008918917908,819855453936726804,3860193350694472525,842258866537171795,3544727160780807950,17106414322850019933,10489749964706864915,9764617492995937841,7999764672923170199,11025179095313103142,2999483069008793078,4464114807057299090,1503940681418881965,7011529664879480307,14631136477127142491,10958629471031725259,16072080767518575371,16085515790248557316,17562771066753773669,16191489684134400333,16071993906058998193,1503950537866738452,4463751216599445693,18020647510885737084,3552768049544928317,7719210305557754538,13527577693883403533,13238941862080088988,18059631407978925559,16239401251211279218,16697291197189218171,17676969445912785074,6769211943661948290,1374463291545308657,13636324467173957131,4705681831367872845,16092297568272061663,6004162296458472452,14703004072983703827,2281655000250924227,13845718054018534599,14682824530297914620,5616563830592978428,16084102586263811585,11314414081090302756,6770535065781125945,16094884259846020934,11946462828577539251,16115309791172769219,2549348160658973732,1233666158657497379,1595645432928866713,16093153628891004764,15398897143933948453,1504023767479582965,8236508357825291942,10229376121449720678,8025966802430764600,207055365247245157,15154045556473613818,6932411958213616863,3809785035253986971,17943149178476235506,17420420968733230125,14176637696262035261,13057307146315494577,3538890750692540592,3809908180661886739,14073180615111560697,17729375093527791206,5041368075709348237,9035542354404963919,17313209103596960207,16083565872179778637,5114319630465352772,13383207931004478575,12168632305061851312,16112642843070247696,12917413448219474886,10686470465510460921,7801606420007896287,822670316960881766,16072007825534875302,17429138118225387955,819849467722196045,12810966094912475318,12251284081978553530,12768634241654281439,17501185329064136176,16097358159191950669,13135708969037621076,3332090351723088746,7379819532801293814,6115788573306576845,16420026001175956987,5452483292938722722,13714832700796259243,7351649200764816288,11759845418619239082,11197861334010160657,7360656354410980575,17753384028665864107,15267038245525866061,5617614528199867893,2209126528150534758,2061272710489417382,17343455483027737515,13136430999255357005,5616383280925140191,16138172051161822182,43340656756]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_7 : List (List Nat) := [[w6,w0,w1,w7,w2,w4,w3],[w6,w0,w1,w7,w2,w3],[w6,w8,w0,w1,w2,w4,w3],[w6,w8,w0,w1,w2,w3],[w6,w0,w1,w10,w2,w4],[w6,w13,w0,w1,w2,w4,w3],[w6,w13,w0,w1,w2,w4],[w6,w0,w1,w2,w4,w3,w16],[w6,w0,w1,w2,w4,w16],[w6,w27,w0,w1,w2,w4,w3],[w6,w20,w0,w1,w2,w4],[w0,w5,w1,w7,w2,w74,w4,w3],[w70,w0,w5,w1,w7,w2,w4,w3],[w83,w0,w5,w1,w7,w2,w4,w3],[w83,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w7,w2,w4,w3,w23],[w0,w5,w1,w2,w4,w3,w23],[w64,w0,w5,w1,w2,w4,w3],[w71,w0,w5,w1,w7,w2,w4,w3],[w8,w0,w5,w1,w7,w3],[w0,w5,w1,w7,w10,w4,w3],[w0,w5,w1,w7,w2,w52,w3],[w0,w5,w1,w7,w2,w3,w16],[w27,w0,w5,w1,w7,w2,w3],[w20,w0,w5,w1,w7,w2,w3],[w133,w0,w5,w1,w7,w2,w3],[w0,w5,w1,w7,w2,w74,w3],[w70,w0,w5,w1,w7,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_7 : LevelN true s19_T 7 s19_d_7_7 := levelStep_fast (nl := 1114) (nx := s19_x_6) (decHints s19_P 1074 [16071945527602138614,5619741229287600724,12810967100028149606,3312875673251344841,17634606004873715598,16079115052650593901,16084410291895117843,5617806087782528116,830718392645914999,11651006546583689995,12426803250202309855,3809959857813249819,6381028122235080183,17413414195305748703,16071181029844445005,4268063680767242628,7924540512201252651,9574433240245395334,4890657536211783156,10231290906227981813,2164921137893007325,800248193598611227,16098202568483173599,13368054903286396804,17739128799749058736,5618990766604335181,5452622893046004662,9574390715475733323,8637809979039001260,11581309768111713779,16116879702726571231,17892236741245316484,12217694270102064634,17480967593790031071,13236607837760586829,11643176817445020343,5616195344190335199,17922816427365632903,7412907591946329913,8349502451496378553,16071796727314692279,16128038925409759703,10230283756230277428,12168467043210289016,6115639851914419987,14289349205342637563,7921852496687789215,16102952459520172454,4473332132200971186,16091781421753900555,1878294689937748807,12127623651932179217,14147177568724725259,5425618858777811740,5282153530807751083,1263046352705622283,1202655909452556255,10727391028711590673,2656909103507114774,11839396728944152062,17457323562602367199,5617489427741493901,7268675992903016389,4579589714393779709,17507988878021792991,10727311619192232269,5619042414041320955,17371192780490723305,3312559012910446189,2164920244473356235,17602283278418769631,6698627232938307901,10898140743207183201,9075782250599721393,12055560860273914173,12651982536975531034,11605980798837105887,16119313249519772641,10230358522932886936,4962784880103841625,5616809406104847310,13970092323845294599,6065781791898283517,10871512121659571260,5617935039186846671,3048367513683552951,17394273084740014826,13380689039910049613,795843343777313978,18191410680141423839,17370842711396046925,18173395601632348749,16116287381172119949,5617863262068405912,2208827461166698484,16126539318143351521,7218704396018187969,16077478789424150543,16877008672029470886,11383292887586786802,2474909273052995328,4153690606986732869,4902912424607633957,7148991838172972640,7184995224317194581,1081134646355689718,16125787115806477808,2683567388486872484,16099873836145571807,5617243136923140067,6502631234927474263,17450371150867363960,1986572510657964621,6936679847424053957,17494683194068796979,12401695761100640061,2689261381054869945,1948736996003602258,16208933219047432857,5757279715583917839,17916691080688937468,4464285350977182285,18379157497409232823,17990277419358949330,1503955151697706557,17440716906222276083,18349881396383264925,11287392404184718717,14042025664604845279,17415901859980193274,12808182175144660029,12806395516988509681,14158741255615376881,16092805892322104287,6132532817539743140,4292978922482114075,1953316168937878751,10779745422454869177,6031691648530487579,16419961661229796635,12055561247533252088,881335858907280607,3178171410147363618,10562389343443218988,13360858452366571884,6150115083052190876,17578639109747768009,14027616735975360333,13033173484424026918,2504577728886033912,16076473609261229346,1016444449023178260,17983915346655941135,5619570485086863773,1124095719377770955,5620128257457090038,7923443739708332539,9574458460412140535,3095678408105267090,17968119739236445292,16129428720604483536,16095651710198067908,922061025107297156,1119793171025325259,14186147910883426813,10499796045131403509,14653326282187847097,12979186303124573275,17406231257868422645,17590943277263871261,16100155318408044353,11262926659693442180,1055]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_8 : List (List Nat) := [[w112,w0,w5,w1,w7,w2,w3],[w0,w131,w5,w1,w7,w2,w3],[w83,w0,w5,w1,w7,w2,w3],[w0,w5,w1,w618,w7,w2,w3],[w0,w5,w1,w7,w2,w3,w23],[w64,w0,w5,w1,w7,w2,w3],[w71,w0,w5,w1,w7,w2,w3],[w0,w5,w1,w7,w10,w3],[w0,w198,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w96],[w8,w0,w5,w1,w2,w52,w3],[w27,w8,w0,w5,w1,w2,w3],[w8,w0,w166,w5,w1,w2,w3],[w8,w165,w0,w5,w1,w2,w3],[w8,w0,w198,w5,w1,w2,w3],[w8,w0,w5,w1,w2,w3,w96],[w8,w0,w5,w1,w2,w321,w3],[w0,w5,w2,w89,w4,w3],[w94,w5,w1,w2,w4,w3],[w44,w0,w5,w1,w2,w4,w3],[w44,w0,w1,w2,w4,w3],[w619,w0,w5,w1,w2,w4,w3],[w153,w13,w0,w5,w1,w2,w4,w3],[w13,w0,w200,w5,w1,w2,w4,w3],[w201,w13,w0,w5,w1,w2,w4,w3],[w13,w323,w0,w5,w1,w2,w4,w3],[w110,w13,w0,w5,w1,w2,w4,w3],[w13,w0,w199,w5,w1,w2,w4,w3],[w0,w199,w5,w1,w2,w4,w3],[w64,w13,w0,w5,w1,w2,w4,w3],[w13,w0,w5,w1,w2,w4,w202,w3],[w203,w13,w0,w5,w1,w2,w4,w3],[w13,w0,w5,w1,w2,w93,w4,w3],[w0,w5,w1,w2,w93,w4,w3],[w13,w0,w5,w1,w2,w4,w3,w16],[w13,w27,w0,w5,w1,w2,w4,w3],[w47,w0,w5,w1,w2,w4,w3],[w47,w0,w1,w2,w4,w3],[w162,w0,w5,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_8 : LevelN true s19_T 7 s19_d_7_8 := levelStep_fast (nl := 1114) (nx := s19_x_6) (decHints s19_P 1045 [10676310217221445321,16112568707992623563,4466646836305435588,3673139291988746111,17984481662234051807,4464995331949246720,11066384121202604300,16052200633668001595,13596588919885317558,17415436617387323596,6769950069050309709,70152396396772246,18060806289553076239,16111285722842193664,10644700637248731945,1987447392300228411,16109588987133081883,1122439604383685673,4465549625481858450,17781819663954009973,16118750272974466621,17561176378262288004,9961383722839933261,10578010905877728012,16076491789857569051,13033273620340852436,10788773789231239765,11028361908277082427,11474594372780948169,13957140789874689247,16407090311416169914,12739228552852795824,1103981910296677564,16264842274060432722,9077432617720172016,10500460224389782315,17442196104269664027,9952387166526831762,17331785828753461727,16112839284790074445,10375188935866431017,13894977027734110147,9574401918583235007,11384846831564222906,6579189378588139314,1976321511949212443,7527628393370965262,15339000181788208435,2798559879871947115,17572956951767105600,9764757729620545019,2173186472007183047,10055175819663582603,13310310327195326130,13239972536127409655,10185132148331759800,12740919409804964389,14975840382359453174,2461997140034698169,2462770668031045929,11591998407369470571,17352615238474690043,13895777145656903741,10019759278095317945,16131680528610156301,2742448247689388180,13505102990833858226,16099067899793087595,7740502545922438116,15365708049569515231,2860376536114257771,2366273090466488955,13174531778368223682,15481317391497842168,10025622733499266998,16119773771146377394,13038647556694736883,11275608625943799007,2475507612011699387,15470472417274607826,5618162159385622192,10050336412644903790,13387998589032137951,212277044200691931,18403361579949990111,15194910044591693328,1089335062997970416,15712493692669293025,2194345770113553375,16149369396183425295,16081226861358018607,11592243716670607008,8952626785544977918,6331811684304477982,6779016684028116464,6967973003935155264,5577230183350622498,1501472603541038294,5617834050682817310,13129292494193686174,13712887668905741152,3323090971743425297,16077300194189451999,9076146192880890274,16122726076633964967,2166270865283348775,9670178670167277067,1248100804571011191,5618456897867815625,17315466315796705486,17908931150372369565,5620462508442622845,17557650355362137241,2073398240118292557,9761664618465480181,14111525115462554417,1957956765450321260,2255735605207102687,3081294336316727186,2477225919462503647,7206901336263052793,9765093578086675299,11011970552143615255,17644867285647775017,5977648180080485780,10727309664926716505,16092883705954059270,17144467328343434740,17108848349682265446,12453824177951072662,16098104633401335649,7809487363073073241,1374461651203978463,7925810736970726863,6980515710683504520,7922361273914519036,8277552403501342698,12261980142793501333,4900217265118368991,11479096112624055136,6137828314755468633,16111866122006892941,8079856564]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_9 : List (List Nat) := [[w27,w0,w5,w1,w2,w4,w3],[w0,w324,w5,w1,w2,w4,w3],[w0,w5,w1,w12,w2,w4,w3],[w0,w5,w1,w12,w4,w3],[w27,w0,w620,w5,w1,w2,w4,w3],[w27,w621,w0,w5,w1,w2,w4,w3],[w27,w0,w167,w5,w1,w2,w4,w3],[w0,w167,w5,w1,w2,w4,w3],[w27,w0,w5,w1,w82,w2,w4,w3],[w0,w5,w1,w82,w2,w4,w3],[w0,w48,w5,w1,w2,w4,w3],[w0,w48,w1,w2,w4,w3],[w0,w5,w1,w151,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_9 : LevelN true s19_T 7 s19_d_7_9 := levelStep_fast (nl := 1114) (nx := s19_x_6) (decHints s19_P 378 [14220546249529361472,288830789243773466,4248265906435097124,5617778887201927970,3183047876871979595,3209727274985314015,16082440022185196844,9764266748983243812,2842579695635754487,3195634154752791234,5616764659330403826,16122250413593013295,229112805074531445,18227439604615251679,16076476453484486477,15723718981497778275,18149494265122725371,17167143100921741405,2656897615559712701,11381074154528329205,17644951186364292949,13654345312886267438,5616465796060279323,10511994316317384682,4108461940292574980,7527633066295697302,7143326054412050261,2305084306275396825,4629861051827331578,8663322547944633910,2472851868993952120,16117427348975884997,6727643386850357492,3820705416811610662,6730020914726114082,7100854938739025366,6565674794249225695,3313953196270608863,2172097177491251109,7019387099419730401,1373912518570765983,3314262202973085459,16328730576243778215,1397070277789228561,8680787572565364209,17389828772560244514,4849787424]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7 : List (List Nat) := (((s19_d_7_0 ++ s19_d_7_1) ++ (s19_d_7_2 ++ (s19_d_7_3 ++ s19_d_7_4))) ++ ((s19_d_7_5 ++ s19_d_7_6) ++ (s19_d_7_7 ++ (s19_d_7_8 ++ s19_d_7_9))))
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := (LevelN_append (LevelN_append (LevelN_append s19_l_7_0 s19_l_7_1) (LevelN_append s19_l_7_2 (LevelN_append s19_l_7_3 s19_l_7_4))) (LevelN_append (LevelN_append s19_l_7_5 s19_l_7_6) (LevelN_append s19_l_7_7 (LevelN_append s19_l_7_8 s19_l_7_9))))
def s19_x_7 := toC16 s19_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_7 : 449 = s19_d_7.length := by decide +kernel
def s19_d_8_0 : List (List Nat) := [[w25,w0,w5,w1,w2,w4,w3],[w19,w0,w5,w1,w2,w4,w3],[w9,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w14,w2,w4,w3],[w15,w0,w5,w1,w2,w4,w3],[w32,w0,w5,w1,w2,w4,w3],[w28,w0,w5,w1,w2,w4,w3],[w33,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w40,w3],[w31,w0,w5,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_0 : LevelN true s19_T 8 s19_d_8_0 := levelStep_fast (nl := 449) (nx := s19_x_7) (decHints s19_P 879 [2251829878653411,562951880639749,3530836672092664543,16013076477691289662,15130423082239341855,8025970282714103327,17527996544628757493,5737850148755214147,9437063912549753073,9441593514196727583,8755806321136595427,12643709181379441271,8606245225002792817,17460368872682485879,1095766002214395892,4120774109203211774,17536867932816570488,12749742922129186061,17604484061297965935,217075347059199818,18018662861377008,9007534496043088,16099821050398641648,17501144342492743648,3312081789866006573,11736100022305087674,15905298223760670733,6907506969563618540,16779557884327427525,9921298634482678514,14623891592016068488,17690117848569429996,17870353968701800386,289360691333431510,4850078690508768260,13907076135605105476,9205622628696520575,17654637712075899129,9765923333139857600,5214961957824331591,17602705365311701572,18437032727448928132,17406331195364474322,15194866980231810872,6714286847209521156,17293942613170200576,2272594361169477675,12510346041250838387,16117698199377416671,18163544723967105553,17903927865992139037,16347934123849412893,16113072553796427633,15357802070822220577,9375921724112869625,217017229955037375,5789377351050388191,17294066857984139264,18243509107749343773,8012173610815718373,2158085877612753144,16126250139633520626,3593624369758794289,8295058711187234292,18154818870839882207,3593805561145439005,8390345957977562621,5837755228953735284,2323285073928345630,10447540896221558647,9761405927083079951,2158422548325200357,2161375376624037716,16077384990203174804,16109653226958158657,5899711069509713217,9765923313242444016,17533040749706182231,7007020685077792029,17316428530317291520,527447822539190589,161567611043053824,4683549277936607070,2972646299439485407,2160128990586650514,17722472953860448181,16109984120875388768,5183682615632067921,7052516490538567929,2966008432330498291,144185832775893056,2447832700657086016,1090422385504546911,4847669660421857789,17752922490173715268,15059209699183435655,13996612065215922655,2161204315810984676,1665754377739296742,18083434943167283682,4747357013302181135,233628926979556417,576468449005657859,18023417387484416,16149925718766188528,645439262628508145,17478221823366788367,5832670904784641872,6061269088598372831,10309933571835163106,17546550943733112614,2071280734017]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_1 : List (List Nat) := [[w26,w0,w5,w1,w2,w4,w3],[w60,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w4,w3,w18],[w22,w0,w5,w1,w2,w4,w3],[w39,w0,w5,w1,w2,w4,w3],[w0,w24,w5,w1,w2,w4,w3],[w0,w29,w5,w1,w2,w4,w3],[w36,w0,w5,w1,w2,w4,w3],[w0,w34,w5,w1,w2,w4,w3],[w0,w1,w2,w4,w3,w11],[w6,w0,w5,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_1 : LevelN true s19_T 8 s19_d_8_1 := levelStep_fast (nl := 449) (nx := s19_x_7) (decHints s19_P 959 [17813767835450033927,8376122836420879421,17399507085052835976,12647113665094360929,3671330292707653496,16107157023154963423,8614121509874432385,2490524897573293304,9358453765979445753,8685059390753545727,2457028029012519047,16083185027140194783,231055948292224145,2062543778344963,6043554743987994631,4614311510460727304,8049953375817568224,12822996552778724596,8038068195365352559,18095377514877632020,16129112092566320157,14492005126901727027,1954344477526194639,4901282185325068382,4508014930035776,2297100928746910436,2282464228974283249,16126529481440476401,4847740029166285985,18356545142047765316,16070037536392606013,16107719966653880705,17811253061677423203,15716991832365709853,2279348679230792159,1953983157574622452,16150722156260761439,31525572092899382,29060024950063232,7927461756219162656,2243902769117267903,2268825738291389948,2277447005264092668,2160516017707294492,4746649407026229707,9358248026069481465,2157746618275847962,13961685966046732267,16075300982809918487,5145430694449059009,8319047806704545911,8448323558291553783,16102464850168635253,18361154786839530371,4826506261777905965,10360518297043989551,1232475427487104502,17595542835193415544,18285142171046764524,8685059422571192812,3457671593925220487,16231801890689326580,6934731935786594405,1288028453973466676,16106312567136005623,11487835217461835105,16106619651363962100,7148202804211250067,2157895323537953247,15122961233476743021,3845565820142395241,16109725451223322494,11906942162471613987,6611811499909407711,15123066786801639294,16087387691939667455,17834049954612904673,7885147612068675869,14963524192779895775,9669858986518322682,17763221535439627231,16086327858819845405,2158879944660432097,16364077596060546670,18315563120018580265,4465638555734994285,13970050861441998773,17995854086957817756,10562873938229972509,8251212649642336290,17158136590730691186,3540444904224334643,17947371250363289374,17298045789538331949,2160548650514829373,16099861166972723099,17298045728620228849,7196687599403189277,17428699393651326451,17428650126387125793,3751520548851679475,3312980127909240606,13826118973468164029,3594404932332017904,1735881573572665137,1301845895860786449,17523789816430452498,4466798832482328365,1269930698679246753,16086170802913926942,2157753351534410225,8138305582893437375,14698855142021528191,14962398318127164203,18216813394113535472,17488237059228184838,3737867010643844954,8349469466033659388,13759024485966668571,3103736619606154738,17438745975048962783,447248203871498285,1370504819584008927,7799662152976824419,17726976645098151784,2883112444232101933,17429951102165638950,8502355781494170449,12840290153662255583,7348557235225489584,16089705539746788495,10588863529684769713,16083252240495997747,3545231147060640225,16139758331336253262,2160940431800400915,16076852172867629560,18231379483111062274,1359818738680007577,3959247771685432816,5578610184927]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_2 : List (List Nat) := [[w6,w0,w1,w2,w4,w3],[w0,w5,w1,w7,w2,w4,w3],[w0,w5,w1,w7,w2,w3],[w8,w0,w5,w1,w2,w4,w3],[w8,w0,w5,w1,w2,w3],[w0,w5,w1,w10,w2,w4,w3],[w13,w0,w5,w1,w2,w4,w3],[w0,w5,w1,w2,w52,w4,w3],[w0,w5,w1,w2,w4,w3,w16],[w27,w0,w5,w1,w2,w4,w3],[w20,w0,w5,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_2 : LevelN true s19_T 8 s19_d_8_2 := levelStep_fast (nl := 449) (nx := s19_x_7) (decHints s19_P 950 [18001977812725404383,16108599576794992941,12734511648237025298,15072980685871459824,17794623663622722271,18361984719986688479,14203773867445128104,18329388060344383615,16071952129902889757,4466202899663155281,4464865890291277795,17343681981190107607,12980182338853068713,3310451540125429232,3310587927228243826,9194430638968749986,661516708948706544,16521750051900039903,9358235323658440593,11664262690369691538,17811173043182706171,3725833549928161083,10512872548763247327,13339413547506655711,3314070841892740595,14861307658591461296,4465633867090247159,17957045724415652386,16124643674089789725,17406945985801617267,17380199722397987373,17678240362123043629,16079313980403041069,17884602429691893298,4546377857571175235,10605400853259099640,6770000625531499231,4464650296042835742,4295604959870902025,16518045844813722335,3314352316870499825,16118169708240494528,2187679455831260147,17330941902307873759,16137292423208762397,4818660573485592642,3612452334703091283,9399701276090823218,2460446297545631013,2881057875180606193,2185621167427942735,11472143739181735410,16075948474328817138,16078384463867261314,17850564540206296033,16535997360960962333,17478997018052648737,16075667032705594685,3310830015861838033,3310746558453129828,4818613774253421188,11482495556446904106,5747769544859841115,15563507690880087984,4175370522209821151,17479559890610332127,16077384133981710381,3312853824027736817,7196477592682462002,5701084140131597823,15201689269223871697,17384177609355895263,16519735794139783245,16084639053147151857,13183394568262784083,17434610571393700173,5606451510892365101,2234593754140045791,15289141779791880927,4463600983226577281,1410153642534342466,5971511499721872670,16515876260323208785,3310186605379147030,17317798469482443829,3311214712483439917,5618294746093117301,6368457072491493185,5971512719093981009,3313614544295878442,10583402827549595093,6332869874234127614,4464140173489331998,16074123187756855637,2157758363826177154,17428680710849285342,3310166475375770827,2184635243777154833,17673214911346713567,1406212730866714909,15708083668363056357,6870228861744673521,14059667265015651835,1158568673969933709,18362726950467347092,2222771460397591876,7124431152358822673,15993090684548715281,2986310352425908440,17965182367321874834,17573492434931962669,14424785588217591341,16075876148863432133,14036930450084984865,17415946501920734706,7506924572778701078,3196690548459351900,3311778440202543708,17808041303658913568,2459849828543332909,2173742374426979827,8251180023913332209,3175568127873413762,3310803431406326495,6782740250757321318,5280297798185738975,10650307360998318815,5618410284593327603,3665816375843592066,14280346395534252737,3313766242336252177,12550961236729560858,2972725376394867167,9430278967655788946,14762748862696586455,17510804373152898266,14984284209267294509,4463509411383343818,2482378367442345783,2382925348868670175,3683416884832641310,9432277035882848818,3310799188790506098,3311788212863820534,13703883841922248490,5854101237443539423,14336603045404479970,16311229665549344605,1883312875798212113,4980402909732668383,1288736676740207074,1303070]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8 : List (List Nat) := (s19_d_8_0 ++ (s19_d_8_1 ++ s19_d_8_2))
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := (LevelN_append s19_l_8_0 (LevelN_append s19_l_8_1 s19_l_8_2))
def s19_x_8 := toC16 s19_d_8
theorem s19_n_8 : 32 = s19_d_8.length := rfl
def s19_d_9 : List (List Nat) := [[w0,w5,w1,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9 : LevelN true s19_T 9 s19_d_9 := levelStep_fast (nl := 32) (nx := s19_x_8) (decHints s19_P 64 [2247856136159181887,18311396345690141941,1438178376350113539,4557413296888803903,3481059513836975411,17680585916795777359,3414277584336367569,8212366645452014330,5886025833327318005,40649440556655]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 10 := lowSearch s19_B s19_l_9 (by decide +kernel)

def T_raw : Nat := 45317059016191212
def wit : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s19_T) (V := 12) (p0 := 2) (p1 := 34) (p2 := 39) (p3 := 63) (by decide +kernel) (by decide +kernel) s19_B (by change LowN true s19_R s19_T 10; exact s19_L) h hlt

end PEqualNP.Outside.V_meta_128396__k12

theorem PEqualNP.Outside.V_meta_128396__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45317059016191212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45317059016191212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128396__k12.upper, PEqualNP.Outside.V_meta_128396__k12.lower⟩
