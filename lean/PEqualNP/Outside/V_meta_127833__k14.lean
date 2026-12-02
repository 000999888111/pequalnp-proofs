import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127833__k14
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 14468034567615334600
def w4 : Nat := 18085043209519168250
def w5 : Nat := 18374966859414961920
def w6 : Nat := 868082074056920076
def w7 : Nat := 12587190073825341102
def w8 : Nat := 723401728380766730
def w9 : Nat := 6124988953138320640
def w10 : Nat := 18229723555195321596
def w11 : Nat := 14699973487531969536
def w12 : Nat := 9838263505978427528
def w13 : Nat := 17940362863843014904
def w14 : Nat := 47851476196393130
def w15 : Nat := 12249977906276641280
def w16 : Nat := 8102099357864587376
def w17 : Nat := 18413248040372076424
def w18 : Nat := 8574984534393648896
def w19 : Nat := 16204198715729174752
def w20 : Nat := 17149969068787297792
def w21 : Nat := 66992066674950382
def w22 : Nat := 14766965554206919918
def w23 : Nat := 14719114078010526788
def w24 : Nat := 17316604797659443280
def w25 : Nat := 15982393049595305420
def w26 : Nat := 9857404096456984780
def w27 : Nat := 11596945995831746800
def w28 : Nat := 3526372316402430192
def w29 : Nat := 17348130476094714048
def w30 : Nat := 57421771435671756
def w31 : Nat := 3674993371882992384
def w32 : Nat := 17216961135462248174
def w33 : Nat := 2459565876494606882
def w34 : Nat := 4919131752989213764
def w35 : Nat := 18422818335611355050
def w36 : Nat := 18432388630850633676
def w37 : Nat := 14738254668489084040
def w38 : Nat := 17908837185407744136
def w39 : Nat := 17940089119807373312
def w40 : Nat := 289581452671372492
def w41 : Nat := 18084954904991541930
def w42 : Nat := 17197820544983690922
def w43 : Nat := 18446462603027742720
def w44 : Nat := 17330115802703130752
def w45 : Nat := 17870556004450629632
def w46 : Nat := 17294086455919964160
def w47 : Nat := 67555025218437360
def w48 : Nat := 9871608910517829632
def w49 : Nat := 10127624197330734220
def w50 : Nat := 8070573679429316608
def w51 : Nat := 31525678435270768
def w52 : Nat := 18084767257870336000
def w53 : Nat := 17361376567555522560
def w54 : Nat := 1011883480445546154
def w55 : Nat := 18226291996584102912
def w56 : Nat := 17654379923751630080
def w57 : Nat := 17676898265491109200
def w58 : Nat := 12321567108377804800
def w59 : Nat := 18062524867779689130
def w60 : Nat := 17940239237504338056
def w61 : Nat := 18442521884633399280
def w62 : Nat := 8606510212828919664
def w63 : Nat := 17866052336102733808
def w64 : Nat := 9291067801709084912
def w65 : Nat := 17510262536618963712
def w66 : Nat := 18190316457151233136
def w67 : Nat := 9869789184413698296
def w68 : Nat := 8286749760128316160
def w69 : Nat := 10376012068900765696
def w70 : Nat := 18406492537850232688
def w71 : Nat := 17546291883402130304
def w72 : Nat := 4900141572265397452
def w73 : Nat := 5787213827046133840
def w74 : Nat := 15875430926332779600
def w75 : Nat := 936480493413534732
def w76 : Nat := 17197558131071778816
def w77 : Nat := 1085086035472220160
def w78 : Nat := 1080880403494997760
def w79 : Nat := 17908837666444081400
def w80 : Nat := 18014673391583296000
def w81 : Nat := 6510615555426900570
def w82 : Nat := 10159839286736650240
def w83 : Nat := 10127469664407388160
def w84 : Nat := 18084855562397962320
def w85 : Nat := 14757170082422194176
def w86 : Nat := 18228597638108347640
def w87 : Nat := 6172840429334713770
def w88 : Nat := 18134574035108557568
def w89 : Nat := 17197782431443897344
def w90 : Nat := 10126498280243760264
def w91 : Nat := 12297641735351828480
def w92 : Nat := 9838338564826909900
def w93 : Nat := 17908841875512032460
def w94 : Nat := 2459715994191571626
def w95 : Nat := 1075809086499326634
def w96 : Nat := 17447783518500485802
def w97 : Nat := 4899991162510656512
def w98 : Nat := 9151454082924314368
def w99 : Nat := 69806859392385272
def w100 : Nat := 71776119077928960
def w101 : Nat := 10304393179985645312
def w102 : Nat := 18374686483949813760
def w103 : Nat := 8138128704647753968
def w104 : Nat := 1083132237668945672
def w105 : Nat := 18446593444911478528
def w106 : Nat := 17339123139398922400
def w107 : Nat := 2497847057451721386
def w108 : Nat := 922126094231669964
def w109 : Nat := 6147507294877799760
def w110 : Nat := 14754017507706719424
def w111 : Nat := 12320347724212513530
def w112 : Nat := 14703351238792891404
def w113 : Nat := 10342674360942759816
def w114 : Nat := 12658122850304700330
def w115 : Nat := 868294004923223244
def w116 : Nat := 67818908009165040
def w117 : Nat := 9871759028214794376
def w118 : Nat := 14699974363705298124
def w119 : Nat := 17294087486712115440
def w120 : Nat := 18157106326901817344
def w121 : Nat := 13546546207307792384
def w122 : Nat := 307375364743889988
def w123 : Nat := 4918005835902239808
def w124 : Nat := 289431334974407748
def w125 : Nat := 4899991454568432708
def w126 : Nat := 5497853135693827148
def w127 : Nat := 17699416607230588320
def w128 : Nat := 11574427654092267680
def w129 : Nat := 17050888365133589664
def w130 : Nat := 57646071807790284
def w131 : Nat := 18037191733322775120
def w132 : Nat := 6148820867675914240
def w133 : Nat := 17307597460963651632
def w134 : Nat := 3472540227093983472
def w135 : Nat := 18014674465325120250
def w136 : Nat := 14178673876263027908
def w137 : Nat := 792352059624980480
def w138 : Nat := 792363097690933770
def w139 : Nat := 10088217099286645760
def w140 : Nat := 8318992938620354560
def w141 : Nat := 10145638870722317516
def w142 : Nat := 12610271374108307200
def w143 : Nat := 4957412933946328268
def w144 : Nat := 18082139425079339520
def w145 : Nat := 17555862178641408930
def w146 : Nat := 866956156969946120
def w147 : Nat := 886096747448503372
def w148 : Nat := 904111420840086668
def w149 : Nat := 913681716079365294
def w150 : Nat := 13889313184910721216
def w151 : Nat := 17721757996317431040
def w152 : Nat := 4919281870686178508
def w153 : Nat := 10127482910086532108
def w154 : Nat := 4539697694678990592
def w155 : Nat := 12587011257156897804
def w156 : Nat := 18062513142518968320
def w157 : Nat := 13892690936171643084
def w158 : Nat := 5497782492071726092
def w159 : Nat := 16927600444109941482
def w160 : Nat := 16909585770718358186
def w161 : Nat := 18422724877122972330
def w162 : Nat := 12586998011477753856
def w163 : Nat := 18134583561346022314
def w164 : Nat := 18067028536127584954
def w165 : Nat := 17216886076613765802
def w166 : Nat := 13455342791504362234
def w167 : Nat := 768438411859724970
def w168 : Nat := 14450019894223751304
def w169 : Nat := 18062249259728240640
def w170 : Nat := 9839389423065401484
def w171 : Nat := 9856278179370010824
def w172 : Nat := 17198946462070664878
def w173 : Nat := 14467963923993233544
def w174 : Nat := 12587260717447442158
def w175 : Nat := 10127619782104352904
def w176 : Nat := 14738179901698377864
def w177 : Nat := 9857403804399208584
def w178 : Nat := 12321754755499010730
def w179 : Nat := 17197820837041467118
def w180 : Nat := 18062525211377072890
def w181 : Nat := 922125269597948940
def w182 : Nat := 9259542123273814144
def w183 : Nat := 9799982325021313024
def w184 : Nat := 4629771061636907072
def w185 : Nat := 289360691352306692
def w186 : Nat := 12731870419501494448
def w187 : Nat := 19140590478557252
def w188 : Nat := 13474975696904305408
def w189 : Nat := 4919056694140731392
def w190 : Nat := 11529390970613309440
def w191 : Nat := 6845575888801652480
def w192 : Nat := 18377781652132396810
def w193 : Nat := 15914838024376868060
def w194 : Nat := 5764695485306654720
def w195 : Nat := 5832250510525092080
def w196 : Nat := 17364456273855836410
def w197 : Nat := 18446556061516125440
def w198 : Nat := 5787390436101386480
def w199 : Nat := 6125175870115086080
def w200 : Nat := 11574515958619894000
def w201 : Nat := 12250071364765024000
def w202 : Nat := 3038287259199220266
def w203 : Nat := 13835269164735971328
def w204 : Nat := 11719107999768421026
def w205 : Nat := 3746713415867891712
def w206 : Nat := 12316969972951591662
def w207 : Nat := 12259548201515919906
def w208 : Nat := 3675217672255110912
def w209 : Nat := 12295014589755599520
def w210 : Nat := 12252792698994076170
def w211 : Nat := 11577242446809702570
def w212 : Nat := 723578337436019370
def w213 : Nat := 1081144286285725440
def w214 : Nat := 12659524727630441130
def w215 : Nat := 11574438692158220970
def w216 : Nat := 13889326430589865164
def w217 : Nat := 17294102948594384640
def w218 : Nat := 48038393173158570
def w219 : Nat := 12249978636421081770
def w220 : Nat := 3472328296227680304
def w221 : Nat := 12153149036796881064
def w222 : Nat := 18203827462194920608
def w223 : Nat := 18419722480234004480
def w224 : Nat := 3002396888967850
def w225 : Nat := 18420003542893920160
def w226 : Nat := 18442505391958978800
def w227 : Nat := 18158790778715962368
def w228 : Nat := 1080863910820577280
def w229 : Nat := 6655295901103053916
def w230 : Nat := 18182435037542415444
def w231 : Nat := 18422255377067868072
def w232 : Nat := 18226349102469283824
def w233 : Nat := 17072280789786094828
def w234 : Nat := 18419899089289257120
def w235 : Nat := 6845471435196989440
def w236 : Nat := 18442240478376099840
def w237 : Nat := 70932776479359228
def w238 : Nat := 17577549349719638016
def w239 : Nat := 17050909255854522272
def w240 : Nat := 14700029562624999168
def w241 : Nat := 18422817605466914560
def w242 : Nat := 18229445395933298688
def w243 : Nat := 18162168529976884236
def w244 : Nat := 17364467268972116730
def w245 : Nat := 12295003594639319200
def w246 : Nat := 1148435428713435120
def w247 : Nat := 18298404497500732912
def w248 : Nat := 15924971278159633664
def w249 : Nat := 15986934255957377024
def w250 : Nat := 3689292520605548544
def w251 : Nat := 281062659915680
def w252 : Nat := 18420002855699152640
def w253 : Nat := 6845751810662137600
def w254 : Nat := 6866968313454157644
def w255 : Nat := 1084258154755919628
def w256 : Nat := 18432107379212156928
def w257 : Nat := 17577817561837401072
def w258 : Nat := 14771525306237779968
def w259 : Nat := 18443647853259980800
def w260 : Nat := 2814792717434890
def w261 : Nat := 17365598692207165440
def w262 : Nat := 18377512271783528970
def w263 : Nat := 18082228416801733360
def w264 : Nat := 18082217421685453040
def w265 : Nat := 6196671613727866880
def w266 : Nat := 17364191317323284480
def w267 : Nat := 18220716218499529948
def w268 : Nat := 17364456230906163440
def w269 : Nat := 18398611856975790080
def w270 : Nat := 47288517652906152
def w271 : Nat := 3511172435728281786
def w272 : Nat := 14974187289516638208
def w273 : Nat := 17578658688232845552
def w274 : Nat := 18216212550151634124
def w275 : Nat := 17364192047467724970
def w276 : Nat := 18229670572478745804
def w277 : Nat := 18085032171453214960
def w278 : Nat := 1083695153262759680
def w279 : Nat := 17721945944086347760
def w280 : Nat := 6076574518398440532
def w281 : Nat := 935637099275357436
def w282 : Nat := 281406257299440
def w283 : Nat := 18442520853841248000
def w284 : Nat := 191968863329059498
def w285 : Nat := 17365863605790044400
def w286 : Nat := 11574990612635754658
def w287 : Nat := 17940925822386501882
def w288 : Nat := 17940365071456205562
def w289 : Nat := 9838301035402668714
def w290 : Nat := 768614333720210090
def w291 : Nat := 11577253441925982890
def w292 : Nat := 17316428875798958160
def w293 : Nat := 17506321826814554866
def w294 : Nat := 15046755950319947984
def w295 : Nat := 18384537154654240546
def w296 : Nat := 45036683478958240
def w297 : Nat := 11574251045037015040
def w298 : Nat := 6872211557990727680
def w299 : Nat := 720586935663331840
def w300 : Nat := 723390690314813440
def w301 : Nat := 17723071912712929280
def w302 : Nat := 12249790989299875840
def w303 : Nat := 47850746051952640
def w304 : Nat := 9982943851654580874
def w305 : Nat := 18388477864458649392
def w306 : Nat := 14916149568230969088
def w307 : Nat := 12288259087233755784
def w308 : Nat := 9847833801217706154
def w309 : Nat := 13902824189954408688
def w310 : Nat := 13889366167627297008
def w311 : Nat := 18389322083230547712
def w312 : Nat := 17293822573129236480
def w313 : Nat := 1152640029898506240
def w314 : Nat := 4222124651642880
def w315 : Nat := 14770906264011328764
def w316 : Nat := 67553994426286080
def w317 : Nat := 18378908608601456640
def w318 : Nat := 18379188984066604800
def w319 : Nat := 6148895926524396612
def w320 : Nat := 17361654726817545468
def w321 : Nat := 18446650250148948650
def w322 : Nat := 18446687779573189836
def w323 : Nat := 225176545447116
def w324 : Nat := 71209853409623292
def w325 : Nat := 189714821541920928
def w326 : Nat := 284572232312881392
def w327 : Nat := 217017207094444032
def w328 : Nat := 146932179850101258
def w329 : Nat := 18158794077250846464
def w330 : Nat := 216176080698999552
def w331 : Nat := 17433980550169882864
def w332 : Nat := 14757432788391882478
def w333 : Nat := 6149008514797120170
def w334 : Nat := 17216698429492559872
def w335 : Nat := 1229764173535182848
def w336 : Nat := 17216923606038006988
def w337 : Nat := 3689330050029789730
def w338 : Nat := 18374873400926579200
def w339 : Nat := 187647121205930
def w340 : Nat := 15987159432502824140
def w341 : Nat := 13527593556008217258
def w342 : Nat := 280375465148160
def w343 : Nat := 4607252719897427952
def w344 : Nat := 18446744069414584320
def w345 : Nat := 18446742978492890880
def w346 : Nat := 18374897590182395904
def w347 : Nat := 4557430618215890688
def w348 : Nat := 13889382454143287232
def w349 : Nat := 17361377598347673840
def w350 : Nat := 17361587673788104704
def w351 : Nat := 3746767223218188528
def w352 : Nat := 18374950366740541440
def w353 : Nat := 17361377392189243584
def w354 : Nat := 18389305796714557488
def w355 : Nat := 1081091509727579904
def w356 : Nat := 67766131451019504
def w357 : Nat := 18446674533894045888
def w358 : Nat := 18446686903399861248
def w359 : Nat := 18446727516610621680
def w360 : Nat := 264913582878960
def w361 : Nat := 18446463479201071308
def w362 : Nat := 17361429550272098352
def w363 : Nat := 18374742559042843392
def w364 : Nat := 18446726485818470400
def w365 : Nat := 263882790727680
def w366 : Nat := 18446463633819894000
def w367 : Nat := 17361640450346250240
def w368 : Nat := 14757170958595522764
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0x1e0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 434041037028460038
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8,16,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [0x1e0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 500470145159923442
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (1080880403494997760,3,[0,1],false) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[2,0,3],false),(1085102592571150095,4,[3,0,1],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[3,1,2],true),(3689348814741910323,3,[0,2,3],false),(4919131752989213764,3,[2,3],false),(1080880403494997760,3,[0,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_7
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(6,[]),(2,[]),(3,[]),(7,[]),(4,[]),(5,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,4,5,6,7,9,10],[0,2,3,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,16,32,64,128,512,1024]
def s6_QM : List Nat := [1,4,8,256,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 8 8 511 7 9 512 18049651735527937 9223372036854775807 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[3,0,2,5,1,4,8,9,6,7,10,11,12,13,14,15]]
def s6_d_4 : List (List Nat) := [[w3,w1,w2,w4,w5],[w6,w0,w7,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 2 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w0,w1,w2,w4,w5],[w1,w2,w4,w5],[w8,w1,w2,w5],[w9,w0,w1,w2,w5],[w0,w2,w10,w5],[w6,w0,w1,w2,w5],[w6,w0,w2,w5],[w0,w11,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 2) (nx := s6_x_4) (decHints s6_P 156 [0x31310102e12121,0x8263e03553114242,0xe11e31e00e123232,0x151e01e23e03e103,0x5113121103302442,0x1e21e43e0533211,0x40012213e41e040,0x4040e024423553,0xe01e304029724343,0x234221211e032323,0x33434430e4033043]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 8 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 8) (nx := s6_x_5) (decHints s6_P 28 [0xb1510a17612141,0x504544b43b2b1b4,0x3]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 464440798376756850
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[2,3,0],false) := mkSlice (w := 2) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (1080880403494997760,3,[0,1],false) := mkSlice (w := 8) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[2,3,0],false),(1085102592571150095,4,[3,0,1],false),(18374966859414961920,4,[0,1,2],false),(4919131752989213764,3,[2,3],false),(1080880403494997760,3,[0,1],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[]),(2,[]),(3,[]),(5,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1,0,2,1]],[1,4,5,6,9,10],[0,2,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,16,32,64,512,1024]
def s7_QM : List Nat := [1,4,8,128,256,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 6 6 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,3,2,5,4,6,10,7,8]]
def s7_d_5 : List (List Nat) := [[w0,w1,w2,w4,w5],[w6,w0,w1,w2,w5],[w0,w11,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 58 [0x131323042020e030,0xe12033045544200,0x3303041e12134554,0x54151e12442151]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 3 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 3) (nx := s7_x_5) (decHints s7_P 24 [0x1812705020603010,0x42521519]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 7957419012188434030
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64]
def s8_QM : List Nat := [1,16,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x1e0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 543254994464933770
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false),(12297829382473034410,3,[3,2,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,256,512,1024]
def s9_QM : List Nat := [1,4,16,32,64,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,4,3,5,1,6]]
def s9_d_3 : List (List Nat) := [[w12,w0,w13,w5],[w14,w12,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w12,w0,w2,w5],[w15,w0,w1,w2,w5],[w14,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 9 [0x441313200]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 14 [0x55e016141e51e020,0x1e]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 10272304543006887566
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,128]
def s10_QM : List Nat := [1,16,32,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 472322217985574542
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[3,2,1],true),(14757395258967641292,3,[3,2,0],true)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(0,[]),(1,[]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[0]],[1,2,3,7,9,10],[0,4,5,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,128,512,1024]
def s11_QM : List Nat := [1,16,32,64,256,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,3,2,4,5,1]]
def s11_d_3 : List (List Nat) := [[w0,w1,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w12,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 5 [0x3124]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 1 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 1) (nx := s11_x_4) (decHints s11_P 21 [0xe203101102020504,0x2e131e11]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 10009965861741955818
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s12_B s10_B s10_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,9,11,15],[0,2,4,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,2048,32768]
def s12_QM : List Nat := [1,4,16,256,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
def s12_d_3 : List (List Nat) := [[w16,w0,w1,w5],[w0,w1,w2,w17],[w18,w0,w1,w2],[w0,w1,w19,w5],[w0,w1,w20,w2],[w21,w0,w1,w2],[w0,w22,w2,w5],[w0,w23,w2,w5],[w0,w1,w24,w5],[w0,w25,w2,w5],[w26,w0,w2,w5],[w27,w0,w1,w5],[w28,w0,w1,w5],[w0,w1,w29,w5],[w30,w31,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 15 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w12,w0,w1,w2,w5],[w0,w1,w32,w2,w5],[w33,w0,w1,w2,w5],[w34,w0,w1,w2,w5],[w15,w0,w1,w2,w5],[w0,w1,w2,w5,w35],[w14,w0,w1,w2,w5],[w9,w0,w1,w2,w5],[w0,w11,w1,w2,w5],[w0,w1,w2,w5,w36],[w30,w0,w1,w2,w5],[w31,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 15) (nx := s12_x_3) (decHints s12_P 22 [0xba908765043210,0x4b4b03b2b01b]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 12 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 12) (nx := s12_x_4) (decHints s12_P 18 [0xa93e087651e04321,0x3e01b0b]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 774630955838081728
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[0,2]],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [64,128,512,2048]
def s13_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 3237011625050123500
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s14_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x5e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 786453085251308266
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,64,128,512,2048]
def s15_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 464590572476337834
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,7,[3,2,0,4],false) := mkSlice (w := 2) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (6148914691236517205,5,[1,4,2,3],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (1085102592571150095,5,[3,0,1,4],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,4,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (4919131752989213764,4,[4,3,2],false) := mkSlice (w := 2) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (57421771435671756,4,[2,0,4],false) := mkSlice (w := 2) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (14757170082422194176,4,[2,3,0],false) := mkSlice (w := 18) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (67555025218437360,4,[0,4,1],false) := mkSlice (w := 4) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (1085086035472220160,4,[3,0,1],false) := mkSlice (w := 16) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SliceProp true s16_R s16_T (11574427654092267680,3,[4,3,1],true) := mkSlice (w := 5) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_19 : SliceProp true s16_R s16_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_20 : SliceProp true s16_R s16_T (868082074056920076,3,[3,0,4],false) := mkSlice (w := 2) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_21 : SliceProp true s16_R s16_T (14699973487531969536,3,[4,2,0],true) := mkSlice (w := 10) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_22 : SliceProp true s16_R s16_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_23 : SliceProp true s16_R s16_T (71776119077928960,3,[2,0,1],false) := mkSlice (w := 16) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,7,[3,2,0,4],false),(18446462603027742720,7,[0,1,2,3],false),(17361641481138401520,6,[0,1,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(281470681808895,6,[0,1,3,2],false),(6148914691236517205,5,[1,4,2,3],false),(1085102592571150095,5,[3,0,1,4],false),(3689348814741910323,4,[0,4,2,3],false),(4919131752989213764,4,[4,3,2],false),(6148820867675914240,4,[1,2,3],false),(13889313184910721216,4,[0,3,4],false),(57421771435671756,4,[2,0,4],false),(14757170082422194176,4,[2,3,0],false),(1080880403494997760,4,[0,1,4],false),(67555025218437360,4,[0,4,1],false),(1085086035472220160,4,[3,0,1],false),(280375465148160,4,[0,1,2],false),(18374686483949813760,4,[0,1,2],false),(11574427654092267680,3,[4,3,1],true),(12249977906276641280,3,[4,2,1],true),(868082074056920076,3,[3,0,4],false),(14699973487531969536,3,[4,2,0],true),(3689292520605548544,3,[0,2,3],false),(71776119077928960,3,[2,0,1],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_23
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(5,[]),(2,[]),(3,[]),(4,[]),(1,[(0,0,1)]),(9,[]),(8,[]),(1,[(3,0,1)]),(6,[]),(13,[]),(0,[(1,2,1)]),(14,[]),(1,[(1,0,2)]),(0,[(3,2,1)]),(1,[(3,0,2)]),(15,[]),(0,[(1,2,0)]),(16,[]),(1,[(1,0,3)]),(0,[(3,2,0)]),(11,[]),(1,[(3,0,3)]),(0,[(3,2,3)]),(10,[]),(1,[(2,1,2)]),(1,[(0,1,3)]),(1,[(2,1,3)]),(1,[(1,2,3)]),(0,[(2,1,0)]),(1,[(3,2,3)]),(0,[(0,1,3)]),(0,[(3,0,3)]),(2,[(0,0,1)]),(18,[]),(19,[]),(14,[(0,0,2)]),(3,[(0,0,1)]),(1,[(0,0,1),(2,1,2)]),(9,[(2,0,1)]),(7,[]),(1,[(0,0,1),(0,1,3)]),(9,[(0,0,2)]),(22,[]),(4,[(0,0,1)]),(17,[]),(12,[]),(4,[(3,0,1)]),(4,[(0,0,3)]),(1,[(1,0,2),(1,0,3)]),(4,[(1,0,3)]),(2,[(0,0,3)]),(14,[(0,2,1)]),(1,[(1,0,2),(0,4,3)]),(4,[(2,0,3)]),(20,[]),(4,[(3,0,3)]),(0,[(3,2,1),(0,1,0)]),(4,[(0,1,3)]),(4,[(2,1,3)]),(21,[]),(0,[(1,2,0),(0,1,4)]),(1,[(3,0,3),(0,2,3)]),(1,[(2,1,2),(1,4,0)]),(1,[(2,1,2),(3,4,3)]),(1,[(0,1,3),(1,0,4)]),(1,[(0,1,3),(0,2,3)]),(0,[(0,1,0),(0,1,3)]),(0,[(2,1,0),(1,4,2)]),(1,[(3,2,3),(1,4,0)]),(0,[(0,1,3),(1,2,4)]),(0,[(3,0,3),(1,4,2)]),(0,[(3,0,3),(3,4,1)]),(3,[(0,0,1),(1,4,2)]),(11,[(3,1,0)]),(2,[(0,0,1),(1,4,2)]),(4,[(0,0,1),(1,4,3)]),(0,[(1,2,1),(3,0,3)]),(23,[]),(4,[(0,0,1),(3,4,2)]),(0,[(3,2,0),(0,1,3)]),(13,[(0,0,2)]),(1,[(1,0,2),(1,0,3),(0,1,5)]),(1,[(1,0,2),(1,0,3),(0,2,3)]),(12,[(1,2,0)]),(4,[(2,0,3),(3,4,1)]),(4,[(3,0,3),(3,4,1)]),(15,[(0,2,0)]),(11,[(0,0,2)]),(10,[(3,0,1),(3,3,2)]),(1,[(3,0,3),(1,4,2)]),(4,[(0,1,3),(3,4,2)]),(1,[(0,1,3),(1,4,2)]),(1,[(3,2,3),(1,0,2)]),(4,[(0,0,1),(3,4,3)]),(0,[(1,2,1),(1,2,0),(0,4,3)]),(1,[(1,0,2),(1,0,3),(0,1,5),(0,2,3)]),(1,[(0,1,3),(0,2,3),(1,4,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,7,9,10,11,15,17,20,21,22,25,26],[0,2,4,6,8,12,13,14,16,18,19,23,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,128,512,1024,2048,32768,131072,1048576,2097152,4194304,33554432,67108864]
def s16_QM : List Nat := [1,4,16,64,256,4096,8192,16384,65536,262144,524288,8388608,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 99 99 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[8,13,11,7,22,19,35,25,3,2,17,44,4,5,0,1],[37,36,38,15,34,18,46,61,45,75,47,9,10,99,100,56],[48,74,23,76,52,101,21,136,153,87,30,32,102,104,105,108],[120,121,122,123,125,51,24,118,158,14,106,111,113,116,124,145],[178,33,250,27,103,109,119,126,135,142,165,169,188,201,210,12],[107,110,112,114,115,117,137,144,164,172,174,175,176,179,182,53],[191,192,57,212,131,132,133,134,139,143,146,154,155,157,159,162],[167,171,173,177,180,181,184,185,186,189,190,193,197,198,200,204],[207,214,218,219,31,127,128,129,138,140,147,148,149,150,151,161],[163,168,170,183,71,194,195,196,199,202,203,205,59,206,209,60],[215,216,217,226,228,229,230,231,235,247,141,152,156,160,166,187],[55,208,213,42,221,223,225,227,232,236,237,238,239,242,243,244],[245,246,20,251,252,253,256,258,260,263,265,266,268,270,275,282],[283,290,294,297,298,300,301,302,26,381,6,16,95,82,62,80],[130,79,88,63,211,67,220,43,224,233,234,240,49,248,249,254],[255,257,28,259,261,262,264,267,269,271,274,276,277,278,279,280],[281,288,289,291,292,295,296,303,304,305,307]]
def s16_d_3 : List (List Nat) := [[w0,w37,w38,w39],[w40,w13,w41,w17],[w16,w42,w38,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 3 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w0,w37,w44,w13,w43],[w0,w37,w2,w38,w43],[w0,w1,w38,w39,w5],[w0,w1,w45,w39,w17],[w0,w37,w38,w13,w43],[w0,w37,w39,w13,w17],[w0,w1,w38,w39,w17],[w1,w39,w13,w41,w17],[w40,w0,w39,w13,w17],[w16,w1,w39,w41,w5],[w40,w12,w13,w41,w5],[w40,w16,w0,w39,w5],[w16,w12,w42,w46,w43],[w47,w16,w12,w42,w43],[w16,w0,w11,w38,w43],[w16,w48,w49,w0,w5],[w16,w18,w48,w49,w0],[w50,w16,w12,w42,w43],[w51,w16,w12,w42,w43],[w0,w1,w38,w52,w5],[w12,w42,w2,w38,w43],[w12,w42,w46,w53,w43],[w54,w12,w2,w5,w43],[w12,w11,w46,w41,w43],[w12,w0,w46,w55,w43],[w1,w38,w41,w5,w43],[w49,w0,w56,w57,w43],[w0,w58,w1,w24,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 3) (nx := s16_x_3) (decHints s16_P 17 [0xac5bac0e3c0e2c65,0x6626ac5bac0]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 28 = s16_d_4.length := rfl
def s16_d_5_0 : List (List Nat) := [[w16,w0,w1,w39,w5],[w0,w1,w46,w13,w17,w43],[w0,w1,w44,w13,w5,w43],[w0,w37,w2,w13,w17,w43],[w0,w1,w44,w13,w17,w43],[w0,w1,w2,w38,w17,w43],[w0,w1,w38,w13,w5,w43],[w12,w1,w13,w59,w5,w43],[w12,w0,w1,w46,w39,w5],[w0,w37,w13,w5,w43],[w0,w1,w45,w13,w17,w43],[w0,w1,w39,w13,w5,w17],[w0,w37,w13,w17,w43],[w0,w1,w38,w13,w17,w43],[w0,w1,w39,w13,w17],[w12,w42,w13,w5,w43],[w16,w0,w1,w45,w5,w43],[w12,w0,w1,w45,w39,w5],[w0,w1,w39,w60,w13,w5],[w12,w1,w39,w13,w41,w5],[w40,w12,w0,w39,w13,w5],[w16,w18,w49,w0,w2,w43],[w18,w49,w0,w2,w43],[w16,w48,w0,w1,w2,w5],[w16,w18,w0,w1,w61,w43],[w47,w16,w18,w0,w1,w43],[w18,w62,w0,w1,w2,w43],[w16,w18,w0,w1,w63,w43],[w16,w18,w64,w0,w1,w43],[w16,w18,w48,w0,w1,w2],[w16,w12,w0,w65,w5,w43],[w12,w0,w2,w66,w5,w43],[w16,w12,w42,w2,w5,w43],[w16,w12,w0,w11,w46,w43],[w47,w16,w12,w0,w11,w43],[w16,w0,w1,w38,w5,w43],[w16,w12,w1,w59,w5,w43],[w16,w62,w0,w1,w5,w43],[w16,w67,w0,w1,w5,w43],[w16,w18,w49,w0,w5,w43],[w16,w18,w49,w0,w43],[w16,w68,w12,w0,w5,w43],[w16,w12,w69,w0,w1,w5],[w50,w16,w12,w0,w11,w43],[w16,w18,w0,w1,w70,w43],[w51,w16,w18,w0,w1,w43],[w51,w16,w12,w0,w11,w43],[w16,w48,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 28) (nx := s16_x_4) (decHints s16_P 150 [0xaf731af3311339b6,0x523c6c2c505675b1,0x1ac12ac003c52c0b,0x1d65b1d2e6005b15,0xb2d6c90f001ac8c,0x51f060df3fd3d90f,0x60608c3d335b2d,0x335b11d1ac0201e6,0xf51f61f6a0ffd4d,0xb2e05b5b005b0b0a,0xf271f00f66b405b5,0xf02071f25b000f10,0xa5b31af1e0eb2010,0xfeb21291f0b0081f,0xa1f25b0b020f2010,0x3381f5b]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w16,w18,w62,w0,w1,w43],[w16,w18,w48,w0,w1],[w16,w12,w0,w66,w5,w43],[w16,w12,w42,w5,w43],[w16,w0,w1,w52,w5],[w16,w0,w58,w1,w5],[w18,w0,w37,w2,w43],[w18,w0,w1,w44,w2,w43],[w12,w0,w2,w65,w17,w43],[w12,w0,w2,w71,w5,w43],[w12,w0,w11,w44,w2,w43],[w12,w0,w37,w46,w2,w43],[w12,w1,w2,w59,w17,w43],[w12,w0,w2,w71,w17,w43],[w12,w0,w37,w44,w2,w43],[w18,w12,w42,w2,w43],[w72,w18,w12,w48,w0,w2],[w73,w18,w49,w0,w2,w43],[w12,w1,w46,w4,w35,w43],[w0,w1,w38,w4,w5,w43],[w12,w0,w1,w46,w52,w5],[w12,w0,w74,w2,w5,w43],[w73,w12,w0,w11,w46,w43],[w73,w0,w1,w38,w5,w43],[w0,w1,w2,w38,w35,w43],[w75,w12,w0,w2,w5,w43],[w12,w76,w42,w2,w5,w43],[w12,w42,w46,w2,w43],[w47,w12,w42,w2,w43],[w12,w42,w53,w2,w5,w43],[w12,w0,w11,w2,w38,w43],[w12,w0,w11,w46,w53,w43],[w12,w11,w2,w41,w5,w43],[w12,w0,w2,w55,w5,w43],[w0,w1,w53,w38,w5,w43],[w77,w0,w1,w38,w5,w43],[w0,w1,w46,w60,w5,w43],[w12,w1,w46,w41,w5,w43],[w78,w0,w1,w60,w5,w43],[w78,w12,w1,w41,w5,w43],[w0,w1,w2,w79,w5,w43],[w0,w37,w1,w46,w4,w43],[w0,w37,w46,w4,w43],[w0,w37,w2,w80,w43],[w0,w37,w2,w56,w43],[w73,w49,w0,w56,w43],[w73,w0,w1,w56,w57,w43],[w81,w49,w0,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 28) (nx := s16_x_4) (decHints s16_P 170 [0x1f20f06023391f5b,0x63a11a60b0e0eb0a,0x2201000e422002af,0x3c212042623c03af,0x445b40403af22c2,0xdcd01054af0b0e04,0x443c0062725b151c,0x5d64664400f64b0f,0xd0e671f61e46b5b6,0x5d520b0f10f3c5d6,0xe330f8d67d628d7d,0x500102217d230f10,0x662cb600160df622,0x221e02200265655,0x9d820df229d020]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w49,w0,w58,w1,w2,w5],[w49,w82,w0,w2,w5],[w68,w83,w0,w2,w5,w43],[w49,w0,w58,w2,w5],[w78,w0,w1,w84,w5,w43],[w0,w85,w74,w2,w5,w43],[w0,w37,w2,w65,w43],[w0,w37,w46,w86,w43],[w9,w0,w1,w24,w57,w43],[w9,w0,w58,w1,w24],[w87,w0,w58,w1,w2],[w0,w1,w2,w88,w5,w43],[w0,w1,w89,w46,w2,w43],[w90,w91,w0,w2,w5,w43],[w92,w0,w2,w65,w5,w43],[w92,w0,w11,w46,w2,w43],[w0,w1,w2,w93,w5,w43],[w0,w1,w42,w46,w53,w43],[w54,w0,w1,w2,w5,w43],[w94,w0,w11,w46,w2,w43],[w0,w11,w1,w46,w41,w43],[w0,w1,w46,w55,w43],[w95,w0,w1,w2,w5,w43],[w0,w1,w2,w96,w5,w43],[w94,w1,w2,w59,w5,w43],[w68,w90,w0,w2,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 28) (nx := s16_x_4) (decHints s16_P 70 [0x263212af6a4c5b63,0xf5655660e2662200,0x201c0feb13131c0,0xd1567d6546d6265d,0xb5511260df566cb8,0x20b441e2115c]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := (s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 122 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w97,w12,w0,w2,w5,w43],[w34,w12,w0,w46,w2,w5,w43],[w98,w0,w1,w2,w43],[w16,w0,w1,w13,w5,w43],[w0,w1,w2,w13,w5,w17,w43],[w0,w1,w2,w13,w17,w43],[w12,w0,w1,w46,w13,w5,w43],[w47,w12,w0,w1,w13,w5,w43],[w12,w0,w1,w2,w39,w5],[w0,w1,w13,w5,w17,w43],[w0,w1,w13,w17,w43],[w18,w0,w1,w13,w43],[w12,w0,w11,w13,w5,w43],[w12,w0,w1,w45,w13,w5,w43],[w99,w12,w0,w1,w13,w5,w43],[w12,w0,w1,w39,w13,w5],[w0,w1,w13,w5,w35,w43],[w100,w0,w1,w13,w5,w43],[w16,w12,w49,w0,w2,w5,w43],[w12,w49,w0,w2,w5,w43],[w16,w18,w0,w1,w2,w5,w43],[w16,w18,w0,w1,w2,w43],[w6,w16,w12,w0,w5,w43],[w16,w12,w0,w11,w2,w5,w43],[w16,w12,w0,w1,w46,w5,w43],[w16,w12,w0,w1,w5,w61,w43],[w47,w16,w12,w0,w1,w5,w43],[w78,w16,w12,w0,w1,w5,w43],[w16,w12,w49,w0,w5,w43],[w50,w16,w12,w0,w1,w5,w43],[w16,w12,w0,w1,w5,w70,w43],[w51,w16,w12,w0,w1,w5,w43],[w16,w12,w101,w0,w1,w5,w43],[w16,w0,w1,w17,w43],[w16,w18,w0,w1,w5,w43],[w16,w18,w0,w1,w43],[w16,w12,w0,w11,w5,w43],[w49,w0,w2,w5,w43],[w16,w0,w1,w4,w5,w43],[w16,w49,w0,w5,w43],[w9,w16,w0,w1,w5,w43],[w16,w0,w1,w102,w5,w43],[w103,w0,w1,w5,w43],[w18,w0,w1,w2,w17,w43],[w6,w12,w0,w2,w5,w17,w43],[w12,w0,w11,w2,w17,w43],[w12,w0,w37,w2,w5,w43],[w12,w0,w1,w46,w2,w17,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 122) (nx := s16_x_5) (decHints s16_P 804 [0x3e0440047ab04204,0xfe05e16e06460164,0x1009b09b5e01e102,0x5b07ae01e316c6c,0x3c602e32c37722eb,0x422416c1ac8c6c8c,0xf0e01dde0351214,0xc4222d1e38c6c8c9,0xd13c2103d02e3538,0x6c1051f5b0b00f,0xe13370e35b16c20b,0x33553153db32c730,0x5bdb0e73db337311,0xc3e05b6e0751f337,0xd8c6c6ca0f1e04d6,0xe05e300361f16c13,0x6c6c71f5e000f03f,0x7e15e05e310f38c,0xe04d0b0e03e102fe,0x1f0b00b0e05b05b0,0x3d00b0e5b0077008,0xb0b00fd1a0f91f10,0x16c20b006c1020f5,0xd40df3a1f370e35b,0x113310f61f312c73,0x75b77b0f73cd3373,0x60e01010e0720f33,0x3301e3005e12e04d,0x330e131e10b000b0,0xb0071130e13e40df,0x9b71e070e05d209,0xa06d5b002200220,0x15b1271444e00b0b,0xdeb07d3277217b7b,0xd5e017b9d1eb30f8,0xebc0feb1e3006d05,0x1e305b6e0b4f3a4f,0x4f0b0e00b0020200,0xb27b445af0b3e07c,0x1b2fa2f0b9b92f5,0xb00d0feb220c2f0,0xe00bcc0208d21a2f,0x2f30f210b002b1f0,0xb09beb2100b0720b,0xd4f00221e00b0e09,0xf0b0e00b0b0a0d2f,0xf6f30b00d0fc2fe4,0x20e2f26ce0feb21,0x1f26c0b0b1f00bcc,0xe00beb27020140fc,0xcc2e25e02ae06e27,0xebc1fe2febd4f072,0x35e0f2f3eb2e37e0,0xf6e0ebc1ff4feb1e,0xe005f2e35e01e3d2,0x40fe0f0b15f05b9,0xb00b0e020e0220e,0xea4e21e0762e025f,0x9e2a0a0202020201,0x220e0110021e0200,0x2e335f371e22e030,0x200b8b05e20221e0,0x6e2a0a020201ea1e,0xe2007f3eb2e34e0,0xb00b30303e21e020,0xe05e15e0232e2300,0x8c23e041e01e102f,0x5b6e05342e30024,0xe317b103f1e0dc7b,0xe05b17f713f0b21,0xb8c00ab0b042e022,0xd60040e07b23f000,0xb0dc400220022004,0xd1e07700ab0b0500,0x33f123c202d07bd,0xdd0b0]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w78,w12,w0,w1,w2,w17,w43],[w12,w0,w1,w44,w2,w5,w43],[w6,w12,w0,w2,w17,w43],[w12,w0,w37,w2,w17,w43],[w12,w0,w1,w44,w2,w17,w43],[w104,w12,w0,w1,w2,w17,w43],[w0,w1,w2,w4,w17,w43],[w64,w12,w0,w1,w2,w5,w43],[w12,w48,w0,w1,w2,w5],[w18,w12,w0,w11,w2,w43],[w18,w12,w0,w1,w2,w61,w43],[w47,w18,w12,w0,w1,w2,w43],[w97,w18,w12,w0,w2,w43],[w18,w12,w0,w1,w2,w63,w43],[w18,w64,w12,w0,w1,w2,w43],[w18,w12,w48,w0,w1,w2],[w6,w18,w12,w0,w2,w43],[w18,w0,w1,w2,w35,w43],[w100,w18,w0,w1,w2,w43],[w18,w0,w1,w2,w105],[w18,w48,w0,w1,w2,w43],[w18,w48,w0,w1,w2],[w73,w18,w0,w1,w2,w43],[w18,w0,w1,w53,w2,w43],[w12,w1,w2,w4,w5,w35,w43],[w12,w0,w1,w46,w4,w5,w43],[w12,w0,w1,w2,w52,w5],[w73,w12,w49,w0,w2,w5,w43],[w73,w12,w0,w11,w2,w5,w43],[w73,w12,w0,w1,w46,w5,w43],[w78,w73,w12,w0,w1,w5,w43],[w12,w0,w1,w46,w2,w35,w43],[w12,w0,w1,w106,w2,w5,w43],[w12,w27,w0,w1,w2,w5,w43],[w12,w0,w58,w1,w2,w5],[w47,w9,w12,w0,w1,w2,w43],[w12,w0,w7,w2,w5,w43],[w12,w0,w2,w65,w5,w43],[w100,w6,w12,w0,w2,w5,w43],[w12,w0,w11,w42,w2,w5,w43],[w12,w0,w42,w2,w5,w43],[w12,w11,w42,w2,w5,w43],[w12,w42,w2,w5,w43],[w107,w12,w11,w2,w5,w43],[w12,w0,w11,w46,w2,w43],[w47,w12,w0,w11,w2,w43],[w12,w0,w11,w53,w2,w5,w43],[w12,w0,w1,w2,w38,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 122) (nx := s16_x_5) (decHints s16_P 775 [0xc1040128c00b0420,0x2023f600403f22a,0x2e027f0b2e00b002,0xf1d000b1e00b5b02,0x500b0dc7b0220000,0x45f000b8c00ab0b0,0x3f03f290f202d07b,0xc00b042045f0b003,0xe024e032020e0128,0x2102e3536b3e20,0xe353db35b122106,0x5431f2f7d30e1334,0x5b43340e3db41133,0xc40e0445b42e00e4,0x45b0043f400b2e0d,0x7b1000b9d0108d12,0xdc040030f1620b00,0x445b401e45b43f04,0x9d010c0f18c0b2e0,0xf10b007b105b200b,0xaf36af34433534a4,0x5fb4f30e13340e34,0xb445b4334355f40,0xb0b05b2e00b006d0,0x10e01000b05b2e05,0xdc7b010010011001,0x4033012e31e12e0,0xbe1343311334e140,0x13e31e11e31e12e3,0x4033011331132e13,0x3e143341e33e1400,0x11e434af6af39e13,0xd1f3e0ae143431e,0x11e0101e11e3006d,0xdf00b00b0e30305e,0xf0e012132e133150,0xf0f012eb137f4f0,0x730e13370e353f5b,0x1133553153db335f,0xf75bdb0e73db3373,0x65f70d1f22607753,0x12175f0701f6624,0x21163f12701201f0,0x2212010dd0f0f044,0x3660122120106041,0xaf30e13343537c0e,0x33431133543107f2,0x216cb0214464db4,0xe40e060772e0770e,0x646413f46bc4f9b1,0x4627e1f0e47004,0x60606042e0441e04,0xb0660077606040,0x5b4640040e0b0e4,0xf600e45b40b40b40,0x40ab6b025f92f081,0x641e60b00b043f,0x2f6b6f1f460b673f,0x6b40b460b612f40,0x5b40045b3e0ab40e,0x5b0e483f40e2dd44,0xf5b1e4f1f4655a2f,0xf7b0e4740404001,0xe27b1e4777b5b5b5,0xb02f5b655b2f5b60,0x93f022f12f527765,0x442d1c2f3d50f4,0x83f6]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w0,w1,w2,w38,w5,w43],[w12,w0,w1,w2,w59,w5,w43],[w12,w1,w2,w59,w5,w43],[w108,w12,w0,w2,w5,w43],[w12,w0,w1,w46,w53,w5,w43],[w77,w12,w0,w1,w46,w5,w43],[w62,w12,w0,w1,w2,w5,w43],[w62,w0,w1,w2,w5,w43],[w109,w12,w0,w1,w2,w5,w43],[w12,w0,w110,w2,w5,w43],[w12,w67,w0,w1,w2,w5,w43],[w12,w0,w111,w1,w2,w5,w43],[w12,w0,w112,w2,w5,w43],[w12,w113,w0,w1,w2,w5,w43],[w12,w0,w114,w1,w2,w5,w43],[w78,w12,w0,w1,w53,w5,w43],[w0,w1,w2,w60,w5,w43],[w12,w1,w2,w41,w5,w43],[w115,w12,w0,w2,w5,w43],[w116,w12,w0,w1,w2,w5,w43],[w117,w0,w1,w2,w5,w43],[w12,w0,w118,w2,w5,w43],[w12,w0,w1,w119,w2,w5,w43],[w34,w49,w0,w2,w5,w43],[w34,w0,w3,w2,w5,w43],[w34,w0,w1,w2,w120,w5],[w34,w26,w0,w2,w5,w43],[w34,w0,w121,w1,w2,w5],[w34,w0,w37,w2,w5,w43],[w34,w0,w1,w2,w52,w5],[w34,w0,w58,w1,w2,w5],[w122,w0,w1,w2,w5,w43],[w34,w1,w2,w59,w5,w43],[w34,w0,w1,w46,w53,w5,w43],[w77,w34,w0,w1,w46,w5,w43],[w123,w0,w1,w2,w5,w43],[w78,w34,w0,w1,w53,w5,w43],[w124,w0,w1,w2,w5,w43],[w34,w1,w2,w41,w5,w43],[w116,w34,w0,w1,w2,w5,w43],[w125,w0,w1,w2,w5,w43],[w34,w0,w1,w119,w2,w5,w43],[w126,w0,w1,w2,w102,w5,w43],[w81,w0,w1,w5,w43],[w0,w1,w2,w127,w5,w43],[w128,w0,w58,w1,w2,w5],[w0,w1,w129,w2,w5,w43],[w128,w0,w11,w85,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 122) (nx := s16_x_5) (decHints s16_P 760 [0x4463f101075f37f,0x8c06c203d021e404,0x40e02d132fa3f0e4,0x4660641242153351,0x1433f14422d0ffd2,0x1614144064064aa1,0x120b0b21e4004644,0x12285f1a3faa140b,0x2132f1a350fb3fa5,0x9d7bcc70e0615b1,0xd017100cc7007011,0xb0e75335027b2009,0xe17441221060e77,0xe7550b220b0b1176,0x17bb1f1277004760,0x1221cb5b3db0060,0xb0b260e20b443db6,0x60b0b6550b220b20,0x2140e00b422711e0,0xa5122c3f1200b412,0xdb0600b332020d3f,0x33c3f85f03203023,0x3263103011db1221,0x662e30e234c3223,0xfb3f3db95f22f066,0xb660b2620b23dbd3,0x20b20b0b27744000,0x2210b00210550b0e,0x3021126000b02201,0xb33103011db00322,0xe0b60e20b440e3d,0xe07760b0b6550b22,0x70b0a512212047f0,0x60070e021e020e0,0x10e016e060060602,0x711776771e070010,0xe00e761551560b5,0x4641e041e0111e01,0x1441611646560b54,0x6020020e04000e46,0xe06006050e020040,0x565c571173377661,0x4476b5c673731551,0x31441611633565c5,0x510012002460e434,0x1101001224646533,0x72136b5a2140066a,0x6533502200110767,0x2120020b1e65a0e7,0xe23366116006112,0x5c60065665220200,0xb0e610020e66b95f,0x1160061022021120,0xb006015a060266,0x2102fe01e312215e,0x111e34e03e1be021,0xbe035e1363435363,0x250b1153351e01e1]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w130,w128,w0,w1,w2,w5,w43],[w0,w3,w1,w2,w5,w35,w43],[w0,w37,w1,w2,w4,w5,w43],[w0,w37,w2,w4,w5,w43],[w0,w1,w46,w4,w35,w43],[w0,w1,w106,w4,w5,w43],[w0,w1,w2,w80,w35,w43],[w0,w1,w2,w59,w5,w43],[w0,w1,w24,w4,w5,w43],[w0,w1,w2,w131,w5,w43],[w91,w0,w1,w46,w4,w5,w43],[w91,w0,w1,w2,w80,w5,w43],[w132,w0,w3,w1,w2,w5,w43],[w100,w0,w3,w1,w2,w5,w43],[w0,w1,w133,w4,w5,w43],[w30,w0,w1,w46,w4,w43],[w134,w0,w1,w4,w5,w43],[w0,w85,w1,w46,w4,w5,w43],[w0,w1,w46,w52,w5],[w0,w118,w1,w2,w4,w5,w43],[w0,w1,w119,w4,w5,w43],[w0,w1,w2,w135,w5,w43],[w0,w136,w85,w2,w5,w43],[w100,w0,w136,w1,w2,w5,w43],[w73,w0,w1,w56,w5,w43],[w0,w1,w2,w56,w35,w43],[w100,w0,w1,w2,w56,w43],[w73,w0,w1,w56,w43],[w0,w85,w1,w2,w56,w43],[w137,w0,w1,w2,w56,w43],[w73,w81,w0,w1,w5,w43],[w8,w73,w49,w0,w5,w43],[w8,w0,w37,w2,w5,w43],[w138,w0,w1,w2,w5,w43],[w8,w0,w118,w1,w2,w5,w43],[w9,w49,w0,w1,w2,w5,w43],[w132,w49,w0,w1,w2,w5,w43],[w49,w0,w11,w2,w5,w43],[w49,w0,w85,w2,w5,w43],[w49,w0,w1,w2,w102,w5,w43],[w49,w0,w7,w2,w5,w43],[w139,w49,w0,w2,w5,w43],[w68,w49,w0,w2,w5,w43],[w83,w49,w0,w2,w5,w43],[w140,w49,w0,w2,w5,w43],[w49,w15,w0,w2,w5,w43],[w9,w49,w0,w2,w5,w43],[w49,w91,w0,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 122) (nx := s16_x_5) (decHints s16_P 876 [0xb042241200b40640,0x600b0e0cb1142100,0xe20200b52411f00,0x2cb460b26350df6,0xe2f3f2622e3f220e,0x6f0f5bb0b665562,0xf00450df60e12101,0x121120e122e3f211,0x53e1200120011551,0x22f3f24001100115,0x10404a63e14422e1,0x12e053351001010,0x11534e16e0310e01,0x2a1e33e103fe0133,0x5035325312102051,0x351210b00b2723,0x2611553e12170012,0x1550e100120e1211,0x7550e72211721e01,0x7753f542f1550df5,0xe54e15111e51e16b,0x10b21e157e151e11,0xa6b12000b540bcb1,0x2011553e12aad00,0xdfad00b00b6b6b2,0x4034e0ae1010163,0x650df3370011030e,0x122001650df0b002,0x12e02121be01221,0x2e052f21e031010e,0x202302323003e1,0x13343321e121e14,0x2321204f162f3e01,0x2035e0313102fe03,0x7030e04001441211,0x131e140040230433,0x1001130e1340e31e,0x32321221a5f023e0,0xe08ba5f20111e010,0xe0a0e2020062f23,0x2f2002200200b0ab,0x220e0620e0500b05,0x1201e10b000b0220,0x357f33211001000e,0x671cb1420b0cb012,0xe0120b5fa270b00,0xaec03500b0063531,0x60550b1e204e200,0xaa0b001e29b20b26,0xa44a023a232a220b,0xb70b2eca60600b33,0xc0ea005b220b2a79,0xb00b5b10bbb12e,0x27001e78b1e0700b,0x760226a6ec6226b,0xaa0b20b1e29b20b0,0x1e20e0b1e20b440b,0xa5b5b20b20220660,0xb25b44c5fec5b0e,0xaa225b24c14f0e2,0x20b22a79b70b0076,0xea14f0ba0ba0b5b2,0x660aaec0eaeca0b0,0xba0b0b225b20720,0x6b0aec0ea0b4c0ba,0x6b0a0202023e00b,0x9b260e20b64c7002,0x24fec66aa66001e2,0xb8b00e20205b220,0xb0202070e0eca0e0,0x6b0ea00a0605]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w132,w49,w0,w2,w5,w43],[w49,w0,w2,w102,w5,w43],[w141,w0,w2,w5,w43],[w91,w0,w142,w1,w2,w5,w43],[w73,w26,w0,w1,w2,w5,w43],[w73,w0,w58,w1,w2,w5],[w73,w9,w0,w1,w46,w43],[w78,w73,w91,w0,w1,w5,w43],[w0,w1,w74,w2,w5,w43],[w73,w0,w11,w85,w2,w5,w43],[w73,w0,w11,w1,w46,w43],[w78,w73,w0,w85,w1,w5,w43],[w130,w73,w0,w1,w2,w5,w43],[w143,w0,w1,w53,w2,w5,w43],[w87,w0,w1,w2,w43],[w0,w1,w2,w144,w5,w43],[w115,w15,w0,w1,w2,w5,w43],[w0,w1,w2,w65,w35,w43],[w0,w1,w2,w145,w5,w43],[w6,w0,w37,w2,w5,w43],[w0,w37,w1,w46,w2,w43],[w0,w37,w42,w2,w5,w43],[w97,w0,w37,w2,w5,w43],[w0,w37,w2,w86,w5,w43],[w146,w0,w37,w2,w5,w43],[w0,w37,w46,w2,w43],[w147,w0,w1,w2,w5,w43],[w9,w0,w1,w24,w2,w43],[w148,w0,w1,w2,w5,w43],[w6,w0,w1,w24,w5,w43],[w9,w0,w1,w24,w43],[w148,w0,w1,w24,w5,w43],[w9,w87,w0,w1,w2,w43],[w14,w9,w0,w58,w1,w2],[w149,w0,w1,w2,w5,w43],[w132,w26,w0,w1,w2,w5,w43],[w47,w26,w0,w1,w2,w43],[w26,w0,w1,w53,w2,w5,w43],[w0,w58,w150,w1,w2,w5],[w9,w91,w0,w1,w46,w2,w43],[w9,w0,w1,w46,w53,w43],[w0,w1,w2,w151,w5,w43],[w115,w9,w0,w1,w2,w5,w43],[w152,w0,w1,w46,w2,w5,w43],[w78,w152,w0,w1,w2,w5,w43],[w153,w0,w1,w2,w5,w43],[w154,w91,w0,w1,w2,w5,w43],[w0,w155,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 122) (nx := s16_x_5) (decHints s16_P 829 [0xb2262772660b64c7,0xb25ba060aeca0e05,0x2a1e260605b0b4c0,0x5e11e45e11e42a2e,0xb531210209e16a6a,0x11eb00210b072426,0xfb5f60e4665672f5,0xb1e131e151611324,0x5201010222e1211e,0x10101101010eb121,0x21010cb65f5d5f00,0x110cb34f11022020,0x434f1e1533501100,0xe12117af20b55fb,0xe1eb01f16521122,0x2eb7af0110010102,0xb0210b42120b4251,0x1e321125e00b000,0x33112020121202fe,0x4e101013500b00b,0x100460b700b6b010,0x6622e12221f24001,0x10102020220e1010,0x4e20660533510010,0x560b521f262e200,0x644dd112200e2620,0x211cb020200e211f,0x24bb451e20202202,0x6b002e40ab0b050e,0x6650b65002426620,0xb0b440e024620064,0x1e6400b40405544b,0x2625b1e262260602,0x5601e2ab2622e5f2,0x262204605bb0b665,0x266560b521f2602e,0x3e2446dd220b0e26,0x2ab225bb650e2e3f,0x5bbbb50e2e5f2202,0x12000e2044059e2,0x5e1012266533510,0x2215e021e01212be,0xa0020e020053351,0x24e05132e10e011e,0x4f3133121f5f12e0,0xe021e0323202fe04,0xe021e0533512210,0x1333e12e0100a002,0x6f13111e01006f31,0x313144f131134110,0xe053351e1ce01141,0x110e0135034323,0xb42116443e1220e1,0x3950df0b03512120,0x1141116f516f5636,0x210bb44e151a50df,0x3e120e1950df1215,0x203e18af58af526,0x500b00bb50df5112,0xc5e101107e1b50df,0xb0125a0b71210b4,0x55320015530b0210,0x511512215e021e0,0x2530120a0020e020,0x1151221be0c50df1,0x5]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w91,w0,w1,w2,w65,w5,w43],[w0,w1,w89,w2,w5,w43],[w91,w0,w11,w1,w46,w2,w43],[w0,w1,w2,w156,w5,w43],[w91,w0,w1,w2,w59,w5,w43],[w108,w91,w0,w1,w2,w5,w43],[w91,w0,w114,w1,w2,w5,w43],[w91,w0,w157,w1,w2,w5,w43],[w6,w92,w0,w2,w5,w43],[w92,w0,w11,w2,w5,w43],[w92,w0,w1,w46,w2,w5,w43],[w78,w92,w0,w1,w2,w5,w43],[w158,w0,w1,w2,w5,w43],[w154,w132,w0,w1,w2,w5,w43],[w132,w0,w1,w2,w65,w5,w43],[w132,w0,w11,w1,w46,w2,w43],[w108,w132,w0,w1,w2,w5,w43],[w132,w0,w157,w1,w2,w5,w43],[w0,w1,w159,w2,w102,w5,w43],[w0,w1,w160,w2,w5,w43],[w0,w150,w1,w2,w5,w161,w43],[w0,w162,w7,w1,w2,w5,w43],[w0,w1,w2,w163,w5,w43],[w75,w0,w1,w2,w5,w43],[w0,w11,w85,w42,w2,w5,w43],[w0,w1,w76,w42,w2,w5,w43],[w0,w1,w42,w46,w2,w43],[w47,w0,w1,w42,w2,w43],[w0,w1,w42,w53,w2,w5,w43],[w107,w0,w11,w85,w2,w5,w43],[w94,w0,w11,w2,w5,w43],[w0,w11,w85,w46,w2,w43],[w0,w11,w1,w46,w53,w43],[w0,w11,w1,w2,w41,w5,w43],[w0,w1,w2,w55,w5,w43],[w0,w1,w2,w164,w5,w43],[w0,w1,w165,w46,w2,w5,w43],[w94,w0,w1,w46,w2,w5,w43],[w78,w94,w0,w1,w2,w5,w43],[w0,w166,w1,w2,w5,w43],[w0,w85,w1,w2,w59,w5,w43],[w0,w114,w85,w1,w2,w5,w43],[w167,w0,w1,w2,w59,w5,w43],[w0,w168,w1,w2,w59,w5,w43],[w0,w168,w1,w2,w5,w43],[w0,w1,w2,w169,w59,w5,w43],[w0,w1,w46,w41,w5,w43],[w109,w170,w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 122) (nx := s16_x_5) (decHints s16_P 623 [0x254e053121026f0,0xf51151e02112053e,0x10502145154f554,0xa55020200b00b551,0xb4053aa511510015,0x4053067f6af0b400,0x536f600662525220,0x550e250020b62005,0x31f55001e6500b22,0x131f0b021139af15,0xe20330122106212,0x1223301101221200,0x1f4153136f421212,0x432a0b4433550123,0x4a63e1441bb61062,0x6533510011001040,0xe14656ec37262153,0x1001010104040641,0x1001200206605335,0xc140df46f4ce1f6e,0x73f50bfb506b44c4,0x260e144f1f465635,0x182f1162e1004226,0x16602fcb61e1000e,0x20612f1e16622621,0xb0082f3512277f62,0xe0441e0206b00350,0xe5fb5564f5fb0050,0x225aaf7af42f64f0,0xc0e54453e451e404,0x5256f4c50f182f54,0x51e166f20e121aaf,0x16122f363e154c0e,0xb93f12156f500bcb,0x10202d50df56060c,0x101166f3e15cb551,0x20404a61e21e101,0x6f61065335100102,0x84f412211074f017,0x42153012055364f0,0x2120023003a61e25,0x65a84f6011610612,0x15300b2fb2553fb5,0x1202161400112112,0xe00b24664101064,0x45335140e00b120b,0xe26bb3f5636a1446,0x64e2a5256f5a5565,0x12216601a115]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w170,w0,w1,w2,w5,w43],[w171,w0,w1,w2,w5,w43],[w0,w1,w172,w2,w5,w43],[w90,w0,w1,w2,w5,w43],[w90,w0,w2,w5,w43],[w78,w0,w1,w41,w5,w43],[w0,w173,w1,w2,w41,w5,w43],[w0,w173,w1,w2,w5,w43],[w0,w174,w1,w2,w5,w43],[w175,w0,w1,w2,w5,w43],[w0,w176,w1,w2,w5,w43],[w177,w0,w178,w1,w2,w5,w43],[w177,w0,w1,w2,w5,w43],[w0,w1,w179,w2,w5,w43],[w0,w1,w2,w180,w5,w43],[w181,w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 122) (nx := s16_x_5) (decHints s16_P 367 [0xb0e00b1170660110,0xb1e65335000b220,0x10b0e01e102200e7,0xe1665335000e10b0,0x1602026211660b61,0x2011053350110100,0x5140e02100211702,0xb40b5e26440b533,0xf5e29b224460b224,0x60b667f5e21e0bba,0x56551e26d3f02fe2,0x3161151e26e50df5,0x62020db663502362,0x5122120b0e00b21e,0x60b0e695f0b66500,0x122120022060220e,0xa11706601105005,0x770b1e6500512210,0xb1211246641010a,0xb0e4645005140e0,0x2660220db6635320,0x4004000b220b0211,0x2621e60b67b0b1e6,0x5005022021126020,0x2aad0600ba0e61e2,0x6051161561221020,0x411412212000e206,0xaa1e24c0b]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := ((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ ((s16_d_6_3 ++ s16_d_6_4) ++ (s16_d_6_5 ++ s16_d_6_6)))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2)) (LevelN_append (LevelN_append s16_l_6_3 s16_l_6_4) (LevelN_append s16_l_6_5 s16_l_6_6)))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 304 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w34,w12,w0,w2,w5,w43],[w182,w0,w1,w2,w5,w43],[w12,w0,w1,w2,w13,w5,w43],[w12,w0,w1,w13,w5,w43],[w0,w1,w13,w5,w43],[w16,w12,w0,w1,w2,w5,w43],[w16,w12,w0,w1,w5,w43],[w16,w0,w1,w2,w5,w43],[w16,w0,w1,w5,w43],[w183,w0,w1,w2,w5,w43],[w12,w0,w1,w2,w5,w17,w43],[w12,w0,w1,w2,w17,w43],[w0,w1,w2,w17,w43],[w18,w12,w0,w1,w2,w5,w43],[w18,w12,w0,w1,w2,w43],[w18,w0,w1,w2,w5,w43],[w18,w0,w1,w2,w43],[w12,w0,w1,w2,w4,w5,w43],[w73,w12,w0,w1,w2,w5,w43],[w12,w0,w1,w2,w5,w35,w43],[w9,w12,w0,w1,w2,w5,w43],[w6,w12,w0,w2,w5,w43],[w12,w0,w11,w2,w5,w43],[w12,w0,w1,w46,w2,w5,w43],[w12,w0,w1,w2,w5,w61,w43],[w47,w12,w0,w1,w2,w5,w43],[w78,w12,w0,w1,w2,w5,w43],[w12,w0,w1,w53,w2,w5,w43],[w77,w12,w0,w1,w2,w5,w43],[w12,w0,w1,w2,w102,w5,w43],[w100,w12,w0,w1,w2,w5,w43],[w184,w34,w0,w1,w2,w5,w43],[w184,w0,w1,w2,w5,w43],[w185,w34,w0,w1,w2,w5,w43],[w0,w186,w1,w2,w5,w43],[w97,w34,w0,w1,w2,w5,w43],[w97,w0,w1,w2,w5,w43],[w187,w34,w0,w1,w2,w5,w43],[w0,w188,w1,w2,w5,w43],[w189,w34,w0,w1,w2,w5,w43],[w34,w0,w1,w2,w4,w5,w43],[w34,w73,w0,w1,w2,w5,w43],[w34,w0,w1,w2,w5,w35,w43],[w34,w9,w0,w1,w2,w5,w43],[w34,w132,w0,w1,w2,w5,w43],[w34,w0,w1,w46,w2,w5,w43],[w34,w0,w1,w2,w5,w61,w43],[w47,w34,w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 304) (nx := s16_x_6) (decHints s16_P 2488 [0x9b1e00e3b80e3b,0x3c0afe90e3b5e02c,0x8b29902e95e366b6,0x9ac1991b91b1b1e9,0x1e0de92b94b94b0e,0x881e900e99e26e02,0x992d90f992791d79,0x3b93b3e909393911,0x703b03b009b72e09,0x37fd73d9905b3b9b,0x92e351f3747b741e,0xf4d1e98b1d9902e,0x30e930e961f11e9a,0xf009b1e0de9099,0x381f3710f771f5e0,0x91991f91e809095e,0x41f141f011e8393,0x3b89720f1317e803,0xcd0a1f0e3b003b99,0x900e91e347b7b499,0xdb0f99222e91d71e,0xd9b2e03e90939395,0x3c0f9d30f8d07d06,0xa4f2e01e9891d91e,0x91e392f5afc4fb4f,0xb2f1e9a2f21e902e,0xe909930e930e9c2f,0x823b91e35e0d0f09,0x8b2280820223b982,0x2121b21b2120e9cc,0x909092b24b24b22b,0x93929292299b1f29,0x20028b28b200223,0xe2a0e238e2030a02,0x4f8b08b0292b1f91,0x2f9290909a232e2d,0xf0308b0208b3939d,0x89881e902e9232e4,0x4b0e9bc199f6f199,0xe11e05e1de92b0e9,0x22994d90f9900e99,0x9149e0f491b1b1e9,0xf093b93b3e909393,0x40f7b3e0c1f7b0e2,0xf7b7bf2f3b03b03b,0xe95e39977b705ff4,0x2f21e9a0f2d1e902,0x30e930e9bce0f99a,0x5f0015f1e0de9099,0xe307f7b7b35f5e02,0x391e1b29dc909095,0xb03053e1b0ab0239,0xb1b941e1b52321e1,0x3b3b03b2c043b993,0x3f342e39903f4740,0x2fb0f99119900e91,0x93931e9e0f41e9b,0xf42e017f405b03e9,0x91b9e0f91e34dd23,0x5f427f41e033f01e,0xf11e902e943f2e34,0xe930e9c2f5d1e961,0xe055f1e09e909930,0x3b91b11b13b91e32,0x8180e1411b11b0e1,0x14b14b4b1e10e911,0x199191909092b2b1,0x104e139391199d1f,0xf0e13ce10304114,0xf32e1410191d1f9f,0x919090965f53f137,0x30bc011bc393901f,0xe89900e913175f0,0x99dc2998b79b1f29,0x3f7972e909393911,0x3b03b0070e09396,0x747e1f9905b3b9b7,0x977972e373f3747b,0xb499cd0f1f0e3b00,0xe89900e91e347b7,0x93901f1992299229,0xf09b0e09970e9093,0x19900e983f12f002,0xf190e1b99229991f,0xf99ab093939449d1,0xb2e07b604941e963,0xb50f3b03b03b40f7,0xb941e39977b722f7,0x403b3b03b2c0494a,0x9a3f342e39993f47,0xb99d2f299119900e,0x40e90939391190e1,0xb9b032f41e046099,0xf9b9b0209b7cccd9,0xb9b70e3b9b09b785,0xe3b9b79b7b3f9b79,0xe2f026d9b09b7200,0x720df055f5b015f,0x6060609b070820df,0x5b79b79b79b79b60,0x3b3b0c3f5b720df,0x41b01b1b40f920df,0xb0d0f7d000f5b02c,0xf5017f41b01bc1f7,0x1f47fd3f05caf087,0xf05b02c4f3f0e3f1,0x4caf087f0407b002,0x87f40e05b9b49b5b,0xf462f7b7b52f40b4,0x47b47b45b87f5b04,0x49b5f4a5f91943c4,0xf1228d0e83d21149,0xe45aa51140e1bf2,0x1f494914f4c5f93c,0x4f440404450f12fe,0x47b0e452f449b402,0x34fd5f0e47db330e,0xb12230f0e8727644,0x8879791123f0e1b7,0x475aa5e5f721f989,0xf0e77b77f5f97964,0x77b0e47470707044,0x1b106f1991b733db,0x7b97b26f0e911b7b,0x774454ffc7b0e07b,0x8fd2fc6b44db337b,0x1dd0e1b7b1229d0e,0x32f7b6b44fc5aa51,0x47b7b62f7bfc9b9b,0x92848267f2998477,0x400409b449436f0e,0x8724644db330e474,0x40e1bf4f122c0f0e,0x7483f760e45aa511,0x390c0e3731f471e4,0x8332239399afdb39,0x375f13322312230e,0xb39337334b0e32b3,0xd00d0e393982fd,0xd04f9b9b077fdb0d,0x5f3747b7b40e30d0,0x38a3799870e331fd,0xb43370079330e938,0xa230e83371e37477,0x773372e311335231,0xe13343e37734f75b,0x939bb43919e4f230,0x42e31130e1b33113,0xe404045b4393933,0x991b41e3433464f7,0x30e931b31b56f37b,0x6f60f7b0e07b7b93,0xc1e343376f777b6,0xe1b33223320f133,0x334b0e32b33f0f13,0xdb7b7bc3f60f1e34,0x74f067078070e343,0x74e00b336466b400,0x7224e0a0602060e0,0xb21b2120e0cc8b22,0x22e02b23230e2121,0x2002a0a0202020,0x72079e20a0a0202,0x77476b40084f078b,0x79b1e0baf0b730c3,0x5e060606010e0880,0x8080903fe090e09,0x30e010e01b0e021e,0x41b049e2be02b0e0,0x4400647497f04ab0,0xc1e0ed0df0b430c3,0xe06060e041e01062,0x8180e1411ab11644,0xb11314b31e10e011,0x10101004002c02b2,0x10010101606010,0xf06404104be10404,0x1e00b336006776a7,0x664e06053e040602,0x86e0905fe090e090,0x2b0e030e01001080,0x303fb063039e1be0,0x6063e0466b46776,0xe02996e031e0506,0x10e0881e0221e08,0x7079090909030602,0xb992e084f71e0606,0x373daf5c746b7476,0x992e0881e022070c,0x30602010e080e02,0x466b49974f063e07,0x66b1e072e05c336,0x11e01b0e0101021e,0xe03050e01b1b1e01,0xa7f60e04041e062,0x6335c007670e62e,0x1024e01b1b1e011,0xe0403050e01b0e01,0xc34400647497f043,0x41e042e0b7f5c430,0x6064e0331e02b306,0xe030e030e0305060,0x34e0363437363033,0x4604011443c441e0,0x61b114288201086f,0x600e43c5aa511b1b,0x4466b6b4040c7f4,0x475c330e46b0e404,0x28827644a6f96f0e,0x87080b6f7611b1b1,0x6070474656a50708,0x35c76b0e47470707,0x61001b0011b61b73,0xb7744fc006b06601,0x628827b6b445c336,0x6b5aa511b1b61b11,0x47746bfc6646b4]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w78,w34,w0,w1,w2,w5,w43],[w34,w0,w1,w53,w2,w5,w43],[w77,w34,w0,w1,w2,w5,w43],[w34,w0,w1,w2,w102,w5,w43],[w100,w34,w0,w1,w2,w5,w43],[w126,w0,w1,w2,w5,w43],[w73,w128,w0,w1,w5,w43],[w73,w0,w1,w2,w5,w43],[w190,w0,w1,w2,w5,w43],[w191,w0,w1,w2,w5,w43],[w128,w0,w1,w4,w5,w43],[w9,w128,w0,w1,w2,w5,w43],[w128,w0,w11,w1,w2,w5,w43],[w128,w0,w85,w1,w2,w5,w43],[w128,w0,w1,w2,w102,w5,w43],[w0,w1,w2,w4,w5,w35,w43],[w14,w0,w1,w2,w4,w5,w43],[w91,w0,w1,w2,w4,w5,w43],[w132,w0,w1,w2,w4,w5,w43],[w0,w3,w1,w2,w5,w43],[w30,w0,w1,w2,w4,w5,w43],[w0,w85,w1,w2,w4,w5,w43],[w0,w1,w46,w4,w5,w43],[w0,w1,w2,w80,w5,w43],[w0,w1,w2,w52,w5],[w100,w0,w1,w2,w4,w5,w43],[w128,w0,w1,w2,w5,w43],[w0,w136,w1,w2,w5,w43],[w0,w1,w2,w192,w43],[w0,w1,w2,w56,w5,w43],[w0,w1,w2,w56,w43],[w8,w73,w0,w1,w5,w43],[w8,w0,w1,w2,w5,w35,w43],[w30,w8,w0,w1,w2,w5,w43],[w8,w0,w85,w1,w2,w5,w43],[w100,w8,w0,w1,w2,w5,w43],[w73,w0,w193,w2,w5,w43],[w73,w49,w0,w1,w2,w5,w43],[w73,w49,w0,w2,w5,w43],[w49,w0,w1,w2,w5,w43],[w49,w0,w2,w5,w43],[w194,w0,w1,w2,w5,w43],[w0,w142,w1,w2,w5,w43],[w73,w15,w0,w1,w2,w5,w43],[w73,w9,w0,w1,w2,w5,w43],[w73,w91,w0,w1,w2,w5,w43],[w73,w132,w0,w1,w2,w5,w43],[w73,w0,w11,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 304) (nx := s16_x_6) (decHints s16_P 2315 [0x460262008002848,0x6445c330e4744004,0x656a511b1b128824,0x30e7c6f4744670e4,0x20d7f5c605c02263,0x4b30c2b122128820,0xf5c6073732b2b5c3,0xd00d0c5c605c0ea,0xf7746b6b4330c0d0,0x80078787337c6f96,0x43370070760a6700,0x1288233770c7476b,0xa6f73732b332b122,0x1142112334437377,0x11b1b1010bb46040,0x4406043432b332b,0x3340c4334faf7404,0x6b001b006b1b61b4,0xb60f006b0660d6f6,0x112331e433e7f776,0xb34b30c2b11b1b12,0x60f0c6b43432b2b6,0xe080e029e034340c,0x30e02b0e01b0e010,0xf7332e29e0203fe0,0xe23e0808080233f7,0x1e306fe02be01e32,0x8b22003b020220e8,0x2111b21b2110e0cc,0x800883e02b21e32,0x2010080083030102,0xe023315e828030a0,0xfe030e030e01001a,0x1b11b1005e31e10e,0x18180e1211e01100,0x112e0211e3110e01,0x1013030100100210,0x334e103040010010,0x12e008f88e013311,0x11e37e802fe087e0,0xe30018812e0118f0,0x1b0e014e00bf312,0x1e010e010303010e,0x111e01f0df13e011,0xe0500b0101b012e0,0xf331001881010014,0xf3e011028f01001b,0xa2e02b2b1e0fb1b,0x2e02b3004b300405,0x12212882031e07,0xe31bf33a030e028f,0xbb1303013f7f340,0x3312e3131311303,0x1338181038f01303,0x10121010663f11e3,0x48f00230df60e10,0x7202068f258f0e01,0x182bf20e1e6f1100,0x2111b0e13bf11818,0x518181b1b181870f,0x233ad00178f3135,0x98f1088f100885e,0x310e01012e030301,0x84e02e3534e16e0,0xa0a0e0301020aa02,0x4bf39c9ca8f7e030,0x336b3e32b39c9c55,0xe3221e380e323006,0x6030e032310e3881,0xad0605bf00303063,0x32b366566b66b003,0xf00700270077002e,0xb01048f0808084,0xb71b7112e06e85bf,0x80087737372b7111,0xe80707107011000e,0x81e10260b8f10b15,0x18811b11b6bf120e,0x1010ad3320041288,0x1100100101070012,0x55111b0e141e1c8f,0x7070606017bf0b11,0x2ad0e87233aded7a,0xad8878872b72b8bf,0x2f07071e01221fb7,0x740e7d8f0e033074,0xded74b3732b2b745,0x281011016b77e1fa,0x6baaa8f0e1e6f118,0x1c8f1e11e8011011,0xe81e11e8187a7d8f,0x41e12e89bf51e812,0x1e10170f1011e81e,0x630df6b4bf0e13bf,0x1e1014100e11e86b,0x30e1ae804e81e414,0xdaf7773f1e12b131,0x2b1e815511e2b1e8,0xe89bf2e8157172b7,0xbf002026012b2b11,0x1b11be8f120e811a,0x31133bbf12881881,0x11b8f216b6b12131,0x132b2b4e133edad4,0xb0e08ae0313114b3,0x3e030e030e010e01,0xcfe05e31e806fe08,0x1b0e010e080e080,0xf3e083e030e02b0e,0x9f3318332e81e0f8,0x3030101b08082e00,0x2e8030501b010808,0xf80882e01b331833,0x9f10011001b100cb,0x110808303011001,0x3040041001100410,0x11e3110e0833ee80,0x882e0dbf11e3112b,0x830301019f029f80,0x2e8030ebf0401080,0x1df00011df331833,0xe029fcbfde008f11,0x1e31221fbf3e082,0x1b10014e01e302fe,0x303018f2019f100,0x9f21e031010e012e,0x1e3008180e12e03,0x1014e01b01b4020e,0x14e057f33200188,0xe0500b041001b10,0xe0fbfb3e0110e011,0xf8f0e03b0e02b2b1,0xb300ebf400550070,0x82030074e02b3004,0x30e042f00122128,0x1b0cf1200157f337,0x1cf0020330e011b1,0x109f14131e131881,0x113131dbf0e11b2e,0x27221131357f3313,0xa0e2a8e20e0cc8b2,0x60602020200223e0,0xaa08ba0202002002,0x28b01e2720e0be20,0x220180a2a2e20020,0xfa33a12210e211e0,0x28b202202068b6f1,0x223b8b1e21ea3e20,0xb66f1fa0e2abe29b,0xbf2e21ea4e28b228,0x88b00be26a6a2e2f,0x28b2172e00e20017,0xb14c1b21b210b8b,0x8b0cd02b0b3a3a2b,0xcf020207074f08b0,0x78b9b00223cf0a02,0xb00e204cf8b2009b,0x2e28b00ea05cf8b8,0x9b59fcd2a249f727,0x1dfd4f29b8b9b28b,0xaae11dfd11df22c1,0x226cf29b9b2f11df,0x2a2e28cfaa69f7cf,0x1e170f112a29cfa,0x37e1521df411013b,0xa5e11e42b2b1e14b,0x1810ae11e45e16a6,0x79f0e123e11e4110,0xe101210100e16baa,0x2ce11e45e120e139,0x6cf023e0198f02,0x1010e016e01e31e1,0x2e11e010e0103030,0xf2040222e1212818,0x21e11b121007cf2c,0x180e1acf00121533,0xcf72f11a3110020e,0x9f111e010101010b,0x69f0a3e0aed0a118,0x2e32b3679fa5a00,0xe0a03010202014e,0x2326b33a99fa1e03,0xbd066361310e3838,0x36b656008cf3cf60,0x81323006332b362e,0x303060e012310e31,0xf122e16a372f0030,0x2040220e1212b21d,0x520b21e1004cf8b,0xe12110108b02f106,0xe072f1310020e180,0x11b9f118ba9f0110]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w73,w0,w85,w1,w2,w5,w43],[w73,w0,w1,w46,w5,w43],[w78,w73,w0,w1,w5,w43],[w73,w0,w1,w2,w102,w5,w43],[w143,w0,w1,w2,w5,w43],[w195,w0,w1,w2,w5,w43],[w9,w15,w0,w1,w2,w43],[w9,w0,w1,w2,w5,w43],[w15,w0,w1,w2,w35,w43],[w15,w0,w150,w1,w2,w5,w43],[w15,w0,w85,w1,w2,w5,w43],[w15,w0,w1,w53,w2,w5,w43],[w6,w0,w1,w2,w5,w35,w43],[w0,w37,w1,w2,w5,w43],[w0,w37,w2,w5,w43],[w0,w1,w46,w2,w35,w43],[w0,w1,w106,w2,w5,w43],[w15,w0,w1,w2,w5,w43],[w0,w23,w1,w2,w5,w43],[w0,w1,w196,w5,w43],[w0,w1,w24,w2,w5,w43],[w0,w1,w24,w5,w43],[w14,w9,w0,w1,w2,w43],[w14,w6,w0,w1,w2,w5,w43],[w26,w0,w1,w2,w5,w43],[w27,w0,w1,w2,w5,w43],[w9,w0,w1,w2,w5,w197],[w9,w0,w58,w1,w2,w5,w43],[w9,w0,w58,w1,w2,w5],[w0,w58,w1,w2,w5],[w9,w91,w0,w1,w2,w5,w43],[w9,w132,w0,w1,w2,w5,w43],[w9,w0,w150,w1,w2,w5,w43],[w9,w0,w85,w1,w2,w5,w43],[w9,w0,w1,w46,w2,w43],[w47,w9,w0,w1,w2,w43],[w9,w0,w1,w53,w2,w5,w43],[w152,w0,w1,w2,w5,w43],[w198,w0,w1,w2,w5,w43],[w199,w0,w1,w2,w5,w43],[w91,w0,w150,w1,w2,w5,w43],[w6,w91,w0,w1,w2,w5,w43],[w91,w0,w11,w1,w2,w5,w43],[w91,w0,w1,w46,w2,w5,w43],[w78,w91,w0,w1,w2,w5,w43],[w92,w0,w1,w2,w5,w43],[w200,w0,w1,w2,w5,w43],[w201,w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 304) (nx := s16_x_6) (decHints s16_P 2367 [0xba2a2fbfba22b277,0x5cf8ba03b0aa2b2,0xb4b3a32b2ba4a540,0x23372fa707060602,0x1e0122122a18172f,0xeac9fa03308ba9f,0x21b0e213e20e172f,0xb12fa3e212e21012,0x1200e2016ba30df6,0x120211ea89f10e21,0x18811ea10e2b9f10,0x818012882121212,0xe18181281801081,0x783f52e211e213e2,0x12216a699f122167,0x44221121217a7c9f,0xbb121e139cf49f22,0x3321e11b121e1212,0xcf012110600e132b,0xe029e0113126e10c,0x2b0e020e010e010,0xf1e15e0107fe030e,0x80e1004131131dc,0x126e10e0111e0210,0x21010013e01130e,0x101001001303011,0x2e0108010be1030a,0x23e106fe01be07e1,0x1e10e05e1411e011,0x1012e02b2b1e14b3,0x1010130301001100,0x2be0be1030400100,0x1b6e01be0ecf1b00,0xe01e3131312125e0,0x101012e0221e0723,0xe010012e016f0a0,0xfb54e010053321e1,0x40a072e02b2b1e0,0x1e042e02b3004b30,0xe04001221211203,0x10dcf17131433503,0xe1221010231df210,0x2330e1330303134,0x160138e13350fcf,0x431df0e120e10021,0x31531df21e1221e1,0xb001001e10106651,0x3e13b2020631df20,0xabab002a246f00,0xa7f0ab0ab040f014,0x500b01b0202058f0,0xb211b2210b1cb2e2,0x30b30b2b52e01b21,0x631df0bab0222b5,0xab1b000e2001b1b2,0x31df250bb0bab055,0x1b21b520b221b227,0x931dfab831df40f2,0xb51b221b239f68f2,0x2b31dfa31df25bbb,0x5bbbb5ab1b21b21b,0x52bb221b22c31df2,0x220164450f21b21b,0xb650e1221e6f1210,0x1df221120120216b,0x4bb452e2c31df273,0x110e211221212e21,0x3af622f1e2512122,0x2bf12110170f2026,0x200e26a6a1221221,0xa1221211202d31df,0xe21100e2110e21e,0x21221212112b2323,0x10e01be02121a1,0xfe017e030e030e01,0x10e020cfe09e102,0x30e02b0e020e010e,0x5332e21e050027e0,0x10202012e02331b,0x1030502010102303,0x113e0213113121e,0x220220088f100220,0x200223030e31df10,0x41df1002200f31df,0x2111e030a0201000,0x21212b21e322111e,0x2131a10e310e2121,0xf1b01b202088f2e0,0x241df023030141d,0xba332e203050201b,0xe0ecf341df002331,0x22e0141dfe31dfd,0xe0441df31332e12e,0x541df11e0131302f,0x1df100115e0111e0,0xe011e046f0a01004,0x42e0112e05132e10,0x241e1240e100241b,0x4342b4bc141242e0,0xcf01097f00400443,0x4641df00b01040a,0x4041004001100e1,0x1841df1741df1141,0x10120e101414110b,0xe124e103e101012,0x1e122e164493f112,0xde14a4a5e1216a6a,0xb7cae140e140e1bb,0x3e11e3136e143432,0x13315ce143340e14,0x1b00e17c37e1414,0xe1400467c6513112,0x1159e11e4142e101,0x58e140e140e14b7c,0x1441df6e11e467c6,0x3f1e2b6e14be11e4,0x51bcf110bfb7f44a,0xb12b112b2b442b15,0x1441411941df12b2,0x9c9ca2e05bb0bb2e,0x2014e02b352e300a,0xf1e030e050301020,0x10e313153355a41d,0x6641df0063623213,0x6332b362e3001e,0xe01132323121123,0x1216635003030306,0xe14001221e1721e,0x16f11aa110020e18,0xe10102060941df,0x11053321e11b1210,0x41fb5414154110e0,0xa47440042b2b41,0x60602b2b434b344,0xb25121123357c404,0x330bc40040011421,0x142e1211447c5540,0x1011e4be100e181e,0xf6a41df89f4e100e,0x11e41e101101168a,0x100e105e1b41df5e,0x741df2e127e10101,0xbb651e164432f9e1,0x17122e14bb451e16,0xe1c41df21e1841df,0x2b2b114b35e1221,0x41df027c51311206,0xb41df6e137c5120d,0xe010e029e0131e1,0xe030e02b0e020e01,0xf55e41df1e02b0df,0x2b2b0c332b2bf41d,0x2212002b2b30c3,0x120e0051df21e022,0x3e02b233132212e2,0x2002303020202002,0x335e20302b020200,0x10011210023322b2,0x31e10e05e1411e01,0x1001012e02b2b1e1,0x100101013030100,0x773e02bee103040,0xa010202012e0221e,0x1dfa5a0e0a00a2e0,0xf0ea0a002b332b15,0x101251df09c0e016,0x351df559c0e0a4e0,0x4e02b2b9c0e39c2b,0xa00a0e0601020201,0x3e046fd9f9c9c0e0,0x500111e0451dfcb,0xe05010202010040e,0x2b00a9c9ca050054,0x505002b2b50e380f,0x5aa5580f55551df0,0x51dfa5010e41df44,0x122a0e15211a0a06,0x751df0a51150e25,0xa50eaa41df5aa8fa,0xea5551df0851df0,0xea5a2b2ba0e3a2b5,0x215125200150ea51,0xf009c09c951df0e0,0x50e39c2baa55a51d,0x52f41df445aa2b2b,0x9f9c6612212250e1,0xe59c1e5a5a6aa69,0x313232b33001e300,0xe31e013232313231,0x303030303003001,0xb51df0bbd00b303,0x3033bd050c51df0b,0xe3e51df55d51df30,0x20200e200e232025,0x20212e211e2f51df,0x3e34e23222e30e21,0x1e236e21e32b35e2,0x410100e100e13101,0x33e12e30e12109e1,0x3ae11e35e11e30e1]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w132,w0,w150,w1,w2,w5,w43],[w6,w132,w0,w1,w2,w5,w43],[w132,w0,w11,w1,w2,w5,w43],[w132,w0,w1,w46,w2,w5,w43],[w78,w132,w0,w1,w2,w5,w43],[w0,w1,w159,w2,w5,w43],[w202,w0,w1,w2,w5,w43],[w0,w203,w1,w2,w5,w43],[w154,w0,w1,w2,w5,w43],[w0,w150,w1,w2,w102,w5,w43],[w0,w7,w1,w2,w5,w43],[w204,w0,w1,w2,w5,w43],[w0,w1,w2,w65,w5,w43],[w100,w6,w0,w1,w2,w5,w43],[w0,w11,w1,w42,w2,w5,w43],[w0,w1,w42,w2,w5,w43],[w107,w0,w11,w1,w2,w5,w43],[w107,w0,w1,w2,w5,w43],[w28,w0,w1,w2,w5,w43],[w205,w0,w11,w1,w2,w5,w43],[w0,w11,w85,w2,w5,w43],[w0,w11,w1,w46,w2,w43],[w47,w0,w11,w1,w2,w43],[w0,w11,w1,w53,w2,w5,w43],[w0,w206,w1,w2,w5,w43],[w207,w0,w1,w2,w5,w43],[w0,w1,w133,w2,w5,w43],[w30,w0,w1,w46,w2,w43],[w0,w1,w165,w2,w5,w43],[w94,w0,w1,w2,w5,w43],[w134,w0,w1,w2,w5,w43],[w208,w0,w1,w2,w5,w43],[w0,w85,w1,w46,w2,w5,w43],[w78,w0,w85,w1,w2,w5,w43],[w0,w1,w46,w2,w59,w5,w43],[w0,w1,w2,w59,w5,w43],[w167,w0,w1,w46,w2,w5,w43],[w167,w0,w1,w2,w5,w43],[w108,w0,w1,w2,w5,w43],[w0,w1,w46,w53,w5,w43],[w77,w0,w1,w46,w5,w43],[w209,w0,w1,w2,w5,w43],[w109,w0,w1,w2,w5,w43],[w0,w110,w1,w2,w5,w43],[w0,w111,w1,w2,w5,w43],[w210,w0,w1,w2,w5,w43],[w0,w112,w1,w2,w5,w43],[w0,w1,w46,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 304) (nx := s16_x_6) (decHints s16_P 2508 [0x223772b373222baa,0xe0122121120b000b,0xfa5a0066a0a06060,0xbd06602b332b061d,0x2b2b613133612b1a,0x161df65600a60660,0xb603b01e62b332b,0x60012212112b51df,0xb5bdbd6006a0606,0x1132b52b3cb3112b,0x112c51df0b504055,0xbdcaf6060e012212,0x332b00a66a0e5050,0x61df5bd0e505502b,0x112bd51df445aa52,0x5122a1132ba2b3a3,0xa6ba060a51221211,0x1df0361df01ea566,0x5a2b332b61ea5526,0x2b213123212b11ea,0xa66461df00606602,0x51df446aa2b332ba,0x656122121161226e,0x655a6a94f5a6a0e,0x202207200e270e07,0x20017008760a060,0x1722070702070070,0x7372b7171e2171e0,0xa2561df7272e2773,0xe020e020e01be02,0x9e028e030e030e01,0x123233232e26e07,0x5e11e41101661df1,0x12b0e136e14111ea,0x100e1210ae11e45e,0xe129e101210100e,0x151df0e123e11e42,0x11e4125e1061dfaa,0x61df023561df22ce,0x12127121e120e107,0xe12b2321e11b121e,0x2e12124e1040120,0x1108b08b008b85f,0xb59f8b6060106081,0x111e02608b0e0cc8,0x861df1126b261128,0x82b63040df362b,0xe108b08b08b01001,0x1be06b16b118181,0x30e010e020e020e,0x31e105fe015e030e,0xe11e4b3f43131131,0x1df1e101961df102,0xf140df351df0e143,0x14104e1161df140d,0xde104e11e4141e10,0xa61df124e12b0e13,0x10b00202600e1212,0x34e121316b1e121e,0x1d9f46f60fc3f2b1,0x110112160f60f121,0x2e14411f4d3f0e10,0x240df10e01e10e04,0x110440201bcb4cb1,0xb0b5003e14b61df0,0xb00e3fab47f01150,0x1061060100e1ab0a,0x1b831df1bab60601,0x1010abab002600,0x261e1260ab0ab004,0x362bc61df1e02611,0x1d61df12b63240df,0xdf1f61df1e61df1,0xab10e06b16b1124,0x10101010040e020,0xe0f3f00112e0500b,0xcb131001e10110,0xe01be0110071df01,0xe030e010e020e020,0x13131e1de01ce030,0x1210120e1013131,0x1120e124e103e101,0x1ea1e122e1fc44fc,0x50b0be14a4a5e121,0x1e1440402253150,0x410b540b1cbcb3e1,0x445540e140e156e1,0x54071dfb61df41e1,0x2f42f28f5171df1e,0xe580f554554a9f4,0x442f425341b51b54,0x34380f543b3b442f,0xdf1e4542525543e5,0x54580f1e540e5271,0xf40e1d61df115545,0x551dfb9f6e11e452,0xe1211261dfaafaaf,0xe101e10be100e181,0x1df5e11e4271df41,0xe61df7e1010ae137,0xe1fcfc4462ffc0e1,0x455be12115bbbb51,0x4f13f61df2e154bb,0x180f520471df00d0,0x1221e1571df21e12,0xe50e1200b025134e,0x1e1371df6e1250d0,0x206040e0400e212,0x141e044506042022,0x414221e022141422,0x200404024434345,0x526221b224204040,0x20e020e01be02424,0x29e030e030e010e0,0x3233232e25e049e0,0xe202671df2021e42,0x5aa512212216bf10,0x21241122024200e1,0x1100e2110e21e412,0x2212121150e230e2,0xe10e240e21215121,0x2211e42e21e11e20,0x15bbbb5221c8f121,0x12211e4211201202,0xb0e0fb051210e212,0x350605060600e5f,0x60fb0033004bfb53,0x1616260305050fb0,0x335516252516b26,0x355335655771df1e,0xe020e020e01be053,0x3fe03b31e031e010,0x1df5e0171df2e030,0xb6e32b3971df5587,0xe200e2a71df2022,0x212e211e24b2020,0xbf22fb77fb50e212,0x2fb1e252b2b54e28,0x11e256e272b752e,0xe1410100e100e151,0xe11e43b51e121109,0x1e4145e11e50e153,0x5871df771df55ce1,0x5a45ad8f40b71df0,0x2114545fb4511445,0xf440400e41221211,0xb31e454451e4271d,0x445a0e50e4755434,0x4125214104c71df0,0x4b31e47440042521,0xc9f75971df60e543,0xe41221211245594f,0x11e477557470e453,0x120e12122e1e9f0e,0xe1211e41441aa0e,0x1222e1a1a0e10e9f,0xf5aa51e12121122e,0x21122c7f64414fc5,0x1ea751df11222e12,0x4f71dfe71df21126,0xb71df12210486f60,0x121e1012211224a4,0x5081df1100e20e12,0xf1e4112121563a3a,0x21212122e170f1e9,0x1e9f010445aa51e1,0x401aa0e1212122e,0xce0121e1a132e121,0x811e021e01b21e01,0x14e02ae030e030e0,0x12112121e1ce0300,0x220e10486f0e4042,0x5411220211221101,0x1121e424f0e43434,0x61dfaa851df12212,0x1e41122112211223,0xd5f212112121e14a,0x22196f440df440df,0x10e210e2181df221,0xe212215a1e5b41df,0x5a1e510e2371df11,0x2212210e211b0e21,0x121e1212e210e213,0xf7734f200fe1a112,0x55e11e50e153e1a6,0x1be04e132e11e51,0x30e010e020e020e,0x1fe022e013e030e,0xf60e1212112121e1,0x381df281df0707b6,0x55011e211021e122,0xe12677f5f55363bb,0x21125bb6511e2121,0x8111b815bb751221,0xe7072121121281,0x2112774444f7b6f7,0x1220e150b0b51221,0x73755011e211021e,0x45511e2121e12553,0x1211212181181547,0xe16540df626f1212,0x10101481df15aa59,0x1e12b55e100e104e,0xbe0be15aa57e14b3,0xe011e0811e010e01,0xe010e016e030e030,0x101581df10ae102f,0x55e10bfc4454f0b1,0xe108e100e12115aa,0x154a4559e150e130,0x4e10170f1011e49e,0x100e15aa50e12112,0x136e11e4125e1014,0x5e125e150e]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w0,w114,w1,w2,w5,w43],[w211,w0,w1,w2,w5,w43],[w0,w157,w1,w2,w5,w43],[w78,w0,w1,w53,w5,w43],[w0,w1,w2,w41,w5,w43],[w212,w0,w1,w2,w5,w43],[w115,w0,w1,w2,w5,w43],[w213,w0,w1,w2,w5,w43],[w0,w214,w1,w2,w5,w43],[w215,w0,w1,w2,w5,w43],[w0,w216,w1,w2,w5,w43],[w0,w1,w217,w2,w5,w43],[w0,w1,w2,w5,w161,w43],[w218,w0,w1,w2,w5,w43],[w130,w0,w1,w2,w5,w43],[w116,w0,w1,w2,w5,w43],[w0,w178,w1,w2,w5,w43],[w219,w0,w1,w2,w5,w43],[w0,w118,w1,w2,w5,w43],[w0,w1,w119,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 304) (nx := s16_x_6) (decHints s16_P 1161 [0x1121e1264436f0e1,0x6640df6951df1122,0x2202781df681df22,0xe211221e100e23b0,0x2110e230e2521100,0x4640df4c71df1221,0xe021211212121121,0x10e020e021e081c,0x16e014e030e030e,0x202212112121e1de,0x122121121e422024,0xe1461df0b0ba51df,0x11220211021e1220,0x21121e1240e230e2,0x12121211211e4112,0x211e212121212121,0x2c6f7731f2312212,0x1e512210e2881df2,0x4f1e512211e2594f,0x82f32122e11e2159,0xe232e23622eaf636,0x266253ed3352b361,0xd7f606a81df981df,0xb595f22471df095f,0xf2032216225ed332,0x5232881df0e2181d,0xe3882b5161e216b,0xe01be02325150ed,0xe030e010e020e02,0x29e035e020028e03,0xdf4c00b23233232e,0x72e204cd7f0bb81,0x71514c1e210b2217,0xb0d7777f0b853a0,0xa5d41df22fcf2772,0x5571e20b2277225a,0x125255272e255a7,0xe1210100e100e121,0x11e55e11e420e12b,0x63730e12ce11e45e,0xa50e353135181e13,0x1e103aa0707c81df,0xe3551125251128,0xa153351551811825,0x1be05131131880e1,0x30e010e020e020e0,0x19e039e013e030e0,0xe70731311331831e,0x5155181181e7a700,0x511081e1280e15aa,0xe185537072511252,0x81e1557755155181,0x51011e4515118818,0xe11e50e155e101,0x2be11e4145e10141,0x1e1363435ce150e1,0xdf50e3532e135116,0x81dfbb1441411761,0x61e1433504bb604d,0x1250e13151126112,0x2500e31b55131031,0x10e020e020e01be0,0x15e013e030e030e0,0x3113131e19e032e0,0xe104bb0e4042b313,0x11240411241e1240,0xcf1138f3e4340424,0x41e1452b2b51441c,0x151e11e454114411,0x120e10144144112b,0x120e12be10101210,0x5aa55e1faf4464f1,0xe25e124e14a455e1,0x31b1e23236263630,0xdfe81df537c3352b,0x2d6f60840df06f81,0x511b1e2032216162,0x6621507c0e32b52b,0x257c332b51b221b2,0xe01be023255232e,0xe030e010e020e02,0x32e29e035e027e03,0x91dfcb00b232332,0xf4466f0bd6f0b0cb,0x422421cfabf20b60,0x210b1cb2e252b2b5,0x532b0414041e2142,0x2b45541e2420b425,0x76f2424522b2e254,0x202e7f940df940df,0x21e8f10e202191df,0xe250ea2b512212,0x1221211202291df2,0x11e2110e250ea2b5,0x212212121150e23e,0x212151]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := ((s16_d_7_0 ++ s16_d_7_1) ++ (s16_d_7_2 ++ (s16_d_7_3 ++ s16_d_7_4)))
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append s16_l_7_0 s16_l_7_1) (LevelN_append s16_l_7_2 (LevelN_append s16_l_7_3 s16_l_7_4)))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 212 = s16_d_7.length := by decide +kernel
def s16_d_8 : List (List Nat) := [[w12,w0,w1,w2,w5,w43],[w34,w0,w1,w2,w5,w43],[w128,w0,w1,w2,w5,w43],[w0,w1,w2,w4,w5,w43],[w8,w0,w1,w2,w5,w43],[w73,w0,w1,w2,w5,w43],[w15,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w35,w43],[w14,w0,w1,w2,w5,w43],[w9,w0,w1,w2,w5,w43],[w91,w0,w1,w2,w5,w43],[w132,w0,w1,w2,w5,w43],[w0,w150,w1,w2,w5,w43],[w6,w0,w1,w2,w5,w43],[w0,w11,w1,w2,w5,w43],[w30,w0,w1,w2,w5,w43],[w0,w85,w1,w2,w5,w43],[w0,w1,w46,w2,w5,w43],[w0,w1,w2,w5,w61,w43],[w47,w0,w1,w2,w5,w43],[w78,w0,w1,w2,w5,w43],[w0,w1,w53,w2,w5,w43],[w77,w0,w1,w2,w5,w43],[w0,w1,w2,w102,w5,w43],[w100,w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 212) (nx := s16_x_7) (decHints s16_P 1589 [0x81dac3c93b2c1e3b,0xd951ffd3d2d8990f,0xf1b900f1b61fa0f4,0x9f2b991f81f10f71,0x92c3e3b2b34b94bf,0xf9b0f9cd9a1f920f,0x6d3b3b5d1e3b39f9,0xc0f9d30f8d7d5e3b,0xff9fb4fa4ff9ff9f,0x5af3b2c1e3bc4ff9,0xc2fb2f08a2f8092f,0x4fb1f01bcc1b0d0f,0xc3b2b04b0c4b02bd,0x6f0e4f0d2f02e3b2,0x9e3be2f00c0e0f0f,0xc05ff4ff2f40fc1f,0x35f0c0c25f15f0c0,0x7f03b93b03c9889,0xb91b213f903fdc1c,0xb34b94b32b917f21,0xdc1c89823f809092,0x3f0801c3939dd929,0x81c81c03027f0203,0x1f20f23345f8381c,0x3f3e823f8d2f41f4,0xdedd1f155f43f180,0xb837f841f2e8f0fe,0x41f53f41f13b0e83,0x1f1e841fed41f65f,0xb1e81b0e875f6e80,0xed1884b4b1e863f2,0xb93b88973f89e1f1,0x2f1b0e890e8f1f83,0x4b88983f12f0e890,0x50f1e8909092b889,0x11e839391922f98,0x3315e8030a3f093f,0x85f8b92f1c0e832f,0x3fc3fb3f3b1c3b3b,0x11f1c73fdc1c47fd,0xf2b1ce3f21b1c1b2,0x8ba1f2ba4b1c4b0a,0x850f0e8dc1ce4f8b,0xaf0af62f52f22f3f,0x5f8b1c88b81c04f0,0xc8b0af8bb5f8b22a,0x1c81c14f81c8c5f1,0xd91b1b920af224f8,0x113f9d5f03b93b04,0xb9e5f21f134f1898,0x1909092b34b94b32,0xf11b91bf5f1bf3f9,0x1b0101044f393921,0x26f11b1b103006f0,0x6fababcd1b331133,0x1bf5f1b222f43f2f,0x2578f78f51be5f3e,0x7f1bab2e1b254fab,0x3b0e1b3b1b36f1b6,0x1f1bab78fab53b1b,0x80e1b81b9af2e1b3,0xe1b2b5e1b5278f2,0x1b982f1b91b1b4b,0xf80e1b977f03b93b,0x1b66f56f1b1b8964,0x2b1b1b94b1b1b90e,0xf1e1b92955f90909,0x1b074f0239391b76,0x53321e1b030501b0,0x43b13bbcd0f14e1b,0x1baf1818111f184f,0x4b97f7c2b182f21f,0xf2ba7fed0df4b14b,0x11dde0fbcbcb0fda,0x1b76f0e1b21f152f,0xc11c7f86f7c7cb7f,0xbc96fbc11bbc1b1b,0x1b6f1b1ba6f1bc7c,0x4b91b11b117c1c6f,0x9d7f03b93b02b94b,0xb2b9eaf2b8982b2b,0x4b2b3faf2b1b91b2,0xf95962f9d1f90909,0xd6f2b34b94b4b3b7,0x304b050f7f0e7f0,0x4b332b4b18f5508f,0xb4b4b32b4b34b30e,0x2b0bf33b2b3b32b2,0xb2b1f0df382b832b,0xb2b328f31b2b1b32,0x4f3f0f3e2f3bd34,0xb4b34b32b386f353,0x5558fbd48fbd38f4,0x568f4b4b332b4bbd,0x4b334b4b334be6f5,0xb92f23bf72bf73c2,0xfc7f2244f28821e3,0xf20e3b0e838faad6,0xa2b288f21b21b270,0x3b0e83b82ba4b24b,0x2a298f828282827e,0x3b884bf0e8a8f0e8,0x4b0e85bf0e81b3e8,0x1e81e3b5d3b2b0e8,0x9fd9fe7f174f54f1,0xe85e3b83b2e848fd,0xf6bf4d1b8f1d9f15,0x6d3bd0f1d8f8bfc8,0xb1b1a5f1133f1e3b,0x3b58f80f80ff7f11,0x9bf1818170f13b1b,0xf4b14b80f2b10e3b,0x8f0e3b1b5e3b2bab,0xf8f1b1bbbf11e3be,0xe1b11b1180f109f1,0xb1b3b19f0e1bcbf1,0x3bdbf1b81b80e1b3,0x3b2b0e1b4b0e1b0e,0xf51e1b293f53f21e,0x6e3b1b2e3b57bf7b,0xb527bf21e1b29f1b,0x11df2bebf0e2b1e1,0xf65f27f1e3b2b2b0,0xe4b96f5506fb5fa3,0x2b80e2b3b4b3b2b2,0x2b1b0e2b111df2b8,0x3be8f5e3bfbf2b1b,0xcf5539f3b3b4b5e,0x1f447d2b6e4b2b4b,0xcf3cf2cf1cf13f1c,0x1c5f2801f8211f14,0xaa08fa6f11b31f1b,0xb15cf43b470f168f,0x29f1b1bbbf128823,0xb10e80e1b4aa39f1,0xe1b882ba4b14ba2,0x11b159f82849f288,0x1e1b1e840f778d1b,0xf5d11df2e8c11df8,0xe1b1e85d10dfd10d,0xdf753b2e8e11df81,0x1b81b9e81b885d10,0xe1b884b0e82b81e,0xe1b6cf0e1bf11df,0xf1b1b7cf1b3b1b3b,0xb0e1b4b0e1b0e869,0xb2882f2ffcfc30f2,0x1b28825aa5b6f2e1,0x81b1b5aa51e1bf8f,0xf0e81e1b82821b1e,0xe83b0e89cf0e88c,0x4b0e869f2e8521df,0xf2e8f4f449d2b0e8,0x4f94f18f11b1b114,0xcf11b1b11e8e6f9,0xe879f81b3e8494f4,0x5f0d0dc0f1b11b11,0xb2bbcf2bacf0e2b0,0xb4bc6f2226f28822,0x89f2b3b0e2b1e4b2,0xb0d2209f28823b2b,0xb2b1b0e2b4e4b2b4,0x82849f20e899f2b1,0x81e4b880e4b8879f,0xe8a9f0e8b21df0e,0xe81b3e8b9f0e83b,0x815f77a4f4b88c9f,0x5511e81e4b15511e,0xb14b7e859f81e4b1,0x145f25f44b4f4b14,0xcf2bccf2b2b124f1,0x8f1e4b11b1b12b1d,0xecf2b3b2b2b14119,0x2b11e4b11b1b13b1,0x11b1b181231df181,0xb2e1b4b4b114b14b,0xf0e1bfcf2e1b4b14,0xdf0e1b3b0e1b431d,0x1df1b81b80e1b531,0xf60fc4f4b2e1b63,0x1e1b232fe1f235f6,0x2b8f60f21e4b2b4b,0x1e1b1e4b2b4b1e1b,0x4b3e1b1e4b]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 25 = s16_d_8.length := rfl
def s16_d_9 : List (List Nat) := [[w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 25) (nx := s16_x_8) (decHints s16_P 40 [0xd90f1dac3c3b3b2c,0xb4ba0f4d51ffd3d2,0xf3b71f3b00f61f4,0xb4b3b91f3b81f3b1,0x4b5db0fcda1f20f3,0x8d4b4b7d6d4b]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def s17_T : Nat := 1932073721247308496
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,4,[3,2,0],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (9838263505978427528,3,[2,3],false) := mkSlice (w := 3) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (3674993371882992384,3,[0,2],false) := mkSlice (w := 8) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(3689348814741910323,4,[3,2,0],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[3,0,1],true),(9838263505978427528,3,[2,3],false),(3674993371882992384,3,[0,2],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[4,6,7,9,11,12],[0,1,2,3,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,64,128,512,2048,4096]
def s17_QM : List Nat := [1,2,4,8,32,256,1024,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[4,1,0,2,3,5,6,7,9,10,13,8,11,12,14,15],[16]]
def s17_d_4 : List (List Nat) := [[w190,w0,w1,w2,w5],[w191,w0,w1,w2,w5],[w128,w15,w1,w2,w5],[w128,w0,w150,w2,w5],[w0,w1,w2,w56,w5],[w195,w0,w1,w2,w5],[w15,w0,w1,w46,w2],[w220,w0,w46,w2,w5],[w167,w0,w1,w2,w5],[w211,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 6 [0x132023]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 10 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w128,w0,w1,w2,w5],[w8,w0,w1,w2,w5],[w15,w0,w1,w2,w5],[w0,w150,w2,w5],[w220,w0,w2,w5],[w0,w1,w46,w2,w5],[w78,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 10) (nx := s17_x_4) (decHints s17_P 141 [0x110b44711233210,0x12200e3021059181,0x14000e10511b4401,0xe12b0072260e352,0x3e24a4556140e185,0x61e20e356565009,0xb2e50053e323e306,0x632324a14b170603,0x25b1100440e0443b,0x460040e02200e30,0x40e]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 7 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 7) (nx := s17_x_5) (decHints s17_P 26 [0x392141810b172312,0xa442b32321b32]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 240946256612426584
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (723401728380766730,3,[1,3],false) := mkSlice (w := 1) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (57421771435671756,3,[0,2],false) := mkSlice (w := 2) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,3,2],false),(3689348814741910323,4,[3,0,2],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false),(71777214294589695,4,[1,2,0],false),(1229782938247303441,3,[2,3],false),(723401728380766730,3,[1,3],false),(57421771435671756,3,[0,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,1,0)]),(1,[(1,0,2)]),(7,[]),(8,[]),(6,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[0,2]],[3,4,6,8,9],[0,1,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,64,256,512]
def s18_QM : List Nat := [1,2,4,32,128,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 11 11 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[9,4,3,0,1,8,2,6,7,10,14,12,11,15,13,5]]
def s18_d_5 : List (List Nat) := [[w0,w2,w10,w5],[w14,w1,w2,w5],[w0,w1,w2,w5,w61]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 54 [0x12128075873e21e1,0xe0547e31e20e101,0x104343005056e09,0x110100e1202011]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 3 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 3) (nx := s18_x_5) (decHints s18_P 28 [0x640b3a4343434343,0xb13b1262622b61b2,0x4]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 254457261656114056
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,128,256,512]
def s19_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 4095 4 12 4096 68736258049 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x5e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 241119567132795128
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,7,[1,3,2,4],false) := mkSlice (w := 1) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,7,[3,0,2,4],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (1085102592571150095,5,[0,4,3,1],false) := mkSlice (w := 0) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (18374966859414961920,5,[0,2,1,4],false) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (1229782938247303441,4,[4,2,3],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (723401728380766730,4,[4,1,3],false) := mkSlice (w := 1) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (12249977906276641280,4,[2,1,4],false) := mkSlice (w := 9) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (6148820867675914240,4,[2,1,3],false) := mkSlice (w := 16) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (12297641735351828480,4,[1,3,2],false) := mkSlice (w := 17) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (3674993371882992384,4,[0,4,2],false) := mkSlice (w := 8) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_13 : SliceProp true s20_R s20_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_14 : SliceProp true s20_R s20_T (3689292520605548544,4,[3,0,2],false) := mkSlice (w := 16) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_15 : SliceProp true s20_R s20_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_16 : SliceProp true s20_R s20_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_17 : SliceProp true s20_R s20_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_18 : SliceProp true s20_R s20_T (71776119077928960,4,[1,2,0],false) := mkSlice (w := 16) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_19 : SliceProp true s20_R s20_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_20 : SliceProp true s20_R s20_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_21 : SliceProp true s20_R s20_T (3472328296227680304,3,[4,3,0],true) := mkSlice (w := 4) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_22 : SliceProp true s20_R s20_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,7,[1,3,2,4],false),(3689348814741910323,7,[3,0,2,4],false),(18446462603027742720,7,[0,1,2,3],false),(14757395258967641292,6,[0,2,3,4],false),(1085102592571150095,5,[0,4,3,1],false),(18374966859414961920,5,[0,2,1,4],false),(1229782938247303441,4,[4,2,3],false),(2459565876494606882,4,[3,2,4],false),(723401728380766730,4,[4,1,3],false),(12249977906276641280,4,[2,1,4],false),(6148820867675914240,4,[2,1,3],false),(12297641735351828480,4,[1,3,2],false),(3674993371882992384,4,[0,4,2],false),(57421771435671756,4,[0,2,4],false),(3689292520605548544,4,[3,0,2],false),(225176545447116,4,[0,2,3],false),(14757170082422194176,4,[0,2,3],false),(1085086035472220160,4,[0,3,1],false),(71776119077928960,4,[1,2,0],false),(9838263505978427528,3,[4,3,2],true),(47851476196393130,3,[1,2,4],false),(3472328296227680304,3,[4,3,0],true),(13889313184910721216,3,[4,3,0],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_22
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(13,[]),(15,[]),(2,[(2,0,1)]),(1,[(0,1,2)]),(6,[]),(2,[(0,0,2)]),(10,[]),(4,[]),(17,[]),(8,[]),(9,[]),(2,[(2,0,3)]),(12,[]),(11,[]),(0,[(1,0,2)]),(2,[(1,1,2)]),(0,[(2,0,2)]),(2,[(2,1,2)]),(2,[(1,1,3)]),(0,[(3,0,1)]),(2,[(3,1,3)]),(0,[(3,0,3)]),(1,[(0,2,0)]),(18,[]),(0,[(1,2,1)]),(2,[(1,2,3)]),(0,[(3,2,1)]),(1,[(3,2,0)]),(1,[(0,2,3)]),(1,[(3,2,3)]),(0,[(3,2,3)]),(1,[(0,0,3)]),(0,[(0,1,3)]),(1,[(1,1,2)]),(21,[]),(7,[]),(3,[(0,0,1)]),(14,[]),(3,[(2,0,1)]),(8,[(3,1,0)]),(8,[(0,2,0)]),(2,[(0,0,3),(1,1,2)]),(2,[(0,0,3),(2,1,2)]),(13,[(0,1,2)]),(22,[]),(20,[]),(2,[(2,0,3),(1,1,2)]),(10,[(1,1,0)]),(2,[(2,0,3),(2,1,2)]),(13,[(0,0,2)]),(11,[(1,2,1)]),(11,[(3,2,1)]),(2,[(1,1,2),(1,2,3)]),(2,[(1,1,2),(2,4,3)]),(0,[(1,0,2),(0,4,3)]),(19,[]),(2,[(1,1,2),(0,0,4)]),(2,[(1,1,2),(3,0,4)]),(9,[(1,1,0)]),(0,[(1,0,2),(0,4,1)]),(2,[(1,1,2),(0,4,3)]),(0,[(1,0,2),(2,4,1)]),(16,[]),(0,[(1,0,2),(0,1,3)]),(0,[(1,0,2),(3,1,3)]),(18,[(2,0,1)]),(0,[(2,0,2),(0,1,3)]),(0,[(2,0,2),(3,1,3)]),(2,[(1,1,3),(3,2,4)]),(0,[(3,0,1),(1,4,2)]),(0,[(3,0,1),(3,4,3)]),(0,[(3,0,3),(1,4,2)]),(0,[(3,0,3),(0,2,3)]),(0,[(3,2,1),(3,4,3)]),(0,[(0,2,3),(0,1,3)]),(0,[(0,1,3),(1,2,4)]),(6,[(0,2,0)]),(3,[(0,0,1),(1,4,2)]),(0,[(1,2,1),(3,0,3)]),(5,[(0,0,1),(1,2,1)]),(1,[(0,1,2),(0,2,0)]),(1,[(0,1,2),(3,0,3)]),(1,[(0,1,2),(3,3,0)]),(2,[(2,0,3),(1,1,2),(3,4,5)]),(2,[(2,0,3),(3,1,2)]),(11,[(1,0,2)]),(11,[(2,0,2)]),(1,[(0,1,3),(3,2,3)]),(1,[(0,1,3),(0,0,3)]),(12,[(0,0,2)]),(1,[(0,1,2),(2,2,0)]),(2,[(1,1,2),(0,0,4),(1,5,3)]),(2,[(1,1,2),(0,0,4),(0,4,3)]),(2,[(1,1,2),(0,0,4),(1,2,3)]),(2,[(1,1,2),(0,0,4),(2,2,3)]),(17,[(0,0,2)]),(2,[(1,1,2),(1,2,3),(0,4,3)]),(2,[(1,1,2),(1,2,3),(2,4,3)]),(17,[(2,0,1)]),(0,[(1,0,2),(0,1,3),(1,2,5)]),(0,[(2,0,2),(1,2,1),(0,5,3)]),(2,[(2,1,2),(3,2,3),(1,5,0)]),(2,[(2,1,2),(3,2,3),(3,5,0)]),(1,[(0,2,3),(3,4,0)]),(1,[(0,2,3),(0,0,3)]),(1,[(0,0,3),(1,1,4)]),(2,[(2,1,2),(1,0,3)]),(1,[(0,0,3),(2,1,4)]),(12,[(2,0,1)]),(0,[(3,0,1),(1,4,2),(0,5,3)]),(6,[(1,0,1)]),(6,[(3,0,2)]),(2,[(1,1,2),(0,0,4),(1,5,3),(0,4,3)]),(2,[(1,1,2),(0,0,4),(1,2,3),(0,4,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,6,7,13,15,19,20,22,24,25],[0,1,2,8,9,10,11,12,14,16,17,18,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16,32,64,128,8192,32768,524288,1048576,4194304,16777216,33554432]
def s20_QM : List Nat := [1,2,4,256,512,1024,2048,4096,16384,65536,131072,262144,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 118 118 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[13,4,8,5,14,12,10,16,3,38,0,27,1,2,18,30],[40,29,62,51,32,49,36,17,31,60,41,21,19,20,63,59],[129,7,35,42,39,143,119,125,66,48,79,26,172,118,123,124],[134,52,152,56,154,33,120,126,127,58,23,276,121,122,128,133],[50,139,142,144,145,153,157,164,165,167,168,169,70,176,25,34],[327,130,136,137,138,141,147,148,149,44,150,151,156,158,159,160],[162,163,166,174,175,177,182,262,264,272,273,295,331,132,135,146],[155,161,102,171,173,28,15,217,221,233,234,235,236,241,266,274],[283,290,301,313,81,80,131,140,93,170,180,181,183,184,185,186],[187,188,189,191,192,195,196,198,199,200,204,206,207,210,211,213],[218,220,222,226,227,228,231,232,237,238,53,242,243,244,255,256],[263,265,268,269,270,275,277,288,289,292,293,294,298,303,304,22],[314,323,324,326,9,11,96,61,67,69,107,112,78,178,179,190],[193,194,197,201,202,203,205,209,212,215,216,219,223,224,225,229],[230,239,240,245,246,247,249,250,251,252,57,254,257,260,261,267],[271,278,279,65,281,282,284,285,286,287,291,296,297,299,300,302],[305,72,310,311,312,76,315,317,318,320,321]]
def s20_d_3 : List (List Nat) := [[w221,w2,w222,w223],[w224,w10,w225,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w221,w2,w227,w225,w43],[w221,w2,w222,w5,w43],[w221,w2,w222,w225,w43],[w221,w2,w10,w223,w225],[w0,w2,w222,w10,w223],[w224,w2,w10,w223,w225],[w0,w10,w223,w225,w226],[w224,w1,w2,w225,w226],[w224,w228,w1,w2,w225],[w229,w2,w230,w5,w43],[w229,w2,w5,w231,w43],[w229,w221,w5,w61,w43],[w198,w0,w1,w232,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 5 [0xebc0e2d3]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 13 = s20_d_4.length := rfl
def s20_d_5_0 : List (List Nat) := [[w0,w233,w2,w223,w225],[w191,w0,w1,w2,w223],[w0,w1,w2,w5,w223,w234],[w0,w1,w2,w223,w234,w225],[w235,w0,w1,w2,w223,w225],[w221,w2,w10,w5,w225,w43],[w0,w2,w227,w10,w225,w43],[w0,w2,w222,w10,w5,w43],[w78,w211,w1,w2,w225,w43],[w221,w2,w10,w225,w43],[w0,w2,w222,w10,w225,w43],[w0,w2,w10,w223,w225],[w224,w1,w2,w223,w225],[w0,w1,w2,w223,w225,w226],[w228,w0,w1,w2,w223,w225],[w191,w0,w1,w2,w236],[w128,w196,w10,w5,w43],[w128,w2,w230,w10,w5,w43],[w14,w229,w2,w10,w5,w43],[w229,w221,w2,w5,w43],[w229,w0,w10,w5,w61,w43],[w229,w0,w2,w227,w5,w43],[w237,w229,w0,w2,w5,w43],[w128,w2,w10,w5,w231,w43],[w128,w221,w10,w5,w61,w43],[w128,w221,w2,w227,w5,w43],[w128,w0,w227,w10,w61,w43],[w128,w0,w1,w2,w238,w5],[w0,w1,w239,w2,w5,w43],[w128,w0,w1,w232,w5,w43],[w224,w128,w1,w2,w5,w236],[w8,w221,w2,w227,w5,w43],[w221,w2,w230,w5,w43],[w198,w0,w240,w1,w2,w5],[w78,w0,w2,w10,w241,w43],[w6,w199,w0,w2,w61,w43],[w6,w91,w0,w2,w5,w226],[w91,w0,w1,w2,w232,w5],[w0,w2,w242,w5,w231,w43],[w221,w0,w2,w227,w61,w43],[w99,w221,w2,w10,w5,w43],[w221,w2,w13,w227,w5,w43],[w221,w2,w13,w242,w5,w43],[w221,w2,w10,w231,w61,w43],[w221,w2,w227,w231,w43],[w221,w2,w242,w5,w231,w43],[w221,w2,w227,w61,w43],[w221,w2,w242,w5,w61,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 13) (nx := s20_x_4) (decHints s20_P 248 [0x44655641e567b7b6,0x5645546544655645,0x32deb31bc94f2d56,0xf8b8b94fbd22e0bc,0x7b7b10f20fbd8b10,0xd4455720f54d753d,0x4dcc46cdcc0ea4f3,0x9090550b45cd564,0xbdd29122dd100220,0x2339c8b311023e08,0x5c5105c230f009c0,0x130f310202200200,0x2d1bc297b15c097b,0x40190b77301203c1,0x3111e200204390b1,0x513461f33261f0e,0x8b19003c97b3c30,0x70df4c110207b390,0xb34c334c4c199224,0xf9114c9008b3dc37,0x3dc393933991570d,0x8b]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 : List (List Nat) := [[w221,w2,w243,w5,w43],[w237,w0,w2,w242,w61,w43],[w218,w2,w244,w10,w5,w43],[w245,w0,w10,w5,w226,w43],[w224,w6,w0,w2,w5,w236],[w6,w2,w5,w161,w226,w43],[w218,w6,w2,w5,w226,w43],[w246,w0,w1,w2,w236],[w211,w1,w2,w5,w236],[w224,w0,w1,w2,w5,w226],[w245,w0,w1,w2,w5,w236],[w246,w211,w1,w2,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 13) (nx := s20_x_4) (decHints s20_P 33 [0x531523dc733113e0,0x440e90b455313319,0x1e00b43]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := (s20_d_5_0 ++ s20_d_5_1)
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append s20_l_5_0 s20_l_5_1)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 60 = s20_d_5.length := by decide +kernel
def s20_d_6_0 : List (List Nat) := [[w0,w1,w2,w247,w5,w43],[w0,w1,w248,w2,w61,w43],[w0,w1,w249,w2,w5,w61,w43],[w47,w0,w1,w249,w2,w5,w43],[w0,w233,w2,w5,w225,w43],[w0,w233,w2,w225,w43],[w191,w0,w233,w2,w43],[w0,w233,w2,w5,w61,w43],[w126,w0,w2,w225,w43],[w126,w191,w0,w2,w5,w43],[w126,w191,w0,w2,w43],[w191,w0,w1,w2,w225,w43],[w128,w0,w1,w2,w5,w223],[w128,w0,w1,w2,w223,w225],[w0,w2,w10,w5,w225,w43],[w78,w0,w1,w2,w225,w43],[w0,w1,w2,w102,w225,w43],[w0,w1,w2,w5,w223],[w0,w1,w2,w10,w225,w43],[w0,w2,w10,w225,w43],[w6,w0,w2,w225,w43],[w250,w0,w1,w2,w225,w43],[w0,w1,w2,w223,w225,w43],[w0,w1,w2,w223,w225],[w251,w0,w1,w2,w225],[w211,w1,w2,w5,w43],[w6,w191,w0,w2,w5,w43],[w191,w0,w1,w2,w61,w43],[w191,w211,w1,w2,w43],[w191,w0,w2,w10,w43],[w6,w191,w0,w2,w43],[w0,w1,w2,w252,w43],[w253,w0,w1,w2,w43],[w128,w1,w2,w196,w5,w43],[w14,w128,w2,w10,w5,w43],[w14,w78,w128,w1,w2,w5,w43],[w128,w0,w1,w10,w5,w61,w43],[w128,w0,w1,w2,w227,w5,w43],[w229,w0,w2,w10,w5,w43],[w128,w221,w2,w10,w5,w43],[w128,w0,w10,w5,w61,w43],[w128,w0,w2,w227,w10,w5,w43],[w237,w128,w0,w2,w10,w5,w43],[w254,w0,w1,w2,w5,w43],[w255,w128,w0,w1,w2,w5,w43],[w128,w0,w1,w2,w5,w256,w43],[w128,w0,w1,w2,w257,w5,w43],[w128,w0,w1,w258,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 60) (nx := s20_x_5) (decHints s20_P 925 [0x21e10202910202,0x1001171220035532,0x2163644344334114,0x225e06e207e23060,0xfe02031e5337b1e5,0xe01e52d55e05e204,0xfe0201e11e02e22,0x12126e011e01e20,0x31e533ec001010e,0x21e57502fe07e27e,0x3e02021e03e2001e,0x1e21e52e022e01e5,0x1e51e022e03e27e0,0x21e53e02e202de0,0xbc541e01e20e027e,0x47750e3554545544,0x50e4635bd3bc454e,0xda4f5545545561e4,0x520f510f54477552,0xe54464450e46bc4,0x4f774d5e027e03d4,0xe53371e500171cc9,0xe04277220cd2e031,0x402440044e01e50,0x5050727255440262,0x71e343de4553e41e,0x1e41e31e41e31e43,0xe02024e0222e043,0xe574472052527272,0xf5e02be0dd2e0571,0x1e55c2e594f7730,0xe57502fe07e2022e,0x250e20e0250df21,0x5227253e27447055,0xe402620402575522,0xe505075577272551,0x52e461fae4553e43,0xb4f51e41e75775c7,0x547e52e452e423f5,0x2201e25e43e5ae4,0x105e20221204e21e,0x3e202e21e1606010,0x2e031513e02021e0,0x10010e051512e02,0x450101212001016e,0x1e20e04554440f5,0x1e202201e21e1011,0x2e060601e2022120,0xe012e05e10e01001,0x22e01e21e11e027,0xe051511e022e03e2,0x21e03e45e05e210f,0x1e200fe01e11e01e,0x22005d0200446e0,0x5d02001020e042,0x10e02c71f2e033f2,0x40100350df20050f,0x7107071221e09170,0x25e092020450df1,0x339c1e5317710e02,0xf3e081f5b0e09c00,0xc4f5b60f091f2071,0x81f5b0e0201e55b,0x230eb01100dd3d0,0xc070f202a1f1e03b,0xe091f0e05b8b5ba,0xdf1e070f057b011,0x227b80f091e035,0x3c14d60f10cc057b,0x2071080f02ac20,0x20025b7b7b17c4f2,0x20020110025b2002,0x241e25b24355300e,0x14715b147100245b,0x917ab710b330dc0,0x7300b071590f05b2,0x550df1]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_1 : List (List Nat) := [[w128,w0,w240,w1,w2,w5,w43],[w128,w0,w1,w2,w5,w236],[w78,w128,w211,w1,w2,w5,w43],[w0,w1,w2,w102,w5,w234,w43],[w0,w1,w2,w5,w234,w43],[w0,w1,w2,w5,w259],[w260,w0,w2,w10,w5,w43],[w8,w0,w1,w2,w227,w5,w43],[w8,w0,w1,w2,w242,w5,w43],[w8,w221,w2,w10,w5,w43],[w8,w0,w10,w5,w61,w43],[w8,w0,w2,w227,w10,w5,w43],[w237,w8,w0,w2,w10,w5,w43],[w8,w0,w2,w242,w10,w5,w43],[w8,w0,w2,w10,w102,w5,w43],[w100,w8,w0,w2,w10,w5,w43],[w8,w6,w0,w2,w102,w5,w43],[w100,w8,w6,w0,w2,w5,w43],[w8,w0,w1,w2,w5,w256,w43],[w8,w0,w1,w258,w2,w5,w43],[w8,w0,w240,w1,w2,w5,w43],[w8,w0,w1,w2,w5,w236,w43],[w8,w0,w1,w2,w5,w236],[w8,w0,w1,w2,w261,w5,w43],[w0,w1,w2,w102,w5,w262,w43],[w0,w2,w263,w10,w5,w43],[w6,w0,w2,w263,w5,w43],[w0,w1,w2,w264,w5,w43],[w6,w265,w0,w2,w5,w43],[w77,w15,w0,w2,w10,w5,w43],[w6,w77,w15,w0,w2,w5,w43],[w14,w0,w2,w196,w10,w5,w43],[w211,w1,w2,w196,w5,w43],[w0,w2,w196,w10,w5,w43],[w6,w0,w2,w196,w5,w43],[w0,w1,w2,w266,w196,w5,w43],[w14,w0,w2,w267,w5,w43],[w0,w1,w2,w268,w5,w43],[w6,w0,w2,w5,w269,w43],[w0,w1,w2,w230,w5,w43],[w14,w0,w1,w2,w242,w5,w43],[w270,w0,w2,w10,w5,w43],[w14,w0,w2,w230,w10,w5,w43],[w0,w2,w230,w10,w5,w43],[w14,w221,w2,w10,w5,w43],[w14,w77,w0,w2,w10,w5,w43],[w14,w0,w2,w242,w10,w5,w43],[w14,w6,w77,w0,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 60) (nx := s20_x_5) (decHints s20_P 728 [0xf200b317711043f0,0xe355450b1f5650d,0x356b340f454e4775,0x10455c1f1e450e49,0x54140516fc001cd9,0x620fc026fc55fc6,0x155101012120e56,0x2405044bd5505105,0xe41e31e48e2300fe,0x2552200a21202021,0x2021721e0200332,0x20e020020219b20,0x20202020e020021e,0x98b9d1f0922e0200,0xe0952e010e010700,0x202990022990e090,0x9202002902d1f170,0x3502028b19b02029,0x2035020220020920,0x2021730b02022002,0x20209530b1702020,0xf33e473374535530,0x600202990e4539e1,0x2021e013e0452171,0x235531e022110910,0x5531e01026e05e20,0x3115e21120200e23,0xe212e2400410013,0x111e203500390200,0x2022002023522352,0x1400444e2921e020,0x91e0190e05d001e6,0xe0221a90072021e0,0x22e05e2022035531,0x635532e090724e02,0x2520012122e02365,0xe20021e0202003,0x3044033446e23202,0x3200e2304e232300,0x23701016d3309022,0x2ab120102022ab2e,0x1202021022010221,0x532ab219b3553100,0x52121202a0220203,0x110e27b12127b232,0x23c33f200e20e18b,0xc0e12f1f12010201,0x10012e20a0750df3,0x2900e210e2113553,0xeb200f1f12211220,0x10e250f10e21e032,0x250f2009325218b1,0x2528b203518b32dc,0x6d203]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_2 : List (List Nat) := [[w271,w0,w1,w2,w5,w43],[w14,w0,w1,w272,w2,w5,w43],[w14,w0,w1,w2,w273,w5,w43],[w14,w250,w0,w1,w53,w2,w5],[w14,w0,w2,w274,w5,w43],[w0,w1,w2,w275,w5,w43],[w14,w0,w2,w276,w5,w43],[w14,w0,w1,w53,w2,w102,w5],[w14,w0,w1,w2,w5,w226,w43],[w0,w2,w277,w10,w5,w43],[w6,w0,w2,w277,w5,w43],[w250,w198,w0,w1,w2,w5],[w198,w0,w1,w2,w102,w5],[w0,w2,w10,w5,w241,w43],[w78,w0,w1,w2,w241,w43],[w278,w0,w1,w2,w5,w43],[w0,w1,w2,w279,w5,w43],[w6,w199,w0,w2,w5,w43],[w199,w0,w1,w2,w61,w43],[w91,w0,w2,w10,w5,w61,w43],[w78,w91,w0,w2,w10,w5,w43],[w6,w91,w0,w2,w5,w61,w43],[w6,w78,w91,w0,w2,w5,w43],[w6,w77,w91,w0,w2,w5],[w6,w91,w0,w2,w102,w5],[w91,w0,w1,w2,w273,w5],[w91,w0,w240,w1,w2,w5],[w250,w91,w0,w1,w2,w5,w61],[w47,w250,w91,w0,w1,w2,w5],[w77,w91,w0,w1,w2,w5,w61],[w78,w77,w91,w0,w1,w2,w5],[w91,w0,w1,w217,w2,w5],[w91,w0,w1,w2,w5,w226],[w221,w0,w1,w2,w5,w61,w43],[w221,w1,w2,w5,w231,w43],[w221,w1,w2,w5,w61,w43],[w47,w221,w1,w2,w5,w43],[w0,w1,w2,w227,w61,w43],[w0,w1,w2,w242,w5,w61,w43],[w0,w2,w10,w5,w231,w43],[w221,w0,w2,w10,w5,w61,w43],[w221,w0,w2,w227,w5,w43],[w221,w0,w2,w242,w5,w43],[w221,w2,w13,w10,w5,w43],[w221,w2,w10,w5,w231,w43],[w270,w221,w2,w10,w5,w43],[w221,w2,w10,w5,w61,w43],[w47,w221,w2,w10,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_2 : LevelN true s20_T 6 s20_d_6_2 := levelStep_fast (nl := 60) (nx := s20_x_5) (decHints s20_P 983 [0x3e035535e01e21e0,0x25919850df203252,0x3fb241016d02ab29,0x553001e12e012236,0x129e00b1e0101003,0x1e12e0132235e012,0x8b1e0100355300,0x250905940b6cb44,0x92020033e04110b,0x2021e01771221330,0xe01771309024e03e,0x202f3352320e3531,0x33536523236e230e,0x353350e365440e35,0xd722330200e23353,0x3373322131390707,0xb44220b42017100,0x2440077d0b400334,0x220442112290e04,0x1291020244790110,0x2044940920022e12,0x2201902000e212e,0x411e0311a0f22015,0x7094433411a0f122,0xdf2538d950df2721,0xa0f717d532021950,0xa50df253a50df272,0x50df351709532021,0x3003530336e033b,0x3c50df0e3c50df0e,0x3303373030305353,0xb00350e3535339d0,0xc0e30c0e3003fbf,0x3440b30b0b33fb33,0xb53f0b2e3fb0002f,0x2fb3030b33fb0e30,0x3500232cb3fb23cb,0x5350603cb53cb305,0x30e53350e3005344,0xe1f000e35353553,0x6330b0b0e39d0e30,0x2020e0ab2421405,0x261210e240e26312,0x4f1211201e212e21,0x1e633d4f2290901d,0x11914c2921d4f013,0xe1010190e121292,0x203b03669633900,0x306010e02200110,0x1710e01e50df111e,0x770e100171e17100,0x530b24379b103733,0x201121212117ba1f,0x701722f50df7b10,0x2112f11010701e19,0x2721770355753372,0xb0f02020e0970f4c,0xc0101070d11eb312,0x1013cd1f3cac0e14,0x223b8f3c31e10101,0x9b9b113131e1b0f,0x8b0e3eb8b12f0303,0xed10303303ed8bed,0x23e13eb221e318b,0x2f910e02e23e023b,0xf942f932f3eb9312,0xdf0e121217b7ba1,0x90163f22f50dff5,0x1013b4c0e152f119,0x4ceb334c22162f0e,0xf1f120290223ebeb,0x10e2127b232eb212,0x970f18b110e28b,0xe1010194c292163f,0x90e1c0f11160df90,0x339001d0f0e1216c,0x10e0203b03ebeb99,0xe50df030eb01072f,0x110260df10e010e0,0x1360df]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_3 : List (List Nat) := [[w221,w2,w227,w5,w43],[w221,w2,w242,w5,w43],[w280,w2,w10,w5,w61,w43],[w281,w0,w2,w5,w43],[w209,w0,w2,w10,w5,w43],[w0,w2,w227,w10,w61,w43],[w237,w0,w2,w10,w61,w43],[w0,w2,w242,w10,w5,w61,w43],[w0,w2,w10,w5,w236,w61,w43],[w0,w2,w10,w5,w236,w61],[w0,w2,w10,w5,w236],[w282,w0,w2,w10,w5,w61],[w0,w2,w243,w10,w5,w43],[w0,w2,w243,w5,w43],[w0,w2,w10,w5,w61,w43],[w211,w0,w2,w10,w5,w43],[w211,w2,w10,w5,w43],[w0,w2,w10,w5,w283,w43],[w284,w0,w2,w10,w5,w43],[w237,w0,w2,w242,w5,w43],[w218,w0,w2,w10,w5,w43],[w218,w2,w10,w5,w43],[w0,w2,w10,w5,w226,w43],[w0,w10,w5,w226,w43],[w116,w0,w10,w5,w43],[w219,w0,w2,w10,w5,w43],[w0,w2,w285,w10,w5,w43],[w6,w0,w2,w5,w236,w43],[w6,w0,w2,w5,w236],[w6,w78,w114,w2,w5,w43],[w6,w78,w211,w0,w2,w5,w43],[w6,w78,w211,w2,w5,w43],[w6,w211,w2,w5,w43],[w6,w228,w0,w2,w5,w43],[w6,w0,w2,w261,w5,w43],[w6,w213,w0,w2,w5,w43],[w6,w0,w53,w2,w102,w5],[w6,w2,w102,w5,w161,w43],[w218,w6,w0,w2,w102,w5,w43],[w218,w6,w2,w102,w5,w43],[w218,w6,w2,w5,w43],[w6,w0,w2,w102,w5,w226,w43],[w6,w0,w2,w5,w226,w43],[w6,w0,w2,w285,w5,w43],[w255,w286,w0,w1,w2,w5,w43],[w0,w1,w2,w287,w5,w43],[w0,w1,w2,w238,w5],[w0,w1,w2,w288,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_3 : LevelN true s20_T 6 s20_d_6_3 := levelStep_fast (nl := 60) (nx := s20_x_5) (decHints s20_P 1139 [0x3b113c450df32fac,0xfb8f30e152f11011,0x1c0f112116c113b8,0xe135e13b8fb8f30e,0x33b33ed8b42f8b32,0x2e3eb3318b62f103,0x31360dfd0f1233eb,0x1134e133110e3eb3,0x91010e016e010e03,0x8fc8f99339003e10,0x1e104fe05e17e03c,0x32524e07b2122e02,0x980f20020e0200,0xe17101011c0f1b0f,0x9171190e1460df90,0x110110110e03933,0x560df90e171197b0,0xd0f373371e0f1e17,0x539b1e0fdc273907,0xb70e97b30e58d901,0x8d97575777b777b7,0xe35993e537397979,0x9575372e37b777b3,0xb70e95372e502fe3,0x97570e5757b777b7,0xe072f14e05597797,0x2110e0510e010216,0xefe015151e135531,0x10051511e517710,0x121e1051010e015e,0x2122e0231e533700,0x202021e032524e01,0x90012002020020e0,0xb21120e011211202,0x901101100e28b28,0xe3033e035e039e19,0x31511e3533001310,0x5210021002029022,0x8b0e28b12123c232,0xf37132e130e19b11,0x902236e1313dc1e0,0xf230021002121202,0x3212121212d8f2d8,0x211273f2f0f0e232,0x1e10e23232121211,0x2021159959e11e3,0xe138d350e34e1553,0x130500e30101e121,0xd1e3760df9901f7e,0x38d1e3ce127e138,0x229e19e016e013e,0x2100202503212029,0xe302027b32232273,0x105502110e357351,0x2355332721e3100,0x135531050355302,0xe70e31e70e355301,0xf31e75995730e731,0x359375753e4f860d,0x9919010019913573,0x8f1960df10e01201,0x12923e020e012e0e,0xdf100910e099190e,0x3e2101010e8f1a60,0x904e21e02209e21,0x2d4f1a60df190901,0x12210e012350e128,0x32dc211535330e15,0x350353050020235,0x51f8f0112f8f21e1,0xf311e031517e0f8f,0x33c60df331c3c60d,0x3370e373350e3a4f,0x19cd60df0e151e35,0x83f03d60df11f11f,0x1211f0e1e60df310,0x11f253011f311313,0xf2116d30111f6d31,0xf1d13f60df12f60d,0xe2113130e16d3173,0x3109f09f17e2100f,0x1d83f1316d136d6d,0x29582120e1530311,0x10135351e159d020,0x7582120e30507390,0x550335733020259,0x5b14715b24201003,0x202990200e290e2,0x1e373355310010e2,0x1e71e3170df9990f,0xe31e72e378e371e3,0x202990200e290e21,0x300314410e20]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_4 : List (List Nat) := [[w289,w0,w1,w2,w5,w61,w43],[w47,w289,w0,w1,w2,w5,w43],[w0,w1,w53,w2,w273,w5],[w0,w1,w2,w232,w5,w43],[w0,w240,w1,w53,w2,w5],[w0,w2,w274,w5,w61,w43],[w290,w1,w2,w5,w43],[w246,w0,w1,w2,w5,w43],[w0,w1,w46,w2,w5,w236],[w246,w0,w1,w2,w61,w43],[w246,w0,w1,w2,w43],[w0,w1,w46,w2,w236,w61],[w246,w0,w1,w5,w43],[w211,w1,w2,w5,w61,w43],[w78,w0,w1,w2,w5,w236],[w0,w2,w276,w5,w61,w43],[w0,w1,w53,w2,w102,w5,w61],[w0,w1,w53,w2,w5,w236,w61],[w218,w1,w2,w5,w61,w43],[w224,w0,w1,w2,w5,w236],[w0,w1,w2,w5,w236,w226],[w0,w1,w2,w5,w236],[w47,w211,w1,w2,w5,w43],[w78,w246,w0,w1,w2,w43],[w47,w78,w211,w1,w2,w43],[w218,w47,w1,w2,w5,w43],[w211,w1,w53,w2,w5,w43],[w77,w211,w1,w2,w5,w43],[w291,w1,w2,w5,w43],[w212,w0,w1,w2,w102,w5],[w0,w2,w276,w5,w283,w43],[w115,w213,w0,w2,w5,w43],[w0,w1,w53,w2,w5,w226],[w1,w2,w5,w161,w226,w43],[w218,w0,w1,w2,w5,w226,w43],[w218,w116,w0,w1,w2,w5,w43],[w0,w1,w2,w244,w5,w43],[w218,w1,w2,w5,w226,w43],[w218,w116,w1,w2,w5,w43],[w218,w1,w2,w244,w5,w43],[w218,w1,w292,w2,w5,w43],[w245,w0,w1,w2,w5,w226,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_4 : LevelN true s20_T 6 s20_d_6_4 := levelStep_fast (nl := 60) (nx := s20_x_5) (decHints s20_P 860 [0x3cb2250df4c24214,0xdf33921cb2204c06,0x5393350e352e3270,0x29b1f1990b331c93,0x920e12910b53f020,0x3910010b0b0e94e1,0xe3370df33fb34494,0xb33fb2e399330b1,0x51010e018e00b33,0x4fe031e5337003e1,0x1121e01e15e05e20,0x6e035538e0101002,0xe010e01e10701101,0x35354e4141505010,0x56b3450e47553757,0xe011e05450b50e43,0x554493f541014176,0xe01e51e071171e04,0x1e51e41e0151500f,0x4454593f450e47,0x1010b550b003e14,0x10449e104040101,0x101212190e14b20,0x4482f0b40090b0e1,0x44733782f493e466,0x90e457944356b345,0xc001e105101ae00b,0xb7ec50b431e533e,0x121209f1bb242145,0x34664433441e140e,0xe4c1f3e459951e34,0x4392f33e4f30e430,0x390e349421f92f34,0x4540b0e353390b2e,0x1e31e4371e3de453,0x204b01e41e31e4,0x40b06010e0220011,0xb010e011001010e0,0x102e1a2f014e0410,0x4ba2f14e010e0515,0xb200400b100e14e0,0x6414112241e1242b,0xe0260114109f134,0xec60e0202101066,0xb006000b601040e,0x144166211226626,0xe260600b0e90e60e,0x1e11e31e18e2100f,0x3619f33551e45533,0x3be0533e1f33a4f,0x511e3533001310e3,0xe37e01e300323231,0xe350e3e1f0e31e01,0xf0e15533950b9350,0x3311fcfc4e1fc183,0xb3060fc13010130b,0x5420059400b04430,0xab0240410b34242,0x200e290e21212442,0xab300310014e2990,0x11d0e10b3bb242ab,0xe33e130b332e1212,0x12abab42bb2430b1,0xe10e343e12273f1e,0xb2ab0e2330e173f0,0x2364314414e2f0fa,0x1ab220022ab2ab0e,0xe6314410e273f1e2,0x1f295301533ab40,0x21f]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6 : List (List Nat) := ((s20_d_6_0 ++ s20_d_6_1) ++ (s20_d_6_2 ++ (s20_d_6_3 ++ s20_d_6_4)))
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append (LevelN_append s20_l_6_0 s20_l_6_1) (LevelN_append s20_l_6_2 (LevelN_append s20_l_6_3 s20_l_6_4)))
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_6 : 234 = s20_d_6.length := by decide +kernel
def s20_d_7_0 : List (List Nat) := [[w0,w1,w2,w293,w5,w43],[w0,w1,w294,w2,w5,w43],[w0,w1,w2,w5,w295,w43],[w0,w1,w248,w2,w5,w43],[w0,w1,w249,w2,w5,w43],[w33,w0,w1,w2,w5,w61,w43],[w47,w33,w0,w1,w2,w5,w43],[w8,w128,w1,w2,w5,w43],[w128,w0,w233,w2,w5,w43],[w0,w233,w2,w5,w43],[w126,w128,w0,w2,w5,w43],[w190,w0,w1,w2,w5,w43],[w128,w0,w1,w2,w5,w225,w43],[w128,w0,w1,w2,w225,w43],[w0,w1,w2,w5,w225,w43],[w0,w1,w2,w225,w43],[w296,w0,w1,w2,w5,w43],[w191,w128,w0,w1,w2,w5,w43],[w191,w128,w0,w1,w2,w43],[w191,w0,w1,w2,w5,w43],[w191,w0,w1,w2,w43],[w297,w0,w1,w2,w5,w43],[w298,w0,w1,w2,w5,w43],[w14,w128,w1,w2,w5,w43],[w128,w0,w1,w2,w10,w5,w43],[w128,w0,w2,w10,w5,w43],[w6,w128,w0,w2,w5,w43],[w128,w0,w1,w2,w5,w36,w43],[w31,w128,w0,w1,w2,w5,w43],[w250,w128,w0,w1,w2,w5,w43],[w128,w0,w1,w2,w5,w61,w43],[w78,w128,w0,w1,w2,w5,w43],[w128,w0,w1,w2,w102,w5,w43],[w100,w128,w0,w1,w2,w5,w43],[w299,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w192,w43],[w260,w0,w1,w2,w5,w43],[w0,w1,w2,w56,w5,w43],[w300,w0,w1,w2,w5,w43],[w0,w1,w2,w301,w5,w43],[w8,w0,w1,w2,w10,w5,w43],[w8,w0,w2,w10,w5,w43],[w8,w6,w0,w2,w5,w43],[w8,w0,w1,w2,w5,w36,w43],[w8,w31,w0,w1,w2,w5,w43],[w8,w250,w0,w1,w2,w5,w43],[w8,w0,w1,w2,w5,w61,w43],[w8,w78,w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_0 : LevelN true s20_T 7 s20_d_7_0 := levelStep_fast (nl := 234) (nx := s20_x_6) (decHints s20_P 2587 [0x21b0a202202202e8,0xc3e8020212011b0a,0xb8a2ca881b8a0e82,0x8520df2e8520df81,0x9c4911306010914e,0x161332b62b633114,0x221b0a21b0a23e83,0xe8a8020212010220,0x4011ae804e8a0a2,0x1302b02b0e0114,0xe11e41e831611e01,0x1e41b1a11b1a1141,0xa0e81a5e818871e8,0x4143e14111e872e8,0xe142e10e8366311,0x11b1a11e8412b12b,0x242121e142421b1a,0x18e89c3e8a0e8a84,0x2b0e10e800e12d0e,0x36630e1bc11312b1,0xb3a21b3a21e832e1,0x8322322126162621,0x3038e89c3e8a0e8a,0xe81143431100e36,0x4131311e3110fbd1,0x8bc0e140e10190e1,0xd1519c4181844181,0x1711b41b4141411b,0xe140e17818a8a4a1,0xc148814664433441,0x81a41b1b48814149,0x14134641411aa40e,0x41110f152e10100e,0xa0e1b11411711011,0xe1bae20220e1b3e2,0xe21e65e08e209e20,0xe23d20f2212022a3,0x5e230e260e24d11,0xe65e08e206e203e2,0x202120102023e81,0x6010cc16e8a8a88,0xfe205e280e231613,0xfdd1e2cd71e2000,0x3e202260e260e23,0x11a12111e65e04e2,0x4b0e1411aa118188,0x2421e1312b12b0e1,0xae121e142423e14,0xe220f0e2421e11e,0x1425c420e4242447,0x24401e420e426262,0x42201b2441b41b44,0x1b41b0440244224,0x4664461f64464644,0xc220e4cd2e23d5e2,0x4242260e260e24b5,0x24242401e4220442,0x4402e2441e20224,0x1b02fe4664b4f62e,0x7223f721e41b0e4,0x6284a484a472e424,0xe41b440f2e40472,0xe45d1e45060141b,0xb2b442b433f31e46,0x2422e42424242442,0x442091f281f71f24,0x6040f44060f2627,0xa2e470f64a1fc4f5,0xe4044aa44848844,0xde4342b42b0e4a3f,0x1e41e21e40e2022,0x1b4e20e1b024e41e,0x20e11e21e6221b04,0x22425c4211244dd2,0x1e20022420422626,0x3f25c21e61e02e20,0x4e21e61e04e2022a,0xe202230f0e2124d1,0xe207e205e260e260,0xc2111b11b1e11e04,0xe1411b1a18181a1a,0x1e1312b12b3e11b0,0xe1214b100e14242,0x90fde180f1e14242,0xb0e160e150601101,0x90f2e143f214b010,0x2020221120b16101,0x2121c1f2b1f12020,0x2828822a1e250601,0x42d1f42212022aa2,0x2000fe2322f1f122,0x1b022361e37e0ae,0x31b0a28383a0e21b,0x134343131b02b32b,0x2202202020205e2,0x5032323232052332,0xac0e242e30030050,0x2f2242242241224,0x1b4e24240e1b0e24,0x2e2622122424120e,0xa0f4402e2441e27d,0x882aa0e246466060,0x7212c9c202aa2882,0x26c223252112271f,0x1b21b2e23b0201e,0x25b25b20203e201b,0x55b4453f09d22525,0x122c12f4e02566,0x2b1f10e0281f23f,0x20e023b0e0300250,0x207d20020020b0f,0x32f4e022f000e202,0x23b0e25e55b42f5b,0xe291f71e20ce205e,0x250e250e2c1f80f1,0x21e55e04e203e202,0x122442242a0e212e,0xb263f41e2111e21,0x5b044e242240e232,0x252f4405b24241e2,0x1217270e246462f2,0xc0f0241e202fd1e2,0x12e2d0f665b2205b,0xb21122742242a0e2,0xfd22fd0e26c22320,0x21fb25b2e24225b2,0x550261e2025b1e21,0xa0e214e272f445b0,0xb0e2112260f72252,0x1f2250e262230e22,0x65226225b250e23,0x1e41447701cc1004,0xe4950504b4090f10,0x424204424400e400,0xe405b2420022f09d,0x6644e0f50e450400,0x5b0e2f0f404021e4,0xe11e05665004425b,0x10440f40144db700,0xf0e040040950501,0x760e11e604041e0a,0x62e4f01f6212447c,0x33611645d460e162,0x24654bb632b2b62b,0x2550e6bb42620bb4,0xe40e6550505b25b,0xe21e40b64224466,0x60e40454245b2244,0x1e41447761316646,0x460e4632b2b30b16,0x7e2ac0e260e4550e,0xfe230e22b0e21224,0x1e160601e18e2102,0x22422422442402e2,0x20024242142244,0x84142214a4224242,0x2e02e41402e47262,0xe2442b0e432e40e2,0x1e22b2b1e24224ba,0x8e21d9e246e283f3,0x4242e21e460601e4,0x4212212211224122,0x1122112210211242,0x1e14101e12121212,0x12b0e10e21e00e10,0x240e2cbae21e130e,0x8e2300fe202210e,0x20202e22e3030909,0x2202202024022402,0x2102210220020020,0x8e044e0332332323,0x2361e30e21040401,0xe202022122122a1e,0x2021202001e2111,0x20202e2003e204e2,0x3f09228c2528c28c,0xa22e0296682f9449,0x2101d20012001210,0x92f23e020052003,0xe202020202002,0x9f929f9a2f4e021f,0xae205f55f4f9553,0xe200e200e200e2,0x2f5e05e20de205e2,0xe2424244e215f55b,0xe2320b2041e2441,0x8c24241e28c1e24,0x71e246425f22944,0x42210e2a1e2111e2,0x90241e2320b21242,0xfd2e235f668c2209,0x111e20fb3e24228c,0x12729c2210e2a1e2,0x261e236222b2b22,0x2254e245f448c099,0x6b20df226228c28c,0x42420404e4011740,0x2e4005090402420e,0x20021f0904424242,0x5f0e490400e40924,0x20e02124664465f5,0x401440117000e424,0x2940402050911040,0x75f66900442990e,0x4043e044]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_1 : List (List Nat) := [[w8,w77,w0,w1,w2,w5,w43],[w8,w0,w1,w2,w102,w5,w43],[w100,w8,w0,w1,w2,w5,w43],[w14,w15,w1,w2,w5,w43],[w0,w1,w2,w263,w5,w43],[w195,w0,w1,w2,w5,w43],[w302,w0,w1,w2,w5,w43],[w265,w0,w1,w2,w5,w43],[w15,w0,w2,w10,w5,w43],[w6,w15,w0,w2,w5,w43],[w15,w0,w1,w53,w2,w5,w43],[w77,w15,w0,w1,w2,w5,w43],[w14,w0,w1,w2,w196,w5,w43],[w0,w1,w2,w196,w5,w43],[w14,w0,w1,w24,w2,w5,w43],[w0,w1,w24,w2,w5,w43],[w303,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w269,w43],[w14,w0,w1,w2,w10,w5,w43],[w14,w0,w2,w10,w5,w43],[w14,w6,w0,w2,w5,w43],[w14,w220,w0,w1,w2,w5,w43],[w14,w250,w0,w1,w2,w5,w43],[w14,w0,w1,w46,w2,w5,w43],[w14,w78,w0,w1,w2,w5,w43],[w14,w0,w1,w53,w2,w5,w43],[w14,w77,w0,w1,w2,w5,w43],[w14,w0,w1,w2,w102,w5,w43],[w0,w1,w2,w277,w5,w43],[w198,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w241,w43],[w199,w0,w1,w2,w5,w43],[w91,w0,w2,w10,w5,w43],[w6,w91,w0,w2,w5,w43],[w250,w91,w0,w1,w2,w5],[w91,w0,w1,w46,w2,w5,w43],[w91,w0,w1,w2,w5,w61,w43],[w47,w91,w0,w1,w2,w5,w43],[w78,w91,w0,w1,w2,w5,w43],[w77,w91,w0,w1,w2,w5],[w91,w0,w1,w2,w102,w5],[w221,w0,w1,w2,w5,w43],[w221,w1,w2,w5,w43],[w0,w1,w2,w10,w5,w61,w43],[w47,w0,w1,w2,w10,w5,w43],[w0,w1,w2,w227,w5,w43],[w237,w0,w1,w2,w5,w43],[w0,w1,w2,w242,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_1 : LevelN true s20_T 7 s20_d_7_1 := levelStep_fast (nl := 234) (nx := s20_x_6) (decHints s20_P 2714 [0x60040422b20e0262,0x2b0e0606060e060,0x62950e26404020e,0xe60060097e05449,0x262049f021244711,0x3660e2b661440e10,0xf6642620bb425446,0xf90908c28c2b2ff4,0x42244660e40e6e1,0x4248c22440e21e40,0x3e471164660e4049,0x60e415f05f0e42e6,0x24224ae247e280e2,0x41e61e48e212e242,0x422442242243e21e,0x85f1242424424424,0x24214224422095f2,0x490603e40e212124,0x21e4223e460e436e,0x40e2a2424481441e,0x4242243e230e468e,0x4200200242424424,0x21e41e03e4121242,0x200e259f8e2b3f0e,0x418e2100fe242212,0xe21e42241411e614,0x400e460e42244141,0x242242424245e25e,0x124242169f231242,0x23b123e41e61e412,0xe120e12001285f10,0x202311251120e00,0x2020012100102012,0xf0d20df010100e20,0x5f00fe21be29e1a5,0xf0e250e202200e29,0xdf010705e273e269,0x636067171b5f0e20,0xe04042024042029b,0x1012060042421e63,0x40e0f20df60e0202,0x4522660b00606014,0x621122440e264434,0x6909630e60014416,0xa5f66060b01e60e0,0x4200209e26060b5f,0xe2443e241e262620,0x1e63e44e279f2440,0x5f224b422402f3e2,0x420424b442244acc,0x20e5f2d5f9242420,0xec26272421922192,0xe400906091e400e2,0x64ab391e6389f191,0x241e200e24b04e24,0x40e241e2443e2626,0x40e201e299f00e24,0x422443e24460601e,0x2424242424224224,0x200200a02280102,0xe4000e2526272420,0x1e4030e060e0101,0xe2a9fbe246452e,0xe232e24be2622422,0x4242e23e41e61e48,0x4b3f622644224242,0xf5f2332462264224,0x2621622162232423,0x63600e6060b440b6,0x4644644164412e63,0x92a22122122a4e24,0x2b9f11e2111e202,0xe2413e23b2e23252,0x1212120203e23b10,0x1216106f14412212,0xf2001d2d5f79f021,0xe0c9f0d0df121116,0x7d238b52550f320,0x123b02026f23b02,0xe2050f23b0211e,0x9f1e136f050f0107,0xe5fbe27171150f1d,0x5f0e250e202200e2,0x273e22cee23b5e2f,0x6f06d070700e22c2,0x1e26d0df01e21e74,0xe23252020204e200,0x9f0601440223b201,0xb13e2022000e202e,0x2210e261e2111e2f,0xe2421262621252ec,0x2e2144101f9f0211,0x21210e26210e231f,0x41410e46c3f2212,0x2020b450e404044b,0x6f0120b3e400e424,0x604044140e02025,0x410e40044100e40b,0xe420b45404404941,0xb16140442110e211,0x61e40710b3e4a0f0,0x20af062029b6360,0x4230e62b0e66e02,0xf01261e060042024,0x40e0c3f60e020266,0x62626d3f00606014,0x909630e633626255,0x260e441f21e60e06,0x1f6001441662110e,0xf36fb3f1e60b0064,0x4ab41410e4606046,0x24660e462e4cb145,0xb60e412e42120e4,0x3f411076f0121271,0x202203e2412e416d,0x2020202024022402,0x322132202af21af3,0x90900e2326232321,0x194cb491cb330630,0x22366340e0661b3,0xa2020081001e2404,0x60040104040e00e2,0x202203e21b1b1e0,0x3232002002020202,0x86f338e03af32562,0x4224224242e23566,0x240b244244224422,0x24422424237296f3,0x404a6f2e43262142,0x43440e236634af2e,0xe4224411e41b1b4e,0x15af101221e11e21,0xe21b0e11e40e200e,0x1242424224224242,0x41121212421b6f21,0x3414113663114c6f,0x33200321af302532,0x133296f31233121,0x20230203202020e,0xf0e3f00e2003230e,0xbe231cde301c30f3,0x270e200e22afde23,0x1e257e2022b6f0e,0xd6f300c5014f004f,0xe2a2a2230c55e6f3,0xf5e36af33263e233,0xe2302fe23afde27a,0x6f07f24ff6f0e232,0x2cb0cb202711705f,0x442424414414e020,0x6f50e02023032450,0x40330066000b044f,0x99071174550b0e04,0x242c6f4630df2e40,0x421e4cb4cb2420e4,0x324204fe3f450e42,0x7f6b40b0e4024f6b,0xb422446644332e41,0x2441b440e21e4cbc,0x661e40422443340e,0x5e41e07117453344,0x4400404407f50045,0x20b10b1cbcb0b221,0x2330e20b41b40b0e,0x553660b6330b0044,0xf4730df109907117,0xf45540044110b4a6,0xb4040f6f0b14ff3,0x401b0e360b0b27f,0xe30e64e364043060,0x330036362b368af2,0x62e060636360306,0x7f01e30d6f0e3006,0x33636362b3627f01,0x461e41b0e3686f36,0x4646464646330e43,0x5e3e6f1e33e43634,0xb440b0e39af0e344,0x40e2a5e285e20e60,0x60e260e210e240e2,0x23b0e23b0e23b7e2,0x60e260e210e23b0e,0xaaf062e285e2822,0x3b22822616160601,0x62128f0df23b26c2,0x81216c216c281262,0x31cafbaf181216c2,0xaf99d01073161366,0x2020041414baf1a,0xe1a721e10e077101,0x101715170e1a720,0x14414daf118d90e1,0x1eaf0e1242441a71,0x231c5753370015,0x10e0a21e01100202,0x4caf14e03050100d,0x51e10e0701004040,0x514410510e010151,0x3fab53f1e10d1151,0xb31e141214121ab9,0x80e12110d1e130b0,0x12141a10ae101121,0x3e130b0b30e1daf1,0x422e42432e130e16,0x42410e421e481442,0x71e1de410e413e40,0x12e41e1718413e41,0x9b81e4143faffaf3,0x34323582fed58811,0x8181e3106fed1432,0x101320e8112819b8,0x31138811819b181,0x1c3315eaf12303a3,0x31134e14343110e3]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_2 : List (List Nat) := [[w221,w0,w2,w10,w5,w43],[w221,w2,w10,w5,w43],[w280,w2,w10,w5,w43],[w0,w46,w2,w10,w5,w43],[w0,w2,w10,w5,w61,w43],[w47,w0,w2,w10,w5,w43],[w78,w0,w2,w10,w5,w43],[w0,w53,w2,w10,w5,w43],[w77,w0,w2,w10,w5,w43],[w0,w2,w227,w10,w5,w43],[w237,w0,w2,w10,w5,w43],[w0,w2,w242,w10,w5,w43],[w0,w2,w10,w102,w5,w43],[w100,w0,w2,w10,w5,w43],[w0,w2,w10,w5,w43],[w6,w0,w46,w2,w5,w43],[w6,w0,w2,w5,w61,w43],[w47,w6,w0,w2,w5,w43],[w6,w78,w0,w2,w5,w43],[w6,w0,w53,w2,w5,w43],[w6,w77,w0,w2,w5,w43],[w6,w0,w2,w102,w5,w43],[w100,w6,w0,w2,w5,w43],[w304,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w305,w43],[w0,w1,w306,w2,w5,w43],[w0,w1,w272,w2,w5,w43],[w220,w0,w1,w2,w5,w61,w43],[w307,w0,w1,w2,w5,w43],[w0,w1,w29,w2,w5,w43],[w255,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w256,w43],[w308,w0,w1,w2,w5,w43],[w0,w1,w2,w257,w5,w43],[w0,w309,w1,w2,w5,w43],[w0,w1,w258,w2,w5,w43],[w289,w0,w1,w2,w5,w43],[w0,w1,w2,w273,w5,w43],[w0,w310,w1,w2,w5,w43],[w0,w1,w2,w5,w311,w43],[w0,w240,w1,w2,w5,w43],[w250,w0,w1,w2,w5,w61,w43],[w47,w250,w0,w1,w2,w5,w43],[w250,w0,w1,w53,w2,w5],[w167,w0,w1,w2,w5,w43],[w0,w46,w2,w274,w5,w43],[w0,w2,w274,w5,w43],[w108,w0,w46,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_2 : LevelN true s20_T 7 s20_d_7_2 := levelStep_fast (nl := 234) (nx := s20_x_6) (decHints s20_P 2581 [0xc122e0a2a3b02112,0xeb321116f2df0df4,0x92f23b0b0f233525,0x123b800121003b0,0xeb23b0321026f23b,0x30eb0100bf00e230,0x818147f880e137f1,0x83b6c1bfb0f31eb1,0x31301df201df183b,0x3bf2bf186c83ebeb,0x880e1c2f13ebeb31,0x81e031eb1818157f,0xb303b3b0103b083b,0xc8f010d2f082c83,0xe031c8f118181e13,0x50e010067f1ee01a,0x9e15e010010030e0,0x2bf0bf021f0022f0,0x4f7b007001d2f010,0xe7050e3f001d7003,0x8d08d502e1001000,0x711a9177f114bf15,0x71510e015187f11a,0xf2f0e5e2f35bf97f,0xa7f44fae0371c5,0xbf4e030e050e000f,0x10e050013e07be03,0xb01011515115151e,0xf116bfb7f11003,0xe030e150e10e05e1,0xf3f0010011010111,0x5010011001db1050,0xc3ee03ae0be150,0x30030010e07bf0e,0x1e00e35be31e033e,0x310e31310e353353,0x5f3030334e010e35,0x353053033036f0a,0xc32fce3003300505,0x811df100e13ca2f3,0x3c36e1c2f137f101,0xd0e101a1013040df,0x40df30e14bf0e10,0xe130e156e13040df,0xe100e1010116f13d,0x2f1150e134e101a0,0xbf37e18bf29f8bf4,0xe177f0e1713faf8,0x9bf184e13faffaf3,0x300e3539fed536e1,0xe31157f347f303dc,0x3a302e31d9fed10,0x1c331587f139b0e3,0xf134e133dc3113e3,0x531131e10e30e19b,0xf13b106e15f4fd8f,0x1c1e31e10154f1ab,0x1cbf1bbf10110c13,0xe131c1e33e1dbf10,0x300e31e1311307f,0x3300e3c7f303ebf3,0x440df50e151e31e1,0xe31771331133505f,0x1311311e31571372,0x881e0311330e1313,0x8a8050303b018010,0x3131e130501000f0,0x10a7f00d2e031511,0x20e0200d2e517710,0x50e050e0db01fe0,0xf0e700751515e070,0x5750e7278724e700,0x700270070071e077,0xe70070e05004f002,0xe75570e050507db0,0x770c570e564fd7f0,0x72e022e02067f700,0x1e7072e050e050e0,0x1e51e0700fe072e5,0xe1db0078127db921,0xbdb5db57db17db71,0xfe7f002c0fbf021d,0x3f10e00e708f2f7,0x11e00cfe8f5155,0x700770e05014f007,0x1c09b2e071515050,0x209b30e531e9b030,0x1cf0e0702fe020e0,0xe518f31e053e0500,0x3ad0098320e52330,0x3ad30e53ad9ad90e,0x35503f30e5251e02,0xf3046f0b5f4e0557,0x550050500550d6,0xc21e17c77c735535,0xc5317717c1277c7,0x1f215b2f11f57c35,0xcf74f23cf2c2cf01,0x30c55e6f31771014,0x7103f10538f28f01,0x7355130c5518f315,0x2773772373515757,0x735cf70327030723,0x70e31e70c730e505,0x5f740df57357531e,0x553757535531e751,0xe20be2570e5733,0xe200e200e200e2,0x615e08e207e208e2,0x210010012e010131,0x70e100404002100,0x1003e120e124e1,0xe03050112041001,0x21010140e144e1,0x105030010013e021,0xe10db0e101120e12,0xe160e12e01141207,0x31e1305010010030,0x9f013e0230023010,0x112311230530330e,0x1131131e1053310,0x114343110033632,0x31313003001051e,0xdb701010e000f12e,0x2010e02021e05050,0x3370e051010e0121,0x40e200e24be231e5,0x48e240e240e200e2,0xe245e282245e2422,0xe041413663144182,0x2080102ce020e022,0x13131e12e011e0a0,0x30e060e0102043e0,0x4042941414e0400,0x180e1a2db82231df,0x6cf330120e42e128,0x149452f411833696,0xb0e811846cf43144,0x131db380e1db0e1d,0x414136cf9311e418,0x1441425f462f4113,0x448f343304230423,0x12311232e17c3313,0xdc3031440e131131,0x4114411348f3e303,0x1dfbe20e14414412,0xe210e200e200e233,0x212e2fd8e230e260,0x66314418e282e262,0x99c0f88117841413,0x77107270727940df,0x1170e811830b0b31,0x17181e1a72881128,0x130b9311773e1313,0x7431df3732107471,0xe0203171332b6776,0x21e08100201fe020,0x60e010e04021e0a,0x13131e12e010030e,0x3117331511e012e0,0x40dfd0f03230320e,0x2e31771a40df35fa,0x30e1733131123112,0xe30b303113113171,0xe31773e143432100,0x2531dfbe23113111,0x200e210e240e200e,0xe231f2231f8e230e,0x18cf7cf18e282235,0x58811fb831613663,0xdf10fb29092fb599,0x30c556af31f9fb40,0x881128110c0e8118,0x38131fb181e1a0c2,0xc5539cf31592e15,0xa3fb3114fb491133,0xe02031512300c565,0x21e08100201fe020,0xe0602010e043e0a,0xe013131e12e01003,0x22e11e41e1315136,0x5e171e11e4012101,0x311014108e120e12,0xe140e145e130b0b,0xf1e1fb1012101212,0x7af31e1ab45fab72,0x121e180e12130e0b,0x14121e100e184f10,0xb58f3ee1fb1e130e,0x117cf00132e130e0,0x1fb71e1445e10190,0x16b24fcb27217177,0x1151e1a720e12117,0x676337516bec0e15,0xe1010fb1501032b,0x1511a251e1225cb2,0x150118cf0013663,0x52e151507f1752e1,0xe320e3a8e3551151,0x2e39b358f6e39cf0,0xf5b20dfacf532332,0x323acfc3facff20d,0xe39b2e39b3e320e,0x20be2ec5ec51e32b,0x200e200e200e200e,0xe202202e206e200e,0xbfe041415e08e202,0xe030e050e0100a10,0x101081e09e15e015,0xa808100503056f0,0x13131e1305010bcf,0x5e13e08012e03151,0x50e0101fe020e020,0x1e15e010050e0]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_3 : List (List Nat) := [[w47,w0,w1,w46,w5,w43],[w47,w0,w1,w2,w5,w43],[w78,w0,w1,w46,w2,w43],[w78,w0,w1,w2,w5,w43],[w0,w1,w312,w2,w5,w43],[w313,w0,w1,w2,w5,w43],[w0,w1,w46,w2,w5,w61,w43],[w0,w1,w46,w2,w61,w43],[w0,w1,w46,w5,w61,w43],[w209,w0,w1,w2,w5,w43],[w47,w0,w1,w2,w61,w43],[w78,w0,w1,w2,w5,w61,w43],[w78,w0,w1,w5,w61,w43],[w0,w1,w53,w2,w5,w61,w43],[w77,w0,w1,w2,w5,w61,w43],[w0,w1,w2,w102,w5,w61,w43],[w0,w1,w2,w5,w236,w61,w43],[w0,w1,w2,w5,w236,w61],[w0,w1,w2,w5,w236,w43],[w0,w1,w2,w5,w236],[w282,w0,w1,w2,w5,w61],[w314,w0,w1,w2,w5,w43],[w210,w0,w1,w2,w5,w43],[w47,w0,w315,w2,w5,w43],[w0,w315,w2,w5,w43],[w47,w0,w112,w2,w5,w43],[w0,w1,w46,w2,w5,w43],[w0,w1,w2,w5,w61,w43],[w316,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w317,w43],[w47,w78,w0,w1,w2,w5,w43],[w47,w78,w0,w1,w2,w43],[w47,w78,w0,w1,w5,w43],[w47,w0,w1,w2,w102,w5,w43],[w78,w114,w1,w2,w5,w43],[w78,w211,w0,w1,w2,w5,w43],[w78,w211,w1,w2,w5,w43],[w211,w0,w1,w2,w5,w43],[w211,w1,w2,w5,w43],[w228,w0,w1,w2,w5,w43],[w0,w1,w2,w261,w5,w43],[w78,w0,w1,w53,w2,w5,w43],[w78,w77,w0,w1,w2,w5,w43],[w212,w0,w1,w2,w5,w43],[w0,w53,w2,w276,w5,w43],[w0,w2,w276,w5,w43],[w115,w0,w53,w2,w5,w43],[w0,w1,w53,w2,w5,w283,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_3 : LevelN true s20_T 7 s20_d_7_3 := levelStep_fast (nl := 234) (nx := s20_x_6) (decHints s20_P 2068 [0x5e108fe01008ae0,0x2022e0201e11e010,0xe042e0a21e08100,0x5151e104fe030e06,0x12e041411e013e01,0xcfe01e101080102e,0x1b010218e01e10,0xe041122e121ac211,0x12e010130e160e10,0xdb0e100500b00100,0x1505010011005e10,0xdf0201b0e022e01e,0xa02080102ce0c31,0x15e030012e05e15e,0x231e123231e0231e,0x1143431100336300,0x3300b012e01030e0,0x3131e10533100530,0x1131130030010501,0x100701bcf01ee03,0xcf4010e05e107011,0x505010111e05050c,0x45544dcf54414100,0x2e01515141710fe0,0x51e013e0ecff31df,0x1012e01014554fcf,0xe101e10040404040,0xe10e01010241df4e,0x41e200e24be23e41,0x240e240e201e2a3f,0x8e234f7e243e245e,0x84ee01e460604040,0xe04001e51e408fe0,0xe168f41040113e41,0x4001e40b1510e01,0x4101102e1772e104,0x478f0b40e090b90b,0xe147e184ce140b54,0xe03e41e14be15e40,0x9b0e0707541df01a,0xb01040e0ec539b3,0xe0500b00b0e0500b,0x9356563351f588f1,0x150e4510e5117500,0x5000e54434461135,0x9390e517f0606009,0x9006b50509590503,0x1df1441013565633,0x905e1713e414084,0x40e10b88f0e140e1,0xb644334114141415,0x17797f5e40401e42,0x900e451e7344717,0x4014196b951f40b1,0xbfe46b53e46453e,0x741e71e40e75bf77,0xb951f2e4fcf432e4,0x432b46b6e478f496,0x2304232e455f4543,0x7f1e3446b3443304,0xe31323132334433d,0x313036b3030b4455,0x4134410e36b36b0e,0xf43472e46b344330,0x941df432e465f4e0,0xe3447364f7e2f374,0xba41df378f44dcf2,0x7756b752e46b4336,0x4fe413f46b2e41e5,0x2e472e4577f2f750,0x40422e40b3e4547,0xe40b442414142424,0x1e4371e3de413f32,0xbe21e41e31e41e3,0xe200e200e200e2,0x205e202206e200e2,0xa77e01e45e08e202,0x4fe030e050e042e0,0x11e013e015151e10,0x50304012e0108414,0x4013131e10a88100,0x22e0204141305010,0x50e050e042e08700,0x43e01e51e404fe0,0xce020e022e01e41e,0x5e15e0a02080102,0xe010030e060e012e,0x40012e01041e15,0xf10040400240024,0x7112411241e10770,0x50502e100100151,0x61e413f30e41410e,0x81002022e020442b,0x4fe030042e0a21e0,0x3033e45e01e31e40,0x30023002304042e0,0x33443050e3005303,0x50401e31323132,0x4413300300330063,0xcf11e04434434413,0x10e0db100113e0c,0x2e1c41df012e0505,0x7011016e051510e0,0x1415050411e01e10,0x6fe0ecfd41df004,0x51510401e1e41df,0xdf1411e0151502fe,0x40141410112e0241,0x2e10e03e1010140,0x49e1040404101101,0x46b14117c142e11e,0xf14010130e460e41,0x503e1510e410f41d,0xe14140e155114110,0xb0e10e047e1ac4b1,0x12e01104b10b0e10,0xb0b04b0b00100,0x11005e10fbf0e1,0x12210e01e190901,0x161004121121014b,0xb1e12e04903e10b,0x14b99f0f1e10b55,0xe7f11e0b11014b1,0x122e1211b4b0e101,0x1e10b0e163e168f1,0xb0e14b114b99f0f,0xe41dfbe1f7f1e11e,0x24bbe21e190b90b1,0xe24b11e201e200e,0x24b0e24b8e230e26,0xe260e211e24b4b1e,0x6010408e2b7f2260,0x24b2c5f2e2414160,0xf12626243f124b4b,0x112121212108f26b,0x66051df1c41df68f,0xb011210b161151df,0x2e121251df211011,0x59951e132e16b112,0x103f1e130b1e31e1,0x531131e130b1e3ae,0x3230323575fd40df,0xcf3312e310b0b10,0x1131133e12311231,0x33150b143030b303,0x134e14343010e30b,0x30b051df00b2e031,0x30b0e00b6b00b9b3,0xdb071014e0356563,0xb0501040e0ec50e0,0xe513150b0050e00,0xb041f00b6434161,0x50b9330b151df6,0x1175009330b65653,0x7f1e0115454510e5,0xbe25050500b00e52,0xe200e200e200e20,0x5e202206e200e20,0x6351df37e0ae2022,0x1df0e0a30bfe030e,0x1e039e030010e045,0x6f0101081e035be3,0x1df0a80810050306,0x113131e130501054,0x7e33e08032e0315,0xdf0e0702fe020e02,0x1e31e033e0300551,0x703451df038e035,0x3010b00b5e03e30e,0x352e350e31e034e0,0x35]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_4 : List (List Nat) := [[w0,w1,w2,w5,w283,w43],[w213,w0,w1,w53,w2,w5,w43],[w213,w0,w1,w2,w5,w43],[w77,w0,w1,w53,w2,w5],[w0,w1,w53,w2,w102,w5],[w215,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w318,w43],[w0,w1,w217,w2,w5,w43],[w1,w2,w102,w5,w161,w43],[w218,w0,w1,w2,w102,w5,w43],[w218,w0,w1,w2,w5,w43],[w218,w1,w2,w102,w5,w43],[w218,w1,w2,w5,w43],[w0,w1,w2,w102,w5,w226,w43],[w0,w1,w2,w5,w226,w43],[w116,w0,w1,w2,w102,w5,w43],[w116,w0,w1,w2,w5,w43],[w100,w0,w1,w2,w102,w5],[w219,w0,w1,w2,w5,w43],[w0,w1,w2,w285,w5,w43],[w0,w1,w119,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_4 : LevelN true s20_T 7 s20_d_7_4 := levelStep_fast (nl := 234) (nx := s20_x_6) (decHints s20_P 1054 [0x240040042e0404,0x777bf3004040024,0x4001e314241422e4,0x305014004400400,0x11e413f34e43440e,0x33e0400b1e31e044,0xdf031014e035351e,0x1e00b2e0330e0551,0xe021350e30030e03,0x11410022e121211,0x2e010130e140e12e,0xcf0e100503001001,0x130501001005e101,0x3080303e31e032e,0x38e01e30cfe052e3,0x5e1f19f53351df5e,0x7e30bd3f19f0b3e3,0x4313f1e32bae318f,0xe3651df1e34342e3,0x8e25330b588f52,0xe010e240e2002252,0x2050020202230e21,0x30202202241f020,0x305050505e202252,0xe40424042ae43553,0x4241422e430e5351,0x5400e40452e41e31,0x10e432e431e43553,0x11e501210122e104,0x80e12130e58af31e,0xe15107e153e1a121,0x151130e14101e100,0xcf1e132e131e530e,0x751df106e1bbbe12,0xb1e3bb44bb3e101,0x33e1411b3fbb2e13,0xab53e140b34331e1,0x32b361e41e101456,0xbb14212bb6bb61e1,0x23cf130b361e34e1,0x31951df851df1121,0xdf209e2113140e16,0x210e200e200e2a51,0xb0e2bb8e230e200e,0xe260e210e2bb0e2b,0x6314418e2abf2230,0x1ab6ab61e1414136,0xe130b1e31e11b1bb,0xdfae120e121174f1,0xb1e33e1c51df1b51,0xf2e21e131132e130,0x212bb2e51df2d51d,0x21214cf254f12326,0xf41df841df112121,0x1df1fc1316136631,0x461b51df1851df75,0x159e128f0e10b346,0x131050e130b0e34e,0x1942b30b1e31132e,0x1df176ffc1599591,0x559af30fc29092f5,0x38f9cbfbbf11536b,0xe1313112911293e1,0xb553651df32e1590,0x3315105114911336,0x306b0e513f3a41df,0x15117c152e164454,0x132b3534431e16b,0x530c51df1951df01,0xe32e150102e150e1,0x2e020113130e1350,0x43e0a21e08100202,0xfe030e050e010e0,0x13131e11e0dbf010,0x13e4315132e012e0,0x2e14181410b2e41e,0x4be202fe17be11e4,0xe200e240e200e2,0xbf2245e247e240e2,0x473e436631e48e2e,0x420b0420b494543,0x5cf7c7f3545431e4,0x42e3447132713273,0x53355330b1e450e,0x431300e53310b1e4,0x102ce020e022e045,0x2e34475e0a02080,0x30e050e010e043e,0x45540b335e040]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7 : List (List Nat) := ((s20_d_7_0 ++ s20_d_7_1) ++ (s20_d_7_2 ++ (s20_d_7_3 ++ s20_d_7_4)))
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := (LevelN_append (LevelN_append s20_l_7_0 s20_l_7_1) (LevelN_append s20_l_7_2 (LevelN_append s20_l_7_3 s20_l_7_4)))
def s20_x_7 := toC16 s20_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_7 : 213 = s20_d_7.length := by decide +kernel
def s20_d_8 : List (List Nat) := [[w33,w0,w1,w2,w5,w43],[w128,w0,w1,w2,w5,w43],[w8,w0,w1,w2,w5,w43],[w15,w0,w1,w2,w5,w43],[w14,w0,w1,w2,w5,w43],[w91,w0,w1,w2,w5,w43],[w0,w1,w2,w10,w5,w43],[w0,w2,w10,w5,w43],[w6,w0,w2,w5,w43],[w220,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w36,w43],[w31,w0,w1,w2,w5,w43],[w250,w0,w1,w2,w5,w43],[w0,w1,w46,w2,w5,w43],[w0,w1,w2,w5,w61,w43],[w47,w0,w1,w2,w5,w43],[w78,w0,w1,w2,w5,w43],[w0,w1,w53,w2,w5,w43],[w77,w0,w1,w2,w5,w43],[w0,w1,w2,w102,w5,w43],[w100,w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 213) (nx := s20_x_7) (decHints s20_P 1314 [0xc0e82d0e81e1ba1b,0xb0e810f0e8bd0e8b,0xaee1ba1b20f82b82,0x14d3d182ea85ea8a,0xdf13600df600df3,0xcd2a6c1bcc1b3160,0xe1baa30f6c82dd8,0x240f23fb4f61f5c2,0xf291f81f71f33f5d,0x1bc4f62b22b98f60,0xba1f3e1bcc5e1b6c,0xa8f80f2ac70f22e1,0xb1f298f243f290f2,0xfa8fd1fa8fc1fa8f,0xf98f98ff1f598f98,0xa28282a21bcc1b02,0xf09d2a0f07d20e1b,0xb0f62b22b612f253,0x2f22f2ae1bcc2e1b,0x6252f263f2042f23,0xf660d0f0c0f062f2,0xb01f1bf0f66e0f72,0xe4f45c2a28282a21,0xb61d20e1b83f47d2,0xb01f9e1b93f62b22,0x212192f282f123e1,0x2f6621f144112621,0x82a21b01f1b4661a,0x9d239f29f5d2a282,0xb6b2f20e1b05ff4f,0xba1f2e1b15f62b22,0x21bb3f6e1b01f2e1,0x24255f45f235f25f,0xf49f4475f65f2627,0xb1b46659f95f6685,0xb60f2a28282a21b2,0x1d2a5fcb12f269fc,0x1b79fcbb2f2b5fcb,0x2c5f321b1b2b01fe,0xf2b22b6232323d5f,0x2bf5fa9f99f89fe5,0x6606f2bb9f2b62b6,0xb70faa8a80ea2b2b,0xd0df816f83b22f3,0x5f3b11b81b0e81b8,0xa8aa85ea31c3b312,0xa80ea80ea80ea80e,0x31c1c3126fc9f10e,0x46f0e8d9f0e836f8,0x3bac311c1882b0e8,0xb88e9f6d0df3b32f,0x5f3b35f3b82ff9f3,0x56fc3f0ea3b1c3bc,0x76f1c1cd3f66f0af,0xf81c83af82af81af,0xaa6f3ea96f1c1c86,0xc92f2c42f2c80f7e,0xf2c0c2cd5f2c45f2,0xce3fc6fb6f5af4a,0x814f0c0c04ff3f0c,0x6fa8ad6f81b81b0e,0x6af0e8e6f0e80eaa,0xe01ea7af0e82b0e8,0xa80ea3503155f011,0x315130531024f18e,0x81441463f490f1ea,0x48f431b0e81b807f,0x182ea8aa86ea8aa3,0x8f327f2e817f8144,0x8af831410ea348f4,0xaf81b81b2e82b0e8,0xdf0e8aaf0e8a8a9,0xbaf0e82b0e80ea8f,0x1fd52ffd43fa81ea,0xa8aa3810dffd3177,0x810df317714ea83e,0x81b0e831713810df,0x8daf0e8a8acaf81b,0xe8df0df0e8eaf0e,0x2f31fb1fa84ea0bf,0x5f2b165f31f131f6,0x83ea82ea8aa1e2be,0x1bf2b147f37f10ea,0x10110d2b12b11e2b,0xe01b1201df01b05c,0x1a105089f175f011,0x1a3bfa12bf301df8,0xd2e14af0dc3f108,0x7fd2f157fc2f0151,0xf4bf52b12b534f16,0xd2f1c2f097f87f77,0x1f43d470b1515050,0xa3f44a3f0e4c0f4c,0x99f1b49d41b45bf4,0xf5af756fc9f746b4,0xb787a484a7744724,0xf497f87f77f37f76,0x4f67ff2f44ff2fe2,0xf57f400f6b6ba7f4,0xf7bf6bf46b4b7fe2,0xbabf6b2b49bf811d,0x1b41b45d454f42b2,0x84dbf8cbf7a4bbf4,0x2f4c7fc2f0aaebf7,0xf52b42b564f4d7fe,0xa9f2e404044d47fb,0x70b6f70af26f0454,0x2f4c2f047f557744,0x3f505008ff7fe7fe,0x1b1b0cf4b7d14540,0x13cf2cf18f1cf1b1,0xd7f44ff2fa18181a,0x12b0b74f1c7fd2f1,0xd1f4b11db4cf0b2b,0x149f4b4b14bd0f4b,0x6f1db4b0b0bf5f4b,0x110b1db2e1c6fdb6,0xff7fe7f44ff2fd2f,0x10b138f0b0b28f08,0xf01b060f00309b0b,0x85f021f1e01b05c,0x1df231df83a01e2b,0x3f3080a431dfa333,0xe2b39b39b0e3f9bd,0x31df34f00e2b1bf2,0x2b9cf8cf64f07cf5,0xe2b28f0a7f02b84f,0x2f31e2b58f2b84f3,0x383a3bcf51b31b51,0x31df574f30e2ba38,0x2b84f2bccf554f3c,0x2f572f41f5ad33ad,0xbb9f2b41f95f41fa,0xad3f3fad76f351e2,0x38f500f51e2b3ad3,0xf7c117c6e2b84f2b,0x1bbb1d1bbe0fbbf1,0xfcfecff31df1bdcf,0xb159fbb11b1241df,0x7c86f17c1e2b06f2,0xb1e181a181a1104f,0x1df78f68f34f11e2,0x3fb7f174f188f54,0xe2b51f5e2b58f2b1,0xf41b41b4b2f451f4,0x64f4a38483a4841d,0x1df0b54f4941df0b,0xf43472b51f1e2ba4,0xf371e2b2e4f0f402,0xb1e2b3447314f796,0x2e2b51f2e2b0b440]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
def s20_x_8 := toC16 s20_d_8
theorem s20_n_8 : 21 = s20_d_8.length := rfl
def s20_d_9 : List (List Nat) := [[w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_9 : LevelN true s20_T 9 s20_d_9 := levelStep_fast (nl := 21) (nx := s20_x_8) (decHints s20_P 42 [0xf1bbd1bbca2d1ba,0x1b2b1b3d1b20f1b1,0xca30faddcdacc4da,0xf23fb4f61fa2ba5,0x81f71f2b2b33f5d4,0x91f2b2b]) s20_cfg s20_l_8 s20_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 10 := lowSearch s20_B s20_l_9 (by decide +kernel)

def s21_T : Nat := 4485090715960753726
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32]
def s21_QM : List Nat := [1,64,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 7 5 3 8 4681 32767 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x1e0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 170576438676554334
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(71777214294589695,4,[1,0,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(1,0,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,64,512]
def s22_QM : List Nat := [1,32,128,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[1,0,4,2,3,5,6]]
def s22_d_3 : List (List Nat) := [[w8,w0,w10,w5],[w237,w0,w2,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w4,w5],[w8,w0,w1,w2,w5],[w0,w2,w10,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (decHints s22_P 9 [0x540411202]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 3 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 3) (nx := s22_x_4) (decHints s22_P 17 [0x4e16111e305201e1,0x3030]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 8444378152304670
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16]
def s23_QM : List Nat := [1,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 4095 4 12 4096 68736258049 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x8e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 2170205185142300190
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16]
def s24_QM : List Nat := [1,32,64,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 15 4 4 16 4369 65535 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x2e0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 215050163612025596
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[],[1]],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,16,32,64,128,512]
def s25_QM : List Nat := [1,2,256,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x8e0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 283168147373949934
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,256,512]
def s26_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x5e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 1688875630460934
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[0],[2],[0,2]],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4]
def s27_QM : List Nat := [1,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 16383 2 14 16384 16385 268435455 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0xae0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 1745423169893236
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,7,[0,4,1,3],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (71777214294589695,7,[1,0,2,4],false) := mkSlice (w := 0) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s28_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (12297829382473034410,5,[2,3,4,1],false) := mkSlice (w := 1) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (281470681808895,5,[2,3,0,1],false) := mkSlice (w := 0) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s28_B s24_B s24_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,7,[0,4,1,3],false),(71777214294589695,7,[1,0,2,4],false),(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,5,[2,3,4,1],false),(3689348814741910323,5,[0,2,3,4],false),(281470681808895,5,[2,3,0,1],false),(18446462603027742720,5,[0,1,2,3],false),(2459565876494606882,4,[2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(0,[(1,0,2)]),(1,[(1,1,0)]),(4,[]),(7,[]),(5,[]),(6,[]),(0,[(3,0,2)]),(1,[(3,1,0)]),(0,[(1,0,1)]),(1,[(1,1,3)]),(0,[(3,0,1)]),(1,[(3,1,3)]),(1,[(0,0,3)]),(0,[(0,2,1)]),(0,[(1,2,1)]),(1,[(1,0,3)]),(0,[(2,2,1)]),(1,[(2,0,3)]),(0,[(3,2,1)]),(1,[(3,0,3)]),(1,[(1,0,3),(3,1,4)]),(1,[(2,0,3),(1,4,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,4,5,6,8,9,12,13,17,18],[0,1,3,7,10,11,14,15,16,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,16,32,64,256,512,4096,8192,131072,262144]
def s28_QM : List Nat := [1,2,8,128,1024,2048,16384,32768,65536,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 26 26 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[7,3,0,8,9,2,4,1,18,22,19,23,5,6,20,21],[10,11,12,14,16,24,25,13,15,26,27,17,28,29,30,31],[32,33]]
def s28_d_6 : List (List Nat) := [[w319,w1,w2,w5,w43],[w0,w1,w320,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 18 [0xe43eab01fe0ab7e0,0x5e43ebbee0bb9e05]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 2 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w0,w1,w32,w2,w5,w43],[w34,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w43,w321],[w132,w0,w1,w2,w5,w43],[w0,w85,w1,w2,w5,w43],[w0,w1,w2,w5,w43,w322],[w323,w0,w1,w2,w5,w43],[w250,w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 2) (nx := s28_x_6) (decHints s28_P 397 [0xe67e213e212213e2,0x2e67602b02b1e1b1,0x140e13152e1b51b7,0xe2121e1b4e61b661,0x16b15160e15b1711,0x210e230e140e150e,0xb9e2b15e212e212e,0x3e21e6b4e5b6b5b5,0x1be012216e212e21,0xe7bcb7b7b02e12b,0x134437b2e1613443,0x100e1211e2cb2e15,0xb0e160e18b0e100e,0x3e213e215e250e1d,0xe8bdb8b8bbe00e21,0xb9e0102010205e30,0x9b0e060e00c8e09,0xe9b1e037e030050e,0xea0a08081e05e33,0x240024240040030,0xaa0aa0880880eb40,0x830e8a882e300300,0xe438460e46430e4,0xe021e0a450e454a3,0xe0661e0fb3b4e022,0x4b9e040050e04b0,0xb3b36e04b2e03b4e,0x3344334430e3b4b3,0xe390e3433231e02,0x9094e050e30b0e36,0xe0300300e0b00b0,0x30033000b00b0909,0xb0e391e30e90b99,0xe3]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 8 = s28_d_7.length := rfl
def s28_d_8 : List (List Nat) := [[w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 8) (nx := s28_x_7) (decHints s28_P 33 [0x5525527272fb2eb2,0x4c3c1e51e72c21c2,0x1e54e75776c5c]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T : Nat := 552825289704212396
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s29_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (1085102592571150095,4,[1,3,0],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (723401728380766730,3,[1,3],false) := mkSlice (w := 1) s29_B s0_B s0_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[1,3,0],false),(14757395258967641292,3,[3,2,0],true),(71777214294589695,3,[0,1,2],false),(2459565876494606882,3,[2,3],false),(723401728380766730,3,[1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(5,[]),(2,[]),(6,[]),(4,[]),(3,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,32,128,256,512,1024]
def s29_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 7 7 511 7 9 512 18049651735527937 9223372036854775807 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[2,4,1,5,6,0,3,8,7,9,10,11,12,13,14,15],[16]]
def s29_d_3 : List (List Nat) := [[w221,w13,w10,w5],[w237,w221,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0x0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 2 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w221,w1,w2,w5],[w237,w0,w1,w2,w5],[w221,w2,w10,w5],[w0,w2,w227,w10,w5],[w237,w0,w2,w10,w5],[w255,w0,w1,w2,w5],[w308,w1,w2,w5],[w0,w1,w2,w257,w5],[w209,w1,w2,w5,w61],[w209,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 2) (nx := s29_x_3) (decHints s29_P 26 [0x4742e08104010e01,0x112040304407]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 10 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w15,w0,w1,w2,w5],[w14,w0,w1,w2,w5],[w0,w1,w2,w10,w5],[w0,w2,w10,w5],[w6,w0,w2,w5],[w0,w1,w2,w5,w36],[w31,w0,w1,w2,w5],[w0,w1,w2,w5,w61],[w78,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 10) (nx := s29_x_4) (decHints s29_P 176 [0xe21226116500523,0x16500523110e0123,0xe010e2312202261,0x2020284060500511,0x37430040401012e0,0x101101091001001,0xe013e040b4a1e11e,0x31e042022e01e19,0x2b030e21e01b1413,0x30041e0133b103,0x4011212125b4b0e1,0x401220e13130e140,0x1135e1303]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 9 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 9) (nx := s29_x_5) (decHints s29_P 26 [0x5a95272821265025,0x4b63b62b51b560b]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 1079191527864536826
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s30_B s1_B s1_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s30_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x5e0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 170851307993627740
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,7,[3,1,2,4],false) := mkSlice (w := 1) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s31_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (71777214294589695,5,[1,4,2,0],false) := mkSlice (w := 0) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s31_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (14355442858917939,4,[4,2,0],false) := mkSlice (w := 0) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SliceProp true s31_R s31_T (71776119077928960,4,[1,0,2],false) := mkSlice (w := 16) s31_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SliceProp true s31_R s31_T (17361641481138401520,3,[4,0,3],true) := mkSlice (w := 4) s31_B s4_B s4_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,7,[3,1,2,4],false),(3689348814741910323,7,[0,3,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(1085102592571150095,5,[0,1,4,3],false),(71777214294589695,5,[1,4,2,0],false),(18374966859414961920,5,[0,1,2,4],false),(723401728380766730,4,[1,4,3],false),(14355442858917939,4,[4,2,0],false),(3674993371882992384,4,[0,2,4],false),(3689292520605548544,4,[0,3,2],false),(1080880403494997760,4,[0,1,4],false),(71776119077928960,4,[1,0,2],false),(17361641481138401520,3,[4,0,3],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,1,2)]),(3,[]),(10,[]),(2,[(1,1,2)]),(0,[(0,2,0)]),(1,[(0,2,1)]),(11,[]),(0,[(1,2,0)]),(1,[(1,2,1)]),(0,[(2,2,0)]),(1,[(2,2,1)]),(0,[(3,2,0)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(0,[(3,2,3)]),(1,[(3,2,3)]),(0,[(0,0,3)]),(1,[(0,1,3)]),(0,[(3,0,3)]),(0,[(1,1,2),(1,2,0)]),(2,[(1,1,2),(1,2,3)]),(12,[]),(0,[(1,1,2),(2,2,0)]),(2,[(1,1,2),(2,2,3)]),(0,[(1,1,2),(3,2,3)]),(0,[(1,1,2),(0,4,0)]),(4,[(1,0,2)]),(11,[(1,0,2)]),(0,[(1,1,2),(2,4,0)]),(2,[(1,1,2),(2,4,3)]),(0,[(1,1,2),(3,4,0)]),(0,[(1,1,2),(0,4,3)]),(0,[(1,1,2),(3,4,3)]),(9,[]),(0,[(1,1,2),(0,0,3)]),(1,[(0,2,1),(2,0,4)]),(0,[(0,2,0),(1,1,4)]),(0,[(1,2,0),(0,4,3)]),(1,[(1,2,1),(0,4,3)]),(0,[(2,2,0),(1,4,1)]),(8,[]),(0,[(2,2,0),(3,4,3)]),(0,[(2,2,0),(0,0,3)]),(0,[(0,2,3),(1,1,4)]),(0,[(3,2,3),(0,0,3)]),(1,[(3,2,3),(0,1,3)]),(0,[(0,0,3),(1,2,4)]),(1,[(0,1,3),(1,2,4)]),(0,[(1,1,2),(1,2,0),(0,4,0)]),(0,[(1,1,2),(2,2,0),(0,4,0)]),(0,[(1,1,2),(2,2,0),(0,0,3)]),(7,[]),(5,[(1,1,2),(2,0,4)]),(10,[(2,0,1)]),(0,[(1,1,2),(3,4,3),(3,5,0)]),(0,[(1,1,2),(0,0,3),(1,2,5)]),(6,[(0,0,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,4,6,10,11,12,13,14,15,17,18,19,20,22,25],[0,1,5,7,8,9,16,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,16,64,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,4194304,33554432]
def s31_QM : List Nat := [1,2,32,128,256,512,65536,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 60 60 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[5,9,24,29,3,1,6,2,28,30,62,61,8,43,60,13],[63,65,18,64,66,20,44,17,19,68,69,11,4,10,12,38],[22,25,67,31,34,71,37,72,40,41,42,50,7,54,55,53],[56,36,16,35,70,73,45,49,76,15,78,59,51,52,57,58],[23,26,27,32,33,39,46,47,48,74,75,14,77,79,21,0]]
def s31_d_1 : List (List Nat) := [[w324,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_1 : LevelN true s31_T 1 s31_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 0) rfl rfl (by decide +kernel)
def s31_x_1 := toC16 s31_d_1
theorem s31_n_1 : 1 = s31_d_1.length := rfl
def s31_d_2 : List (List Nat) := [[w325,w10,w102],[w324,w326,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_2 : LevelN true s31_T 2 s31_d_2 := levelStep_fast (nl := 1) (nx := s31_x_1) (decHints s31_P 2 [0x3b3b]) s31_cfg s31_l_1 s31_n_1 rfl (by decide +kernel)
def s31_x_2 := toC16 s31_d_2
theorem s31_n_2 : 2 = s31_d_2.length := rfl
def s31_d_3 : List (List Nat) := [[w325,w10,w5,w43],[w326,w0,w10,w102],[w47,w324,w327,w0],[w284,w222,w10,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 2) (nx := s31_x_2) (decHints s31_P 4 [0xb0b3b3b]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 4 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w326,w0,w10,w5,w43],[w47,w327,w0,w10,w102],[w47,w324,w0,w10,w43],[w328,w284,w10,w5,w43],[w296,w284,w227,w10,w43],[w328,w284,w227,w10,w43],[w324,w327,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 4) (nx := s31_x_3) (decHints s31_P 12 [0x5b3da02da00b0b3b,0xa00f]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 7 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w0,w227,w10,w61,w43],[w0,w242,w10,w5,w61,w43],[w47,w0,w227,w10,w43],[w47,w0,w242,w10,w5,w43],[w47,w327,w0,w10,w5,w43],[w47,w0,w10,w102,w43],[w284,w2,w10,w5,w43],[w284,w2,w227,w10,w43],[w0,w2,w227,w242,w10,w43],[w237,w0,w2,w242,w10,w43],[w0,w2,w329,w10,w43],[w327,w0,w2,w10,w102,w5],[w0,w10,w5,w226,w43],[w324,w0,w2,w10,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 7) (nx := s31_x_4) (decHints s31_P 95 [0x20f002030e010f33,0xb03930033001b020,0xd00302d04d00b303,0xc385b3d000b9a394,0x386b8b935d0e34c4,0x3230f935d34c4c0e,0xf9b0b06d0022323,0xb3a0021e00e20224,0x9]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 14 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[w0,w10,w5,w61,w43],[w47,w0,w10,w5,w43],[w77,w0,w2,w10,w5,w43],[w0,w2,w227,w10,w5,w43],[w0,w2,w227,w10,w43],[w237,w0,w2,w10,w43],[w330,w0,w2,w10,w5,w43],[w0,w2,w242,w10,w5,w43],[w327,w0,w2,w10,w5,w43],[w0,w2,w10,w102,w5,w43],[w167,w1,w2,w5,w43],[w0,w2,w274,w5,w43],[w0,w1,w2,w5,w236,w43],[w0,w315,w2,w5,w43],[w0,w1,w2,w5,w317,w43],[w0,w1,w2,w5,w317],[w47,w0,w1,w2,w102,w43],[w0,w2,w276,w5,w43],[w77,w0,w1,w2,w102,w5],[w0,w1,w2,w5,w226,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 14) (nx := s31_x_5) (decHints s31_P 457 [0x1e5c1e05c2e01e5c,0xf50f0b1e052e03b0,0xc6e01b006cde0250,0xb1e0a01e6c1e01e6,0x21e06b08b60f60f5,0x24e057b650670f44,0xe062020060e07b0,0x800849b3848488,0xa003b0e01b2e051b,0x30322e09663020e0,0x22887c1e80822800,0x201e1ba01b1b02e8,0xe0292eb93930e020,0xe8c228c08c7e01b9,0x2280f2fb1e04b002,0x62802000c0290f44,0xe9c0e0200202092,0xb7d7d505069c49c4,0xbeb22300366225b0,0xe26d228d4422662f,0xb1e28d629d320e01,0x4bc43bc06ac62e28,0x5e0cc300ab06bc03,0x6ac6032ad23006b,0xe01e15e01e4c062e,0x1ea0f5e016e01e17,0x1e11e01ee01e11e0,0xc5001dc4dc4dc1e0,0xe01efcde0ec1ec5e,0xb1e04b4e0fc99fc5,0xbb4bb4bb9e02b992,0x112b2b52b500bb11,0xbb5e01e2b00fe02b,0xe0bdae01e2b7e01e,0x6b02b1bd0011012,0x1eb0f7e02b12b10,0x1e01e600fe01e61e,0x6e01d0fd0fc0fc0f,0xcdcd0011e011e011,0xd50d500cc00d4cd4,0x5e01101012e00]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 20 = s31_d_6.length := rfl
def s31_d_7 : List (List Nat) := [[w0,w2,w10,w5,w43],[w0,w1,w46,w2,w5,w43],[w0,w1,w2,w5,w61,w43],[w47,w0,w1,w2,w5,w43],[w78,w0,w1,w2,w5,w43],[w0,w1,w53,w2,w5,w43],[w77,w0,w1,w2,w5,w43],[w0,w1,w2,w102,w5,w43],[w100,w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 20) (nx := s31_x_6) (decHints s31_P 378 [0xb1c3b01c0e500fe4,0x6b008b5ba1c61c00,0xe1d060fbeb667c9b,0x409d01d04040e01,0x50ac01b0501e1d5e,0xe01e1b1e01b6e050,0xe2c1e019e010e076,0x2c112c42e02c6e01,0xc2e056e03b00c00,0xe0cc04fe00c110c,0xd4b1e03c0e042e07,0xf1e0777e0551e0a,0xc113c5e01e3cf0fe,0x1e04b2e00b04b003,0x12e0dd9e04b114b,0x16e010e050e040e,0x1e15e01e01f0070e,0xe01eedce01e17e0,0x7d0e071177e0ed04,0x71179e0505011f0,0xb40ecb5e013e07ae,0xe152e7b57bcbcb4c,0xcb01ecb0e0111e02,0xba7b0711710010cb,0x13e07117100107b7,0x1edb0710fd11001,0x1e1db140e10dbdb,0xbfbab01e1db11db0,0xe151ab0e10aba,0x110021f100ab3e1,0xe1fd101100dd001,0xe010e012e00e12e0,0x1e31f1ae010e010,0x1e17e01e11e012e,0x1de]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
theorem s31_n_7 : 9 = s31_d_7.length := rfl
def s31_d_8 : List (List Nat) := [[w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 9) (nx := s31_x_7) (decHints s31_P 19 [0xba0b8e53b55de41f,0xeb777c9b776b8b5]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 9 := lowSearch s31_B s31_l_8 (by decide +kernel)

def s32_T : Nat := 9865848474609289450
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s32_B s10_B s10_L (by decide +kernel)
def s32_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,5,6,7,11,15],[0,2,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,32,64,128,2048,32768]
def s32_QM : List Nat := [1,4,16,256,512,1024,4096,8192,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x3e0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 12177356254166821118
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s33_B s10_B s10_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[],[1]],[1,2,3,4,5,6,7,11,13,15],[0,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,16,32,64,128,2048,8192,32768]
def s33_QM : List Nat := [1,256,512,1024,4096,16384]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x2e0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 211109453807616750
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,32,64,128,512]
def s34_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_3 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 12154274953883855020
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := []
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := fun _ h => by cases h
def s35_C : List (Nat × List (Nat × Nat × Nat)) := []
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide)) (by decide +kernel)
def s35_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s35_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := []
def s35_d_3 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 12154369855481249532
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s36_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (3689348814741910323,5,[2,0,3,4],false) := mkSlice (w := 0) s36_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s36_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s36_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s36_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s36_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s36_B s4_B s4_L (by decide +kernel)
def s36_Z : List SliceD := [(1085102592571150095,6,[1,0,3,4],false),(3689348814741910323,5,[2,0,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(6148914691236517205,4,[1,2,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(3674993371882992384,4,[0,2,4],false),(23925738098196565,3,[1,2,4],false),(71776119077928960,3,[0,1,2],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(5,[]),(3,[]),(0,[(1,1,0)]),(4,[]),(0,[(2,1,0)]),(0,[(0,1,2)]),(7,[]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(6,[]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(1,1,0),(0,4,2)]),(0,[(0,1,3),(3,4,2)]),(0,[(1,1,3),(0,2,4)]),(0,[(2,1,3),(3,1,3)]),(0,[(3,0,3),(3,4,2)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,21,23,27,29,31],[0,1,8,16,17,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648]
def s36_QM : List Nat := [1,2,256,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 25 25 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[9,4,2,0,1,3,15,26,25,6,30,8,12,14,27,5],[7,32,10,11,35,36,17,18,19,20,21,23,24,28,29,31],[33,34,13,40,42,43,16,22,37,38,39,41,44,45,46,47]]
def s36_d_4 : List (List Nat) := [[w0,w1,w331,w5,w43],[w132,w1,w332,w2,w5],[w132,w333,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 3 = s36_d_4.length := rfl
def s36_d_5 : List (List Nat) := [[w91,w1,w32,w2,w5,w43],[w132,w1,w32,w2,w5,w43],[w0,w1,w20,w32,w2,w43],[w0,w1,w20,w2,w43],[w0,w1,w334,w2,w5,w43],[w335,w0,w1,w2,w5,w43],[w0,w1,w249,w2,w5,w43],[w33,w132,w1,w2,w5,w43],[w0,w1,w336,w2,w5,w43],[w199,w0,w1,w2,w43],[w132,w0,w1,w2,w5,w43],[w250,w0,w1,w2,w5,w321],[w337,w0,w1,w2,w5,w43],[w0,w1,w2,w338,w43],[w0,w1,w332,w2,w5,w43],[w339,w132,w1,w2,w5],[w0,w1,w340,w2,w5,w43],[w132,w0,w1,w2,w5,w322],[w250,w132,w0,w1,w2,w5],[w319,w0,w1,w2,w5,w43],[w0,w341,w1,w2,w5,w43],[w250,w0,w240,w1,w2,w43],[w0,w240,w1,w2,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 3) (nx := s36_x_4) (decHints s36_P 49 [0x2480eb5eb0021e0,0xecc1e0fbfb100fb0,0xc0e00c073b020700,0x1c01c602611000e0,0x5]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 23 = s36_d_5.length := rfl
def s36_d_6 : List (List Nat) := [[w0,w1,w32,w2,w5,w43],[w33,w0,w1,w2,w5,w43],[w15,w0,w1,w2,w5,w43],[w9,w0,w1,w2,w5,w43],[w91,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w43,w321],[w339,w0,w1,w2,w5,w43],[w132,w0,w1,w2,w5,w43],[w0,w1,w2,w5,w43,w322],[w250,w0,w1,w2,w5,w43],[w0,w1,w2,w102,w5,w43],[w342,w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 23) (nx := s36_x_5) (decHints s36_P 334 [0x4b434b13780e3133,0x93c522522c53b44b,0x25415b431334b5a9,0x5b6b133134c19152,0x1410b43553225b53,0xb0110e20b101912,0xb435530e200b2255,0xe217b7b099021407,0xc31102025257b000,0xc010e211418b4315,0xb11010118b189b16,0xb01b1b09b01011e8,0xb4041b001bdc303a,0xfc2e120202ec1e01,0xe1010121417c131,0x43a0d30e00e7c8c0,0x2b6b711022042b2b,0x9c2b2b8c0101002b,0x1d1019c0661e2bac,0xbc00405030e033bc,0x4bbbb4001a2d13e0,0xacab334d03d0e250,0x200160bb503033bb,0x4cb00203505cb60,0xb030501067e0cb02,0x2205db60021e040d,0x2e0db0]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 12 = s36_d_6.length := rfl
def s36_d_7 : List (List Nat) := [[w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 12) (nx := s36_x_6) (decHints s36_P 30 [0xa3c2c223b1e43783,0xc35c353233e46b4c,0x2ab29b7e46]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 2155781525317804
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s37_B s29_B s29_L (by decide +kernel)
def s37_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[2,3,5,7,11,13,15,16,17,18],[0,1,4,6,8,9,10,12,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [4,8,32,128,2048,8192,32768,65536,131072,262144]
def s37_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 21 21 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,20,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[15,16,17,18,19]]
def s37_d_7 : List (List Nat) := [[w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 35 [0xb0ba91e087654320,0x1e05b4b4b3b3b2b1,0xe10e01009b8b7b6b,0x1e01]) s37_cfg (LevelN_nil true s37_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 8 := lowSearch s37_B s37_l_7 (by decide +kernel)

def s38_T : Nat := 1970264707891186
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s38_B s6_B s6_L (by decide +kernel)
def s38_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[],[2]],[1,4,5,6,7,8,9,10,11,12,13,14,15,17,18],[0,2,3,16,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [2,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144]
def s38_QM : List Nat := [1,4,8,65536,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 21 21 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,20,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[15,16,17,18,19]]
def s38_d_7 : List (List Nat) := [[w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 36 [0xba98776653e04320,0x4b4b3b3b2b3e01b0,0x110e09b8b7b6b5b,0x1e15e]) s38_cfg (LevelN_nil true s38_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 8691630829658366
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s39_B s11_B s11_L (by decide +kernel)
def s39_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[],[0]],[1,2,3,4,5,6,7,13,14,15,17,18,19,20],[0,8,9,10,11,12,16,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [2,4,8,16,32,64,128,8192,16384,32768,131072,262144,524288,1048576]
def s39_QM : List Nat := [1,256,512,1024,2048,4096,65536,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_6 : List (List Nat) := [[w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [0x1dfe0]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T : Nat := 2233256542012841726
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s40_B s8_B s8_L (by decide +kernel)
def s40_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[],[0]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s40_QM : List Nat := [1,256,8192,16384,32768]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0x4e0]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T : Nat := 215327240542289660
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s41_B s40_B s40_L (by decide +kernel)
def s41_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[],[1]],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25],[0,1,8,16,17,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432]
def s41_QM : List Nat := [1,2,256,65536,131072,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_5 : List (List Nat) := [[w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0xae0]) s41_cfg (LevelN_nil true s41_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T : Nat := 201539158568338124
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s42_B s2_B s2_L (by decide +kernel)
def s42_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [4,8,64,128,512]
def s42_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [0xae0]) s42_cfg (LevelN_nil true s42_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 5 := lowSearch s42_B s42_l_4 (by decide +kernel)

def s43_T : Nat := 4216601323698938
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s43_B s42_B s42_L (by decide +kernel)
def s43_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,18,19],[0,2,8,10,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,262144,524288]
def s43_QM : List Nat := [1,4,256,1024,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_5 : List (List Nat) := [[w0,w1,w2,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [0xbe0]) s43_cfg (LevelN_nil true s43_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 6 := lowSearch s43_B s43_l_5 (by decide +kernel)

def s44_T : Nat := 139050760241283566
def s44_R : List Nat := [0,1,2,3]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s44_B s2_B s2_L (by decide +kernel)
def s44_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[],[0]],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [2,4,8,32,64,128,256]
def s44_QM : List Nat := [1,16,512,1024,2048,4096,8192,16384,32768]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0]]
def s44_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 2 [0x8e0]) s44_cfg (LevelN_nil true s44_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 5 := lowSearch s44_B s44_l_4 (by decide +kernel)

def stop_T : Nat := 3679215904354886218
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11),(4,6,22),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,10,[5,3,2,4,1],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,10,[3,4,0,2,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,9,[4,2,5,0,3],false) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,9,[2,5,0,3,1],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,8,[3,5,0,4,2],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,5,0,4,1],false) := mkSlice (w := 4) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18374966859414961920,8,[4,2,0,5,1],false) := mkSlice (w := 8) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446462603027742720,7,[0,5,3,2,1],false) := mkSlice (w := 16) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (264913582878960,7,[3,5,0,1],false) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1085102592571150095,6,[4,0,5,3,1],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (71777214294589695,6,[5,1,0,4,2],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (225176545447116,6,[2,5,0,3],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (868082074056920076,5,[4,0,5,3],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (57421771435671756,5,[5,0,4,2],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14699973487531969536,5,[2,4,0,5],false) := mkSlice (w := 10) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3689292520605548544,5,[3,0,5,2],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17294086455919964160,5,[0,5,4,1],false) := mkSlice (w := 12) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1085086035472220160,5,[0,5,3,1],false) := mkSlice (w := 16) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1095216660735,5,[5,1,0,2],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (280375465148160,5,[2,0,5,1],false) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,10,[5,3,2,4,1],false),(4294967295,10,[3,4,0,2,1],false),(14757395258967641292,9,[4,2,5,0,3],false),(281470681808895,9,[2,5,0,3,1],false),(3689348814741910323,8,[3,5,0,4,2],false),(17361641481138401520,8,[3,5,0,4,1],false),(18374966859414961920,8,[4,2,0,5,1],false),(18446462603027742720,7,[0,5,3,2,1],false),(264913582878960,7,[3,5,0,1],false),(1085102592571150095,6,[4,0,5,3,1],false),(71777214294589695,6,[5,1,0,4,2],false),(225176545447116,6,[2,5,0,3],false),(868082074056920076,5,[4,0,5,3],false),(57421771435671756,5,[5,0,4,2],false),(14699973487531969536,5,[2,4,0,5],false),(3689292520605548544,5,[3,0,5,2],false),(17294086455919964160,5,[0,5,4,1],false),(1085086035472220160,5,[0,5,3,1],false),(1095216660735,5,[5,1,0,2],false),(280375465148160,5,[2,0,5,1],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(0,[(0,4,2)]),(4,[]),(6,[]),(1,[(0,4,3)]),(5,[]),(3,[(0,4,0)]),(8,[]),(0,[(2,4,2)]),(1,[(2,4,3)]),(0,[(0,4,1)]),(1,[(0,4,0)]),(3,[(0,4,3)]),(0,[(2,4,1)]),(1,[(2,4,0)]),(3,[(2,4,3)]),(0,[(2,4,3)]),(1,[(2,4,1)]),(0,[(0,2,1)]),(2,[(0,1,4)]),(1,[(0,3,0)]),(0,[(1,2,1)]),(1,[(1,3,0)]),(0,[(2,2,1)]),(1,[(2,3,0)]),(2,[(2,1,4)]),(0,[(3,2,1)]),(1,[(3,3,0)]),(2,[(3,1,4)]),(0,[(1,2,3)]),(2,[(1,1,0)]),(1,[(1,3,1)]),(0,[(2,2,3)]),(1,[(2,3,1)]),(2,[(2,1,0)]),(0,[(1,1,3)]),(2,[(1,4,0)]),(1,[(1,0,1)]),(0,[(2,1,3)]),(7,[]),(2,[(2,4,0)]),(1,[(2,0,1)]),(0,[(0,4,2),(3,5,1)]),(5,[(3,4,0)]),(3,[(0,4,0),(3,5,3)]),(18,[]),(10,[]),(1,[(0,4,3),(3,5,0)]),(6,[(0,4,1)]),(8,[(3,3,0)]),(0,[(0,4,2),(1,5,3)]),(1,[(0,4,3),(1,5,1)]),(0,[(0,4,2),(0,2,1)]),(4,[(0,4,0)]),(1,[(0,4,3),(0,3,0)]),(0,[(0,4,2),(2,2,1)]),(4,[(2,4,0)]),(1,[(0,4,3),(2,3,0)]),(0,[(0,4,2),(1,1,3)]),(4,[(1,0,3)]),(1,[(0,4,3),(1,0,1)]),(0,[(0,4,2),(2,1,3)]),(4,[(2,0,3)]),(15,[]),(1,[(0,4,3),(2,0,1)]),(0,[(2,4,2),(3,5,1)]),(1,[(2,4,3),(3,5,0)]),(0,[(0,4,1),(3,5,2)]),(5,[(0,4,0)]),(3,[(0,4,3),(3,5,0)]),(17,[]),(9,[]),(1,[(0,4,0),(3,5,3)]),(8,[(0,3,0)]),(6,[(3,4,1)]),(0,[(0,4,1),(1,5,3)]),(6,[(1,4,0)]),(1,[(0,4,0),(1,5,1)]),(0,[(0,4,1),(0,2,1)]),(1,[(0,4,0),(0,3,0)]),(3,[(0,4,3),(0,0,3)]),(0,[(0,4,1),(3,2,1)]),(4,[(3,4,0)]),(3,[(0,4,3),(3,0,3)]),(1,[(0,4,0),(3,3,0)]),(0,[(0,4,1),(1,2,3)]),(4,[(1,4,3)]),(1,[(0,4,0),(1,3,1)]),(0,[(0,4,1),(2,2,3)]),(4,[(2,4,3)]),(7,[(0,4,2)]),(6,[(2,1,0)]),(1,[(0,4,0),(2,3,1)]),(0,[(0,4,1),(2,1,3)]),(1,[(0,4,0),(2,0,1)]),(0,[(2,4,1),(3,5,2)]),(3,[(2,4,3),(3,5,0)]),(16,[]),(1,[(2,4,0),(3,5,3)]),(5,[(2,4,0)]),(8,[(2,3,0)]),(0,[(2,4,1),(1,5,3)]),(1,[(2,4,0),(1,5,1)]),(0,[(2,4,1),(1,2,3)]),(1,[(2,4,0),(1,3,1)]),(6,[(1,1,0)]),(0,[(2,4,1),(2,2,3)]),(1,[(2,4,0),(2,3,1)]),(0,[(2,4,3),(3,5,2)]),(2,[(0,0,1)]),(11,[]),(1,[(2,4,1),(3,5,3)]),(0,[(2,4,3),(3,5,1)]),(6,[(2,4,0)]),(3,[(3,4,3)]),(1,[(2,4,1),(3,5,0)]),(2,[(0,0,4)]),(0,[(2,4,3),(0,2,1)]),(1,[(2,4,1),(0,3,0)]),(0,[(2,4,3),(2,2,1)]),(1,[(2,4,1),(2,3,0)]),(0,[(0,2,1),(0,4,5)]),(1,[(0,3,0),(0,4,5)]),(3,[(0,0,3),(0,4,5)]),(0,[(0,2,1),(2,4,5)]),(12,[]),(1,[(0,3,0),(2,4,5)]),(6,[(2,4,1)]),(3,[(0,0,3),(2,4,5)]),(0,[(0,2,1),(1,5,3)]),(2,[(0,1,4),(1,5,0)]),(7,[(0,3,2)]),(1,[(0,3,0),(1,5,1)]),(0,[(0,2,1),(2,5,3)]),(2,[(0,1,4),(2,5,0)]),(1,[(0,3,0),(2,5,1)]),(0,[(0,2,1),(2,1,3)]),(1,[(0,3,0),(2,0,1)]),(0,[(1,2,1),(0,4,5)]),(0,[(1,2,1),(2,5,3)]),(1,[(1,3,0),(2,5,1)]),(0,[(2,2,1),(1,5,3)]),(1,[(2,3,0),(1,5,1)]),(0,[(1,2,3),(0,1,5)]),(2,[(1,1,0),(0,4,5)]),(13,[]),(1,[(1,3,1),(0,0,5)]),(0,[(2,2,3),(2,1,3)]),(1,[(2,3,1),(2,0,1)]),(2,[(2,1,0),(2,4,0)]),(0,[(1,1,3),(0,2,5)]),(2,[(1,4,0),(0,1,5)]),(1,[(1,0,1),(0,3,5)]),(0,[(2,1,3),(3,5,4)]),(19,[]),(1,[(2,0,1),(3,5,4)]),(6,[(0,0,4)]),(0,[(2,1,3),(3,5,2)]),(2,[(2,4,0),(3,5,1)]),(1,[(2,0,1),(3,5,3)]),(6,[(0,0,1)]),(0,[(0,4,2),(3,5,1),(0,2,1)]),(1,[(0,4,3),(3,5,0),(0,3,0)]),(0,[(0,4,2),(3,5,1),(2,2,1)]),(3,[(0,4,0),(3,5,3),(2,0,3)]),(1,[(0,4,3),(3,5,0),(2,3,0)]),(0,[(0,4,2),(3,5,1),(1,1,3)]),(1,[(0,4,3),(3,5,0),(1,0,1)]),(2,[(3,1,4),(1,4,0)]),(0,[(0,4,2),(3,5,1),(2,1,3)]),(1,[(0,4,3),(3,5,0),(2,0,1)]),(0,[(0,4,2),(1,5,3),(0,1,6)]),(1,[(0,4,3),(1,5,1),(0,0,6)]),(0,[(0,4,2),(1,1,3),(3,5,6)]),(2,[(1,4,0),(3,1,5)]),(1,[(0,4,3),(1,0,1),(3,5,6)]),(0,[(0,4,2),(2,1,3),(1,6,5)]),(2,[(2,4,0),(1,5,1)]),(5,[(2,0,3),(1,5,4)]),(3,[(0,4,0),(1,3,5)]),(1,[(0,4,3),(2,0,1),(1,6,5)]),(8,[(1,0,3)]),(6,[(0,4,1),(2,0,5)]),(0,[(0,4,2),(2,1,3),(3,6,2)]),(1,[(0,4,3),(2,0,1),(3,6,3)]),(4,[(2,0,3),(3,5,4)]),(0,[(0,4,1),(3,5,2),(0,2,1)]),(1,[(0,4,0),(3,5,3),(0,3,0)]),(14,[]),(0,[(0,4,1),(3,5,2),(3,2,1)]),(1,[(0,4,0),(3,5,3),(3,3,0)]),(3,[(0,4,3),(3,5,0),(3,0,3)]),(2,[(3,4,1),(3,1,4)]),(0,[(0,4,1),(1,5,3),(0,2,6)]),(1,[(0,4,0),(1,5,1),(0,3,6)]),(6,[(1,4,0),(0,1,5)]),(0,[(0,4,1),(1,2,3),(3,5,6)]),(2,[(1,1,0),(3,4,5)]),(1,[(0,4,0),(1,3,1),(3,5,6)]),(0,[(0,4,1),(1,2,3),(0,1,6)]),(1,[(0,4,0),(1,3,1),(0,0,6)]),(0,[(0,4,1),(2,1,3),(3,6,2)]),(1,[(0,4,0),(2,0,1),(3,6,3)]),(3,[(0,4,3),(3,3,0)]),(0,[(2,4,1),(1,5,3),(0,2,6)]),(4,[(0,4,3)]),(1,[(2,4,0),(1,5,1),(0,3,6)]),(0,[(2,4,1),(1,2,3),(3,5,6)]),(1,[(2,4,0),(1,3,1),(3,5,6)]),(0,[(2,4,1),(1,2,3),(0,1,6)]),(4,[(1,4,3),(0,0,5)]),(3,[(2,4,3),(0,3,0)]),(1,[(2,4,0),(1,3,1),(0,0,6)]),(0,[(2,4,3),(3,5,2),(3,6,1)]),(1,[(2,4,1),(3,5,3),(3,6,0)]),(2,[(0,0,1),(3,5,4)]),(3,[(3,4,0),(3,5,3)]),(0,[(2,4,3),(3,5,1),(2,2,6)]),(1,[(2,4,1),(3,5,0),(2,3,6)]),(3,[(3,4,3),(2,0,5)]),(0,[(0,2,1),(2,5,3),(3,6,2)]),(1,[(0,3,0),(2,5,1),(3,6,3)]),(0,[(0,4,2),(3,5,1),(2,2,1),(1,7,6)]),(4,[(2,4,0),(1,5,0)]),(7,[(0,4,3),(3,5,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,6,9,13,14,17,19,24,25,26,29,32,33,34,35,36,38,40,41,44,45,48,49,50,51,56,57,60,61],[0,2,4,5,7,8,10,11,12,15,16,18,20,21,22,23,27,28,30,31,37,39,42,43,46,47,52,53,54,55,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,64,512,8192,16384,131072,524288,16777216,33554432,67108864,536870912,4294967296,8589934592,17179869184,34359738368,68719476736,274877906944,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,4,16,32,128,256,1024,2048,4096,32768,65536,262144,1048576,2097152,4194304,8388608,134217728,268435456,1073741824,2147483648,137438953472,549755813888,4398046511104,8796093022208,70368744177664,140737488355328,4503599627370496,9007199254740992,18014398509481984,36028797018963968,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 228 228 17179869183 30 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,68719476740,17592186045440,4503599627632640,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[10,5,49,42,6,1,74,51,71,56,65,22,3,0,15,102],[59,92,2,18,33,37,28,31,21,161,23,50,47,160,70,75],[162,89,66,41,44,94,132,135,147,72,76,45,43,85,8,58],[91,95,136,138,128,99,55,27,115,52,26,40,73,29,34,107],[20,133,64,84,88,35,96,106,110,113,116,120,125,137,228,126],[182,83,38,82,32,36,98,108,109,111,122,146,156,158,170,186],[192,193,196,207,211,214,216,217,230,231,61,39,63,67,68,236],[237,81,30,90,240,97,118,123,129,131,139,149,153,14,19,24],[166,169,176,177,178,179,180,183,197,199,200,201,204,205,210,212],[215,218,220,221,223,46,229,232,57,60,233,235,238,80,87,239],[241,101,103,244,17,117,121,124,247,155,4,7,11,168,174,175],[181,187,188,206,209,148,222,234,69,78,86,93,100,104,245,114],[127,130,140,142,150,151,9,13,16,255,25,225,164,48,172,184],[189,190,191,154,202,203,219,224,53,54,62,242,105,243,246,119],[134,141,144,145,152,157,163,12,248,249,256,261,226,227,165,167],[171,173,185,194,195,198,208,213,77,79,112,143,159,250,251,252],[253,254,257,258,259,260,262,263,264,265]]
def stop_d_7 : List (List Nat) := [[w154,w343,w0,w1,w2,w43,w344]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 19 [0x11bf09f09f622762,0x9f0c0c2bf2bf0e17,0x1e0]) stop_cfg (LevelN_nil true stop_T 6) rfl rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1 = stop_d_7.length := rfl
def stop_d_8 : List (List Nat) := [[w154,w0,w1,w46,w2,w43,w344],[w47,w154,w0,w1,w2,w43,w344],[w154,w0,w1,w2,w43,w345,w344],[w342,w154,w0,w1,w2,w43,w344],[w0,w1,w2,w346,w5,w43,w344],[w347,w0,w1,w2,w5,w43,w344],[w0,w348,w1,w2,w5,w43,w344],[w0,w150,w1,w349,w5,w43,w344],[w28,w0,w1,w46,w5,w43,w344],[w78,w28,w0,w1,w5,w43,w344],[w0,w1,w350,w2,w5,w43,w344],[w351,w0,w1,w2,w5,w43,w344],[w0,w11,w1,w2,w352,w43,w344],[w0,w11,w1,w349,w2,w5,w43,w344],[w0,w1,w353,w2,w5,w43,w344],[w0,w1,w2,w5,w354,w43,w344],[w30,w0,w1,w2,w352,w43,w344],[w355,w0,w1,w2,w5,w43,w344],[w356,w0,w1,w2,w5,w43,w344],[w0,w1,w46,w349,w5,w43,w344]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 1) (nx := stop_x_7) (decHints stop_P 1254 [0x22919020013e91e2,0xe219f221e97e2020,0x91929199e19f1e60,0xe60c5e2ed22722be,0x54f7731f871e3bf5,0x7ed7792210e711e7,0x727254f254f20c5e,0x7f24bf2ed2702072,0xe54f1e61e5b27f22,0xf21e27f5e68e5b79,0x27272727264f264,0x232f2729f701c21c,0x4e64f2e7be64f32f,0xe32f7177174e5bf7,0x21e32f1e7671e1c1,0x221e70c73e32f0e,0x211e239f22021201,0x20c2e272264e210e,0x39f1ea1e202e20ae,0x6bf1ced1e1c9eade,0x2b237f0e25e37f5e,0x20edc5e37f2e33e2,0x47f1e31e20212021,0x1f31e2026200e21e,0x31301e31e47f1e34,0xe31b0e247f0e2031,0xe74f2b74f1e31e23,0x84f074747084f2b2,0xc170707175707075,0x1b94f01c31c31c01,0xf1e75e74f1b2e94f,0x84f1e70e84f79e74,0x4f1e1c1e71e94f1e,0xf2ba4f1e1c5e71e9,0xf1eaa4fa4f2b0ea4,0x4f0a3a3a0a02fea4,0xa5b4f057f0b4f5b,0x4a451f0a051f1a1a,0xea1b2ec4f1bc4f0a,0x7bf57f49f5eab4f6,0x4f51f49f1e51f57f,0xc4f51fa51f51f1ec,0x61e42f0e642f665e,0xf0e042f001e42f1e,0x5636335660e03e42,0xe667f663e022e626,0x1eeb77feb51e652,0x1e01e65e01e67f1e,0x221e91e61e01e67f,0x6220208221202001,0x59f4e259f221e95e,0xe25e93e210e2129e,0x9f221e69f8e269f6,0xe210e211e252f227,0x652f652f60e262f6,0x8bf6fc62020220e8,0x1e21e52f62f662f6,0x62f1e9bf1e29e52f,0x61e72f1e62f5e21e,0x1e72f3e62b672f0e,0x61606164e72f2e3,0x4f1e30e89f72f1e6,0x3260606260e31ed,0xb0e6d4f0e6031313,0x31e63e30e6abf661,0x4f1e31ed4f1e341f,0x4f2b2ee4f2be4f3d,0x180808181808081f,0x3ec0ec2808082f4f,0x2e05f1b05f0ec3ec,0x8dee4f1e81ee4f1b,0xe05ff4fec4ef4f2e,0x1e25e05f1eec9e81,0x9e99f1e21e83e99f,0x2001e2020224b22,0x25223e82e23231e2,0x3ea9fdc61f1edc2e,0xf21ea9f5e27e81e2,0x15f3c15f15f22c15,0x9d2001eb24e15f3c,0x200e200212179f,0xf15c225f20230226,0x7f77feb5eb515177,0x25f87feb0e20eeb7,0xf4c84482440e225f,0xf87f87f224c25f25,0xe61e82f87f225f25,0x31e82f3e62b682f0,0x6061606164e82f2e,0xebeb82febbbfeb1e,0x646060e31e97f1e3,0x7f0e603131303064,0x31e63e31e61b0e69,0xb1e35f1e31e97f1e,0xb0e35f2b2e35f1e4,0xdc6cdc1e4bbe35f2,0x4b14b04b10edc4b,0x4b12e4b1e92f1edc,0xb44b08e4b04b14b0,0xad1e92f1ead4dc04,0xf1b92f0ad3ad3ad0,0x1e45f1e92f1b2e92,0xcbf4b04b04b4b0e2,0xa2f3a2fa2fa7fcbf,0x4b1e45f1e55fa2f3,0xb9e45f245f45f21e,0xf1edc524b5dc21e4,0xf27e4b24b4b21e55,0x2e55f255f2a2f2a2,0x202122b0e2b2f0e2,0x201e212020212120,0x1b0e2c2f0e200e23,0x1e26b2fb2f61eb2f,0xf22665f65f69eb2f,0x5fb2f65f65f0e265,0x6b9f6261e21ec2f6,0x2f5e2c2f6c2f6b9f,0x62b0e675f0e61ec,0x12060611e2064646,0xe685f0e606363606,0x20e675f661e5b1b0,0x21e69e75f275f75f,0x62266225e5b25b5b,0x7f20e685f66b7f2e,0xf2e85f285f2b7f2b,0x21e60e295f221e95,0x23e95f0e095f001e,0x9f1e01e21e629d1e,0x2c9f222e02be01ec,0xe01e21e01e69e00e,0x1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 20 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w154,w0,w1,w2,w5,w43,w344],[w0,w1,w2,w5,w43,w357,w344],[w0,w150,w1,w46,w2,w5,w43,w344],[w47,w0,w150,w1,w2,w5,w43,w344],[w0,w150,w1,w2,w5,w43,w345,w344],[w342,w0,w150,w1,w2,w5,w43,w344],[w0,w1,w2,w65,w5,w43,w344],[w28,w0,w1,w2,w5,w43,w344],[w0,w1,w2,w5,w43,w358,w344],[w0,w11,w1,w46,w2,w5,w43,w344],[w78,w0,w11,w1,w2,w5,w43,w344],[w0,w11,w1,w2,w5,w43,w359,w344],[w360,w0,w11,w1,w2,w5,w43,w344],[w342,w0,w11,w1,w2,w5,w43,w344],[w0,w1,w133,w2,w5,w43,w344],[w0,w1,w2,w5,w43,w361,w344],[w30,w0,w1,w2,w5,w43,w359,w344],[w360,w30,w0,w1,w2,w5,w43,w344],[w0,w1,w362,w2,w5,w43,w344],[w0,w1,w2,w363,w5,w43,w344],[w323,w0,w1,w46,w2,w5,w43,w344],[w323,w47,w0,w1,w2,w5,w43,w344],[w0,w203,w1,w46,w2,w5,w43,w344],[w108,w0,w1,w46,w2,w5,w43,w344],[w0,w1,w46,w2,w5,w43,w364,w344],[w0,w1,w2,w5,w43,w364,w344],[w365,w0,w1,w46,w2,w5,w43,w344],[w365,w0,w1,w2,w5,w43,w344],[w342,w0,w1,w46,w2,w5,w43,w344],[w0,w110,w2,w5,w43,w344],[w282,w0,w1,w2,w5,w344],[w0,w1,w2,w5,w43,w366,w344],[w0,w1,w2,w352,w5,w43,w344],[w360,w342,w0,w1,w2,w5,w344],[w0,w1,w367,w2,w5,w43,w344],[w342,w0,w368,w1,w2,w5,w43,w344],[w342,w0,w1,w349,w2,w5,w43,w344],[w0,w1,w349,w2,w5,w43,w344]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 20) (nx := stop_x_8) (decHints stop_P 3090 [0x5151012b2e0d2b0d,0x15cb0cb0a5f5cb01,0xc01c32329f01c0e,0x4fe0d1e11b2e0c1b,0x5f7a5f31f200fe10,0xe0ca5feda5f1ccbb,0xe0c1ce2f2d2f71c1,0x3001ed9f1e01e17,0x4ed9f32b0e32b30e,0x16e011e09b2e11e0,0xe343c5f308fe01e,0x31b31e01001ee9f4,0xebddbbd1b3e9f0e,0xbd0dbd1e0bbdbddb,0x1ebd1e0bdbd0d0e,0x10b0e03ebd0e0bd0,0xb50b14195450b10b,0x4944990b0b00b050,0xd5f9fb95e031f299,0xb50b50b10bfb0e9,0xb90b0b3e050b191,0x5f9e0701e0b1e01e,0xe071e00c2ed5f0cd,0xe4d0d4d1e01ed5fb,0xbb55bbbb114bb0d2,0xbbbb1bb115b5b554,0x9e070115bbb5bb55,0xfd4d0c2ee5f0ce5f,0xe01ebb4d4dfd0e4d,0x3e4d0e04d002e4d2,0xb4bb441e5b0bb1e0,0x5bcd5b5e0b5f75b5,0xbbbb3e0cd0e5be5f,0x701ebb1e01ebb5b,0x2f1e01e72e0e5fde,0xef2f71f0ef2f71ff,0x70e0f2f001e71e03,0x1e04ef2f70d0e70d,0x7f9f747441e7003f,0x17447717175e0d2f,0xf13ff5f7f9f714,0xe703f3e000f2e13f,0x5757175717171e03,0xe72e0706fe01e13f,0x70c70e013f007001,0xe70f0d70f7713f0e,0x3ac7fa7ca113a0d2,0xe01a5a5a1a11aa3a,0xc23f071e006f07c6,0xa70fa8ca0c2e23f0,0x70f7770f1e03ea8c,0x1e03e70f0e070f00,0xe2f2aa4744a7aa0a,0xe09c0ea23f0ea5e0,0x1ea1e01da770ea3,0xe0723f723f0e07ee,0xe33f2b33f1e01e11,0xe033f003e33f2b0,0xe11e0be13e03e33f,0x2ed7f1bd7f0ffe01,0xb3c1e01ed7f1e01b,0x2e10100e12b2e3c2,0xf0ec5bb0bb085bb,0xb2e4c1b4c0ec3631,0x600fe104fe3c1e11,0xcfc8ec53f8bb843f,0xcec10fdbfec3e4ce,0x7f2e35ee7f1e15e4,0x14ee7f32b0e32b3e,0xebf10f1e100e10ee,0xe30316f2e3fcebf,0x30352e33b31e26f0,0x6f1e30e11e26f035,0xdb93326f0e31b332,0x3f92e0b99db963f9,0x43e63f3c0e63f3c6,0x10b10b0e4ae63f2e,0xb50b50b00190050b,0x443f6990900990b0,0xe900e910f90940b,0xb50b10bfb0e981f,0x1e0b90b50b1910b5,0x40b92e0b92e0b3e4,0x1f227c23b61f481e,0x44c2e81f4c81f3b6,0xe81f61ffc861f83e,0xe81f481f5e461f41,0xcb3c2e80f3c80f1,0xd2d050cb55cbcb01,0xb5cb55cbcb1cb112,0x83bf7f481e4112dc,0x6f4c36f3bf7f88fc,0xe80f20f80f4c2e3,0x80f2ecb80f80f20f,0xe2d0e49e80f1e42e,0xb453f82d2d0cb001,0xd00e2dfc2d0f7f4c,0xdcb73f0e2d36f0e2,0xcb2d2ecb3e41ecb2,0xe45e83e484cb2d2e,0xe90f91f90f1e36f5,0xe90f1e85e90f91f0,0xb4e90f83c0e83c87,0xe9b880800e89b6c9,0x81803b33b33b03b0,0x46f86c8001800881,0xe830f2e83f30f83f,0x89b3b3e9b6c1e9b3,0xf1e9b58581858181,0x1e3b8e83b3e89b83,0x3f4840e84893f828,0xe84c81e3b83b81e8,0x3c2e5d3c5d8883f0,0x6b36b06b06b1136b,0xb5ab116bab0106b3,0x208f0e3b1ab55aba,0xc6d0e8fcfc4ac4ac,0xe5da0f5d4c2e6d4,0xb3b2e5d886e5da0f,0xb6bab3e5d0e3b5d3,0xeabfc6b08086b6ba,0xf6d03b33b33b03b0,0xb886baba1f2e6da1,0xeab3e3babab6b3ea,0x83b3b8ac8fcab6d1,0x7c1e3b86d86d3b1e,0xe3b6d3b3b1e6d3b,0x133b3c2eb0f3cb0f,0xb0103b553a0503b1,0x8f11aa5a551da13,0x43b456f2808f8fc2,0xea4c2ea3f4ca3f1e,0xeab0f1ea8cab0f0,0xbb0f3b3b1e41eb0f,0xa00ea0e43eb0f0e3,0x33a3b03b4a410fa0,0xaa3f0ea003b3b33b,0xb0ea3e41d2ea9c0e,0xe3b1e40eaa3f2ea3,0x6e43b41ea3f3b7c1,0xeb1f2bb1f1e11e3b,0x9eb1f1e43eb1f2b0,0x48e148e100e100e1,0xad36318f0ad02e40,0x3e41b2e66f1b66f0,0xe41e66fad76f4bad,0xe41e28f1e11e66f5,0x28f2e32b328f2e31,0xe100e106e146e14e,0x3030af2e38b31e41,0xe404e41e1af00e,0xaf0e31b2e30e13e4,0xf2ec0f90fc0f331,0x6c06c00e6c86c9b9,0xb38b38b08b0e9b4b,0x6c006c6c16c16c08,0xf40f2af4b6c6c001,0xf1e9b30f2e40f30,0xfb1f0ec0fb1fcec,0x9b17e9b6c2e9b5ec,0xb1e4b1e9b59b19b5,0x8b1e40f2e8b4b1e8,0xb44b86f4bc1f4b1e,0xab8b1e40f44b40e4,0xe40f96f40f1e8b4b,0xb36b06b06b1136b3,0xd1fc0fd1f0106b36,0xab5ab5ab1abc0f2e,0xcac4ac40eac0e8b1,0xd0f40fd0f9b4b8ba,0x6bd1f6b5d6b40f2e,0xb00e6b3b6bab5d0e,0x6b06b0eab76f6b06,0xe6b006b6b36b336b,0x1f1e6b6d0e6bd0f0,0x1f0e8bd1f8b8b5ed,0xbac5e6bab7e6b3ed,0xf0e8b4b0e8b4bac4,0xbac1e8b4bd0f4bd0,0xe8bd0f8b8b1ed0f8,0x2b0ee1f2be1f1e10,0x1ee1f1e0e1fe1f,0x16e03ee1f0e0e1f,0x101e11e0fbf2e11e,0x8fe0f464e0fe0f60,0x1b2e48f1b48f5e03,0x1e11e01e48f00fe0,0x4edd2b0edd2b2edd,0xe102e15edd3dd3,0x3afe0f0ede0f2de1,0x3a6fedf0ff0f20ed,0x4af0e11eb3fa6f3,0xb3f1bb3f0a6f5353,0xb3fa6f1e34af1b2e,0xe901f0e93b3f32e,0xf18f9919190e0db,0xe95e0e0f6991919e,0xb6f0e900b0294940,0x1fdd01f1e0bfb0e9,0x1f1e001f01fdd0e0,0x3e01f0e001f001e0,0xb1e050b10b50b10b,0xb0e00b0e01e0b90,0xe03010f4e0f0f01e,0x50f2eb6f50fb6f3,0x1e01eb6fbe0f0f1e,0xbe0ff0f5b5b1415b,0xb4d5b445b5b15b15,0xe5b8e04d0e5bf1f5,0x5b05b0f0f5b45b40,0xddf1fcd0e5bc3f0e,0x55bb5b15bdd2ef1f,0x9e0f0f0115b5b55b,0x5b50f2ec3f50fc3f,0xf1f002ef1f2e01e,0xbb2e5b1e03ef1f0e,0xf0f01e5b0e05b0e0,0xe01ec3f2e0c3fae0,0x1e0b99db9c6f0e91,0xf77c6fc6f886ec6f,0xf69951e0b90baec6,0xe910f90931f29943,0xe0bfb0e911f0e900,0xe7ae0b880e0b1912,0xf667c641f41f0e80,0x80e7885e11f41f41,0x811f811f8fc841f8,0x1f711f711f72741f,0xbdb0e958f0e91e1,0xb00b00b4951e0b9,0xd90900b40b40b094,0xfb0e9d3f0e900e99,0x58f4b4b6e58f1e0b,0x2e0b94e0b1910bee,0xe4b5b68f68f9e0b9,0x3f9d67c9de3fe3f0,0x68f4b4b5ed3fe3fe,0x4b76f4be3f4b4b0e,0x68fe3f4bd3f4bd3f,0x1e09ebc5ed3fe3f2,0xcdbbc0e0bc001ebc,0xf60f7c65ebcdb0eb,0x21e060f60f7c9d60,0x10f1e060fc1f60f,0x60f95af0b60f918f,0x3066e0c1f01ecc0b,0xfe0c1f1e05ecc3e0,0xc006001ecc6e0206,0x1ebc3eccfbcc0e0c,0x2b30e03001ebc1e0,0xf60f7c1e04ebc2e3,0x135313031e060fc1,0xc6e0308fe01ecc53,0x31b30e03003001ec,0xbc2e7dbc7d33cc0e,0x960b21f0b21f95af,0xc8d062e0d6f062e0,0x7d1e09e7dcc2e8dc,0xf663e7d0e07d001e,0xe021f21f9d621f21,0xe8d1e021fac21f21,0xe61e03064e0ac01,0x8dbe061e08d0e68d,0x32b0e37d0e31e01e,0xe3032e0301353531,0xd1e01e7d1b0e38d0,0x1e03e7d0e03001e7,0xe01e8d1e02ac21f2,0x3f2bc21e08d28d2d,0x920b20b292bc0e2f,0x2041e0d6f0207fe0,0x1ef3fcc0e278f2cc,0xe41e0228c2f3f0e2,0xa23ef3f0e0f3f001,0x1e01e41e022a21d2,0x3e03024e0401e78f,0x41e09c0e278f0e2,0x1e11e01e40e04ce,0x6af0e06af001e41e,0xe01e11e01e11e03e,0x88fee088f5e01e4d,0x1e03e88f1e41e01e,0xaf1e45e01e0cf1e4,0x30e03001e41e01e7,0x1e41e04e7af2e32b,0x1e8af531353131e0,0x4001e48e0406fe0,0x2f338af0e31b31e,0x22b0e02f2b21e01e,0x2f00202f02f202f,0x5dc121e03e02f0e0,0xfc1fdc93f2521a7f,0x11fe01e04f1e0286,0x4f04f204f04f1b2,0x7e004f204f23e01b,0x8f333e04ae033e04,0xa8f330e035e04e39,0x7e98f1e01e98f0e3,0xa8f9afac9af7c1e0,0x61e14f1ea8f5e01e,0x1e014f62b0e14f2b,0x3e14f0e014f001e4,0xe41e05619d589f16,0xb6ee0401ee6f1e01,0x1be6fe6f6e6fe6f1,0x6f001e404ce041e0,0x12f0e312f0e30e0e,0x76f4e3a311335a33,0x22f3e38b33aaf0e3,0xa8ca12f0ea22f0e3,0x3212f12f21e12f3e,0xea0e33e12f8b2e,0x30a4a4a0aa7fa0a,0xc0ea22f0ea034343,0xf1cf21ea3e326ea9,0xe31e22f1e38b321c,0xc4e322f222f238b2,0xaf0e3eb0e32c0e32,0xc0e3037e03032e0a,0xe2c8c2e2c5c0e35,0x2c2c22c2e02c2c8c,0xeba7c3e2c0e03002,0x21e07c01deba7c1d,0x301e5c1e02bafeb,0xc2e5c9c5c00403de,0x31e05c2e038e0209,0x1e2c1e05c25c20e0,0xc2e02c62b0e2c2b6,0x163e2c0e02c002e2,0xf1e006f05619d5eb,0x1e5c1e0ebbafeb56,0xc5c65c5c1b6ee030,0xc2e05cbe0d6f01b5,0x1e01e5]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 38 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w150,w1,w2,w5,w43,w344],[w6,w0,w1,w2,w5,w43,w344],[w0,w11,w1,w2,w5,w43,w344],[w30,w0,w1,w2,w5,w43,w344],[w323,w0,w1,w2,w5,w43,w344],[w0,w1,w46,w2,w5,w43,w344],[w0,w1,w2,w5,w61,w43,w344],[w47,w0,w1,w2,w5,w43,w344],[w78,w0,w1,w2,w5,w43,w344],[w0,w1,w2,w5,w43,w359,w344],[w360,w0,w1,w2,w5,w43,w344],[w0,w1,w2,w5,w43,w345,w344],[w342,w0,w1,w2,w5,w43,w344]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 38) (nx := stop_x_9) (decHints stop_P 876 [0xff6f2b0ef6f2bf6f,0xe51502fef6f1e5f6,0xf17b131f0e140e11,0xe107f11b17b0e1b5,0x2f9e510e511e51b0,0x3d03db8f3de2f3dd,0xc5fb8f3d07f3d07f,0xf12b15e07fb8ff5f,0x40e11e5152b0e117,0x17b0e100e1c7f0e1,0xe3d1e51b0e1caf0e,0x7f0e017f001e17f1,0xf1e09e3dee5153e1,0x2b1c8f0e11e01eca,0xc8f442ec8f12e511,0x6f0e13d0e1515ae,0xe100e143f0e10e5,0xe515e5151b0e124f,0xb16f4453f512e513,0x3b1e24f3b93f46f3,0x24f424f424f456f4,0x5152b0e1d8f0e11e,0xe10e50af0e13d0e1,0xe196f0e100e12af0,0x8f1e41ed8f1e51b0,0xf8b1e4ae512e59ed,0xf5e41e96f8b38f86,0x52b0e134f0e11e96,0xe13af0e13d0e151,0x50f0e10e5d6f0e14,0x34f0034f1e51b0e1,0x34f7b07b34f7b02e,0xdaf6e512e512e53e,0x50f050f2e0eaf0,0x7b07b01e50f07b7b,0xedb2b0edb2b2edb,0xedb0db44dbdb00,0xb13cf50b12cf4edb,0xb4453f0b00d2f50,0x40bfb0bfb0daf0b0,0x8f6cf5cf4cf2e00e,0x4001b2efb1bfb00e,0xfaf400fb0fb3e00e,0x44ffb0fb04fb4fb0,0xe02b01e444f2e01e,0xe44f0e044f0044f2,0x507cf0101e41e03,0x4001ef8f1e050501,0x1e42e0400f8fce0,0x1b0e08cf2e07b0e,0xe4fd0e43e0f8f0e,0xe0db44145454142b,0xe4cd0e400449cf42,0x4fdfd0fd02efd1b0,0xe2f4efd00efd01e,0xecd0eafbb01e4bb0,0xecd0cd1e041e0441,0xcd0cd01e4044000,0xe050e02b0e020f0e,0xe073f8e0db2e010,0xf4420f1e01e20f1b,0x3e20f0e020f0020,0xe73f1e0cb4416f1e,0x473f473f9e043e01,0x1e91f1e01e91f1e0,0x91f2e02b1e091f00,0x9b86f9b46f1e04e,0xb30f9b30f52e012e,0x30f42e0acf05fe09,0xe030f0e01b5e01e,0x50e010e0a0f0e02b,0x1b3e040e0e8f3e0,0xf1e01ea0f00a1f0e,0xea0f0e0a0f001ea0,0xe0ab38fab93f1e03,0xf00bf01fe01ea1f1,0xe71f0e0a1f001ea1,0xb71f7b01e471f002,0xf4e71f2e42b47b07,0x7b7b01e403f00c5,0xf03f00f54145414,0xbcf42e040403f0,0x4040000f000f0044,0xf7b047b2e42e04,0x4400f0e41b47b7b0,0x351d132b2e8c2b8c,0xfdcf1e0e8f31ccf5,0x39c9c1b30e40e0ec,0x8c8c002e8c1b9c9c,0x8c7b07b8c7b08c44,0x1d4456f1d00f5f3e,0xaf1d9c1d9c07b7b0,0x9c00bf007b0040f,0x49c49c040440e09c,0x7b07b0]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 13 = stop_d_10.length := rfl
def stop_d_11 : List (List Nat) := [[w0,w1,w2,w5,w43,w344]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 13) (nx := stop_x_10) (decHints stop_P 38 [0x2f5b5f531f06fe2b,0x51b5c5f57b5e2f5d,0xb43f06fc7ff5f51b,0xf7b1e1b7b16f53f7,0xb1b7b1e1b7b93f46,0x1b7]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)
def T_raw : Nat := 3679215904354886218
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [1, 15]⟩, ⟨.not, [17]⟩, ⟨.and, [18, 16]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 1) (p1 := 5) (p2 := 13) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127833__k14

theorem PEqualNP.Outside.V_meta_127833__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3679215904354886218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3679215904354886218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127833__k14.upper, PEqualNP.Outside.V_meta_127833__k14.lower⟩
