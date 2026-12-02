import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127805__k14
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
def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xc0c0c0c0c0c0c0c,0x3030303030303030,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8],[0x3232323232323232,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 15 [0x1319213092130433,0x5930491323913292,0x2653017930691301,0x302a930299308923,410190521]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := stepQ (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_P_3 : List (List Nat) := [[9,14,0,1,2,3,4,5,6]]
def s0_d_3 : List (List Nat) := decS s0_W 12 [0x21c940421402134,0x214021e94021d94,0xa140216402154f9,0x184021741a021402,2]
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := stepQ (nl := 15) (nx := s0_x_2) (decH s0_P_3 17 [0x800f700f8765432,0xfc00fb00fa00f0,285]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s0_d_4 : List (List Nat) := decS s0_W 1 [531]
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := stepQ (nl := 12) (nx := s0_x_3) (decH s0_P_4 12 [0xf900f876543210,721146]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)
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
def s2_T : Nat := 168887563046093400
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
theorem s2_s_1 : SliceProp true s2_R s2_T (204,3,[0,2],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
theorem s2_s_2 : SliceProp true s2_R s2_T (2570,3,[1,3],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(13107,5,[0,3,2],false),(204,3,[0,2],false),(2570,3,[1,3],false)]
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
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 16 [0x211100000010020,0x1210010010010210,0x1022003002112002,0x1200311200200321,9062183963136800,0x2021002011002001,2109696]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,6,9],[0,1,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16,64,512]
def s2_QM : List Nat := [1,2,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 16 16 4095 4 12 4096 68736258049 281474976710655 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xfff0fff0fff0fff0,0xaa00aa00aa00aa,0xa0a0a0a0a0a0a0a,0xf8f8f8f8f8f8f8f8,0xa2a2a2a2a2a2a2a2,0xaaa0aaa0aaa0aaa0,0xf0faf0faf0faf0fa,0x2222222222222222,0xfcfcfcfcfcfcfcfc,0x5050505050505050,0xf2f2f2f2f2f2f2f2,0xffa0ffa0ffa0ffa0],[0xfa00fa00fa00fa,0xa8a8a8a8a8a8a8a8,0xffccffccffccffcc,0x3300330033003300,0x8888888888888888,0xa000a000a000a,0xc0c0c0c0c0c0c0c,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xf800f800f800f800,0xf800f800f800f8,0xffa2ffa2ffa2ffa2,0x5d005d005d005d00,0xaa88aa88aa88aa88,0xf0c0f0c0f0c0f0c,0xf3f0f3f0f3f0f3f0],[0x88aa88aa88aa88aa,0xaa00aa00aa00aa00,0xf000f000f000f00,0xfff8fff8fff8fff8,0xaaa8aaa8aaa8aaa8,0x700070007000700,0xf200f200f200f2,0xf0f2f0f2f0f2f0f2,0xa080a080a080a08,0x7350735073507350,0xffa8ffa8ffa8ffa8,0xa200a200a200a200,0xa200a200a200a2,0xff50ff50ff50ff50,0xffaaffaaffaaffaa,0xf000f000f000f0],[0x7f807f807f807f8,0x5da25da25da25da2,0x2aa02aa02aa02aa,0xfdf0fdf0fdf0fdf0,0xfff2fff2fff2fff2,0xffecffecffecffec,0x3320332033203320,0x5f4c5f4c5f4c5f4c,0xb3a0b3a0b3a0b3a0,0x5f505f505f505f50,0xfa50fa50fa50fa50,0xfac8fac8fac8fac8,0xc8fac8fac8fac8fa,0xccfeccfeccfeccfe,0x32003200320032,0x80a080a080a080a],[0xaf8caf8caf8caf8c,0xa800a800a800a8,0xfaf8faf8faf8faf8,0xa0a2a0a2a0a2a0a2,0xf8faf8faf8faf8fa,0xa2a0a2a0a2a0a2a0,0x202020202020202,0xecececececececec,0x5f005f005f005f00,0x3232323232323232,0xfa00fa00fa00fa00,0xdcdcdcdcdcdcdcdc,0xfaf0faf0faf0faf0,0x3322332233223322,0xddccddccddccddcc,0xf5f0f5f0f5f0f5f0],[0xa0f0a0f0a0f0a0f0,0xfaaafaaafaaafaaa,0xaaa0aaa0aaa0aaa,0xfcccfcccfcccfccc,0xccfcccfcccfcccfc,0xa0aaa0aaa0aaa0aa,0xeeeeeeeeeeeeeeee,0x5500550055005500,0x3030303030303030,0xf000f000f000f000]]
def s2_P_2 : List (List Nat) := [[0]]
def s2_d_2 : List (List Nat) := decS s2_W 6 [0x17b37091a370a093,0x8b31983a32a19832,33]
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := stepQ (nl := 0) (nx := []) (decH s2_P_2 1 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 6 = s2_d_2.length := by decide +kernel
def s2_P_3 : List (List Nat) := [[0,1,16,17,18,19,20,21]]
def s2_d_3 : List (List Nat) := decS s2_W 26 [0x70a1407093407094,0x2140729b44711a44,0x1ca1a4072ba4aa0a,0x4592da5405919542,0x7946923ba469234a,0x49fa4ea31794315a,0x83019854030b6403,0x4283a542a2854019,0x2b4400989441b189,0x13a3b40ea1842a21,11212866]
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := stepQ (nl := 6) (nx := s2_x_2) (decH s2_P_3 20 [0x1650651044132320,29040]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 26 = s2_d_3.length := by decide +kernel
def s2_P_4 : List (List Nat) := [[0,1,7,2,30,8,16,17,18]]
def s2_d_4 : List (List Nat) := decS s2_W 64 [0x7215070a21540714,0x721ca507211a5aa0,0x209b9440209b950,0xa5bb059215059254,0x950192295505921d,0x959969231502295c,0xb5cb69231569231a,0xe950231eb569231d,0x1e95023fb150234a,0xc235540310c506a3,0x2317950f9315a501,0xf9237a502c231599,0x231a97950233c150,0x231795c524c31795,0x1931c9502309c95,0x65990349654b0364,0x65501936550349a9,0x2316c50231fa5403,0x506a31650237a650,0x4950237c15403096,0xb5031495a50234a,0x1d940191d9550231,0x2309554019315019,0xc51b021895028540,0x1095401894021898,0x82b540391c954039,0x2183b52a02185021,0x509c231502183a50,0xcc50bc23150231ac,561]
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := stepQ (nl := 26) (nx := s2_x_3) (decH s2_P_4 99 [0x3410f03310f8760,0x10f600f610f510f8,0xf710f310f300f05,0x101810f027020671,0x10f810f0910f910f,0xc10f10a10f2b10fa,0xf10f4d10f01c10f0,0xff10f04410101401,0x20f305120f05020,0xf1320f220f120f0,0xf520f520f0420f42,0x220f620f620f400,0xf3820f0720f500f,0x5102320f820f092,2]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 64 = s2_d_4.length := by decide +kernel
def s2_P_5 : List (List Nat) := [[1,0,2,4,5,3,6,46,47]]
def s2_d_5 : List (List Nat) := decS s2_W 74 [0x8ab9507214021294,0x21b95021b955021,0x592315021b99a54,0xc405921405921295,0x129555b02294021d,0x4402129502295402,0x2314690231502ec1,0x90231e96231fc469,0x31e950231e9a969,0x602100d40f923554,0xf9231a96990f9231,0x4023179510d23140,0x49640231c9523179,0x9902316602365503,0x144031650231a966,0x14964b023150220d,0x55023149a9699023,0xad95030d23150231,0x2315602140d40218,0x315c960192315019,0x21d955039215502,0x140250d144023156,0x189503170d4060d3,0x2189403921895023,0xb440391440392150,0x392140218403916,0x50219ad954021d95,0x7a502315a502314a,0xd23406a23150231,0xa0d21402390d408,0x6023109540231096,0x1502b0d1440231c9,2412711854115]
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := stepQ (nl := 64) (nx := s2_x_4) (decH s2_P_5 475 [0x110f010f12101012,0x414410f310f210f,0xf150101310103101,0x610610f510f15010,72340172844368129,0x810f010710f10101,72340172838113551,0x10fa10f101010131,72340172845420299,0x20d10fc10f900f1,0x101f10fe10f900f1,0x20f020f010c10f20,0xf20320f10220f11,0x520f420f101010d1,0x620f102010101010,0x10920f1820f720f0,0x210101b20f02a20f,0x1b20f720fa00f120,0x271d20fc20fa00f,0xf130fb00f030f182,0xf1010330f101230,0xf10130f1530f0243,0xf830f730f102630,0x10930f430f101023,0x30f012010202030f,0xfc30f1b30f130fa,0x101010230f2010d3,0x1010104014101010,0xf1e30f0330fa10f8,0xf810202f30f1800,72351236524084996,0x3f30fe30f1030101,0xf0040f10130240f1,0x101010101140f430,0x1010101010101010,0x101440f340f01010,0xf01540f01010540f,0x20101010740f1640,0x40fa40f940f840f1,0x60161015010240fb,0x30fc40f104010101,0xf04b30f120f0405,0xf620f0606d40f153,0x630fe40f10306c30,0xf0503730f920f030,0x630f1f40f830f320,0xf10101010105050,0x12027640f7930f51,0x40f140f1610f700f,72340512399691632,65793]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
theorem s2_n_5 : 74 = s2_d_5.length := by decide +kernel
def s2_P_6 : List (List Nat) := [[1,0,2,4,3,25,44,16,18]]
def s2_d_6 : List (List Nat) := decS s2_W 22 [0x9502d0d315021b94,0x31e9502129402312,0x50231650f9231502,0x31502318a5023149,0x31e0d50231555b02,0x4039214039231502,0x3150231f0d5021d9,0x1d3150231a959902,0x2316b5402315020,2300325]
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := stepQ (nl := 74) (nx := s2_x_5) (decH s2_P_6 306 [0x410f310f81110f72,0x10f020127010510f,0xf02020201012016,0xa10f101015810f71,0xf010d10fc10fb10f,0xf0020ff10f121e10,0x320f220fc00f1120,0xf101212520f420f1,0x1820f720fd00f620,0x12b20fa20f1920f0,0xfe20fd20f610150,85833388374757344,0x20f10330f121230f,0xf01530f430ff00fd,0x830f01801730f630,0x21210101a10f0101,0x13030630f930f101,0xf36c30fb30fa30f,0x520f1c10fb10f031,0xf3d30f01010e20f,0x2040f010f30f10e3,0x2101010240f140f1,0xf1020201340f010,0x2d30f10150540f44,0xf20840f740f640f1,0xe30f830f1a40f940,0x210a40f2c40fb40f,0xff20f720f220f020,0x40f010201d40f430,0xf021050ff40f01e,0x2530f030f820f32,0x12350f0250f150f1,0x1d10f0410f401010,0xff30f10130f420f,0x640f06650f550f45,73187940325684239,0x850f121750f0101,0xf950f01010840f1,0x1c40f0101510f85]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_x_6 := toC16 s2_d_6
theorem s2_n_6 : 22 = s2_d_6.length := by decide +kernel
def s2_P_7 : List (List Nat) := [[2,16,17,18,19,20,21,22,23]]
def s2_d_7 : List (List Nat) := decS s2_W 1 [8980]
theorem s2_l_7 : LevelN true s2_T 7 s2_d_7 := stepQ (nl := 22) (nx := s2_x_6) (decH s2_P_7 23 [0x10f810f876543210,0x10fc10fb10fa10f9,0x20f020ff10fe10fd,0x20f420f320f220f1,5]) s2_cfg s2_l_6 s2_n_6 rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 8 := lowSearch s2_B s2_l_7 (by decide +kernel)
def s3_T : Nat := 16782920098433788136
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5,6],[1,2,4])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64]
def s3_QM : List Nat := [2,4,16]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_3 : List (List Nat) := []
def s3_d_3 : List (List Nat) := decS s3_W 1 [8451]
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := stepQ (nl := 0) (nx := []) (decH s3_P_3 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)
def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P_2 : List (List Nat) := []
def s4_d_2 : List (List Nat) := decS s4_W 1 [8451]
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := stepQ (nl := 0) (nx := []) (decH s4_P_2 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)
def s5_T : Nat := 175080107024450158
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s5_B s3_B s3_L (by decide +kernel)
theorem s5_s_1 : SliceProp true s5_R s5_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
theorem s5_s_2 : SliceProp true s5_R s5_T (240,3,[0,1],false) := mkSlice (w := 4) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(43690,4,[1,2,3],true),(3855,3,[0,1,3],false),(240,3,[0,1],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268435488]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,13,14])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64,512]
def s5_QM : List Nat := [1,16,128,256,1024,2048,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 255 6 8 256 1103823438081 281474976710655 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0x2222222222222222,0xcc00cc00cc00cc,0xffccffccffccffcc,0x4c4c4c4c4c4c4c4c,0xaa00aa00aa00aa,0x8888888888888888,0xec00ec00ec00ec,0xecececececececec,0xf0c0f0c0f0c0f0c0,0x5f4c5f4c5f4c5f4c,0xaa22aa22aa22aa22],[0xa2a0a2a0a2a0a2a,0xff88ff88ff88ff88,0x88008800880088,0xff22ff22ff22ff22,9570295239278626,0xffa0ffa0ffa0ffa0,0xcceecceecceeccee,0xcc44cc44cc44cc44,0x2a2a2a2a2a2a2a2a,0x8a8a8a8a8a8a8a8a,0xaa88aa88aa88aa88,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c0,0x3030303030303030]]
def s5_P_2 : List (List Nat) := []
def s5_d_2 : List (List Nat) := decS s5_W 2 [23978070675]
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := stepQ (nl := 0) (nx := []) (decH s5_P_2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := by decide +kernel
def s5_P_3 : List (List Nat) := [[4,3]]
def s5_d_3 : List (List Nat) := decS s5_W 12 [0x485403945403854,0x3560940456470454,0x2594124294312294,0x9449126401694401,295]
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := stepQ (nl := 2) (nx := s5_x_2) (decH s5_P_3 3 [1]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 12 = s5_d_3.length := by decide +kernel
def s5_P_4 : List (List Nat) := [[0,2,1,6,7,8,13,3,4]]
def s5_d_4 : List (List Nat) := decS s5_W 29 [0x9589031250311955,0x1965703219503129,0x312b95a903125032,0x5095014540314550,0x5032565703255031,0x1245031285033912,0xc901245012485039,0x9125012465701245,0x126095031e92503d,0x503120a50312f953,0x912573126503121a,0x312695049124704]
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := stepQ (nl := 12) (nx := s5_x_3) (decH s5_P_4 51 [0x43500f827010201,0xf02871900f015435,0x23b00f1500f02a00,0x660101052104c00f,0xc00f60e00f1]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 29 = s5_d_4.length := by decide +kernel
def s5_P_5 : List (List Nat) := [[0,2,1,3,28,5,9,6,7]]
def s5_d_5 : List (List Nat) := decS s5_W 10 [0x2450312550312195,0x950122a401244031,0x24a50313a2503120,0x31265703125031]
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := stepQ (nl := 29) (nx := s5_x_4) (decH s5_P_5 102 [0x387325400f010123,0xfa00f236800f0101,0xe00fd00fc00fb00,0xa00f20010ff00f1,0x10f210f110f10101,0x510f410f0b00f203,0xf2710f6610f50202,0x910f21810f020c00,0x1010a10f21010101,0xb10f410fd00f7010,0xf254e10fd10f4062,0xf510fe00f840f10,1153]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 10 = s5_d_5.length := by decide +kernel
def s5_P_6 : List (List Nat) := [[1,0,3,4,5,6,7,8,9]]
def s5_d_6 : List (List Nat) := decS s5_W 1 [12580]
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := stepQ (nl := 10) (nx := s5_x_5) (decH s5_P_6 16 [0xf1870106154302,51556057338]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)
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
def s7_T : Nat := 552825289704212396
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (52428,3,[3,2,0],true) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
theorem s7_s_1 : SliceProp true s7_R s7_T (255,3,[0,1,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
theorem s7_s_2 : SliceProp true s7_R s7_T (8738,3,[2,3],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
theorem s7_s_3 : SliceProp true s7_R s7_T (2570,3,[1,3],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(52428,3,[3,2,0],true),(255,3,[0,1,2],false),(8738,3,[2,3],false),(2570,3,[1,3],false)]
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [1099511758896]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128,256,512,1024]
def s7_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xfcfcfcfcfcfcfcfc,0xa8a8a8a8a8a8a8a8,0xfc00fc00fc00fc,0xaaa0aaa0aaa0aaa0,0xfff0fff0fff0fff0,0xf8f8f8f8f8f8f8f8,0xfc00fc00fc00fc00,0xf0c0f0c0f0c0f0c,0x88aa88aa88aa88aa,0xf3f0f3f0f3f0f3f0,0xaa00aa00aa00aa00,0xaa00aa00aa00aa],[0xc0c0c0c0c0c0c0c,0xffccffccffccffcc,0x3300330033003300,0xf000f000f000f00]]
def s7_P_3 : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := decS s7_W 2 [91872299348]
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := stepQ (nl := 0) (nx := []) (decH s7_P_3 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_P_4 : List (List Nat) := [[0,2,1,5,4,3]]
def s7_d_4 : List (List Nat) := decS s7_W 10 [0x415401236501254,0x2950413650419135,0x4912350123940123,1268223387472]
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := stepQ (nl := 2) (nx := s7_x_3) (decH s7_P_4 16 [95156353693257760]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 10 = s7_d_4.length := by decide +kernel
def s7_P_5 : List (List Nat) := [[1,0,2,3,4,5,6,7,8]]
def s7_d_5 : List (List Nat) := decS s7_W 9 [0x3501236950123595,0x5013794041340412,0x2350123995890123,4893267969]
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := stepQ (nl := 10) (nx := s7_x_4) (decH s7_P_5 75 [0x1013101031013103,0x1061523020201042,0xf2120201010827,0x201b00f2a00f0209,0x2020d00fc00f1020,81923277105]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 9 = s7_d_5.length := by decide +kernel
def s7_P_6 : List (List Nat) := [[1,0,4,5,6,7,8,9,10]]
def s7_d_6 : List (List Nat) := decS s7_W 1 [4660]
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := stepQ (nl := 9) (nx := s7_x_5) (decH s7_P_6 15 [0xf1870160543210,786683]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)
def s8_T : Nat := 273034893591184330
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,6,7,8,9],[0,2,5,10,13,15])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,64,128,256,512]
def s8_QM : List Nat := [1,4,32,1024,8192,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 6 6 64 1090785345 68719476735 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P_5 : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := decS s8_W 1 [205060]
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := stepQ (nl := 0) (nx := []) (decH s8_P_5 1 [0]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)
def s9_T : Nat := 1072436025342693090
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
theorem s9_s_1 : SliceProp true s9_R s9_T (255,3,[2,0,1],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
theorem s9_s_2 : SliceProp true s9_R s9_T (34952,3,[2,3],false) := mkSlice (w := 3) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(3855,3,[3,0,1],false),(255,3,[2,0,1],false),(34952,3,[2,3],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268435488]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,5,6,7,9,10,11],[0,3,4,8,13,14])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,32,64,128,512,1024,2048]
def s9_QM : List Nat := [1,8,16,256,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 63 7 6 64 69810262081 4398046511103 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfff0fff0fff0fff0]]
def s9_P_4 : List (List Nat) := [[1]]
def s9_d_4 : List (List Nat) := decS s9_W 1 [4399365]
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := stepQ (nl := 0) (nx := []) (decH s9_P_4 1 [0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[0,1,3,2]]
def s9_d_5 : List (List Nat) := decS s9_W 1 [205060]
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := stepQ (nl := 1) (nx := s9_x_4) (decH s9_P_5 4 [12816]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)
def s10_T : Nat := 10995706271387654296
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (240,3,[0,1],true) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(240,3,[0,1],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4],[0,1,2,5,6])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16]
def s10_QM : List Nat := [1,2,4,32,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 2 5 32 33 1023 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s10_P_3 : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := decS s10_W 1 [8451]
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := stepQ (nl := 0) (nx := []) (decH s10_P_3 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)
def s11_T : Nat := 434041037028460038
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : SliceProp true s11_R s11_T (15,3,[0,1],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(15,3,[0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4]
def s11_QM : List Nat := [1,8,32,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 2 4 16 17 255 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P_3 : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := decS s11_W 1 [8451]
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := stepQ (nl := 0) (nx := []) (decH s11_P_3 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)
def s12_T : Nat := 16999096179132787688
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : SliceProp true s12_R s12_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
theorem s12_s_1 : SliceProp true s12_R s12_T (255,4,[0,1,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
theorem s12_s_2 : SliceProp true s12_R s12_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
theorem s12_s_3 : SliceProp true s12_R s12_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
theorem s12_s_4 : SliceProp true s12_R s12_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(21845,4,[1,2,3],false),(255,4,[0,1,2],false),(65280,4,[1,2,0],true),(13107,3,[0,3,2],false),(3855,3,[0,3,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 5 [0x40030010020000]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,5,8,9,13,14],[0,1,2,4,10,12])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,256,512,8192,16384]
def s12_QM : List Nat := [1,2,4,16,1024,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 5 5 63 6 6 64 1090785345 68719476735 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0x5454545454545454,0xfcfcfcfcfcfcfcfc]]
def s12_P_3 : List (List Nat) := []
def s12_d_3 : List (List Nat) := decS s12_W 1 [135236]
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := stepQ (nl := 0) (nx := []) (decH s12_P_3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := by decide +kernel
def s12_P_4 : List (List Nat) := [[0,5,3,1,2]]
def s12_d_4 : List (List Nat) := decS s12_W 1 [2428981]
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := stepQ (nl := 1) (nx := s12_x_3) (decH s12_P_4 5 [274960]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := by decide +kernel
def s12_P_5 : List (List Nat) := [[1,2,0,3,5,4]]
def s12_d_5 : List (List Nat) := decS s12_W 1 [135220]
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := stepQ (nl := 1) (nx := s12_x_4) (decH s12_P_5 8 [269505586]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)
def s13_T : Nat := 2026168002228938
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11),(4,0,16)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (1431655765,8,[2,1,4,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_1 : SliceProp true s13_R s13_T (252645135,7,[0,4,1,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
theorem s13_s_2 : SliceProp true s13_R s13_T (16711935,7,[1,0,2,4],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
theorem s13_s_3 : SliceProp true s13_R s13_T (858993459,6,[0,3,2,4],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
theorem s13_s_4 : SliceProp true s13_R s13_T (65535,6,[0,2,1,3],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
theorem s13_s_5 : SliceProp true s13_R s13_T (2863311530,6,[4,1,3,2],true) := mkSlice (w := 1) s13_B s12_B s12_L (by decide +kernel)
theorem s13_s_6 : SliceProp true s13_R s13_T (13107,3,[3,0,2],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
theorem s13_s_7 : SliceProp true s13_R s13_T (255,3,[1,0,2],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
theorem s13_s_8 : SliceProp true s13_R s13_T (11141290,3,[4,2,1],true) := mkSlice (w := 1) s13_B s6_B s6_L (by decide +kernel)
theorem s13_s_9 : SliceProp true s13_R s13_T (572662306,3,[4,2,3],true) := mkSlice (w := 1) s13_B s6_B s6_L (by decide +kernel)
theorem s13_s_10 : SliceProp true s13_R s13_T (41120,3,[1,3],false) := mkSlice (w := 5) s13_B s1_B s1_L (by decide +kernel)
theorem s13_s_11 : SliceProp true s13_R s13_T (786444,3,[0,4],false) := mkSlice (w := 2) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(1431655765,8,[2,1,4,3],false),(252645135,7,[0,4,1,3],false),(16711935,7,[1,0,2,4],false),(858993459,6,[0,3,2,4],false),(65535,6,[0,2,1,3],false),(2863311530,6,[4,1,3,2],true),(13107,3,[3,0,2],false),(255,3,[1,0,2],false),(11141290,3,[4,2,1],true),(572662306,3,[4,2,3],true),(41120,3,[1,3],false),(786444,3,[0,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 101 [0x2011300300a00b0,0x5007030212001004,0x1103211203111100,0x211120311130213,0x1032114032110002,0x1504233112003121,0x1130200110090211,0x1110043320120032,0x1003112122000602,0x200431203200101,0x3121220008043121,0x3111003212112004,0x2100210100312100,0x1210043320123032,0x2103011002131002,0x1200202110200102,0x1323021011041132,0x2001023022002012,0x3321230000413301,0x2220041120320041,0x2004002112204113,0x2200103100413321,0x2021131120021131,0x1004332112203231,76633843341197568,0x1220043321120010,0x1204112002103212,0x2210420311200300,81065901679710512,0x2504103212004331,0x311200210403211,0x3021122041320120,0x2131304311002104,72674428939543040,0x1043310020031120,0x4312002103021022,0x1102210311100210,0x1121041232120031,0x3203212132004203,72674442093789713,0x43321132051120,0x6533112001024104,0x310533411200310,0x31120054331120,0x6335112001024104,0x3102210402213210,0x2130040031121043,0x2203021105312123,4195105]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,6,7,9,12,13,16,17,18],[0,2,4,5,8,10,11,14,19,20,21,22,23,24,25,26,28,29,30])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,64,128,512,4096,8192,65536,131072,262144]
def s13_QM : List Nat := [1,4,16,32,256,1024,2048,16384,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 101 101 524287 10 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1023]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xfafafafafafafafa,0xffffff00ffffff00,0xc8c8c8c8c8c8c8c8,0xfafa0000fafa,0xcccc0000cccc,0xfff0fff0fff0fff0,0xfffff0f0fffff0f0,0xffccffccffccffcc,0xffc8ffc8ffc8ffc8,0xfa00fa00fa00fa,0xffffccccffffcccc],[0xfcfcfcfcfcfcfcfc,0xffcc0000ffcc,0x3232323232323232,0xffffc8c8ffffc8c8,0xff00f000ff00f0,0xff00ffccff00ffcc,0xcc00cc00cc00cc,0xcccccc00cccccc00,876173328588,0xfafa3232fafa3232,0xfc00fc00fc00fc,0xfa000000fa,0x3737370037373700,0xfac8fac8fac8fac8,0xfafafa00fafafa00,0xfafa0000fafa0000],[0xf0f00000f0f0000,0x3333330033333300,0xfffffff0fffffff0,0xffffffc8ffffffc8,0xff00c800ff00c8,0xffff00faffff00fa,0xffff3232ffff3232,0x3330333033303330,0xf0f0fffcf0f0fffc,0xffccf0c0ffccf0c0,0x3333303033333030,0xffffffccffffffcc,0xf0f0f000f0f0f00,0x3333000033330000,0xff000000ff0000,0xc0c0c0c0c0c0c0c],[0xfff8fff8fff8fff8,0xffc80000ffc8,0xfffaff00fffaff00,0xfc00f000fc00f0,0xf000fc00f000fc,0xfff0fffcfff0fffc,0xc800c800c800c8,0xffccffc0ffccffc0,0xfffcfffcfffcfffc,0xf0fcf0fcf0fcf0fc,0xfcfcf0f0fcfcf0f0,0xffccff00ffccff00,0xf0f0fcfcf0f0fcfc,0xfc000000fc,0xff00cc00ff00cc,0x3333333033333330],[0xccccc0c0ccccc0c0,0xff0fff00ff0fff00,0xcccc0000cccc0000,55190329766450,0x3730373037303730,0xfffffac8fffffac8,0xfac80000fac8,0x504ffcc0504ffcc,0xfafa0032fafa0032,0xfa003200fa0032,0xfa00fac8fa00fac8,0x333333cc333333cc,0xfafac8c8fafac8c8,0xc8c8fafac8c8fafa,0xff00fc00ff00fc,0xfcfcfc00fcfcfc00],[0xff0c0000ff0c,0xf0c0ffccf0c0ffcc,0xf0c00000f0c,0xf000f0c0f000f0c,0xb0b0a0a0b0b0a0a,0xffff3330ffff3330,0xcc00c000cc00c0,0xcc00cc0ccc00cc0c,0xc000cc00c000cc,0xccccccc0ccccccc0,0xfffffcfcfffffcfc,0xfcfc0000fcfc,0xff0cff0cff0cff0c,0xffff0c0cffff0c0c,0xf0c0f0c0f0c0f0c,0xffcc0000ffcc0000],[0xffff00ccffff00cc,0xf0f0c0c0f0f0c0c,0xbbbbaaaabbbbaaaa,0xf3f3f0f0f3f3f0f0,0xff33ff00ff33ff00,0xfff00000fff0,0xcfcfcccccfcfcccc,0xccffccccccffcccc,0xf0fff0f0f0fff0f0]]
def s13_P_4 : List (List Nat) := [[1,0,90,94]]
def s13_d_4 : List (List Nat) := decS s13_W 10 [0x850233a856492385,0x856a949525a94902,0xba85aa0278564927,0xa4a250273a85027,867594024208]
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := stepQ (nl := 0) (nx := []) (decH s13_P_4 9 [587268609]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 10 = s13_d_4.length := by decide +kernel
def s13_P_5 : List (List Nat) := [[1,0,45,3,106,37,101,78,103]]
def s13_d_5 : List (List Nat) := decS s13_W 58 [0x61051a09510571a5,0x1490238617b49053,0xaa10523661495236,0x91390526105238b6,0x523ba66a905236a,0x13902786da102751,0x61057ea510527896,0x26105233a6602378,0x17b490576a914905,0x6149527614902786,0x105278b6aa105276,0xa91027ac6a902785,0x10527ba66a905276,0x3a66027851057bc5,0x2a61199959410527,0x139050a261029959,0xc1052361054a2096,0x4a238610523dc6c,0x523ec619b3952361,0xfc236105fa389610,0x53bb51053ab5105,0xa235961052300d61,0x35961cbc90536100,0x3610510d2361c952,0x6ca052309661c952,0x1953e961195359db,0x232a6611953f9661,0x4096605a2386105a,0x6290fa3489610b02,0x102420d51eb234b9]
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := stepQ (nl := 10) (nx := s13_x_4) (decH s13_P_5 140 [0x1750f10102020212,0xf10101603160512,0x920f101410f10b5,0x7660f601010740f1,0x860f180660fc50f0,0xf920f085121750f,0x4960f03860f10496,0xf4850f0850740f1,0xf101860f0410f0b6,0x60f701010b60fb50,0x50f070c60f4950f9,0xd60fd60f101c60fc,0x60f3101010101010,72592021164921358,4530958593]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 58 = s13_d_5.length := by decide +kernel
def s13_P_6 : List (List Nat) := [[0,1,3,49,19,30,7,41,46,37,20,52,58,16,2,148],[74,153,15,12]]
def s13_d_6 : List (List Nat) := decS s13_W 107 [0x5107959951079575,0x6107950956910795,0x51fb053510795359,0x366107953610531a,0x95a9105236149052,0x2761390527610279,0x7861190537669105,0x5276610523771023,0x575a91052761490,0x6105276102785119,0x5299096da105236,0x905995da10529961,0x529961029959511,0x4a23613905209661,0x387139056a237105,0x3510523896139052,0x71056a23d971050c,0x6101c53510523d98,0x10530d23612c0523,0x61050a2361053c35,0x1190530961c90523,0x5230971052359097,0x53ea5102340d5610,0x1195351195359510,0x52361052359db76,0x2a610523592a7ca1,0x2361023598610523,0x3866056a23619b05,0xf97610523e976052,0x661055a237610523,0x6105232a71055a23,0x2344c610241a096,0x60d2346123450d51,0x470d66102344c710,0x7291390240971023,0x234896291023489,0x23462910b0234729,0x89610280d34610b0,0x10fa23489702347a,0xb9d97102348990d7,0x61234b9d96291234,0x6612345c610234ab,0x10234bb666902e94,0x34a0d71cbc902347,0x6291c9023471c902,0x10241b09661c9234,0x48a09610234b9097,0x23461023b0d5102,0x97611923e947c0d1,0x710246c56119234f,0x37c4b97291eb0234,0x9d0d761234b96102,0x23e0d4b9710234b,0xe94618c0234f0d71,0x69a1023e9472b102,0x10234f9710248af9,0x1d46102343bf979a,0x610246c661020]
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := stepQ (nl := 58) (nx := s13_x_5) (decH s13_P_6 781 [74327146577862944,0x8080660f12121201,0x560f080101010101,0x20101010101660f,0xf401760f04020292,0xfa60f10960f2860,0xf1040f12c60f12b6,0xf012e60fa60f0d60,0x60f0202020802f60,0x10070f407010402c,81082454467768560,0x109101270f010101,0x70f0971860f0910,0x960f01370f71950f,0xf1470fa60f21d60f,0x202370f102020840,0xf10294150f2570f0,0x70f2770f4150f670,0xf12a70f970f1298,0x70fb70f1040f1257,0xe70f970f0d70f10c,0x971017f70f12902,0xf17b70f1950f770f,0xf29870f0840f080,0x40f1180f970f21d7,0xf60f191010080f18,0x210101010101190,72340234577219841,0x51080101280f0101,0x1010101280f0380f,0xa10f020480f2010,0x580f040401580f01,0x780f680f1040d50f,0x80fd30f120880f40,0xf1780f02a80f0109,0x1b80f01880f7070,0xf170f0c80f1780f,0x30f101010740f021,0x121097102020201d,72340172838197263,0xf19212e80f121201,0xf1902f50f121480,0xf0f10f02090f1f8,0xf19390f290f0119,0x10101010101069f8,0xf090f101f80f5210,0x69010590f1020290,0x270f0f40f0101021,0x80f10105690f0101,72489766659092738,0xf1690f0f40f0204,0x340f10202590f134,0x380f513917915151,0x391060f158912021,0xf15139091010101,0xf1b40f139050f105,0xf1b40f1020279980,0x1010151250f10250,0xf080f1370f350f10,0x550f01a90f391350,0x890f026901790f20,0x202160f89a90f101,0xf89151791897910,72340195922477508,0x49010b90f1010161,0x1990490740fc90f0,0xf0199199b90f0199,0x90fb80f010490740,0xf10130303030101c,0xf60910f0910fd80,0xfe80f1010606002,0xf6901010c40f1019,0xf101600f16a9260,0x10f04930301010a1,0x1790f0101010101a,0x1890f01010550f0,0xf130d90f59d90f,0x90359d90f016301a,0x90f0606493010105,0xe90f0a930590606e,0x101a9103059010a9,4112]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 107 = s13_d_6.length := by decide +kernel
def s13_P_7 : List (List Nat) := [[0,1,2,3,6,7,4,16,8,22,9,12,10,11,5,15],[13,17,25,26,55,21,23,106,111,42,46,19,20,18,32]]
def s13_d_7_0 : List (List Nat) := decS s13_W 65 [0x7510523761079535,0x2995105239961052,0x23d9613905236105,0x5236105239c6105,0x234b610523096691,0x5235961190535105,0x523861056a23610,0x105235b661052361,0x7924096691079246,0x234611907934610,0x2346102341a61fb,0x3471023421d611d1,0x6131d02346610792,0x910246b641d10234,0x3902466102346b76,0x51d6139024096691,0x7291390234710234,0x1d0234713902347a,0x48972b1023461396,0x4610234896139023,0x671d102346100c23,0x10234d97691024d9,0x2346102347ad9729,0x234712c02346101c,0x71023481d6296910,0x6690234666910234,0x2345c66902345b6,0xc902346103c23461,0x3409711902340971,0xd561023409729102,0x610a1d2346102391,0x602344b61b1d0234,0x9119034610234ea6,0xa102346611923462,69311667561]
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := stepQ (nl := 107) (nx := s13_x_6) (decH s13_P_7 896 [73630312010440947,0x1b10f1860f3760f,0x60f1b60fe90960f1,0xd60f30c9b30f10c,0x808560fc931e60f3,0x170f3430f070f3f9,0x370f8270fc9f40f1,0x3f98c9b30f1470f0,0xf1670f3430f570f,0xf1870f8770fc9f4,0xf036900a1430f97,0x10f9800a660f01a7,0x9801a0a0108b70f0,0x8d70f0a1a1c70f0f,0xf070f01f70f0e70f,0xa180f059e90a9080,0x480f010380f280f2,0x30303030359580f,0x780f3a680f0b903,0x130980f159880f13,0x170f760f01c20f10,0x49301a80f010b901,0xd80fc80f313b80f,0x80fb70f3860f493,0xff80f10e80f49a91,72498435940483216,0x1770f270f010101,0xe80f01290fe9d70f,0xf79591691390f79,0x793e10f03590f149,0x790f690fe10f101a,0x8360f960f01890f,0x101af80f010e70f8,0x179990f801390f79,0x80fa40f13101d30f,0xa90f1d30f1680f2,0xf890f101013b90f1,0xa30f870f370f1440,0xf1440f1780f380f,0x70f19c60f0c90f99,0x90f01f70f01970f4,0x6903e90f03d90f0,0xb90f17919490f791,0x1a0f0a0ff90fc90f,0x179131010179890f,0x760f101891010189,0x49860f1212120610,0x10e910120102a0f1,0x40f3a0f010540f10,0x4012a0f01b60f05,0x103a0f1014914a0f,0x5101010c60f14910,0x9013a0f6a0f05a0f,72473273874645254,0x1010101010120101,0x601040830f010290,0x80fa90140f2020,0x104074278a0f0101,0xaa92aa910d901010,0xf9a0f01078a0f02,0x92a701ca0fba0faa,0xfda0f070707270a,0xea0f7010707010c1,0x7047070470240f0,0x4a07044a040b20f,0xf1fa0f0744a0704,0x4070480f4a0400b,0xf14ea0f7aa0f9a0f,0x2020c30f01010580,0x900901010920b90,0x900903ab93ab9010,0x299012b0f1b0f09,0x992990b93a990199,0x1c20f12880f10990,0x62980fd10f3b0f10,0x210101610101010,72340550795221249,0x4060250605a05a1,0x5a05a0404064b0f,0xf06060604065b0f,0xe30f02010e30f0d4,92625849074102512,0xf02d80ff10f6b0f1,0x79b0f018b0f017b0,0x80f1010140ab0f42,0x9b0f04910101010e,0x1091098a0f149009,0x30fcb0f10149bb0f,0xf40ab0f4290101f,0xf52912941090ff3,0xeb0f806410101db,72340174584419846,0xf0140f0606016901,0xf1fb0f0f20f10650,72340173510086432,0x119490f139139159,0x911911c0f00c0f10,0x2c0f101212101011,65849]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := decS s13_W 18 [0x2341b72910237c47,0x2347102341b62910,0x62910234b9762910,0x102d1d34610234b9,0x1023e94718c02346,0x234f972b61023476,0x48a66102348a7610,0x3b79a61023471023,0x46102343b6610234,0x10f1d2346102e1d3]
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := stepQ (nl := 107) (nx := s13_x_6) (decH s13_P_7 274 [0xf091010093c0f01,0x4c0f101c20f10146,72340172973332752,0x10940f1059069081,0x9009012901bb0f0,0xc0f1391011911910,0x9101390900910395,0x1891014c0f1b0f3,0x8927c0f026c0fd91,0xb0f390d989d90891,0xf5c0f3989cb0f012,0x19c10f0606010230,0x96028c0f0250c10f,0xf0129d90f640f61,0x505b0f505550f014,0xac0f50c0f299c0f,0xf0709c0f50b20f05,0x90105691294044b0,0x9450fe90f0ab0f42,0xcc0f041c0fbc0f52,0x250506910994dc0f,0xf50bc0f5050530f0,0xb0f0530f01040530,0xf129cc0fac0f01d,0x13910119fc0f10ec,0x1195151290105c0f,95020985077526608,0x30f119101930f121,0x1891012106060103,313]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := (s13_d_7_0 ++ s13_d_7_1)
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append s13_l_7_0 s13_l_7_1)
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 83 = s13_d_7.length := by decide +kernel
def s13_P_8 : List (List Nat) := [[4,2,5,0,1,6,14,8,15,10,28]]
def s13_d_8 : List (List Nat) := decS s13_W 14 [0xb610792346105235,0x9613902346102346,0x4610239c4610234d,0xb610234096691023,0x4611902346102344,0x46102347a6291023,283898871681059]
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := stepQ (nl := 83) (nx := s13_x_7) (decH s13_P_8 375 [0xf7760f660f560f2,0xfa60fd00f960f86,0xfe60fd60fc60fb6,0x70f7d00f070f28f6,0x70fd00f370f270f1,0xf560f2b10f570f4,0x70f1670f343212b1,0xf970f353870f2137,0xc70fb70f4045a70,0x70f121630f4d70f3,0x21630f210f70f15e,0x120f4180f32080f1,0xf1280f315163a60f,0x480f32970f323380,0x30780f61680f580f,0x20f0a80f980f880f,0xf0c80f1612b80f12,0xf3d80f151b60f220,0xc60f320f6f80fe80,0xf0105190f12090f1,0xf810f04c20f4c20,0xf280f080f670f3d6,0x3230290f30101d80,0xf490f390f32b70f,0x35880f353690f059,0x12890f1620f1790f,0xf620f810f15990f,0x90f50380f770f1e6,0xb00fb90f05b00fa,0xf0d90f720f05c90f,0x15f90f02e90f0810,0xf030103f60f720f,0x2820f070f2820f0a,0xa0f31970f313870f,0xf62a0f252a90f341,0xf05a0f4a0f4033a0,0x10f40924710f4710,0x580f092748474847,0xa0fb90f290f4e80f,0x8a0f7a0f1b70f416,0x4094099a0f02a0f2,0x702ba0faa0f54a0f,0x5da0f0201ca0f080,0xf241941924194190,0x2020f80f680f930,0x80fd70f900f470f8,0xfc90f590f490f061,0x880ffa0f1ea0f0a0,0xa0f62b0f1b0f0b0f,0xf900f0900f9a0f03,0x65b0f4b0f4a0f3b0,0xb0f016b0f0420f50,0x110f570f420f6027,0x506690f06110f4]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 14 = s13_d_8.length := by decide +kernel
def s13_P_9 : List (List Nat) := [[5,14,48,101,102,103,104,105,106]]
def s13_d_9 : List (List Nat) := decS s13_W 1 [1057605]
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := stepQ (nl := 14) (nx := s13_x_8) (decH s13_P_9 21 [0x60fb60f876154032,0xf60f010e60fd60fc,687132237694735]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)
def s14_T : Nat := 17853869815983616
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,11,15),(3,1,9),(4,0,16)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_s_0 : SliceProp true s14_R s14_T (4042322160,8,[3,0,4,1],false) := mkSlice (w := 4) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(4042322160,8,[3,0,4,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[9,10,11,13,14,17,18,20,21],[1,8,15,22,26,29])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [512,1024,2048,8192,16384,131072,262144,1048576,2097152]
def s14_QM : List Nat := [2,256,32768,4194304,67108864,536870912]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 9 6 64 285942833483841 18014398509481983 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s14_P_8 : List (List Nat) := [[0]]
def s14_d_8 : List (List Nat) := decS s14_W 1 [4399365]
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := stepQ (nl := 0) (nx := []) (decH s14_P_8 1 [0]) s14_cfg (LevelN_nil true s14_T 7) rfl rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 9 := lowSearch s14_B s14_l_8 (by decide +kernel)
def s15_T : Nat := 169450521589580378
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_s_0 : SliceProp true s15_R s15_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s15_B s11_B s11_L (by decide +kernel)
theorem s15_s_1 : SliceProp true s15_R s15_T (51,3,[0,2],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(52428,4,[0,2,3],false),(51,3,[0,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [16]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,9],[0,2,5,7,8,11,12,13])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,512]
def s15_QM : List Nat := [1,4,32,128,256,2048,4096,8192]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 255 3 8 256 65793 16777215 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xffa0ffa0ffa0ffa0,0xfa00fa00fa00fa,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa]]
def s15_P_3 : List (List Nat) := []
def s15_d_3 : List (List Nat) := decS s15_W 3 [0x305442017462014]
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := stepQ (nl := 0) (nx := []) (decH s15_P_3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 3 = s15_d_3.length := by decide +kernel
def s15_P_4 : List (List Nat) := [[1,0,4,2,3]]
def s15_d_4 : List (List Nat) := decS s15_W 4 [0x1453092015320185,13423170336]
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := stepQ (nl := 3) (nx := s15_x_3) (decH s15_P_4 10 [142275052304]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := by decide +kernel
def s15_P_5 : List (List Nat) := [[0,1,2,3,4,5]]
def s15_d_5 : List (List Nat) := decS s15_W 1 [204820]
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := stepQ (nl := 4) (nx := s15_x_4) (decH s15_P_5 9 [273953296]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)
def s16_T : Nat := 4485090715960753726
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_s_0 : SliceProp true s16_R s16_T (85,3,[1,2],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(85,3,[1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,32]
def s16_QM : List Nat := [1,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 3 5 2 4 341 1023 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s16_P_3 : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := decS s16_W 1 [8451]
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := stepQ (nl := 0) (nx := []) (decH s16_P_3 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)
def s17_T : Nat := 7957419012188434030
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (240,3,[0,1],false) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(240,3,[0,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64]
def s17_QM : List Nat := [1,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 3 5 2 4 341 1023 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s17_P_3 : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := decS s17_W 1 [8451]
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := stepQ (nl := 0) (nx := []) (decH s17_P_3 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)
def s18_T : Nat := 574780672900204538
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_s_0 : SliceProp true s18_R s18_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
theorem s18_s_1 : SliceProp true s18_R s18_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
theorem s18_s_2 : SliceProp true s18_R s18_T (17476,3,[2,3],false) := mkSlice (w := 2) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(13107,4,[0,2,3],false),(3855,4,[0,3,1],false),(17476,3,[2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [65568]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,6,8,9,10],[0,2,11,13,14])
set_option maxRecDepth 100000 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,64,256,512,1024]
def s18_QM : List Nat := [1,4,2048,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 3 3 31 6 5 32 34636833 1073741823 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_5 : List (List Nat) := [[0,1,2]]
def s18_d_5 : List (List Nat) := decS s18_W 1 [205060]
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := stepQ (nl := 0) (nx := []) (decH s18_P_5 6 [1056784]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)
def s19_T : Nat := 16927037485566454504
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_s_0 : SliceProp true s19_R s19_T (255,4,[0,1,2],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(255,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,9,13,14],[1,2,10,12])
set_option maxRecDepth 100000 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,512,8192,16384]
def s19_QM : List Nat := [2,4,1024,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 15 5 4 16 69905 1048575 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P_4 : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := decS s19_W 1 [205060]
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := stepQ (nl := 0) (nx := []) (decH s19_P_4 1 [0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)
def s20_T : Nat := 2026374160659194
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_s_0 : SliceProp true s20_R s20_T (252645135,7,[0,4,1,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
theorem s20_s_1 : SliceProp true s20_R s20_T (1431655765,6,[2,1,4,3],false) := mkSlice (w := 0) s20_B s15_B s15_L (by decide +kernel)
theorem s20_s_2 : SliceProp true s20_R s20_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
theorem s20_s_3 : SliceProp true s20_R s20_T (2863311530,5,[4,1,3,2],true) := mkSlice (w := 1) s20_B s19_B s19_L (by decide +kernel)
theorem s20_s_4 : SliceProp true s20_R s20_T (1114129,3,[2,4],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
theorem s20_s_5 : SliceProp true s20_R s20_T (4456516,3,[2,4],false) := mkSlice (w := 2) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(252645135,7,[0,4,1,3],false),(1431655765,6,[2,1,4,3],false),(16711935,6,[0,1,2,4],false),(2863311530,5,[4,1,3,2],true),(1114129,3,[2,4],false),(4456516,3,[2,4],false)]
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := decC 35 [4505799456194640,0x1210010310031110,0x1011004203112003,0x3100211100322100,4549193629729,0x2031002011002121,72112642636910848,81069329584619553,0x2004211032004233,0x433211200422103,0x1131230043110320,0x2004331012005203,0x211210200312322,81383652220605216,0x2103003113122004,5517841]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,6,7,9,12,13,16,17,18],[0,2,8,11,14,15,19,21,22,24,25,26,27,28,29])
set_option maxRecDepth 100000 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,64,128,512,4096,8192,65536,131072,262144]
def s20_QM : List Nat := [1,4,256,2048,16384,32768,524288,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 35 35 32767 11 15 32768 (ofL [35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffffff00ffffff00,0xff000000ff0000,0xcccccc00cccccc00,0x3333330033333300,0xffffaaaaffffaaaa,0x5555000055550000,0xff00aa00ff00aa,0xff55ff00ff55ff00,0xcc00cc00cc00cc,0xcccc0000cccc0000,0xffffccccffffcccc],[0xcccc0000cccc,0x3333000033330000,0x3333cccc3333cccc,0xcc88cc88cc88cc88,0x3322332233223322,0xddddccccddddcccc,0x8888cccc8888cccc,0xff00cc00ff00cc,0xbbbbaaaabbbbaaaa,0xffffffaaffffffaa,0x5555550055555500,0xaaffaaaaaaffaaaa,0x55000000550000,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xffaaffaaffaaffaa],[0xffccffccffccffcc]]
def s20_P_5 : List (List Nat) := [[1,27,34,0]]
def s20_d_5 : List (List Nat) := decS s20_W 6 [0x1390426651042296,0x6551072661302995,5566955393138]
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := stepQ (nl := 0) (nx := []) (decH s20_P_5 6 [78112]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 6 = s20_d_5.length := by decide +kernel
def s20_P_6 : List (List Nat) := [[0,1,2,8,13,35,36,38,39]]
def s20_d_6 : List (List Nat) := decS s20_W 24 [0x271302b95130a925,0x913042675091304,0x5130c92513042296,0x97139304261302d9,0x1304219675130421,0x9130592610426496,0x302897961042e956,0xa51304271304f951,0x1307265130421a70,0x8551302861307255,0x2a26751042661302,334536674579204]
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := stepQ (nl := 6) (nx := s20_x_5) (decH s20_P_6 130 [0x610f0510f02510f0,0xc10f0250120610f0,0xf0710f05c10f0202,0x1810f12810f10710,0x10201602a10f0202,0xd10f0d10f1010106,0x101520f010e10f10,0x520f01910f0910f0,0x20f02f10f1f10f1,0x7130130125010120,0x20f0404108131387,0xf0120f0404820f8,0x26102820f871012]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 24 = s20_d_6.length := by decide +kernel
def s20_P_7 : List (List Nat) := [[0,1,2,4,3,6,12,56,7]]
def s20_d_7 : List (List Nat) := decS s20_W 13 [0x130425a61304a426,0x913042616a30426,0x17a3042613042196,0x1304592613042496,0x1304279669130426,0x6513042613042896,1246246]
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := stepQ (nl := 24) (nx := s20_x_6) (decH s20_P_7 188 [0xf0101010f1010f0,0x2110f0101110f101,0x20f020210f0110f0,0x3232020210f420f3,0xf0210101900f232,0x720f2620f520f090,0xf25920f12820f023,0xf05010153250a20,0x310f10310fc20fb2,0xa00f0101a00f0101,0x1410fd20f1a00f10,0x1410fe20f101410f,0xfe20f0b00f0b00f0,0x610161f20f040b00,0x3130f016030f161,0xf030f0f00f10f00f,0x20f520f0500f0f00,0x500f2330f02230fb,73518794272735489,0x774500f730f630f,0x748101a30f2930f,0xd20f48c20f620f18,122159361]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 13 = s20_d_7.length := by decide +kernel
def s20_P_8 : List (List Nat) := [[4,14,3,35,36,37,38,39,40]]
def s20_d_8 : List (List Nat) := decS s20_W 1 [1246245]
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := stepQ (nl := 13) (nx := s20_x_7) (decH s20_P_8 22 [0x20f8217602501430,0x20fc20fb20fa20f9,0xf20fe20f21d]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)
def s21_T : Nat := 12154274953883855020
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,11,15],[6,9,10])
set_option maxRecDepth 100000 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,2048,32768]
def s21_QM : List Nat := [64,512,1024]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 7 5 3 8 4681 32767 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P_3 : List (List Nat) := []
def s21_d_3 : List (List Nat) := decS s21_W 1 [205060]
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := stepQ (nl := 0) (nx := []) (decH s21_P_3 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)
def s22_T : Nat := 12163282290579646668
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,11,13,15],[5,9,10])
set_option maxRecDepth 100000 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,64,2048,8192,32768]
def s22_QM : List Nat := [32,512,1024]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 7 5 3 8 4681 32767 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P_3 : List (List Nat) := []
def s22_d_3 : List (List Nat) := decS s22_W 1 [205060]
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := stepQ (nl := 0) (nx := []) (decH s22_P_3 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)
def s23_T : Nat := 16910990903629310112
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,0,16)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_s_0 : SliceProp true s23_R s23_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s23_B s12_B s12_L (by decide +kernel)
theorem s23_s_1 : SliceProp true s23_R s23_T (858993459,4,[0,4,2,3],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
theorem s23_s_2 : SliceProp true s23_R s23_T (252645135,4,[0,4,1,3],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
theorem s23_s_3 : SliceProp true s23_R s23_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s23_B s3_B s3_L (by decide +kernel)
theorem s23_s_4 : SliceProp true s23_R s23_T (1431633920,4,[2,3,1],true) := mkSlice (w := 16) s23_B s17_B s17_L (by decide +kernel)
theorem s23_s_5 : SliceProp true s23_R s23_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) s23_B s6_B s6_L (by decide +kernel)
def s23_Z : List SliceD := [(3435973836,6,[0,2,3,4],false),(858993459,4,[0,4,2,3],false),(252645135,4,[0,4,1,3],false),(65280,4,[0,1,2],false),(1431633920,4,[2,3,1],true),(13369548,3,[0,4,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := decC 12 [0x210140040050030,0x1310000031110002,0x1401031001011003,66048]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[5,7,11,13,14,16,18,19,21,25,30],[2,3,4,6,8,9,10,12,20,22,24,26,28])
set_option maxRecDepth 100000 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [32,128,2048,8192,16384,65536,262144,524288,2097152,33554432,1073741824]
def s23_QM : List Nat := [4,8,16,64,256,512,1024,4096,1048576,4194304,16777216,67108864,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 12 12 8191 11 13 8192 (ofL [4504149450301441,144132782409646112,1024]) (ofL [1152921504606846975,1152921504606846975,8388607]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcc00cc00cc00cc00,0xcccccccccccccccc,0x5050505050505050,0x5500550055005500,0xf000f000f000f00,0xfffff0f0fffff0f0,0xfafafafafafafafa,0xf0f00000f0f0000,0xc8c8c8c8c8c8c8c8,0xf5f0f5f0f5f0f5f0,0x30f030f030f030f0,0xffffcc00ffffcc00],[0xafaaafaaafaaafaa,0x32fa32fa32fa32fa,0xf0f0c000f0f0c00,0x33ff30f033ff30f0,0xeeaaeeaaeeaaeeaa,0xfcf0fcf0fcf0fcf0,0xfaaafaaafaaafaaa,0xf000f000f000f000]]
def s23_P_4 : List (List Nat) := [[0,1,3]]
def s23_d_4 : List (List Nat) := decS s23_W 9 [0x5320189520391295,0x1595349041530476,0x4791520419956920,0x2041a95090418530]
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := stepQ (nl := 0) (nx := []) (decH s23_P_4 8 [16843265]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 9 = s23_d_4.length := by decide +kernel
def s23_P_5 : List (List Nat) := [[1,0,3,2,14,19,10,12,15]]
def s23_d_5 : List (List Nat) := decS s23_W 17 [0x3203915321903916,0x1905129632190416,0x6320416632057662,0x4163041753249051,0x59632c90416320b9,0x4185692041532041,0x2d90516092041530,0x9205186320579163,0]
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := stepQ (nl := 9) (nx := s23_x_4) (decH s23_P_5 71 [0xf73012d00f076060,0x1381241201341700,0x1201020121420180,72355570280100128,0xf215010210f110f2,0xb00f251410f2500,336143]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 17 = s23_d_5.length := by decide +kernel
def s23_P_6 : List (List Nat) := [[0,2,1,4,14,15,9,16,17]]
def s23_d_6 : List (List Nat) := decS s23_W 8 [0x6320516632190516,0x9516320415320517,0x205153205186320e,8675038473]
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := stepQ (nl := 17) (nx := s23_x_5) (decH s23_P_6 95 [0x14d00fc00f800f31,0x1303120361312025,0x71013210f2031687,0xf300f0120310f20,0xf2310f084300f241,0x710f0500f610f510,0x232a10f1910f810f,0xf202021b10f2301,0x910f500f1c10f081,0x51700f0101c10f03,7343875]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 8 = s23_d_6.length := by decide +kernel
def s23_P_7 : List (List Nat) := [[2,0,6,12,13,14,15,16,17]]
def s23_d_7 : List (List Nat) := decS s23_W 1 [3278101]
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := stepQ (nl := 8) (nx := s23_x_6) (decH s23_P_7 16 [0x10f0817620514302,3215122]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)
def s24_T : Nat := 1072682315947372258
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,13,29)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_s_0 : SliceProp true s24_R s24_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s24_B s9_B s9_L (by decide +kernel)
def s24_Z : List SliceD := [(4294901760,6,[0,1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[6,10,13,14,17,21,25],[2,12,19,20,24,29,30])
set_option maxRecDepth 100000 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [64,1024,8192,16384,131072,2097152,33554432]
def s24_QM : List Nat := [4,4096,524288,1048576,16777216,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 7 7 128 4432676798593 562949953421311 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s24_P_6 : List (List Nat) := [[0]]
def s24_d_6 : List (List Nat) := decS s24_W 1 [4399365]
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := stepQ (nl := 0) (nx := []) (decH s24_P_6 1 [0]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)
def s25_T : Nat := 549447538443290528
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_s_0 : SliceProp true s25_R s25_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(52428,5,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[5,7,8,9,10],[0,3,4,11,12,15])
set_option maxRecDepth 100000 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [32,128,256,512,1024]
def s25_QM : List Nat := [1,8,16,2048,4096,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 63 5 6 64 17043521 1073741823 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P_5 : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := decS s25_W 1 [205060]
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := stepQ (nl := 0) (nx := []) (decH s25_P_5 1 [0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)
def s26_T : Nat := 3182967604875373612
def s26_R : List Nat := [0,1,2]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_s_0 : SliceProp true s26_R s26_T (170,3,[1,2],false) := mkSlice (w := 1) s26_B s1_B s1_L (by decide +kernel)
def s26_Z : List SliceD := [(170,3,[1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxRecDepth 100000 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,32]
def s26_QM : List Nat := [1,2,16,64,128]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 31 2 5 32 33 1023 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s26_P_3 : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := decS s26_W 1 [8451]
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := stepQ (nl := 0) (nx := []) (decH s26_P_3 1 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)
def s27_T : Nat := 1880844493789993498
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_s_0 : SliceProp true s27_R s27_T (51,3,[0,2],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(51,3,[0,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,16]
def s27_QM : List Nat := [1,4,32,64,128]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 31 2 5 32 33 1023 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s27_P_3 : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := decS s27_W 1 [8451]
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := stepQ (nl := 0) (nx := []) (decH s27_P_3 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)
def stop_T : Nat := 73521018296072714
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,1,5),(3,4,12),(4,0,16),(5,4,36)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,10,[0,5,2,3,4],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,9,[5,3,1,2,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,9,[0,5,2,1,4],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (12297829382473034410,8,[4,1,5,3,2],true) := mkSlice (w := 1) stop_B s23_B s23_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,7,[0,2,3,5,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (4919131752989213764,8,[2,5,4,3],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (1080880403494997760,7,[0,4,5,1],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (14355442858917939,7,[5,0,2,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (1431655765,6,[3,1,2,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (6124988953138320640,6,[2,5,4,1],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (3674993371882992384,6,[0,5,2,4],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (2863311530,4,[4,2,1,3],true) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (176609055252640,4,[3,5,1],false) := mkSlice (w := 5) stop_B s17_B s17_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (286331153,4,[3,4,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (1426085120,4,[2,1,4],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (6124988951712235520,4,[2,4,1],false) := mkSlice (w := 40) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (1080880403243335680,4,[0,4,1],false) := mkSlice (w := 40) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (720586935663331840,4,[1,4,5],true) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (13107,3,[3,0,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (219043332147,3,[5,0,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_21 : SliceProp true stop_R stop_T (9570295239278626,3,[4,2,5],true) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_22 : SliceProp true stop_R stop_T (251662080,3,[0,4,1],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_23 : SliceProp true stop_R stop_T (19140590474100736,3,[2,4],false) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_24 : SliceProp true stop_R stop_T (844437815033856,3,[0,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_25 : SliceProp true stop_R stop_T (70643622101056,3,[3,5],false) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,10,[0,5,2,3,4],false),(6148914691236517205,9,[5,3,1,2,4],false),(18374966859414961920,9,[0,5,2,1,4],false),(12297829382473034410,8,[4,1,5,3,2],true),(281470681808895,7,[0,2,3,5,1],false),(4919131752989213764,8,[2,5,4,3],false),(1080880403494997760,7,[0,4,5,1],false),(14355442858917939,7,[5,0,2,4],false),(1431655765,6,[3,1,2,4],false),(6124988953138320640,6,[2,5,4,1],false),(3674993371882992384,6,[0,5,2,4],false),(2863311530,4,[4,2,1,3],true),(855651072,4,[0,2,4],false),(176609055252640,4,[3,5,1],false),(286331153,4,[3,4,2],false),(1426085120,4,[2,1,4],false),(6124988951712235520,4,[2,4,1],false),(1080880403243335680,4,[0,4,1],false),(720586935663331840,4,[1,4,5],true),(13107,3,[3,0,2],false),(219043332147,3,[5,0,2],false),(9570295239278626,3,[4,2,5],true),(251662080,3,[0,4,1],false),(19140590474100736,3,[2,4],false),(844437815033856,3,[0,4],false),(70643622101056,3,[3,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 496 [9297472220893313,0x131600d00e00600f,0x2111700700310112,0x321170040210160,0x21700612001600c,0x1700304002112703,90076472787010321,0x3031013031317042,0x3001702031302011,0x1433211270212170,0x6010216031116005,0x1300b03211801001,0x430211270001421,0xd040111020010226,0x4231303121602001,0x411200260202160,0x3021011040032127,0x2012303221803231,0x3270090303130510,0x1137032013040231,0x3103232304004332,4556449472778512,0x1220026050131023,0x4122003103032304,0x1303210403110201,0x2040121043014054,0x1106415102013005,0x230310203230303,0x2216043311042131,0x3112705413102303,0x1200510201200423,0x7040221326051320,0x5412102104213132,0x1513201300411120,0x65341141030064,0x1201031104114102,0x2110211201200413,9310046830821441,0x4121204101205214,0x1310230411201200,0x6051220010236020,0x5112001023603021,0x421200513421200,4790646287237201,0x5013232304011203,0x1412300210412210,0x3041241320065320,0x1032106523102013,76650409315271184,9308470828531779,0x2004111005214122,0x1300201100411412,0x1020130061020141,0x6215102013002115,0x1303230540201200,0x65041120130052,0x2604031205124032,0x541211200420311,0x3121021021141220,0x4132005114032004,0x2201300310110501,0x2023041011062141,0x1105213102305013,9099772998714418,81402344437321761,0x3305422102106102,0x201300601323310,0x3321010112064351,0x1402014232302104,0x1300411421200321,90408581903762208,0x1105334112003605,0x1210421412200402,0x5321141230053040,0x3033103301031206,0x200512403220621,0x41140120051142,0x2012006132014123,0x2200201413200410,0x3053240221040141,0x4122014004213232,0x423103200763211,0x1320130031131226,0x2205413102105105,0x523411200533411,0x1210042110042310,0x1004101002111002,0x1202200412100413,0x2141020010110042,0x2112005214132005,0x260541212200543,0x43320125031120,0x4202006102014123,0x2200201213200512,0x3053241221041121,0x4102013005223102,0x541522310330621,0x1320130040221026,0x4112112013002115,0x1403200511403220,0x1021041121120041,0x2004102022005312,0x510401200523401,90654735087174432,0x1032005401012001,0x1200421103200541,0x50241320054021,0x5105432014004011,0x411510421300741,0x6021010054121020,0x2033032301001022,0x210210210303210,0x62241220130030,0x2132006134214123,0x653411410320541,0x341220020241220,0x4212005431012004,72919628385355026,85575347010278192,0x2024133006125402,0x3100501430210651,0x331030333000021,0x4322105322102102,0x640201213300210,0x221042210042010,0x1204112022002104,0x1320411423200433,0x4330321064353320,0x2106104212013005,0x522303210310210,90637142348542754,0x2014005012102005,0x3421300752412510,0x2320020310060151,0x2004214232001014,0x330202100410412,0x1020140042132331,0x4212012007415135,0x1203200423202200,0x1212054220320054,0x1024605422132003,0x201320633511200,0x4131021031063154,0x3006432012133006,0x1423200612403411,0x2063241221031020,0x2013206415332013,0x411410220650431,0x3112065141341230,0x2003112001023604,0x212412200211212,0x1020140030210226,0x2014313207526415,0x631510201320643,0x104334322102101d,0x4124132203004122,0x1200601522412300,0x4121043231042042,0x3111204321032106,0x730641510201420,0x331061320143132,0x2132013004312101,0x3210402412210652,0x50142220043110,0x4022103104114132,0x210432103310632,0x1340065343221031,0x2100a06106432012,0x1403412300433103,0x1320041143120061,0x6235014133005012,0x3200601413412300,0x40141020020241,0x5231012005134012,0x2103200521103200,0x1120054021220054,0x2004234122005422,0x410413200542212,0x2130021040241231,0x4234222006524204,0x310520311312360,0x3221031064130321,0x6514302103106415,0x741510513201400,90936347251179810,0x3102005104312205,0x623541310330541,0x236050231220036,0x5102014002003121,0x201423330733641,0x6064020143132061,0x5214313202003122,0x3220533401220613,0x2010143120053140,0x6305412103103011,0x721510513201400,0x3322041131243332,0x1024603121104114,0x2210410653311200,0x1120036071063240,0x6105324023105433,0x3400201312433320,0x1232074161020121,0x5433012206214333,0x1413200431433220,0x65143321031043,0x5102015005413202,0x210310841513641,9293150409802051,0x3103124332023203,0x3421300310210402,0x1054130021031253,0x5134312203104022,0x1200210433103310,0x1052243021053341,0x5114302005124302,0x741510211201520,0x3064151020152083,0x2014313214206217,0x3613201321420743,0x1031230210236063,0x3113606322104323,0x211201520502420,0x1020152083074151,0x4333206217306415,0x3201433320633201,0x2064320143332065,0x1002606315432013,0x2310412302260433,0x1320132063221043,0x2601003122605335,0x3421310330312102,0x2063141020132065,0x2014006314122013,0x1312320741630510,0x1043310331063340,0x2204102012133002,0x510301220540301,0x4332122051330122,0x3122205413122205,0x310210402310411,0x1142130053141322,0x2103104022106305,0x501433210503431,0x4221020054130021,0x4102104102132005,0x12a0402412210501,0x3041120036021120,0x7104313212015205,0x1510543201500852,0x3332120142083374,0x4313212014207415,0x1321540201420752,0x5043132120142043,0x7315403212014207,0x763321510201420,0x1350065342131033,0x5008416106432012,0x841730510543201,0x5274163051020150,0x7306415102015008,0x641300210310852,0x31062054130031,0x4113022606125413,0x2302260433102260,0x226031110026031,0x2604003112603111,0x431100260402312,85905944114954790,0x6325102013006102,0x730641510201400,0x2076343251020140,0x4333206334014313,0x3421312320610431,0x65342131030063,0x3133006534213133,0x401433220610421,0x343122043140322,0x3202005014332205,0x200532420200501,0x42131320042131,0x4213006204114213,0x3411423300633511,0x1320054021320065,0x5305204013105413,0x411300543213200,95178198366945618,0x3231004213032006,0x432100433432210,0x54110120031310,0x5204112005034112,0x411200543213200,5786146308179]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,9,11,12,13,14,15,16,17,18,19,24,25,33,35,36,37,38,39,41,44,45,48,50,56],[0,2,4,5,7,8,10,20,23,26,27,28,29,30,31,34,40,42,43,46,47,49,51,52,54,55,57,58,59,60,61,62])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,16777216,33554432,8589934592,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,17592186044416,35184372088832,281474976710656,1125899906842624,72057594037927936]
def stop_QM : List Nat := [1,4,16,32,128,256,1024,1048576,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648,17179869184,1099511627776,4398046511104,8796093022208,70368744177664,140737488355328,562949953421312,2251799813685248,4503599627370496,18014398509481984,36028797018963968,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 496 496 4294967295 26 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4503599627370495]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xffff0000ffff0000,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffffffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcc00cc00cc00cc00,0xfafafafafafafafa,0xfafafafa00000000,0xffff00000000,0xfafa0000fafa,0xfffff0f0fffff0f0,0xfffffffff0f0f0f0,0xffffffffffff0000,0xfffffafaffff0000,4278255360],[0xff000000ff00,4210752250,0xcccccccccccc0000,0xffff000000000000,0xffffcc00ffffcc00,0xfcf0fcf0fcf0fcf0,0xf0f00000f0f0000,0xfafafafaf0f0f0f0,4294901760,4042322160,0xfffff0f000000000,4294963440,0xffffaaaaffffaaaa,0xa0a0a0a0a0a0a0a,0x33ff000033ff0000,0xf0f0fffff0f0f0f0],[0xfafa0000fafa0000,0xfafa0000fafafafa,0xffffffff0000ff00,0x33ff33ff00000000,0xffffffff0000,0xffff0000ffffff00,0xaaaaffff00000000,0x5555000055550000,0xfffff0f0f0f0f0f0,0xffff0000fffffafa,0x33ff32fa33ff0000,0xf0f0f0f00000000,0xfffff000fffff000,0xf000f000f000f000,0x5000500ff00ff00,64250],[0xff00ff0000000000,0x33ff30f033ff30f0,0x5050000ffff0000,0xffffffff55550000,0xccccc8c8cccc0000,0xaaaaaaaaffffaaaa,0xfafa00000000,0x5555555500000000,0x32fa32fa32fa32fa,0xffff0000f0f0f0f0,0x33ff33ff33ff0000,0xfafafffa0000ff00,0xffff0000f0f0,0xffff0000fffff0f0,0xf0f0a0a0f0f0a0a,0xffffffffaaaaaaaa],[0xff000000ff00ff00,0xfafafafafafa0000,0xf5f5f0f0f5f5f0f0,0xf0f0ffff00000000,0xffffffff0f0f0000,0xfffffffff000f000,0xff000000ff000000,0xffffffffcc00cc00,0xff00f000ff00f000,0xfffffffffffff0f0,0xfafafafa0000fafa,0xf0f00000f0f0f0f0,0xfffffafafffffafa,0x5555505055555050,5497558204160,0xcccccccccccc0404],[0xfafa00fafafa00fa,0xafafaaaaafafaaaa,0xffff0000f0f00000,0x32fa32fa00000000,0x505ffff00000000,0xfffffafa00000000,0xffffcc0000000000,0xf0f00000f0f0,0xfafafafa0000fa00,0xfa00fa00fa00fa00,0xf0f0f0f0f0f0000,0xf0f0f0f0fffff0f0,56049323225850,57170309677056,0xfffffcf0fffffcf0,0xff00ff00f000f000],[0xffffff00ffff0000,0xfa000000fa00,0xffffffffff00f000,0xcccccccc0c0c0c0c,0xf0f00000000,0xf000fffff000f000,0xfffff0f0ffff0000,0xf0f0f0f0f0f00000,0xffffffffff000000,0xf000f000f000f00,0xfafafafa00fa00fa,0xfffffafa0f0f0000,0xfffffcf000000000,0xffff000005050000,0xf3fff0f0f3fff0f0,0xfffffffff0f00000],[0xf0f0f0f000000000,0xfafac800fafac800,0xfefafefacc00cc00,0x33ff33ff30f030f0,0xfffff0f000ff00f0,0xcc00ffff00000000,0x5050505050505050,0xffffffff0000fa00,0xffff00fff0f000f0,0xfafa0000fafafa00,0xf0f00000f0f0a0a,0x33ff32fa33ff32fa,0xfafafafafafa,0xffff0000f000,0xffffaaaa00000000,0xf0f00000f0f00000],[4243651824,0x5050000fffff0f0,0xff00ff00ff00f000,0xf0f0fff0f0f0fff0,0x5500550055005500,0xfefacc00fefacc00,0xfa000000fa00fa00,0xfafa000000fa,0xffff00000000ff00,0xff00ff00ff00,0xfffff000f000f000,0xccccccccccccc0c0,0xaaaafafaaaaafafa,0xffffcc00cc00cc00,4294963200,0xcf0fcc00cf0fcc00],[65280,0xfafafafaf0f0fafa,0xfffffffffafa0000,0xcccccccc0c0c0000,0xffff00ff00000000,4294945450,0xaaaaaaaafffffafa,252641280,0xffff0f0fffff0000,0xffff32faffff0000,0xcc00c800cc000000,0x330037003300ff00,0xccccc8cccccc00cc,0xcd05cd0500000000,0xfa00fffffa00fa00,0xfffffafaffff00fa],[0xfafa0000fffaff00,0xff00fa00ff000000,0xcc00ffffcc00cc00,0xfffffa00fffffa00,4294966512,0xfffffffffffff000,0xf0ffffff0f0,0xfffffffff000ff00,0xf0f0000ff0fff00,0xffff0000aaaa,0xf000ff00f000ff00,0xff00ff000000ff00,0xa0a0a0a0f0f0a0a,0xaaaaaaaa0000aaaa,0xf0ff0f00f0ff0f0,0xf0f0f0ff0f0f0f0],[0xaaaaaaaafafafafa,61680,0xf0f00000ffff0000,0xc0ccccc0c0ccccc,0xf00ff000f00ff00,0xc800fafac800fafa,0xfffffffffcf0fcf0,0xf3fff3fff0f0f0f0,0xf0f0000fffffafa,0xdd55cc00dd55cc00,0xfffafafaff000000,0x30f0000030f0000,0xffffff00000000,0xfff0fff0f0f0f0f0,0xf0f0c000f0f0c00,4294966010],[0xf0fffff00000000,0xff00f0fffff0f0,0xfafafafaaaaaaaaa,0xf0f0f0f00000f0f0,0xffffffff55005500,0xfaaafaaafaaafaaa,0x4000400fcf0fcf0,0x32fa32fa30f030f0,0x5050400ffffcc00,0xfafa00faf0f000f0,0xffff0000fa00,0xffffffff0500ff00,0xcd05cc00ffffcc00,0xffff0500ffffff00,0xfafafffaf0f0fff0,0xf000fffffffff000],[0xfffffafa00ff00fa,0xcc00fefacc00fefa,0xffff0000fffffa00,0xfafa00fa00000000,0xffff32faffff32fa,0x32fa000032fa0000,0xfffffcf0f0f0f0f0,0xf0f0f3fff0f0f0f0,0x500ff000500ff00,0xfffff0f0f5f5f0f0,0xff00f000f000f000,0xf000ff00f000f000,0xfafafafa0a0a0a0a,0xfa0000fafa,0xfffffa00ffff0000,0xfaaafffff000f000],[0x55000000ff00ff00,0xf555f000f555f000,0x55550000ff55ff00,0xcc00cf0f00000000,0xfffff00000000000,0xf000f000fffff000,0xf0fff0f0000ff00,0xfff00000000,4194368000,0xfffff0f005050000,0xfafa000000000000,0xfafafa00fafafa,0xffff5050ffff5050,0xfafafffff0f0f0f0,0xffff0000aaaa0000,4294953984],[0xfafaaaaafafaaaaa,0xf0f0fffff0f00000,0xf0f0f0f0ffff0000,0xffff000000ff0000,0xaaffaaff00000000,0xffffffff0000f0f0,0xfffffafff0f000f0,0xffffcd05ffff0000,0xfffffefaffffcc00,0xfbfffafa33ff0000,0xfafa0000f0f0f0f0,0xcc00cc00cc00fefa,0xccccc8c80c0c0000,0xfcf0fffff0f0f0f0,0x30f033ff30f030f0,0xfafafa00fafa0000],[4042326000,0xffff00fafffffafa,0xdd55dd55cc00cc00,0x33ff30f000000000,0x33ff33ff030f0000,0xcc00cc00cc000000,0xff0000000000ff00,0x330033003300ff00,0xffff00000000f0f0,0xcccccccccccc0c0c,0xcccccccccccc00cc,0xc0ccccc0c0c0c0c,0xffff0000cc00,0x5050505f0f0f0f0,0xfa00fafafafafa,0xa0a0a0affff0a0a],[0x33ff22aa33ff22aa,0xffffffffffffcc00,0xffffffff33ff0000,0xf0f00000f0f0f00,0xaaaaaaaa00000a0a,0xff0fff000f0f0000,0xfafafafafafaaaaa,0xff00ff00ff000000,4210688000,0xf0f000000000000,0xff0000ffff0000,0xffffffff50505050,0xeeaaeeaaeeaaeeaa,0xfefaccfacc00cc00,56053533965050,0xfafac800fafafafa],[0xffff0000fcf0fcf0,0xfefacc00fefafefa,0xf0f0fffff0f0faf0,0xfafafafaf0f0faf0,0x323232323232fafa,0xfa00fa00fafafa,0xfffffffff000,0xfffffafaff00f000,0xf0fff00f000,0xfffffcf0fcf0fcf0,0xfcf0fffffcf0fcf0,0xf3fff0f0f0f0f0f0,0xfafafafac800c800,0xfffff0f0fcf0f0f0,0xf0f0fffff0f0fcf0,0xfefacc00cc00cc00],[0xfa00fa00f000f000,0x33ff30f030f030f0,0x505ffff05050000,0xfafafffffafa0000,0x30f020a030f020a,0xf3fff2faf3fff2fa,0xfffffaaaf000f000,0x55550000fffff0f0,0xaaaaffff0000ff00,0xaaaaffffa000f000,0xfff00000aaa,0xfffff000faaaf000,0xfffffaaa00000000,0xaaaaafff00000000,0xaaaaaaaafffffaaa,0xffff0000f000f000],[0xaaaaffffaaaafaaa,0xfaaafffffaaafaaa,5501836394240,0xfffffcf0cc00cc00,0xfffff0f0ff00ff00,0xffffffff000,0xf0f00000f0ff0f0,0xfffff0f0f0f00000,0xfafafafafa000000,0x33ff000000000000,0xffff0000cc000000,0xfffffffffa00fa00,0xffff050500000000,0xfffffffff0f0fff0,0xfffff0f0f0f0,0xfa00fa0000000000],[0xf0fffffff0f0f0f0,0xfffff0fff0f0f0f0,0xa0a0a0afffffafa,0xffffaaaaf0f0a0a0,0xfffffafaf0f0f0f0,0xfdf5fcf0fdf5fcf0,2852192000,0x50500000f0f0f0f0,0xaaaaffffa0a0f0f0,0x33ff33ff22aa22aa,0xfffff0f0fafaf0f0,0xf0f0fffff0f0fafa,0xf0f05050f0f0000,0xfafaf0f0fffff0f0,0xf555f555f000f000,0x5555ff550000ff00],[0xfefafefaf0f0f0f0,0xeeaaeeaa00000000,57170309689584,0xbbffaaaabbffaaaa,0xffff33ffffff0000,0xfffffaaafffffaaa,0x5555500055555000,0xffff0000f0000000,0xf00ff00ff00,0x33ff33ff33ff30f0,0xff000000f000,0xcc00cc00ffffcc00,0xff00fa00ff00fa00,0xf0f000000000f0f0,0xaaaaaaaaaaaafafa,0xffffffff0000fafa],[0xff00ff0005000500,251662080,0xf0f0f0f0f0f0,0xfafafafafffffafa,0xafafafaf00000000,0xfffffffff5f5f0f0,0xf0f0f0f05050000,0xf0f0f0f0a0a0a0a,0xf5f5f5f5f0f0f0f0,0xffff5555ffff0000,0xaaaa0000ffff0000,0xf000f000ff00ff00,0xfff0fff00000000,0xf0fffff0f0f0000,0xf0000000f00,0xffff0f0f00000000],[0xf0f0f0f0fff0fff0,0xffff00000f0f0000,0xfff0f0f0fff0f0f0,0xffffffffffffaaaa,0x5555555555550000,0xc800c800c800fafa,0x404cccc0c0c0c0c,0xfefafefafcf0fcf0,0x32faffff00000000,56050178470650,0x32fa000032fa32fa,0x32fa0000fafafafa,0xfffffafaffffc800,0xfafa0000fafa32fa,4042324730,5501600464880],[0xfafafafa0000,0xfafa00000000fafa,0x11551050fffff0f0,57174604631040,0x33ff33ff33ff3000,0xc0ccccccccc0c0c,0xcd050000cd050000,0xfafafafa00000a0a,0xfaff00ff00000000,0xfffaff00fafa0000,0xffff05ff00000000,0x404cccccccccccc,0x500ff00ff00ff00,0xfff0fff0f5f0f5f0,0xfafa0a0affff0a0a,0xfffff0f055005000],[0xf0f0ffff50005500,0xfffff0f055550000,0xcccccccc4c4c0c0c,0x8c8ccccc0c0c0c0c,0xd050c000d050c00,0xfefaf0f0fefaf0f0,0xf0f0fefaf0f0fefa,0xffffeeaaffff0000,0xffff0000ffffeeaa,0xfefafefa00000000,0xfffffffffcf00000,0x30fffff00000000,0xfffffcf0ffff0000,0xffff0000fcf0,0xffff0000fffffcf0,0xf0f0e0a0f0f0e0a],[0xf5f5f4f0f5f5f4f0,0xffffcc00f0f0c000,0xf3fff0f000000000,0xcc00ffffc000f0f0,0xfffff0f0cc00c000,0xf3ff0000f0f0,0xbbffbafabbffbafa,0x1155105011551050,0xcc00cf0fcc00cc00,0xefafeeaaefafeeaa,0xffffcc00fcf0cc00,0xcc00ffffcc00fcf0,0xfaaafaaa0000faaa,0xaaa0aaa0fff0aaa,0xf0ff0f000000000,252702960],[0xccccc8c8cccc8888,0xf0f0000f0f00000,0xf0f0000f0f0,0xffff0f0ff0f0,0xaaaaaaaa0000fafa,0xaaaaaaaa0f0f0a0a,0xf0f0f0f00000,0xff00ff000000,0xf0f0fffffffff0f0,0xf0f0f0f0000,0xf0f0f0f0f0ff0f0,0xf0f00000fffff0f0,0x5ff000005ff0000,0x5ff05ff00000000,0xf0f0f0f0fafafafa,0xffffffffffff5050],[4294922320,0xffffffffafaf0000,0xffff00005050,0xffffafafffff0000,0xffff505050505050,0xafafafafafaf0000,0x50505050ffff5050,0x5050ffff50505050,0xf5f00000f5f0,4126209520,0xf0f05000f0f0500,4294923520,0xfafff0f0fafff0f0,0xffffffffaaff0000,0xf0f0f0f05000500,0xffff00005500],[0xfafffafff0f0f0f0,0xffffaaffffff0000,0xfff0aaa0fff0aaa,0xffffffff0f0f0a0a,252643850,0xf0f0a0affffaaaa,0xffffaaaa0f0f0a0a,0xf0f0a0a0ffffaaaa,0xff00aaffffaaaa,0xffffaaaa00ff00aa,0xf0f0f0f0fffffafa,4126535920,0xf0f0f0f050500000,2694902000,0xff00ff0055000000,0xf5f5f0f055550000],[0x55550000f5f5f0f0,0x5f5f0f0f55550000,0xff55ff0055550000,0xffff0f0fffff0a0a,0xfffff5f5fffff0f0,0xf5f50000f0f0,0xf5f55555f0f00000,0xaaaaa0a0fffff0f0,0x5555f5f50000f0f0,0x5f5f55550f0f0000,0xff555555ff000000,0xe0a0e0a0e0a0e0a,0xeeaa0000eeaa0000,0xeeaa0000eeaa,4004179626,0xfefafefafefafefa],[0xfcf00000fcf00000,0xfcf00000fcf0,0xfcf0fcf000000000,0x30f030f00000000,0xffffeeaaffffeeaa,0x5555440055554400,872349696,0xf0f0f0f0c000c00,0xcc000000ffff0000,0xcf0fcf0fcc00cc00,0xffffffff0fff0000,0xffff0fffffff0000,0xfff0fff0fff0000,0xfffffffffafaaaaa,0x5555555550500000,0xccccc8c8ccccc8c8],[0xff0fff00000000,0xffffffff00000f00,0xfffff0ff00000000,0xfffffff0fffff0f0,0xfffff0f0fffffff0,0xf0f0fffff0f0,0xfffff0f00000f0f0,0xff00ff00ff00f0,0xfff00ff00000000,0xf000000ff00ff00,0xfffffafaffffaaaa,0x5555505055550000,0xf0f0f0fffff0000,0xfffffffffff0f0f0,0xffffff00f0f0f0,0xaaaaaaaaafafaaaa],[0xffffaaaafffffafa,0x5555000055555050,0xfafaaaaaffffaaaa,0xff0f0f0fff000000,4293980400,0xf0f0f0f0f000000,0xff00ffffff000000,0xf0f0f0f00000f00,0xfff00000f0f0,0xf0f0f000f0f0000,0xf0fff0f0fffff0f0,0xf0f00000fff0,0xfffff0f0f0fff0f0,0xaaaafafafafafafa,0xcccccccccccc8888,0xa0a0a0a00000a0a],[0xfafafafaaaaafafa,0xfafaaaaafafafafa,0xafaf0000afaf0000,0xf5f0f5f0f5f0f5f0,0xffff5500ffff5500,0xaaff0000aaff0000,0xfff00000fff0000,0xf0f0000ffff0000,0xfffffffffafafafa,0x5555555550505050]]
def stop_P_3 : List (List Nat) := [[275]]
def stop_d_3 : List (List Nat) := decS stop_W 4 [0x91b19694dad071b4,0x1950d4e91b5b194e,59675]
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := stepQ (nl := 0) (nx := []) (decH stop_P_3 1 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[497,498,499,0,496,275,431,1,101]]
def stop_d_4 : List (List Nat) := decS stop_W 34 [0xc98195b918d7d195,0x5591c9a0d19505d1,0x9071b6951c981b19,0x1b50d539071b5b53,0x195dad5907653907,0x21b1981d559f0d26,0x61969531e91b1958,0x195821b1969559e9,0x9e965b1955916e7d,0x15d1951e981b1955,0x5591e91b195591e9,0xb5b19559e961950d,0x6195821b79195821,0x5821b1950d5592c2,0x7e91b69501e91b89,0x91b5b5590b1e9650,0x50d501e91b6b507e,0x50f0d8a26507e91b,0x35d195591e925d19,0x5590b1e9bb5591e9,382438643213]
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := stepQ (nl := 4) (nx := stop_x_3) (decH stop_P_4 23 [0x5128271100054463,748832029610034]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 34 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[0,1,4,7,5,101,59,111,507,275,510,512,517,521,498,19],[99,514,519,528]]
def stop_d_5 : List (List Nat) := decS stop_W 214 [0x70d246e2d0264db6,0x60f0d264096304dd,0xfb31d8969a08a264,0x301c982d31d601c9,0xa0d196305d01c976,0x63ead01c976301c9,0x98afb6301c945d19,0x3b91c982d196301c,0xc981953b91c98196,0x7d6359b91c976b91,0x9b91c9786b90178d,0x76dd6301c975dd65,0x601c98aa196301c9,0x978aaa65901c97aa,0xd6301c3d773d601c,0x98a0d19601861973,0x1960186d7d19601c,0x301c971b6591c986,0x97a0d605d01c9786,0x6501c9781b65901c,0x3018ddc97607dd17,0x725a63125aa0d196,0x31245d5a1963ead1,0xb9176639018a6fb6,0x63b9192d21963959,0x2d821963126f7d19,0x96b91e986196b919,0x26f7d196fad18261,0x96659b9192d72618,0x91826c6d659b917e,0xaa5a6182aa5a1965,0x610bd82619659172,0x5aa0d61825aa0d19,0x6590176a2d659172,0x55d60960178a6a2d,0x600c701d60963907,0x171b6393012d619,0x5b63959076696393,0x3901781b63959076,0x171b6395901715d6,0x395907650d639590,0x2d078653902c7866,0xd08d660b00c1766f,0x96f2d07609530770,0x365d076600c76097,0x66963930703d6639,0x3907c78a6639078a,0x8ad3d6600c178a66,0x650178a1bd663907,0x79dd618d600c7c7,0x2619630755d6a663,0x28d0726b0d63075d,0x726db69a0726b0d6,0x96e2d0826196e2d0,0xd82619630f0d261,0xdb6598261981d60f,0x1822bd1969a0726,0xe9619630e965b196,0x960e986196963591,0x1821b1963269b5b1,0x1969659826196963,0x631238d61968269b,0x2c261963269b1969,0x9e3d69a082619630,0x96ca082619608261,0x192d2619601821c1,0xd19605d182619659,0x186e7d19659126a0,0x861960e9865b1960,0x96591e96195591e9,0x8265b19648d08261,0xb1968269b5b19659,0x6598267919601821,0x61b1965918215d19,0x195591821b196182,0x598261950d61821b,0x82619618238d6196,0x1b63003d2619602c,0x5901e968963017e9,0x1e98665907e96696,0x9866302c7e9660b0,0xb6017e981c69a07e,0x1821b89630721b5,0xb1826607821b696,0xb79630721b50d659,0x6630721b69630721,0xb18269b69a59072,0xd2c7660b018613d6,0x79602c7260963058,0x88ad3d266088a26,0xe965b6590176e7d6,0x5d6017e981b65907,0x17e91b659017e91,0x50d65901e966b659,0x2c7e98665907e96,0x7821b5b607808d65,0x1b50d601821b6b60,0x960182c3e1b60782,0x5902c726607821b7,0xd2c786602c726db6,0x66304dd770d26058,0xd26096307addf0d,0x2669a076a609607f,0xf3d7260969a078a,0x25d622d1823bd196,0x5901735d63959017,0x7995dad590175639,0x178a1bdd3e600c1,0x190a601860d190a6,0x6018bb190a601899,0xd251965918bb190a,0xb18260d196591f0,0x196963591e9bb196,0x91e955b196591e95,0xb195591e98bb1965,0x185de95196591e9b,0x96591e951950d659,0x8225d1965912c251,0x965918235d196591,0xb1e9555901e9bb8,0xbdd6590b182bb659,0x17e925d65901e9bb,0xb65901e9bb6b6590,0xe956b65901e960d6,0x5901e95cdd6590b1,0x260d659017e935d6,0x1f0d8a256590b18,0xd64ba60264ddd096,0xa60268d640960268,0x302423d602c1d64b,0x963b2d02423d691d,0x3d2a6961a02423d6,0x691dc0d026460242,0x2642a6eddc0d0264,7320982173153488]
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := stepQ (nl := 34) (nx := stop_x_4) (decH stop_P_5 314 [0xf1f106f11f103601,0x100f1f31016f11f0,0x23030120301b1f30,0xf1f205961f1f1201,0xf5901f1f3f1f5910,0x1f61030a00f013f1,72521722985058470,0xf44f1f0310170171,0x481f5f1f05f1f4f1,0x26f1f7f1f46f1f1,0x9169016901010121,0x2040731fb61f406,0x19f1f28f1f58f1f2,0x9af1f798085af1f0,0xf791798cf1fcf1f0,0x1f1059171f1f1220,0xf1f1195ff1f190df,0x19302f895102f29d,0x402f395402f09179,0x9102f1093f1f2971,0xf1f2b1f9f1f602f0,0x9602f3951302f09f,0x802f99af1f039218,0xf08802f4049949,0x2f995f1f0101490a,0xa90ff21f49cf1f80,0x61f016904f1f6f1f,0x1019a02f40df1f1b,0x81f029ff1fa02f99,0x49c02fb02f102f15,0x4130f10a00fb02f0,0xfa02f1021089c02f,0xf21fb02f0220f302,0x90f0602fc02fa90f,0xd02fd02f390402fa,0xf1f13107f1f481f1,0xf02f29e02f291988,0xa9f02fe02f139895,0xe02f1a90720fa949,0x112f112fa91581f0,0xf112f0f02f530f10,7426]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 214 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[0,1,5,4,7,19,2,34,59,10,11,111,101,99,21,49],[43,39,154,33,94,53,42,160,145,65,242,25,267,54,501,503],[529,336,287,9,82,581,584,621,639,671,50,199,508,509,515,538],[543,552,554,555,557,564,565,568,569,573,576,586,587,588,589,591],[592,594,596,597,598,604,605,606,608,609,611,612,619,622,630,303],[634,636,642,644,655,661,668,349,670,672,673,677,678,683,686,687],[17,700]]
def stop_d_6_0 : List (List Nat) := decS stop_W 250 [0xc948963b91c94196,0x7301c94aa197b901,0x8d4aa73124aa5a19,0xe2d3026419730128,0xd419730264db81d7,0x9a3026419730122b,0x641973026419e3d7,0x6301241c1973ca02,0x6302c2646301241b,0x6018241c69a08264,0x602c82646018241b,0xd0264896ca026489,0x973070da8d264798,0xf0d26463070d2640,0x47979a0726409730,0x6365d02646308a26,0xad3d26473003d264,0x97e2d01254db7308,82550442632285505,0x9759012c25479a59,0x18a254701f0d2540,0x1d73b8d01c9769a0,0xc9731d6301c97fb3,0x6301c97fba0d7301,0xc9745d6301c97a0d,0x895301c9fb196301,0x1c97fb09701c9fb,0x971963b91c977a63,0xb901c9782d73b91c,0x731d7301c9782d63,0xb901c97873b901c9,0xc97896b901c97863,0x73b901c97097b901,0x1c9763b9d0d01c97,0xb901c9741d73d0d0,0x7aaa7301c9741d63,0x1c97aa197301c97,0x7aa09601c978aa63,0xd7301c3dc97601c9,0xc98619730177a673,0x73d701c986196301,0x5901c97673017619,0x8673d6d6d0178663,0x86601c978a0d6017,0x701786d7d601e3e7,0x1c97665901c9786,0x3d6d6d017609632d,0x44d01c9760a91767,0x978a6730ed017663,0x8973011ed766301c,0x8d017670126fbc8d,83029834658691387,0x31d730182d2631d7,0x1726f3e63930176,0x5aa0d7305d017267,0x30126a0d19730172,0x172673017245d5a7,0x301245d61973ead0,0xafb8963125afb196,0x7393016fb1970125,0x2604e7390176fb09,0xd73fa0176fb73017,0x72614e730126fb33,0xb73017295dfb7301,0x18a26fb730176a6f,0x1d73d0d01725a730,0xb9177a67301725a4,0x67393b9176197393,0x901786739301782d,0x9739b9017609739b,0x2d261973b917a261,0x97b9018261973018,0x8261973b9182d261,0x727b918261963b91,0x9b9172673b90192d,0x72673b917269b735,0x301726f7d73fad01,0xe9867b90192d7827,0x759b9178267b9017,0x178267b9178269b,0x767017826f7d7fad,0x9017295d73fab901,0x17673b90176a673b,0x3d8d017663d8db90,0x7e8d673017265dd7,0x673017e8d663b901,0x1826c6d730176dd2,0x2ed6601826c6d630,0x172c2daa5a73017,0x72624e73014bd766,0x5a739017c2d66301,0x2aa5a1973177a2aa,0x9701782aa5a7317,0x17a2d5a60172aa5a,0xa196318265a19730,0x73010bd726718265,0xbd7826735917265a,0xa7017825aa0d7010,0x1c3d72759178265,0x197ec01826197ec3,0x590172673013ed26,0xa267334e017267ec,0x634ed01766ec0178,0x1744e26730175ed6,0xd60960178e6d6630,0x3017288daa7017e6,0x726aa701826aa197,0xd70178a26aa75901,0x6a2d19730177a6a2,0x9601786a2d63017,0x93a5d07660176a2d,0xd767390701d60963,0x90176b0d639301c3,0x6db6393077a66973,0x7393018619739017,0x9017673930761969,0x5b63907866963935,0x3959017867390786,0x786796395901766,0x176639061d786639,0x63061d7e966390b0,0xf2d07653930770d6,0x12d6639076097963,0x96393ca076639307,0x61d7609639076096,0x8a67390178c66390,0x90178a6097393017,0xc76096390178a663,0x9700c1760963907,0x72618d63a5d0726,0xa60973fa0701d663,0x701d6a6630701d6,0x619730755d260973,0x126b0d197301c3d2,0x267307a261969730,0x6b0df8d728d3077a,0x7973016ed7263072,0x3077a26730726b0d,0x26630775d7a2679a,0x3ca077a26730775d,0x1931d730177a21c7,0x73070d2619601826,0xdb81d7e2d3072619,0x308261981d730726,0xa2619708261981d6,0xb70182619db73018,0x722bd1973072679d,0x6b73018c26197301,0x192d261970182619,0xb197301e98619730,0x3591826197308265,0x69b196318269b197,0x6973082679197312,0x826196963082619,0x6091974901826197,0x1970110d82660182,0x26a0d1970192d826,0xb19601e986196018,0x590182619708265]
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := stepQ (nl := 214) (nx := stop_x_5) (decH stop_P_6 1324 [0xf1d20f1d20f10101,75031777303500417,0x9010f1f030f1f01,0x2910902057030201,0x195931901999019,0x1190190119019019,0x190190a19991999,0x5936e9023761f1f,0xf302f1f3f1f22f1f,0x72571769011a3f1,0xf1f02b61f02a2d9,0x3f1f12f1f0190191,0xa971d947173b1f17,0xa94b1f14715a4f1f,0x6f1f050407050310,0x1f5040590506a2b4,0x7101a90509f1f78f,0xf0a9221f19f1f6a,0x140781f04f1f71e4,0xf10710104030af1f,0x3bbf1f10101d95b1,0x5abf1f01a9681f4b,0xa71d96b1f145a1d9,0x1ef1f0320f01a915,0x1f104059eb0f03b4,0xb141002f59eb0fff,0x20f0101010101594,0xf5040080f5010403,0xf0140080f5050102,0x504050202f50320,0xa0504d9400913405,0x404010304a95b136,0x505b2b504402f050,0x1050504050502f40,0x2f3d97b1f14602f,0xf15b83b6a0100906,0x81802f8101879702,0x31a02f879902f4b1,0x2f0ef1f702f1090,0x30141401031402fb,0x702f951f09014040,0x50404c02f1534009,0x559802f2b4d02f59,0xf404030140151459,0xf951f014ff1f0951,0x2fd02f08b1f902,0x4101030a02f1e02f,0x101f02f040414101,72427305106943760,0x1436502faf1f012f,0x41703040f0101410,0x1f140215a4f1f731,0x7a6a17a02902296f,0x2f8f1f312f212f08,0x1a9312f9f1f7121,0xa9881f312f7a1a93,0x2f1981f010171030,99099052005721153,0x21f08a0412faf1f2,0x1f189a1010512f1c,0xf9ac21f612f3b0bf,0xf84b1819a8018712,0x12f6b89a912f1812,0xf2059010612f19ab,0xf10122910512fef1,0x2c12f5901712fc61,0x912fd12f0159812f,0xd12fc12f002f1b9,0xb12fc61f0126b291,0x6501010101201010,0x1a81f2a81f102f1,0xf10230202f210101,0x1f181018a51f1a51,0x101010101e12f8a5,0x17a0120210213602,0x1010107b022f107b,0x18b51f17b87a1010,0x1f1222f8122f1810,0x2901022f721298b5,0xf059102902122f01,0x1322fe12f222f322,81793872850835728,0x202101014010401,0x7b5b130101021212,0x502f210022f402f,0x541981f050140091,0x522f4050422f401,0x622f010101050104,0x2021412021722f01,0x31f08b2031412121,0x2029b6902922f08,0x2f05ab0202059b02,0xfbb512f102ab69c2,0x51f22f69422fe22,0x50131132f021032f,0x32f0901151f10131,0x332f090101012502,0x2f0911f0101911f0,0xdb01cb0210aacb13,0x50208b3a02632f01,0xeb202050202732f0,0xe00f50514e00f020,0xa2ebba2301009010,0x2f412f120a32ffbb,0x1fc32f1bab32f252,0x2f50200c50fb4173,0x1db52722f4100ca3,0x101030303e32f010,0xf0f32f10101f32f0,0xf503142f031c1622,0x42f5031215101142,0x9e93242f031a1012,0x9171cf90f9201cd,0x2f1ed0f1a9718710,0x342f50ca442f3034,0x9108442f3ca79101,0x18138642f791317,0x3983101742f79181,0x942f10901da50631,0xf01090a40f38942f,0x9313c2c790818612,0x3ce42f5c2c7904c7,0xf17c5c4916c39139,0x52f7908c49149152,0x79831f03179189c3,0x94c83028bc3ac88c,0x10831752f807c6c7,0x812f801009010183,0xf13106b13852f831,0xa52f8222f802f952,0xcc793912fb52f101,0x52f31302ac8ec1dc,0x2f80100dfc79cc8f,34642039078]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 250 [0x269b196591826196,0x2619708267919618,0x3072619e3d79a307,0x2d2619630726e3d6,0x1973ca0726197301,0x307e965b6301721c,0x986896359017e967,0x696307e98679701e,0x49017e986707e986,0x69b5b735907265b7,0x8973017821b73072,0x9078266975901826,0x61b7359017215d75,0x635901721b730172,0x590726797301721b,0x6697359072650d73,0x18269b897359072,0x238d67078269b697,0x66307269b6973017,0x6302c782670b0182,0x79a078266302c726,0xa078266078260979,0x82633d6fa017866c,0x786a66017821c601,0x2d72670188a26601,0x705d017826759019,0x86e7d65901726a0d,0x986707e9865b6017,0x659017e96659017e,0xe987ed66017e96db,0x7826607e98679607,0xb759078265b748d0,0x16ed7826078269b5,0x61b7590178215d70,0x659017821b701782,0x9018266b7017821b,0x650d759078267975,0x782679db7590782,0xc782660178238d67,0x89530b017613d702,0x6ca0726896012d26,0x6a609897fa017689,0x68960176a6896017,0x17613d89798d072,0x6896017613d8960b,0x770da8d26709d017,0x26630770d2609730,0x69a0726096307f0d,0x6a6097973fa07679,0x67973076a6796307,0x7365d072663078a2,0x3d2663ca0703d26,0xd6973fa076696307,0x3076a66963072633,0x7604d63078a26697,0xed6fa01760963fa0,0x3fa019d766301768,0x1726ba649fa01766,0xba0970110d260960,0x630178a6a6701726,0x1765bd6307c76a6,0x8a2673076a29d663,0x73018dd7267307c7,0x83d1973078ad3d26,0x6312583d19631825,0x583d897182583d19,0x1971a01729960182,0xd1825196322d1825,0xbd722d0182589722,0x825f6d6322d01723,0xe722d017823bd701,0x5d509722d0182554,0xc1701d5097390175,0xb73930112d519700,0x17569739359017b,0x5b73901789963959,0x90178bb739590175,0x7bb6390178bb6395,0x590185d757395901,0x573959017550d739,0x2d01785639012c78,0xc175600c175896f,0x6301770d08d570b0,0x7509797f2d017509,0x739365d0175700c1,0x8a569739301703d5,0x6390179909639017,0x178c9964900c175,0xa5639017c78a5739,0x178ad3d5700c178,0xc7560178a1bd5639,0x4c00c17509700c17,0xd58960b0139d5896,0x177a990a7042d139,0xa73018a5190a730,0xc5190a7301760d19,0x60185190a6b73018,0x85190a73159b190a,0xa70110d850a64901,0x85190a6590185190,0xa71859b190a6591,0x17bb0a730179919,0x90a60b01850a6359,0x590178bb0a701789,0x850a6b70178bb0a6,0xa60a917990a65901,0x10d5090a60175ba0,0x5730179dd518d701,0x5d25197301755d6a,0x28d01725b0d73017,0x99ed79a01725b0d7,0x1aed720d57301729,0x197e2d01725db730,0xf0d25197e2d01825,0xd701f0d825197301,0xd51975918251981,0x91720d51973018a2,0xdb735918a2519735,0x8c260d1979a01725,0x730b17260d197301,0xd197018260d196b,0x18260d196301826,0x196b730b18c25197,0x701e9856b60b1825,0xe95196301e955b19,0x701e985196973591,0x2bb19731259b5b19,0x7359182bb1973018,0xb196975918251969,0x31259b1969718259,0x8251973012c25197,0x7018251949d79a01,0x19e3d771d0182519,0x7ca0182519701825,0x8299197301829919,0x1970182991964901,0x1e98519601e9855b,0x25197591e9519559,0x59d182519659d018,0x5b19748d01825197,0x8259b5b197591825,0xb196590182bb1971,0x591825791970182b,0x82519759182bb196,0x18251950d759185d,0x5197012c82519759,0x103d251973016bd2,0xbb73018c29919730,0x17e9bb6359017e9,0x589635901e956b73,0x9017e956975901e9,0xc7e9570b01e98565,0x979a017e98573012,0x7e9899649017e989,0x257590182bb89701,0x590b18256590b018,0x17257359017225d7,0x359017235d79a590,0x513d8960b18259b6,24]
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := stepQ (nl := 214) (nx := stop_x_5) (decH stop_P_6 1228 [0x2f39a02f139742f1,0x562f6b20d1a52f85,0xfc39ecdc762f662f,0x9139962f1862f391,0xa62f7910100d4914,0x9c30da110d791818,0x92d9201ac730d0ca,0x78b79a9072f92a96,0xf291090bc30d2079,0x2c3a210f02020752,0x902ea03c1c62f020,0x2009f62f021240d6,0xb9172f5072f051ea,0x3a240d0b923a2310,0x2b920090272f44c,0x5c0a20202ab372f,0x2f372fc22f99c62f,0xf0150d572f472fe4,0x40d572f0202ea472,0xf024060dbb29036c,0x72f99e22f0199b02,0x22f994c51f990297,0xd69972f872f99299,0xf070d2691872f070,0x9b972f027f22f772,0xa03202102b72f03,0x8c0a20202152f17c,0x980d0151ff62f0,0x72f090093b72f50d,0x9d72f0200a032f00,0x72fe72f0593352fe,0x39ce97da70d03021,0x2591a1fa31e72f50,0x1012120410bcf920,0x2900906272f10154,0x124120124009752f,0x2ffa20082f5731f2,0xf29c02f0852f10c1,0xf0322fd02f120952,0x5b9182f401541a52,0x23a23b95b52f9b1f,0x382f4cc3a290d0b9,0x1b9201dc290d69ea,0xc582fa0dd12f182f,0xf15782f6910682fe,0x882f101251412731,0x25910b92982f1b9,0xda82f020f52ff92,0x400d0a0320203fc9,0xd0720da0d2912121,0x62f99e02f0201060,0x82f29662f582f015,0x990d82f29c82f99b,0x72f99499382fc51f,0xf262f29a82f99294,0x2f050d1e82f99762,0xf0b0d69009682fb8,0x2b0d691010d1e82,0x307862f782fc82f,0x62f11a1092f5fa01,0x192f0a20a882f599,0x3a62fe9092fb0d0,0x902020727200980d,0x901010090101010f,72349517881083397,0x37010292f1010101,0xcae95936392f0210,0x2f692fdac0d492f0,0xe00f0910492f679,0x91310c0d09aa01,0xfa1a01692f30ba16,0x72769632f7692717,0xf902ba732f20d920,0xc0f020504202030d,0x4120eb2020202028,0x505056141202121,72217160932430084,0xa402012009010091,0x105050156102020a,0x31012f2020fb2160,0x91491082f0b32f20,0x4914914914914914,0x1892f39139140101,72340194565787961,0x622f610101892f01,0x214109b2048b722f,0x1f992fbb141041ab,0x12a92f169bb141b8,0x2f03032ff22fb92f,0x232f10102131513,0x50901cb050514c0f,0x2732f1321632fdb0,0x1d0d01d0d0401eb,0x12102a32f12fb101,0xc08a0fd61f2b32f,0x10620f0105020202,0xdf0d1e0d10d50f0,0xb0149149149189f,0x139139101d010101,0x1c91491ab1f11d39,0xd10408901040b149,0x40e0d11d1410be0,0xc960189101de0d1,0x1010101010d0d101,0x1142f1cf32fe32f0,0x3442f342f10242f,0x912a2f31642f01ca,0x1c91742f3c92a2f3,0x6f0d103a2f3a2fda,0x3a2f14af0d184a1,0x94a2f3c2c1010101,0x5c121d4c0121d39c,0x6c11d4a2f01d1049,0x9c1352f8c497c21d,0xb10bcac7187813,0xdcc014a0b184a161,0xd39c9397a2fdc131,0xf399a2f8a2fec131,0xc91c9bb1f8181aa2,92606174079022383,0xd3914a01d184a181,0xfca2f20d110dc941,0xa2f20d11d8a2f7a2,0x2f862f41d39da2f9,0x130d41d491a62faa,0x9101010451d04a2f,0x1dea61d1891c9108,0xf1021d40d2020105,0x8961d18910090f62,0x94610172f1072f01,0x10451d100b2f109b,0x1d8910b2f671f50d,0x70d760d0992f1016,0xf89108914a92f171,1309990787954]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := decS stop_W 217 [0x8513d60b01820d56,0xd609d01858960b01,0x158d2c757017857b,0x5797012c72509730,0x78bd0182560188a2,0xa256b70188ad3d25,0x759017e955b70188,0xe98bb659017e98bb,0xb65901e9856b7017,0x1e956b659017e9b,0xd7590185d7e95759,0x7e985759017e9550,0x9d7017808d56012c,0x2bbbdd759d018254,0x590178225d759018,0xd6b7590182bb6b7,0xb18256b75901826,0xcdd759012c725759,0x178235d75901825,0x64e6012c725db759,97059146367506309,0xf0d57018c25db897,0x7f0d250973017add,0x2579a0176a509701,0x3d17250979a0178a,0x179963fa0179960f,0xe7017299ba649fa0,0x4e25ba731725ba74,0x99730176a9963178,0x18c8a25730178a2,0xba60110d20d50963,0x178a260d701720d5,0xaba69a0264a09630,0x7012994aba601264,0xd24aa730124aabed,0xcc3a0264097301ce,0x1d64733a026443d7,0x73ded0264633a02c,0x2645c73290645c69,0x732645c097979a30,0x241c5c73ca02645c,0xa79a3a0264097301,0x9c2647301c99c4a,0x4739c264097979a3,0x19c241c73ca09c26,0x2646abca0264630,0xa473069d2646ab3b,0xcc026da4633b026d,0x6da4629026da4697,0x9d7012da41c69a02,0xd26da4629026da47,0xeed73b026da46069,0x126da48b70126da4,0xd48b7026fedda460,0x89d264097301207,0x4ea09730260fd463,0x30264ea43d7cc026,0x499d7302c1d64ea7,0x3b02641fd7329026,0xbd48b732fd026463,0x730126494e730129,0x441d7329d0d01c94,0x1c94abd732901c9,0x72901c94aa097329,0x248b732901c9a9d4,0x32d01248b6332d01,0x152d24707dd12646,95369732121940176,0x41d73d0d01248b73,0xb901248b7301248b,0x6b901248bb5d732d,0x264a4e6d0d01241c,0x70152d2c2d4aa701,0xaa8b70152d24aa09,0x24aa8b097012a9d4,0xd4733fd3b0264701,0x3b0241c633b0264f,0x954d633b026cb63,0x6c5db9d026460264,0x265fd633b024b4e,0x3d706fd26409633b,0x26409630267fd44,0xba64914d0264614d,0x2c9d64096024b64,0x9f97024b64ba097,0xfd2c1d64702c1d64,0xd6c0d012648b7308,0x2423d69730fc2423,0x731a012423d73290,0xd026473012423d2a,0xc0d0fc264791d330,0x2647c0d0fc26463,0x8d2902647330db2d,0x9730d1a026469737,0x26469730d02642a6,0xd012642a7c0d290,0xd7c0d2902649fd7c,0x6440d791d3026440,0x26440d6973b2d02,0xb7026440d2a6971a,0x1248b73290164d48,0x73016a648b73afd0,0x1248b73014bd648b,0x1d329064d97344d0,0x697329b2d064d979,0x26409729064d92a,0x3296a64097979a29,0x2647291a26409797,0xd1a0264691d291a0,0x6471a0fc26409791,0xa02642a7291aca02,0x4697ca02642a629c,0xfd1a0264732906a6,0xd732907c6a64729b,0x264d5d732901645b,0xd4701264d5d61a01,0xd4bbd7e5d302680,0x2680d4f5d730128,0xc2646e5d0ac26463,0x97f2d02640969a0a,0xc7c264600c264097,0x40970264d9d09600,0xf3d2640979a06a26,0x1c60f3d2640969a0,0x63ca026cb63ca024,0x2cbd4ba60264ba69,0xd264601241cba601,0x60264ba74d6490f3,0xc264ba60dbd264ba,0xfd601254ddd09707,0x254cfde9d701254c,0x9701268d54ba701,0xc1d54ba701268d54,0x791dc0d012547012,0x542a7eddc0d01254,0xa01254fdd778d012,0x2a632901994dfd71,0x84d852a60184d509,0xd4ba600c12994601,0xfa01e1d9946012a1,0xebdba6efd0129946,0xa60fbd1299460124,0x21cd4ba60120cd4b,0xdba60124c4eba601,74796]
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := stepQ (nl := 214) (nx := stop_x_5) (decH stop_P_6 540 [0x89180d089089010,75843148164829321,0x89189091fa51e72f,72411456914075401,0xa2f451d1031d90d2,0xc910891b90b94017,0x8a2f2b2fa0d1b2f1,0x4b2f141c81f03b2f,0x3b2f682f61d5b2f,0x2f1a0dc910900901,0x697b2f16909a2f6b,0x51882f0aa2f782f2,0xb1f8715010982fb9,0x2f2b2f1b2f321f1c,0x3b2f0b2f160d07ca,0x2f671f4b2f108b2f,0x1d10b0d5b2f6018b,0xb2f16b2fdb1f0104,0x10101092f07da2f7,0xb2f01392f010192f,0xb2f692fc0d1492f9,72340172845952777,0x4010121410160101,0x40f2b10162062041,0x11a3e920171d171f,0x350f12910090f902,0x9029130f901a30e9,0xd306362630363060,0x36192e9623265671,0x6232671d61962916,0x2a61315671d63623,0x93196192e9136263,0x5656563930f06361,0x80f010206232626,0x2f11b8a11b8a01b0,0x1b1908a08a0090f0,0xa5ab2f0601901901,0x2f202a5052a50602,0xf81ddb2f081d10bb,0x7eb2f171081d2db2,0x2f731c2f0c2ffb2f,0x2feb2f01c2f3710c,0xf1712c2f7690692c,0xc2f2026fb2f073c2,0xf024c2f60c2f0204,0x2a027027130271c2,0x2f5052aa050aa01b,0x109009020202095c,0xdb50cb1502019013,0xf019c0d019020c02,0x1901906060192792,0x1021901901190190,0xab2f19019020190,0x92c2fdb2f81dbb2f,0xc2f4c2f1193c2f11,0xd0d101010101195,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 717 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[0,1,5,4,2,11,7,10,3,19,33,34,21,9,53,17],[42,49,25,39,43,14,18,65,50,54,8,35,13,6,64,59],[60,20,45,74,36,16,82,79,98,66,75,29,46,128,94,83],[37,57,172,12,124,78,145,38,252,160,111,149,23,77,292,200],[190,138,69,107,101,242,137,51,599,169,31,199,313,223,41,222],[904,30,26,27,282,350,283,276,197,707,724,740,910,930,941,1099],[191,229,48,300,551,569,605,674,688,691,725,293,838,886,887,901],[903,32,1054,1091,1101,1153,1163,304,519,532,534,100,547,555,562,572],[574,578,579,243,582,583,290,598,604,623,641,351,670,673,675,676],[678,682,690,692,697,706,718,723,727,728,735,736,737,738,739,748],[751,757,764,773,777,781,784,787,813,825,826,827,828,833,835,837],[841,842,846,253,878,71,898,900,902,905,906,907,911,915,916,927],[933,99,981,303,1002,1041,1045,1046,1048,1050,1056,1059,1062,1065,1070,277],[1082,1092,1093,1104,1120,1122,1137,1138,1140,1144,1145,1151,1152,1154,1155,1156],[1159,1165,1183,1184]]
def stop_d_7_0 : List (List Nat) := decS stop_W 118 [0x974aa73b901c9747,0x96301c964197301c,0x264fbc8d801c9648,0x1d83b8d012647301,0x26431d7301264fb3,0x647301245afb7301,0x9012641983b917a2,0x26473b912641973b,0x90126431d830182d,0x64897b901826473b,0x830126c6d47b9012,0x45a197301724aa5a,0x8970182645a73126,0x301264198012645a,0x97301264aa198ec,0x1c3d26473901764,0x8d647307a2646973,82825743264055592,0x9db8302641981d73,0x1264196b83012641,0x9697302647919730,0x9301264198302641,0x2647301264091984,0x9630826479735901,0x7490182647082646,0x82645b6018264f9,0x82649b7590182647,82831743480468993,0x489702646989630b,82824667266191654,0x264897026489f9d6,0x6042d12648970b01,0x70d264602647989,0x4097989a30726473,0x473012d264630726,0x3fa0176473ca0726,0x7241c730126433d7,0x26473018c2647301,0x730176a64730110d,0x125483d73018a264,0x483d70182542a730,0x730ad01254701825,0x1825470ad0125489,0x547322d012547bc0,82559499661803906,0x419801254f6d8973,0x54db81d8e2d30125,82768218505621522,0x96b8301260d41973,82544290083972417,0x83012541949d89a3,0x9e3d8371d0125419,0xa012541983012541,0x974930129941983c,0x9012bb4730129941,0xd83590125479835,0x7d12547359012545,0x547f1d0182547301,0x79a01825473012c2,0x1829946490182994,0x2bb46590182bb470,0xd859018254798018,0x1825475901825450,0x897012c82547017d,83761386036925012,0xd489698d01254897,0x8301ffd254701260,0x409830170da8d254,0x1f0d254730170d25,0x7989a01725409830,0xbd0125473018a254,0x25473016bd254738,0x30103d2547365d01,0x3d25483018c29947,0x18a2546b83018ad,3]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 1228 [0x1ab9a019a19a13a1,0xa13a11f1f0150f1f,0x420d4060140603a2,0xa04c02f1f20d020d,0x9a119010101ba603,0x12f1f190f1f11913,0xa091d1f1f04019ba,0x91251f2917935a45,0xd1010b0d2932912,0x502291929b0d129b,0x130d5a295a193140,0x30d1920229fb1010,0xa131319fb19fb191,0xa1419a13a1512913,0xa5771f7903ad81f3,0xa690105051c0d999,0x5a1195c9a15aa1d5,0xd1905a05c1910a1d,0xf1f1195aa1d5aa1,0x5195c15c15c19119,0x910199155a561f79,0x30d292a10579d0d9,0x5691657c1fb1915a,0x1f1f04039693957c,0x1191014e2d0e2d01,0xf11910212101199a,0xf1f5694105019e81,0xa119119101010103,0x3119f81f13f1f199,0x3951515639691521,0x3105020101031014,0x31024f1f01021319,0x20212193f1f2f1f1,0x15351f7912421494,0x2993579e0d991015,0x119157b53527b579,0x1f102121014f1f19,0x1fb1915a29131909,0x1ba195f1f3ba1193,0x199a119106f1f119,0x16f1f09fa1931301,0xa170aa3197f1f132,0x1fba1910211910bb,0x9f1f191199a1198f,0x831fba19af1f3192,0x7a831f192023ba19,0x102120ba197a831f,0x102193bf1f1931fa,0xf569289119313120,0x1f20525052589cf1,0x405039ef1f020df,0x2d967a2d93923954,0x390250ff1f464050,0x2391245139020635,0xa52892d967a2d939,0x9eb1f21002f5696f,0x1390121635395258,0xb2102f3933951695,0x1f1039871f0b0d90,0x17070151f405d987,0x410740104202f010,0x1f104302f0207410,74098386524966933,0xa911f0b07b0b0403,0x2f41290402f17b3,0x1f0c53040c40c405,0x2d602f00cef1f08f,0x3f2d502f4490303f,0x42cc1cc2802f1201,0xa902f2d93a27a2d9,0x52023a2db2db2023,0x2f2dba02f2af1fdb,0x2121616121c96020,0x21616012120166c1,0xc57041c41c404101,0x70507ff1f0bf1f1,0x2161010217010525,0xaa2da61210126121,0x20b02fda616731f2,0xe911a1802f2aa101,0x411a01411ae91e91,0x1e911ae91eb11a01,0x11a01010101e91e9,0xa891051510545160,0x9589151651511a11,0x103c02f010101018,0x2c02f1a20305f1f3,0xd02f10a56f1f0310,0x90a1051191191010,0x302010d02f11a11,0xc0729191308f1f31,0xf1f092913011931d,0xa10a50af1f31209,0x190a105119119101,0x56569101016960a1,0xe02f6912405e02f2,0x394011a021012405,0x202df1f4bb02501,0x6902e02f0ef1f4bb,0x60a60a6950414050,0x516960a560a69169,0x60a60a695015fb1f,0x1510503f02f69169,0xc1f405029f02f69,0x91258913911a11a5,0x2f0e9102f692bb2e,0x2f4040202f402f0,0x402f010101050403,0xbb02502f03292034,0x2012f039131602f4,0xf303012f4f2d112f,0xd7802f140d02112,0x8957997a97297295,0x2298942969902f29,0x2992a02f992da229,0xfd61f011a10a5050,0x101a901611a02b02]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 95 [0x901c976301c97fb6,0x77a67301c97aa63b,0x7301c976197301c9,0x1c97866301c9786,0x1c976701c976896,0x6301c97627d7351d,0x17673d6d6d30176,0x7609730a91c97673,0x1726fbc8d8301c9,0x17267301726c8d73,0x1726fb31d83b8d0,0xd4e6730172631d73,0x1726fba0d830172,0x45d67301726a0d73,0x7301725afb730172,0x26fb1973930176fb,0x6fb80126fb896301,0x1726fb09830a9172,0x17673b901725a730,0xb90177a268393b90,0x261983b9177a2673,0x3b917261973b9017,0xd2673b901782d268,0x90172631d8301782,0x82673b901782683b,0x8b901726897b9017,0x7260983b90a91726,0xb9d0d0172683b901,0x641d83d0d0172673,0x172641d73b90172,0x600e7301726c6d73,0x172c2d65a830172,0xaa5a730172c2d673,0x739301765a730172,0x265a1973177a265a,0x5a730178265a8317,0x17265a897017826,0x7a2683017265a098,0xc301726198ec3017,0x3ed267ec0178267e,0x67ec017260973017,0x17263cd73010e172,0x26aa83017e6d6630,0x1726aa19830177a,0x6aa097017826aa73,0xd6630176a2d60172,0x930177a673930701,0x1786739301761973,0x6896390178663930,0x6393017e96739017,0x9307669639307679,0x91767393061d7663,0x974939017663930a,0x9017609639301760,0x63c7393090d17673,0x63a5d07266393017,0x9701d26720e30726,0x6830701d2609730a,0x3d7267301c3d77a2,0x3017a26197301c]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 1608 [0x12f212f291cb3a10,0x2f29013d512f03d3,0x2f0812fcb3acb071,0x3a23d30123d3a191,0x2a3a1a12f013a23d,0x12fd12fc12fb12f1,0x122f022f03df12fe,0x2a10102a3a1222f0,88429571992070657,0xd622f522f422f33d,0x4cb1d03a04c13db1,0xa22f0922f20d822f,0xc22f17943d03a04c,0x2f79b12f17913179,0xbd22f1601794a182,0x1ba0103d19119797,0xf11913812f119106,0x2fe22f1922f19c12,0xb13d6019ba032ff2,0xf06a22f039022f0c,0xcb16132f10d90ec0,0xd9332f53d010e22f,0xcb432f3960139d90,0x2f0532f10122f393,0xfcb16732f139d963,0xd9039d91d939f22,0xd0cb4222f0912fcb,0xa010103b10101091,0x4a12a01832f0102,0xd01701013b010101,0xf70204ac1d07ec53,0x332f7032f951fd22,0x1010b32f601a32f0,0x601010c9a32f063d,0x73d060d32f1b1d60,0x243d33d0a12f6049,0x95a01049c1d06490,0x1f32f79129179031,0x191f179201793179,0x29212f12979191f1,0x290b0d29251f3291,0x1f042f490f291010,0x929b0d129b0d291c,0x130d193791202291,77738878818003290,0x920229fb17983d01,0xdfb1930d11903d11,0x19fb19fb5a2c1f93,0x101310101380f129,0x91f1291f1442f210,0x202030a3d8c0292,0x20320ec6290512f2,0xd02b3d13d021542f,0x12f06039020c3df0,0x1942f203204842f7,0x3a131302a42f2902,0x3a842fb3d12913a1,0x42f0b42f13a3c1f1,0x11b0103ad81f3a1c,0xa3d0a3d093d042f,0x3d01b0d42f1b0101,0x9d3d010119e42f02,0xf1391f19103d3d1,0x119a42fc3d1291c1,0x2fd3db42f119812f,0xf0403019d3d19d4,0x12f0142f29f32fc1,0x42f2910491fc42f9,0x2030152f30052f1f,0xf3452f352f252f29,0xe42fa12f02020552,0xd03a9b13a19b13a1,0x952f852f2a01fce3,0x50f0b52f93d1a52f,0x2902a1f3d02a02a4,0xb12f179179c0dd1d,0x52f1c0d79771f179,0x979c0d19d1d4c1f8,0xa0179c0d1c0d5a02,0x2fe52f5ad1d15a02,0x979d1d0101195cf5,0x19c12f11905a05c1,0xc1f952f15c19a1d1,0xc262f162f062f5a5,0x1792a1d12f195c15,0x91d0d7983d5a062f,0x61f1010179e12f17,0x3d6c1fa52fd0d795,0x2f5a202179d0d198,0x92a179d0d79d0de5,0x1fb195a83d1f12f2,0x2f0450f0362f022f,0x2f2562f462f07cb5,0x97c020162f762f66,0x2f39122f13920203,0x97c07c67c962f186,0x2fc62f2b62fa62f3,0x97c0262ff52f5ad6,0x41222f0390397c3,0xe62f10e2d0e2d05a,0x2a072f04d0102a0,0x3d422f0202f3d33d,0x4b0202a04b172fe,0x272f092e3d522f02,0x320202372f1204b0,0x2a0472f04d204b0,0x572f060202fc622f,0xfcb1d02032672f12,0x1021310119020202,0x872f772f17c1f119,0x6031972f0619e81f,0xa72ffc0102010101,0x120b72f090103b01,0x202d72f02032c72f,0x3da72f0e61ffc020,0xfe72fe61f04fc01b,0x14d0e61f0082ff72,0x2f01d72f0104a101,0x7913131791010128,0x1591f1e72f791791,0x9101010179591f10,0x1f72f19b42f11911,0x81f482f382f1691f,0x10772f32582f119f,0xd101082f39b3d020,0x24d0382f1682f024,0xf1312782f1391039,0x24d101882f393872,0x482f1982f3924d01,0xc42f10310101039,93748897859632129,87703670391679023,0x9c82fb82f3106067,0x82f060353d060131,0x60139307b82f8c6d,0x3916e82f1074ec60,0x82f6039070c82f8c,74035049007285775,0xf0601010710092f1,0x670407292f16192,0x4c392f014c0ec07,0x822f13020131492f,0x592f10279202e72f,0x72f922f1c3d31020,0x2323392f019692ff,0x6a22f0201390301,0xd202792f0202082f,0x2f0892f602692ff0,0x20214d43d020249,0x1f992f4c282f0a3d,0x2f04cb92f0a92f79,0xf34d01bd92f04ac9,93055171691487122,0x3144d7b10a2f2101,0x101e1d21ba093d10,0xf54da92f952fd42f,0xf20703164dba14f0,0xd902054d1b315a2,0xb52f11b16320174d,0x7a2fd9b92f53d010,0x1b31e1d9a2f8a2f2,0x2f0d901ba2f84dd9,0x1d917070e0f01bca,0xea2f031d9da2f010,0xc60f84d01fa2f04a,0x1f44d94d1b2ff1d0,0x2d0070f74d064db0,0xa4d0da2fba2f7170,0x1702049149201071,0xf1204905b2f7e80f,0x902020c9020496b2,0x7b2f1e1d60102d04,0xab2f090b4d498b2f,0x1d010f3de42f10c9,0x8f0f14934dc92fc,74045624037790866,0x49701010149010c9,0xd92f3013a010101,0x2f03030303bb2f01,0x101031010db2f1cb,0x30c2ffb2feb2f010,0xbb2f234d02010aa0,0x79e0d01c2f101aa0,0xf15a79c22f1795a1,0xd791010351f79a82,0x1c2f5a8c1ff92fe0,0xd79e0d202179e0d,0x1d11c2f60d10179e,516829601685725]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 92 [0xad2673077a26f8d7,0x4d30177a26830171,0xd730177a26b0d89,0x77a26797301726b,0x7a2683077a266973,0x177a26098493017,0x931d83017288d673,0x7261981d73017261,0xdb730172619db830,0x1726196b8301726,0x26197330e0172673,0x9197018261963018,0x3072619697307267,0x919849301726198,0x30192d7267301726,0x78265b73017e9867,0x7267359017826830,0x730178269b835901,0x18268963017269b,0x7826697307826797,0x1782670782669630,0x6f974901782670a9,0x6701782609701782,0x7826a0d70192d782,0x8265b6017e986601,0x826701781ad26707,0xb7017826db759017,0x7078267960178269,0x42d1726730b01726,0x2689707266989630,0x601726098970a917,0x1726897072689f9d,0x96042d17268970b0,0x30770d2660726798,0xa97267979a307266,0xd266307260979730,0x6973ca0726630712,0x7260969730a9726,0x91767344d0172673,0x3d73fa017663fa0a,0xa972604d73017263,0x72670a9172609730,0x67301721c6490a91,0x1710d26730178c2,0x609f9730110d2663,0x973017295d670172,0x30176a6630176a60,0x8a26730178a26098,0x57307c7260973017,0x175d92a7bc329017,0x251973901752a630,0xd829182519632918,0x72583d7301782583,0x2a72901825897301,0x1782583d7017825,209060983383]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 1581 [0xf017b1794c2f17b1,0x101ec106c2f615c2,0x9321071212102312,0x5c2f2c4d17930317,0x161010232aa02461,0xc2f2c4daa0a2f096,0x7b1798c2f3137b17,0xc2f79310b17c2f01,0x79379bc2f7aac2f9,0x27a01d44d7b7a7b,0x1071cc2f7901d7a2,0x21793fa31793faaa,97160651680586000,0x9091f19c1f102131,0x2f1fb191291e52f1,0xc2f3d4d119ba13dc,0x1ba119100d2f119f,0x19e4d3102d2f1d2f,0x2ec611d120d2ffa,0xd096168920232aa2,0x196d2f2112d2aae1,0x161605d170aa3f4d,0xf101212023212014,0xf105d0111d3b91d2,0x62f1c3d9d2fb9e22,0x1692fb82f6a382f1,0xd2f54db94f0fad2f,0xb9ed2fdd2fcd2f1b,0x55d45d135d25d15d,0x21d111db9dc2f16a,0x2fb932d2fb91005d,0x52f16e2f5e2f6af2,0x2fb9482f16a262ff,0xdae2f9e2f18e2f7e,0x119ba65db9be2f11,0xf3d4d1191ba1012d,0x965d15d1ba119de2,0xf2f7a19375dee2f1,0xa01dba193191f2f0,0xd64dba7aba192027,0x10217035d25d7a01,0x3f4d45dfa12f2f19,0xd119e4d312010219,0xf602362f3928c055,0x1022d09d2f8c0ec0,0x39022d03916662f,0x14f2f3f2f2d90626,0xf85d2ad2f1bd9090,0x218f2f7f2f2d96f2,0x43f2f090d902030,0xaf2f9f2f20d97a2f,0xfbf2f02020bd2f7a,0xf129f2f8a2f894f2,0xdf2f890295d03cd2,0x2f462f189132f102,0xfff2f662fef2f068,0x2792fd82f103f003,0x3f89fa9a2f5a2f89,0x12403f8920303f20,0x12010203891fa212,0x5ddd2f2af2fe91e9,74032253134700186,0x562f1e91310101e9,0x21803fe9ed2f1e9,0xd2070e0f85db5d03,0x3fa03f0d907a5d95,0xf2f039c03f020bb0,0x3f10d984d04c60f6,0xc5d01015d0b12d20,0x74d04070f2030203,0x5d7a803f403f20d9,0xe03f397a33920202,0xfdf2f20d927f2fd9,0xf03f161635d7a603,0x9232d5d131232023,0xf8f2f113f039013,0x71045dfa10704e8,0x321d131fa023903,0x13f0961070410139,0x9232e5daa212aa32,0xa1200928f0f21603,0x928c6239c5d255da,0x1360532f616862f3,0xc6413f3906022d39,0x6c62f13922d5e2f8,0x20321e0f163922d1,0x32f0961513f23923,0x3f3920092882f394,0xf163926e2ff0d261,0x962f11b713f09532,0x3fd90e0f85d1b316,0x1b13fa13f913f281,0xd97e2f1b1c13fd92,0x9e13f397a339d13f,0x3ff13f20d92813fd,0x139123f68e2f7a02,0x923d5d1092311e0f,0x413f89732f121213,0xf39982fa62f1613f,0xf423f323fc62f223,0x892a13f913f89523,0xa1212f13f89fa95d,0x910623fae2f9e2ff,0xf16239823f723f8,0x239232e5daa2321e,0x12aa092b13f09689,0xa23f1923f211daa,0x913901321d131891,0x3fe9a5d1e9b62f1e,0x39d9339be2f12102,0xbd13fd93930bb23f,0x5d0b923f723f1010,0xa2f0490fc23f0406,0xf1010170b5d7aac,0xa0d9010101071038,74204176345789911,0x102010710f23f101,0x70207aa133f033f0,0x4039233f0f5d7a0,75256803529715834,0x1707aa433f333f04,0xd9010710533f1010,0x11f3a14030b091d0,0x633f17b0ea2f7b9,0xa04733f01d4d0b29,0x3f0de2f0c8c2f04,0x71c904a06d833fc,0x3f049049101016d1,0x12d36d26d06d0273,0xdccf1d02010d33f1,0x201b2fd923a010c5,0x7ad92975d2e33f29,0x4923a202f5d00f2f,0x33f1f2fdbbc2f94d,0xe03f2db75d2043ff,0x49202020202e23f0,0x43f32c9046d09202,0x56d09020c9202022,0x20202d060443f320,0x91f063d6021b32f0,0x360891f06f42f168,0x2d20266d1c916160,76107028035076627,0x9db2f0743f0963d1,0x1f23f0f03f21ec1c,0x6d0146d843f16dc9,0x210f42f101032d27,0x152f16c101216c01,0x91243f6c1d5d216c,0x616021201066d16c,0x286d01076d1032d1,0xf2f1ccc2f70403a0,0x9105b2f740113f72,0x101070f4dfa0fa28,0x7010121d01703170,0x6dc43fb43f021d71,0x352f610710b43f18,0x252f1673d0604d0,0x991f06991f02036,0x6096d249d43f1206,0xd033feb2f2490961,0x10f43f0973d10126,0x21ec1010072f452f,0xfb2f491491053f49,0x6d491133f0213f21,0xa21dad43f20156d3,0xf20207b2f21153fd,0xaa252f253f0dad32,0x2da892ff82f1552f,0x353f28b2f6b2fda,0xaae5d2e4daa101da,0x6d0901443fd33fda,0x2b4d067153f29209,0x4a10101010102020,0x1b91010101010101,0xb9553f453f1b91b9,0x10653f1b91b91b91,0x1753f453fe91e912,0x3f1e91e91e9eb1e9,0xf12101010101e955,0x10141010eb130753,0x3f1e91e91e9eb1e9,72340195704433013]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 101 [0x7258971a01725897,0x732901729970ad01,0x25092a7491a01725,0x9732901e4e257017,0xbc0175630172a4dd,0x7ac56bc017825739,0x97017ac258973901,0x825d919631825d91,0x7257322d01782581,0x1825d9897322d01,0x25f6d722d0178257,0x701725f6d8973017,0x17250973017299d9,0x97393a5d0175700c,0x9017563901701d50,0x58390175b0d694d3,0x7a5698393017b77a,0x6390175db6393017,0x301851973901756b,0x98393017b7519839,0x9017573930175196,0x639301754cd73935,0x178569739018589,0x55b7493901785739,0x3959017857390178,0x7854cd7395901756,0x973901754cd63901,0x161d785739017857,0x8973930b01757390,0xb017589739017509,0x5896390b01756390,99598063969567209,0x537d6f1d39017563,0x39301770d5739017,0x2d0175640e301756,0xd57390175097973f,0x3ca0175739301712,0x973901750969739,0x17550e6390161d75,0x78c5739301799630,0x4939017509739301,0x179964939175096,0x649390178c574939,0x990d1756390178c5,0xd5649391753c6493,0x930178a573930110,0xc175639300c17573,0x56390178a5097300,0x17c75097390178a,0x963900c17509739,0x63900c175600c175,0x93d75639301724d,0x90a70139d5895393,0x177a50a83017a51,0x177a5b0d0a894d3,0xa84930177a50a83,0x19db0a830177a509,0x175190a6b830175,0x190a630185190a73,0x4930175190a80185,0x50a73017509190a8,0x301759b0a7359017,0x17850a70185890a6,0xa701785f90a7490,0x17859b0a75901785,0]
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 961 [0x1010101010101010,0x1853f853f0101010,0x1010101018018010,0x10101010101010eb,72342371912880144,0x10101a9818181491,0x91b91b91b9953f10,0x18910b91b9a53f1b,0x891b53f2953f189,0x891891891891c53f,0x102b53f10d53f101,0x9189139e53f08910,0x53fa53f1b53f8918,0x3fa910101018910f,72353723191460309,0x1091018181010101,0xf010131d92f01809,0x34d163f049102063,0x70a2f18181010101,0x818044d20207b320,0x1a6d101010e1d181,0xf159159154d5910,0xba35902710b91f2,0xd21f64d02263f121,0x8202010363f15a2f,0x910181818463f89,0x2000d20801010801,0x3f009463f74d0090,0x202070201810156,0x1020663f27a2f009,0x9818863f763f8a2f,0xf1090201818663f8,0x63f89a63f963f9a2,0x813131301313181b,0xd63f01212c63f013,0xba2f0101310d984d,74803800807911689,0x6d08018102108a91,0x1a909c101010108b,0x7a901019cca2fb6d,0xda2f0101010f63f1,0x8010101701017091,0xc0f073f01ea2f010,0xf01fa2f01010104,0x49173f0c9d63f04c,0x3f0491173f012120,0x3f21b2f0101f1d27,0x20263f00d0d9137,0x2020212473f94d02,0x573f09020210201,0x900910202d0c902,0x1491810901a4d0c9,0x142d0c6d563f0108,0x142d52d080101010,0x873f0c6d10801080,0x101010101873f42d,0x1010101010705b2f,0x818102026b2f1010,0x81010181573fda81,0xd818c9aa0fc91010,0xfda818152d81c9b6,0x27b2fa73f1818973,0x73f88b2f18181020,0x8a0fc73f1a9daa9b,0xb4dd73f020973f21,0x1090091009020202,0x73fa73f8aa0f8109,0x3fab2faa0f52d81d,0xf273f09109181216,0x1010181c91c91e73,0x8083ff73f0801010,0x3160d91d8404091d,0x83f159012159160d,0x12cd6d012c12ca91,0x62d1a9e6d383f159,0x62d01593101b91b9,0x1b9f6d159a31fb91,0xd1591b91b95972d,0x1b9a31f3b91062d7,0x927d15917d07d1b9,0x6d72d2cc83f1021b,0x18928959d6d1021e,0x2cf61f101d83f089,0x10201e91e9181889,0xf8021e98f6d1e98,0x37d0210831d03082,0x201072d2c10f80f,0x189101070d131808,0xf101193f093f0892,0x17d07d2c182c8f61,0x81e98e928910293f,0xe9818e910270d131,2609537]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 149 [0x1750a730b01750a7,0xa9175890a73042d,0x890a7017509890a7,0x2d175890a70b0175,0xa73017533d0a704,0x17990a6490a9175,0xd50a730178c50a73,0x30110d50a6301710,0xa50a7017509f90a7,0xa5d0172509830178,0x1d5730172518d73,0x701d6a50983fa017,0x98301701d6a57301,0xb0d197301755d250,0x17b7a2519830125,0x2583017a25196983,0xe77a25828d30177a,0x1725b0df8d8301f4,0x894d301725b0d830,0x79830177a20d5b0d,0x177a258301725b0d,0x3b4d0177a2589a30,0xa2583005e177a258,0x75d7a258371d0177,0x58301775d2573017,0x77a29983ca0177a2,0x830177a299749301,0x25098493017259ed,0x7a20d5098493177a,0x301aed7250983017,0x2519830170d25197,0xe01725198e2d3017,0x8301725db81d8315,0x981d73018251981d,0x1725db6b8018251,0xb8301720d519db83,0xa251973018a2519d,0x359172519db83018,0x579db80182519db7,0x17260d196b830172,0x6b83017260d19730,0x8c251973018c2519,0x830b1725196b8301,0x5196b7301825196b,0x8257018256b60182,0x301e98519730110d,0x251983018255b198,0x3591825197359018,0x59b196318259b197,0x9730182579198312,0x82519698017b8251,0x1980182519697301,0x182519749301825,0x8256018250919749,0x9701e9851960110d,0x255b19701860e251,0x1965901825197018,0x718259b196591825,0x1725198018257919,0x3b4d017251989a30,0x51983017251949d8,0x2519e3d8371d0172,0x97301725e3d73017,0x172519830112d251,0x4930172991983ca0,0xc251983017299197,0x3172509198493018,0x8301720d50919849,0x258973018a250919,0x73017e955b701e98,0xe985896359017e95,0x6973017e98579801,0x9017e9857017e985,0x7255b830b0182574,0x3017259b5b835901,0x82bb735901782bb8,0x7359018256b83017,0x7825698590182589,0x983590172bb75901,0x85d7258359017257,0x590172550d835901,0xb897359017256983,0x178259b698018259,0x58973017259b6980,0x970b0182560b0182,0xd178258042d18258,0xd73017d172573017,0xd01782573018252a,0x825830178a3d57f1,0x73012c72573012c7,0x825097989a017825,0x5cd6047d17856017,0x771d017825701825,0xfa017856ca017825,0x17829970182533d6,0x2996490178299730,0xa25601786a560178,0x57017e9855b70188,0x9017e95659017e98,6418717541]
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 1588 [0xa901031da901a90,0xd10201010109c101,0x901a9201010102b6,0x31da91f73fa9010a,0x9c10083f10a9010,0x916c126c12010101,0x101016c81816c10a,0x257d010147d052d,0xd0c83fd51f183f06,0xc02c810102c47d37,0xd0103101010e6d2,72437198025134103,0x1012da0593f157d8,0x6da90a901da2da10,0x3f021bb2f031a98d,0xb2f0303cb2f03169,0x4902793f010101d,0xf1010101fb2feb2f,0x1591063f0c2f0793,0x1893f60d10159c4d,0x2993f0314c2f01d0,0x301202013179130,98004982255841426,0x93f0912030159101,0x18c2f40d17c2f01a,0x20131bb301a93f03,0xf799c2fdc2917920,0x279279209ac2f893,0x93f129bc2f893fac,0x160179183f1790ab,0xc93f1a9b93f1010a,0xd4d191730f12c93f,0x1030d93f159160d1,0x102067de93f3fc2f,0xf031d93f09203593,0x3f6a35967db910d2,0x9131b911d2f059e9,0x1310131590a3f6ab,0x11a3f6ab912d2fb9,0x93a3f41d10591016,0xe4d180d4a3f41d15,0x3f3a3f180dd6d41d,0x3591b9159101594a,0x5911d15912b1596a,0xd77d091034301591,0xa3f7a3f6a3f16112,0x83f1191061191198,0xa3f6a3faa3f9a3f3,0xf12be6df4d1012bb,0x99a3fca3fba3f7a3,0xf8a3f15962d1591a,0x80d1ca3f6a36aaa3,0x2b62d05d17101591,0x10a6d51d080d0101,0x1010170d0101592b,0x59b9ad2f151d5910,0xb9fa3f1591ea3fb9,0x2fb93010b3fb9591,0x2b01591b3fea3fbd,0x5915912b07d12b3f,0x3b3fad0fcd2f12b1,0x9bc591591fa3f591,0x12b4b3fbc59117d5,0xd591f6d59dd2f159,0xf87d5911b3f87d27,0x87d59f6ded2f15b3,0x3f597b3fb9106b3f,0x1591b9115d596a8b,0xb9591596a319b3f7,0x1f25d031ab3f6a59,0xabb3f16a6b3fb9d2,0xd6a3021cb3f6a316,0x5b3f4b3fb90b3f35,0x101015972d1db3f0,0x2b72dfb3feb3f45d,0x59101015936a36a1,0x955d1596a3591b91,0xd107070d21d15915,0xb959b97e2f1a6d51,0x5922c3f1c3f10c3f,0x916a35979b3f1591,0x3f3c3f6ab959b915,0x2bb3f16a59b914c,0x15c3f6ab96a3b96a,0xb96ab90c3f8e2f6a,0x2b12b16a7c3f6c3f,0x7d9c3f8c3f19e2f,0x136a36aac3fbc159,0x1bc1a3f12b159159,0xbc3fae2fad0f2b59,0x17dbc2c3f1c3f159,0x16c3fbc591bc1bc1,0x2f12b1dc3fbccc3f,0x17c3f87d5927dbe,0xd6a3159ec3f6ab91,0x7d131ac3f6ab9165,0x7d8b3f3de2f10307,0x9fc3f19159310206,0x3ffc3fdc1199b3f2,0xbb3fee2f0d3f29ab,0x275d192292790901,0x90f2f190291192ac,0xf1203b91291263fb,0xa106cb3f0d3f1f2,0x61191191d3feb3f,0xfb3fdb3fc83f1191,0x15941d105911d3f0,0x101010104013841d,0xd93f2f01202000d2,0x14f2f2020ea3f00d,0x3ffa3f183d3f2d3f,0xf898202097d8104d,0xd3fa9081018186d3,0x1f85d01018151d07,0x202109197d807066,0x25b9d3f091208d3f,0x200d095b0d906f2f,0x6d3f77f2f5b15b21,0xd3f8f2f10b3f00d2,0x5b151d01070bd3fa,0x31d0a909ca9025b2,0x2f8902a90a9010a9,0x20128902663f409f,0xd3f11b3fe9af2f20,0xf16093f763fd83f2,0xf60606cd3f00a3b3,0xa1193f863f0603d3,0x16010102b3f0a160,0x1059293f4d3f40a9,0xa92bed3fdd3fa918,0xf0cd3f451f95d2b1,0x2018101097d81451,0xfac1f0df2f102020,0x3fef2f2034b3f6d3,0x963f363f101061fd,0x16a7d0a7d00ad83f,0xf0e3f8028910a616,0x3f401ef2f3010203,0x2891e3f1290892a6,0x9b63f40303f10e3f,0x3f40403f10202298,0x181012b1610f0246,0x8a5d102082e3f1a9,0x3fe9603f03202081,0x3fe9803f2020205b,0x909ca9010131d06b,0xf10b5dc01f03e3fa,0xe3f010131d09c7d3,0xdd3f10705e3f1014,0x7080d2e3f1a9ed3f,0x1010180da97a9010,74468827509845567,0x9010101018910101,0x101010104139101b,0xa03f101017e3f010,0x390e9c63f0108d3f,0xbb018e3f02b03f01,0xf9e3f03913207b3f,0xe3f0301029d3fc03,0x30208b3fbb2977d0,0xb7d319e3f0912030,0x7871803940d1c5d0,0x878173987839be3f,0x2e03f39297ab3fdc,0x3f139cb3fac2009,0x1818d5d18131818f,0xa137d563f04c6d60,0x601010db3f0a160,0xb3f0a104c6dad3f1,0x7d0bd3f10396010e,0x3f0a160a13901063,0xf181818213f139fb,0x988a0f818e5d401,0xde3f80da92ce3f81,0x200dd95bb7d21810,0xe3f20813f5b15b21,0x3f15b20c3f00d09e,0x7d18180f3ffe3f91,0x3f1c3f18ee3f8989,0xa13f125b25b51d1f,0x1a6d3f3f2c3f2f3f,0xf18185f3f894f3f,2973702282]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 111 [0x85797017e987ed57,0x759d0178257017e9,0x78255b848d017825,0x60178259b5b85901,0x782535e60178225e,0x82bb65901782bb70,0x79859018256b7017,0x85d7825859017825,0x5901782550d85901,0x7825701782579db8,0x56018252ad6017d1,84574595202910781,0x20d573017513d897,0xb017513d730b017,0x5896309d01758973,77355421534551319,0x175897ca01725897,0x896fa01758963fa0,0x6018c25896017299,0x76a58970110d2589,0x960176a509897301,0x20d5098970176a58,0x9698d01725897017,0x720d5897045e1758,0xb017513d8970b01,0x60d896017513d896,0x9609d01758960172,0x17ffd257017a3d58,0x57bd6301770e5630,0x83017a3d50973017,0x5098301770da8d25,0x17f0d257301770d2,0x17569a0172509730,0x83fa0175797380e0,0xa579730176a50979,0x30178a2579830176,0x6bd25738bd017257,0x58365d0172573017,0x3d2573ca01703d2,0x983fa01756973017,0x6a569730172533d6,0x730178a256983017,0x1750963fa017504d,0x573fa0119d757fa0,0x9fa01756493fa017,0x25ba730a91729974,0x7490a91729973017,0x1725ba64901725ba,0x78c299731725ba60,0x983017299097301,0x78c25db830178c25,0xa57490110d256301,0x30178a2584930176,0x50970110d256b649,0x110d2509630110d2,0x9f9701725ba0970,0x178a6a5701720d5,0x29d573017c76a573,0x178a20d5730176a,0xd2583017c78a2583,0x78a256b830178ad3,0xa73b90125a4a7301,0x30264a63012aa5a4,0x79730a9264a7979a,0xca0264a630264a09,0xc4a6490a91264a73,0x97301266cd630121,0x12994a701264a09f,0x701254a092a73290,0x2590e6329012590e,0x73012a4dd94a7301,206470502730]
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 1016 [0x1210901209c13f5b,0x7f3f15b125b6f3f2,0x91215bd90d13f5b2,0x3c3fdc80898a91f3,0x13f392978f3f4c3f,0x2395c3fac20092e,0xfee3fbc1f0f13f89,0x23f020320e9036c3,0x3918018397c3fe90,0x3f223f9f3f0a1018,0x6093f2f3ffe3f1af,0xa16160acd3f1010,0xd010bf3fbc3f8c3f,0xf3f10396a7d0a7,0xa160a1390106193f,0x1cf3f321f399c3f0,0x623fed3fdd3fdf3f,0x3f1321f0bf3f321f,0x591010293f3f3f1f,0xf3f8915970701591,0x30ac3f10723f898e,0xf14f3fcc1f01223f,0xf10892029cc3fff3,0xf0823f2ef3f89004,0x89029dc3f5f3fdc1,0x104f0910b7d31030,0x1018913940d1923f,0x1391b91391018910,0x3fb23f391030204f,0x3f0e9304f102e96f,0x3239ec3fbb104fef,0x3e3fa90101010101,0x90104e3fa91a9010,0xe3fa9c23f101010a,0x901010101017a905,0xf5d010810106e3fa,0xc02e23f020292292,0x108101018081010a,0x2b01040390f23f10,72347934096638031,0x1033f07010181018,0xa91018133f10810,75083734376790274,0x91a90104e3fa9101,0x33f0a915e3fa910a,0xf103e3f1017a9013,0x6e3f101040390433,0x10101010533f1010,0x17e3f01020101010,0x33f0101010101010,0x33f0329312034016,0x1041504f833f0217,0xf604f067dbb03913,0x6d904f804f77d704,0x7180101604f01020,0xf49049010116d0c9,0x2149126d04902704,0xf3030da1010136d0,0x7d40d010d33f8804,0x9be3fa91297eb29b,0x37950d77920a972,0x290e33f29fc3fdc2,0x12989373f1298921,0x792f33f102901292,0x792da473f2da043f,0x90202100d3fac101,0x43f0210090246d00,0xd0202021021026c2,0x20573f443f210256,0x32d1818180166d01,0x1a04f01091843f0,0x1810b04f76d1081,0x101010147d0a04f1,0x4f108010157d010,0x4f08101c04f010b,0x4f086d10701801c,0x1873f04040e04f1d,0x60101d3f0a00a60a,0x4010014f16f04f0,0x102c7d101010642d,72343488287243536,0x8014f1810181f04f,0x1010101c7d8a9101,0x4f10101593f01010,0x314f18b43f107021,0x314f81c43f81070,0x20818d43f10214f1,0x2009296d0181810,0xa10101053f020202,0xa901da812da1010d,0xf2153f1a9841da90,0xf20353f20a920973,0xd414f1ce3f0a9b73,0x82d1de3fa91010c7,0x6406082d9b182d1,0x60971f060160971f,0x20201744ad7d0404,0x4204020d7d420449,0x10101204982d2492,0x3407082d4742e7d0,0x60101012161e7d20,0x1010104013041410,1052688]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 145 [0x254a09730155e256,0x490a912994a79a01,0x4aba64901254aba7,0x733ad01299470125,0x75e2547365e01254,0x733a01c924aa8301,0x1247cd7301264bed,0x83b9012645c83b90,0xd264733a0124aa5a,0x30124aa7cd7301ce,0xaa5c8ec3012645c8,0x33b3a02647301264,0xb64098cc33a02647,0x53d024b64733a024,0x45c733a012648b83,0x93a0264698329016,0x9833a01264d64832,0x45c79733a0264d96,0xc8302645c6973026,0x645c098493012645,0x473a0e0126473012,0xa92647979a33a026,0x733a02640979833a,0x26479733a2640979,0x733aca02647353d0,0xd01264733a01241c,0x70126409c4d74953,0x12540983b0e01264,0x3a0125443d8cc3a0,0x54733a012c1d5483,0x17b545c83ded012,0x832901545c698329,0xc097989a3012545c,0x1d012545c8312545,0x5c83ca012545c837,0x29945c7493012994,0x89a3a01254098301,0x994733a012e1d994,0x1c99c6474953d012,0x2648301c0e264730,0x3019c26483b9019c,0x7973019c264aa8ec,0x9c264697309c264,0x4098493019c26483,0x3019c25483019c26,0x48319c254097989a,0x9c2548371d019c25,0x93019c299483ca01,0x646963019c299474,0x47ab01264097ab02,0x12a1d46abd1d0125,0x547ab4c012547ab0,0xbb9012647abca012,82832442956407914,0xe6ab0264796ab29,0xb3b012547ab0264d,0x5e46ab85e012547a,0x3014ad2647ab0129,0x26da483024b6da47,0x7390126da4732901,0x6da46963026da479,0x2547490126da4702,0x3b0125da4830169d,0xa4698cc0125da473,0x125da42a7290125d,0x5da47012a1dda460,0x79a0125da474c012,0x99da464901299da4,0xe6014ad26da47012,0x5da4e0e7012da4a5,0xd8026da479d62901,0x6da47290125da479,0x6b90126da4701c92,82993641668963748,0x5da47026da479629,0x3b0125da470169d2,0xdda470125da4eed7,0x1c9207d470125fe,0xe7301c0e207d6483,0x1207d648301264b5,0x301c924eaaa83290,0x264ea73089d2646,0x98cc30264ea733b,0x64ea8b83024b64ea,0x3290264ea6983012,0x264ea730126f0e47,0x63264ea097979a30,0xa0264ea73026499d,0x409830124ea1c73c,0x1250fd4730189d25,0xd8cc01254ea09830,0xd54ea8301254ea43,0x90125499d83012c1,0x6473012401e5a732,0x5ad24b6476c33b02,0x7973024b6406d730,0x1e0126473026406d,49]
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 1244 [0x4f0101d7d4042030,0x201801714f010671,0xd1301a01a0e7d10,0x201ea2133cf7d042,0x3c1ea31f7dea1cb1,0xa1643cec1f13c151,0x314141ea315a0402,0x931021301914f291,0x641464f7d914f302,0x102643c4b91f4f0d,0xf7d02013ea318c30,0xc31313eaf0d13102,0xd434343430143c13,0x8d1c14f43b14f08,0x1313214d14f09143,0x2d032492d3131313,0x3ba3421315420239,0x1ea101eaf14f3ea,0xea3018d1ea310b13,0x5203ea303ea124f3,0x91f3c91f37a3ea30,0x1fa30102392dea3c,0x313031ea3224fea3,0x941418d1aa102ea,0xd43f14f0c04540c4,0x8d43214142434328,0x2cc4142432315432,0x434118dcc4d41f25,0xc2992db3c2151471,0x1c41424124fdb033,0x50d224f1c050d454,0x961b102142051414,0x308d131201010916,0x4f691c14f43b14f4,0xf31bb2092d2131d1,0xc02018d140d31f14,0x24f31ac0201ea31d,0x2941010a10a50101,0x8d1ea0a10a1501ea,0xb131315414161292,0xcb16b310101424f6,0x105a6b3102130131,0x3208c16b1032a05,0x24f0f0d1312136b1,0xb16b524f3136b24,0x302338d10216b101,0x131f3037a36b724f,0x824f6b0fa202056b,0x6b31316b31021205,0x3524f0bb38d120aa,0x16b0dc038d40d310,0xa1099724f0ac105,0xb16b1010a1051510,74098582042510614,0x4048d40404032074,0x1a24f04035099010,0xf40448d040307010,0x16911b1036010a24,0x24f0943121312009,0x13d24f4c24f6943b,0x4258d34020312324,0x24128b41430211b1,0xb28bf24f434830f,0x8b28b69545010452,0x52fa0558d367a27a,0x425432034f469514,0x324343b24f43098b,0xf6930430942c24f4,0x58d4232140941d24,0x3eb11a3696341413,0xf24f424690f2bb31,0x4514514540a02143,0x640f69640f60a695,0x9128b216910911b1,0x8b693eb315313636,0x45134f367a27a8b2,0x1361cb1134f42321,0x516565a138b318b3,0x341698b993136999,0xb99243234f8ba71f,0x134f312131334f38,0x13534f1413434f12,0xd41f0b3634f8b38b,0x43692318b531590d,0x992411a094234f69,0x4f14142411a3334f,0x369429690f2bb243,0x13131cb1634f6931,0x9a0d31a0d31a0d36,0x1291501213413132,0x430d041734f41435,0x20d6070424f13603,0x43a0d3a0d68d3a0d,0x4f0141991834f413,0x34399334fc24f1a2,0x3934f43d24f43434,0x4fc34fb34f78d434,0x34f1330d0178d283,0xb24d34f534f03b07,0x350d414142358d07,0x4f540524f5451414,0x534540c830f450f2,0xc20538d454232434,0xd27a27a24206924c,0x724f52525d34f3a0,0x1435252db248d540,0x34f5450d0824f1c,0x432834f450d4541c,0xd0940943934f4343,0x4c34f24b34f09478,0x9a0609a4d34f2320,0x904e34f09909a040,0x209a404010f34f9,117507588]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := decS stop_W 141 [0x541fd830121e2647,0x32fd01254733b012,0x1e264730126431e7,0x3290129bd6483014,0x264eb73051e2646,0x98301264eb8b833b,0x6461e63290264eb6,0x647301c5e2647302,0x171e2647301d5e2,82831915024802915,0x32901281e6483e5e,0xc926473f5e012647,0x329b901c9470106e,0xc9473b901c9457d7,0x1c924098393b901,0x3b9d0d01c92483b9,0x441d83d0d01c9247,0xc92441d73b901c92,0xd732901c94aa7301,0x24aa09730124aa27,0x832901c948b701c9,0xc964832901c96409,0x1c9640973291a01,0x2646301c9643c739,0x470126426e616e01,82344019992103206,0x351d016457d7351d,0x2648351d01264098,0xd012647351d32d01,0xd732d01264651d32,0x64b5d651d01264b5,0x97336e012647012,0x126446e7d6d01264,0x73d7356e01264730,0x4d01c92470a91264,0x26473fa01c964734,0x301c96a64730ed01,0x6466e83011ed2647,0x90176e26483b9012,0x5a73b90152d2473b,0xd01245a7493b9124,0xb8301245a41d73d0,0x1248b7329b901248,0x8329016457d73b90,0x441d8329d0d01264,0xb901248b83290126,0x51dd0d012648351d,0x48351d0126441d83,0x264751d32db90126,82836508157786369,0xb901264b5d751db9,0x43c839b901264098,0x86e0126473b90126,0x1e73b90126491e83,0xab90126483012649,0x1c749b9a9126473f,0xd0d0126473b90124,0xb749b9d0d1264749,83700628606423660,0xd73b9016a26483b9,0x901264801264096a,0xcdd0d0126473d8db,0xd6ad73d8d0126478,0x1e8d26480126441,0x5a8301e8d26473b9,0xc2d6483012a1e4aa,0x2d24aa5a830152d2,0x830152d24aa73015,0x409830152d96e264,0x12ed264730152d26,0xa79cd0124aa5a730,0x2d4aa5a7301241c5,0x483014bd2647012c,0xc2d647329012c2d6,0x3b1e01245a739012,0xa5a73290124aa5a8,0x9124aa5a6490124a,0xe6470124aa5a0974,82369731716190886,0xcd8ec29012640983,0xe012648329012643,0x734ed012647329b6,0x264c6e73015ed264,0xd801e6d264097301,0x4aa8b832901264ab,0x30124aa8b7329012,0x26472901264aa098,0xb0264d1e73c1e3b0,0x264733b0a9264733,0x33b0264f974933b0,0xd0264733b0264097,0xc5d33b0264733bb9,0x26454d7c5d302646,0x9d73026454d633b0,0x30a9264733b0264e,0x6409749cc02646cc,0xcc0264096cc302]
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 1259 [0xf34f4e34f070160,0x3414341413515434,0x43434341503044f4,0x4f24342049a4349a,0x42342420d903b004,0x4149a40b40b44a40,0x1434141414341413,0x2031241241021b04,0x4fa242421241b21b,0x1203123425010245,0x133910740230144f,0x1691339613901690,0xca2a1ca1ca1ab12a,0x10ab1a2d244f0ca0,0x5010ab010151810f,0x8a18a33d02a01010,0x994b50199422f60,0x44f522f0604b0901,0xb0900905010d0092,0x8a622f02a0101604,0xb1d06009009058a5,0xda2d01009508aa2d,0x4c04c0505020d88,0x50515050598d0ca,0x8a98d43d06009065,0xa1644f88d0100950,0xd04a01a2d0ca3b1c,0x6060f904af988d98,0x740101010101460,0xf90610832f190d06,0xca1016069169f901,0x10844f744f1ca9b1,0x2a744f0202a01515,0xb844f1f910f94b20,0xf94bf964b2021f94,0x207407101012102,0x944f160602502505,0x170740147010c1d,0x32f10a32f944f101,72357554823433483,0x1016901610901601,0x109602169010963d,0x101073d101010106,0xa15a0402a1010690,0x32a051305a1ea39,0xa9b1ca159b1516b1,0x504050561da44f0c,0xd510da44f5ab5ab0,0x1f599051f69996e3,0xc8a61d51505ab5fc,0x9b19bca105698a6f,0x19bca9b059b19bca,0x5105b2dc44f0ca9b,0x4b201c44f244f051,0x9b02b2da2d031020,0x4fe44f09bca1ca51,72625706571681780,0x1f95e44f02b2d02a,0x69f94b5164b069f9,0x61f01010f44f51,0x3d0061f0061f0104,0x40101069015101f,0x4090102a15029905,0x1e62f00901020901,0x5ab05050402a0105,0x5010a8d507505040,0x405050405250a8d,0xa691604d03509901,74079949456713368,0x1172f5075045102a,0x50a8d50502a0105,72341761708871506,0x2f50750154f50212,0x2010572f102a0147,82559449700581392,0x4f0071f561d0203b,0x50561d010690125,0xf9354f0071f0071f,0x3b0161df91203b0,0x2010972f102354f,0x750450505050101,0x72f68a5254f05051,75280199647274250,0x20d72f1420310102,0x5051050650501090,0x1f50406505069ca0,0x69060761f045076,0x698a614d58a5354f,0xf141010101021015,0x9707031052010282,0x2f1670150092f10f,0x1091021040701019,0x50f9288d0310492f,0x4f0b71f010b71f01,0xf00d1fb2d0ca0145,0x3c32554f98d02554,0x4f4313c368d3999a,0x9a754f0319a99365,0x1010491019914399,0x9904901854f0ab40,0x1068d954f14904a0,0x91490498a43410c9,0x990990101498a14,0x99c999131c9a54f,0xb4099b54f0994999,0x4f09949049c54f0a,0x8dd54f44904049b5,0x4a0990990409906,0x990498a131a54f04,0x4920409909908a49,0x490ab40090204902,0x8a20902040c90204,0xd4494c9e54f09049,0x9009498a78d08]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := decS stop_W 141 [0x443d7cc30e1e2647,0x73026443d6cc3026,0xd02646314d0a9264,0x470a924b64097314,0x24b41c6490a924b6,0x9d6463024b6cb630,0x7024b6409f97302c,0xc1d646302c1d6409,0x8330d012648b8302,0x423d73290126423d,0x30d0fc2647329012,0x48330d2902646983,0x2642a8330d1a0126,0xd29012648330d01,0x7d7c0d290126473c,0x6440d8b829012646,0x830fc26440d73012,0x40d8329026440d69,0x6440d2a831a01264,0x351d1a0126483012,0x2647332d29012648,82836507889314049,0x832901648b27d829,0x8bd98329012a9d64,0xa012648b83290164,0xb83012648bb1d831,0x8be6e830126d6e48,0x12648babd8301264,0xb83012a9d648b830,0x648b09830a912648,0x73290164d6473012,0x4d96973290fc64d9,0x290164d92a832906,0x647979a329026473,0x9026409798329a92,0x7983292640979732,0x2647973291a0264,0x473026479b1d731a,0xc26409891d329026,0x291a0fc26483290f,0x4b1d731a0fc26473,0x329ca0264730fc26,0x2646329b2d02647,0x3290a92646983b2d,0x4698329026409698,0xa02646973291a026,0xa6971a0264696291,0x2642a6962902642,0x6483290264b1d698,82221974138703890,0x48329016411d7329,82832022700687654,0x483290126cb7491a,0xa6409832901295d6,0x329016a647329016,0x409832907c264098,0x264092a8291a0126,0x4801264092a72901,0x64f1e83afd290126,0xd1a0126473291a02,0x2e6329012402e700,0x290126d4d7301240,0xe64801264b1d2a73,0x4d680d48329012f6,0x216d680d4730126,0xd48bc3012680d483,0xd4d9698301ac2680,0x207e64d648302680,0x9730ac216d647301,0x4bbdd97e5d30264d,0x79730124bbd63012,0xa30264d9730ac264,0xdd973264d9097979,0x30264f5d630264f5,0x41cd973ca0264d97,0x601264a2d0973012,0x264097973f2d0264,0x647302643c797390,0x26409697393ca02,0x6973090d26469739,0x61d264097302643c,0x73090d61d2647390,0x2640973061d2643c,0x700c12640973907c,0x227e647317e01264,0xd6302643c12e7301,0x642b0979730264d9,0x26469a30a9264702,0x69a30264097499a0,0xa02647979a026409,0xcb79630241c7963f,0x306a264097983026,0x64acd7306a264797,0x6493ca026473ca02,0xa0264f97493ca264,0x646973ca264f963c,260610]
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 1214 [0x9009049094909040,0xf54f409040949040,0x449409490498a409,0x9009498ab34fb14f,0x1c9421b8d2019910,0x4f010c910d40919a,0x9969109020b8d216,0xd010164f10401b8d,0x954f04854f0402c8,0xc8d464f364f04a04,0x564f1364f0a71f1,0x9490692090098a21,0xf44909664f4564f0,0x92490498ac34fc14,0x3b071d0141312024,0x13101010764f691f,0x12971d132971d129,0x1a64f964f3864f13,0x864f29029129b64f,0xfd64f129c64f2291,0x74f0f64f2910e64,0xdba92d964f03131f,0x4f01310374fe8dd8,0x913024d8d20293a6,0xf8de8d7b64f01232,0x12410374f303d64f,0x64f13764f1513f8d,72356167587155774,0x9103129329131313,0x2774f29674f12912,0x1310219d09d131f3,0x19d132913109d293,0x32744f020f9202a,0x9844f1f91020f94b,0x701010120f94b21f,0x2031644f9910a74f,0x4f2020991a74f3b0,0xc74f10f903bf90b7,0x71d3171d371d103b,0x20f920203bb74f0,0xf0103b0d74f454f1,0x3bc74fb2d03be74,0x9950a74f99554f02,0x9929d199099052a,0x19ac2d5050539d99,0x500c20c2c2d04a99,0xc90c904a04a49d0,0x49d4904a01010c91,0x59d0490490290d01,0x207c969d0501cc01,0xa2020f907569d0f9,0x74fc64f402015104,0x84f4904929d29d06,0x70104a04a684f05,0x3101584f74a079d2,0x179d684f0c90131,0xcadb2db249010171,0x2884f0ca09949549,0x64f2c92a84f984f0,0x39d39dc9ca774ff,0x20492c9ca2c9202,0x2049020d2d20c902,0xd2c9c84ff9884f20,0x92f9205c9f909dd8,0xe8d40c9984f0c96c,0x4a84fc2dc2d019d,0x4f0102c90d2d20c9,0x501c41c4010201e7,0xf9201f9010101707,0x701015f905061010,0x4f1259d89d492031,0x21d2d49149c74fe8,0x69d1f910204989d1,72692493586540445,0x310f932b74f0707,0x4f1f907160120c92,0x307407010094ff8,0x310140094f1709a,0x1290129129143152,0x294f29201529194f,0x25394f2930201293,0x204a50513101315,0x94f5054194f5494f,0x504a050504a04a04,0xab0505010754294f,0x2594f0204a20740,0xa04a0594f50540c5,0xc1074a504a050504,0x4952394f5010505c,0x20496950549810f5,0x4954db249810f249,0x107541c404954950,0x1c92f0410465050,0x694f0204fa2f0409,0x1d1794f694f01049,0x4d0204047021010f,0x20092c909052049,0x505602d02c902069,0x9044904905040502,0x701010a4d1c90900,0x2020710701010710,0x945024b4d0894f4,0x9696ab2f0920894f,0x15090d01404794f0,0x4a04702101021010,0x249994f02994f010,0x204a028a20401010,0x4010d02048a0ab40,0x4f0a94f28a242050,0x6df2d410dc94fb9,0x49d08a4528d20d7d,0xd10c910c908a0205,0x4904030407015016,0x159d26d01a94f490,0x9969201036d17010,0x2d94f06940299090,0x502e94f420405020,0x2069020204010d2,8680402178]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := decS stop_W 161 [0x1c696490a9264697,0x6973026cb6963024,0x6a264697026409f9,0x4d74944d01264730,82824661504632384,0x26473012648ed7fa,0x9fa0126473fa019d,0x64ba730a91241c74,0x490a912cbd473012,0x474d7490a91241c7,0x901264ba7490a926,0x1264ba601264ba64,0x1c09730241c74d63,0x301241c41d730124,0x2636d63026d26cb6,0x6d630126cb097301,0x22e640973026d264,0x970121d264097012,0x26409f9701264ba0,0xbd7307c6a264707c,0x6a229d6473012645,0x1254830137e25630,82559942329881520,0x4d733b0125cb733b,0x9d01254701254095,0x733b01255fd7c5db,0x5409701254e9d54d,0x257fd443d806fd12,0x4714d01254097301,0x4b54ba74914d0125,0x40973012547e6012,0x4b54ba098012c9d5,84474739795001362,0x9963018fd2c1d548,0x2d01299463017ad2,0x456d701299477d66,95796954829791253,0x7e73015456d57e73,0xd0125483015456d6,0xd01fc254891d330,0x547c0d01fc25473c,0x125487d831a032e2,0xd017b2542a8330d0,0x8330db2d01254830,0x54698378d2901254,0x2542a69830d1a012,0xd290125469830d01,0x2a71a0125467d7c0,0x12549fd8c0d01254,0x30125440d8c0d290,0x30125440d87d891d,0xd8017b25440d2a8,0x40d6983b2d012544,0x440d2a6981a01254,0xa7bc1a0125470125,0x90154d9801ac2542,0x90154d987d891d32,0x829017b54d92a832,0x9698329b2d0154d9,0xd92a698291a0154d,0x1d1a012547290154,0x7989a2901254098f,0x40979832916a5409,0x91a012548291a125,0x891d1a01254791d2,0x125481a01fc25409,0xca01254871d291a0,0x29ca012542a8291a,0xa54698ca012542a7,0xfd1a012548329016,0x9473291254ba729b,0x99411d732901e1d9,0x2901299409832901,0x4749291a01299483,83761365182845593,0xd1d0129947329d1d,0x9473291a01299483,0xa0129946291a0129,0x42a6290129942a71,0x3290154dfd801299,0xa8329017c6a54849,0x92a8290120d54092,0xd4d092a74c012540,82679772175860005,0xd254731a0125d4d7,0x301254d5d731a093,0x3d25461a01224d46,0x61a01254d5d71a09,0x224d42a601254d5d,0x52a7093d2542a601,0x54d5d2a73290184d,0xa634c0125d4d7012,0x129934d630184d52,0xd63016a534d09730,0xd12540973016a534,0xe5d3012580d480fb,0x47bc3012a4d80d48,0x580d483012a4d80d,0x580d4f5d830ccd12,0x7e5d01ac25473012,0xad299479a01ac254,0x4730197d29963018,0x125cb73d1d01277e,0x90d15466d73d1d0,0x87e73015466d3c73,0x466d97e73015466d,0x8f2d012540973015,0x9409700c12540979,0x30129943c7390129,0x1dcd564900c12547,0x800c17c254749390,0x4a7e64c00c125409,0xe630129976d63125,50406839]
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 855 [0x4d94f099d504020,0x699d5050204e94f,0xd2d656d02024905,0x66d1c905090d5104,85965534874575184,0x3f16009743f06069,0x15076d101c901084,0x507450507401020,0x90504099d581d074,0x1a4f5050401a9d56,0x4f504022a4f99010,0x501a4fa9d405043a,0xd01549a3a4f581d0,0x2e7d86d1454a4f81,0x7490d81dc8d05101,0x507404d94f0b31f0,0xd5075045740340f0,0x743034740508a0a8,0x1590d07405074010,0x6102107010150510,0xf51545a4f281d201,0x65a4f5464f692c43,0x9d490696d0250750,0x3f06069016020208,0x53f1009e84f01f4,0x324654f1a4010120,0xa4f954f0142754f4,0x9909b54fa54f016,0x4f8a4f0d54f47a4f,0x91341e54f691097a,0x1b8d09109f54f00,0xd011a49a4f52164f,0x364f01aa4f0401c8,0xf21a5aa4f0ba4f21,0x564f4aa4fba4f464,0x51060400a02664f3,0x51c910101011ac91,0x10101011a5c95151,0xa4f17012940c64f3,0x4f2089d64f20890c,0xe64f2932930229ca,0x1013291229da4f21,0x74020eb701d1f02,0x24202d1f0f64f317,0xd201ea4f241074f7,0xea4f014203d1f0d8,0x374f2129740e8d2,0xf8d12922911a0101,0x4f1030574f212910,0x4f1310213eb12967,0xd010106019d09d77,0xc2d01539d0491529,0x59d4900949d10f92,0x101009f9584f69d2,0xfa4f09010684ff9,0x84f17f91f979d027,0x20a84f401984f208,0xeb0101010c84fd2d,0x101010500b4f5010,0x510506010505050,0x53f60f91f9106506,0x1040101610691f98,0x1015121289d50b4f,0xa01a1b4f04101a04,0xf9161f9101010101,0x1eb070f84f101f91,72409712792899696,0x20401011a010101,0xa1b4f2b4f0109c,0x9101014910910491,0x915015194f302310,0x312923529012912,0x99494f010394f13,0x5051291099594f02,74661513258885200,0x3f10900900901309,0x73f009701694f017,0x1042d3b4f16794f2,0x1a013b4f052d1040,0x9894f4d73f04490,0x1a040401e73f0090]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := decS stop_W 63 [0xdcb6490a912a1d47,0x2a1d409f973012a1,0x5474c0125467d701,0xc0129947494ca912,0xcb734c015411d734,0xc01224d4734c0125,0xa734c093d254734,0x254ba0a70a912994,0x9d09730125c7e601,0x19ad2994601254d,0x40989a016a254098,0x12540979a0f3d125,0x973ca0125cb70f3d,0xa012994701254ba6,0x54749fa01299473f,0xd01254749fa01e1d,0xd73012994ba749ef,0x1d9947490a9124eb,0x91299486d70a912e,0xba649012994ba70a,0x12e1d54ba7012994,0x547490a9120cd470,0x54ba86d7490fbd12,0x4701ecd254ba7012,0xd12547490a9121cd,82555350107328755,0x54ba701254bad7e7,0x1254bae7e701242e,0x4ba601dbd254ba70,0x31f7e254ba731299,0xd299631254ba08e7,0x730129952e6301dc,0x1299cb63016a2994,0x536d63015418e630,0x1a7d536d630121d,0x36d0973125cbba63,0x30184d21d5630125,0x5409730184da7d56,0x28e540970121d20d,0xa701220d54ba7012,0xe54ba098017c254b,0xdbd254ba09801242,321249873991425]
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := stepQ (nl := 717) (nx := stop_x_6) (decH stop_P_7 314 [0x614b4f5034b4f501,72343471423488257,0xb4f1010101010404,0x7d14b4f011a047d3,0x4f01994f0120305,0x2904fb94f71a94f7,0x20e94f401c94f99,74877779519248642,97758682817032454,0x155b4f011a6b4f01,0x504050456b4f0150,0x4067b4f09904010,0x8b4f105b4f6b4f1,0x151621f501405101,92065390031626352,0xa01640f057b4fa9d,0x8b4f019b4f501011,0xd405019b4f011a01,0xf40ab4f5040501a9,0x2ab4f014281d02a4,0x11a0101011a3a4f0,0x40502050421bb4f0,0x1010101049904a4f,76285151889367120,72340172888409092,72340172838076673,0xcb4f0314f11a0101,0x1a19905a4f402021,1519534430033]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9) ++ stop_d_7_10)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1317 = stop_d_7.length := by decide +kernel
set_option maxRecDepth 16384 in
def stop_P_8 : List (List Nat) := [[0,1,2,5,4,3,11,9,6,7,10,8,14,26,12,18],[13,16,38,25,20,35,19,28,22,30,24,17,23,36,29,45],[21,33,37,46,48,15,51,27,54,34,40,39,31,52,32,47],[53,70,67,69,42,41,64,66,71,60,49,55,50,84,44,58],[74,57,124,150,93,79,107,77,78,43,108,112,115,83,173,100],[197,98,137,175,138,73,135,131,227,75,142,223,82,236,87,198],[105,72,202,897,964,56,174,1368,206,248,143,157,777,864,865,65],[161,1453,191,1493,315,1704,229,144,225,643,708,738,797,816,835,884],[923,924,941,955,965,979,998,1146,184,148,1366,1409,257,1501,153,1754],[243,519,244,224,550,301,86,125,109,624,660,662,693,694,696,697],[698,699,710,722,766,767,770,771,778,783,790,791,792,808,828,829],[139,854,856,859,62,891,892,898,899,904,905,909,914,928,950,956],[1117,1128,1132,1149,1150,1152,1155,341,255,1181,1184,1185,1187,1194,1195,1196],[1207,1208,256,203,1234,1235,1253,1260,1286,1288,1291,1316,294,1333,1335,1345],[1346,1347,1354,342,1373,1440,1454,1458,1492,1494,1496,1497,1498,1510,1511,1520],[1526,1551,1558,1561,1573,1574,1575,1584,1585,1589,1592,1596,284,1602,117,1641],[1671,1673,1674,1686,1691,1695,68,1741,1743,1756]]
def stop_d_8_0 : List (List Nat) := decS stop_W 45 [0x1264fb7301c97647,0x45a83b9017264830,0xec30172648301726,0x176473017264aa8,0x41973017a2647393,0x6463018264730126,0x8963012648970182,0x9730726479701264,0xa91726483072646,0x64f9849301726483,0x7301726409830172,0x125419732917a254,0x5473290182548329,0x2901254898290182,0x542a829012548973,0x7bc3017254830172,0x8254d9831254d919,0x9898018254d97301,0x1254d9897301254d,0x2548973901825470,0x9749390175473901,0x18540a639017540,82550238421891223,0x83017b7a254894d3,0x1981d83017a25469,82544313832051284,0x196b862e30125473,3150420]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 1033 [0xf1d180f1dfc03079,0x79fc40f1dfcf1dfc,0x7921f1f0f1f798fc,0x187913f1f02f1ffc,0xe90901798798020,0xb494f1fe97960d4,0x9497f1f6f1f5f1f,0x74de960de974d090,0xd260d8f1f7960d40,0x79090097960d7960,0xdb4cdb4cdb4cc94c,0xf1f179db04cdb4c,0x1f6dbc9792c92179,0xf1f6bf1faf1fdb9f,0xef1f67f1fdf1fdbc,0x1c979c96ff1f0db0,0x14141da1303079c9,0x2f14141491c91da,0x1aae2d1793017940,0x102f798f1f1796a0,0xf6202f1491aa7921,0x79aa791402f01302,0x420da2b0d2b0d202,0x9502fb0d6190202,0x794079019090090,0x303202040da09009,0xd370d30230179040,0xd6302102f1f1f070,0x8230790303602f70,0x201d2da201d201d2,0x19ae984d282da2da,0x2f499ae949e9493,0x9a6499f1f6149108,0x2f9a493490495949,0xfa02f18a94de9690,0x59c02f4a07f1fb02,0x31e02f013d02f44a,0x994de994d4a94de9,0xbf1faf1f12f1f4ae,0x2f502f8a202f18a,0x112f1012ff02f4a6,0xf2d3e93e93e9212f,0x2f359369369f2d2a,0x12f0969412f34931,0xe9f2d69712f612f5,0xef1f0950d2a69f2d,0x3812f69f2d69302f,0xe9b12f69a12f912f,0x4d049c12f0ba5902,0xe12fd12f2ba0190a,0xba022f0a4de9f12f,0xbaa4de9222f122f2,0xff1f050d3f1fbae9,0xb79879322fba402f,75807132586615550,0x4010deb10deb10d1,0xf02feb49128279eb,0xeb1322f0b12f412f,0x722f0c79479b4d01,0xd3020d794822f79,0x90c3020d0c20d0c2,0x3012f902f0c02837,0x903d12f00c0512f,0x109141da141da139,0x4133b0134922f109,0x34e12f31313a22f1,0xd280d20231313179,0x790420da2011d080,0x2f80d619020b22f2,0x1c22f080d612f011,0x403010790401940,0x17904d22f1040da1,0x101712f011902102,0x3e22f709da37cda3,0x907937f22f7c37c,0x902d302d37c37c37,0x63b907c84d370910,0x4df12f37c3212f7c,0x91819a19a19a101b,0x69199f91294a14a2,0x32f1991991691691,0x9129132f99131690,0xf13169169169151f,0x2f10101012969232,0xf101012905101033,0x91021290ba1ba432,0x1132f01010102109,0x4010179042010102,0x1f1010301532f010,0x1f914a14a14a2972,0x32f616931632f613,0x9669161610129315,0x29693732f151f916,0x832f101691691691,0x1010151010101290,0x1ba1ba101290932f,0x694156916915151b,0xc12102ab11b01029,0x715151515215c125,0xb5695691584d1529,0x1ab1069512d6956,0x9aa96c639aca0201,0x4b64a96bb1619606,0x9aa91bb3a9bb41a9,0x34bb9a902fa94a93,0x2f8a414a14a6a930,0x10b32f18a14a7ba3,0x129017b1c02f8a29,0x15a17b8a48a4a17b,0x2f2917b13b32f10a,0x2f1297b0102521d0,0x1e32f8a48ad32fc3,0xf2917b119101010a,7682]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 45 [0x54791983012546b7,0x83017b2541983012,0x2541983012541969,0x3012540919849301,0xdc82548359012547,0x6973018254798301,0x7490182547018254,0x182545b7018254f9,0x2549b75901825470,0x479701dc82547018,0x30b0125489801825,0x125489830b012547,0x7017b2548973042d,0x1254897012546989,0x89749012548970a9,0x12540989701254f9,0x48970125489f9d70,0x25489fcd70172e25,0x96b70b0125489701,0x42d1254897012548,0x7989701dc2548970,0x83012542ad701254,0xa3d547f1d3017254,0x4830170d25473017,0x254097999a301725,0xd73047d175473017,0xd01725483012545c,0x54830112d2547371,63570290]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 822 [0xdf0f00a05909b25a,0x1290314a12c4a010,0xa2917bf32f8a414a,0x8a4a8a7b4a1f02f8,0x7b4a7b48a042f191,0x41142f8a4a8a7b6c,0x4d4b3242f8a18a7b,0x4d4a1342f8a418ac,0x4bc4d4a30344a8ac,0xb8a4a012f8a4bc4d,0xa15a3101313015a7,0x442f1112f2912915,0xa17b148a48a542f,0xb1f97b1313010a01,0x2f2917b8a48a4a17,0x312f81d55a17b121,0xc10611c81d59642f,0x2f306742f3151511,0x1293f91295153084,0x2f03103942f63202,0x30b42f3021031a4,0xf2032c037ac42f03,0x3031742f30690412,0x34b36937a313697a,0x55a55a369512f2a,0x42fd42f612f870f5,0x51401401025c515e,0x15f9137a037a6031,0x512712f1297a0315,0xb36937a37a697a31,0x55a7a369812f2a34,0x42f912f81d55a55a,0x11c5c71f515052ff,0x7a6152f31511c146,0x31515f9137a252f3,0x951515a12f1297a1,0x52f16917a151f912,0x7a697a2c16917a33,0x821f692c37a3452f,0x1f10b12f7a821f2c,0xa131152f37a6982,0xa12b010ab010ab2,72352344713267883,0x1901901019010101,0xa101290a12b0101,0x90202b0151010101,96034690053052673,0x2f10a101290d12f2,0x2f2ab25a102104e1,0x10ab10f905050d65,94860026468174352,0xf12f4a0f50a21901,0x752f0ab24b190310,0x119019020022f201,0xab0a010290ab1f9,0x122fd4dab0a10101,0x9019010190101010,0xa852f050d0ab25a1,0x1012902010df0f20,0x290104222f1010a,0xa10322f20402ba02,0xa792912910314a14,72472393406284308,0x815101952f01a42f,0xf9a101021792901,0x9a422f794c0f2c4c,0x219a7930b03a52f1,0x420129c29c20b52f,0xf32f9cac020522f2,72555874833154800,0x71293040403d52f,0x4301413d52fb52f1,0x321db4d121d2e52f,0x796ccb179515cb10,0x951956c191f52f19,0x90d590d519579197,0x1931197954194195,0xd062f19142f90d6,0x7934b37934b51959,0x93691162f369722f,0x3134313dc3dc3737,0xfdca9373822f7934,0x2f3dc3dc262f3342,12373]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 46 [0x25433d73fa017547,0x4749301729948301,0x3018c25483017299,0xd25473018c254749,0x4730176a54730110,0x7301c97663018a25,0xb9017267301726fb,0x172673017265a73,0x1766301726aa7ec3,0x26730701d2663930,0x730172619730177a,0x9701782663017826,0x6017268963017268,0x7307266963072679,0x9301726730a91726,0x726097301726f974,0x7573290175d97301,0x29177a2573932901,0x7825832917251973,0x9829017825732901,0x1725897329017258,0x9849329017258290,0xa017258329017250,0x25731a0172573291,0x9017252a800d3017,0x5b1d73017252a732,0x3017250dd730172]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 1145 [0x315922f151529391,0x291f901513018151,0xfa2fa20215a22f1,0xfa60210fa20fb0fb,0x362f0fad42f0442f,0xb790fb79009010fa,0x279fa20fbfafbfaf,0x542ffa8b17902010,0x91652f0fa0e42f09,0x2f205a0600901790,0x5a160105602e4d36,0x2d022d5a22d5a22d,0x21010210c22fe4d2,0x901915a365a01901,83625659306741777,0x101513102d22f129,0x515e22f152971510,0x8a0f0a50a50a5151,0x515131d5f22ff4d5,0x562f0a02b30462f,0x2f79315e52f310a1,0xf1d862f762f79866,0x62fa62ffc962f879,0x879fcd62f0c62fb,0x8172f05df62fe62f,0x94372f0272f79879,0x572f472fe97974d7,0x2f872f772f672f0b,0x72f0b0b72fa72f97,0x79e90662f60d790c,0x9e72f60d74d4d72f,0x60d4082f0f72fe97,0x282f0182f7960d79,0x3d03d79762fc979,0x2fc979482fc94cc9,0x882f782fdb682f58,0x872fb82fa82f982f,0x9dbe82f0d82fc82f,0xf82f79c979c979c,0x392f292f192f092f,0x4572f1aa03d7915d,0x25d179aa592f141,0x3dd72f79892f792f,0x92faae2d5b1992f0,0x2fc92fb92f1aa79a,0x79aa1f92f0e92fd9,0x805d020a2f0179aa,0xf02a2fb0d1a2f190,0x9807901944a2f3a2,0x2f7a2f6a2f5a2f07,0x790ec04b72f088a,0x2992f862f15d25d,0x2f0aa2f70d9a2fec,0xf01dca2f0790ecba,0x92f482f0b50f0e72,0xa2f8ea2fda2f05da,0x2b2f1b2f0b2f01df,0xa0da4b2f01d3b2f0,0xd7b2f45d35d801dd,0xcb2f85d75d65d055,0x9ea2f8e98798db2f,0xc2fe9fb2feb2f7,0x2c2fbb962f9a1c2f,0x582f1e9572f13c2f,0xa2fbbb92f1bb682f,0x1fa2f9ae99a9a2f1,0xd14795c2f9ae913d,0xc2f8c2f0107c2f95,0xbc2fac2f9a13de99,0xec2f18adc2fcc2f1,0x913d14a0872ffc2f,0x1d2f44a790d2f8ae,0x4a4d2f13d2f01a5d,0xf782f1f72fe9a62f,0x2a2f8ac92f18a882,0x90b2f4ae94a1aa2f,0x2f4a6d2f5d2f13de,0xad2f9d2f18d2f7d,0xf30bd2f09069b62f,0x92fc82f050de9b72,0x9ba2f07a3a2f07ad,0x1b2f69369dacd2f6,0x5d379dd2f6902b2f,0xe2fa5dfd2fed2f9,0x9423d05d2fe91e2f,0x2f35e2f4e2f3e2f6,0x9e2f38e2f7e2f06e,0xbe2fae2f7ac62f69,0xe92fd82f7a50de94,0x923de969e9ce2f69,0xf2ffe2fee2fde2f6,0xf2f696d2fe91f2f0,0xba790690da0ba02,0xba3b2f024f2f3f2f,0xf2f0ba019423d0e9,0x90a4dba7f2f6f2f5,0xf9f2f08f2fba23de,0xd082fe9bad62faf2,0xe9ba4f92fe82f050,0xf79879bf2fbae9ba,0xd810d8df2f798cf2,0x3e2f7d2febac2f35,0xd0b5debbf2f02f2f,0x8103f003f79879c5,0xcbc2f45d820d879,0xf2f05e2f4e2f8d2f,0x39272fe5d0d5d0c5,0xd10403f090182f10,0x503f390910f82f25,0x495d10c2f55d603f,0xf2f06e2f314703f1,0xdb5d3979803f3916,0x32d3f5d0732d30d5,0xf1965d02b03f0790,0xf7e2f09d2f80dcc2,0x7f5d079080194c03,0x908e03fd03f0e940,0x8e2f191190203907,0xf7015d013f0906d0,0x13f7ca5d3213f113,0x2d3079513f7413f3,0x282f7c07372f0393,0x5a2f0a2f092f099b,0xf1c2f85d75d7ca2f,0xf09e2f3ad2f7cdc2,0x32d3e5dc5d737f2,0x26d181816d18106d,0xa161d136d0151818,0x14a1819a19a19a19,0x6914aa13f913f14a,0x3f15131040691691,86124270131953585,0x91e13f015169133d,0x13f1516933d16916,0x18069151f9a13ff,0x1ba10023f1010101,0x1ba1123f010133d0,0xba1ba223f101033d,72340174969971696,0x717071710801423f,0x91523f0151017171,0x9101013913913913,0x953961d5393ef0f3,0x39123f5c0d51513,0x901019b0790423f5,73785961917454343,0x8010101026d1051,0xd26d020108050f91,0xd0d1523fe13f0136,0x9161d15171715171,23173784999187]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 47 [0x17257bc301725d98,0x98301725e4d7bc30,0x17ac2573017ac25d,0x5d973930175d9730,0x31725d91973177a2,0x825d973017825d98,0x97301725d9898017,0x1725d9801725d98,0xb7301725d9098493,0x3017825839301752,0x2589739017825739,0x8493901725739017,0x7250973930172509,0xc73090d172573901,0x301701d573017253,0x51973930177a5739,0x6393017857393017,0x9301758973901785,0x17e9573901758963,0x9739301dc7573930,0x3017b75739301757,0xd757393017569739,0x3017582e73930161,0x17573930a9175739,0x7493901756493930,0x1750973930175f9,0x1757390175096393,0xd39301757393090d,0x3c73930175e4d700,59965813]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 841 [0x1723f050101016d1,0x29b0790101801010,0x5923f010846d16d0,0x10da1f9150101010,0x1710171010101010,0x1517101517171717,0xd51a23f5737d0d5,0x3157b23f5171507c,0xd1a23f5146d0181,0x19a19a181818181d,0x14a721f14a19a19a,0x3f14ad23fc23f14a,0x16951f915f23fe2,0x169169169151923f,0x9143d0c23f104069,0x6971d1f915133f16,0x16943d1691691691,0x1ba10233f10d23f,0xa101b23f01010101,0xa10333f10143d01b,0x1ba1ba1ba1043d1b,0x10101433f0701010,0x1710717101010180,0x810101017171710,90359416324423937,0x6916915169169105,75331292488653057,0x101c0d10209c0f01,72347869427798048,0x1010101710203905,0x91717533f1071717,0x9139139161d13913,0x1717171d0d101513,0x3f01bea2f0101017,0xf1733f0801b80163,0xf51833f01019afa2,0xa1b33f9aa33f1933,0x166d0156d5181019,0xf33f176de33f0b2f,0xb2f970f4a1043f4a,0x243f51143f501901,0x303053d5e33f1b6b,0x51543f50443f5695,0x53d1b2b2f970f691,0x843f743f5643f695,0x1ba43f6b943f156d,0x1691c43fb43f691,0xd01b01b801d43f05,0xae43f010c0d01b53,0x53ff43f053d1b0b,0x3b2f9c0f1bba166d,0x901901bc0d153f1b,0x1691b518104b2f11,0x91253f0151b153f0,0x453f353f08106916,0xf86d08553f010101,0xc50fb43f0135d753,0xf2ba33f01996d080,0x508190190505f33,0xf45d01a53f953f01,0x443f0043f9a0fb33,0x10197b2fa6d0950f,0x9019019253fc43f0,0xd1010108101c53f1,0x5d53f130d5010855,0xf010b50fe53f0151,0xd0101f53f05c1543,0x63f65d91d0552d42,0x363f15c05c119102,0xf119019166d0463f,0x52d30d42d663f563,0xd010763f11b18080,0x863f515010101091,0x5d30da63f963f507,0x53030e43f5151307,0x10152d42d50a6d57,0x3fb63f156d530d75,0x1d52d42dd63f75c6,0x30d073ff63fe63f9,0x51b90f171733f85d,0xcb2f171c53f96d71,85802692304240904,0xb50f173f0391563f,0x11b136d018273f01,0x101010146d010b6d,75913519059490072,7431743]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 52 [0x77a50a7301739d56,0xa730175190a7301,0xa7017850a6301785,0x175890a630175890,0x750a730a91750a70,0x730175f90a749301,0xd01725730175090a,0x2b73017296d573f4,0x17252b897017825,0x52b09749017252b7,0xe73a5d0172570172,0xe301725730172538,0xd25830172548e720,0x1d2509830a91701,0xd83017a251973017,0x1ad25730177a25f8,0x94d30177a2583017,0x25fcd794d3017257,0x30177a25b0d83017,0xa25798301725b0d7,0x3017b77a25830177,0x7a25830177a25698,0x177a25098493017,0xdb83017251981d83,0x1725db730172519,0x196b862e30172573,0x73017256b7301725,0x1825197330e01725,0x5791980182519630,0x3017b72519830172,0x2519830172519698,0x172509198493017,0xe98573017e982583,12311]
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 1092 [0x3f56b5231f0986b5,0xa5f0f19a6b9a5837,0x5149a4a63d15f0f9,0x3d6b5673f010573f,0x6b4a873f773f19a6,0x44a9a63d1611f14a,0x4a151a73f015973f,0xad6dc6d63d6b611f,0x3da569e73fd73f14,0x69012d6912d1b569,0xd5c6d6b083ff73f5,0x51b69f6de6d569a1,0x9a1d6b12d6912d69,0x9d6d6b583f483f56,0x3f683f0501b05056,0x17d07d04a1d06b78,0xd6b0ba373f6bbaab,0xba24b83fa83f0a1,0x63f539339ba6b202,0xd91f51202539139a,0x3907d51c83f54539,0xe83f091d05027d50,0xd73f590f773f012d,0x50527d04f83fe6d0,0x105193f093f06b40,0x37d53f57537df6d0,0x7393f54502530d57,0x3f2b320207202050,0x37d5717d5e73f87,74147901219078401,0x1d15851b15101018,0x1010150151691697,0x10191d10101ab11b,0xf7917130d1515750,0x9479633f409b4eb2,0x1414054493f01047,0x404fb2f014179510,0x40480b6d593f010,73909107399001092,0x93f0101010101041,0x70a0434993f893f7,0xa733f031c2f010,0x3d181010a701493f,0xded0f73da93f63d1,0xe93fd93fbb19a183,0xf93f019a19a15c2f,0xa95d17919b1bb9a1,0x151517901815181d,0xd47d1019573f7c2f,0x3f02014bb4bb1547,0x41d1505a0105a83,0x47d9a1a3f1010101,0x73f8c2f1bb4bb101,0xf47d1f93f3a93f6,0x505450a85b6d15de,0x51d939c2fde0f150,0x3f31a93f0a933f51,0xa3fbb4149a13152a,0xb419a1ac2f4a3f3,0x9abb1412c12a3f01,0x73da33f9a1bb146c,0x4bb191195a3fbb8a,0x416a3fbb73d6c303,0x8a3f7a3fbb41bb9a,0xc2fbb419a3fbb4b1,0x8a83db33f9a4b9ab,0xabb83d4b3034bb9a,0x3fba3faa3fcc2f19,0xaca3f1510101977,0x3d93d14bb4bb15a1,0xb15a1fa3f9aea3f9,0x873fdc2f193dbb4b,0xa4a1493d10a10103,0xb3f1b3f8a40b3f18,0xd2f4a103b3f18a12,0x57d5b3f4b3f14a10,0xb3f18b3f4a7b3f10,0x3f15a1ab3f8a48a9,0xb973f1d2f57d133b,0x585da15290f1a3d7,0x5d290f15a505450a,0xd310a56d5151d93a,90583269766272359,0xeb3fdb3f15157d01,0xc3f8a48a0c3ffb3f,0xd2f57d1191010a11,0x9b03c3f2c3fa73f3,0xa66d0200a05a0790,0x1b6d4d2f101b1d05,0x7b13151515014158,0xb3f102c3f41db3d1,0x3f01a3d7bf9100d4,0x2f890f1b1d3c3f2c,0xd00d76d6c3f17b5d,0xdc23f913f100d1c6,0xd6dc6d00de33f100,0xf8c3f17c3f00d7b1,0xdbc3fac3f17b9c3,0x3f00ddc3f7bcc3f0,0xb1d3f0d3f1fc3fec,0xda3d15171d12d3f7,0xd5b3fb1d3c3fc3,0xf100d6d2f890ff91,0x3f100d1d6d00d4d3,0xd3f00d5d3fd23fa1,0xd3fa3d8d3f7d3f16,0x7d14a14aad3f00d9,0x8a40b3f18a14a106,0x14a17d2fcd3fbd3f,0x3d4a8a14ad3fcc3f,0x348add3f1918abb7,0x33f4a18a147b8a30,0x8a6cdc3f7b73d6cf,0xd3f8a18a4a41ed3f,0xe3f4b8a4b410e3ff,0x83d4a8a412e3f8a1,0x4a8d2f8a3030b3bb,0xc3f4b83d043f4a4b,0x51191014a8afc3fe,0xf3e3f19d2f5a5101,0xd3f0d3f5ad73f4e3,0x148a48a0c3f5e3f1,0x131301010ad3dd3d,0xb3f8e3f14a7e3f10,0x3fad2f1d3d8a48a9,0x91d9d3d12d3f7be7,0x901d905691516956,0xfa70f19e3fd9141d,0xe3f5695c0d569cd2,0xb691b51d931be3fa,0xde3f31ce3f56c3f1,0x51fe3fee3f5695]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 46 [0x78255b8301825897,0x2573590178258301,0x30178259b8359017,0x18258963017259b7,0x25798301dc782580,0x98017b7825730178,0x1782569730178256,0x1782580a91782570,0xf984901782574930,0x17825f973017825,0x7e98257017825097,0x60e257017e985601,0x2570178255b70178,0x59017825701781ad,0x78259b7017825db7,0x2579701dc7825701,0x730b017258980178,0xd172589830b01725,0x973042d172573042,0x72569897017b7258,0x89730a9172589801,0x9017258970a91725,0x989801725f98974,0x172509897301725,0x9f9d701758e25897,0x172e725897017258,0x58970172589fcd70,0x1725896b70b0172]
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 1110 [0x53d0c0d50f3f0850,0x303019050505a1d,0x2ae3fd9dd2f06943,0xf3f1f3f5069643f0,0x1d5057a307c3f4b2,0x5154f3f3f3fed2f8,0x51010f73f51cbe3f,0x55a483f51c743f51,0x3f8c3f5a151f3f1c,0x306f3f55a05f3f9c,0x5a515a57f3f1c530,0x1d798f3ffd2f81d1,0x43f1511c11c11c58,0xc15a1f73f1c843f1,0xbf3f1c0af3f9f3f1,0x15a515cf3f1c51c0,0x3b3d1f915a515a5,0x83f50e2f1515a01,0x12f3f62d51583f51,0x3f62ddf3f5ac3f15,72447719906562543,0xc3f083f1e2f1f951,0xda1d051ff3f62d5b,0x1d104f004f0f9571,0x9e3f023d50d204fb,0xd0ab5a1d0ce3fc0d,0xf3f6f3f501943d33,0x4f0691210190190d,0x4f1f910503404f30,73489179384746064,0x4f804f069704f01,0x57aa04f07a302c59,0xf02c50fde3f3e2f0,0x7d9f3f1069069b43,0x4f016910cc3f2c6,0x569069c04f5157ab,0xc3f6cd04f7a6c57a,0x304b407a1e04f7ad,0xf02950f34e2f0430,0xbff3fcf3f3069443,0xb4697a30350ec3f4,0x695e2f7a1f04f7a4,0x3f7f3f340693ee3f,0x56e2f169fc3f4bef,0x915f9515169014f1,0x214f017a14114f1f,0xe6d543f025c5050d,0x105a00d3f5a155a1,0x14f7e2f870f15050,0x6d05cfe3f10414f3,0x101901401401051e,0x91b1d01d3f5a155a,0x505407a0407a0101,0x105a010b3d1f915a,0x15a1010501f6d012,0xd8e2f17a14c3d1f9,0x14f150c0f10190f6,0x614f0a5150a69455,0x9e2f0c0f5a57a545,0x150a51d95b90f515,0x1691b04f312d3f0a,0x9c0d9e3f14169569,0x69ce2fa70f16951d,0x714f695c0dce3f1b,0xf51a14f914f814f5,0x6914d3f1b1691b14,0x6956971d517ac14f,0x901d14f7ad04f6c5,0x7a4b697a5d3f6c56,0x14f69de2f7a1e14f,0x4ff14f3457a06937,0x50d17a696d3f4b02,0x569171dee2f124f1,0x24f7a1694114f151,0x24ffe2f81d151512,0xc914f814f15424f3,0x11c11c11c51483f1,0x515f14f1c56f3f5a,0xd524f8d3f7d3f5a1,0xc7a724f624f1c1b1,0x157a5151c7a824f1,0x45614f0a5694571d,0x150f2f290f5a57a5,0xd0a150a51d9a14f5,0xd1f915a1924f31a3,0x83f1f2f17a162dc3,0x151024f62d5df3f5,0xa24f1016917a9d3f,0x97a69b24f1f917a5,0x7a2c5d24f7ac24f6,0x2cc14f692f2f7a69,0x924f624f17a69069,0xab683f017aad3f2c,0x4f2b020100f3f2b0,0x4f2ba83ff43f0e2,0x3f2fd4d0a12b0100,0x34f1018f24f010ab,0x53fd43f10c40f0,73448424449599551,0x2b01011901901019,0x10a10101783f00a1,0x4fb83f2b10134f10,0x4f2f1010a0101020,0x90104783f181d30f,0xf0205010151f9011,0xba1901906cba234,0x434f0334f4b0404b,0xa10504b025f2f01,0x1507d2b10534f101,0xf10a10507d100a50,0x5c01041ba634f6f2,0x50d734f0f90105a0,0xf900a01834f05a02,0xb0501010934f1010,0x50102ba34f050102,72342045827417072,0x4a0f102b105117d,0xbad34f0c34fb34f1,0x57f2f4a0f01900a,74059880144109729,0xf0334f4b010ab1ab,0x4b028f2f07a01e34,0x906cbaf34f0207a0,72340208069187841,0x4f0a0ab1a83f01,0xb9f2fd4d1010104f,0x44f101ba044f010a,0x190101900a244f1,0x34f5a344f050d019,0xb1d5a0df0f00a08,66049]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 50 [0x25897042d1725897,0x7017257989701dc7,0x30172573017252ad,0x9830172537d7f1d,0x17a3d56301dc725,0x17257301770d2573,0x983b4d0172579a30,0x250979830a917257,0xcd73047d17563017,0x71d0172573017255,0x2d2573017251dd73,0x573ca01725730171,0x9172569830aad172,0x573017250969830a,0xfa0a917573fa0172,0x17592e73fa017563,0xd830172533d730a9,0x725f9730a9172504,0x580a917250973a91,0xa9172574930a9172,0x997493a917257490,0x7301729964930172,0x178c25830172511d,0xf9730178c2574930,0x3017250984901725,0xd257493172509749,0x1a2e25f97301721,0xd25730110d25f973,0x830110d256301710,0x509f9730172509f9,0x983172509f970172,12909453904]
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 815 [0x1010a10204fb83f1,0x101041ba444faf2f,0xba544f0690ba1010,0xa10102bf2f0ba02c,0xf504f14a17910514,0x353f029b07910b24,72340599354707713,0x205050158744f05,0x101910105051453f,0xd085179010101010,0xc24f704f18844f86,0xf79944f0181544f0,0xa79553f9a4c0fcf2,0xf2c9a50b05a44f19,0xf2fb44f019a790b3,0x3f9c3a3f0886d02d,0x44f01c44fa04f0bd,0x3f039e44f020801d,0x5050505cd3f2b4a,0x44f1b5d019139015,0x7944f0197101010f,0x4f05d44f03b44f10,0x7254f167d154f05,0x4f21d96d03c5d01,0x4f0c04f51579010b,0x4f19579501818123,0x196c19579ba19135,0xf195199b1979d04f,0x454f19ed3f90d6a3,0x919791195e04f191,0x369003f791911917,0x554f0b1379953f69,0xf4b7946910b0e3f3,0x79303793334f01e3,0xdc9a3fa53f73103f,0xe3f3754f654f2e3f,0x793434f0f04f3dc0,0x1397913917971303,0xd5d0303073101015,0x954f43390854fd93,0x9030303103930303,0xd030b54f430a54fd,0x913910303a6d03e5,0x3f1391391391513,0x177d5815c54f1395,0x1391693f603f61d5,0x34f534f1014f51da,0x95391e54ff44f396,0xd5064ff54f1854f3,0x13915161d1398177,0x5141015181515139,0x4f5c83f703f1f901,0x1191954f8c0f5111,0x301310c54f1803f0,0x32d1585151010810,76373113126717309,0xf5d15264f050127d,0x4f464f10064f364f,0x664f050505020556,0x3ffaaa3f263f029b,0x4f0fa764f314f03e,0x3f323f0fb7987d36,0xba3f79e83fe53f43,0xf0414f214f4e3ffa,0x187d0164f79fa734,0xe4d764f010101010,0x5a15a55a1363f020,0x4d1964f010105e3f,0x101022d1010c03fe,0x901f83f0463ff53f,0x3f5a15a5a64f5a01,0x101190191834f00c,0x50101080b64f964f,0x87d010d64f1597d0,0x5d3d2b93d42d039b,0x2080510501964f0,0x101051f91010552d,0x9101010101041d10,0x3f10101b64f010f,72613196392862717,0x1934f0c3db3d1191,0x1051da1e03f41d10,0xb3d1191193f763f0,79096194601520189,0x64f5074ff64fb64f,72340234644294162,0x174f1010137d0101,0x190274f074f564f,0x102050664f5006d1,0x751d9171d91d9175,65905]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 51 [0x76a25730176a5097,0xd509730176a56301,0x178a25098301720,0x72509830178a2573,0x73b901264a73017c,82835500953918026,0x79630126aa4a7ec3,0x730264a69630264a,82835501111912010,0x97301264af97493,0x9015d94a7301264a,0x984932901254a832,0x1254a832901254a0,0xd301254a73291a0,0x2a732901254a2a80,82711082224919882,0x4d7bc301254a7bc3,0xc25d94a8301254ae,0x4930125d94a8301a,0x54a730125d94a098,82553572647211026,0x3c73090d1254a739,0x4d01254a7301254a,0x4a7301296d54a73f,0x301254a74901252b,0x7301dc254a098f1d,0x254a7989a301254a,82553572730014353,0x1dd7371d01254a73,0xca01254a7301254a,0x54a730aad1254a73,0x90a91254a73fa012,0x94a6493012994a74,0x3012511d4a730129]
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 686 [0x74f57374f5157d0d,0x51d95113fd0d97d4,0x34f513793f530d51,0x517171515054f31b,0x213fd0d101717171,0x7815171574f51da1,0x34f1514f517893f1,0xa54f75154f7c34fa,0x45d0d752e0f597d1,0xf72e0f7507674f5,0xf2bea3f730d5732e,0xd1274f57d34f57e3,0x674f31d5374f15f4,0x64f5774f31d50a51,0xb63f515313ff4d1d,0xb58e3f0a102b1030,0x74f31d413ff4d512,0x3f863f15131d5186,0x874f51393f31dc6,0xa10974f0a02b31d,0xf31d10a614f59b3f,0xd64f1b54f31d5254,0x774f0b30474fd905,0x63f03513f0305043,0x4cc920303030303d,0xc9e3de3d5bc94cc9,0x90095bc95bc95b,0xae3d5be2daae2d09,0x74fe3d5b090315ba,0x21909015baa5baab,0xc0900905b805b019,0xb74f03035b0ec09e,0x4f5b85b10d305b03,0xa7d85b10d810d8c7,0xf74f5b85b20db7d2,0x30385b20d820d828,0xa7d35b3390930939,0x84f05b2192c7d090,0x4f23c7d05b080191,0x19219235b080da28,0x3097305b3709d7d2,0x818181d7d3b7d709,0x9910180101484f01,0x171717071051051,0x1391391584f99131,0x5b0f3d05b019910,72507364763176984,0x20210805784f2101,0x1884f0bc101584f0,72355823777612304,0x17010121051f913,0x984f070101017171,0x1017107101010101,0x518010291d101717,0x913913917130d151,0x1010171717101313,94664658430259536,0x301010f3d05b2023,0xc74f20213010191,0x7d0131902803b84f,0x3b84f0302197301a,0x5195230b7d203070,0xb155b1519f3d195b,0x1307f74f5b373195,0x95139161d131395b,0x84f50c84fc7d1513,0xc84f0f3d202e84fd,0x484f05bfb79fb209,0x10101090095b984f,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 49 [0xcdf974901254af97,0x7301256cd6301256,0xa09f9730121d254a,0x83016a254a701254,0x540984933ad01254,0x8e301254733ad012,0x1254730125478e76,0x492dd01254788e30,0x498e72dd01254097,0x73a8e01254730125,0x54d2d7490125b2e4,95933285414811905,0xd2d73b8e01254739,82693051700085076,0xd8e73012994d2d73,0x301254e8e7301254,0x4f8e73016a54d2d7,0x730125409e730125,0x25429e730125419e,0x54730139e2547301,0x32901254849e3012,0x7b7d301254d98b7d,0xd01254730125459e,0x7b7d0125409749b7,0x79e254730125469e,0xd48389e012547301,0xbad4d983290125ba,0x490125bad4730125,0x1264833a01c92648,0x3a012645a83b93a0,0x126483012647cd73,0x3a01264aa8ec33a0,3547681481843]
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 571 [0x12102010501515c1,0x284fee0f214f91f9,0x151f915011904010,0x15151e84f5101010,0x175175171d0dd7d,0x715a02999101f84f,83599343712563568,0x29052f92109b059,0x1ca09b059202902,0x7171717151515a01,0x2091d13015010101,0x913917130d151515,0x3913912961d15293,0x8bf84f079010151,0x7101029051f910fb,0x517129d0d1517151,0x6b30308304030817,0x529311a13011a102,0x319a18929020290,0x29029029ca020131,0x9029029094f02903,0x9029194f02902932,0x5920101059102902,0xa303030325a3010,0x90b90a3131329b93,0x9b9c1d0a3b9c1d02,0x50691021b303b902,0x2902999290295020,0x60bc06360290990,0x430590525a602906,0x4f3a14141f1d4fc1,0x4f140143a41fc129,0xcdb3a4013a412339,0x4f13a13a16464c64,0x14594fdb0e7d3a49,0xae7d1e7d3ae7d214,0x41da132360624c23,0x1613a32123a413a1,0x23a4d1f3a1694f3a,0x394f794f14e90901,0x43ae2de9092093a0,0x41161f894f494f3a,0x13a161f3a161f412,0xcb242da262b0d092,0x3a2cb124994fb0d0,0x3da0920920923a42,0x32323213a3421324,0xd694f2294f6370d2,0xa94f70d032894f70,0xf7d4f7d43a323a23,0xd212c94fb94f43a4,17424512008]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 57 [0x64d983293a012648,0x83012645c733a012,0x2642b83933a01264,0x733a026479733a01,0xa91264833a026469,0x84933a01264833a0,0x26409833a01264f9,0x7353d01264733a01,0xa012548301264c4d,0x4830125499e733b3,0x4b54099cc33a0125,0x3d0124b54833a012,0x6d733a0124a6d735,0x3a01254833a0254b,0x762d3a01254762d3,0x1545c73a0125477d,0x293a017b25493290,0xa83293a012546993,0x45ce0d733a012542,0x9bc33a0125483015,0x969933a017b254d9,0x301254733a01254d,0x798301254b9e7a9e,0x7b2545c83012545c,0xc83012545c698301,0x545c098493012545,0x3d1d3a0125483012,0x54c4d7301254c9e7,0x3a0e01254701272d,0x1254833a012a1d47,0x3d9e01254733a4c0,0x4d0a753d012540a7,0x3012e9e54701254c,0x4098f1d33a012548,0x3a01254833a1dc25,0x933aa912547989a3,0x979833a012540979,82550887203022144,0x371d3a012548353d,206465989095]
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 901 [0xf1214141414e0d14,0x28d43a1418d18f94,0xf14da1234014e0d1,0x3214a13a414122a4,0x4d40138d4141414,0x3404d5948394f404,0x404d404de904d404,0x4f994fcc1cc594f1,0xf15a4f4a4f18d4a9,0xda2101d127a4f6a4,0x28a4f12143a21424,90938009361635860,0x3a43a31313141314,0xeb10deb10deb9a4f,0xd121244a4feb013a,0xda4feb68d58d248,0xc3a4ea4f3a43aeb4,0x8d43a0c20d0c20d0,0x323235a4f0c038d2,0x3109131491da1092,0xd23132348d133a34,0xa24211d211d26280,0x6a4f80d0cbfa4f23,0x132133a242cb1241,0x12da141311d0b4f2,0xa37c212121233a24,0x9da1323a3434109d,0x8d091302d3637c0,0x68d58d317a4f7c03,0x4f2a09e91b4f3131,0xda4f34302b4f31e9,0x2e90b4f32da35938,0x1411b4f019203da0,82086489971028900,0x41414213a13a3234,0x4f24c94f24124241,0x4f2421214b4f213b,0xb4f12908d129235b,0xfd91e94f21f94133,0x91414141414346b4,0x2142121414129212,0x8141415421414129,0x3188d478d18d1291,0x7b432cb131478d04,0x88d028d431214142,0x1212129121423034,0x3a2421214141f912,0x4a3cb1629212121,0x38d4a43141412314,0xb130109b0592826b,0xc412941021b21011,0x401014101bc9b4fc,0xb4f1414a4fcc412c,0x630419404cc404a,0xc78d4ccbc4bc46c4,0x31f4134cc41bb4fc,0xcc4041cb4fcc4ccc,0xf4c31f44b4030304,0xcc488d5a4fcc4c31,0x1461013101031014,0xb4f16a4f2912915a,0x1bc14cc4cceb4fd,0x131bccc4cc129bc4,0x7a4f2910a1310103,0x515414141bcab4f1,0xf104f94015141541,0x8d498d421cb298a4,0x4141420921243a49,0x41816b41412ab241,0x146b1414146b2141,0xa421210501f9126b,0x1232921213131213,0x4f242129c29c1313,0xb4f21249b4f9c09a,0x213242423242413f,0xb4f329324312148d,0x3243458d1ca2414f,0x2331f3ca321d1232,0xb1231ab4f21d168d,0x90d3131da4f2132c,0xf90d01cb3a546565,0x9153a15cb1414bb4,1297]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 48 [0x1254733aca012548,0x933a012994830ae0,0x1d54933a01299474,0xd0125474933a012e,0x74901254c4d74953,82550238421752909,0x473011ae25473b0e,0x2e30125473019c26,0x547983012542ae7c,0x17b9c25483019c2,0x25483019c2546983,0x19c254098493019c,0x12548ab301264730,0xb01272d547ab3290,0x540a739ab012547a,0x7ab012542b7ab012,0x17b2547301254d2e,0x97ab01254697ab0,0x7ab012646ab01254,0x25402d7ab0124b54,0xd7ab29012547ab01,0x23ae547ab01254e0,0x7c2eab012547ab01,0x54d2e7ab012544ae,0x7ab01254797ab012,0x54d0e7ab015ae254,0x73014ad2547ab012,0x24b5da4830126da4,0x830125da402d8301,0xa4e0d83290125da4,0x390125da4730125d,4930027687]
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 669 [0xea4f3a3dc13a93dc,0x33a33acb4fdc0134,0xfb2fb62fa33a13a1,0xc4f1db4ffa012fa2,0xfb1c4f2109212120,0x13afafbfafbfa209,0x2123a1209eb4ffa0,0x141510c4f41fa209,0x295121c4f0b4f160,0xb1b4f151515025a1,0x91451310152b4f11,0x4e0d4e910f90101f,0xf1403c4f2c4f4e0d,0x4f5c4f40d140d4c4,0x43484845944946c,0x9c4f18c4f7c4f434,0x80846b41021bac4f,0x4f99414141026b10,0x4f41012c19940dbc,0xc4cc4f141031417c,0x41946440d9949946,0x199dc4f14990340d,0xd440d13440d4994,0x431f4044b41ec4f4,0xd30304a98c4f40d,0xfc4f9c4f1015a144,0x1510131301460d4f,0x991991440d440d10,0x19940d4994991994,0x9913130ac4f1310a,0xa8d01920199cc4f1,0xb8d049059081d4f0,0x105105101010311d,0x21b01c8d045c4f94,0x480f05c46b41b10,0x101026b15d4f4d4f,0x201010f90101010,0xf24b016d4f0cb019,0x50a10190101501d4,0xca101010d31fb8d0,0xf0480f011de95190,0x4f0a8d8d4f0497d4,0xbd4fad4fa8d0499d,0x4f045c4f94b8d11d,0x1042010101cd4f8d,0x910dd4f119109d4f,0x22df940140105c1f,0x46b41021b01c8d04,0x5d4fed4f0480f05c,0x4021010101026b1,0xb019020a8d0ad4f2,0x1b0bd4f2016d4f0c,0x91514513015fd4f1,0x9372d0fd4f09e93e,0x1e4f40e4f2a49325,0x372d3e4f342e4f36,0x243f94349d8d4e4f,0x40e4f2a2436e4fd9,0x214348e4f2417e4f,0x242a21414122a143,0x1991040899199f91,0x4993121e4f1ab199,0xf91ae4f991319e4f,0x414141414141417b,0x318c2e4f141511b1,0x4f094e70f14156b1,0x41454541e8d4be]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 53 [0xa469730125da4798,0x7490125da470125d,0xa4e0e7014ad25da4,82712169295123037,0x24b5da470126da46,0xa470125da402d701,0x25da4e0d7290125d,0xd6470125da479701,0x1c9264ea8301207,0x4ea83b901264ea83,0x1264eaaa8ec30126,0x4ea83024b64ea730,0x301264ea83290126,0x797301264ea2b839,0x264ea69730264ea,0xa09849301264ea83,0x189d2547301264e,0x4ea833b01254ea83,0x4b54ea099cc30125,0x29017b254ea93012,0xa832901254ea6993,0x6ae2547301254ea2,0x73d1d01254ea8301,0x2547ae730125f0e4,0xa83012a1d4ea7301,0x2548ae734c01254e,0x989a301254ea8301,0xe1254731254ea097,0x371d01254ea8309a,0x254ea830125499d7,0x93012994ea83ca01,0x126483012994ea74,0xc3012645a86c3b90,0x4b64730126401e76,0x6c3290126486c302,7434607676824]
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 1042 [0x4f2324142a2c1d32,0x830102ca32c38cde,0x8c32312313e4f2a2,0x2a34b34b38c31313,0x5a55aa99e4f44e4f,0xee4f711fd8d21515,0x2ca142146132fe4f,0x4f154511b38c238c,0xe70f14156b138c0f,0x546b1e8d41f4f094,0x13138c32f4f41451,0x3f4f2a34b34b38c3,0x902de98c3a94f4f4,0x4f72d40f4f0902de,0x4095f4f449d8d33f,0xf4f4496f4f09e70f,0x4f72d498f4f472d7,0x4f8cd71f454f949f,0x4f47f4f8c13243af,0x48c13141414141bf,0xf4f4992f4f151f91,0x418c8f4fcf4f1314,0x2c141414141451f9,0x2c31418c2adf4f8c,0xa8c72d412aca331f,0x4ce9131419f4f8cc,0xf0649ef4fea44ce9,0xae94005f63c4fff4,0x5f4261fea36209e,0xa261fea261f46261,0x402c4f1ef4fea16e,0x91010484043c4f1,0x5fea14141fc15f4f,0xdbea412314ea4120,0xd4f62eac9604c4f6,0xa9614c64cdb6f4f7,0x26146eaa94145d1f,0xd0962092cb05c4f6,0xea42ea624cb262b0,0xf626ea3421323236,0x5f26370d32306c4,0x305f4ea46ea23262,0x4f0e4f48d4f24248,0x505f405f4eaf7d7f,0x894840105f1f8d21,0x4f1e4f19d4f019a1,0x4705f12141da148f,0x31284212309d4ea1,0x2101d905f1242e4f,0xa3464301414ea214,0xc1d613060434096e,0xf49eaeba05fea4ea,0xe4febad4f24907c4,0x1ea10deb10d9f4f3,0xc05f0cea19d49124,0xcea0c4d05fea4ea,0xc31d4f20c2308c4f,0xd0c20d0c4e4f090,0x9c4f6262609d4ea2,0xa26280d3d8d62cb0,0xea242626cbe05f2e,0xf6096ea343410926,0x7c3b8d6b90630ac4,0x419d6313f8d61363,0xea4305fead1d4d1d,0x2a91f05f21434241,0xbf4f7e4f29cd4f01,0x424243234405fa91,0xf24015f24248e4f3,0xf215f21115f24505,0xd329301f05f23315,0x49907b0190115ff8,0x3121415f0232cb13,0xab1209d349e4f09a,0x121ae4f212121292,0x454640414545412,0x1295c8d6341641f9,0x905f141b14015414,0xb46b128404148412,0x4094ea499214214a,0x98d4be4f0944d4f2,0x9915d4f0124164ea,0xf901012414129e8d,0x209cbc4f029c1010,0x9cc1d29c2de4f39c,0x13ac2124a05f29c2,0xcc4f21d323432424,0x9ea56c119d221d32,0x3a90dc4f65656c51,0x1416ea56590d5196,0x4b3ea31302a35a94,0x9415f4c05fea34b3,0x932a90ec4fa9dc3a,0x5fa93a93dc6d4f3a,0x620fc4f6fa3a93d0,0x26261262fa09ee4f,0x8bea00d4ffaeafa6,0xafbfafe4f09fafb0,0xa0206ea1261eafbf,0x9060361f0361f06,0x9009036a06a090,0x6a06a515f05906a2,0x3515f0202303009,0x4815f715f615f02,0x31036a06a1906a04,73018580357521472,111176196]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 48 [0x264797301264e2e7,0x476c302646976c30,0x126406d7305ad126,0x5486c33b01254830,0xb5406d8305ad124b,0x6c30124a6d730124,0x125476c30254b6d7,0xc3012a1d4762d6c0,0x25476c34c0125486,0x125406d7983aae01,0x25476c3012994730,0x30121e2547311e01,82550440183342663,0x47301254cae73bae,0x125431e7303e0126,0x13e730141e254730,0x30129bd647301264,0x64eb8301c9264eb8,82840185271455762,0x64eb83024b64eb73,82840219362168850,0xeb69730264eb7973,0x830151e254730264,0xae254733b01254eb,0x730124eba6d7301d,0x254eb730254ebb6d,0x9301254eae762d01,0xfae732901254eb69,0x3012540be7301254,0xeb7301254ebd9699,82558721163698644,846340793070412]
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 584 [0x9e90303590800983,0x3915f04902030300,0x5f309309e9303020,0x4959383490a15f71,0xe909030b15f09493,0x15f36a815f309309,0xf03a90290615f249,0xfa9715f012923c15,0x432903292010d15,0x292029009029815f,0x9009024fe0f29020,0x2c50519901290240,0x2030915f20830303,0x51310a15f1090090,0xe9515130b15f1291,0x2424248459242484,0x1412414181212121,0xbe15f206acb2e914,0x312124123259282c,0xf15f1f91212e15f1,0x15f2e91212314012,0xb2492e923592820f,0x9202e92e924921c,0xf02a209209592e92,0xa0824202422a6025,0xa426a26a06afc026,0x626592c926202406,0x626a262db2092092,0x923622a2606a02a2,0x592aa6a236a62460,0x8125f26a626a2626,0xf4242225f4242424,0xa42146a894840025,91937099498299686,0x329d426a0325f6a,0x6062646264262636,0x5f266a466a61a484,0xb2eb2eb202425952,0x32c1d26a2eb2eb2e,0x20c30c232323232,0x424125f24842629d,0x24225f2292422942,0x42a28294229fe0f4,0x2291292294029129,0x92f9242291294229,0x3106922922922922,0x2921418229d34232,0x3229229229229242,0x4242409634236910,0x2422912412424242,9280066089]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 47 [0x994eb730125461e7,0x473012642be73012,0x12644be730123be6,0x5be7301281e64730,0x90123dd648301264,0x4830123dd64d9832,0x1c92473016bec926,0x47301c924aa73b90,0x301c964732901c96,0x26483017be264739,0x1d012647351d01c9,0x27d83012648be735,0x126427d7301c9264,0x26473019be264730,0x30126473d7d6d301,0xc92648301264abe7,0x301c926409830a91,0xcbe83bbeb9012648,0x901245a73b901264,0xd98329b90126483b,0xb90126483b901264,0x3b90126457d8351d,82833014457128919,0x3b9012642b8393b9,0x126483b90a912648,0x493b912647493b90,0x64f973b901264f98,0x3b9012640983b912,0x26473b9d0d012648,0xd3b90126483d0d01,0x6ad88cd30126478c,999297636]
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 1104 [0xf22c22c22c321202,0x920920920229525,0x8425b239d2fa2fa2,0xe92424e924242594,0x92820625f2492e92,0x25f24921e91f2495,0xf26a171f2e924207,0x25f2e93e93e92171,0xa25f3593838925f8,0x1f23236b25f03249,0x192049c25f0092f9,0xd46a4010900a1f0,0x25f421426a48910e,0xa46a030894896a0b,0x1a46a26a4211a26,0xa066a4106a401303,99308995109001798,0xf018401479217902,0x1762f0f1fc901d25,0xc9596a016a16a159,0xc959035ff25fe25f,0xc90491c949101490,0x135f0159c959c959,0xc49d435f335f235f,0x2862f1f1f49d059e,0x59635f0205f294f,0x189835f0590ec59d,0x5f8986a01fc1fc18,92614490236084194,0x898898049189491,0x35f021b35fa35f01,0x35fc35f059080590,0x908010da030e904d,0xf049590804905904,0xe62f1049f35fe35,0xc98901a1890aa101,0x45f010c90104910,0x6a0141314131c989,0x89c98979dc969d89,0xf3545f445f89d010,0x4031845f745f0645,0xa1f0108908059030,0x10aa891891c90101,0xaa1a011a010f62f,0x1c94963494490101,0x1aa1a360491aaa49,0xa49aa59d1a491a60,0x9da3e93061aaa1aa,0x49945f0590805900,0x59019205d020303,0x5908b45f24999d08,0x2172f0249c45f080,0x3590ec09d45f219,0x90272f130300903,0x10f45f13b010e45f,0xf03130055f12a3b0,0xd090090101039d45,0x9255f009155f049,0x5f009372f0091070,0x35fa35f0b9835f13,0x7399d0689d07b9c,0x3a6a3a6adb4cdb01,0xa46a4a9d3a494fdb,0x9d3aa9d2355fdb06,0xb00920923aa9d3aa,0xdb62eac960455f6d,0x6d1fa96a4c6db64c,0xf496ea46eaa946a4,0x159e3d03d1659555,0x61271f59616a616a,0x59491ca0f16ca0f1,0x614d4959271f5949,0xdb24141c9e1d755f,0xf89189e25f189db2,0x55f6c96c9a55f955,0x89089c989c989c9b,0x1a2db606b9dc55f0,0xa141c9601ac96496,0xc961c91ac96c9a96,0x1891db2db26a16a1,0x79d6c9a55fe55f89,0x55f089c989c989c9,0xf0265f6165f065ff,0x496c92db6465f365,0xf1616a1c9601ac96,0xac979d616c9a9f25,0xc91a314141361c91,0x1c91a3603101a79d,0x1ac91ab55fc91a60,0x901035f02482f026,0x6565f0c90590c90c,0xf865f765f26665f0,0x90606590c909965,0x90c906010090090,0x60a65f2aa961f82f,0x612a3ba93bc9a901,0x5914d6020b65f60,0x90e31f0e31f6c65f,0xd65f60b65f6590c,0xe31f14d020360596,0x5f259059e65f0590,0x20096590c904cf6,0x90601960371f6049,0x92371f0490200905,0xc960175f659075f0,0x9135f092f09b90b9,0x9565f689d02ab96b,0x192f275f636b92ab,0x5f2a755fa9235f09,0xa9080f60f55f6037,0x751f63b2a3bc963b,0x9475f60e65f60596,0x3755f3b335f292f0,0x80f30575f36c55f0,0xb751f33b751f3b30,0xc65f6020d65f303,0xf6096590c9019606,0x8019a0d20360475,0x960590c90209059,0xe71f01960a906020,1734303840]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 47 [0x6441d83012646ad7,0x30126441d73b9012,0x45a830126a1e45a8,0x152d264730152d26,0x45a830126400e730,0xd30126479cd30126,0x45a8301264dbe79c,0x12c2d6473012c2d6,0x45a830124aa5a730,0x3012645a83290126,0x5a83012645a2b839,0x312645a749301264,0xa098312645af9749,0xc30124aa73012645,0x4d98ec329012648e,82840223230394662,0x6409749ec0126473,0x73010e12647ec012,0xe6d26473012643cd,0xe473b1e012647301,0x901264aa830126fb,0xaa7301264aad9832,0x1264aa0974901264,0xc30264633b026460,0x4b64730a924b647c,0x73024b64f9749302,0x90126483024b6409,0x290126440d8330d2,0x8b8351d290126483,82833594817450596,3474651928947]
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 1062 [0x192030590590802,0xf075f09275f2e71f,0x392f090b9c960775,0xf02ab9e1d6b9435f,0x75f609b92ab96065,0x90593830875f096,0xb9d03e1db949d15d,0x13a413a12493b936,0x6013a13a613a1092,0x3a7d1f3a1975f3a1,0x189aa49555f8912,0x91b75f891891a75f,0xa89089aa89106aa5,0x96a018941314131a,0x49aa49c75f555f8,0x9aa3103d75f0aa89,0x75f09e75f0189aa8,0x3b25d0949593830f,0x19606234933b313,0x4d059085f6203649,0xd2060496590aa062,0x5904905908019a0,0x204959080da2e923,0xa06a75f060949019,0xb9792f0949609b92,0x9aa601285f6e1d2a,0x9496b9612ab9490b,0xb9830385f2a892f0,0x5f36485f03b93b90,0xa0d024d63493b958,0xfb75f62975fe1d60,0x85f65934d059dc75,0x65934d0285f0900,0x102f2590e1d6685f,0x26694f20b74f992f,0x934d06785f034d59,0x985f0885f65934d5,0x9aa491aa891a85f6,0x5f891891485f0108,0xaa0106089aa89178,0xb85f10491585f010,0x1c85f059010a92f,0x9009009010aa059,0x360aa010101590aa,0x496019606260101,0x59885f14d620096,0x96590aa0861f624d,0x90490861f014d264,0x59059059985f200,0x1d65909049049259,0xe75f6090b9aa601e,0xa2f0949609b92a0,0x6b9612ab9a85f61,0x3009059019208059,0x19060401b0d3b0d,0xf01d85f089808919,0x300901009f85fe85,0x6009609601962b0d,0x1a801a6060601009,0x900900959080096,0x590195920090190,0x90592a259009049,0x6d85f02ab92a5a2f,0xa2f094909b999d2a,0x2a490095f2a3b2a6,0x949093b4909493b8,0x2f090b982a0195f0,0xb92a6e85f02ab97a,0x90ec59028a2f0209,0xf02395f0ec295f04,0x590802a1f0a0d685,0x95908020da2e9230,0x804104904905904,0x3103495fb9d0189,0x85f635f070d370d3,0xec0ec6695f595f7,0x370d36036795f089,0xa08041360ec59d60,0x490261a060606061,0x1f059985f885f020,0xf092592ab935903a,0x9835fca2f0949395,0x9b936795f03a85fb,0x5f405fb94f511f85,0x59225f615f995f89,0x95fc95fb95fa95f8,0x1a5fc9df95fe95fd,0xfc94f2823a5f2a5f,0xf5a5f04a5f859505,0x5fc9d8a5f7a5f6a5,0x412412393baa5f9a,0x5fca5fba5f393b21,0xd9d0782d304a5fa9,0x95ffa5f0592082d3,0xf27d9d08c9d5a5fb,0x39081b5f0f7d0b5,0x9243432e9dc95f02,0x982d3074b5f3b5fb,0x4a1ff8d08d37b93,0x6a5fd95f7b924a1f,0xd14e9d082d37a5f,0x105b5f10b141414e,0x1418d7b5f6b5f189,0xa19b5f4848948b5f,0xcb5fbb5f1ab5f314,0x3141414eb5f0db5f,0x5f10b141e0d14104,0xc5f1c5f40c5f14fb,0xf18969d1893c5f12,0x5f089c989c989b55,0x7c5f06c5f5c5f14c,0xaa89498c5faa141,0x5f92daa19c5f495f,0xf89935f189fb5f5b,0xfaa595f8969d1955,0x5f089aa89ac5fac5,0x5f4dc5f92dcc5fbc,0xaa89aa69d8992dec,0x2d8930d5f03fc5f0,0x705ff94f92daa09,0x695fa55f89aa325f,0xd5f01d5f89aa89aa,0xa18616a683d5f492,0x9d8496ac5f161616,2903941855]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 48 [0xfc26473290264797,0x4832902646973290,0x90126483290a9126,0x832901264f984932,82833025155621897,0x4831a0126473291a,82831712021184806,0x7329012642a800d3,0x1264b1d83012642a,0x98301264b1d73290,0xd64d983012680d4d,0x301264d647301264,0x40dd730216d64d97,0xbc301264d9830126,0x264e4d7bc3012647,0x47301ac264d98301,0x264d9797301ac26,0x64d9830264d96973,82838926578495506,0x642b7301264a2d73,0x7393026479739301,0x61d2647393026469,0x73930a9126483930,0x1264098493901264,0x4839012640973930,0xd12647393090d126,0x7393012643c83090,0x120ce6473012643c,0x64730223e642b730,83718346292645906,0x2b697302642b7973,197220]
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 1050 [0x1eb12187d5f89889,0xd10498896a01eb12,0xd5fbd5f3ad2ad01a,0xb5f1218988944d1c,0xf9d8896a00c5f128,0xfd5f010ed5f89f9d,0x8892e5f11e5f0e5f,0x985e5f4e5f3e5f89,0x9b5f09d28d131f88,0x131f0c1c5f131f0c,0x4ada2da2d88929d0,0xe5f39e5f8e5f5ad0,0x13de5fce5fbe5f0a,0x91d5f1010ee5f139,0x393b101ad1018913,0xd301031017104ad,0xfe5f089040180d38,0x8908190196ad0806,0x8082f5f1f5f07010,0x89080e0d3f5f1310,90354674426774417,0xf7ad75f5fb9d4f5f,0x17c37c37170897f5,0x5f2d5f89d017a35f,0xf3ad2ad767795fd8,0xf5f01015ad7b9fd5,0x41393af5f9f5f038,0xb35f12c5fab5f341,0xc5f495fbf5f3c139,0xd5f39639639bc5f4,0xe5f0e5f3989cf5fb,0x5f1f5f09e5f8e5f1,0x2a093931df5f018f,0x8ae5f3593cd5f39,0xd1ef5f089012f5f3,0xf5f017180891906a,0x9019ff5f0592031d,0xe0d10006f4070805,0xb5f2039018080890,0x190ad0ad013c5fb,0x106f019f5fbe5f19,0x308080590da2e94,0x6f1af5fce5f0192,0x13910890187ad102,0xf72e5f10cc5f1017,0x93709106f0131de5,0x149344d72a097305,0x406f41410b306f13,0x1414614606f506f1,0x71f306f6706f4140,0x1461a3d5fc960494,0xa6c96c961ac91c94,0xc946471f4806f361,0xc949606471f2a4f6,0x93603601ac90491a,0x6f4961ac91a3d5fc,0x6f604984981a240,0xa06f1a81a60181a9,0x9349593390949849,0x506f49349392a093,0x1a06010364901962,0x2061a080606b06f0,0x905908019c06f059,0x59080da2e9230804,0x763606f490192049,0x41749636906f0670,0x7361a06767616161,0x6f3493059372a09,0xb49e06f1a81a749d,0x6f604984911a249e,0xd498491a60181ad0,0xf1a8116f016f1a8a,0xf0c60c706f368216,0x1a36036a2d81af71,0xd81a606f71f38d68,0x604960196280d6a2,0x606316f01a060107,0x1a0676141061a080,0x749636b9067627c6,0xec59028ad676761,0x5f02da2f0965f249,0x303280416f2ecc8,0xd0235d0516f25908,0x8816f08716f0499a,0x6fa16faad0245d02,0x6f2801927b2f02b1,0x9055d1e16fd16fc1,0x2107170133b0101,0x72807049019265d,0xd07030275d033903,0x16f709d90603b9aa,0xd84d7239026fd90f,0x65f1c35f72303185,0xad737416f99d0105,0xcb2f1490491c16f9,0x701039d16f010190,0x492412392d901071,0x9390490126f49102,0x63949a16f3949594,0x1719024960496349,0x7e16f010db2f139,0x5fd9226f12414121,0x23170759326f7096,73858533205963287,0x9009701b16f716f7,0x901909009590800,0x3100903009030308,0x9040305908019040,0x80495908010da03e,0x203059426f049019,0x8bad0144d0490eb0,0x30090303009030]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 46 [0x42b09749012642b7,0x47979a3026460126,0x493026479730a926,0x4097973026479f97,0x46973ca026463026,0x493026469730a926,0x40969730264f9697,0x48344d0126473026,0xa0126473fa0a9126,0xf9730a926404d73f,0xa912640973a91264,0x26474930a9126480,0x493a912647490a91,0x641c7493012cbd47,0xc649301241c73012,0x30126411d7301241,0x64f97493026474d7,0x4930126409849012,0x6cbf974931264097,0xdf9730126cb63012,81678752207152710,0x64f9730121d26473,82824697350203090,0x9f970126409f973,0x8301295d64731264,0x6a26473016a26409,0x257307c264097301,0x1c7d25730a91c7d,0x301c7d25f97493]
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 806 [0x373730190104902,0xbad72a0973493709,0xf20c74fdf2f522f2,0x6f7d5f059a05f9a4,0x826fdadcad0808e0,0xb393ba50fcad926f,0x5d1cad3b3a50f493,0xb248d492eb12a7db,0x9301ad490a26f493,0xad01904930490b94,0x49b26f05920550fd,0x10dc26f2f50f0b90,0x60f049020190490,0xb32926f826fb97b9,0xe26fd26f0b92eb3e,0x7dc5db4d249044d3,0x41f19d668d58d30b,0x3ad2ad0b92d41f0d,0x90493bad9ad08ad6,0x74f103f822f35904,0x5f759d05fea4f37f,0x816ff26f73216f3e,0x6f236ffadead3593,0x3b3060f33b060f33,0x64ad030436fd5d09,0xffadead00bd30393,0x30bd636f05920550,0xf2336f236f059080,0xf31bd0203020d736,0x90936f09b93b9f50,0xbdaad0965ad0e5d0,0xb2a493be45f403f1,0x55f096ee5f02a3,0x9059093b8093b2a,0x349392a503f1a36f,0xbd3033b10b36f139,0x31603f922f390912,0x65f1f45f39341341,0xd36fd90055f1010a,0x6fa26f3933949390,0x36f010436f3959e3,0x949833b2a02bd3f,0x34930490b36f803f,0xa32d094938320830,0xf190920492bd82d2,0x3b00bd33bd030046,0x2c7df5d1230146f6,0xb65fa36f49102121,0x493bdd9d346f4bd0,0x49446f3bd490f36f,0x3019203646f546f,0x90b2d019a0d2746f,0x590a0d02094bd05,0x24dc65f020209059,0xd019205905bd0a0d,0x946f346f846f2a0,0xfa46f224d081fa0d,0xa4f20184fb03fb22,0x5f0a0d0fa5fe05ff,0x36fb26fa0d316ffe,0x908040946f2046f6,0xbd0196ad01030805,0x59208dadfadead05,80268284208367344,0x3019249019208049,0x9030946f19092049,0xda202080094903b,0x90192049b46f054d,0x5f0580f0c46fe924,0xf5f054d0b5f049f6,0x9736fc26f54d0493,0x46f0c1d0e9d46f24,0x2490192011d049e,0xf009590590804902,0xda02e904f46f05a1,0x1930808059049010,0x80e46fb46f2056f0,0x9146f60490192049,0x101926b9030d46f0,0x4901bd3921f01920,0x6f4902d3646f156f,0x6f921f0109056ff4,0x61013d7d06d1225,0x2746f3049921fe9d,0x5f075f2a013f0903,0x2ab93b90b982a025,0x6f3709b92a64f5f0,0xd92a09113fd93035,0x26f3703b9d935f5f,0x413213fe22f7091d,0x5f107155f0313413,0x10175f1456fd9025,0x759556f037ad709,0xf0901936fe26f737,0xf03b9513f0907356,0x256f3b9f16f367f5,0x293029072939293b,0x407029208d1f0590,723489763291897]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 54 [0x12548301c7d25097,82556961631101872,0x4833b0a91254833b,0x1254f984933b0125,0x833b0125409833b0,0x1254833bb9d01254,0x5d3012547c5d33b0,0x4d733b0125454d8c,82558606590944581,0x5481ce301254733b,0xcc012547cc30a912,0x97cc30125409849,0xe1e12548cc01254,0x7cc30125443d8cc3,0xe01254730125443d,0x48490125433e732c,82550445247729957,0xa9124b54098314d,0x3ce7490a9124b548,0x30124b5cb7301254,0x409f983012c9d547,0x12c1d540980124b5,0x2d73012c1d54730,0x3017ad25730125cb,0x6d73017ad2509749,0x24a6d0974930124a,0x974930254b6d7301,0xd01254730254b6d0,0x62d3012540984962,0x1254762d01254097,82548921201484496,0xd7490125477d762d,0x15456d6329015456,0x83291a0163d54830,0x99473290163d542a,82547203184338493,0x5473018ad2540983,50432722]
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 739 [0x370a7b929070a7b9,0x4d1d4d1d29029029,0x213a4571f4895f3a,0xa94a940756f2b22b,0xa9d1da929856f041,0x95fa912b2a94995f,0xf20303101071039a,0x80590571f059b95,0x6f13705805a90701,0xc95f203910d1d95,0x9129171707b91421,0x3a901017d95fb912,0x34141393a56f0a90,0xa90a939e95fa932b,0x95f203a9b56f0a97,0x7080590571f059f,0xc9d20307b56f0a97,0xdc56f2705909b059,0xa901a5f203a90d1,74315095912936105,0x7b9141a56f02a5f2,0x3a5fb92b32b37a90,0x592d56f0a903a97,0x37304a5f20ca09b,0x595a5f20d901307,0x2039030280701059,0x7b93d9010306a5f,0xf3b4f37239e56fd9,0x1d977a5fb9210115,0x7d97d908a5f2d910,0x5f201d9702d90d90,0x924d94f56f2d909a,0x5f4b4f2721d9707b,0x2070d97aa5fb921,0xba5f2a1305920505,0x29139131066f30d9,0xf01039ca5f3b3291,0xd9129030066f3166,0x9d0129d91066f82d,0x23266f010166f1d,0xf0366f4f94020301,0x2052f9201956f0b5,0x66f466f010801b5f,0x1466f0d71f1266f5,0x321e9d01292666f3,0x3b5f2a3d930d9b9,0x934766f2666fd937,0x5fb9315f5b4f374d,0x420101303737074b,0xca05a0201f866f0,0x70a7671070a70107,72341959265026305,0x972a0709009ca04,0xca09d1f059201097,0x7b9107b912917070,0xf6bd201017b96101,0x602010270ca02a0,0x6101710701012926,0x1294229020101767,0xfa66f05050564229,0x6fb66f18181301c0,0x2918e66f1d66f8c6,0x6f161ca8e41f8291,99361944011618742,0x66f0fa01010c66f1,0xd05905bd010fb028,0xba66f6bd08b590b2,0x10ca09b059040108,0xd916761291ca0ca0,0x716ca0d967616129,0x7101061017461291,867795716726]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 71 [0xc25483290126ce47,0x9032e2547330d01f,0x330d29017b254932,0x48330d2901254699,0x2542a8330d1a0125,0xd29012548330d01,0x7d8c0d290125473c,0x25467d7329012546,0x301fc25440d82901,0x99329017b25440d9,0x40d83290125440d6,0x5440d2a831a01254,0x8bc3290125483012,0x254d9832901ac254,0x301254d92a831a01,0x4d9832901fc54d98,0x154d9698329017b5,0x3291a0154d983290,0x25473290154d92a8,0x2912543c732990d1,0x542a7391a0125473,0x329f4d1254739012,0x2b2a73291296d547,0x1d32901254801254,0x983290125437d8f,0x1dc25483291dc254,0x832901a3d54731a0,82551995286688340,0x9a91254798329b4d,0x8329012540979932,0x5479932912540979,82550887185227794,0x830125479b1d831a,0x47ce891d32901254,0x1fc2540993290125,0x291a01fc25493290,0xb1d831a01fc25483,0x29012548301fc254,0x39ce290125488ce3,0x254831a0125453e8,0xce012547371d2901,0xd73290125487d83a,0x17b254830125487,0x29017b2542a8291a,82551339374428839,0x83bce012547329ca,0x12547329b2d01254,0x90a912546993b2d0,0x9329012540969932,0x46983291a0125469,82549783219798309,0x29012542a6981a]
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 980 [0xb5f0b10091891891,0x2bf66f0b30b12108,0x76f076f140b84041,0x910276f189189101,0x76f10b78dad1f049,0x76f994a040b19103,0x76f10576f10b1404,0xdbd1f09b5f4431f6,0x76f876f776f4a088,0x1091ab5f29129109,0x76f1040b40b1760f,0x9922b1776f2b3132,0x910b40b129a76f2b,72375360336898329,0x91876f476f191191,0x76fcb5f101b76f9,0x9131976f49940403,0xdb5f1b76f9919909,0x2931c76f4993176f,0x101019910101b76f,0xa76f1010129a76f0,0x414104141410eb5f,0xd76f0b10c5f41410,0x6f1994304140b12b,0xb410f76f2b40be7,0xf1c5f431f43086f1,0xb10131301286f186,0xb40b2c5f1299912,0xb40b129129186f2b,0xf3c5f10291191010,0x10189016d286ff76,0x171710801386f010,0x1486f99131717017,0x39161613386f6039,0x486f010101290801,0x1f9da910101026d1,0x1068a9816a9586f6,0x68a98686f1a9129,0x886f1a9129a97bd6,0x1319bd8bd8a2da98,0x2961618bd6a98616,0xbd0ad10161a98a91,0x7171010139169bd7,0x1029513913910101,72479875494498688,0x1010101891010101,0x17191010801b86f0,0x9010101901031010,0x3b86f0193901011,0x9c39c30188918891,0x1c86f0ac7d5f0401,0x9010103903908080,0x399901939060609,0x40801011ad010391,0xca2ad08199c86f71,0x107d86f070703130,0x86f70ca3ad0121d0,0x9bd5f3c39193910e,0x3c033919030e86f3,0x308107303cd5f030,0x76ff66f20144d030,0x86f010ed5f89401d,0xf7070101089586f5,72347899625672582,0x9906099070701099,0x103fd5f080719010,0xf86f1980e5f0196f,0x4101290103c10899,0x96f019391e5f0141,79216530412288304,0x1012e5f010101019,0x9010103010101010,0x1010119010193913,0x414190d390d31910,0x8911986061911989,0x91195296f0899919,0x1419811989199b18,0x6f376f9919081989,0xcb686f686f1989e7,0x1989cb19cb081989,0x1296f3c6393c9939,0x10390393c993c199,0x7bd7bd0f76f476f2,0x1417019201901019,0xa973e5f89dc3dc34,0xf139089089a91a97,0x913596f496f03396,0x76f3414139731318,0x86f394e5f89086f5,0x30313903989886f8,0x73893395e5f89339,0xbd310390304ad310,0x98e5f3107035ad0a,0x96f396f3c13c9909,0xc186f776f3393c17,0xa308bd8bd399e5f3,0xae5f3c33933c33c2,0x3901496f0101039,0xbdbe5f0286f876f2,39897]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := decS stop_W 65 [0xb1d699012542a697,0x1254cce732901254,0xa849329a91254830,83761358621975874,0x8329012994749329,0x11d84932901e1d54,0x15411d7493290154,0x9329012540993290,0x5494932912540984,82551647394439186,0x491a01254749291a,0x42a74929012542a8,0x9d1d012549490125,0x493d1d0125484932,82550450667281591,0x329125409f983dce,0xa547329016a54098,81299266700742678,0x329017c254099329,0x409900d301254098,0x12540983294c0125,0x291a0125409834c0,0x2a832901254092a9,0x54092a8290125409,0xe901254092a73012,0x25493291a01254f1,0x2542a9329d1d1a01,0xa012542a83291a01,0x4700d31a01254831,0x1224d4700d1a0125,0x7329093d25473290,0x224d4700d012542a,0xd3015411d700d301,0xe700d3093d254700,0x2543c700d30254ec,0x90125d4d2a800d31,0x2a83290125d4d732,0x2542a93290125bcd,0x254b1d2a83294c01,0xa701254b1d2a7301,0x5bcd2a730125d4d2,0x734c012542a83012,0x2534d730a912534d,0x3012534df9749301,0x125473012534d097,0xd30125409849cad0,0x547cad01254097ca,1231282194]
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 783 [0x390ce5f2596f0280,0x103de5f390abd310,0x90101010101051f9,83608584738926345,0xa2010f0d01020181,0x6f0601039d01fa2f,0xfc96fbbd01a96f99,0x900901cbde96fd96,0xa12189484f323f18,0x8b08939d01fa121f,0xa6fbbd0108908b0,0xf3a6f02a6f091a6f,0xf996f060160914a6,74315996733598929,0x181010601a96f018,0x3106bbd1010106ad,0x9906099010991030,0x109910610a6f0990,0x1a6fc96f1f5f1030,0x1510991013c31016,0xf2f5fbd0f5423f10,0x1010515102a6fd96,0x10150533c03c0303,0x101013a6f0151010,0x4a6f2080105c210,0x5107061e96f0f0d,0xf1560cd0fcbd0501,0x39139105119103f5,0x109910896f991391,0x96a6f79971099010,0x99d86f135f5f1719,0x31abd799187ad131,0x7679971707101991,0x9406a6f7a6f99101,0x80710230317f5f09,72392640304253185,0xc2d9910171081f0d,0x171010799710701,0x993c991f0dc2d991,0x6fe86f8f5f199131,0x291f0d1991991319,0xf199012919901301,0x19109f5fc2d107a6,0x201021070320a21,73652365230547201,0x9010f0d19910c2d1,0xf0d12584f523f121,0xf3c301901910af5f,0x9939630993039cf5,0xba6f99010612910,0x90199060990139,0xf09913ca6f01760f,0x190ea6fdf5f1da6,0xb6f0b6ffa6f13c19,0xf01ea6f091891891,0x6fca6f18918912b6,0xb6f0180293b6f0fa,0xb2d05909b013b6f2,0x1f059201282b6f01,0xb2d1593b6f01806a,0x90290108121dd1f0,0xf0290290290ba6f2,0x291929029501f006,0x4b6f19910290ba6f,72342991008698384,72340172852326185,0xf101011b6f5b6f29,0xf020296b6f052106,0xb6f0210ab0f929a6,0x10ab6b6f2aa6f027,0x1391f0dc2dc2d020,0xf8b6f05a01017139,0x76d1f9107010531,0x9b6f70100a010101,0x10170170a710ab6f,72402673210495008,72475094672676785]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := decS stop_W 63 [0xde0d73012994e0d7,0x125cbe0d73015411,0xd83012543c09830,0x54e0d73016a5409e,0x1216d580d483016a,0x48bc3012580d4830,0xd4d99301ac2580d,0xd4d96993017b258,0x1ac216d548301258,0x98e5d301254d9830,0xac2548301254fced,0x3012a4d4d98bc301,0xd473012a4d4d97bc,0xbc012547bc3012a4,0x4098bc012542b739,0x254d90de9bc30125,0x1ac254d9699301ac,0x47983901ac254730,0x1254d93c7301ac25,0x4d983f4d1254d973,0xd01254d989a30125,0x831254d9097983b4,0x1254730ccd1254d9,0x71d01254d9830ccd,0x5d7301254f5dd983,0xa01254d98301254f,0x8301254d9096993c,0x94d98493018ad254,83761729767670057,0x984931254d90983,0x54d909930125443e,0x3930197d563017c2,0x25f974930197d257,0xed1d01254830197d,0x3d1d012542de831d,0x66d73d1d01254f98,0x3015466d63930154,0xc8393090d172d548,0xd99473930172d543,0x3012543de7301272,0xd2547301272d5cb7,0x493901542b73019a,0x437d7f1d39012547,0x4de3012547390125,82550439967743463,16611]
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 770 [0x10890fb208b6ffa0,0xdbd1f91010108b0,0x17b1d910d9101401,0x91071d99b6f171d9,0x12901717ab6f101d,0xf0b012914041410b,0x61612bcb6f0b1406,0xf361016101291914,0xb40beb6fdb6f1506,0xb129303101612940,0x3610b40b606f1312,0xc6f101400bfb6f1,0x29706f3a9141410b,0xa197906f01414101,0xccb6f210731c6f0c,0xac1c6f0ac0ac02a,0xc0aca06f04010808,0x60bc06bc1939080a,0x170f0090bc06060,0x8b062db6f6160106,0xb6f8b06106010096,0x9608b1a898b11a2e,79525818232934816,0x9b2061a08b08b1a6,0x1046d120908b08b0,0xb0092010bc010180,0x36030319310ca609,0x517a23f160303910,0x2c6f030198303151,0x71013107d06f0303,0x6f0ac0ac039c3010,0x6f040108080ac2c,0x96bc080ac0ac0ace,0x9763960bc0360193,75612083769640705,0x190196cbfb6f68ad,0xb619619161aa9141,0xa191a9b191acb19c,0x41190196390d3191,0xc6f306196161aa91,0x7a91413037a93a90,0x1a3a90016fa97390,0x3dc37116f1a37307,0x216fa914170307a9,0x603010303913907,0xd1f3c6f060161291,0xb6062fa21601060e,0x6061060103c6f608,0x898b11a21fa1fa12,0xf433f11a09608b1a,0x8b08b1a6011a984,73750156557747738,0x609b00906010bc1,0x30303640606010ca,0x829585202085060,0x40505050301f4c6f,0xf5452950290505f9,0x5c6f401091094c71,0x8d65464154cd0f41,0x306c6f564645291c,0x8c6f7c6f20215010,0x202085ac6f9c6f05,0x9021d97c6f022958,0xfb4c6f0908c6fd92,0x50100908bcbd0090,0x16c6f04dbd4f9401,0x3f132050505f9040,73275789845008437,0x20102105909b059,34637521]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := decS stop_W 53 [0x4097983f2d012547,82546692707647781,0x3c83090d17b25483,0x173e5473017b254,0x98393ca012548393,0x2546983901254096,82546688412127441,0x48390161d2540983,0x543c83090d161d25,82548096537551314,0x411d739301299473,0x3901254098393015,0x5474939125409749,82546695677218066,0x94749312543c7493,0x1e1d54749390129,0x4939015411d74939,0x43c7493990d12547,0x930125cb74939125,0xcf973930121d5473,0x9300c12548312543,0x254098300c125473,0xc125409839017c,0x254700c125409739,0xd390d125473900c1,0x54739301224d4700,82593008040580050,0xe8312543ce4d7393,0x2576d73012543c12,0x493012576d730a91,0x6d0973012576df97,0xa912a1d47301257,0x4f97493012a1d473,0x12a1d40973012a1d,0xe837de4c01254830,0x91254834c012548d,0x4934c01254834c0a]
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 540 [0x30390516f2753f02,0xbc6f0131307bc6f0,0x719ad096d1cc6f27,0x2010716f20727119,0x6039019619610190,0xf02180cb01902072,0x1d90a930816f2a53,0x307d903010373903,0x2a90aad2a6d03390,0x90a16f20a9393a90,0xf02d90702710d90d,0xc53f139d90d9b16,0x19d16f01d901c16f,0x1071011901911910,0x71d9011910e16f20,0x3f0257517d53f151,0x80ec6f28bebd02e5,0xebd042dfbd150212,0x2105170ca101701,0x3102ca0ca020252d,0x17b101701ec6f20,0xb02263f020205101,0x7020d6f06bdebd28,0x121210563f121202,0x21b021021b0663f,0x1050963f10210108,0xf395a63f3952105,0x30d9fbd5139339e9,0xf16f2d63f01d6f2,0xe63f10d91a90d903,0xf515e90f51d931d9,0xf63f533ffbd511d6,0x31d915d9026fe90f,0x73f1d92d6f1cc6f,0x123d6f1015139139,0xb210273f1210173f,0x9131023d6f101021,0x253929d9326f0121,0x6f20529529390290,0xf2f9250290f31f4d,0x250a5290202905d6,0x57202070a70a5070,0x6f090392a0939229,0x6d6f0fd1f059206d,0x2009098d7d6f209,0x7b90970907098d6f,0xb4ab4ab298d6f09,0x6f041292414010b1,0x9e8d99412940149d,0x39292410b10b4ab2,0xf20164d010710391,0xd010cd0804e0fbd6,2567018852]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := decS stop_W 51 [0x254f984934c12547,0x834c1254f9734c01,0x1254700d34c01254,0xa912540a849383e,0xd0a730129940a749,82695413915800593,0x90a830121d540a73,0x9de252b70125409f,0x2b730ade12547301,0x1254d9d7f1d01254,0xb7012542b0979830,0xad2542b730129942,0xb749019ad2547019,0x25cb2b7490129942,0x98301254bde7301,0x254cde73093e1254,0x7f1d301254098301,0x125409830170e254,0x83012547bd730dde,0x4ede7301a3d25409,0x9a30a91254830125,0x254098499a012547,0x79a012540979a301,0xd012547380e01254,0x73fa0125479849b4,0x540979930125cb79,0x16a2547983016a2,0x40ee7301254fde73,0x73011ee254730125,0x2542ee73017b25cb,0x73ca01254acd8301,0xa012548301254acd,0x98493ca12547493c,0x1254f973ca01254f,970]
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 512 [0xabdd6f25864d020,0x2020390101020391,0xfd6f0cd04e0fed6f,0x2927020991710108,0xd64d10fbd16d6f01,0x2091e6f010e6f027,0xf0590180f0fb4d6f,0xe6f02e83f028bbd6,0xf2e6f26b2020cd0,0x26b1dd6f7d6f058,0x6f0129f0d026b041,0x37d021511e6f518d,72340172838076673,0x6f426f0108030401,0xd01303713e6f033e,0x90090090092aba,0x105c010101290109,0xe6f08b025014e6f0,0x2f92101010109014,72340172854855685,0x9201020101010101,0x10744f12ca609b0b,0x99b6b93191019632,0x210305909b0cb361,0x44f10712102844f0,72340172838105353,0xd2030803b930cad2,0x280b901059059da,0x323030826f203b03,0x6f6e6f0305e6f3b9,0x84fd44fd52f23b7e,0xfb92103acfb4f30b,0xb91010acc86f0926,0x592010e44f1b9103,0x1039190390105050,0x2013901a26f0f44f,0x707054d0c26f2040,0xf054f07035e6fd90,0x30197101d86fd26,72341141051233521,0x11911a1191a10101,0x1901902019189189,0x93d90a92a3010301,0x1a1711a1303f26fa,0xe1f02aead20131,0xfad203013030359,0xf203ba9038e6f253,0x336f2a030130236]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := decS stop_W 52 [0xd1254733ee012547,0x3fa01254698493aa,0xb697490a91254698,0x25409f969830125c,0x4d83016a25469801,0x12540973fa012540,0x83fa0119d2548fa0,82550548101861972,0x830a91254ee749fa,0x299474930a912994,0x49301254ba830a91,0x9129947301254ba7,0x90a912e1d548490a,0x48490a9125486d84,0x474d8490a91ecd25,82555350033273125,0x12994701254ba649,0x64931254ba7493a9,0xe3012994731254ba,0x3e74930125ee47a3,82450002656532811,0x473012e1d9947493,0x99486d700d301299,0x7301299411d73012,0x99409849012994f9,0x9312994097493012,0x94f9730129940974,0x49301dcd25730129,0x4d4700d301e1d547,0x3093d25474930122,0xd47493012552e749,0x411d86d74930120c,0x30125411d0983015,0x25cb74930121cd47,0x49125409f9749301,5016825701703]
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 630 [0x3030201391891891,0x54f0339339030310,0xa902030a9436f038,0xe6f0300bd2010a93,0x736f2018e6f0239,0x329e6f301a90303,0x30307371031bd03,0xabdd9936f03a54f,0xb36f0c54f1339131,0x2bd77d1515130301,0x1039101e36f0e54f,0x101ae6f0f54f1d90,0x4f10390105101390,0x10ce6fbe6ff36f06,0x515139139de6f15,0x4f092090ee6f6012,0xe6f2a8b0ae6f2a16,0x20ca0209850f0900,0x51d515ca051dee6f,0x51d264f5ca503010,0x15ca10896f10146f,0x6f5d2d530301e6f5,0x4f364f109ca0ca9e,0x6fe6f4bd021212c8,0xf6f0f6f0be6f8b01,0xf2f6f8b2a02a0a91,0x6f10f6f0129093f6,83685407867170782,0xf064d106f6f15f6f,0x14bd2017f6f011f6,0x6f0128f6f63bd060,0x446f203af6fa99f,0x901612913bf6f0a9,0x9012d84f464f1501,0x2f6f546f51d29212,0xf6f014f6f0103f6f,0xf6f0d2d8f6f0ca17,0x1cf6f51d1295d2db,0xaff6fd2def6fdf6f,0xd29129e84f564f1c,0xa1d2d1266f646f51,0xca50007f209020c,0x7f051d5051d007f2,0x51d664f503207f10,0xfb2009092d20746f,0xb2fa2020902909b0,0x39d2fa2fa2fb209f,0xb2d0590205bd0592,0x2307f0fa02afe6f0,0xd01e1f60c4f20fb0,0xf6f996f6bd01acb,0xc6f2b2d05902e1f2,0x180f0fb407f4a6fe,0xfa021f6f02bd6f0,0xfb2a96f0100901a,0x8b6028b0205908b,0x590098b009609b2,0x7d0902a0507f0902,0x28bebd2a6bbd0b98,0xf08b0208b0fb607f,0x905a0d6f03e1f307,0x59207707f020702,0x6a1f05920090109b,0x4e1f407f20b9010,0x5f6f09b059207029,0x1010120cd707f009,0x5920601010101310,0x607f20099f6f09b0,0x105052505ca0580f,4311810396]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := decS stop_W 25 [0x25cb7493016a2548,84017380223619613,0xdf9730126d25cb73,0x25cb09f973012536,0xcb0973012536d631,81577528324718885,0x6d73012a7d546d73,0x4d25f9730126d254,0x301a2e21d2573018,0x409830121d256ee7,0x1d25409730121d25,0x973017ee25f97012,0xd5409f9801254ba0,0x17c25409f9801220,0xa254831254baf970,0x16a229d5483017c6,0x973018ee2509730,806503117]
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := stepQ (nl := 1317) (nx := stop_x_7) (decH stop_P_8 338 [0x170101507f097d1,0x1f9807f151010701,0xf1dbd1f910101015,0x4d0b46f201010907,0xf807f051dbd11905,0x52a07f5010121907,0x41fc46f0212f910,0x50ab07f211904010,0xf0b07f0a10190101,0x30ca51010141fd46,72429202132897813,75725501766947073,0xa190ca0e46f20101,0x41d1f9d07fc07f1c,0xf10101010105c010,0xc07f101010510807,0x90a10101010101f9,0x7f10101f0d010109,0x56f1510190f07fe0,0x51010101041d1f90,0xd2d017f515d11f51,0x36217f165ca117f5,0x56fd11f174f5317f,0x1017f50ca13566f1,0x29050e07f1f07f05,0x17f301417f0274f1,0x90256f2031930321,0xf03010205a07f25a,0xa6f03d9356f03474,0xf7574f1030303076,0x21f5101d91d91556,0xa21f070a05070a7a,0x972a0709029570a7,1098844528]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 1259 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[1,0,3,6,15,2,5,8,4,12,22,9,10,14,51,13],[44,28,20,16,24,29,11,23,27,67,55,30,40,52,62,26],[56,32,68,61,31,7,129,58,73,48,18,41,47,38,92,89],[76,90,96,85,91,117,37,36,105,95,195,102,130,63,104,114],[139,81,184,134,25,176,116,97,155,106,171,1472,188,1728,136,126],[127,159,17,46,133,186,187,156,189,71,615,646,165,805,166,806],[815,816,817,844,878,323,220,1226,1257,1291,1292,1302,1303,1304,1346,1361],[193,1396,1397,151,1456,1457,1464,1474,103,1514,1551,1568,1590,1591,205,110],[194,140,80,627,630,631,634,702,731,737,848,853,203,161,185,147],[84,1161,286,144,250,1200,302,273,131,1237,1241,148,1246,1249,239,162],[1419,1482,1483,1488,1490,1493,1525]]
def stop_d_9_0 : List (List Nat) := decS stop_W 37 [0x9017254830172647,0x25483017254d9832,0x7393017547393017,0x172542b83017540a,0x541973017a254730,0x2546301825473012,0x4896301254897018,0x98301dc725480125,0x17b7254830172547,0x2548301725469830,0x493017254830a917,0x2540983017254f98,0x1725730172663017,0x257301725d973290,0xa639301756393017,0x73017252b7301750,0x177a257301701d25,0x7825730172519730,0x7258970178256301,0xc725701725896301,846015537557533]
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := stepQ (nl := 1259) (nx := stop_x_8) (decH stop_P_9 1397 [0x9895935989598959,0xf1f389598959895,0x2f1f690a1f1f8969,0x35935f1f4f1f3f1f,0xf7f1f89309896f1f,0xfbf1faf1f9f1f8f1,0xff1fef1fdf1f3cf1,0x3aa0202f102f002f,0x7070190aa190aa0,0x90aa402f302f0303,0x2f702f602f502f01,0x19059902f020380,0x2f037b1902059019,0x3030707037b02a0,0xd02fc02fb02f0403,0x71035a03f02fe02f,0x3030301905a3a5a,0x5a0112f10012f203,0xa5a3a35a03bb8032,0xa5a3a5a3a5a3a5a3,0x3a23a6f1fbb3a5a3,0xf2212f502b53025a,0x73d3a32359230312,0xbfa3bfa3bfa3bfa3,0x233b412f23b73d33,0x3a05901901905925,0x2032020359021902,0x1903512f20203030,0xf1fb70f1946c196c,0x4302f0db20305947,0x2f4094db090db0db,0x94812fdb712f4261,0x9912f307c83d7c1,0x12f02a12f19090eb,0x197c192d12fc12fb,0x2f0eb8f1f83d197c,0x2feb0eb0ebb02f40,0xf122f0022ff12fe1,0x3dfb219219219222,0x502f1b232fb9f1f9,0x412f21b012f2c02f,0x422f24322f20961b,0x22f622f21b2522f6,0xb19fb19fb19822f7,0x12f1bfb2af1f93df,0xf1b2d02f602f1b24,0xc22fb22fa22f2922,0x12fa8cfa19d22f1b,0x22fe22f410910b09,0x9fa194032fd12f1f,0xe02f702f1bf1f8c1,0x39512f10b112f10b,0xb232f10b132f391,0xf2532f432f1332f2,0x32f0bfa8cfa19632,0x32fa32f932f832f7,0xbcf1f8cfa19c32fb,0x32fd32ff02f802f0,0x6950d19069050d0e,0x32f0190693069710,0x2f1c22f422f0369f,0x6906932042f030d3,0x91a69142f3695b1a,0x342f69869242f1a6,0xb1a5b1a5b035b692,0x3535df1f691a815,0x1d22f522fe12f1a4,0x442f103691a0e32f,0xea269592ea691269,0xa23542f202692ea2,0x12f712fea642f69e,0x742f69132f2ea2f,0x64a693696b4a6923,0x6980942f69842f4a,0x616b4a6b4a6b636b,0x2f4a3535ef1f694a,0xf14a1622f6022f81,0x9749020212696232,0xf1f0201905901905,0x90206ba0203a42ff,0x8332f20202b42f01,0x39179ec202020690,0xc979179c979c9791,0x2f002fecc979c979,0x212f501015d42fc4,0xfc94013910810810,0x432f1c91722f2122,0x9d12f1f42fe42fc9,0x816918169391391c,0x5901901905902020,0x908052f019019040,0xf071073909a0c906,0x10822f2039015102,0xa5922a592010532f,0xf2a22a232152f020,0x20a2c92696292252,0xfc22a22a22a2922a,0x20296202f0a2fc2,0xf2a42a6992a312f2,0x42f60632f22a2222,0x52f8969352f32024,0x52f652f552f690a4,0x52f952f3593852f7,0xfd52fc52f89b52fa,0x162f3062ff52fe52,0x562f462f362f262f,0x1d3aa3d01f30662f,0x62f962f0862f11d1,0xb62f1905901904ca,0xf03e62fd62f0c62f,0xd272f172f072ff62,0x11fb3d572f472fa3,0xc019019059011d38,0x3d972f872fc3d034,0xb3811f3c72fb72fd,0x2fe72f0d72f11d37,0x2f282f182f082ff7,0xb3bb582f482f0338,0x21dd72f862f35a3b,0x82f1882f782f021d,0x1031905911914c09,0x82f0c82fb82fa82f,0x2fbb3e82fd3da3dd,0x92f092f3a3f82f95,0x92f492f392f292f1,0x92f3a5a3a4c692f5,0x2fa92f992f892f37,0x2fe92fd92fc92fb9,0x2f2a2f1a2f0a2ff9,0x2f6a2f5a2f4a2f3a,0x8a2f373d373dbb7a,0x2fba2faa2f9a2f3b,0xffa2fea2f3da2fca,0xa10a16911b2f0b2,0x191590bb21d3691,0x3d2b2fc3d034c119,0x21d32103033b2fb,0x2f10305b2f14b2f2,0x193a52f697b2f26b,0xf9b2f8b2f69f82f3,0xb2f369193bb2fab2,0x30b52fb70fdb2f1c,0x2f962f0db6c304c0,0x8a2fdb092f0dbe7,0x69fb2fdb69019e3d,0xf2c2f1c2f0c2f019,0xe3d195c2f4c2f3c2,0x8c2f7c2f6c2fdb0,0x4c03083dac2f9c2f,0x9bc2f19e3d030590,0xdc2fcc2f19690eb6,0xd2f0d2ffc2fec2f0,0x2f0eb7c0c52f83d1,0xfeb192f0ebf72fa6,0xd2f2d2fe3d1909a2,0x6d2f5d2f4d2feb03,0xd52f93d8d2f7d2f0,0x2f1bad2f4c9d2f32,0xf082fb62f1bfb3aa,0xf392f292f882f782,0x3d194b2f2ba2faa2,0xc2f269cd2f1b692f,0xd2fdc2fed2fdd2f0,0x4df3d2d2f190e2ff,0x4e2f23e2f1b2e2f0,0xf7e2f26e2f5e2f1b,0xfbe2fae2f9e2f8e2,0xde2f1be52f93dce2,0xc62f1bfbba2fee2f,0xf1bfe2f04d19182f,0xf3f2f2f2f1f2f0f2,0xf1b5f2f3d2f194f2,0xfa4c13ca2f18c6f2,0x16910b691f3d1931,0xd2f8f2f7f2f3c2f,0xf52f8c19af2f9f2f,0x2f10b282fd62f1fa,0xca2f0b592f492f98,0x4df3d195b2f1da2f,0x2f10bbf2f3913910,0xf2f1ef2fdf2f0bcf,0xb8c203f103f003ff,0xd190bfa303fda2f0,0x603f503f0b403f04,0x2f8c903f803f703f,0x19382fe62f0bfa06,0x50d369b03f0ba03f,0x3c03f691969792f3,0x90a03f15f2f2e2f0,0x693e03fd03f6936,0x1a69013f369f03f1,0x13f213f693113f69,0xc2f892f35b3162f3,0x16f2f3e2f4d2f1a6,0x3f1413f3691ab03f,81]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 40 [0x17256973017b7257,0x1725730a91725730,0x97301725f974930,0xa7301264a6301725,0x125d94a732901254,0xb4a739301254a730,0x301dc254a7301252,0xb254a7301254a797,0xa7301254a6973017,0x301254a730a91254,0xa097301254af9749,0x33ad012547301254,82550439968108103,0xd730125b2e472dd3,0x254d2d83930154d2,0x9301254d2d830a91,0x98301254d2df984,0xaee2547301254d2d,0xe473bee012547301,0x7d301254730125ce,0x4b3d830125bad47b,0x254b3dd983290125,0x839301254b3d8301,0x4b3d8301254b3d2b,82554895739818277,0x301254b3df98493]
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := stepQ (nl := 1259) (nx := stop_x_8) (decH stop_P_9 1011 [0x9992f3613f693269,0xfea7c2f713f69196,0x692bf2f14e2f25d2,0x69212693913f813f,0xfb13fa13f694a693,0x2f36b3262f693c13,0x5e2f6d2f4a8c2fa9,0x3f3694acf2f16e2f,0x92362f31de13f1d1,0xf3123f023ff13f04,0xf49d92f02c3d0223,0x90c2f049cb2f0ea2,0xf07e2f2019323f01,0x9423f4969ef2fdf2,0x13f492413f490306,0x3f0a61d251d41d0d,0xd241d0923f823f72,0xb23fa23f462fec61,0xfa82f482ff62f179,0x36b2ffa2ff92fe92,0x2fc939c23f13a3d1,0xf19e2f8e2f7d2f9c,0x2f1e23fd23fc9ff2,0x913169391391c90d,0x1923f823f723f316,0x1d0a81d91d81d71d,0xd233f13171d51d19,0x9119333f3c2f03d3,0x69633f533f433f01,0xd131d41d06913131,0x19a0562f51dec71,0xe2f03900b2f0a2f1,0x391390003f1be2fa,0x833f733f71d141d0,0xb33fa33f320a933f,0x3f29b3d2d33fc33f,0x3ff33f2adc2f23e3,0x81d69143f2969204,0x2f0a31d61d2ec91d,0x82f582f072f29266,0xb2f2a2f1a2fc82fb,0x2f2a29db2f7b2f21,0x3f2ace2f28d2fac,0x2513f29f03f203f1,0x91d81d61d2e13f29,0x9359933f833f733f,0x3f343f243f8a9c35,0xf743f643f3543f44,0xb43fa43f943f843,0xa1da1d39c3aa3aa,0x4d02f43fe43fd43f,0xf7b37b2253f153f1,0x53f353f20a1d3e01,0x3e01f32653f24d04,0xb35a853f753f0a1d,0xc18a19c18a1035ab,0xa53f2953f103239,0x23c53f24d14db53f,0x3fd53f2328a29c23,0xd0f53f2323103e5,0x63f8a38a38a50d35,0x38a5b163f108a320,0xb35b352263f8a38a,0x5363f38a3643f8a5,0x563f8a38a232463f,0x63f8a38a6b23663f,0xf8a6b36b353863f7,0xc0f231d2128a3743,0x2023963f049843ff,0xf29a2363f6028a63,0xf943f179ec79a63,0xfd43f1c63fb63f9f,0x14d13f53f953f753,0x1318a39139d63f13,0xa12b1d1a63f2318a,0xf8a1073ff63fb1d9,0x24d173f1318a1ee0,0xb1d128a131318a13,0xfa43f19a51d9a079,0xb1d1239139101241,0x23373f26e0f273f2,0x6e0f20a27928a629,0xf2853fe43f29b43f,0x73f2463f6163fa53,0x473f03f01f3aa192,0x773f7673f027573f,0x873f43011f7b1920,0x91035a1943011f32,0x73f1030a10910a10,0xf04673f140a73f29,0x3f2320920a219b73,0xa3d73f23231034c7,0x73f1031033a23bb3,0x49031d0490f73f2e,0x3f049027249083f0,0xecc9120204924918,0x9d73f973f14473f1,0x179283f1c9673f1c,0x210e73f1601f383f,0x590190314483f131,0xf0201017151d0101,0x683f2921022a2583,0x29ca290a290a2a01,0x922aa73f2024573f,0x910229f73f229102,0x2783f7a413091931,0x7097a19610883f7a,0xb6096eb76983f7a3,0x4097a19a83f7a262,0x92c83f4093b83f,0xf1097a194090db06,0x7a310b10be83fd83,0xa193f6093f16f83f,0x3f209219293f7a47,0x93f1094493f7a339,0x793f20911b2693f5,0x7a7a97a0a9703a97,0x737a9aa593fd83f7,0xb97b94607a709716,0xe83f703b97671737,0x3a171717b97b693f,0x1217153a7a13a7a1,0xa71617167160927a,0x7ba67672ba7a627b,0xf2b12b156767ba0c,0xa1c97a1c9793f093,0x9161715e1f109517,0x1595195091417a10,10491097431]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 33 [0x2647301254b3d098,0x33a0124b54833a01,0xd54833a0125402d8,0x3a01254833a01263,0x833a01254e0d8329,0x2545c733a01254d9,0x833a01272d548301,0x2540a83933a01254,0x33a012542b833a01,0x5479833a01dc2548,0x3a017b254833a012,0x254833a012546983,0x33a01254833a0a91,0x9833a01254f9849,0x3d01254733a01254,0x2547301254c4d735,0x46ab30125473019c,0x630125da47ab0125,0x301264ea70125da4,0xa02d830124b54ea8,0x901254ea8301254e,0x301254eae0d832]
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := stepQ (nl := 1259) (nx := stop_x_8) (decH stop_P_9 1052 [0x9616176992a27a62,0x2193f69969969969,0x959891767179962a,0xe9893f8895989598,0x89a93f993fe9c1d8,0x3fd93fc93fe9b93f,0x30a3ff93f800d8e9,0xd3a3f2a3f81a3f89,0x6a3f595a3f4a3f00,0x3f899a3f8a3f7a3f,0xc8ac8ac198ba3faa,0xe90ca3f8e93fe98a,0x82ea3fda3f8e9198,0xb3f8fa3f50500de9,0x30e930e90e90810,0x6c19850e98080808,0xd8081b3f0c1d080,0x3f3b3f07b02b3f80,0xaa7080805b3f24b,0x76b3f03f93f07019,0xaa08b3f7b3f80e90,0x90199b3f02707030,0x808087c19030805,0x8047b7080ab3f83,0x3f0702bb3f06c0e9,0x70db3f8cb3f070a,0x38090190d0f197b7,0xeb3f820307b09830,0x97b197b1928fb3f0,0xf6b3f081a3f0d0f1,0x1c3f0c3f80808ab3,0x1984c3f3c3f02c3f,0x8108e9808fb828fb,0x2198205c3f82d1d,0x3a7c3f2028286c3f,0xb7022a3f01905a70,0xf03a8c3f75080e92,0xc1d085983b819fb3,0xb380ac3f89c3fe98,0x8fa8fa3b0bc3f83,0x8cc3f20252828581,0xe9080190592dc3f1,0xf0702ec3f0219020,0xe90e9702067023a3,0x3f0e9082fc3f07a0,0xae980e95b1a7050d,0x1a5b1a21d3fe95b7,0x1a10804a3fe91a5b,0x500de900d0580c3f,0x1a4d3f3d3f52d3f0,0xe92ea2ea1a815d3f,0xea1cb3f7b3f8e980,0x2ea206d3fe921c3f,0xe96b4a200d7d3f0,0x64ae908d3fe98e9,0x94a6b4a6b4a89d3f,0xa1db3f8b3f85a3fe,0x25652e96562c3f4,0xf0e9086a3f070404,0x979c92029a0672d3,0xa3f3a0fc979c979c,0x9102b05bd3fad3f7,0x508cd3f05023c3fc,0x585e92bc91052b08,0x5dd3f202020285e9,0x90190279c9ed3f10,0xa3f070c902e90805,0xa0f5922a25202b78,0x2a2c92e928282027,0xa0f2fc2a22a05902,0xf2a2906fa3f9a3f7,0x3d3f60d3f02024c3,0xf2020262a9904d3f,0x3faa3f1d0f219fd3,0xcc3f230e3f2060b,0x240592096325d3f6,0xa10a10919a19dd3f,0x3fb3f1e3f1310910,0xa1929a0913131091,0xf101441fba3f1199,0x3f1039139dc3f7c3,0x9aa19aa19fd3f2ed,0x48192e3f2d0faa1,0xa090383009808084,0xe3f83e3f0282030a,0xe3f6e3f5e3f80204,0xf79199e3f8e3f07,0xe3f14be3f1ae3f48,0xf13fe3fee3fde3fc,0x3f391390f3f133e3,0x9134d2f3f134d1f,0xf241791423109131,0x3f480f79192793f3,0x3f46f3f34d5f3f4f,0x3faf3f9f3f8f3f7f,0xf3fdf3f34dcf3fbf,0x192193f3f79ff3fe,0x2092323004f260d2,0x6204f104f60d4279,0x4f2504f404f4304f,0x44d2804f64704f60,0xfc19fc4a04f904f2,0xc04fb04f260dfc19,0x60d4a04f2d04f44d,0x4014f44df04fe04f,0x9314f44d214f114f,0xd32e3f8909414f8,0xf3fae3f895909897,0x8598959e04f104f4,0x614ff960d8f9514f,0x914f814f714ff96a,0xb14f86aa14f870d8,0xae14fd14f70dc14f,0x24f8f98024ff14f6,0x4f85f3f585838191,0xff9ac8ac19f04f20,0x82324f80224f8914,0x9030f930f9424f50,0x3f5009870d08080f,0xf98f9014f304f06f,0xf3fbe3f07c0a9030,0x4f0aa19114f404f7,0x20624f524f80f9a1,0x80590190aa724f0,0x504f08f3f1080808,134750543]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 32 [0x4ea8301272d54ea8,0x1254ea0a83930125,0x798301254ea2b830,0x7b254ea8301254ea,0xa8301254ea698301,0x54ea09849301254e,0x5486c30126473012,0x125402d86c30124b,0x6c301263d5486c30,0x4e0d86c329012548,0x301254d986c30125,0xa8396c30125486c,0x1254e2e76c301254,0x7986c301dc254830,82549788640285268,0x98496c30125486c3,0xad125476c301254f,0x54730125406d7305,0x3e012547301f2e2,0x64eb730125413e73,0x830124b54eb83012,3303455764525]
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := stepQ (nl := 1259) (nx := stop_x_8) (decH stop_P_9 905 [0x8219824f8218d1d8,0x98028fb19ce3f282,0x3028280924f8d98f,0x3a604f20de3f5050,0xf03aa24f03a3e3f0,0x4f838080f9502b14,0xf9860d085983b3b2,0x2810580d24f8c24f,0xa83b704f28ee3f58,0x2e24f0250828508f,0x20106080f9080190,0xa7a0202c14f0fe3f,0xa2f24ff98f980f91,0xf3f54f915e3f4f91,0xb1a5b314f804f1ad,0x70d058080d14ff95,0x16e3feaf9ea034f4,0x2ea2f9ea134f2ea2,0xf980f92ea2ea1f3f,0xd0234ff92d9524f8,0x94af9334f4af9270,0x94a80434ff98f90f,0xf54a56f917e3f4af,0xa6b4a904f64a62f3,0xbc624f8e14ff96b4,0x3f4105c9652f9656,0x4f24791452b518e,0x14fcc0f79c979c9a,0x202b05634f534ff,0x585f95408508d905,0x2f920279202485f9,0x7e0f2a42f9282820,0xf24299464299e3f4,0x24f7e0f22a22a3f3,0x2034f420206424f0,0x54d1895989598920,0x34f8909834f734f1,0x4fb34f164da34f19,0xe34f64dd34f893c3,0x44f89044f616f34f,0xf1a34f58ac198591,0x4f12131191317244,0x913121715444f34,0x8186c19817185831,0x44f164d544f154d1,0x131191312744f176,0xfb34f17aa707172,0x2716737a9397173d,0x1281980201971910,0x1718182131191317,0xd50f17187175707,0xf177b72719101972,0xa0737b917701fc34,0xb15a171212119123,0x7944f844f154d123,0xb2121212153b23b2,0x92321920920a2320,0xd34f121924a44f20,0x615726161201541f,0x1571712109119121,0x4d1e34f51211a216,0xa616124ab44f5416,0x1212121f34f516b7,0x2154dc44f1191279,0x21959a1791792121,0x92721579a1912121,0x6344f044f4d0f21,0x24240963243d44f2,0x2092323e44f28e0f,0x4f144f8e0f219219,0x5a192b44f6727644,0x905a195a195a19,0x41ff44f50a00900a,0x9038300982520826,0x3024154f054f0400,0xf79192502b580238,0x4f5372b75254f5d0,0x752b5252354f7305,0x7952525350953509,0x4f40940a42419245,0x199a795209434345,0x5741f554f50549a,0x654f89245405202b,0x98980d3f44f8909,0x598959554f254f89,0xd58754f559895989,0x6a54f954f854f510,0xd65c54fb54f880d,0xf835656e54fd54f8,0x58ac195858382f54,0x3825857064f8a54f,0x5857078578538098]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 37 [0x4eb8301263d54eb8,0x254ebe0d83290125,0xb8301254ebd98301,0x54eb0a839301254e,0x8301dc254eb83012,0x4eb698301254eb79,0x49301254eb830125,0xdd647301254ebf98,0x47301c9264730123,0x3012645a73b90126,0x1264aa7ec3012647,82831915252860464,0x2647301264d97329,0x963012642b739301,0x4730264696302647,0x49301264730a9126,0x1264097301264f97,0x12547301c7d25630,0x47301254dee733b0,82546103836410149,0xb54830a9124b5483,0x124b54f984930124,845682101491760]
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := stepQ (nl := 1259) (nx := stop_x_8) (decH stop_P_9 1357 [0xc78382164f838108,0xa110d858176c1986,0x64f880d8d9264f8c,0xa97071728464f573,0x4f72054f727a9737,0xf6d0faa7aa197056,0x67664f84b6757b54,0x8198283764f83757,0x781078587878582,0x74864f7271710817,0x757578710d271972,0xb707b9737b9d9076,0x964f8d97c54f10d7,0x3a573afa57525257,0xd523b5a87575752,0x28257b64f8a64f51,0xf52758583bfa5858,0x50d1970750952c64,0x9d64f5257565757,0x51a51a515658751a,0x80dd54f51a51a51a,0x656565657a580d57,0x54a64a565656590d,0x525964f664f1e54f,0xc95c99a579525252,0x257110de64f52c95,0x5219579525257581,0x9592575707575257,0x9380959895989598,0x74f074f8909f64f8,0x8461f09374f274f1,0x61f09ca5574f474f,0x9ca5ca09461f094,0x674f591352f0f1f3,0x3fec0f3891ec0f89,0x9309754f1514f89,0x74f974f3874f774f,0x74fc74fb74f1309a,0x84f084ff74fe74fd,0x93484f384f284f1,0xf09684f1584f093,0x43f74d552f2f1f32,0x4f993f74d09320f2,0x9884f74d89784f61,0x4f09854f734f74d8,0xf320f94d84d84d77,0xfd74fc84fb84fa84,0xd094ff84fe84fd84,0x4f0994d0994d0994,0x4f494f394f294f19,0x4f894f794f694f59,0x4fc94fb94fa94f99,0x89f94f596ae94fd9,0xfa0d84d09a4d896a,0xa0d084f6a1a4f0a4,0xf3a4f2a4f6a09b4d,0x97a4f6a4f5a4f4a4,0xfa4d652f3f1fa0d0,0x4da93f6a09a0d343,0x9954f834fa4d6aa,0xa4fa0db4d8a4f84d,0x4dba4faa4fa0d6a9,0x4fca4f6a09b4d09b,0xf4f1f5fa4fea4fda,0x14fc93f51443f752,0x4d09895591891597,0x2b4f1b4f1d4dc4dc,0x4d093b4f13284f13,0x1ca09d4d09d4d09d,0xf16b4f5b4fca4b4f,0x6097b4fca5a4fa94,0xc4d0959189689159,0x9e4d3484f8b4f131,0xe94f69b4f12a4f60,0x852f5f1f609ab4f1,0x9814fd93f51543f,0xf1e4dc4d8a4f874f,0xe4d09e4d6cb4fbb4,0x309eb4f6db4f1609,0xa34f914fe93fff0f,0xf0c4ffb4f309a54f,0x94c4f3c4f2c4f1c4,0x3ff4d3a9f4d474fa,0xff4d895c4fa14ff9,0xb54fb34ff4d896c4,0xa4fa84fa99c974f3,0xc4f8c4fd74f7c4f9,0xe1de1d3bb4f1b4f9,0xfdc4f309cc4fbc4f,0xf1d4f0d4ffc4fec4,0x4f05d4d4f3d4f2d4,0x96a15d8d4f7d4f6d,0xb925d896a89ad4f5,0xb9084f6acd4fbd4f,0x35d6a309dd4fe1d3,0xf2e4f45d0e4ffd4f,0xa3b925d574fb93e4,0x34f25d6a25d0a3f6,0xab84fb910d3c54fc,0xfe1d3cb4f2b4fb96,0xe4f6e4f6a5e4f4e4,0x2a3f5952f6f1f357,0x389559189159b14f,0x9aa4ff84f1bba74f,0x1d38e4f109284f10,0xce4fbe4fae4ff1df,0xfe4fee4f1de4f309,0xd05d2f4f1f4f0f4f,0x9159634f4f3f4f45,0xf5f4f10915918968,0x6096f4ff1d309484,0xf4f115d67f4f135d,0xc1c14f3a3f63ca38,0x4ff1d3ba4f094f11,0xf4f6bf4f16af4f9f,0xfdf1f3df4f09309c,0xc60f3643fc60f162,0xd54fe34fd14f4a3f,0xfae4f4e4fbc4f309,0xf005fff4fef4f9f4,0x3093205f09309105,0x743f070f262fef1f,0x34fe14f5a3f070f3,0x5e4fdc4f309e54ff,0x405f305faf4fbe4f,0x2fff1fca605f505f,0x9689659649843f36,0x84fca6a6a3f68965,0x9705fca096c1d495,0xcca6a194f2a4fca0,0x6905f805f491c4f0,0xde4f66aec4f4935d,0xf4f0c09a05f0c649,0x12d68b02d6a305fe,0x6af05fe05fd05f9b,0x462f002f512d602d,0xff14f7a3f51943f,0x591891595e80f1e8,0xf394f294f1cb1895,0x9db4f4b4fda4fca4,0x15f109a94f1015f0,0x1ab2c4f315f215f1,0xbf4fee4f6e4ffc4f,0xf4fab415f1305d13,0x5f3109515f405ff,0x32d22d1f05fe05fd,0x2d8b142d9b32d42d,0x1a15f89915f55912,0x15f109159b15f589,0x5dd15f131095a4fc,0xc02d6a09e15f8b34,0x562f102f5cb22d10,0xd156a8a3f51a43f,0xea4f6a594f494f1b,0xb16a0d4f18b3c4f1,0xd102d6a505f005f8,0x96125f025ff15f22,0xfca0965968968965,0xf325f3609e94f225,0x9525f9b2915d6425,0xa0c12d6cb42d32d0,0x629b43f662f202fc,0xf0f68f0f024f9a3f,0x94fca0a29684fca8,0xf9beb4f5b4ffa4f6,0xe4f7e4f1d4f294c4,0x105f9bcf4f60f4ff,0x5f42d32d12d6605f,0x919309125f025ff1,0x25f825f725f625f0,0x5f224fca3fea0f39,0xf19b25fea0f19a2,0xfb4f09064f244fea,0x25fe25fd25fc25f3,0x5f235f135f2035ff,0x924194535f435f33,0x97070302635f430,0x912324fea3f53543,0x35f30c4f09195211,0x5fa35f935f835f17,0x35fc35f4235f14b3,0x92324e35f230923d,0x625f49750f35f230,0xba50805805492490,0x92145f045f491c4f,0x1496735f490c25f4,0x552d6345f12952d6,0xf1092c4f5179725f,0x5f835f14d25f1571,0x9445f13235f13f3,0xac545f529345f131,0x5f5491314645f131,0xe25f13c4f519a82,0x45f99586865745f1,0x52d61292296945f8,0x2296925f292a9949,0x17a1f424ffa3f629,0x25f294c4f9957a1f,0x6292a35f935f294f,1952388397]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 35 [0x2d830a9125402d8,0x5402df9849301254,0x30125402d0983012,0x124a6d63017ad256,0x1254730254b6d630,0xd762d01254662d30,0x125477d630125477,0xd5483290163d5470,0x63d5409849301263,0x330d290125483012,0x4d983290125440d8,0x290154d973290125,0x42b8393290125483,0x901dc25483290125,0x5483290125479832,0x125453e832901fc2,0x8329017b25483290,0x9125483290125469,0x493290125483290a,0x5409832901254f98,0x291a012548329012,82551546152375411,0xd301254700d329,3474647761576]
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := stepQ (nl := 1259) (nx := stop_x_8) (decH stop_P_9 1106 [0xba0604902ba49ba0,0x391501029010ba49,0x951310913109391,0x109129101396e1f1,0x1961fa45f0091313,0x101395101500918b,0x6012999070992999,0x9992999299969929,0x9960102906992962,0x1f3201f10109929,0x9c45fb45f431932,0xf181f4181f1b3f43,0x45fd45f43264f544,0x1f4281f2b3f4309e,0x5f4309364f644f28,0xd543b3f535055ff4,0x2464f555d744f155,0xd14365d319521191,0x41791355f255f462,0xd4b3f4365d32255f,0xd3555f455f55d455,0x372d2355f62d4365,0x5f2372d323242792,0x2d4655f2372d2465,0x30372d345b3f237,0x55f755f4b21f3707,0x1c91a55f0955f438,0xb18101017915b45f,0xab165db55fd45f1c,0x5f655f62d14f45f1,0x91010701291414c5,0x92a0601e55fd55f2,0xd9010292296c45f2,0x45f29ca10a290a29,0x5f4055f299b29d9e,0x1010294292355f25,0x55f5c4f070190aa0,0xa98065f6b3f09cf,0x365f8265f303165f,0xf565f465f02402f0,0x7965f865f765f665,0xc4f0aa1907072030,0xf0c65fb65f8a65f6,0x75ff65f03e65fd65,0xf03030303a1d11d0,0x70730434275f175,0xd30375f4e1d801f7,0xf775f0675f492d82,0x75f875f030303862,0xc0d0b75f10a75f29,0xfc75f03032040da0,0x303d0d020da02d75,0x30a90e75f102030,0x185f0a93085ff75f,0x9385f3a90701285f,0x503585f485fa93a,0xbc4fa97101a0501a,0xf1685f03a93a9143,0xa85f985f885f785,0x65f0503a9070375d,0x3cc4fa971a65f050,0xc85fa930375f375f,0x85f103a93a93d85f,0x5f195f0095ff85fe,0x90a9395f295f0338,0x97a93a901495f03a,0x5f524f7b3f4ba903,0xa94beab65f4bea26,0xa90595fa982d82d3,0x3895f795fa9695f0,0x2995f4b14b1a93a9,0xa97a94bb95fa95f1,0x5f0a90c95fa93a90,0x3a93f95fe95fa9d9,0x365f624f8b3f431f,0x431f4ac65f431f4a,0xd92d3dc4fa9664f1,0x5f1a5f10a5f3a992,0x5a5f14a5f63a5f2a,0x3ec4f067a5f6a5f,0xf494b60ba685f0a9,0x9a5f0e0d8a5f00a5,0x39d43ff62faa5f06,0x107010c9050c9057,0x5fba5ffc4fa2d707,0xda5f3101014141ca,88376957571367696,0x31a9131a93913901,0xdb2dc2db2d9a5f01,0x5f23b5f2b5fc2de0,0xb5f206b5f5b5f14b,0x203131da10d2d37,0xab5f0a9030aa9b5f,0xb5f039010d4f0a2d,0xcb5f029e0d07012b,0x9a94b3eb5f29db5f,0xa2dc2db2da9fb5f2,0x1c5f2060da20d029,0x729e43f072f03e2d,0xd704b02a0602a06,0x902942904291d4fe,0x885f785f29185f02,0x94b299906099e85f,0xbb5fc2db2d01a5f2,0xf4c5f20d023c5f4b,0x72f067c5f6c5f5c5,0x5f067070749f43f1,0xff2d704bd65f0646,0x49675f0955f492d4,0x9049675f175f0490,0x5f49a94b985f4904,0xf0095ff85f49a98c,0xa5f49995f4b49495,0xf049039c5f03a5f2,0x85d3c5f4b3b5f2b5,0x5ddc5fcc5f02c95d,0x3d4ff2d272f295d8,0x2c0d2175f49f2d49,0x2a85f6285fa75f23,0xb5f24234a5f20963,0xa5f09cec5f4d4f04,0x303fc5f0a93901f,0xa5d1dc5fcc5f975f,0x250514da3d02c120,0xd5f05dda19021191,0x391b5dcc101da091,0x31091313d5f09391,0xc5d30d020d104d5f,0x7d5f6d5f70a5d2c1,0x91310312caa8d5f0,0x3139d5f0a913131a,0xf472f0f2d95d85d0,0x5f05565f05739153,0xa55f16d4f2c701e6,0x101775f275f775f0,0xa95f391390101390,0x5f4c5f5b5f105a5f,0x5f0a5d1095d85d5c,12410797]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 36 [0x254b1d83012542a7,0x6301254b1d732901,0xd30125473012534d,0xe0d7363e012547ca,0x91254e0d830154d9,0x849301254e0d830a,0x9e0d8301254e0df9,0x2580d4d983012540,0x7301216d54d98301,0x1254d983012540dd,0x4d7bc3012547bc30,0x1ac254d98301254e,0x54d98301ac254730,82545550246359058,0x4d98301254d97983,0x1254d96983017b25,0x9849301254d9830,0x197d256301254d9,0x4eee73d1d0125473,0x3930172d54730125,0x4f9849301272d548,0x93012548301272d5,0x393012540fe8fee3,0x542b7393012542b8,234241]
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := stepQ (nl := 1259) (nx := stop_x_8) (decH stop_P_9 1110 [0xd5f519119cd5f521,0x3141d0d1312c592d,0xed5f410913131091,0xf5daa5d12aa5f313,0xb3f51253f572f902,0xc58a1f18a1f724f9,0x75f275f12c17d4f2,0x5fb95f39139e75fb,0x5f6c5f6b5faa5f6a,0x75f0a9029db5f07c,0x195f8d4f0f2d0dac,0xad5f0207a5f294b6,0x6292dc29e0f2bd5f,0x5d9e0fb3d2f0d209,0x19319275d6020291,0x5f0e5ffd5f3531f3,0x21191250302e5f1e,0xa10910a109103190,0x5e5f4e5f3e5f1030,0x3230330d041da120,0x241f0d2320910a20,0x304343855f436e5f,0x43f41f370707e1f4,0x6ab5f04902fd5f0,0x9101029049049049,0x5f1a2d179510e5fc,0xf0d131da136e5f3e,0x1531f7e5f1810101,0xa5f129108e5f1314,0x1e5f01017c9e5f08,0x3d291010101019a,0x292e5f2a2922930d,0x29e0d29ca290a292,0x910107025e5f4e5f,72778997783324146,72783448077054223,0xfee5fde5f0802041,0xd4f0707070307fe5,0x5de5f41f5f80f5fa,0x702f5f414b9343b9,0xb943dd4fb9710370,0xa24143434f5f3f5f,0x24096492c0d20920,0x49841f35d90d0c3d,0x65f45c5ee5f42420,0x72f02d5dd5d4139f,0x710d9010739353f8,0x5f6f5ffd4f5c7d90,0x31031010141417f,0x2f5431b9131b914,0x4bb3f51453f972fa,0x1191259a1f19a1f5,0x98f5f0e4f5c1952,0xf5f9f5f14f65f15c,0x391391cc131da13a,0xbf5f414310913109,0x9241942bf5f31791,0x9434d0d410940a45,0xd150524dd3d05c40,0xfe5f414101941f45,0x45cd5d075f4170f6,0xfb72f0d5d2f5f429,0x907072907d907653,0x2903d92e4f170fd,0xb9d90290d9429429,0xf5f29d94b9cf5f29,0x23e4f170fc72f24d,0xf5f24075f29232dc,0xff5f64279209629e,0xf5f209f5f1030642,0xd72f0dc040da020e,0x203006f04030303,0x20af5f10302040cc,0x30303034106f030,0x6f206fb93b93b907,0x43b9340b9541a430,0xe4fb971030ff5f41,0xf6d9406f43b93434,0x3b9d50fead9ea0f5,0x390606f506fb982d,0xb93b96d916d91b94,0xd50fcb3fd9b90397,0x6fb982d3b9d91d9,0x6f806fb9d9b9307,0x6fb93b90b97b9409,0xabc4a1f5f6bc30a0,0xf16bc92d3b9c31f4,0x31fdb3fbc3b96df5,0x4fb9964f1c31fbcc,0xb06f1bc3b992d35e,0x1a2d401450154c94,0x5fc06f4d92414139,0x10739753f482f0e5,0xf6e4f17d90710d90,0x14141e06fd06fbf0,0x131b914031031010,0xf016f13d13d431b9,0x9b9d90b9d9070c55,0x9116f29b9d92903d,0xca40a4642a13d4b,0x6bf5f4994294e0d4,0x9070729853f582f0,0xa41f0d907e4fd90d,0x6f40290d9429429,0x1f13d4b06f29d94,0xf2319216f3301f33,0x5c3f23d1d416f316,0x9616f219516f924f,0xd1d32aa1f2aa1f21,0x6f79d2d716fd2d23,0x30940a4241902471,0x1f02032030247942,0xf251513216f243ba,0x6f1a16f23916f816,0x16f12179316f23b1,0x16f11c14d2d1d1dc,0x2f16f1e16f21212d,0x716f1219a416f21,0x2f101213a5a53a21,0x73a5a5752030211,0x301050505055a13a,0x1d123230301221d0,0x3023d239161021ff]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 34 [0x5479839301dc2548,0x93017b2548393012,0x2548393012546983,0x125482e83930161d,0x83930a9125483930,82550547993858644,0x839301254f984939,0x2540973930125409,0x393090d125483901,82551541601477959,0x301254e4d800d393,0x3c7393012543c839,0x63012576d6301254,0x4c0125473012a1d4,0x2b0a73083e125473,0x30a912540a830154,0xf90a8493012540a8,82543158217413204,0x2b8301223e542b83,0xd0125473f4d01254,0x7301296d542b83f4,0xc2542b8301296d54,0x3012542b798301d]
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := stepQ (nl := 1259) (nx := stop_x_8) (decH stop_P_9 906 [0x226f126f101792f0,0x10426f109326f109,0x9526f10913150309,0xae4f5892f1626f50,0x2f1826f54726f131,0x26f5213391391599,0xc26f1b26f3a26f9,0x3091be4f5a92f153,0x2f1f26fe26fd26f5,0x913391391ce4f5b9,0x6f136f036f509133,0x91c92f030b26f123,0x302de4fd92f05030,0x336f03c2060ba101,0xb436f5e92f150202,0x33d10536f1323d1b,0x36f936f836f1443d,0x212f04131da1312a,0xe73f953ff92fa82f,0xfee4f53d57917905,0xc36f3123d1c01b36,0x6f4039139d36f131,0x3d3c33df36f041e3,0xa046f0413162d314,0x13153d1013146f15,0x401010a2f03141da,0xf2129101025246f0,0xc1a2fb82f446f346,0x26161229201fe4f3,0x269916991d26f229,0x420d1401043d33d,0x2290323c0229203d,0xf53d43d33d546f29,0x312f0846f746f646,0xf73fa53f2a2fc82f,0x290f4f3c0202729,0x290036f726f2902,0xa16f1f4f3a2f0404,0xc2030490136f1013,0x946f0e36f1030d03,0x749b53fd82f04904,0xf7d0f70704201902,0x875f430c0d0492f4,0x6f40944909049049,0x36f42434e26f4992,0x6f1bba46f14a2f08,0x1c5d946f03b46f53,0x46f15ac46f04b75f,97442077674434817,0x3c2030105d46f04,0xb16f3f4f6a2f0403,0xd0f36f10290236f1,0x1901902029d46fc5,0x6f3020dc03030d20,0xddac5d00902909e4,0x3fe82f0202930203,0x4f4f30d7070729c5,0x29029006f975f029,0xf26fa26f826f290,0x903d246fa36f936f,0x6ff46f3f31f31931,0x1f309256f156f05,0x64f844fc24f9c3f0,0x556f456f356f309a,0xc3f540f34e0f656f,0xf540f19756fd24fa,0x64f944f540f19856,0xfa56f956f34e0f3b,0x6fe2dd56fc56fb56,0xd2ced5fdae56f295,0x37070420194302e2,0x3f56f4245c43211f,0x49235151323916f2,0xfca49c1d049f46f2,0x956f49446f249356,0x5152492ea2f4920,0x66f2149249ca1f2,0xf456f1cb179056f5,0x53d1f56f4b56fa56,0xfa2f155c131da131,0x266f1314e0f166f5,0xf541312c1312066f,0x6f556f1b0d19a156,0x1fa366f540d56fc5,0xf150b2f15213466f,0x6f229336f2292566,0x29656fca290a2925,0x1291523c22914e2d,0x2951512921b2f292,0x61632131566f2296,0x21216166f4f16161,0x2b2f021c12010141,0x219021912739d53f,0x6fc75f017f4ff0d,0x901391cc131da131,0x1791212131091310,0x2666f02021f0d124,0x94190202121c1010,0x53f3b2f019159421,0x4f1410910a42739e,0x943434d0d4b41f8f,0x1414d75f01347940,0x1010912766f12024,0xf1210132866f1010,0xa151610712109966,0xf139f4f1075d1411,2662]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 35 [0x542b83012542b698,0x49012542b7493012,0x2b0973012542bf98,0x73093e1254701254,0x25437d7f1d301254,0x9849301dc2548301,0xa3d2547301dc2540,0x25479a3012547301,0xa912547983b4d01,0x9f98493012547983,0x1254097983012547,0x25473047d1254730,0x3012541dd7371d01,0x54f98493017b2548,0x30173e25473017b2,0xad125473ca012547,0x9830a9125469830a,0x54f9698493012546,0x8301254096983012,82550506780168788,0x830a9125492e83fa,0x54f9730a9125404d,0xa912540973a912]
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := stepQ (nl := 1259) (nx := stop_x_8) (decH stop_P_9 934 [0xf4f1616161616163,0x66f12f16f121212a,0x79079021223d11cb,0x66f14040153d23d1,0x39f53f6b2f0d66fc,0x1e66fbf4f1c7107,0xd16f023913913131,0x1010101c1012f66f,0xb2f2423c21c23232,0x66f6029cf4f121f7,0x710191201902130a,0xf326f12130934309,0xf042f5176f102076,0xf54fc3f51063fd03,0x52119125da1f1da1,0xf14f75f1381f0919,0xf13326f13866f126,0x6fab376f41409276,0x93476f209209237,0x85f109e03f242792,0x95164209226f240,0x4141419b141381f1,0xb4576fd910199075,0xa06163ff03f0199a,0x9d901040d3f09962,0x14185f09929176f9,73823647802429456,0x19021013f3142f01,0x385f309710319120,0xf1032676f526f121,0x263f213f342f5776,0x211912f24f1d3f51,0x6f485f1df4f09195,0x9876f13526f1320,0x76fb76fa76f1976f,0x9313f2098b2976fc,0x3d76f2306f585f10,0xba070e76f2410c2,0x6976fba68b4ba491,0xf451a05363f413f0,0x6f4010ef4fba62d3,0x9940cba1685f41f7,0x6fa76f1391546141,0x1f109ff4f51ab2e7,0x19914131091ab18e,0x13915415b086f50c,0x2999b1418b1005f5,0x929776f996992a56,0xa652c76fb76f9969,0x286f186f19951a61,0x442f541999b175d6,0x3f3d3f61463f513f,0xa1f1ea1f6034f44d,0x85f1999b105f996e,0xf726f1406f4885f7,0x42f0141469b99a66,0x2019121902613f35,0x386f695f04132309,0x813f742f20921034,0x234f6d3f2b39563f,0x51f092192b219392,0x5f393706f595f398,0x9239209486f39369,0xf409241902439793,0x3f02479392093586,0x9390092009663f91,0x1391851f10951240,0xb12686f521218b39,0x130218b13915121a,0xf309606191201902,0x34786fd95f041b26,0x3fb13f942f609610,0x962434f8d3f62976,0xf29205f096196261,0x6f29d95f6a06fc95,0x6f6096c26f986f88,0xb2d86fc86fb86fa8,0x19026863fc13f09,0x490643e86f409642,0x6ba6f86f4260c090,0xdd13f6ba6ba9b60,0xa5f161096f305f9,0x6f15196f216496bc,0xab091f86f4b86fa8,0x919e1f109405f51,0x310918b16196f131,0x96f540d86fc86f15,0x505f5160918b16b2,0x969969960c6396f1,0x6161496f90d69969,0xf1a5f1605f99e13f,0x23f0396f6d26fb06,0x596f0492402805f0,0x2f020696f23060ba,0x3f963f123ff13fa4,0xd21902190274918,0x2490240449905fc,0x903009796ff76f49,0x403040096f492490,0x696f2996f896f030,0xd04902a96f024930,0x2449049223f020c0,0x23f64360ba202049,0x41596f60a05f90d4,0x41d2413424646462,0x1d242321c41f02d1,0x96f0652d12d901f6,70]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 33 [0x125474930a912548,0x8493a912547490a9,0x4b3e8a3e49301254,0x9301299474930125,0x2e1d548301299464,0xd49301254849301,0x1d84930125486d80,0x25411d7493012541,0x849301ecd2548301,0x54f984930125474d,0x4901254f97493012,0x5409749301254098,0x30125cb4f9849312,0x125cb630125cbf97,0xf983012546df9730,0x21d254730121d254,0x83012a7d54f98301,0x9f9830126d254f9,82543222356709972,0x2540983125409f97,0x983016a25473016a,0x254098301220d540,196988]
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := stepQ (nl := 1259) (nx := stop_x_8) (decH stop_P_9 983 [0x96fd05f850f723f2,0xa5f41896f01c96fb,0x10491066f2024019,0xc11f261641392049,0xf246ba16ba1196f2,0x3f823f024e96fd96,0x850f7070794707a6,0x11f0345ff96fe05f,0x1a6f00a6f4996f0c,0x6f43a6fc11f2a6f4,0xf850f923f25a6f4a,0xa6f2161216a6ff05,0xf1c979579148a6f7,0x71cbaa6f1ae1f9a6,0x795c95152ed3f121,0x9795c95c97957952,0x571be1fba6f5791c,0x3fc42f5257575817,0x534fad3f51b63fa2,0x9a6f101d501d101d,0xa6f015f1ba6f501d,0xfd06fba5f1cb515c,0xfea6fda6fe66fb36,0xf109391390b6ffa6,0xfb96fb31f1091b31,0x2b6f1b6f16a6ff96,0x3b6f4b6f2b6f3b6f,0x42f01d091b6f5b6f,0xd09383fc63fb23fd,0x4fc44f634fbd3f01,0x7e5fca5fb55f09e6,0x166f436fc16fe06f,0x6f5b6fcbc96fb66f,0x5179156b6f1c914b,0x1d90f1d90fd9cd3f,0x14d2d1ce1fda6f18,0x36fda5f1cc11c62d,0xf51290a6f137b6fc,0xb6f1cb8b6f1daea6,0xf20d10ab9b6fb5d7,0xb6f536b5fa36f936,0xfa56fbb6f1cb179a,0xffa6f51da3e5fb56,0x291a6fcb6f131de1,0x131411c12141c915,0xa5f1cc0b6f171010,0x6f10cb6fb5dd36fe,0xd1cc2119019120db,0x300913131091dab5,0x1415c1313120f0d1,0x710739d63fc23f03,0x8e5ffa5f01415fcc,0x1039139266f536f1,0xf1091cb015f5db6f,0x91ab1ab391391ee1,0xeb6f1cb5992a6f10,0xf513a76fb86fa86f,0xab1091fe1f109515,0x2179fb6f5993a6f1,0x440d241b0d5b6f51,0xb1d71d0791c6f479,0x11b6f631f22d1505,0x2c6f215240d41410,0x2d670f81d2421391,0xc2db2d14b6f2b6f3,0x20d129133d213dd9,0x916991616db6f129,0xd2670f2440d24269,0x3d13b6f42d670f91,0x5050509a440d2124,0x4b0d9a5050505050,0xc6f4990f4c6f3c6f,0x56c6f333f0fb6f5,0x6f414101915fb0d5,0xfa15fb0d8c6f197c,0x9b5f4a45f990f545,0x366f046fe16f9e5f,0x686f086f990ff66f,0x99a9c6ffb6f4296f,0x7abc6fac6f48d0f1,0xd0fdc6f9a79cc6f4,0xc6f02414101b15f8,0x1c6f101314ac6f3,0xf0101010109a333f,0xec6f1902173f233,0x10739119159fc6f2,0x6f140414d15fd0d7,0x1091313109466f14,0x12c1da1312031304,0xd6f1c6f103913913,0xdbc6f4c6f01d6f0,0x109a2d6f0101414d,0x1cc6f5c6f5101010,0x3918b1e15f514143,0xd9c6f24e96f24214,0x4299164290d6f463,0x63d733f213910102,0x202401bb5f01f15f,0x6f2921f26161566f,0x5a6f3d6f440d1439,0xf0263d021d6f4fc2,0x40d45d6f921f24d6,0xf63d707273f833f0,0xf240921f0745f025,0x240d17c6f8a6f6d6,0xc2021125f63d933f,0x2c6f7d6f2292292d,0x96325fdcb33fa33f,0x10f202be5fcb5f02,0x3d20d02909906993,0x2186f6023c20240,0x3fd33fc33f152f02,0x9019021902683f37,0xb5f0292425fdc272,0x98d6f22902ce5fd,0x3030d0da03009029,0x292286f290229302,0x212e0f22c6f0496f,0xd6f292129229dc29,0xa290a292e33f2929,0x12e0f1ad6f29ca10,0xc22924e2d2922e0f,0x4d6f2292eb5f2923,0x3f61299297d6f90d,0xfb5f1996525f9914,0x96996996546f116f,6123369]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 352 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[6,12,22,3,15,63,51,141,119,117,177,61,76,179,95,182],[183,85,96,178,691,692,180,62,744,745,181,813,814,829,830,831],[832,68,90]]
def stop_d_10 : List (List Nat) := decS stop_W 28 [0x6301725630172547,82557025774544202,0x12547301254b3d73,0x547301254ea733a0,0x6301254eb76c3012,0x730124b547301264,0x263d54730125402d,0xe0d7329012547301,0x7301254d97301254,0x3012547301272d54,0x542b73012540a739,0x797301dc25473012,0x73017b2547301254,0xa91254730125469,0x254f974930125473,52855277449985]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := stepQ (nl := 352) (nx := stop_x_9) (decH stop_P_10 1127 [0xf825252525205058,0xf1f2f1f1f1f060f1,83019681781576179,0xf1f9f1f8f1f7f1f2,0x1f0df1fcf1fbf1fa,0x2f102f002fff1fef,0x5502f8402f302f20,0x2f802f702f602f0,0x2f2c02fb02fa02f9,0x2f012ff02fe02fd0,0xf412f0312f212f11,0xf812f712f612f512,0x2fa01f585a12f912,0xfe12fd12fc12f0b1,0xf222f122f022ff12,0xf622f522f422f322,0x2f822f0601f82722,0x1f052b22fa22f92,0x2fe22fd22fc22f06,0x32f10132f1032ff2,0x52532f432f332f2,0xf832f732f632f015,0xc32fb32fa32f1932,0x32f9d0f25252d32f,0x42f042fa60ff32fe,0x202442f342f242f1,0x842f742f642f542f,0xb42fa60fa42f942f,0xd42fa60fc42f0212,0x52f052ff42fe42f6,0xf2ae0f352f252f21,0x2f552f2612020452,0xe0f525852f752f65,0x52ff70fa52f952fa,0x2fe52fd52fc52f4b,0x2ff70f162f062ff5,0xf562f4462f362f26,0x2f762f9b0f252662,0x2fa62f962f390f86,0xfe62f3d62fc62fb6,0x90f172f072f20f62,0x13372f390f3272f3,0x2672f572f472f302,0x872f2be0f25772f,0x525a72f972f21202,0xc72fb72fbe0f5252,0xf72fe72fd72ff90f,0x82f282f3182f082f,0xf3582ff90f482f3,0x1882f782f3682ff9,0x6502f0f1f016982f,0xf952fe32f670b12f,0x1090a82f1b72f762,0xe82fd82fc82fb82f,0xf192f092f070f82f,0x592f492f7392f292,0x992f892f792f692f,0xf680f0506a92f021,0x1c72f862fa52ff32,0x92fc92fb92f0f82f,0xa2f0a2ff92fe92fd,0x101010101012a2f1,0x52f042f961f01010,0x3a2f101d72f962fb,0x6f0f6a2f5a2f4a2f,0x142f405067a2f020,0x72fa62f270f4270f,0x706f0f8a2f06f0fe,0xba2faa2f0199a2f0,0xa2f4ea2fda2fca2f,0x602f1f1f0a90b2ff,0x29632f0290c12f29,0xf2921b2fc52f242f,0xa9f72fb62f2922b2,0x9b9c9b9ea2f0092f,0x7b2f6b2f5b2f0c91,0x1ab2f019b2f8b2f,0xeb2fdb2fcb2fbb2f,0x2c2f1c2f0c2ffb2f,0x6c2f5c2f4c2f3c2f,0xf509c2f28c2f7c2f,0xfbc2fac2f0a907f0,0xd52f342fb80f07f0,0x2f07f0f0082fc62f,0x2ffc2fec2fdc2fcc,0x919392421d2f640d,0xf4012d2f014a9c9b,0xf6d2f5d2f4d2f3d2,0x2f2f1f0198d2f7d2,0x732f0390d12f3970,0x2fd62f39439442f4,0xc2fc9b90192f1918,0xfbd2f04ad2f9d2fc,0xfd2fed2f4dd2fcd2,0x305060e2f020dd0f,0x60f3960fe52f642f,0x1e2f0dd0f0dd0f39,0x4e2f33e2f0492e2f,0xf4f1f3f1f0d95e2f,0x2f0e12fe9902f802,0xf742fe9832f0e9c2,0x26e2f282fe62ff52,0x2f0292fd927e2fe9,0xf90af93e2f9d2f5b,0xe2fbe2f0ae2f0a49,0x1fe2f01ee2fde2fc,0xf2f2f2f1f2f0f2f0,0xf2f6f2f5f2f4f2f3,0xd2f9f2f4c2f8f2f7,0x50cf2f2bf2faf2f6,0xfef2f0df2f100f0f,0x2f5f1f00f0fd9ff2,0x2f062f842f940fa0,0x3f00f0f0382ff6,0x403f303f203f103f,0xd90af94963232363,0x3f3d2f31503f013,0x3f803f8c2f703f6,0x12fb02f6f1f34909,0x62f942f3932f030f,0xad2f6b2f0392f491,0xb03fa03f003f0af9,0xfe03fd03f3c03f03,0x12fdf1f01013ff03,0x4161210022f880f3,0x72f880f4880fa42f,0xb2f010113f1482f1,0x3f101a03fae2f047,0x13f413f417313f21,0x3f1010613f161215,0xf412fef1f0813f71,0x42fc50f10122fc50,0x2f1582f272f262fb,0xe2fbd2f8b2f01749,0xfa13f913f71b03fb,0x12fff1f31c13fb13,0xc42f3163210222f5,0xbb2f010d13f1362f,0x3fe13f13ce2fcd2f,0x121123f023f317f1,0x423f323f10223f16,0xf950f612f002f010,0x62fd42f950f10322,0xf0592f1682f372f4,0x1c03fde2fdd2fcb2,0x23f723f623f523f7,0x422f712f102f31a8,0x632363a32f59d22f,0xf692f1a34e42f323,0xf923f033a2f59f92,0xdb2f3d2f4b23fa23,0x591103f0f2f3dc2f,0x93913f594031c23f,0xf793a3692a4523f5,0xa32a4133f033ff23,0xf812f202fc20f093,0x20fb32f89e22f522,0x82f472f562ff42fc,0x92333fc20f2233f7,0xa2f533f433f792f0,0xfeb2ffa2f4a2f890,0xf1f2f4e2fed2fec2,0xfe03fd03f203f2f2,0x833f4c2f733f0633,0x3f89413fa33f933f,0x91b33f623f023fa1,0x33ff23f891c33f8,0x796a7a6a5a4a133f,0x3f143f645a694a7a,0x5443f8a24343f224,0xd2f4643f543f0469,0x41843f9a140743f6,0x2f8a69095a4a1a2a,0x9af22f622f912f30,0x2f8a48a052f4c32f,0x1a2f892f69882f57,0xffc2ffb2f45a2f9a,0xaf03f303f3f2f5e2,0x2a4723f123fb13f9,0xb43fa43f943f5a4a,0xc43f037963232363,0x130e43f8c2f3d43f,0x3a3097a6a1f43f99,0x22fa12f402f3791a,0x152f3d32f99032f7,0x793b90f3b90f662f,0x2f6a2f992a2f992f,0xf3fd2f0d2f0c2f0b,0xf013f403f5f2f4f2,0x823f993c13f99513,0xfa43f943f7a6a3a3,2883]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 28 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[241,63,141,496,497,498,499,500,501]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [50406726]
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := stepQ (nl := 28) (nx := stop_x_10) (decH stop_P_11 34 [0x1f6f1f8172654310,0x2af1f9f1f08f1f7f,0xef1fdf1fcf1fbf1f,0x202f102f002fff1f,0x602f502f402f302f,0xa02f902f802f702f,45103]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)
def T_raw : Nat := 73521018296072714
def wit : Circuit := ⟨[⟨.or, [0,2]⟩, ⟨.and, [0,4]⟩, ⟨.and, [1,3]⟩, ⟨.or, [7,8]⟩, ⟨.or, [8,2]⟩, ⟨.and, [9,5]⟩, ⟨.or, [6,4]⟩, ⟨.or, [3,5]⟩, ⟨.not, [13]⟩, ⟨.or, [4,14]⟩, ⟨.and, [15,10]⟩, ⟨.or, [11,16]⟩, ⟨.not, [17]⟩, ⟨.and, [18,12]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 1) (p1 := 5) (p2 := 13) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127805__k14

theorem PEqualNP.Outside.V_meta_127805__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (73521018296072714 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (73521018296072714 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127805__k14.upper, PEqualNP.Outside.V_meta_127805__k14.lower⟩
