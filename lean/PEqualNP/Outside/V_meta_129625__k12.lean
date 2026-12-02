import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129625__k12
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
def w0 : Nat := 18446462603027742720
def w1 : Nat := 12297829382473034410
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18446744069414584320
def w4 : Nat := 18374966859414961920
def w5 : Nat := 14757395258967641292
def w6 : Nat := 280375465148160
def w7 : Nat := 4919131752989213764
def w8 : Nat := 17216961135462248174
def w9 : Nat := 18446742978492890880
def w10 : Nat := 4042322160
def w11 : Nat := 264913582878960
def w12 : Nat := 18446744070559908932
def w13 : Nat := 17361376567555522560
def w14 : Nat := 6148914690950186052
def w15 : Nat := 6148914689804861440
def w16 : Nat := 18446727516610621680
def w17 : Nat := 5787213827046133840
def w18 : Nat := 12297829383820475130
def w19 : Nat := 13889313184910721216
def w20 : Nat := 4294901760
def w21 : Nat := 18446744072850558156
def w22 : Nat := 18446650250148948650
def w23 : Nat := 1081144286285725440
def w24 : Nat := 17361588498421825728
def w25 : Nat := 18085043209519168250
def w26 : Nat := 868082074056920076
def w27 : Nat := 13527612317570695168
def w28 : Nat := 225176545447116
def w29 : Nat := 18446537661876225092
def w30 : Nat := 264917625139440
def w31 : Nat := 18446687779573189836
def w32 : Nat := 18446744069616700428
def w33 : Nat := 18446744073709486080
def w34 : Nat := 3689348813882916864
def w35 : Nat := 18446744072277895850
def w36 : Nat := 12250071364765024000
def w37 : Nat := 1085086035472220160
def w38 : Nat := 18446462598732840960
def w39 : Nat := 9838263505978427528
def w40 : Nat := 14757395259776105724
def w41 : Nat := 13889313185719185648
def w42 : Nat := 17361641477096079360
def w43 : Nat := 281470681743360
def w44 : Nat := 18446462598985482240
def w45 : Nat := 57421771435671756
def w46 : Nat := 18446744073456906480
def w47 : Nat := 6148820867675914240
def w48 : Nat := 3472328296227680304
def w49 : Nat := 18374966855136771840
def w50 : Nat := 18229670572478745804
def w51 : Nat := 14757395255733783564
def w52 : Nat := 18229723555195321596
def w53 : Nat := 4919131755953583348
def w54 : Nat := 868294004923223244
def w55 : Nat := 17294102948594384640
def w56 : Nat := 18446744069414636748
def w57 : Nat := 12297829379778152970
def w58 : Nat := 280379743338240
def w59 : Nat := 3435973836
def w60 : Nat := 6148914689872233476
def w61 : Nat := 12731870419501494448
def w62 : Nat := 17361447211177623616
def w63 : Nat := 3689292520605548544
def w64 : Nat := 12297917687000660730
def w65 : Nat := 4629771064601276656
def w66 : Nat := 14700029562624999168
def w67 : Nat := 3675217672255110912
def w68 : Nat := 1085102592318504960
def w69 : Nat := 14757170082422194176
def w70 : Nat := 18446550907555369040
def w71 : Nat := 18446518892869189632
def w72 : Nat := 262705969688302
def w73 : Nat := 18446462603027804400
def w74 : Nat := 17650807902529930308
def w75 : Nat := 1085099281151364108
def w76 : Nat := 18442521884633399280
def w77 : Nat := 17651002172490708212
def w78 : Nat := 14757395255531667456
def w79 : Nat := 6148914691236495360
def w80 : Nat := 18446727516357980400
def w81 : Nat := 16204198715729174752
def w82 : Nat := 18446744073456844800
def w83 : Nat := 18446674533894045888
def w84 : Nat := 1080880403494997760
def w85 : Nat := 13527405908887011328
def w86 : Nat := 281406257299440
def w87 : Nat := 16927600444109941482
def w88 : Nat := 88304527626320
def w89 : Nat := 12297829383904668330
def w90 : Nat := 18446744069414646000
def w91 : Nat := 18084954904991541930
def w92 : Nat := 18446463479201071308
def w93 : Nat := 6148895926524396612
def w94 : Nat := 4919131751911261188
def w95 : Nat := 18446556426588323840
def w96 : Nat := 17361376567555584240
def w97 : Nat := 1013009672410427118
def w98 : Nat := 18446518897164091392
def w99 : Nat := 18442520853841248000
def w100 : Nat := 17216961135731736318
def w101 : Nat := 18446744069414649600
def w102 : Nat := 17361641477096141040
def w103 : Nat := 17361377598347673840
def w104 : Nat := 17361553176610775200
def w105 : Nat := 17361641481138339840
def w106 : Nat := 275951648832250
def w107 : Nat := 17216961131689414158
def w108 : Nat := 16927600444379429626
def w109 : Nat := 263886832988400
def w110 : Nat := 12297829382473054970
def w111 : Nat := 4042260480
def w112 : Nat := 6076556857492915268
def w113 : Nat := 12587190073825341102
def w114 : Nat := 187647121205930
def w115 : Nat := 1085090450698601476
def w116 : Nat := 18446537658726630468
def w117 : Nat := 12587260717447442158
def w118 : Nat := 263882790727680
def w119 : Nat := 1012762419733073422
def w120 : Nat := 18446744069667225600
def w121 : Nat := 11574427655439708400
def w122 : Nat := 12297904441321516782
def w123 : Nat := 17361429550272098352
def w124 : Nat := 47851476196393130
def w125 : Nat := 18446515585744318512
def w126 : Nat := 13455272147882261178
def w127 : Nat := 14699973487531969536
def w128 : Nat := 6076574518398440532
def w129 : Nat := 17294086455919964160
def w130 : Nat := 17361641478174031936
def w131 : Nat := 6148914691152302160
def w132 : Nat := 18446744069414645486
def w133 : Nat := 18446744069650386446
def w134 : Nat := 18446462602775101440
def w135 : Nat := 17578661999602102512
def w136 : Nat := 18157383382171971824
def w137 : Nat := 18446744070762025040
def w138 : Nat := 11574515958619894000
def w139 : Nat := 18446744069616749772
def w140 : Nat := 17578450064693526528
def w141 : Nat := 17365019232399323388
def w142 : Nat := 13892690936171643084
def w143 : Nat := 264916547203312
def w144 : Nat := 18446462599878148096
def w145 : Nat := 18446475848706886668
def w146 : Nat := 17578661995559780352
def w147 : Nat := 280379491680000
def w148 : Nat := 56075093029632
def w149 : Nat := 4294963440
def w150 : Nat := 18446744070846218240
def w151 : Nat := 4919131753258701908
def w152 : Nat := 12297829383618359022
def w153 : Nat := 3472328299461538032
def w154 : Nat := 18446687778714209484
def w155 : Nat := 225179981368524
def w156 : Nat := 4008636142
def w157 : Nat := 17216698429492559872
def w158 : Nat := 18388477864458649392
def w159 : Nat := 17940362863843014904
def w160 : Nat := 18374967890207113200
def w161 : Nat := 18446479095702163200
def w162 : Nat := 17361588704580255984
def w163 : Nat := 4557430887939836940
def w164 : Nat := 17361657973812822000
def w165 : Nat := 13527612320434006698
def w166 : Nat := 1085086039514480640
def w167 : Nat := 18446463693949501440
def w168 : Nat := 12659337080509235200
def w169 : Nat := 14757382013288497344
def w170 : Nat := 18432388630850633676
def w171 : Nat := 6148909172203540560
def w172 : Nat := 6148914693914555636
def w173 : Nat := 4629771064601231424
def w174 : Nat := 4919131756138808388
def w175 : Nat := 18446669014861021184
def w176 : Nat := 12297829379744466952
def w177 : Nat := 18446481363444957184
def w178 : Nat := 12297829383820454570
def w179 : Nat := 281470681805040
def w180 : Nat := 18446479160126668800
def w181 : Nat := 4244438268
def w182 : Nat := 4294954188
def w183 : Nat := 5714873654022784068
def w184 : Nat := 6148895926238069828
def w185 : Nat := 14974415777431342284
def w186 : Nat := 281470681787050
def w187 : Nat := 18446744072648442048
def w188 : Nat := 224300372118528
def w189 : Nat := 17361641480329937088
def w190 : Nat := 18446479155831767040
def w191 : Nat := 16492674420480
def w192 : Nat := 61680
def w193 : Nat := 18446727516610560000
def w194 : Nat := 281470681795788
def w195 : Nat := 4294945450
def w196 : Nat := 18389041707765399552
def w197 : Nat := 17307597460963651632
def w198 : Nat := 14757170958595522764
def w199 : Nat := 278159262022908
def w200 : Nat := 6148914693847183600
def w201 : Nat := 18374386239965949678
def w202 : Nat := 16204198715964976878
def w203 : Nat := 17361376567808163840
def w204 : Nat := 262709978263278
def w205 : Nat := 281470681760836
def w206 : Nat := 289431334974407748
def w207 : Nat := 13889313185112837324
def w208 : Nat := 13527593556008217258
def w209 : Nat := 18446556426588341316
def w210 : Nat := 17216961134384295598
def w211 : Nat := 3472540227093983472
def w212 : Nat := 18446744072850505728
def w213 : Nat := 65280
def w214 : Nat := 13889366167627297008
def w215 : Nat := 18446744073709529770
def w216 : Nat := 6124988953138320640
def w217 : Nat := 57685860384829692
def w218 : Nat := 18413248040372076424
def w219 : Nat := 14468034567615334600
def w220 : Nat := 3689345503322124336
def w221 : Nat := 13474975696904305408
def w222 : Nat := 18422818335611355050
def w223 : Nat := 3674993371882992384
def w224 : Nat := 1519143629313278980
def w225 : Nat := 280378602487552
def w226 : Nat := 723666641963645690
def w227 : Nat := 17578450068735787008
def w228 : Nat := 3689560744749232368
def w229 : Nat := 18446691090133994700
def w230 : Nat := 4919326022949991668
def w231 : Nat := 17216961131453612032
def w232 : Nat := 1085350949055099120
def w233 : Nat := 12297917688348080890
def w234 : Nat := 281474976645120
def w235 : Nat := 14757451334060670924
def w236 : Nat := 2964369584
def w237 : Nat := 205608674441984
def w238 : Nat := 4900196771185098496
def w239 : Nat := 3149594624
def w240 : Nat := 4919056697290326016
def w241 : Nat := 18374966859431673600
def w242 : Nat := 12297904442466823918
def w243 : Nat := 12659530243715891200
def w244 : Nat := 17216961134316923562
def w245 : Nat := 17216886076613765802
def w246 : Nat := 211930866315504
def w247 : Nat := 14757448241684217084
def w248 : Nat := 4991471925810447428
def w249 : Nat := 18446687779573137408
def w250 : Nat := 280375465082880
def w251 : Nat := 18446744070223048752
def w252 : Nat := 18446744070273564672
def w253 : Nat := 1347440720
def w254 : Nat := 12297923206033615530
def w255 : Nat := 12297641736783462400
def w256 : Nat := 1085367505901322240
def w257 : Nat := 12659530246579202730
def w258 : Nat := 18446650248717314730
def w259 : Nat := 8102099357864587376
def w260 : Nat := 4957412933946328268
def w261 : Nat := 18394107449893519172
def w262 : Nat := 18397485201154441040
def w263 : Nat := 16861734294807182080
def w264 : Nat := 18446485782966240260
def w265 : Nat := 12297829379609722880
def w266 : Nat := 17361447967091867888
def w267 : Nat := 5859553999867367504
def w268 : Nat := 4539697694678990592
def w269 : Nat := 225180587719932
def w270 : Nat := 211934100111552
def w271 : Nat := 17216961135226446048
def w272 : Nat := 17216961135462187008
def w273 : Nat := 17216961131453673198
def w274 : Nat := 17578393774649966592
def w275 : Nat := 18446744069414636544
def w276 : Nat := 18446519769042518016
def w277 : Nat := 17433981649917313024
def w278 : Nat := 18374966855388430080
def w279 : Nat := 17294102944567852800
def w280 : Nat := 280375716806400
def w281 : Nat := 1081144286034067200
def w282 : Nat := 18446727580782489840
def w283 : Nat := 18229445395933298688
def w284 : Nat := 6148839632388030464
def w285 : Nat := 17216886076900092586
def w286 : Nat := 14757170083281174528
def w287 : Nat := 18446656872988520624
def w288 : Nat := 194269960777904
def w289 : Nat := 1085102592385876996
def w290 : Nat := 4919337361663655748
def w291 : Nat := 13527612320535064752
def w292 : Nat := 13527612320720289792
def w293 : Nat := 13527600178847789232
def w294 : Nat := 5714861512335508548
def w295 : Nat := 15914838024376868060
def w296 : Nat := 12610359335038549760
def w297 : Nat := 11574427654361755824
def w298 : Nat := 3472328299663654140
def w299 : Nat := 12297641735638155264
def w300 : Nat := 5787213826776645696
def w301 : Nat := 18446727512568299520
def w302 : Nat := 12297900026095135466
def w303 : Nat := 18446532138548330496
def w304 : Nat := 14757395258967653628
def w305 : Nat := 16927600444177313518
def w306 : Nat := 13889313185719173312
def w307 : Nat := 868082074107448332
def w308 : Nat := 4557361348983324672
def w309 : Nat := 17361641477904543792
def w310 : Nat := 18446462603027795148
def w311 : Nat := 1225259474395135744
def w312 : Nat := 14974187289516638208
def w313 : Nat := 18084767257870336000
def w314 : Nat := 4210752250
def w315 : Nat := 5787125522518507520
def w316 : Nat := 18085043208171727530
def w317 : Nat := 93458488382720
def w318 : Nat := 17361641479790960800
def w319 : Nat := 67555025218437360
def w320 : Nat := 4553208699722678064
def w321 : Nat := 10342674360942759816
def w322 : Nat := 18154287110368066544
def w323 : Nat := 5711777382218878788
def w324 : Nat := 14754017507706719424
def w325 : Nat := 18082228416801733360
def w326 : Nat := 280581623578416
def w327 : Nat := 6144129543616877892
def w328 : Nat := 12249977906276641280
def w329 : Nat := 14916149568230969088
def w330 : Nat := 18374702976624234240
def w331 : Nat := 17216961131655728140
def w332 : Nat := 1085366410937368320
def w333 : Nat := 18446518678120772352
def w334 : Nat := 4919131755953538116
def w335 : Nat := 16204198715998662896
def w336 : Nat := 18446687775480351756
def w337 : Nat := 18014673391600073472
def w338 : Nat := 18446468122060719108
def w339 : Nat := 12297900027173071594
def w340 : Nat := 868294004923235580
def w341 : Nat := 18446742974450630400
def w342 : Nat := 13835338433968537344
def w343 : Nat := 6148825282902295556
def w344 : Nat := 864971504121609984
def w345 : Nat := 17149969068787297792
def w346 : Nat := 13455342791504362234
def w347 : Nat := 13455272148960213754
def w348 : Nat := 14700029559202447104
def w349 : Nat := 280378887700224
def w350 : Nat := 18446478056320077326
def w351 : Nat := 17433715636587003904
def w352 : Nat := 18446744069650444014
def w353 : Nat := 12297917343403276970
def w354 : Nat := 14699973488387620608
def w355 : Nat := 18374910784321932288
def w356 : Nat := 18446727516425351408
def w357 : Nat := 216453157629263616
def w358 : Nat := 12297829383887847166
def w359 : Nat := 3459044890090995456
def w360 : Nat := 6148914690074349584
def w361 : Nat := 12297829383904685806
def w362 : Nat := 6148914690091188224
def w363 : Nat := 280376320786176
def w364 : Nat := 3675217671399472896
def w365 : Nat := 17361644779673285616
def w366 : Nat := 4109694196
def w367 : Nat := 17650732843681447936
def w368 : Nat := 269328809260276
def w369 : Nat := 4294919236
def w370 : Nat := 17361641481138356288
def w371 : Nat := 18374966856277622528
def w372 : Nat := 13475050460557672192
def w373 : Nat := 6148914694099763200
def w374 : Nat := 6148914691152281600
def w375 : Nat := 12297829383904688890
def w376 : Nat := 6148914689804882000
def w377 : Nat := 6148914689889075200
def w378 : Nat := 6148914689804883200
def w379 : Nat := 12297829382473056170
def w380 : Nat := 18085043205476846090
def w381 : Nat := 13816973008855629824
def w382 : Nat := 14757395259237129436
def w383 : Nat := 18446462603027763280
def w384 : Nat := 17289301307710819532
def w385 : Nat := 8319119875789312080
def w386 : Nat := 17578661998288347810
def w387 : Nat := 17072280790055582972
def w388 : Nat := 5497853134615874572
def w389 : Nat := 17723342345311941876
def w390 : Nat := 18446555322781750356
def w391 : Nat := 18446462598934953984
def w392 : Nat := 18446687775530880012
def w393 : Nat := 18229458641612442636
def w394 : Nat := 17361464872083144768
def w395 : Nat := 361700864173540356
def w396 : Nat := 12297900026095139578
def w397 : Nat := 13889101254852870144
def w398 : Nat := 17361429550272086016
def w399 : Nat := 3472540226285531376
def w400 : Nat := 18446744069414633664
def w401 : Nat := 14757395258967591948
def w402 : Nat := 211934302227660
def w403 : Nat := 18446479159874027520
def w404 : Nat := 18446556426588344400
def w405 : Nat := 17361464872083128320
def w406 : Nat := 3689292524041469952
def w407 : Nat := 18446462599591821312
def w408 : Nat := 18446709855705096416
def w409 : Nat := 247252677353696
def w410 : Nat := 1157690018086580464
def w411 : Nat := 17361394228461047824
def w412 : Nat := 17361641477365567504
def w413 : Nat := 18446462603027803886
def w414 : Nat := 17216945682169913568
def w415 : Nat := 17216713882784894478
def w416 : Nat := 16204214169021509358
def w417 : Nat := 1012762423505907438
def w418 : Nat := 17216699451694776558
def w419 : Nat := 17216698429492621038
def w420 : Nat := 4629965331597684976
def w421 : Nat := 18446462602168762368
def w422 : Nat := 17651002169526338628
def w423 : Nat := 4919338164822492228
def w424 : Nat := 18446744073709503556
def w425 : Nat := 4629771061636907072
def w426 : Nat := 1157442765409226768
def w427 : Nat := 10127624197330734220
def w428 : Nat := 18446744070762004480
def w429 : Nat := 5764887899841560320
def w430 : Nat := 5787213825698693120
def w431 : Nat := 5787196166140608576
def w432 : Nat := 4629771061906395216
def w433 : Nat := 88305875046480
def w434 : Nat := 14757320200119158920
def w435 : Nat := 18446725308997431022
def w436 : Nat := 75058848482372
def w437 : Nat := 3689330050029789730
def w438 : Nat := 93823560598596
def w439 : Nat := 18229705894289796332
def w440 : Nat := 868152717679021132
def w441 : Nat := 18446738554676574970
def w442 : Nat := 1085097073538173450
def w443 : Nat := 18446650250148969210
def w444 : Nat := 12297922840961417130
def w445 : Nat := 18446650245854003200
def w446 : Nat := 93823560581120
def w447 : Nat := 15987159432502824140
def w448 : Nat := 9838338564826909900
def w449 : Nat := 17723336826295808240
def w450 : Nat := 12297923203170304000
def w451 : Nat := 280376891211520
def w452 : Nat := 281470681746444
def w453 : Nat := 18085025548613642986
def w454 : Nat := 6148914689804878916
def w455 : Nat := 17361641477096128704
def w456 : Nat := 18446674533894058224
def w457 : Nat := 211930866303168
def w458 : Nat := 52982716575792
def w459 : Nat := 14757183328101338124
def w460 : Nat := 264913582817280
def w461 : Nat := 12659524727630441130
def w462 : Nat := 187647121226490
def w463 : Nat := 18229670778637176060
def w464 : Nat := 868293180289502220
def w465 : Nat := 14757395259826621644
def w466 : Nat := 14757395255531719884
def w467 : Nat := 17361641481391042800
def w468 : Nat := 18446462601596108800
def w469 : Nat := 13310591802206107832
def w470 : Nat := 13513256877861419912
def w471 : Nat := 18388197282835070976
def w472 : Nat := 264965122486524
def w473 : Nat := 18446726691976900656
def w474 : Nat := 18446727568150229244
def w475 : Nat := 264088949157936
def w476 : Nat := 18389305796714557488
def w477 : Nat := 10126498280243760264
def w478 : Nat := 5495601301519879236
def w479 : Nat := 9261793957447762056
def w480 : Nat := 4630896978723881028
def w481 : Nat := 18398892576038322000
def w482 : Nat := 13527611216913742522
def w483 : Nat := 18389322289388977968
def w484 : Nat := 8574984534393648896
def w485 : Nat := 66992066674950382
def w486 : Nat := 18384537154654240546
def w487 : Nat := 18420003542893920160
def w488 : Nat := 3617008641903833650
def w489 : Nat := 12610271374108307200
def w490 : Nat := 17207390840222969548
def w491 : Nat := 5832250510525092080
def w492 : Nat := 14738254668489084040
def w493 : Nat := 281105609588650
def w494 : Nat := 14719114078010526788
def w495 : Nat := 9857404096456984780
def w496 : Nat := 14757245141270676548
def w497 : Nat := 18374967589559402410
def w498 : Nat := 18429010879589711808
def w499 : Nat := 12153149036796881064
def w500 : Nat := 9982943851654580874
def w501 : Nat := 12288259087233755784
def w502 : Nat := 281251638476748
def w503 : Nat := 876173328588
def w504 : Nat := 13522827173100698538
def w505 : Nat := 9847833801217706154
def w506 : Nat := 17577817561837401072
def w507 : Nat := 13902824189954408688
def w508 : Nat := 12297791853048793224
def w509 : Nat := 71776995251257548
def w510 : Nat := 18374967735588290508
def w511 : Nat := 12658122850304700330
def w512 : Nat := 11577242446809702570
def w513 : Nat := 14973571339666640844
def w514 : Nat := 2459565876494606882
def w515 : Nat := 11574427654092267680
def w516 : Nat := 723401728380766730
def w517 : Nat := 18446496816973090318
def w518 : Nat := 261688062377728
def w519 : Nat := 17361652544974158592
def w520 : Nat := 18446668211702184704
def w521 : Nat := 17149969069072514816
def w522 : Nat := 18446481367739858944
def w523 : Nat := 11574498297983856880
def w524 : Nat := 12250052673352564480
def w525 : Nat := 18446686903399861248
def w526 : Nat := 18446742974197989120
def w527 : Nat := 280379760049920
def w528 : Nat := 5787213829740970048
def w529 : Nat := 18446726481776209920
def w530 : Nat := 2234065791161007872
def w531 : Nat := 18446744069414641888
def w532 : Nat := 16141181443719102208
def w533 : Nat := 1009086692231020288
def w534 : Nat := 18374966855421984512
def w535 : Nat := 17149987756491996928
def w536 : Nat := 280379458125568
def w537 : Nat := 17433734397240016896
def w538 : Nat := 17216961131689471726
def w539 : Nat := 17216961135462190606
def w540 : Nat := 262706205486830
def w541 : Nat := 18446744069414645248
def w542 : Nat := 18446482385647173632
def w543 : Nat := 1013008710337752590
def w544 : Nat := 261687776046830
def w545 : Nat := 1013009672410369550
def w546 : Nat := 14974415775140693060
def w547 : Nat := 18446687776423560260
def w548 : Nat := 17650949189774132420
def w549 : Nat := 14178673877071492340
def w550 : Nat := 792913910066904832
def w551 : Nat := 12682330067674640384
def w552 : Nat := 5692636791740321536
def w553 : Nat := 5692830305786855168
def w554 : Nat := 12682416929093254912
def w555 : Nat := 18374686483949813760
def w556 : Nat := 18374761250740519936
def w557 : Nat := 4899991165648043776
def w558 : Nat := 6148914691219674196
def w559 : Nat := 12297829382742522554
def w560 : Nat := 6148914691236512836
def w561 : Nat := 1085102592571147268
def w562 : Nat := 12297829382759361194
def w563 : Nat := 4919131752989258996
def w564 : Nat := 18446537661690954820
def w565 : Nat := 17361653575766309872
def w566 : Nat := 17650808658444174580
def w567 : Nat := 18446538461885514820
def w568 : Nat := 4278255360
def w569 : Nat := 17650807902529975540
def w570 : Nat := 11285066962739960988
def w571 : Nat := 12659425385036861520
def w572 : Nat := 1085174339999846480
def w573 : Nat := 12659530245063331920
def w574 : Nat := 18446744070762004560
def w575 : Nat := 3689405108878272102
def w576 : Nat := 1085185378065799770
def w577 : Nat := 281474976688810
def w578 : Nat := 93827855526570
def w579 : Nat := 15923827768886611196
def w580 : Nat := 10091665219291761676
def w581 : Nat := 15996729800467991756
def w582 : Nat := 9800057092966239436
def w583 : Nat := 17726151640403210480
def w584 : Nat := 11529478932901458160
def w585 : Nat := 18446674533641404608
def w586 : Nat := 13816973011786313390
def w587 : Nat := 2863311530
def w588 : Nat := 1157442766554551380
def w589 : Nat := 13455272149027585790
def w590 : Nat := 18446475844664626188
def w591 : Nat := 1229782937960972288
def w592 : Nat := 280379542011648
def w593 : Nat := 1229839232383665220
def w594 : Nat := 18230554798668706032
def w595 : Nat := 3459028400653529328
def w596 : Nat := 13527668614856699630
def w597 : Nat := 14757226157515223808
def w598 : Nat := 17361588498623941836
def w599 : Nat := 18446744070762020928
def w600 : Nat := 12659547904621412352
def w601 : Nat := 12297829383820471018
def w602 : Nat := 211934908563648
def w603 : Nat := 12297641735351828480
def w604 : Nat := 3689516820977667072
def w605 : Nat := 6148839632101703680
def w606 : Nat := 18374742559042843392
def w607 : Nat := 17582036452327354608
def w608 : Nat := 13835321942115152112
def w609 : Nat := 18084767257887178752
def w610 : Nat := 17723336826278965488
def w611 : Nat := 11574515958889378032
def w612 : Nat := 12250071365050236672
def w613 : Nat := 1085091554505196548
def w614 : Nat := 6125175869829873408
def w615 : Nat := 6148914694099780676
def w616 : Nat := 17361447211177627728
def w617 : Nat := 4539908800106266368
def w618 : Nat := 13835338434773843712
def w619 : Nat := 18446744070829392964
def w620 : Nat := 12370187213336477696
def w621 : Nat := 18230515215643757772
def w622 : Nat := 864915432263175372
def w623 : Nat := 17216961135731732206
def w624 : Nat := 4919131751911277636
def w625 : Nat := 18229670572478696460
def w626 : Nat := 17361393060229943040
def w627 : Nat := 1085349918262947840
def w628 : Nat := 14757236310817913916
def w629 : Nat := 18446479155831828720
def w630 : Nat := 17216961135462252286
def w631 : Nat := 4919131752989197316
def w632 : Nat := 14987923483937000652
def w633 : Nat := 13835282359090203852
def w634 : Nat := 18446744069481956356
def w635 : Nat := 17216923606307491020
def w636 : Nat := 4919281869608242380
def w637 : Nat := 6125175868772908800
def w638 : Nat := 14757432788391886590
def w639 : Nat := 14757245141270660100
def w640 : Nat := 12250071366107201280
def w641 : Nat := 18446744070829397076
def w642 : Nat := 12297829383820454650
def w643 : Nat := 6076556926212392020
def w644 : Nat := 12587260442569535150
def w645 : Nat := 280379759984640
def w646 : Nat := 18446462598732906240
def w647 : Nat := 6148895999252513860
def w648 : Nat := 12297904150409047790
def w649 : Nat := 18446726485818470640
def w650 : Nat := 18229670777831869692
def w651 : Nat := 868293183510727692
def w652 : Nat := 14770906264816635132
def w653 : Nat := 14703351235571665932
def w654 : Nat := 16203951463051821056
def w655 : Nat := 2242511139975921664
def w656 : Nat := 18446744073187418336
def w657 : Nat := 3772834016
def w658 : Nat := 18446744073423159296
def w659 : Nat := 4008574976
def w660 : Nat := 61166
def w661 : Nat := 1157442769182060784
def w662 : Nat := 18446725308997369856
def w663 : Nat := 1229764177543757824
def w664 : Nat := 18446462599019167744
def w665 : Nat := 261683767471616
def w666 : Nat := 12731676149540716544
def w667 : Nat := 5714786453487026176
def w668 : Nat := 18446744072378953904
def w669 : Nat := 18446744072564178944
def w670 : Nat := 18446744073524278516
def w671 : Nat := 3617229403222899450
def w672 : Nat := 18084988019189401800
def w673 : Nat := 18084822448200102450
def w674 : Nat := 14468089757945101050
def w675 : Nat := 3617008645272435450
def w676 : Nat := 18085043208677017800
def w677 : Nat := 18085043206150566450
def w678 : Nat := 14468034568457485050
def w679 : Nat := 360568345738673920
def w680 : Nat := 18446462603027806970
def w681 : Nat := 18084768331612160250
def w682 : Nat := 275955859520250
def w683 : Nat := 18085043209519104000
def w684 : Nat := 18085043205308480250
def w685 : Nat := 18084767257870400250
def w686 : Nat := 18446744070492536896
def w687 : Nat := 15914820363471342796
def w688 : Nat := 10127694840952835276
def w689 : Nat := 12659618548243496960
def w690 : Nat := 281470681763920
def w691 : Nat := 14757395257889688716
def w692 : Nat := 4629771063994928332
def w693 : Nat := 15914683491453522000
def w694 : Nat := 1157513409031327824
def w695 : Nat := 12659491613432581260
def w696 : Nat := 5787368359969479900
def w697 : Nat := 5787143183424032784
def w698 : Nat := 8319081243147980880
def w699 : Nat := 4629788722542432336
def w700 : Nat := 15914838022018846800
def w701 : Nat := 1157442766487179344
def w702 : Nat := 12659530246073912460
def w703 : Nat := 5787213829404155100
def w704 : Nat := 5787213825968181264
def w705 : Nat := 5787406241581039440
def w706 : Nat := 5787125866115891280
def w707 : Nat := 18446550904607887440
def w708 : Nat := 5787213827046113280
def w709 : Nat := 12659530246663372800
def w710 : Nat := 5787213829993615440
def w711 : Nat := 5787213825698713680
def w712 : Nat := 5787406993200271440
def w713 : Nat := 5787125522518528080
def w714 : Nat := 18446720893771049706
def w715 : Nat := 4557407708860328490
def w716 : Nat := 18229630835441313960
def w717 : Nat := 92719754007636
def w718 : Nat := 18446654665375329966
def w719 : Nat := 17578572591318409890
def w720 : Nat := 18446667911054473914
def w721 : Nat := 14974339614826793610
def w722 : Nat := 17361623820232876256
def w723 : Nat := 1085101488764554766
def w724 : Nat := 18446744069414601796
def w725 : Nat := 18446669010566119424
def w726 : Nat := 18446725308997413546
def w727 : Nat := 3689330053465746090
def w728 : Nat := 18446650249289959560
def w729 : Nat := 18446650250148966126
def w730 : Nat := 18446650246712992290
def w731 : Nat := 18446669014861064874
def w732 : Nat := 14757320200978148010
def w733 : Nat := 18446738554676554410
def w734 : Nat := 1085097077580475050
def w735 : Nat := 18446650249896304800
def w736 : Nat := 93823560601680
def w737 : Nat := 18446650246106647050
def w738 : Nat := 18446655769181924010
def w739 : Nat := 17361553176863419050
def w740 : Nat := 18446725308138441932
def w741 : Nat := 75062284438732
def w742 : Nat := 18446738554423931120
def w743 : Nat := 88308569927920
def w744 : Nat := 17361641481138380960
def w745 : Nat := 17361641477096099920
def w746 : Nat := 17207409531920646092
def w747 : Nat := 4957338167155622092
def w748 : Nat := 18082233914359873520
def w749 : Nat := 5832162549594849520
def w750 : Nat := 18446744072266776320
def w751 : Nat := 6196672707501752320
def w752 : Nat := 17361641478443499520
def w753 : Nat := 17361641479790981360
def w754 : Nat := 18374966857988898560
def w755 : Nat := 15408433634571829440
def w756 : Nat := 12153241756550888700
def w757 : Nat := 6727546665606908940
def w758 : Nat := 8463724059399893040
def w759 : Nat := 15987159430212157440
def w760 : Nat := 12297923205460970700
def w761 : Nat := 6148820869966580940
def w762 : Nat := 8608405508309975040
def w763 : Nat := 17723336823600906240
def w764 : Nat := 12297923205865206000
def w765 : Nat := 6148820870370816240
def w766 : Nat := 6872228114921226240
def w767 : Nat := 4557430888445127210
def w768 : Nat := 18229723553780508840
def w769 : Nat := 14974415776319703690
def w770 : Nat := 3689573991001008810
def w771 : Nat := 18446687778141538440
def w772 : Nat := 18446518895732466210
def w773 : Nat := 14757451551958674090
def w774 : Nat := 1085367506069793450
def w775 : Nat := 18446727515178967200
def w776 : Nat := 264913582858400
def w777 : Nat := 18446479158695037450
def w778 : Nat := 17361658036889889450
def w779 : Nat := 18446727516610601120
def w780 : Nat := 14974415777465028302
def w781 : Nat := 13889313184978093252
def w782 : Nat := 18446744072277917610
def w783 : Nat := 18446463696812769450
def w784 : Nat := 18446687779286863052
def w785 : Nat := 225177690754252
def w786 : Nat := 264914930299120
def w787 : Nat := 17361376567555543120
def w788 : Nat := 18446639212083015920
def w789 : Nat := 176609055273200
def w790 : Nat := 5787390434753966320
def w791 : Nat := 6125175868689022720
def w792 : Nat := 15408456814156628160
def w793 : Nat := 12153149038211693820
def w794 : Nat := 6727636072576846860
def w795 : Nat := 8463800220892803120
def w796 : Nat := 15987028079231631360
def w797 : Nat := 12297791854480444620
def w798 : Nat := 6149064807501843660
def w799 : Nat := 8608443037161553920
def w800 : Nat := 17723165736189296640
def w801 : Nat := 12297818345838735600
def w802 : Nat := 6149091298860134640
def w803 : Nat := 6872305380203888640
def w804 : Nat := 6149101606781648640
def w805 : Nat := 258290743306986
def w806 : Nat := 6148891511298015296
def w807 : Nat := 13816949832134142634
def w808 : Nat := 6148914690882814016
def w809 : Nat := 281470681792704
def w810 : Nat := 13889382454143287232
def w811 : Nat := 18446674532832952512
def w812 : Nat := 4557430888798814208
def w813 : Nat := 13889313185971814592
def w814 : Nat := 13889382724726210752
def w815 : Nat := 18374311181117467306
def w816 : Nat := 12297922102227042046
def w817 : Nat := 18446462603027807484
def w818 : Nat := 18229446478265057532
def w819 : Nat := 278163506396412
def w820 : Nat := 18229723555195256832
def w821 : Nat := 18229723550950948092
def w822 : Nat := 18229445395933363452
def w823 : Nat := 192062347587246
def w824 : Nat := 18157293974023023274
def w825 : Nat := 868082078099242236
def w826 : Nat := 868349255382531852
def w827 : Nat := 18446475844614097932
def w828 : Nat := 17578661999652569088
def w829 : Nat := 868082078149708812
def w830 : Nat := 868350299059522572
def w831 : Nat := 205308026731194
def w832 : Nat := 6148838528581439504
def w833 : Nat := 17289225145645247146
def w834 : Nat := 281470681755696
def w835 : Nat := 3472555895134682928
def w836 : Nat := 18446515582257868848
def w837 : Nat := 14974415777481818112
def w838 : Nat := 3472328299714129968
def w839 : Nat := 3472556784192860208
def w840 : Nat := 16204128072107073696
def w841 : Nat := 13522901939891404714
def w842 : Nat := 17577830755976937456
def w843 : Nat := 13902613083721826544
def w844 : Nat := 18446744070270287616
def w845 : Nat := 14771526398015176704
def w846 : Nat := 6148914690950168576
def w847 : Nat := 17361641480329887744
def w848 : Nat := 3689517697150995660
def w849 : Nat := 3689557434188427504
def w850 : Nat := 14757434996005073136
def w851 : Nat := 18229710308707663872
def w852 : Nat := 3689573991236825328
def w853 : Nat := 14757170083230707952
def w854 : Nat := 14974203846565036032
def w855 : Nat := 3689573991287291904
def w856 : Nat := 14757451553103937536
def w857 : Nat := 11574445314997792944
def w858 : Nat := 1085311212017667276
def w859 : Nat := 17361601744100969676
def w860 : Nat := 17361588494379515904
def w861 : Nat := 18446744073456894144
def w862 : Nat := 4042309824
def w863 : Nat := 1085155575035068416
def w864 : Nat := 1085099285193673932
def w865 : Nat := 18446687779320545472
def w866 : Nat := 17361588498674470092
def w867 : Nat := 225180840348876
def w868 : Nat := 18446687775278288076
def w869 : Nat := 17361641477096091696
def w870 : Nat := 11574498297714368736
def w871 : Nat := 18084972565897067194
def w872 : Nat := 1085102592318508044
def w873 : Nat := 17361654722775272652
def w874 : Nat := 18446518896911462448
def w875 : Nat := 1085314523184811212
def w876 : Nat := 12731852758595969184
def w877 : Nat := 16927618105015466746
def w878 : Nat := 17197839236681367466
def w879 : Nat := 18226349102469283824
def w880 : Nat := 3526319539844284656
def w881 : Nat := 18446744072837201664
def w882 : Nat := 3746714510212202496
def w883 : Nat := 17361641477904531456
def w884 : Nat := 17578658684998975488
def w885 : Nat := 14757451552901886192
def w886 : Nat := 3689292523839418608
def w887 : Nat := 4557377905880137728
def w888 : Nat := 16204198714651222176
def w889 : Nat := 262705969670826
def w890 : Nat := 18446515585744367856
def w891 : Nat := 52982716625136
def w892 : Nat := 6148895926524379136
def w893 : Nat := 17361588498421776384
def w894 : Nat := 13527593557153524394
def w895 : Nat := 13889366164393488624
def w896 : Nat := 18229670572276580352
def w897 : Nat := 3689345506758095088
def w898 : Nat := 14757448238248292592
def w899 : Nat := 14974412462828224512
def w900 : Nat := 14757451330624749312
def w901 : Nat := 6148820867389587456
def w902 : Nat := 1085367506103487692
def w903 : Nat := 18446727515751628992
def w904 : Nat := 264913582866624
def w905 : Nat := 18446479159267691532
def w906 : Nat := 17361658037428866252
def w907 : Nat := 18085043209249680106
def w908 : Nat := 18446727516610609344
def w909 : Nat := 18446463697385423052
def w910 : Nat := 18446650249862621866
def w911 : Nat := 264914391331056
def w912 : Nat := 12297923206033633006
def w913 : Nat := 17361376567555534896
def w914 : Nat := 11574427655170220256
def w915 : Nat := 187647121223406
def w916 : Nat := 18085043208441215674
def w917 : Nat := 18446727516610572336
def w918 : Nat := 264913582829616
def w919 : Nat := 6148820867675931716
def w920 : Nat := 17361376567555571904
def w921 : Nat := 18446650249003641514
def w922 : Nat := 264916816687344
def w923 : Nat := 17361376567757688012
def w924 : Nat := 18446727513174650928
def w925 : Nat := 264917018803452
def w926 : Nat := 1085086038706080972
def w927 : Nat := 280378901069772
def w928 : Nat := 12731870419232006304
def w929 : Nat := 206411833322154
def w930 : Nat := 4557361348174872576
def w931 : Nat := 14757382014147490032
def w932 : Nat := 4557417642311221248
def w933 : Nat := 3689348817925239024
def w934 : Nat := 3689573114255048448
def w935 : Nat := 3689348818177818624
def w936 : Nat := 12658210811234942890
def w937 : Nat := 14973624116224786380
def w938 : Nat := 13892479829939060940
def w939 : Nat := 18446744069666307840
def w940 : Nat := 17365599783380582400
def w941 : Nat := 1085367506153963520
def w942 : Nat := 17361658038237265920
def w943 : Nat := 264917877780720
def w944 : Nat := 18446727512315719920
def w945 : Nat := 18062530365337829290
def w946 : Nat := 18216215848686518220
def w947 : Nat := 922112900092133580
def w948 : Nat := 18446744073441181440
def w949 : Nat := 1152641124846796800
def w950 : Nat := 275951648811690
def w951 : Nat := 6148909172203520000
def w952 : Nat := 12659524728977861290
def w953 : Nat := 17361657969770561280
def w954 : Nat := 18446463697991762160
def w955 : Nat := 18446650250064734890
def w956 : Nat := 12297923206033636090
def w957 : Nat := 9838263507056380104
def w958 : Nat := 2459565876764095026
def w959 : Nat := 12297641736699248640
def w960 : Nat := 6148820866328494080
def w961 : Nat := 6148820867675934800
def w962 : Nat := 18446650248801528490
def w963 : Nat := 280379507408880
def w964 : Nat := 4042260720
def w965 : Nat := 17289301308283481838
def w966 : Nat := 4629771061704279108
def w967 : Nat := 193166154181290
def w968 : Nat := 6148826386708889600
def w969 : Nat := 18084954905075755690
def w970 : Nat := 1085366475109236480
def w971 : Nat := 11574515615022510240
def w972 : Nat := 2863333290
def w973 : Nat := 17361553520208158960
def w974 : Nat := 18446744069414606080
def w975 : Nat := 12297904149263740586
def w976 : Nat := 17361430374905819376
def w977 : Nat := 4919150444686890308
def w978 : Nat := 13889365961468866752
def w979 : Nat := 3435986892
def w980 : Nat := 12297848074170710954
def w981 : Nat := 18446744069414597376
def w982 : Nat := 17216886368671541998
def w983 : Nat := 3472539402460262448
def w984 : Nat := 18446744072850505932
def w985 : Nat := 18446744069414645760
def w986 : Nat := 5787219324604274000
def w987 : Nat := 4042326000
def w988 : Nat := 12297834880031174570
def w989 : Nat := 18446744069414588160
def w990 : Nat := 18084955248588925690
def w991 : Nat := 18446744073456845040
def w992 : Nat := 12297922840961395370
def w993 : Nat := 17361377598347735280
def w994 : Nat := 17361641477096140800
def w995 : Nat := 17361641481138340080
def w996 : Nat := 18446650613789534890
def w997 : Nat := 18446687997757541580
def w998 : Nat := 224303808040140
def w999 : Nat := 18446725308711104238
def w1000 : Nat := 75059993789508
def w1001 : Nat := 17361553175263355040
def w1002 : Nat := 14757448242492669180
def w1003 : Nat := 52983525027888
def w1004 : Nat := 14757183324867529740
def w1005 : Nat := 12297922842387480490
def w1006 : Nat := 14757451334916308940
def w1007 : Nat := 14757170955172970700
def w1008 : Nat := 17361657974064480240
def w1009 : Nat := 17361377594321142000
def w1010 : Nat := 11574427654092288240
def w1011 : Nat := 18085043209519147690
def w1012 : Nat := 11574427655439687840
def w1013 : Nat := 18085043208171748090
def w1014 : Nat := 18422818334185291690
def w1015 : Nat := 18432388629994995660
def w1016 : Nat := 57421774858223820
def w1017 : Nat := 18442521884381741040
def w1018 : Nat := 67555029244969200
def w1019 : Nat := 11574515958619873440
def w1020 : Nat := 18084954904991562490
def w1021 : Nat := 18229670572478758140
def w1022 : Nat := 868294004923173900
def w1023 : Nat := 1431633920
def w1024 : Nat := 14757395257822316680
def w1025 : Nat := 3689348814455579170
def w1026 : Nat := 1085102592486935050
def w1027 : Nat := 14757395258967588864
def w1028 : Nat := 3689348814741897216
def w1029 : Nat := 1085102592571146240

def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w1,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w1,w5,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 255020220199601034
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,128,256,512]
def s2_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,3,1]]
def s2_d_3 : List (List Nat) := [[w124,w5,w2,w4],[w1,w5,w52,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 4 [12816]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 48078937664442250
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3689348814741910323,5,[0,4,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3689348814741910323,5,[0,4,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,7,8,14,21],[0,5,6,12,20,24,29,30])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,128,256,16384,2097152]
def s3_QM : List Nat := [1,32,64,4096,1048576,16777216,536870912,1073741824]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 255 5 8 256 4311810305 1099511627775 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w1,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [2272]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 9849522676848167088
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,32,128,2048,32768]
def s4_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,0,1,3]]
def s4_d_3 : List (List Nat) := [[w39,w5,w2,w4],[w319,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 4 [12816]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 9849578751941196720
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[4,7,8,11,13,21,27],[0,3,6,17,24,25,26,29])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [16,128,256,2048,8192,2097152,134217728]
def s5_QM : List Nat := [1,8,64,131072,16777216,33554432,67108864,536870912]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 255 7 8 256 282578800148737 72057594037927935 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w1,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [1504]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 9838378026986434736
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[4,7,14,19,31],[0,3,6,10,17,18,20,29,30])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,128,16384,524288,2147483648]
def s6_QM : List Nat := [1,8,64,1024,131072,262144,1048576,536870912,1073741824]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 511 5 9 512 68853957121 35184372088831 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w1,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [2528]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 12948046500200494
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 10014469530089851642
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s8_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 646276407923050744
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,64,128,2048]
def s9_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 792082670686178046
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s10_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 772942080207620794
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,128,512,2048]
def s11_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12609145457021333244
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s12_QM : List Nat := [1,2,256,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,3,1]]
def s12_d_3 : List (List Nat) := [[w216,w5,w2,w4],[w1,w2,w52,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [12816]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9851774511022115000
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,128,2048,32768]
def s13_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 38491393836498872
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (93823560602965,3,[3,2,1],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (6148914691236517205,4,[3,2,1,4],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (281470681808895,5,[0,3,2,1],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (1095216660735,3,[0,2,1],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(723401728380766730,3,[1,3,4],false),(93823560602965,3,[3,2,1],false),(67555025218437360,3,[4,1,0],true),(6148914691236517205,4,[3,2,1,4],false),(17361641481138401520,4,[4,3,1,0],true),(1085102592571150095,4,[0,1,3,4],false),(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(281470681808895,5,[0,3,2,1],false),(868082074056920076,3,[0,3,4],false),(71777214294589695,4,[0,1,2,4],false),(1095216660735,3,[0,2,1],false)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[(3,0,3)]),(9,[]),(8,[]),(10,[]),(8,[(1,1,2)]),(11,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,7,8,9,10,11,12,15,19,23],[0,1,2,6,14,17,18,20,21,22,24,25,26,27,28,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,32,128,256,512,1024,2048,4096,32768,524288,8388608]
def s14_QM : List Nat := [1,2,4,64,16384,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 14 14 65535 12 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[3,7,10,6,5,1,4,0,11,9,2,13,8,17,14,18],[16,19,22,15,23,24,41,81,21,20,26,28,31,39,12,99],[25,27,29,30,32,33,35,36,37,38,40,42,45,46,48,55],[59,60,64,67,70,80,94,34,43,49,50,51,52,53,54,56],[57,58,61,63,65,66,68,69,75,82,90,93,98,100,157,44],[47,62,71,72,73,74,77,83,84,86,87,88,89,95,101,102],[108,128,76,78,79,85,91,92,96,97,103,104,105,106,107,109],[112,113,114,115,118,119,130,131,132,133,134,135,136,137,144,148],[167,110,111,116,117,120,121,122,123,124,125,126,127,129,138,139],[140,141,142,143,145,146,147,149,150,151,152,153,154,155,156,158],[159,160,161,162,163,164,165,166,168]]
def s14_d_2 : List (List Nat) := [[w6,w217,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w320,w39,w4,w0],[w86,w39,w19,w4],[w48,w321,w4,w0],[w45,w7,w322,w0],[w7,w141,w4,w196],[w86,w45,w7,w2],[w45,w323,w2,w0],[w217,w7,w4,w0],[w11,w6,w45,w7],[w86,w124,w17,w5],[w86,w45,w1,w19],[w1,w142,w158,w0],[w6,w217,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 1) (nx := s14_x_2) (decHints s14_P 2 [3643]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 13 = s14_d_3.length := rfl
def s14_d_4_0 : List (List Nat) := [[w7,w5,w159,w4,w0],[w7,w2,w4,w218,w0],[w39,w219,w2,w4,w0],[w45,w7,w2,w4,w0],[w39,w19,w159,w4,w0],[w48,w39,w159,w4,w0],[w39,w219,w159,w4,w0],[w259,w5,w4,w218,w0],[w39,w2,w4,w0,w83],[w39,w19,w4,w76,w0],[w39,w19,w4,w0,w16],[w39,w469,w2,w4,w0],[w39,w2,w4,w0,w125],[w84,w48,w39,w4,w0],[w48,w39,w4,w0,w16],[w39,w5,w141,w4,w0],[w39,w5,w2,w4,w92],[w6,w39,w2,w4,w31],[w39,w324,w2,w4,w0],[w86,w39,w5,w2,w4],[w321,w5,w2,w4,w0],[w39,w142,w2,w4,w0],[w39,w169,w2,w4,w0],[w39,w169,w4,w0,w16],[w220,w39,w4,w0,w16],[w11,w6,w39,w5,w4],[w1,w5,w4,w29,w16],[w7,w260,w2,w4,w0],[w7,w5,w325,w4,w0],[w45,w7,w2,w261,w0],[w7,w5,w322,w4,w0],[w45,w7,w221,w2,w0],[w7,w5,w4,w29,w16],[w7,w470,w2,w4,w0],[w7,w4,w170,w0,w16],[w7,w5,w141,w4,w0],[w7,w5,w2,w4,w92],[w45,w7,w141,w4,w0],[w45,w7,w197,w4,w0],[w45,w7,w2,w4,w92],[w45,w7,w2,w4,w196],[w45,w7,w2,w76,w0],[w45,w84,w7,w2,w0],[w45,w7,w4,w0,w16],[w11,w45,w7,w4,w0],[w45,w7,w2,w0,w9],[w6,w45,w7,w2,w0],[w86,w7,w5,w2,w4],[w323,w5,w2,w4,w0],[w7,w142,w2,w4,w0],[w11,w6,w7,w5,w4],[w7,w198,w2,w4,w0],[w1,w5,w262,w0,w16],[w124,w17,w5,w76,w0],[w86,w17,w1,w5,w4],[w86,w124,w1,w5,w2],[w45,w1,w19,w76,w0],[w320,w1,w5,w4,w0],[w86,w1,w19,w5,w4],[w45,w126,w2,w4,w0],[w126,w5,w4,w0,w16],[w84,w1,w5,w158,w0],[w326,w1,w5,w2,w4],[w1,w5,w158,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 13) (nx := s14_x_3) (decHints s14_P 36 [10049135744132560759,16963735208303179099,13446477363495533531,26030631565310393]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w1,w5,w2,w471,w158],[w326,w1,w5,w2,w158],[w48,w1,w142,w4,w0],[w1,w5,w2,w4,w92],[w327,w5,w4,w0,w16],[w1,w5,w141,w4,w92],[w1,w5,w141,w4,w196],[w472,w1,w5,w4,w0],[w1,w5,w197,w4,w92],[w1,w5,w197,w4,w196],[w1,w5,w4,w0,w473],[w1,w5,w4,w92,w16],[w11,w1,w5,w4,w92],[w1,w5,w4,w92,w474],[w475,w1,w5,w4,w92],[w45,w93,w2,w4,w0],[w6,w45,w1,w2,w31],[w86,w45,w1,w5,w2],[w1,w5,w4,w476,w0],[w217,w1,w5,w4,w0],[w11,w6,w45,w1,w5],[w11,w86,w1,w5,w4],[w86,w1,w5,w2,w160],[w477,w5,w2,w4,w0],[w478,w5,w2,w4,w0],[w479,w142,w2,w4,w0],[w480,w142,w2,w4,w0],[w1,w5,w481,w0,w16],[w482,w5,w4,w0,w16],[w1,w5,w483,w0,w16],[w11,w6,w1,w5,w160],[w11,w86,w1,w5,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 13) (nx := s14_x_3) (decHints s14_P 10 [8934011206711855964,170]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := (s14_d_4_0 ++ s14_d_4_1)
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append s14_l_4_0 s14_l_4_1)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 96 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w1,w5,w159,w4,w0],[w259,w1,w5,w4,w0],[w1,w5,w2,w4,w218,w0],[w7,w39,w5,w2,w4,w0],[w7,w39,w2,w4,w0],[w39,w5,w2,w25,w4,w0],[w39,w5,w2,w4,w222,w0],[w216,w39,w5,w2,w4,w0],[w7,w5,w2,w4,w0],[w39,w5,w2,w159,w4,w0],[w39,w5,w159,w4,w0],[w259,w39,w5,w4,w0],[w39,w5,w2,w4,w218,w0],[w484,w39,w5,w2,w4,w0],[w39,w19,w2,w4,w0],[w48,w39,w2,w4,w0],[w39,w127,w5,w2,w4,w0],[w45,w39,w5,w2,w4,w0],[w39,w2,w4,w0,w31],[w28,w39,w5,w2,w4,w0],[w28,w39,w2,w4,w0],[w39,w5,w2,w4,w76,w0],[w84,w39,w5,w2,w4,w0],[w39,w5,w2,w4,w0,w16],[w39,w5,w4,w0,w16],[w11,w39,w5,w4,w0],[w39,w5,w2,w4,w0,w9],[w6,w39,w5,w2,w4,w0],[w45,w1,w8,w2,w4,w0],[w485,w1,w5,w2,w4,w0],[w72,w1,w5,w2,w4,w0],[w1,w5,w8,w4,w0,w16],[w39,w5,w2,w4,w0],[w1,w5,w2,w4,w486,w0],[w1,w5,w2,w4,w261,w0],[w1,w5,w2,w4,w0,w29],[w7,w328,w5,w2,w4,w0],[w124,w7,w5,w2,w4,w0],[w114,w7,w5,w2,w4,w0],[w7,w1,w2,w4,w170,w0],[w45,w7,w1,w2,w4,w0],[w7,w1,w5,w4,w0,w16],[w7,w5,w2,w4,w261,w0],[w7,w221,w5,w2,w4,w0],[w7,w5,w2,w4,w0,w29],[w7,w127,w5,w2,w4,w0],[w7,w2,w4,w170,w0],[w45,w7,w5,w2,w4,w0],[w45,w7,w2,w4,w0],[w28,w7,w5,w2,w4,w0],[w7,w5,w2,w4,w76,w0],[w84,w7,w5,w2,w4,w0],[w7,w5,w2,w4,w0,w16],[w7,w5,w4,w0,w16],[w11,w7,w5,w4,w0],[w7,w5,w2,w4,w0,w9],[w6,w7,w5,w2,w4,w0],[w1,w5,w2,w4,w487,w0],[w1,w219,w5,w2,w4,w0],[w1,w219,w2,w4,w0],[w488,w1,w2,w4,w0],[w106,w1,w5,w2,w4,w0],[w1,w5,w2,w4,w262,w0],[w1,w5,w2,w262,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 96) (nx := s14_x_4) (decHints s14_P 280 [8089947090985550768,15044632428710663,12876073296491663499,13331692929252899185,8094544641801475774,1678494375089623259,1663448370193856433,10936723880092049329,2040541098359829900,11284681809313616149,912942904464223313,10803251628932960716,14034717784862717781,6129803726043656897,13970290132989523253,2122356212688082223,15072303105157804757,1220492041907862910,1102570319621787409,1967324088650125556,6287297823442597647,8193427956967781077,15640744047561543573,8518054805369456598,5336547178507892342]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w1,w489,w5,w2,w0],[w1,w5,w2,w4,w0,w70],[w124,w17,w5,w2,w4,w0],[w17,w1,w5,w4,w76,w0],[w17,w1,w5,w4,w0,w16],[w1,w490,w2,w4,w0],[w260,w1,w5,w2,w4,w0],[w260,w1,w2,w4,w0],[w1,w5,w325,w4,w0],[w491,w1,w5,w4,w0],[w114,w5,w2,w4,w222,w0],[w1,w492,w5,w2,w4,w0],[w1,w5,w4,w222,w0,w16],[w493,w1,w5,w2,w4,w0],[w1,w494,w5,w2,w4,w0],[w124,w1,w5,w2,w76,w0],[w124,w84,w1,w5,w2,w0],[w495,w1,w5,w2,w4,w0],[w1,w496,w5,w2,w4,w0],[w1,w5,w2,w4,w497,w0],[w1,w5,w2,w4,w498,w0],[w1,w5,w2,w4,w0,w83],[w45,w1,w19,w2,w4,w0],[w1,w19,w5,w4,w76,w0],[w1,w19,w5,w4,w0,w16],[w499,w5,w2,w4,w0],[w128,w5,w2,w4,w0],[w199,w1,w5,w2,w4,w0],[w126,w5,w2,w4,w0],[w500,w5,w2,w4,w0],[w1,w5,w2,w4,w158,w0],[w1,w5,w2,w158,w0],[w1,w5,w329,w2,w0],[w1,w5,w2,w4,w0,w125],[w45,w48,w1,w2,w4,w0],[w84,w48,w1,w5,w4,w0],[w48,w1,w5,w4,w0,w16],[w45,w1,w5,w2,w4,w0],[w501,w5,w2,w4,w0],[w327,w5,w2,w4,w0],[w28,w1,w2,w4,w170,w0],[w1,w5,w4,w170,w0,w16],[w502,w1,w5,w2,w4,w0],[w45,w1,w5,w141,w4,w0],[w1,w5,w141,w4,w0],[w45,w1,w5,w197,w4,w0],[w1,w5,w197,w4,w0],[w45,w1,w5,w2,w4,w92],[w1,w5,w2,w4,w0,w92],[w1,w5,w2,w4,w92],[w503,w1,w5,w2,w4,w0],[w45,w1,w5,w2,w4,w196],[w45,w1,w2,w4,w0,w31],[w28,w45,w1,w2,w4,w0],[w45,w1,w5,w2,w76,w0],[w45,w84,w1,w5,w2,w0],[w45,w1,w5,w4,w0,w16],[w11,w45,w1,w5,w4,w0],[w45,w1,w5,w2,w0,w9],[w6,w45,w1,w5,w2,w0],[w504,w5,w2,w4,w0],[w505,w5,w2,w4,w0],[w1,w5,w506,w4,w0],[w1,w507,w5,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 96) (nx := s14_x_4) (decHints s14_P 256 [15574655089963972995,3841863643646889352,15025509783131851696,248542984328725856,5165685148397664467,12358433554824928610,243887086532689968,4972027083532398899,4689497456388657396,1232068212560100623,8583730182677836968,14605725142518402989,1801492628230681696,1104461071030375761,17112553771260572830,1224732679034041062,17501546838089483385,3458074325208346400,14695805372082864891,15335813550046126863,7066979110839657209,1094110062950022447,80991594799567350,1267233422087530515,33098]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w508,w5,w2,w4,w0],[w93,w5,w2,w4,w0],[w6,w1,w5,w2,w4,w31],[w509,w1,w5,w2,w4,w0],[w1,w5,w2,w4,w510,w0],[w1,w324,w5,w2,w4,w0],[w11,w1,w5,w4,w76,w0],[w86,w1,w5,w2,w4,w0],[w86,w1,w5,w2,w4],[w511,w5,w2,w4,w0],[w512,w5,w2,w4,w0],[w1,w513,w2,w4,w0],[w1,w142,w5,w2,w4,w0],[w1,w142,w2,w4,w0],[w1,w169,w5,w2,w4,w0],[w11,w1,w5,w4,w16],[w171,w1,w5,w4,w0,w16],[w1,w169,w5,w4,w0,w16],[w220,w1,w5,w4,w0,w16],[w1,w5,w2,w4,w160,w0],[w1,w5,w2,w160,w0],[w1,w5,w2,w330,w0],[w11,w1,w5,w4,w160,w0],[w11,w1,w5,w160,w0],[w11,w1,w5,w330,w0],[w11,w6,w1,w5,w4],[w1,w198,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 96) (nx := s14_x_4) (decHints s14_P 171 [1946101510049169456,14017960390442470583,12439539638501925924,11998148026516334351,7523090774095209007,13560503533964635911,12493055679148746767,7672201116406298246,17051542236646121791,4326632425432457739,11855871809697226660,5279473041149247668,12990989314431370251,7262794065710127680,1295441838922179887,213149967]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ (s14_d_5_1 ++ s14_d_5_2))
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append s14_l_5_0 (LevelN_append s14_l_5_1 s14_l_5_2))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 155 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[w39,w1,w5,w2,w4,w0],[w39,w5,w2,w4,w0],[w1,w5,w8,w2,w4,w0],[w514,w1,w5,w2,w4,w0],[w7,w1,w5,w2,w4,w0],[w7,w5,w2,w4,w0],[w515,w1,w5,w2,w4,w0],[w1,w5,w2,w25,w4,w0],[w516,w1,w5,w2,w4,w0],[w17,w1,w5,w2,w4,w0],[w328,w1,w5,w2,w4,w0],[w1,w5,w2,w4,w222,w0],[w124,w1,w5,w2,w4,w0],[w216,w1,w5,w2,w4,w0],[w1,w5,w2,w4,w0,w22],[w114,w1,w5,w2,w4,w0],[w1,w19,w5,w2,w4,w0],[w1,w5,w2,w52,w4,w0],[w26,w1,w5,w2,w4,w0],[w48,w1,w5,w2,w4,w0],[w1,w127,w5,w2,w4,w0],[w1,w5,w2,w4,w170,w0],[w45,w1,w5,w2,w4,w0],[w223,w1,w5,w2,w4,w0],[w1,w5,w2,w4,w0,w31],[w28,w1,w5,w2,w4,w0],[w1,w5,w129,w2,w4,w0],[w1,w5,w2,w4,w76,w0],[w319,w1,w5,w2,w4,w0],[w84,w1,w5,w2,w4,w0],[w1,w5,w2,w4,w0,w16],[w1,w5,w4,w0,w16],[w11,w1,w5,w2,w4,w0],[w11,w1,w5,w4,w0],[w1,w5,w2,w4,w0,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 155) (nx := s14_x_5) (decHints s14_P 1123 [12721331957120643072,338526440381556741,8597460590424789099,10424596219877831141,1209586281266262108,12437839436896304153,14550246787206910413,8877492137294284114,3620282236735115520,433193081653503007,8142510347455373060,4410209514942715153,8143435199309337219,1221349817175757683,3263750135717241075,6986016452678742899,17802567792496570803,1114595931129491809,17415906909144878969,17307491766380502464,504474008588288113,9365063020902050629,7448964912756527603,72060690493580167,1972554596549383,8283016955702753124,10536504652852312863,16209804476112175875,11744577491366387204,5922499540281325056,13282620120352411680,1364642493802493758,17519011281975329075,289932622031749810,9223562252618171683,17515399581256392453,4445669323234829090,2459003137319141424,167539609870406453,16352641031582257186,16285579404672770176,4690014611694617345,17948042039130603807,1195161735661825825,7052989976626085679,149728339379709585,10550008035157491763,3620666541921800521,4562974440967847681,13939229425377706260,4559119553200943383,4577302928372823030,1765736557170681416,7859360867562863242,9302630268927495952,4583045256992518881,17620337047490204184,1289424588845151924,2735425594947794162,17735018046840183842,18176444499117817633,5698443654717128659,2167461779433533698,1203166325347800566,17366189956340919826,1309209490588107637,6850400884171555554,6882738564723048745,9292559546144285434,218303507114228031,4774011738529042755,142649985144759368,1972528234170888240,4369692645059232790,229733470362296870,5150187928760389908,7198427174314198164,17397230568003270128,10447438956156184102,7513779063056460760,16210255650893117451,1400465511215476784,2459844061531105814,10181884349788628584,11848801646515974389,17754719281338382911,3472823051603796582,9725364258758267907,10684636704613529668,2530781238487479369,18045722810974161442,3193670004548613302,10426363606452991831,13907047844501688399,3391405472458223701,584949129783026198]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w6,w1,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 155) (nx := s14_x_5) (decHints s14_P 33 [2469772319989957424,2544292963544841000,2371447892514]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := (s14_d_6_0 ++ s14_d_6_1)
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append s14_l_6_0 s14_l_6_1)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 36 = s14_d_6.length := rfl
def s14_d_7 : List (List Nat) := [[w1,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 36) (nx := s14_x_6) (decHints s14_P 44 [15846877684427361083,13889784027611372411,14752892620596087847,15928594148669440732,15263302902943138290,46]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 776882790012029640
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,1,3]]
def s15_d_3 : List (List Nat) := [[w45,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 4 [12816]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9847948107477348512
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,25,27),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[5,12,14,15,17,27,31],[1,4,6,8,11,25,26,28,29])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,4096,16384,32768,131072,134217728,2147483648]
def s16_QM : List Nat := [2,16,64,256,2048,33554432,67108864,268435456,536870912]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w1,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1504]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 9262356915991249034
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,8,128,32768]
def s17_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 985755124203658
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,5,[4,3,2,1],true) := mkSlice (w := 1) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,4,1,3],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,5,[4,3,2,1],true),(281470681808895,4,[0,1,2,3],false),(71777214294589695,5,[0,1,2,4],false),(1085102592571150095,4,[0,4,1,3],false)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,0,3)]),(2,[(1,1,2)]),(0,[(3,0,3)]),(3,[]),(0,[(1,1,2)]),(2,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,7,15,16],[0,2,5,9,11,13,14,18,19,20,24,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,128,32768,65536]
def s18_QM : List Nat := [1,4,32,512,2048,8192,16384,262144,524288,1048576,16777216,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 8 8 4095 5 12 4096 281543712968705 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,7,5,8,1,9,10,11,12,2,6,13,14,3,4]]
def s18_d_3 : List (List Nat) := [[w114,w5,w76,w16],[w114,w220,w2,w4],[w1,w169,w76,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 3 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w114,w5,w2,w4,w31],[w114,w5,w2,w76,w0],[w114,w5,w2,w4,w16],[w26,w1,w5,w76,w0],[w1,w5,w76,w0,w16],[w1,w169,w2,w4,w0],[w220,w1,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 3) (nx := s18_x_3) (decHints s18_P 7 [90583891]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 7 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w114,w5,w2,w4,w0],[w1,w5,w2,w52,w4,w0],[w26,w1,w5,w2,w4,w0],[w1,w5,w2,w4,w0,w31],[w28,w1,w5,w2,w4,w0],[w1,w5,w2,w76,w0],[w1,w5,w2,w4,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 7) (nx := s18_x_4) (decHints s18_P 28 [4266926765673628416,9345169510001433250]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 7 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w1,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 7) (nx := s18_x_5) (decHints s18_P 26 [5220830932384103904,135462148084140817]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 12306273760625339080
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s19_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w1,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12297862221792987272
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,4,[0,1,3,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[3,14,17,31],[1,2,6,12,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16384,131072,2147483648]
def s20_QM : List Nat := [2,4,64,4096,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 31 4 5 32 33825 1048575 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w1,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 12144141846129977514
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[1,5,11,13,19,29],[0,2,9,10,17,21])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,32,2048,8192,524288,536870912]
def s21_QM : List Nat := [1,4,512,1024,131072,2097152]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 63 6 6 64 1090785345 68719476735 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_4 : List (List Nat) := [[w1,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 9259550962316511370
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,7,11,31],[0,5,6,9,17,27,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [2,128,2048,2147483648]
def s22_QM : List Nat := [1,32,64,512,131072,134217728,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 127 4 7 128 2113665 268435455 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_4 : List (List Nat) := [[w1,w5,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12297899018394794752
def s23_R : List Nat := [0,1,2,3,4,5]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,10,14),(3,0,8),(4,0,16),(5,8,40)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (4294967295,6,[3,0,1,4,2],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,6,[0,5,3,4,2],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (17361641481138401520,6,[0,5,3,1,4],false) := mkSlice (w := 4) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (18374966859414961920,8,[4,2,1,5,0],true) := mkSlice (w := 8) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (14757395258967641292,6,[0,5,3,2,4],false) := mkSlice (w := 2) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (6148914691236517205,7,[3,2,1,5,4],false) := mkSlice (w := 0) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (18446744069414584320,5,[0,3,1,2,4],false) := mkSlice (w := 32) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (281470681808895,5,[3,0,2,1,5],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (71777214294589695,5,[4,0,5,1,2],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(4294967295,6,[3,0,1,4,2],false),(3689348814741910323,6,[0,5,3,4,2],false),(17361641481138401520,6,[0,5,3,1,4],false),(18374966859414961920,8,[4,2,1,5,0],true),(14757395258967641292,6,[0,5,3,2,4],false),(6148914691236517205,7,[3,2,1,5,4],false),(18446744069414584320,5,[0,3,1,2,4],false),(281470681808895,5,[3,0,2,1,5],false),(71777214294589695,5,[4,0,5,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[(0,3,4),(1,2,3)]),(1,[(3,1,4),(3,0,1)]),(0,[(3,1,2),(1,0,3)]),(0,[(2,0,3),(3,1,2)]),(2,[(3,0,3),(3,5,1)]),(0,[(3,1,2),(1,5,4)]),(0,[(1,1,4),(3,5,2)]),(3,[(0,0,4),(3,5,2)]),(4,[]),(4,[(2,0,1)]),(0,[]),(1,[(0,3,4)]),(5,[(2,1,3),(1,5,2)]),(1,[(2,3,4)]),(1,[(1,1,4)]),(1,[(2,2,3)]),(3,[(2,2,4)]),(1,[]),(1,[(3,1,4)]),(0,[(1,1,2)]),(4,[(0,0,1)]),(5,[(0,1,4),(1,5,3)]),(2,[(0,0,1),(2,1,3)]),(2,[(2,2,4)]),(2,[(3,0,3)]),(5,[(1,2,3)]),(6,[(0,2,3)]),(4,[(3,1,3)]),(2,[(3,0,1)]),(4,[(0,1,4),(3,5,3)]),(4,[(3,1,4)]),(4,[(0,1,4)]),(0,[(2,2,4)]),(3,[(0,0,3),(3,5,1)]),(3,[(2,2,4),(1,2,4)]),(3,[(1,2,4)]),(4,[(2,2,4)]),(5,[(0,1,4),(3,5,2)]),(5,[(3,1,2),(1,5,3)]),(2,[(1,0,3)]),(5,[]),(4,[(1,2,4)]),(2,[(2,3,4)]),(2,[(2,3,4),(3,5,1)]),(2,[(0,1,3)]),(5,[(0,3,4),(3,5,2)]),(6,[]),(5,[(2,0,4)]),(3,[]),(3,[(1,2,4),(0,5,0)]),(5,[(0,2,4),(3,5,0)]),(5,[(2,2,4),(1,5,3)]),(0,[(2,0,3)]),(2,[]),(3,[(1,2,4),(1,0,2)]),(5,[(2,1,3),(3,5,2)]),(4,[(0,1,3)]),(3,[(1,2,4),(0,0,1)]),(3,[(2,2,4),(0,0,1)]),(3,[(1,2,4),(2,0,1)]),(3,[(3,0,1),(1,2,4)]),(3,[(1,2,4),(1,5,0)]),(3,[(1,2,4),(1,0,1)]),(3,[(1,2,4),(1,0,3)]),(3,[(1,2,4),(3,0,3)]),(3,[(1,2,4),(2,0,3)]),(3,[(1,2,4),(0,0,3)]),(5,[(0,3,4),(3,5,1)]),(3,[(2,2,4),(2,0,3)]),(5,[(0,1,4),(1,5,2)]),(5,[(0,3,4),(1,5,2)]),(5,[(1,2,4),(0,5,1)]),(5,[(2,0,4),(1,2,4)]),(3,[(2,2,4),(1,5,0)]),(5,[(3,2,4),(3,5,0)]),(3,[(2,2,4),(3,5,0)]),(3,[(3,0,1)]),(3,[(0,0,2),(2,5,4)]),(7,[]),(5,[(2,0,4),(3,2,4)]),(5,[(2,1,2),(1,2,3)]),(5,[(1,2,4),(1,2,3)]),(5,[(1,2,3),(3,2,3)]),(5,[(2,0,4),(1,2,3)]),(3,[(2,2,4),(1,5,3)]),(1,[(3,0,1)]),(5,[(3,2,3),(1,1,2)]),(0,[(1,2,4)]),(3,[(2,2,4),(3,5,3)]),(5,[(2,0,4),(3,2,3)]),(3,[(2,2,4),(2,3,4)]),(2,[(1,3,4)]),(5,[(1,2,4),(2,5,1)]),(1,[(1,2,3)]),(2,[(2,1,3)]),(5,[(3,2,3),(3,5,1)]),(5,[(3,2,3)]),(0,[(1,1,4)]),(3,[(2,2,4),(3,0,2)]),(3,[(3,0,1),(2,2,4)]),(3,[(2,2,4),(0,5,0)]),(5,[(2,2,3)]),(1,[(0,0,1)]),(5,[(3,2,3),(1,5,1)]),(5,[(1,1,3)]),(5,[(0,1,3)]),(5,[(1,3,4)]),(5,[(0,3,4)]),(5,[(0,1,4),(3,5,0)]),(3,[(2,2,4),(2,0,1)]),(5,[(3,1,4),(3,5,0)]),(5,[(2,1,3)]),(3,[(2,2,4),(2,5,0)]),(3,[(2,2,4),(1,0,1)]),(3,[(2,2,4),(1,0,3)]),(3,[(2,2,4),(3,0,3)]),(3,[(2,2,4),(0,0,3)]),(5,[(3,3,4)]),(5,[(3,3,4),(3,5,0)]),(2,[(0,0,1)]),(0,[(2,1,4)]),(3,[(2,1,3),(1,5,4)]),(3,[(1,1,4),(2,5,0)]),(3,[(1,1,4),(0,0,1)]),(2,[(1,2,4)]),(8,[]),(3,[(1,1,4),(0,5,0)]),(5,[(0,3,4),(1,5,1)]),(5,[(2,0,4),(1,1,4)]),(3,[(2,1,4),(1,5,0)]),(3,[(2,1,4),(0,0,1)]),(3,[(2,1,4),(0,5,0)]),(5,[(2,0,4),(3,1,4)]),(3,[(2,0,1),(2,1,4)]),(3,[(2,0,4)]),(3,[(3,1,2),(1,5,3)]),(3,[(3,1,2),(3,5,3)]),(3,[(1,0,2),(0,5,1)]),(3,[(1,0,2),(2,5,1)]),(3,[(3,0,2),(1,5,3)]),(3,[(3,0,2),(3,5,3)]),(3,[(1,2,3),(2,5,4)]),(3,[(3,2,3),(1,5,1)]),(3,[(3,2,3),(3,5,1)]),(3,[(2,1,3),(1,5,2)]),(3,[(2,1,3),(3,5,2)]),(3,[(3,1,3),(1,5,2)]),(3,[(3,1,3),(3,5,2)]),(3,[(2,0,4),(3,0,4)]),(3,[(1,0,4),(0,0,4)]),(3,[(2,0,3),(1,3,4)]),(3,[(0,0,3),(1,3,4)]),(5,[(0,3,4),(3,5,0)]),(5,[(2,0,4),(1,3,4)]),(3,[(2,3,4),(0,5,0)]),(5,[(3,3,4),(2,0,4)]),(0,[(1,0,3)]),(5,[(0,1,2),(1,2,3)]),(3,[(0,1,2),(0,0,1)]),(3,[(2,0,1),(0,1,2)]),(3,[(1,1,2),(2,5,0)]),(3,[(1,1,2),(1,0,2)]),(3,[(1,1,2),(0,5,0)]),(3,[(3,1,2),(1,5,0)]),(3,[(0,0,1),(3,1,2)]),(3,[(3,1,2),(3,5,0)]),(3,[(3,1,2),(3,0,2)]),(5,[(0,2,4),(3,5,1)]),(3,[(0,0,2)]),(3,[(0,0,2),(3,0,2)]),(5,[(2,2,4),(1,2,3)]),(3,[(2,0,2)]),(3,[(2,0,2),(1,0,2)]),(3,[(1,2,3),(1,0,2)]),(3,[(2,0,3),(1,2,3)]),(3,[(0,0,3),(1,2,3)]),(3,[(2,2,3),(3,0,2)]),(3,[(3,2,3),(1,5,0)]),(4,[(3,1,3),(3,5,0)]),(3,[(3,2,3),(3,5,0)]),(3,[(0,0,1),(1,5,2)]),(3,[(0,0,1),(3,5,2)]),(2,[(2,3,4),(1,5,0)]),(3,[(0,0,1)]),(3,[(3,0,1),(0,0,1)]),(3,[(0,0,1),(1,0,1)]),(3,[(2,0,1),(3,0,1)]),(3,[(2,1,3),(1,5,0)]),(3,[(1,1,3),(3,0,1)]),(3,[(2,1,3),(3,0,1)]),(3,[(2,0,1)]),(3,[(2,0,1),(1,0,1)]),(3,[(3,0,3),(0,0,1)]),(3,[(1,1,3),(1,0,1)]),(3,[(1,1,3),(0,5,0)]),(3,[(1,1,3),(2,5,0)]),(3,[(2,1,3),(3,5,4)]),(0,[(1,2,4),(2,5,1)]),(3,[(2,1,3),(0,5,0)]),(3,[(2,1,3),(1,0,1)]),(3,[(3,1,3),(1,5,0)]),(3,[(3,1,3),(3,5,0)]),(3,[(3,0,4)]),(3,[(3,0,3)]),(3,[(2,0,3),(1,0,3)]),(3,[(0,0,3),(3,0,3)]),(3,[(2,0,3),(3,0,3)]),(3,[(0,0,3),(1,0,3)]),(3,[(0,0,3),(1,5,2)]),(3,[(0,0,3),(3,5,2)]),(3,[(0,0,3),(1,5,1)]),(3,[(1,0,1)]),(5,[(0,1,2)]),(3,[(1,2,4),(0,1,2)]),(5,[(3,1,2)]),(3,[(1,2,4),(3,1,2)]),(5,[(0,2,4)]),(3,[(1,2,4),(0,0,2)]),(5,[(2,2,4)]),(3,[(1,2,4),(3,0,2)]),(5,[(0,2,3)]),(3,[(1,2,4),(0,2,3)]),(3,[(1,2,4),(2,2,3)]),(3,[(1,2,4),(0,5,1)]),(3,[(1,2,4),(2,5,0)]),(3,[(1,2,4),(2,5,3)]),(3,[(1,2,4),(2,5,1)]),(3,[(1,2,4),(0,5,3)]),(5,[(0,1,4)]),(5,[(2,1,4)]),(5,[(3,1,4)]),(5,[(1,1,4)]),(3,[(1,2,4),(0,1,3)]),(5,[(3,1,3)]),(3,[(1,2,4),(1,1,3)]),(3,[(1,2,4),(2,1,3)]),(3,[(1,2,4),(3,1,3)]),(5,[(2,3,4)]),(5,[(2,1,2)]),(3,[(2,2,4),(3,5,1)]),(5,[(1,2,4)]),(5,[(3,2,4)]),(3,[(1,1,2),(2,2,4)]),(5,[(1,1,2)]),(3,[(2,2,4),(2,1,2)]),(3,[(2,2,4),(1,0,2)]),(3,[(2,2,4),(2,0,2)]),(3,[(1,2,3),(2,2,4)]),(3,[(2,2,4),(3,2,3)]),(3,[(2,2,4),(1,5,1)]),(3,[(2,2,4),(0,1,3)]),(3,[(2,2,4),(1,1,3)]),(3,[(2,2,4),(2,1,3)]),(3,[(2,2,4),(3,1,3)]),(3,[(2,3,4),(1,1,4)]),(3,[(1,1,4)]),(3,[(2,1,3),(1,1,4)]),(3,[(1,1,4),(2,5,3)]),(3,[(2,1,4)]),(3,[(3,0,1),(2,5,4)]),(3,[(2,1,4),(3,5,0)]),(3,[(2,1,4),(1,5,3)]),(3,[(2,1,3),(2,5,4)]),(3,[(3,0,1),(2,1,4)]),(3,[(1,1,3),(2,1,4)]),(3,[(2,1,3),(2,1,4)]),(3,[(2,0,4),(1,0,4)]),(3,[(1,0,4)]),(3,[(0,0,1),(1,0,4)]),(3,[(3,0,1),(1,0,4)]),(3,[(1,0,4),(0,5,1)]),(3,[(1,0,4),(1,0,3)]),(3,[(2,0,3),(1,0,4)]),(3,[(1,0,4),(1,5,3)]),(3,[(1,0,4),(2,5,3)]),(3,[(2,0,4),(1,5,2)]),(3,[(2,0,4),(3,5,2)]),(3,[(2,0,4),(1,5,1)]),(3,[(2,0,4),(3,5,1)]),(3,[(2,0,4),(1,5,3)]),(3,[(2,0,4),(3,5,3)]),(3,[(0,1,2)]),(3,[(1,1,2)]),(3,[(3,1,2)]),(3,[(2,1,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(3,[(0,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)]),(3,[(3,0,1),(2,0,4)]),(3,[(0,1,3)]),(3,[(1,1,3)]),(3,[(2,1,3)]),(3,[(3,1,3)]),(3,[(0,0,4)]),(3,[(1,0,3)]),(3,[(2,0,4),(1,0,3)]),(3,[(1,3,4)]),(3,[(0,0,1),(1,3,4)]),(3,[(3,0,1),(1,3,4)]),(3,[(0,1,3),(1,3,4)]),(3,[(2,1,3),(1,3,4)]),(3,[(1,3,4),(0,5,1)]),(3,[(2,3,4)]),(3,[(1,3,4),(2,5,0)]),(3,[(2,3,4),(3,5,1)]),(3,[(2,3,4),(1,5,0)]),(3,[(2,3,4),(3,5,0)]),(3,[(2,3,4),(0,0,1)]),(3,[(3,0,1),(2,3,4)]),(3,[(2,1,3),(2,3,4)]),(3,[(2,3,4),(2,0,3)]),(3,[(0,1,2),(1,5,4)]),(3,[(0,1,2),(1,5,0)]),(5,[(0,1,2),(1,5,3)]),(3,[(0,1,2),(1,5,3)]),(3,[(1,2,3),(0,1,2)]),(3,[(3,0,1),(0,1,2)]),(3,[(1,1,3),(0,1,2)]),(3,[(2,1,3),(0,1,2)]),(3,[(1,1,2),(2,5,4)]),(3,[(1,1,2),(3,0,2)]),(3,[(1,1,2),(0,2,3)]),(3,[(1,1,2),(2,5,3)]),(3,[(3,1,2),(1,5,4)]),(5,[(3,1,2),(1,5,4)]),(5,[(3,1,2),(3,5,4)]),(5,[(3,1,2),(3,5,3)]),(3,[(3,1,2),(1,0,2)]),(3,[(3,1,2),(3,2,3)]),(5,[(3,1,2),(3,2,3)]),(3,[(2,1,3),(3,1,2)]),(3,[(2,1,2),(1,5,4)]),(3,[(2,1,2),(1,5,0)]),(3,[(2,1,2),(1,5,3)]),(3,[(2,2,3),(2,1,2)]),(3,[(2,1,2),(0,0,1)]),(3,[(3,0,1),(2,1,2)]),(3,[(0,0,2),(1,5,4)]),(3,[(0,0,2),(3,5,1)]),(5,[(0,2,4),(1,5,3)]),(3,[(0,0,2),(1,5,3)]),(3,[(0,0,2),(1,0,2)]),(3,[(3,0,1),(0,0,2)]),(3,[(0,0,2),(1,0,3)]),(3,[(1,0,2),(2,5,4)]),(3,[(2,2,3),(1,0,2)]),(3,[(0,0,1),(1,0,2)]),(3,[(3,0,1),(1,0,2)]),(3,[(1,0,2),(2,5,3)]),(3,[(3,0,2),(1,5,4)]),(3,[(3,0,2),(3,5,1)]),(5,[(2,2,4),(3,5,3)]),(3,[(2,0,2),(3,0,2)]),(3,[(1,2,3),(3,0,2)]),(3,[(3,0,2),(0,0,1)]),(3,[(3,0,2),(3,0,1)]),(3,[(3,0,2),(1,0,3)]),(3,[(2,0,3),(3,0,2)]),(3,[(2,0,2),(1,5,4)]),(3,[(2,0,2),(3,5,1)]),(3,[(2,0,2),(1,5,3)]),(3,[(3,0,1),(2,0,2)]),(3,[(0,2,3),(1,5,4)]),(3,[(0,2,3),(3,5,1)]),(3,[(0,2,3),(1,5,0)]),(3,[(0,2,3),(0,0,1)]),(3,[(3,0,1),(0,2,3)]),(3,[(0,0,1),(1,2,3)]),(3,[(3,0,1),(1,2,3)]),(3,[(0,1,3),(1,2,3)]),(3,[(2,1,3),(1,2,3)]),(3,[(1,2,3),(0,5,1)]),(3,[(1,2,3),(0,5,0)]),(3,[(1,2,3),(2,5,0)]),(3,[(2,2,3),(1,5,4)]),(3,[(2,2,3),(3,5,1)]),(3,[(2,2,3),(1,5,0)]),(3,[(2,2,3),(3,5,0)]),(3,[(2,2,3),(0,0,1)]),(3,[(2,2,3),(3,0,1)]),(3,[(3,2,3),(1,5,4)]),(5,[(3,2,3),(1,5,4)]),(5,[(3,2,3),(3,5,4)]),(3,[(3,2,3),(0,0,1)]),(3,[(3,0,1),(3,2,3)]),(3,[(2,1,3),(3,2,3)]),(3,[(3,2,3),(2,0,3)]),(3,[(0,0,1),(1,5,4)]),(3,[(0,0,1),(1,5,3)]),(3,[(1,0,3),(0,5,1)]),(3,[(2,0,3),(3,5,1)]),(3,[(0,0,1),(3,5,3)]),(3,[(0,0,1),(0,1,3)]),(3,[(2,1,3),(0,0,1)]),(3,[(0,0,1),(1,0,3)]),(3,[(1,0,1),(2,5,4)]),(3,[(1,0,1),(2,5,3)]),(3,[(3,0,1),(1,5,4)]),(3,[(3,0,1),(0,5,2)]),(3,[(3,0,1),(1,5,2)]),(3,[(3,0,1),(2,5,2)]),(3,[(3,0,1),(3,5,2)]),(3,[(3,0,1),(0,5,3)]),(3,[(3,0,1),(1,5,3)]),(3,[(3,0,1),(2,5,3)]),(3,[(3,0,1),(3,5,3)]),(3,[(3,0,1),(0,1,3)]),(3,[(3,0,1),(0,0,3)]),(3,[(3,0,1),(1,0,3)]),(3,[(2,0,3),(3,0,1)]),(3,[(3,0,1),(3,0,3)]),(3,[(2,0,1),(1,5,4)]),(3,[(2,0,1),(1,5,3)]),(3,[(0,1,3),(1,5,4)]),(3,[(0,1,3),(1,5,0)]),(3,[(1,1,3),(2,5,4)]),(3,[(2,1,3),(3,5,0)]),(3,[(3,1,3),(1,5,4)]),(5,[(3,1,3),(1,5,2)]),(5,[(3,1,3),(3,5,2)]),(5,[(3,1,3),(1,5,4)]),(5,[(3,1,3),(3,5,4)]),(3,[(0,0,3)]),(3,[(2,0,3)]),(3,[(0,0,3),(1,5,4)]),(3,[(1,0,3),(2,5,4)]),(3,[(2,0,3),(1,5,4)]),(3,[(2,0,3),(1,5,2)]),(3,[(2,0,3),(3,5,2)]),(3,[(2,0,3),(1,5,1)]),(3,[(3,0,3),(1,5,4)]),(3,[(3,0,3),(3,5,1)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[8,11,12,13,14,15,16,17,19,24,25,27,41,43,45,46,49,51,53,55,57,61,63],[0,1,2,3,4,5,6,7,10,18,20,21,23,26,28,29,30,31,32,33,35,37,38,39,40,42,44,48,50,52,54,56,60,62])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [256,2048,4096,8192,16384,32768,65536,131072,524288,16777216,33554432,134217728,2199023255552,8796093022208,35184372088832,70368744177664,562949953421312,2251799813685248,9007199254740992,36028797018963968,144115188075855872,2305843009213693952,9223372036854775808]
def s23_QM : List Nat := [1,2,4,8,16,32,64,128,1024,262144,1048576,2097152,8388608,67108864,268435456,536870912,1073741824,2147483648,4294967296,8589934592,34359738368,137438953472,274877906944,549755813888,1099511627776,4398046511104,17592186044416,281474976710656,1125899906842624,4503599627370496,18014398509481984,72057594037927936,1152921504606846976,4611686018427387904]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 436 436 17179869183 23 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,3]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[18,9,54,11,41,79,47,126,49,0,37,48,16,24,53,20],[17,36,26,12,25,112,40,97,86,19,28,230,33,77,229,85],[29,184,32,118,31,107,122,106,89,92,13,232,427,14,98,5],[268,298,105,238,295,108,135,204,259,95,287,56,88,212,231,27],[138,286,2,172,181,182,4,15,142,191,241,169,300,436,285,43],[140,144,426,30,34,57,213,219,282,283,284,290,293,239,256,291],[296,306,10,70,91,289,294,443,35,38,68,136,139,145,146,234],[242,288,1,441,39,59,217,442,58,141,437,438,6,440,72,96],[109,445,446,540,45,102,190,444,447,538,76,244,439,448,449,454],[119,131,188,221,453,457,466,470,517,137,143,147,148,209,210,211],[3,456,464,468,477,524,74,75,84,100,1060,159,215,450,478,487],[492,521,526,548,52,61,71,81,82,647,648,721,111,165,185,452],[455,458,460,462,465,467,469,471,490,491,502,507,520,522,525,528],[529,536,562,46,51,585,645,689,737,841,897,933,124,7,451,459],[472,473,475,479,489,22,493,495,496,497,498,499,511,516,519,523],[533,537,542,544,545,553,558,561,563,564,566,66,69,571,587,604],[641,642,643,651,654,663,698,702,715,716,747]]
def s23_d_2 : List (List Nat) := [[w172,w263,w0],[w172,w4,w264]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 2 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w173,w14,w4,w0],[w143,w14,w4,w29],[w11,w53,w15,w9],[w53,w15,w4,w161],[w10,w14,w263,w0],[w10,w14,w4,w264],[w224,w172,w4,w0],[w6,w14,w19,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 2) (nx := s23_x_2) (decHints s23_P 4 [268221243716127]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 8 = s23_d_3.length := rfl
def s23_d_4_0 : List (List Nat) := [[w60,w331,w2,w4,w0],[w60,w107,w2,w4,w0],[w1,w2,w4,w0,w517],[w518,w1,w8,w2,w0],[w97,w332,w1,w2,w3],[w64,w8,w13,w9,w3],[w14,w62,w4,w0,w3],[w6,w14,w2,w29,w3],[w265,w24,w4,w0,w12],[w1,w41,w0,w9,w12],[w6,w1,w41,w0,w12],[w1,w2,w98,w9,w12],[w143,w14,w5,w4,w0],[w1,w24,w0,w9,w12],[w6,w1,w24,w0,w12],[w6,w1,w162,w0,w12],[w6,w1,w2,w333,w12],[w53,w14,w2,w4,w0],[w174,w14,w2,w4,w0],[w173,w1,w4,w0,w21],[w27,w108,w77,w4,w0],[w11,w1,w27,w77,w9],[w14,w61,w130,w4,w0],[w1,w61,w4,w161,w12],[w11,w1,w61,w9,w12],[w265,w62,w4,w0,w12],[w6,w265,w2,w29,w12],[w14,w62,w4,w0,w12],[w6,w14,w2,w29,w12],[w14,w2,w4,w144,w29],[w23,w1,w2,w29,w12],[w6,w1,w62,w29,w12],[w1,w62,w0,w9,w12],[w6,w1,w62,w0,w12],[w6,w115,w1,w29,w12],[w1,w266,w4,w0,w12],[w143,w1,w4,w29,w12],[w225,w1,w2,w29,w12],[w7,w1,w519,w0,w3],[w65,w108,w4,w0,w12],[w65,w57,w4,w0,w12],[w65,w1,w0,w9,w12],[w6,w65,w1,w0,w12],[w1,w2,w175,w9,w12],[w143,w7,w15,w4,w0],[w173,w1,w4,w0,w12],[w143,w7,w14,w4,w0],[w6,w1,w266,w0,w12],[w6,w1,w2,w520,w12],[w65,w7,w131,w4,w0],[w53,w108,w4,w0,w3],[w65,w7,w267,w4,w0],[w53,w27,w108,w4,w0],[w334,w15,w2,w4,w0],[w53,w15,w4,w0,w16],[w11,w53,w15,w4,w0],[w10,w11,w7,w15,w9],[w53,w200,w2,w4,w0],[w53,w172,w2,w4,w0],[w53,w15,w129,w4,w0],[w84,w53,w15,w4,w0],[w53,w15,w2,w0,w9],[w6,w53,w15,w2,w0],[w6,w7,w15,w2,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_0 : LevelN true s23_T 4 s23_d_4_0 := levelStep_fast (nl := 8) (nx := s23_x_3) (decHints s23_P 19 [17581841237493621241,17578147140472903439,1581131826813947213,79]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_1 : List (List Nat) := [[w10,w7,w15,w4,w161],[w173,w7,w15,w4,w0],[w11,w1,w74,w9,w3],[w332,w1,w2,w74,w3],[w1,w74,w4,w161,w3],[w11,w53,w1,w9,w3],[w53,w1,w4,w161,w3],[w79,w2,w4,w0,w116],[w6,w15,w5,w25,w44],[w226,w1,w50,w9,w3],[w117,w13,w25,w9,w3],[w10,w14,w87,w4,w0],[w10,w14,w4,w0,w83],[w14,w263,w2,w0,w3],[w14,w2,w4,w264,w3],[w10,w224,w14,w4,w0],[w10,w268,w14,w4,w0],[w14,w19,w13,w9,w3],[w14,w172,w19,w4,w0],[w14,w19,w4,w44,w0],[w10,w14,w19,w0,w9],[w10,w6,w14,w19,w0],[w30,w14,w19,w4,w0],[w163,w1,w13,w9,w3],[w6,w1,w19,w44,w21],[w60,w24,w4,w0,w3],[w30,w60,w5,w4,w0],[w1,w41,w0,w9,w32],[w6,w1,w41,w0,w32],[w1,w2,w98,w9,w32],[w176,w24,w4,w0,w32],[w60,w335,w4,w0,w32],[w60,w521,w2,w0,w32],[w60,w2,w4,w522,w32],[w60,w24,w4,w0,w32],[w60,w2,w4,w0,w336],[w1,w24,w0,w9,w32],[w6,w1,w24,w0,w32],[w6,w1,w162,w0,w32],[w6,w1,w2,w333,w32],[w26,w1,w227,w9,w3],[w14,w523,w4,w0,w3],[w14,w524,w2,w0,w3],[w269,w14,w2,w4,w0],[w20,w28,w14,w2,w9],[w28,w30,w14,w4,w0],[w10,w14,w5,w337,w0],[w10,w14,w5,w4,w338],[w10,w11,w14,w5,w9],[w6,w14,w5,w2,w44],[w10,w14,w5,w4,w161],[w6,w14,w2,w525,w3],[w109,w6,w14,w5,w0],[w14,w5,w2,w0,w526],[w30,w6,w14,w5,w0],[w527,w14,w5,w2,w0],[w30,w14,w127,w4,w0],[w270,w30,w14,w4,w0],[w30,w14,w5,w0,w9],[w528,w14,w5,w4,w0],[w30,w339,w4,w0,w21],[w10,w228,w1,w5,w9],[w340,w1,w2,w9,w3],[w10,w11,w1,w229,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_1 : LevelN true s23_T 4 s23_d_4_1 := levelStep_fast (nl := 8) (nx := s23_x_3) (decHints s23_P 16 [17460198402202661215,3441867490328330115,755549107884268]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_2 : List (List Nat) := [[w11,w57,w40,w9,w3],[w57,w40,w4,w161,w3],[w6,w1,w5,w529,w3],[w118,w1,w5,w341,w3],[w109,w1,w5,w341,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_2 : LevelN true s23_T 4 s23_d_4_2 := levelStep_fast (nl := 8) (nx := s23_x_3) (decHints s23_P 0 []) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4 : List (List Nat) := (s23_d_4_0 ++ (s23_d_4_1 ++ s23_d_4_2))
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := (LevelN_append s23_l_4_0 (LevelN_append s23_l_4_1 s23_l_4_2))
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_4 : 133 = s23_d_4.length := by decide +kernel
def s23_d_5_0 : List (List Nat) := [[w23,w7,w8,w2,w0,w3],[w7,w8,w13,w2,w9,w3],[w230,w8,w2,w4,w0,w3],[w11,w7,w8,w2,w9,w3],[w7,w8,w55,w2,w0,w3],[w7,w271,w2,w4,w0,w3],[w53,w8,w2,w4,w0,w3],[w7,w107,w2,w4,w0,w3],[w7,w8,w4,w0,w80,w3],[w30,w7,w8,w4,w0,w3],[w58,w7,w8,w2,w0,w3],[w7,w272,w2,w4,w0,w3],[w7,w273,w2,w4,w0,w3],[w7,w8,w2,w49,w0,w3],[w1,w342,w8,w2,w0,w3],[w1,w19,w8,w13,w9,w3],[w343,w8,w2,w4,w0,w3],[w1,w8,w2,w145,w9,w3],[w344,w1,w8,w2,w0,w3],[w1,w8,w2,w274,w9,w3],[w60,w8,w2,w4,w0,w3],[w60,w8,w2,w4,w0,w32],[w1,w345,w2,w4,w0,w32],[w72,w1,w2,w4,w0,w32],[w1,w331,w2,w4,w0,w32],[w1,w8,w2,w0,w9,w32],[w6,w1,w8,w2,w0,w32],[w1,w8,w2,w146,w0,w9],[w6,w1,w8,w2,w146,w0],[w26,w1,w8,w13,w9,w3],[w346,w8,w2,w4,w0,w3],[w1,w8,w2,w0,w9,w56],[w6,w1,w8,w2,w0,w56],[w1,w8,w2,w0,w71,w9],[w6,w1,w8,w2,w0,w71],[w347,w8,w2,w4,w0,w3],[w1,w348,w8,w2,w0,w3],[w349,w1,w8,w2,w0,w3],[w1,w5,w81,w13,w9,w3],[w1,w5,w2,w0,w9,w132],[w6,w1,w5,w2,w0,w132],[w6,w1,w8,w2,w0,w275],[w6,w1,w8,w2,w0,w276],[w530,w1,w8,w2,w0,w3],[w1,w8,w2,w4,w0,w531],[w1,w532,w8,w2,w0,w3],[w1,w81,w8,w13,w9,w3],[w18,w81,w8,w4,w0,w3],[w1,w8,w2,w350,w9,w3],[w533,w1,w8,w2,w0,w3],[w1,w8,w2,w351,w9,w3],[w1,w231,w2,w4,w0,w133],[w60,w8,w2,w4,w0,w133],[w1,w345,w2,w4,w0,w133],[w72,w1,w2,w4,w0,w133],[w1,w107,w2,w4,w0,w133],[w1,w8,w2,w0,w9,w133],[w6,w1,w8,w2,w0,w133],[w1,w8,w2,w277,w0,w9],[w6,w1,w8,w2,w277,w0],[w119,w1,w2,w4,w0,w177],[w119,w1,w8,w13,w9,w3],[w119,w18,w8,w4,w0,w3],[w1,w8,w2,w534,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelN true s23_T 5 s23_d_5_0 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 9 [3094570124622926159,1341390655]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_1 : List (List Nat) := [[w1,w8,w2,w0,w9,w132],[w6,w1,w8,w2,w0,w132],[w1,w8,w2,w0,w177,w9],[w6,w1,w8,w2,w0,w177],[w1,w535,w8,w2,w0,w3],[w536,w1,w8,w2,w0,w3],[w1,w2,w201,w99,w0,w3],[w23,w1,w2,w201,w0,w3],[w1,w13,w2,w201,w9,w3],[w1,w8,w2,w4,w0,w352],[w97,w1,w2,w99,w0,w3],[w97,w23,w1,w2,w0,w3],[w97,w1,w13,w2,w9,w3],[w97,w1,w2,w4,w0,w352],[w97,w1,w2,w537,w4,w0],[w97,w1,w2,w0,w9,w3],[w6,w97,w1,w2,w0,w3],[w64,w8,w13,w4,w0,w3],[w11,w1,w8,w13,w9,w3],[w178,w8,w2,w4,w0,w3],[w1,w538,w2,w4,w0,w3],[w1,w8,w2,w278,w0,w3],[w232,w1,w8,w4,w0,w3],[w11,w64,w8,w2,w9,w3],[w37,w64,w8,w4,w0,w3],[w64,w8,w4,w0,w3,w46],[w10,w64,w8,w4,w0,w3],[w64,w8,w2,w0,w9,w3],[w6,w64,w8,w2,w0,w3],[w110,w8,w2,w4,w0,w3],[w1,w539,w2,w4,w0,w3],[w11,w1,w8,w9,w3,w46],[w10,w11,w1,w8,w9,w3],[w1,w8,w279,w2,w0,w3],[w540,w1,w2,w4,w0,w3],[w280,w1,w8,w2,w0,w3],[w1,w8,w2,w134,w9,w3],[w179,w1,w8,w2,w9,w3],[w18,w100,w2,w4,w0,w3],[w18,w107,w2,w4,w0,w3],[w94,w18,w2,w4,w0,w3],[w18,w8,w2,w0,w9,w3],[w6,w18,w8,w2,w0,w3],[w94,w107,w2,w4,w0,w3],[w1,w107,w2,w0,w9,w3],[w6,w1,w107,w2,w0,w3],[w6,w1,w8,w2,w73,w3],[w147,w1,w8,w2,w0,w3],[w6,w1,w8,w2,w44,w3],[w1,w202,w2,w0,w9,w3],[w6,w1,w202,w2,w0,w3],[w1,w8,w2,w180,w9,w3],[w281,w1,w8,w2,w0,w3],[w1,w8,w203,w2,w9,w3],[w6,w1,w8,w2,w0,w541],[w6,w1,w8,w2,w0,w542],[w6,w353,w8,w2,w0,w3],[w6,w543,w1,w2,w0,w3],[w544,w6,w1,w2,w0,w3],[w6,w1,w8,w0,w282,w3],[w109,w6,w1,w8,w0,w3],[w204,w6,w1,w2,w0,w3],[w6,w1,w8,w0,w80,w3],[w30,w6,w1,w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelN true s23_T 5 s23_d_5_1 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 4 [2097003426143]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_2 : List (List Nat) := [[w204,w1,w2,w0,w9,w3],[w1,w8,w0,w80,w9,w3],[w233,w8,w2,w4,w0,w3],[w30,w233,w8,w4,w0,w3],[w30,w1,w8,w0,w9,w3],[w234,w1,w8,w2,w4,w0],[w545,w1,w2,w4,w0,w3],[w14,w61,w2,w4,w0,w3],[w11,w1,w61,w5,w9,w3],[w6,w1,w2,w52,w29,w3],[w6,w63,w1,w2,w29,w3],[w14,w2,w4,w0,w29,w3],[w1,w62,w4,w0,w3,w21],[w6,w1,w2,w29,w3,w21],[w23,w1,w5,w2,w29,w3],[w6,w1,w5,w62,w29,w3],[w1,w62,w50,w4,w0,w3],[w1,w5,w62,w0,w9,w3],[w6,w1,w5,w62,w0,w3],[w6,w115,w1,w5,w29,w3],[w6,w1,w235,w2,w29,w3],[w148,w6,w1,w85,w2,w3],[w1,w24,w4,w0,w3,w12],[w1,w41,w2,w4,w0,w12],[w1,w41,w4,w0,w12],[w1,w354,w2,w4,w0,w12],[w1,w2,w4,w0,w98,w12],[w34,w1,w2,w0,w9,w12],[w6,w34,w1,w2,w0,w12],[w1,w5,w4,w0,w80,w12],[w30,w1,w5,w4,w0,w12],[w58,w1,w5,w2,w0,w12],[w14,w5,w130,w2,w4,w0],[w14,w5,w2,w0,w9,w12],[w6,w14,w5,w2,w0,w12],[w14,w5,w2,w4,w144,w0],[w1,w329,w2,w4,w0,w12],[w1,w2,w4,w0,w125,w12],[w1,w546,w2,w4,w0,w12],[w48,w1,w2,w0,w9,w12],[w6,w48,w1,w2,w0,w12],[w1,w24,w2,w4,w0,w12],[w1,w24,w4,w0,w12],[w1,w2,w0,w31,w9,w12],[w6,w1,w2,w0,w31,w12],[w1,w2,w355,w4,w0,w12],[w1,w2,w4,w0,w547,w12],[w23,w1,w5,w2,w0,w12],[w1,w5,w13,w2,w9,w12],[w11,w1,w5,w2,w9,w12],[w1,w5,w55,w2,w0,w12],[w148,w6,w1,w2,w0,w12],[w1,w5,w4,w0,w356,w12],[w143,w1,w5,w4,w0,w12],[w225,w1,w5,w2,w0,w12],[w1,w27,w2,w52,w0,w9],[w6,w1,w27,w2,w52,w0],[w23,w1,w27,w5,w2,w0],[w1,w27,w5,w13,w2,w9],[w11,w1,w27,w5,w2,w9],[w1,w27,w5,w55,w2,w0],[w181,w7,w15,w2,w4,w0],[w7,w15,w24,w4,w0,w3],[w75,w7,w15,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_2 : LevelN true s23_T 5 s23_d_5_2 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 31 [1007732935420265465,5725471848026361728,5703238783995962621,2878749212011361020,8354845025656337401,1]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_3 : List (List Nat) := [[w182,w7,w15,w2,w4,w0],[w7,w15,w66,w2,w0,w3],[w53,w15,w5,w2,w4,w0],[w357,w7,w1,w2,w0,w3],[w7,w1,w2,w283,w9,w3],[w199,w7,w1,w2,w9,w3],[w7,w358,w2,w4,w0,w3],[w359,w7,w1,w2,w0,w3],[w7,w360,w2,w4,w0,w3],[w1,w24,w548,w4,w0,w3],[w7,w1,w24,w0,w9,w3],[w6,w7,w1,w24,w0,w3],[w75,w7,w1,w0,w9,w3],[w6,w75,w7,w1,w0,w3],[w7,w361,w2,w4,w0,w3],[w7,w362,w2,w4,w0,w3],[w14,w221,w2,w4,w0,w3],[w10,w7,w14,w2,w4,w0],[w7,w14,w2,w0,w9,w3],[w6,w7,w14,w2,w0,w3],[w20,w7,w14,w2,w4,w0],[w53,w1,w2,w4,w0,w21],[w1,w2,w4,w0,w116,w21],[w30,w7,w1,w4,w0,w21],[w174,w1,w2,w4,w0,w21],[w363,w7,w1,w2,w0,w3],[w7,w1,w135,w0,w9,w3],[w6,w7,w1,w135,w0,w3],[w7,w108,w2,w4,w0,w3],[w1,w41,w549,w4,w0,w3],[w7,w41,w108,w4,w0,w3],[w7,w1,w41,w0,w9,w3],[w6,w7,w1,w41,w0,w3],[w7,w284,w2,w4,w0,w3],[w7,w1,w2,w98,w9,w3],[w7,w285,w2,w4,w0,w3],[w364,w7,w1,w2,w0,w3],[w7,w1,w286,w2,w9,w3],[w34,w53,w1,w2,w4,w0],[w6,w7,w1,w365,w0,w3],[w6,w7,w1,w162,w0,w3],[w173,w1,w5,w4,w0,w3],[w11,w1,w77,w4,w29,w3],[w6,w1,w2,w77,w29,w3],[w65,w1,w77,w4,w0,w3],[w65,w1,w27,w77,w4,w0],[w53,w1,w27,w2,w4,w0],[w1,w27,w129,w77,w4,w0],[w11,w1,w27,w77,w4,w0],[w1,w27,w2,w77,w0,w9],[w6,w1,w27,w2,w77,w0],[w366,w7,w15,w2,w4,w0],[w11,w7,w1,w77,w9,w3],[w550,w7,w1,w2,w0,w3],[w7,w1,w2,w367,w9,w3],[w368,w7,w1,w2,w9,w3],[w14,w61,w2,w4,w0,w12],[w1,w551,w2,w4,w0,w12],[w552,w1,w2,w4,w0,w12],[w1,w2,w4,w0,w287,w12],[w288,w1,w2,w4,w0,w12],[w183,w1,w2,w4,w0,w12],[w1,w61,w129,w4,w0,w12],[w84,w1,w61,w4,w0,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_3 : LevelN true s23_T 5 s23_d_5_3 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 38 [17969124964463341903,17529693169723469680,8428010914561628565,5573472473109036367,18041291795449828975,10045553460062977189,1199]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_4 : List (List Nat) := [[w1,w61,w4,w0,w16,w12],[w11,w1,w61,w4,w0,w12],[w1,w61,w130,w4,w0,w12],[w289,w1,w61,w4,w0,w12],[w1,w61,w2,w0,w9,w12],[w6,w1,w61,w2,w0,w12],[w236,w7,w15,w2,w4,w0],[w7,w553,w1,w2,w0,w3],[w7,w1,w554,w2,w0,w3],[w11,w7,w1,w61,w9,w3],[w6,w1,w85,w2,w29,w3],[w1,w62,w4,w0,w3,w12],[w6,w1,w2,w29,w3,w12],[w14,w2,w4,w0,w29,w12],[w1,w13,w2,w4,w29,w12],[w11,w1,w2,w4,w29,w12],[w1,w62,w2,w4,w0,w12],[w1,w62,w4,w0,w29,w12],[w1,w62,w4,w0,w12],[w115,w1,w4,w0,w29,w12],[w1,w2,w555,w4,w29,w12],[w1,w2,w0,w29,w9,w12],[w6,w1,w2,w4,w29,w12],[w6,w1,w2,w0,w29,w12],[w6,w1,w2,w29,w12],[w1,w2,w556,w4,w0,w12],[w237,w1,w2,w4,w0,w12],[w1,w2,w4,w144,w29,w12],[w205,w1,w2,w4,w29,w12],[w1,w2,w4,w0,w116,w12],[w7,w15,w62,w4,w0,w3],[w115,w7,w15,w4,w0,w3],[w6,w7,w15,w2,w29,w3],[w369,w7,w15,w2,w4,w0],[w23,w7,w1,w2,w29,w3],[w6,w7,w1,w62,w29,w3],[w1,w62,w74,w4,w0,w3],[w7,w1,w62,w0,w9,w3],[w6,w7,w1,w62,w0,w3],[w6,w115,w7,w1,w29,w3],[w115,w7,w1,w0,w9,w3],[w6,w115,w7,w1,w0,w3],[w6,w290,w1,w2,w29,w3],[w7,w1,w370,w4,w0,w3],[w238,w7,w15,w2,w0,w3],[w239,w7,w15,w2,w4,w0],[w6,w7,w15,w85,w2,w3],[w7,w1,w2,w371,w0,w3],[w23,w7,w1,w85,w2,w3],[w237,w6,w1,w85,w2,w3],[w65,w1,w2,w4,w0,w12],[w65,w1,w4,w0,w12],[w557,w1,w2,w4,w0,w12],[w1,w2,w4,w0,w175,w12],[w1,w27,w2,w0,w9,w12],[w6,w1,w27,w2,w0,w12],[w7,w15,w130,w2,w4,w0],[w7,w15,w2,w0,w9,w12],[w6,w7,w15,w2,w0,w12],[w7,w15,w2,w4,w144,w0],[w1,w291,w2,w4,w0,w12],[w7,w131,w2,w4,w0,w12],[w53,w1,w2,w4,w0,w12],[w7,w18,w2,w4,w0,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_4 : LevelN true s23_T 5 s23_d_5_4 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 68 [18192567837878882093,3425264867821352847,13112679978569047548,9727706887358380687,17417793723931605903,10359962011918962616,3441868778024966396,14266154054518289916,16103452630557839839,10878894924954393809,17919707423213024127,42213610557243312]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_5 : List (List Nat) := [[w7,w1,w4,w0,w80,w12],[w30,w7,w1,w4,w0,w12],[w58,w7,w1,w2,w0,w12],[w1,w292,w2,w4,w0,w12],[w7,w79,w2,w4,w0,w12],[w174,w1,w2,w4,w0,w12],[w7,w89,w2,w4,w0,w12],[w7,w1,w2,w49,w0,w12],[w143,w7,w1,w4,w0,w3],[w225,w7,w1,w2,w0,w3],[w14,w221,w2,w4,w0,w12],[w7,w14,w130,w2,w4,w0],[w236,w7,w14,w2,w4,w0],[w7,w14,w2,w0,w9,w12],[w6,w7,w14,w2,w0,w12],[w7,w14,w2,w4,w144,w0],[w239,w7,w14,w2,w4,w0],[w1,w2,w74,w4,w0,w12],[w23,w7,w1,w2,w0,w12],[w7,w1,w13,w2,w9,w12],[w1,w293,w2,w4,w0,w12],[w11,w7,w1,w2,w9,w12],[w294,w1,w2,w4,w0,w12],[w7,w1,w55,w2,w0,w12],[w7,w558,w2,w4,w0,w12],[w7,w559,w2,w4,w0,w12],[w237,w6,w1,w2,w0,w12],[w7,w1,w4,w0,w356,w12],[w143,w7,w1,w4,w0,w12],[w225,w7,w1,w2,w0,w12],[w7,w560,w2,w4,w0,w12],[w7,w1,w370,w4,w0,w12],[w561,w7,w1,w4,w0,w12],[w7,w562,w2,w4,w0,w12],[w7,w1,w2,w371,w0,w12],[w7,w1,w136,w0,w9,w3],[w6,w7,w1,w136,w0,w3],[w65,w7,w1,w4,w0,w46],[w65,w53,w1,w4,w0,w3],[w65,w7,w108,w4,w0,w3],[w65,w7,w1,w0,w9,w3],[w6,w65,w7,w1,w0,w3],[w7,w1,w2,w175,w9,w3],[w7,w1,w372,w2,w0,w3],[w240,w7,w1,w2,w9,w3],[w7,w131,w27,w2,w4,w0],[w7,w18,w27,w2,w4,w0],[w7,w79,w27,w2,w4,w0],[w7,w89,w27,w2,w4,w0],[w7,w1,w27,w2,w49,w0],[w7,w267,w27,w2,w4,w0],[w65,w7,w1,w136,w4,w0],[w7,w267,w27,w136,w4,w0],[w7,w1,w27,w136,w0,w9],[w6,w7,w1,w27,w136,w0],[w7,w27,w108,w2,w4,w0],[w65,w53,w1,w27,w4,w0],[w65,w7,w27,w108,w4,w0],[w65,w7,w1,w27,w0,w9],[w6,w65,w7,w1,w27,w0],[w7,w284,w27,w2,w4,w0],[w7,w1,w27,w2,w175,w9],[w7,w27,w285,w2,w4,w0],[w7,w1,w372,w27,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_5 : LevelN true s23_T 5 s23_d_5_5 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 61 [17946314500523040249,1114347816806342504,17921053468890075035,2158650148387241909,17501515208686952254,5579429930252324202,17973751417581465935,16093323751926759254,5185069097529767184,17757490972607860045,10240606450612014621,12750674981544761263,2223]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_6 : List (List Nat) := [[w240,w7,w1,w27,w2,w9],[w1,w27,w2,w74,w4,w0],[w23,w7,w1,w27,w2,w0],[w7,w1,w27,w13,w2,w9],[w230,w1,w27,w2,w4,w0],[w11,w7,w1,w27,w2,w9],[w7,w1,w27,w55,w2,w0],[w15,w2,w74,w4,w0,w3],[w23,w7,w15,w2,w0,w3],[w111,w7,w15,w2,w4,w0],[w7,w15,w13,w2,w9,w3],[w10,w7,w15,w4,w0,w16],[w149,w7,w15,w2,w4,w0],[w7,w15,w2,w4,w0,w90],[w10,w11,w7,w15,w4,w0],[w11,w7,w15,w2,w9,w3],[w7,w15,w55,w2,w0,w3],[w7,w15,w2,w4,w0,w120],[w10,w53,w15,w2,w4,w0],[w7,w53,w15,w2,w4,w0],[w53,w15,w2,w4,w0],[w10,w94,w15,w2,w4,w0],[w10,w7,w200,w2,w4,w0],[w7,w15,w2,w4,w44,w0],[w10,w7,w15,w129,w4,w0],[w10,w84,w7,w15,w4,w0],[w10,w7,w15,w2,w0,w9],[w10,w6,w7,w15,w2,w0],[w6,w7,w15,w2,w0,w101],[w20,w6,w7,w15,w2,w0],[w7,w174,w15,w2,w4,w0],[w20,w7,w373,w2,w4,w0],[w7,w15,w102,w2,w4,w0],[w20,w7,w15,w2,w241,w0],[w20,w7,w15,w2,w49,w0],[w20,w7,w15,w2,w0,w9],[w11,w1,w74,w4,w0,w3],[w1,w2,w74,w99,w0,w3],[w23,w1,w2,w74,w0,w3],[w1,w13,w2,w74,w9,w3],[w1,w129,w74,w4,w0,w3],[w84,w1,w74,w4,w0,w3],[w1,w74,w4,w0,w16,w3],[w1,w2,w74,w0,w9,w3],[w6,w1,w2,w74,w0,w3],[w206,w1,w2,w99,w0,w3],[w206,w23,w1,w2,w0,w3],[w206,w1,w13,w2,w9,w3],[w11,w7,w1,w13,w9,w3],[w7,w374,w2,w4,w0,w3],[w334,w1,w2,w4,w0,w3],[w7,w178,w2,w4,w0,w3],[w7,w1,w2,w278,w0,w3],[w232,w7,w1,w4,w0,w3],[w53,w1,w4,w0,w16,w3],[w7,w375,w2,w4,w0,w3],[w7,w376,w2,w4,w0,w3],[w563,w1,w2,w4,w0,w3],[w7,w110,w2,w4,w0,w3],[w11,w7,w1,w9,w3,w46],[w11,w53,w1,w4,w0,w3],[w10,w11,w7,w1,w9,w3],[w7,w377,w2,w4,w0,w3],[w7,w1,w279,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_6 : LevelN true s23_T 5 s23_d_5_6 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 52 [18063827030540285295,18135810936368855512,5759573930632368021,15635846767563445489,17994976528586964623,16930422842946531083,17608888660054963583,2161604645687877405,11168803900393381759,11465595043594173839,1407]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_7 : List (List Nat) := [[w7,w131,w2,w0,w9,w3],[w6,w7,w131,w2,w0,w3],[w1,w2,w4,w0,w564,w3],[w280,w7,w1,w2,w0,w3],[w7,w1,w2,w134,w9,w3],[w179,w7,w1,w2,w9,w3],[w53,w18,w2,w4,w0,w3],[w53,w100,w2,w4,w0,w3],[w53,w1,w129,w4,w0,w3],[w84,w53,w1,w4,w0,w3],[w53,w1,w2,w0,w9,w3],[w6,w53,w1,w2,w0,w3],[w7,w18,w2,w0,w9,w3],[w6,w7,w18,w2,w0,w3],[w6,w7,w1,w2,w73,w3],[w147,w7,w1,w2,w0,w3],[w6,w7,w1,w2,w44,w3],[w183,w1,w2,w0,w9,w3],[w6,w183,w1,w2,w0,w3],[w7,w1,w2,w180,w9,w3],[w281,w7,w1,w2,w0,w3],[w7,w1,w203,w2,w9,w3],[w6,w7,w1,w565,w0,w3],[w6,w7,w1,w266,w0,w3],[w6,w1,w2,w566,w0,w3],[w6,w7,w378,w2,w0,w3],[w6,w7,w379,w2,w0,w3],[w6,w1,w2,w0,w567,w3],[w6,w7,w1,w0,w282,w3],[w109,w6,w7,w1,w0,w3],[w6,w1,w2,w0,w116,w3],[w6,w7,w1,w0,w80,w3],[w30,w6,w7,w1,w0,w3],[w6,w7,w79,w2,w0,w3],[w6,w7,w89,w2,w0,w3],[w1,w2,w0,w116,w9,w3],[w568,w1,w2,w4,w0,w116],[w1,w2,w4,w0,w116,w33],[w7,w1,w0,w80,w9,w3],[w30,w7,w1,w0,w9,w3],[w7,w79,w2,w4,w38,w0],[w234,w7,w1,w2,w4,w0],[w20,w7,w79,w2,w4,w0],[w7,w79,w2,w0,w9,w3],[w173,w7,w1,w4,w0,w3],[w7,w89,w2,w241,w0,w3],[w7,w89,w2,w49,w0,w3],[w7,w89,w2,w0,w9,w3],[w1,w2,w569,w4,w0,w3],[w111,w15,w5,w25,w4,w0],[w15,w5,w13,w25,w9,w3],[w10,w15,w40,w25,w4,w0],[w10,w15,w51,w25,w4,w0],[w15,w5,w25,w4,w44,w0],[w10,w15,w5,w25,w0,w9],[w10,w6,w15,w5,w25,w0],[w10,w14,w5,w25,w4,w0],[w226,w1,w50,w4,w0,w3],[w1,w13,w25,w50,w9,w3],[w117,w13,w25,w4,w0,w3],[w54,w1,w13,w25,w9,w3],[w226,w1,w5,w13,w9,w3],[w106,w1,w5,w13,w9,w3],[w18,w5,w380,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_7 : LevelN true s23_T 5 s23_d_5_7 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 29 [15779190187930767356,16072220824955649711,17685365235611923425,18063761212623150857,1139162202974941453,17230206964674272759,12151661279506911]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_8 : List (List Nat) := [[w6,w1,w5,w25,w44,w3],[w10,w106,w1,w5,w9,w3],[w242,w2,w25,w4,w0,w3],[w1,w381,w295,w2,w4,w0],[w570,w1,w2,w4,w0,w3],[w1,w296,w5,w2,w70,w3],[w1,w571,w5,w2,w4,w3],[w23,w1,w5,w2,w70,w3],[w572,w1,w5,w4,w0,w3],[w6,w37,w1,w5,w70,w3],[w6,w1,w5,w70,w3,w46],[w10,w6,w1,w5,w70,w3],[w6,w1,w5,w164,w70,w3],[w6,w1,w5,w103,w70,w3],[w88,w1,w5,w13,w9,w3],[w1,w573,w5,w2,w4,w0],[w1,w41,w5,w4,w0,w137],[w1,w243,w382,w2,w4,w0],[w6,w1,w5,w2,w383,w3],[w10,w17,w1,w384,w4,w0],[w10,w17,w14,w5,w4,w0],[w10,w385,w1,w5,w4,w0],[w17,w5,w13,w91,w9,w3],[w17,w1,w13,w50,w9,w3],[w54,w17,w1,w13,w9,w3],[w17,w1,w5,w134,w9,w3],[w6,w17,w1,w5,w44,w3],[w6,w1,w5,w2,w0,w574],[w575,w1,w2,w4,w0,w3],[w11,w1,w5,w104,w9,w3],[w576,w1,w5,w4,w0,w3],[w184,w2,w4,w0,w22,w3],[w577,w1,w5,w2,w4,w0],[w578,w1,w5,w2,w4,w0],[w138,w1,w40,w4,w0,w3],[w36,w1,w579,w2,w0,w3],[w580,w36,w1,w2,w0,w3],[w36,w1,w581,w2,w0,w3],[w582,w36,w1,w2,w0,w3],[w36,w1,w5,w583,w0,w3],[w584,w36,w1,w5,w0,w3],[w36,w1,w5,w2,w0,w32],[w36,w1,w5,w2,w146,w0],[w36,w1,w5,w24,w0,w3],[w75,w36,w1,w5,w0,w3],[w36,w1,w5,w2,w0,w56],[w36,w1,w5,w2,w0,w71],[w14,w36,w5,w2,w0,w3],[w36,w1,w5,w135,w0,w3],[w36,w1,w41,w5,w0,w3],[w36,w18,w5,w2,w0,w3],[w36,w1,w40,w2,w0,w3],[w36,w1,w51,w2,w0,w3],[w36,w1,w185,w2,w0,w3],[w36,w1,w207,w2,w0,w3],[w1,w5,w135,w4,w0,w150],[w1,w185,w2,w4,w0,w150],[w10,w1,w5,w386,w4,w0],[w10,w11,w1,w5,w9,w35],[w6,w1,w5,w2,w44,w35],[w109,w6,w1,w5,w0,w35],[w30,w6,w1,w5,w0,w35],[w20,w6,w186,w1,w5,w2],[w30,w1,w5,w0,w9,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_8 : LevelN true s23_T 5 s23_d_5_8 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 4 [124209275400671]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_9 : List (List Nat) := [[w18,w387,w2,w4,w0,w3],[w388,w18,w2,w4,w0,w3],[w11,w121,w1,w5,w9,w3],[w67,w1,w5,w2,w95,w3],[w54,w1,w2,w4,w95,w3],[w23,w1,w5,w2,w95,w3],[w20,w6,w1,w5,w2,w95],[w6,w1,w5,w2,w95,w101],[w10,w15,w5,w87,w4,w0],[w112,w15,w2,w4,w0,w3],[w10,w15,w64,w5,w4,w0],[w10,w11,w15,w1,w5,w9],[w200,w18,w5,w2,w4,w0],[w200,w1,w40,w2,w4,w0],[w10,w151,w15,w2,w4,w0],[w6,w15,w1,w5,w2,w44],[w14,w87,w2,w4,w0,w3],[w224,w1,w2,w4,w0,w3],[w10,w1,w87,w4,w0,w21],[w1,w5,w87,w13,w9,w3],[w14,w2,w4,w0,w83,w3],[w10,w1,w4,w0,w83,w21],[w1,w5,w4,w0,w585,w3],[w30,w1,w5,w4,w0,w187],[w10,w14,w1,w19,w4,w0],[w224,w14,w2,w4,w0,w3],[w14,w19,w389,w4,w0,w3],[w14,w297,w19,w4,w0,w3],[w268,w14,w2,w4,w0,w3],[w14,w19,w13,w4,w0,w3],[w37,w14,w19,w4,w0,w3],[w14,w19,w42,w2,w4,w0],[w10,w14,w19,w2,w4,w0],[w10,w14,w19,w4,w0],[w14,w19,w2,w0,w9,w3],[w6,w14,w19,w2,w0,w3],[w14,w19,w2,w4,w38,w0],[w20,w14,w19,w2,w4,w0],[w1,w586,w2,w4,w0,w3],[w587,w163,w1,w2,w4,w0],[w163,w1,w13,w4,w0,w3],[w163,w1,w2,w0,w9,w3],[w6,w163,w1,w2,w0,w3],[w20,w163,w1,w2,w4,w0],[w1,w19,w13,w9,w3,w21],[w1,w19,w4,w44,w0,w21],[w10,w268,w1,w4,w0,w21],[w10,w1,w19,w0,w9,w21],[w10,w6,w1,w19,w0,w21],[w30,w1,w19,w4,w0,w21],[w23,w1,w5,w24,w0,w3],[w1,w5,w13,w24,w9,w3],[w1,w19,w13,w50,w9,w3],[w1,w19,w5,w134,w9,w3],[w6,w1,w19,w5,w44,w3],[w6,w1,w5,w2,w390,w3],[w128,w122,w2,w4,w0,w3],[w128,w1,w2,w4,w0,w71],[w588,w1,w2,w4,w0,w3],[w128,w244,w2,w4,w0,w3],[w1,w2,w52,w0,w71,w9],[w6,w1,w2,w52,w0,w71],[w1,w589,w2,w4,w0,w3],[w298,w1,w2,w0,w9,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_9 : LevelN true s23_T 5 s23_d_5_9 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 62 [2157435312459871615,17398515588823891919,1661577505177272365,3310901228815319775,4679569815039643440,6930463751070088543,8139059237374772239,12933277999629023,17410869939108706063,6866851159122026343,1869767519087053821,751947148687833711]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_10 : List (List Nat) := [[w6,w298,w1,w2,w0,w3],[w6,w1,w2,w52,w0,w276],[w93,w113,w2,w4,w0,w3],[w1,w113,w24,w4,w0,w3],[w113,w165,w2,w4,w0,w3],[w1,w113,w41,w4,w0,w3],[w1,w113,w5,w13,w9,w3],[w1,w5,w13,w145,w9,w3],[w1,w5,w4,w0,w590,w3],[w10,w1,w5,w145,w9,w3],[w223,w60,w2,w4,w0,w3],[w60,w2,w4,w0,w31,w3],[w60,w5,w2,w0,w9,w3],[w6,w60,w5,w2,w0,w3],[w60,w5,w2,w4,w38,w0],[w1,w24,w4,w0,w3,w32],[w1,w165,w2,w4,w0,w32],[w1,w41,w4,w0,w32],[w1,w354,w2,w4,w0,w32],[w1,w2,w4,w0,w98,w32],[w34,w1,w2,w0,w9,w32],[w6,w34,w1,w2,w0,w32],[w30,w1,w5,w4,w0,w32],[w58,w1,w5,w2,w0,w32],[w223,w176,w2,w4,w0,w32],[w176,w2,w4,w0,w31,w32],[w176,w5,w2,w0,w9,w32],[w6,w176,w5,w2,w0,w32],[w591,w60,w2,w4,w0,w32],[w223,w60,w2,w4,w0,w32],[w60,w2,w4,w0,w31,w32],[w60,w5,w2,w0,w9,w32],[w6,w60,w5,w2,w0,w32],[w60,w5,w2,w4,w391,w0],[w93,w1,w2,w4,w0,w32],[w1,w24,w4,w0,w32],[w1,w2,w0,w31,w9,w32],[w6,w1,w2,w0,w31,w32],[w1,w2,w355,w4,w0,w32],[w1,w2,w4,w0,w336,w32],[w148,w6,w1,w2,w0,w32],[w592,w1,w5,w2,w0,w32],[w26,w1,w24,w0,w9,w3],[w6,w26,w1,w24,w0,w3],[w26,w1,w4,w0,w392,w3],[w26,w1,w41,w0,w9,w3],[w6,w26,w1,w41,w0,w3],[w26,w1,w2,w98,w9,w3],[w26,w1,w227,w4,w0,w3],[w26,w34,w1,w13,w9,w3],[w1,w5,w13,w393,w9,w3],[w26,w1,w50,w99,w0,w3],[w26,w23,w1,w50,w0,w3],[w26,w1,w13,w50,w9,w3],[w26,w18,w40,w4,w0,w3],[w26,w57,w40,w4,w0,w3],[w6,w26,w1,w5,w44,w3],[w6,w26,w1,w162,w0,w3],[w152,w126,w2,w4,w0,w3],[w93,w245,w2,w4,w0,w3],[w593,w1,w2,w4,w0,w3],[w67,w1,w5,w594,w0,w3],[w595,w67,w1,w5,w0,w3],[w67,w18,w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_10 : LevelN true s23_T 5 s23_d_5_10 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 41 [17554881756719085375,6481981617604923200,16102607957933359839,6625941701580943890,8644398760378364447,7779580646060593887,16133291425577825951,11524761984237697810,8356516296293046772,3663]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_11 : List (List Nat) := [[w1,w596,w2,w4,w0,w3],[w6,w1,w597,w2,w0,w3],[w93,w152,w2,w4,w0,w3],[w1,w152,w24,w4,w0,w3],[w1,w24,w598,w4,w0,w3],[w59,w1,w24,w0,w9,w3],[w59,w6,w1,w24,w0,w3],[w11,w1,w5,w24,w9,w3],[w1,w5,w55,w24,w0,w3],[w18,w5,w24,w4,w0,w3],[w1,w5,w24,w4,w0,w599],[w1,w600,w5,w24,w4,w0],[w601,w5,w24,w4,w0,w3],[w602,w1,w5,w4,w0,w3],[w58,w1,w5,w24,w0,w3],[w1,w5,w24,w49,w0,w3],[w6,w75,w603,w1,w5,w3],[w114,w6,w75,w1,w5,w3],[w58,w75,w1,w5,w0,w3],[w75,w1,w5,w49,w0,w3],[w6,w604,w1,w2,w0,w3],[w122,w208,w2,w4,w0,w3],[w14,w122,w2,w4,w0,w3],[w14,w123,w2,w4,w0,w3],[w11,w1,w5,w123,w9,w3],[w1,w5,w4,w0,w80,w56],[w30,w1,w5,w4,w0,w56],[w58,w1,w5,w2,w0,w56],[w23,w1,w5,w2,w0,w56],[w1,w5,w13,w2,w9,w56],[w11,w1,w5,w2,w9,w56],[w1,w5,w55,w2,w0,w56],[w23,w1,w5,w2,w0,w71],[w1,w5,w13,w2,w71,w9],[w11,w1,w5,w2,w71,w9],[w1,w5,w55,w2,w0,w71],[w605,w14,w2,w4,w0,w3],[w14,w2,w606,w4,w0,w3],[w28,w14,w2,w4,w209,w3],[w28,w14,w299,w2,w4,w3],[w28,w14,w42,w2,w4,w0],[w10,w28,w14,w2,w4,w0],[w28,w14,w2,w0,w9,w3],[w28,w6,w14,w2,w0,w3],[w28,w14,w2,w4,w38,w0],[w20,w28,w14,w2,w4,w0],[w269,w1,w2,w4,w0,w21],[w28,w30,w1,w4,w0,w21],[w20,w28,w1,w2,w9,w21],[w1,w66,w5,w607,w0,w3],[w1,w608,w66,w5,w0,w3],[w18,w66,w5,w2,w0,w3],[w11,w153,w1,w5,w9,w3],[w1,w5,w394,w4,w0,w3],[w6,w1,w5,w2,w209,w3],[w30,w14,w1,w5,w4,w0],[w10,w300,w14,w5,w4,w0],[w14,w5,w2,w337,w0,w3],[w14,w5,w2,w4,w338,w3],[w14,w5,w2,w609,w4,w3],[w10,w395,w14,w5,w4,w0],[w14,w5,w610,w4,w0,w3],[w14,w611,w5,w4,w0,w3],[w14,w612,w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_11 : LevelN true s23_T 5 s23_d_5_11 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 30 [1711316378775951391,10085089471672541073,16084816611067415311,17850441503426215698,17802503024936148848,13469950509]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_12 : List (List Nat) := [[w14,w5,w394,w4,w0,w3],[w613,w14,w5,w4,w0,w3],[w6,w14,w5,w2,w209,w3],[w614,w14,w5,w2,w0,w3],[w6,w14,w299,w5,w2,w3],[w23,w14,w5,w2,w0,w3],[w14,w5,w13,w2,w9,w3],[w10,w14,w5,w4,w0,w16],[w10,w11,w14,w5,w4,w0],[w11,w14,w5,w2,w9,w3],[w14,w5,w55,w2,w0,w3],[w14,w127,w42,w2,w4,w0],[w166,w14,w5,w2,w4,w0],[w14,w5,w42,w2,w0,w9],[w6,w14,w5,w42,w2,w0],[w14,w172,w5,w2,w4,w0],[w14,w5,w2,w4,w44,w0],[w10,w14,w127,w2,w4,w0],[w10,w14,w5,w129,w4,w0],[w10,w84,w14,w5,w4,w0],[w10,w14,w5,w2,w0,w9],[w10,w6,w14,w5,w2,w0],[w188,w6,w14,w2,w0,w3],[w6,w14,w5,w2,w0,w101],[w6,w14,w5,w2,w0,w167],[w6,w14,w5,w2,w38,w0],[w20,w6,w14,w5,w2,w0],[w14,w127,w2,w4,w38,w0],[w30,w14,w5,w2,w4,w0],[w30,w14,w5,w4,w0],[w14,w5,w2,w38,w0,w9],[w14,w615,w5,w2,w4,w0],[w14,w5,w102,w2,w4,w0],[w20,w14,w127,w2,w4,w0],[w20,w14,w5,w2,w0,w9],[w1,w5,w13,w189,w9,w3],[w10,w11,w1,w5,w9,w21],[w6,w1,w5,w2,w44,w21],[w109,w6,w1,w5,w0,w21],[w30,w6,w1,w5,w0,w21],[w270,w30,w1,w4,w0,w21],[w30,w1,w127,w4,w0,w21],[w30,w1,w5,w0,w9,w21],[w59,w6,w1,w162,w0,w3],[w1,w5,w616,w4,w0,w3],[w396,w5,w2,w4,w0,w3],[w246,w1,w5,w2,w9,w3],[w23,w1,w41,w5,w0,w3],[w1,w41,w5,w13,w9,w3],[w1,w41,w5,w4,w0,w90],[w11,w1,w41,w5,w9,w3],[w1,w41,w5,w55,w0,w3],[w617,w1,w41,w5,w0,w3],[w1,w397,w41,w5,w9,w3],[w396,w41,w5,w4,w0,w3],[w246,w1,w41,w5,w9,w3],[w1,w618,w41,w5,w0,w3],[w1,w5,w398,w2,w9,w3],[w20,w1,w5,w2,w98,w9],[w399,w1,w5,w2,w9,w3],[w1,w5,w2,w227,w9,w3],[w10,w228,w1,w5,w4,w0],[w228,w1,w5,w2,w9,w3],[w10,w11,w34,w1,w5,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_12 : LevelN true s23_T 5 s23_d_5_12 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 56 [9797721112542510431,16110430711843369295,1870721036634354978,8227503120975788159,11686272308526054159,9363722231600587487,18168329697169842911,11686273408470359937,12393663043709303743,16115837846719822015,17419979294749095970,17892726536157516333,3787]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_13 : List (List Nat) := [[w34,w18,w51,w2,w4,w0],[w34,w57,w51,w2,w4,w0],[w6,w34,w1,w5,w2,w44],[w112,w2,w91,w4,w0,w3],[w117,w2,w91,w4,w0,w3],[w1,w2,w50,w4,w0,w139],[w1,w2,w140,w50,w4,w0],[w54,w1,w2,w50,w9,w3],[w112,w1,w2,w99,w0,w3],[w23,w112,w1,w2,w0,w3],[w112,w1,w13,w2,w9,w3],[w11,w1,w2,w50,w9,w3],[w23,w1,w24,w50,w0,w3],[w1,w24,w50,w99,w0,w3],[w1,w13,w24,w50,w9,w3],[w112,w1,w2,w4,w0,w619],[w112,w1,w620,w2,w4,w0],[w112,w1,w2,w0,w9,w3],[w6,w112,w1,w2,w0,w3],[w18,w2,w50,w4,w0,w3],[w1,w5,w2,w99,w0,w139],[w23,w1,w5,w2,w0,w139],[w1,w5,w13,w2,w9,w139],[w1,w5,w2,w140,w99,w0],[w23,w1,w5,w2,w140,w0],[w1,w5,w13,w2,w140,w9],[w1,w117,w2,w99,w0,w3],[w23,w1,w117,w2,w0,w3],[w1,w117,w13,w2,w9,w3],[w54,w1,w2,w99,w0,w139],[w54,w23,w1,w2,w0,w139],[w54,w1,w13,w2,w9,w139],[w54,w1,w2,w140,w99,w0],[w54,w23,w1,w2,w140,w0],[w54,w1,w13,w2,w140,w9],[w11,w54,w1,w2,w9,w3],[w54,w1,w2,w9,w3,w82],[w1,w117,w2,w0,w9,w3],[w6,w1,w117,w2,w0,w3],[w54,w18,w2,w4,w0,w3],[w54,w1,w2,w9,w3,w33],[w1,w64,w5,w13,w9,w3],[w11,w1,w5,w9,w3,w82],[w23,w1,w2,w621,w0,w3],[w622,w23,w1,w2,w0,w3],[w109,w23,w1,w5,w0,w3],[w23,w18,w5,w2,w0,w3],[w23,w1,w40,w2,w0,w3],[w23,w1,w51,w2,w0,w3],[w23,w1,w5,w2,w73,w3],[w178,w623,w2,w4,w0,w3],[w624,w178,w2,w4,w0,w3],[w18,w5,w13,w2,w9,w3],[w340,w1,w2,w4,w0,w3],[w1,w40,w13,w2,w9,w3],[w1,w2,w625,w4,w0,w3],[w1,w51,w13,w2,w9,w3],[w6,w1,w5,w626,w0,w3],[w18,w5,w4,w0,w301,w3],[w57,w40,w4,w0,w16,w3],[w1,w51,w4,w0,w301,w3],[w6,w627,w1,w5,w0,w3],[w30,w6,w1,w5,w16,w3],[w302,w247,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_13 : LevelN true s23_T 5 s23_d_5_13 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 9 [17816221562792525707,8381527506803]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_14 : List (List Nat) := [[w11,w302,w5,w2,w9,w3],[w11,w1,w5,w2,w9,w400],[w1,w247,w2,w4,w0,w303],[w11,w1,w5,w2,w303,w9],[w1,w628,w2,w4,w0,w3],[w11,w1,w5,w96,w9,w3],[w1,w5,w2,w4,w0,w629],[w10,w11,w1,w5,w9,w90],[w110,w5,w2,w4,w0,w190],[w11,w110,w5,w2,w9,w3],[w1,w304,w2,w4,w0,w190],[w11,w1,w304,w2,w9,w3],[w11,w1,w401,w2,w9,w3],[w11,w1,w5,w105,w9,w3],[w110,w630,w2,w4,w0,w3],[w631,w110,w2,w4,w0,w3],[w110,w5,w2,w0,w9,w3],[w6,w110,w5,w2,w0,w3],[w10,w11,w1,w4,w0,w229],[w11,w1,w2,w229,w9,w3],[w402,w11,w1,w2,w9,w3],[w11,w30,w1,w5,w9,w3],[w10,w11,w1,w5,w190,w9],[w11,w1,w5,w403,w9,w3],[w11,w18,w5,w2,w9,w3],[w11,w1,w40,w2,w9,w3],[w11,w1,w51,w2,w9,w3],[w10,w11,w18,w5,w9,w3],[w11,w57,w40,w4,w0,w3],[w10,w11,w57,w5,w9,w3],[w10,w11,w1,w40,w9,w3],[w10,w11,w1,w51,w9,w3],[w11,w1,w2,w154,w9,w3],[w155,w11,w1,w2,w9,w3],[w1,w632,w55,w2,w0,w3],[w1,w633,w55,w2,w0,w3],[w6,w1,w5,w2,w404,w3],[w151,w18,w2,w4,w0,w3],[w18,w210,w2,w4,w0,w3],[w18,w41,w40,w4,w0,w3],[w18,w40,w2,w0,w9,w3],[w6,w18,w40,w2,w0,w3],[w18,w51,w2,w0,w9,w3],[w6,w18,w51,w2,w0,w3],[w6,w18,w5,w2,w73,w3],[w147,w18,w5,w2,w0,w3],[w6,w18,w5,w2,w44,w3],[w94,w100,w2,w4,w0,w3],[w18,w335,w100,w4,w0,w3],[w119,w18,w100,w4,w0,w3],[w18,w100,w2,w0,w9,w3],[w6,w18,w100,w2,w0,w3],[w94,w18,w2,w4,w0,w634],[w94,w18,w27,w2,w4,w0],[w94,w18,w2,w0,w9,w3],[w6,w94,w18,w2,w0,w3],[w18,w635,w2,w4,w0,w3],[w636,w18,w2,w4,w0,w3],[w637,w18,w5,w2,w0,w3],[w18,w638,w2,w4,w0,w3],[w18,w639,w2,w4,w0,w3],[w18,w5,w405,w4,w0,w3],[w640,w18,w5,w2,w0,w3],[w57,w41,w40,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_14 : LevelN true s23_T 5 s23_d_5_14 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 6 [4679502517193406271]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_15 : List (List Nat) := [[w57,w40,w129,w4,w0,w3],[w84,w57,w40,w4,w0,w3],[w57,w40,w2,w0,w9,w3],[w6,w57,w40,w2,w0,w3],[w57,w51,w2,w0,w9,w3],[w6,w57,w51,w2,w0,w3],[w6,w57,w5,w2,w73,w3],[w147,w57,w5,w2,w0,w3],[w6,w57,w5,w2,w44,w3],[w6,w1,w40,w2,w73,w3],[w147,w1,w40,w2,w0,w3],[w6,w1,w40,w2,w44,w3],[w151,w1,w2,w4,w0,w641],[w151,w1,w27,w2,w4,w0],[w151,w1,w2,w0,w9,w3],[w6,w151,w1,w2,w0,w3],[w6,w1,w51,w2,w73,w3],[w147,w1,w51,w2,w0,w3],[w6,w1,w51,w2,w44,w3],[w1,w210,w2,w0,w9,w3],[w6,w1,w210,w2,w0,w3],[w118,w6,w1,w5,w44,w3],[w191,w6,w1,w5,w44,w3],[w6,w642,w5,w2,w0,w3],[w248,w1,w2,w4,w0,w12],[w248,w1,w2,w0,w9,w3],[w6,w248,w1,w2,w0,w3],[w1,w305,w2,w0,w9,w3],[w6,w1,w305,w2,w0,w3],[w6,w643,w1,w2,w0,w3],[w6,w1,w644,w2,w0,w3],[w6,w645,w1,w5,w2,w0],[w6,w1,w5,w2,w646,w0],[w6,w647,w1,w2,w0,w3],[w6,w1,w648,w2,w0,w3],[w109,w6,w1,w5,w649,w3],[w109,w6,w1,w5,w44,w3],[w6,w184,w1,w2,w0,w3],[w6,w1,w242,w2,w0,w3],[w184,w1,w2,w4,w0,w12],[w216,w184,w2,w4,w0,w3],[w184,w1,w2,w0,w9,w3],[w1,w242,w2,w0,w9,w3],[w30,w339,w5,w4,w0,w3],[w58,w1,w2,w650,w0,w3],[w58,w651,w1,w2,w0,w3],[w1,w306,w5,w49,w0,w3],[w307,w1,w5,w49,w0,w3],[w1,w306,w5,w241,w0,w3],[w307,w1,w5,w241,w0,w3],[w1,w652,w2,w49,w0,w3],[w1,w653,w2,w49,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_15 : LevelN true s23_T 5 s23_d_5_15 := levelStep_fast (nl := 133) (nx := s23_x_4) (decHints s23_P 7 [8299570888076243679,55935559923999]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5 : List (List Nat) := ((((s23_d_5_0 ++ s23_d_5_1) ++ (s23_d_5_2 ++ s23_d_5_3)) ++ ((s23_d_5_4 ++ s23_d_5_5) ++ (s23_d_5_6 ++ s23_d_5_7))) ++ (((s23_d_5_8 ++ s23_d_5_9) ++ (s23_d_5_10 ++ s23_d_5_11)) ++ ((s23_d_5_12 ++ s23_d_5_13) ++ (s23_d_5_14 ++ s23_d_5_15))))
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_5_0 s23_l_5_1) (LevelN_append s23_l_5_2 s23_l_5_3)) (LevelN_append (LevelN_append s23_l_5_4 s23_l_5_5) (LevelN_append s23_l_5_6 s23_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s23_l_5_8 s23_l_5_9) (LevelN_append s23_l_5_10 s23_l_5_11)) (LevelN_append (LevelN_append s23_l_5_12 s23_l_5_13) (LevelN_append s23_l_5_14 s23_l_5_15))))
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 1012 = s23_d_5.length := by decide +kernel
def s23_d_6_0 : List (List Nat) := [[w7,w8,w13,w2,w4,w0,w3],[w7,w8,w2,w4,w0,w16,w3],[w11,w7,w8,w2,w4,w0,w3],[w37,w7,w8,w2,w4,w0,w3],[w7,w8,w42,w2,w4,w0,w3],[w7,w8,w2,w4,w0,w3,w46],[w10,w7,w8,w2,w4,w0,w3],[w68,w7,w8,w2,w4,w0,w3],[w6,w7,w8,w2,w0,w3],[w7,w8,w2,w4,w38,w0,w3],[w7,w8,w2,w4,w0,w3,w33],[w20,w7,w8,w2,w4,w0,w3],[w43,w7,w8,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w83,w3],[w308,w1,w8,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w3,w187],[w156,w1,w19,w2,w4,w0,w3],[w1,w19,w8,w13,w4,w0,w3],[w37,w1,w19,w8,w4,w0,w3],[w1,w19,w8,w4,w0,w3,w46],[w10,w1,w19,w8,w4,w0,w3],[w6,w1,w19,w8,w2,w0,w3],[w1,w8,w2,w4,w0,w145,w3],[w1,w8,w2,w274,w4,w0,w3],[w1,w8,w2,w4,w0,w3,w32],[w1,w8,w2,w4,w0,w32],[w1,w8,w2,w146,w4,w0],[w72,w26,w1,w2,w4,w0,w3],[w26,w1,w8,w13,w4,w0,w3],[w10,w26,w1,w8,w4,w0,w3],[w6,w26,w1,w8,w2,w0,w3],[w211,w1,w8,w2,w4,w0,w3],[w67,w1,w8,w2,w0,w3],[w1,w8,w2,w4,w0,w3,w212],[w72,w1,w69,w2,w4,w0,w3],[w6,w1,w69,w8,w2,w0,w3],[w1,w8,w123,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w3,w56],[w1,w8,w2,w4,w0,w56],[w1,w8,w2,w4,w0,w71],[w156,w28,w1,w2,w4,w0,w3],[w28,w6,w1,w8,w2,w0,w3],[w153,w1,w8,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w249,w3],[w406,w1,w8,w2,w4,w0,w3],[w6,w1,w78,w8,w2,w0,w3],[w1,w8,w309,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w310,w3],[w1,w8,w2,w4,w407,w0,w3],[w59,w1,w81,w2,w4,w0,w3],[w59,w72,w1,w2,w4,w0,w3],[w59,w6,w1,w8,w2,w0,w3],[w1,w5,w2,w4,w0,w408,w3],[w409,w1,w5,w2,w4,w0,w3],[w1,w5,w81,w13,w4,w0,w3],[w37,w1,w5,w81,w4,w0,w3],[w1,w5,w81,w4,w0,w3,w46],[w10,w1,w5,w81,w4,w0,w3],[w6,w1,w5,w81,w2,w0,w3],[w410,w1,w5,w2,w4,w0,w3],[w311,w1,w5,w2,w0,w3],[w1,w5,w157,w2,w4,w3,w33],[w1,w5,w411,w2,w4,w0,w3],[w72,w1,w5,w2,w4,w0,w132]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_0 : LevelN true s23_T 6 s23_d_6_0 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 132 [1580768963529407791,1208074674188385583,1975773823281110063,15201425299656609566,6904847668847376207,4247258709752197523,17779700699950022577,4539643939538702149,18428648928669574649,616953695141597002,16354663700444263600,8572759445551230748,18023651174820264799,16103746947299344449,17635075488812940320,6554630060009873286,4618617045170698399,9803205106510795062,63499379290335]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_1 : List (List Nat) := [[w1,w5,w2,w4,w0,w132],[w72,w1,w5,w2,w4,w0,w177],[w72,w6,w1,w5,w2,w0,w3],[w72,w1,w5,w2,w4,w3,w33],[w20,w72,w1,w5,w2,w4,w3],[w1,w5,w412,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w413,w3],[w156,w6,w1,w5,w2,w0,w3],[w97,w1,w5,w2,w4,w0,w3],[w23,w1,w5,w8,w2,w0,w3],[w1,w5,w414,w2,w4,w0,w3],[w64,w5,w8,w2,w4,w0,w3],[w1,w5,w415,w2,w4,w0,w3],[w1,w5,w416,w2,w4,w0,w3],[w1,w5,w8,w55,w2,w0,w3],[w417,w1,w5,w2,w4,w0,w3],[w1,w5,w271,w2,w4,w0,w3],[w18,w5,w8,w2,w4,w0,w3],[w1,w5,w107,w2,w4,w0,w3],[w1,w5,w202,w2,w4,w0,w3],[w188,w6,w1,w8,w2,w0,w3],[w6,w1,w198,w8,w2,w0,w3],[w6,w1,w5,w418,w2,w0,w3],[w204,w1,w5,w2,w4,w0,w3],[w1,w5,w8,w4,w0,w80,w3],[w30,w1,w5,w8,w4,w0,w3],[w58,w1,w5,w8,w2,w0,w3],[w1,w5,w272,w2,w4,w0,w3],[w1,w5,w273,w2,w4,w0,w3],[w1,w5,w8,w2,w49,w0,w3],[w1,w5,w419,w2,w4,w0,w3],[w1,w654,w8,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w408,w3],[w409,w1,w8,w2,w4,w0,w3],[w655,w1,w8,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w3,w656],[w657,w1,w8,w2,w4,w0,w3],[w156,w1,w81,w2,w4,w0,w3],[w1,w81,w8,w13,w4,w0,w3],[w37,w1,w81,w8,w4,w0,w3],[w1,w81,w8,w4,w0,w3,w46],[w10,w1,w81,w8,w4,w0,w3],[w6,w1,w81,w8,w2,w0,w3],[w1,w8,w2,w4,w0,w350,w3],[w1,w8,w2,w351,w4,w0,w3],[w1,w8,w2,w4,w0,w3,w133],[w1,w8,w2,w4,w0,w133],[w1,w8,w2,w277,w4,w0],[w72,w119,w1,w2,w4,w0,w3],[w119,w1,w231,w2,w4,w0,w3],[w119,w1,w8,w13,w4,w0,w3],[w10,w119,w1,w8,w4,w0,w3],[w6,w119,w1,w8,w2,w0,w3],[w72,w1,w157,w2,w4,w0,w3],[w410,w1,w8,w2,w4,w0,w3],[w311,w1,w157,w8,w2,w0,w3],[w311,w1,w8,w2,w0,w3],[w1,w8,w2,w4,w0,w3,w658],[w659,w1,w8,w2,w4,w0,w3],[w6,w1,w157,w8,w2,w0,w3],[w1,w157,w8,w2,w4,w3,w33],[w20,w1,w157,w8,w2,w4,w3],[w1,w8,w411,w2,w4,w0,w3],[w72,w1,w8,w2,w4,w0,w132]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_1 : LevelN true s23_T 6 s23_d_6_1 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 145 [7479583838926634908,836598210101370635,4778112497563416128,343106726691861682,9193807478599462836,2262210331163230387,6867232370530055352,12640446317650680898,2159111743167479832,2157528462767636510,17386415720671338286,16095335063858662941,12686634961821714145,10240615179171381177,10365315741312334779,13022756026017382334,18280078987431386612,2283301858115063768,16624112187513483083,1882749886717925872,310831]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_2 : List (List Nat) := [[w1,w8,w2,w4,w0,w3,w132],[w1,w8,w2,w4,w0,w132],[w660,w1,w8,w2,w4,w0,w3],[w72,w1,w8,w2,w4,w0,w177],[w1,w8,w2,w4,w0,w177],[w156,w72,w1,w2,w4,w0,w3],[w72,w6,w1,w8,w2,w0,w3],[w72,w1,w8,w2,w4,w3,w33],[w20,w72,w1,w8,w2,w4,w3],[w661,w1,w8,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w662,w3],[w663,w1,w8,w2,w4,w0,w3],[w6,w1,w231,w8,w2,w0,w3],[w1,w8,w412,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w413,w3],[w1,w8,w2,w4,w664,w0,w3],[w156,w6,w1,w8,w2,w0,w3],[w1,w13,w2,w201,w4,w0,w3],[w97,w1,w8,w2,w4,w0,w3],[w97,w1,w13,w2,w4,w0,w3],[w97,w1,w2,w4,w0,w3],[w11,w1,w8,w13,w4,w0,w3],[w23,w1,w8,w13,w2,w0,w3],[w23,w1,w8,w2,w0,w3],[w1,w8,w2,w4,w0,w3,w82],[w111,w1,w8,w2,w4,w0,w3],[w1,w8,w13,w4,w0,w16,w3],[w6,w1,w8,w13,w2,w0,w3],[w1,w414,w8,w2,w4,w0,w3],[w10,w1,w8,w4,w0,w16,w3],[w6,w1,w8,w2,w0,w16,w3],[w149,w1,w8,w2,w4,w0,w3],[w11,w64,w8,w2,w4,w0,w3],[w64,w8,w2,w4,w0,w3],[w1,w415,w8,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w3,w90],[w192,w1,w8,w2,w4,w0,w3],[w11,w37,w1,w8,w4,w0,w3],[w11,w1,w8,w4,w0,w3,w46],[w10,w11,w1,w8,w4,w0,w3],[w11,w6,w1,w8,w2,w0,w3],[w1,w416,w8,w2,w4,w0,w3],[w1,w8,w55,w2,w0,w3],[w1,w8,w2,w4,w0,w3,w120],[w6,w37,w1,w8,w2,w0,w3],[w417,w1,w8,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w193,w3],[w166,w1,w8,w2,w4,w0,w3],[w6,w1,w8,w42,w2,w0,w3],[w1,w271,w8,w2,w4,w0,w3],[w6,w1,w8,w2,w0,w3,w46],[w1,w8,w2,w4,w134,w0,w3],[w179,w1,w8,w2,w4,w0,w3],[w10,w18,w8,w2,w4,w0,w3],[w18,w8,w2,w4,w0,w3],[w10,w1,w100,w2,w4,w0,w3],[w10,w1,w107,w2,w4,w0,w3],[w1,w107,w8,w2,w4,w0,w3],[w1,w107,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w73,w3],[w1,w8,w2,w4,w44,w0,w3],[w10,w6,w1,w8,w2,w0,w3],[w1,w202,w8,w2,w4,w0,w3],[w1,w202,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_2 : LevelN true s23_T 6 s23_d_6_2 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 166 [14263427025757391231,17430265019236129225,6853901272080310264,17638622563786027487,7731467768567917312,719153034407047647,2157589118140084703,206884108653150191,207133689222540785,17777399737190657011,17777604657840955347,1869349808523329491,15275137771173740395,15415826746464021498,11524761987455777391,3022499049247469636,8643730478466726511,17994834947574338271,17777032354044013348,17777033821306765147,16133288509684281645,4475998058669083410,18222962395468136367,3387850479272587279,18379998220362169276,17996256566525763072,9796211957434098221,9160935142710097855,2512817474428514312,6]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_3 : List (List Nat) := [[w1,w8,w2,w4,w0,w180,w3],[w1,w8,w203,w2,w4,w0,w3],[w6,w68,w1,w8,w2,w0,w3],[w665,w6,w1,w8,w2,w0,w3],[w6,w1,w418,w8,w2,w0,w3],[w118,w6,w1,w8,w2,w0,w3],[w6,w1,w8,w2,w164,w0,w3],[w191,w6,w1,w8,w2,w0,w3],[w6,w1,w8,w103,w2,w0,w3],[w250,w6,w1,w8,w2,w0,w3],[w6,w1,w8,w2,w0,w3,w101],[w213,w6,w1,w8,w2,w0,w3],[w6,w1,w8,w2,w0,w167,w3],[w6,w1,w8,w2,w38,w0,w3],[w6,w1,w8,w2,w0,w3,w33],[w20,w6,w1,w8,w2,w0,w3],[w6,w43,w1,w8,w2,w0,w3],[w204,w1,w8,w2,w4,w0,w3],[w204,w1,w2,w4,w0,w3],[w1,w8,w4,w0,w80,w3],[w30,w1,w8,w2,w4,w0,w3],[w30,w1,w8,w4,w0,w3],[w58,w1,w8,w2,w0,w3],[w1,w8,w2,w4,w38,w0,w33],[w1,w272,w8,w2,w4,w0,w3],[w1,w8,w105,w2,w4,w0,w3],[w20,w1,w8,w2,w4,w0,w33],[w1,w273,w8,w2,w4,w0,w3],[w1,w8,w102,w2,w4,w0,w3],[w20,w1,w8,w2,w49,w0,w3],[w1,w8,w2,w49,w0,w3],[w20,w43,w1,w8,w2,w4,w0],[w1,w419,w8,w2,w4,w0,w3],[w1,w8,w96,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w287,w3],[w288,w1,w5,w2,w4,w0,w3],[w1,w61,w2,w4,w0,w3,w21],[w1,w61,w5,w4,w0,w16,w3],[w11,w1,w61,w5,w4,w0,w3],[w6,w1,w61,w5,w2,w0,w3],[w1,w2,w52,w4,w0,w29,w3],[w63,w1,w2,w4,w0,w29,w3],[w1,w2,w4,w0,w29,w3,w21],[w1,w5,w13,w2,w4,w29,w3],[w11,w1,w5,w2,w4,w29,w3],[w1,w5,w62,w2,w4,w0,w3],[w1,w5,w62,w4,w0,w29,w3],[w1,w5,w62,w4,w0,w3],[w115,w1,w5,w4,w0,w29,w3],[w6,w1,w5,w2,w0,w29,w3],[w6,w1,w5,w2,w29,w3],[w420,w1,w5,w2,w4,w0,w3],[w238,w1,w5,w2,w0,w3],[w11,w1,w85,w5,w2,w4,w3],[w6,w1,w85,w5,w2,w3],[w48,w1,w2,w4,w0,w3,w12],[w1,w2,w4,w0,w31,w3,w12],[w34,w1,w2,w4,w0,w12],[w1,w5,w42,w2,w4,w0,w12],[w68,w1,w5,w2,w4,w0,w12],[w1,w5,w130,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w3,w12],[w1,w5,w2,w4,w38,w0,w12],[w43,w1,w5,w2,w4,w0,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_3 : LevelN true s23_T 6 s23_d_6_3 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 184 [12303695840923820767,18024214824974951135,17513919216743330349,18240387375994239615,3313452650160129037,11514571805779222514,13837244654285741047,5461739070676399287,13797328532277623115,3415129239378386767,15850474823156364479,15346353140563274603,3887116014493378036,5346581006962879339,14064161290015920011,16370009408408137483,17384702720648098527,2934289779986919607,12989190064271737567,3311626628878315000,16370012087145827172,1982760256413032203,13633204998962732936,17415774763374997937,5748555234211214381,16116678505039524559,9159336038713585744,16804352950288965405,18249394502288489713,16137573900971795501,16117660689148514386,17389206333186682962,161984142910765]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_4 : List (List Nat) := [[w205,w1,w5,w2,w4,w0,w3],[w14,w5,w2,w4,w0,w12],[w48,w1,w2,w4,w0,w12],[w1,w2,w4,w0,w31,w12],[w1,w5,w13,w2,w4,w0,w12],[w1,w5,w2,w4,w0,w16,w12],[w11,w1,w5,w2,w4,w0,w12],[w37,w1,w5,w2,w4,w0,w12],[w1,w5,w130,w2,w4,w0,w12],[w289,w1,w5,w2,w4,w0,w12],[w6,w1,w5,w2,w0,w12],[w1,w5,w2,w4,w144,w0,w12],[w205,w1,w5,w2,w4,w0,w12],[w1,w27,w2,w52,w4,w0],[w1,w27,w5,w13,w2,w4,w0],[w1,w27,w5,w2,w4,w0,w16],[w11,w1,w27,w5,w2,w4,w0],[w37,w1,w27,w5,w2,w4,w0],[w6,w1,w27,w5,w2,w0],[w7,w15,w2,w52,w4,w0,w3],[w48,w7,w15,w2,w4,w0,w3],[w7,w15,w2,w4,w0,w31,w3],[w63,w7,w15,w2,w4,w0,w3],[w10,w7,w15,w5,w2,w4,w0],[w6,w7,w15,w5,w2,w0,w3],[w20,w7,w15,w5,w2,w4,w0],[w7,w1,w2,w283,w4,w0,w3],[w199,w7,w1,w2,w4,w0,w3],[w181,w7,w1,w2,w4,w0,w3],[w6,w7,w1,w2,w52,w0,w3],[w7,w1,w2,w4,w0,w125,w3],[w7,w1,w312,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w3,w251],[w6,w48,w7,w1,w2,w0,w3],[w7,w1,w24,w2,w4,w0,w3],[w7,w1,w24,w4,w0,w3],[w75,w7,w1,w4,w0,w3],[w6,w7,w1,w2,w0,w31,w3],[w182,w7,w1,w2,w4,w0,w3],[w7,w1,w214,w2,w4,w0,w3],[w7,w1,w66,w2,w0,w3],[w7,w1,w2,w4,w0,w3,w252],[w6,w63,w7,w1,w2,w0,w3],[w7,w14,w2,w4,w0,w3],[w7,w1,w42,w2,w4,w0,w21],[w10,w7,w1,w2,w4,w0,w21],[w7,w1,w189,w2,w4,w0,w3],[w6,w7,w1,w2,w0,w3,w21],[w7,w1,w2,w4,w38,w0,w21],[w20,w7,w1,w2,w4,w0,w21],[w7,w1,w2,w4,w421,w0,w3],[w194,w7,w1,w2,w4,w0,w3],[w7,w1,w135,w4,w0,w3],[w7,w1,w41,w2,w4,w0,w3],[w7,w1,w41,w4,w0,w3],[w7,w1,w2,w4,w0,w98,w3],[w7,w1,w286,w2,w4,w0,w3],[w10,w34,w7,w1,w2,w4,w0],[w6,w34,w7,w1,w2,w0,w3],[w20,w34,w7,w1,w2,w4,w0],[w1,w5,w2,w74,w4,w0,w3],[w23,w7,w1,w5,w2,w0,w3],[w1,w293,w5,w2,w4,w0,w3],[w230,w1,w5,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_4 : LevelN true s23_T 6 s23_d_6_4 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 307 [3448476373696092080,16097082087585837815,9180397484846740818,16106330182029199356,18194442636477266258,17360672107193884530,18325955518693302130,17321653360951504754,17953087473494988333,7124472706531635314,3410964307448901380,4984907365164731399,14179410662169980816,1974034578189113076,5971521433798309071,17898113091077746160,1006847411463427629,16068876528675512145,10017431499444190050,1215943509612355548,3244612624673070853,17429983659491843292,16073654031282325037,3406742191524934258,17968349256860773881,16094601701086400368,1223135078179010418,15217084191629538015,8277435336410030815,16135531380358700875,16108228901153611090,17532385307338340930,1294553988764477229,16084375160183794989,8277341434590064770,12759949947538726143,5023120464386912689,12762694331216558031,17522930568107076861,17962527625089366491,10662265417491472313,1454094918972179167,10158335350007597883,16094660001314669279,11068611603763105154,17361059366750190009,17084737174795116348,17479278955292654059,16089441667922237764,14917772303682895426,3312840489684563386,3314511747904818089,13387975796574052169,3311592880865364152,22311435935866678]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_5 : List (List Nat) := [[w294,w1,w5,w2,w4,w0,w3],[w7,w1,w5,w55,w2,w0,w3],[w1,w5,w2,w422,w4,w0,w3],[w1,w291,w5,w2,w4,w0,w3],[w7,w131,w5,w2,w4,w0,w3],[w53,w1,w5,w2,w4,w0,w3],[w7,w18,w5,w2,w4,w0,w3],[w183,w1,w5,w2,w4,w0,w3],[w6,w290,w1,w5,w2,w0,w3],[w6,w7,w1,w235,w2,w0,w3],[w148,w6,w7,w1,w2,w0,w3],[w1,w5,w2,w4,w0,w116,w3],[w7,w1,w5,w4,w0,w80,w3],[w30,w7,w1,w5,w4,w0,w3],[w58,w7,w1,w5,w2,w0,w3],[w1,w292,w5,w2,w4,w0,w3],[w7,w79,w5,w2,w4,w0,w3],[w174,w1,w5,w2,w4,w0,w3],[w7,w89,w5,w2,w4,w0,w3],[w7,w1,w5,w2,w49,w0,w3],[w423,w1,w5,w2,w4,w0,w3],[w1,w2,w77,w4,w0,w29,w3],[w1,w27,w2,w77,w4,w0,w3],[w1,w27,w2,w77,w4,w0],[w7,w15,w2,w77,w4,w0,w3],[w11,w7,w1,w77,w4,w0,w3],[w7,w1,w2,w367,w4,w0,w3],[w368,w7,w1,w2,w4,w0,w3],[w366,w7,w1,w2,w4,w0,w3],[w6,w7,w1,w2,w77,w0,w3],[w1,w61,w2,w4,w0,w3,w12],[w1,w61,w2,w4,w0,w12],[w7,w15,w61,w2,w4,w0,w3],[w7,w1,w666,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w287,w3],[w288,w7,w1,w2,w4,w0,w3],[w7,w667,w1,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w3,w668],[w236,w7,w1,w2,w4,w0,w3],[w7,w1,w61,w4,w0,w16,w3],[w11,w7,w1,w61,w4,w0,w3],[w6,w7,w1,w61,w2,w0,w3],[w1,w85,w2,w4,w0,w29,w3],[w1,w2,w4,w0,w29,w3,w12],[w1,w2,w4,w0,w29,w12],[w7,w15,w2,w4,w0,w29,w3],[w7,w1,w13,w2,w4,w29,w3],[w11,w7,w1,w2,w4,w29,w3],[w7,w1,w62,w2,w4,w0,w3],[w7,w1,w62,w4,w0,w29,w3],[w7,w1,w62,w4,w0,w3],[w115,w7,w1,w4,w0,w29,w3],[w115,w7,w1,w4,w0,w3],[w6,w7,w1,w2,w0,w29,w3],[w6,w7,w1,w2,w29,w3],[w7,w1,w2,w4,w0,w3,w424],[w369,w7,w1,w2,w4,w0,w3],[w7,w15,w85,w2,w4,w0,w3],[w420,w7,w1,w2,w4,w0,w3],[w238,w7,w1,w85,w2,w0,w3],[w238,w7,w1,w2,w0,w3],[w7,w1,w2,w4,w0,w3,w669],[w239,w7,w1,w2,w4,w0,w3],[w7,w1,w85,w13,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_5 : LevelN true s23_T 6 s23_d_6_5 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 294 [4778045623651983140,18176250006616417289,12190674106859611949,9524538720017191889,17537263004133593823,695856656736772009,17520460487038423775,8427137799316896100,9430259276539236612,16802349956940390684,1510765122894559279,5725497846648578783,5840596218487836145,16090545828348252383,16090601955938796194,1510573805203748002,3314247864606666233,3311747177564528458,16139979871230287770,16138981281271597682,3370937255056635554,11736339044786545375,18203427316791127550,16090004618412501805,3312312723599914418,3439898186967342987,17924224123759621560,3311495024280079149,3263752914497305799,11181872394524110320,12889288037409737972,3310969808355077631,14042008331208548124,805571225200635380,17997192854085550815,18285423646041156653,949696308875160621,16081560418503331983,17320050290701759442,10583188330170493997,5489316990784646654,5731812587175527135,18425034815960854003,3255525628627872813,14042095739081446111,3295277161836785143,15194930935504101165,15195106646148591100,13092455404650966522,17419803372651671989,13749221578854158324,3311503483727638961,11240190759369105277,16347946756880680655,13785337238302597008,18189787226088519093,16347885509205560877,1375350062897651]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_6 : List (List Nat) := [[w11,w7,w1,w85,w2,w4,w3],[w6,w7,w1,w85,w2,w0,w3],[w6,w7,w1,w85,w2,w3],[w1,w27,w2,w4,w0,w12],[w7,w15,w2,w4,w0,w12],[w7,w14,w2,w4,w0,w3,w12],[w7,w1,w42,w2,w4,w0,w12],[w7,w1,w2,w4,w0,w12,w46],[w10,w7,w1,w2,w4,w0,w12],[w68,w7,w1,w2,w4,w0,w12],[w7,w1,w130,w2,w4,w0,w3],[w6,w7,w1,w2,w0,w3,w12],[w7,w1,w2,w4,w38,w0,w12],[w7,w1,w2,w4,w0,w12,w33],[w20,w7,w1,w2,w4,w0,w12],[w43,w7,w1,w2,w4,w0,w12],[w7,w1,w2,w4,w144,w0,w3],[w205,w7,w1,w2,w4,w0,w3],[w7,w14,w2,w4,w0,w12],[w7,w1,w13,w2,w4,w0,w12],[w7,w1,w2,w4,w0,w16,w12],[w11,w7,w1,w2,w4,w0,w12],[w37,w7,w1,w2,w4,w0,w12],[w7,w1,w130,w2,w4,w0,w12],[w7,w1,w2,w4,w0,w12,w670],[w236,w7,w1,w2,w4,w0,w12],[w289,w7,w1,w2,w4,w0,w12],[w6,w7,w1,w2,w0,w12],[w7,w1,w2,w4,w144,w0,w12],[w7,w1,w2,w4,w0,w12,w424],[w239,w7,w1,w2,w4,w0,w12],[w205,w7,w1,w2,w4,w0,w12],[w7,w1,w136,w4,w0,w3],[w65,w7,w1,w2,w4,w0,w3],[w65,w7,w1,w4,w0,w3],[w7,w1,w2,w4,w0,w175,w3],[w240,w7,w1,w2,w4,w0,w3],[w7,w1,w27,w2,w4,w0,w46],[w10,w7,w1,w27,w2,w4,w0],[w6,w7,w1,w27,w2,w0,w3],[w7,w1,w27,w2,w4,w0,w33],[w20,w7,w1,w27,w2,w4,w0],[w7,w1,w27,w2,w136,w4,w0],[w7,w1,w27,w136,w4,w0],[w65,w7,w1,w27,w2,w4,w0],[w65,w7,w1,w27,w4,w0],[w7,w1,w27,w2,w4,w0,w175],[w240,w7,w1,w27,w2,w4,w0],[w7,w1,w27,w13,w2,w4,w0],[w7,w1,w27,w2,w4,w0,w16],[w11,w7,w1,w27,w2,w4,w0],[w37,w7,w1,w27,w2,w4,w0],[w6,w7,w1,w27,w2,w0],[w7,w15,w13,w2,w4,w0,w3],[w7,w15,w2,w4,w0,w16,w3],[w11,w7,w15,w2,w4,w0,w3],[w37,w7,w15,w2,w4,w0,w3],[w10,w7,w15,w2,w4,w0],[w6,w7,w15,w2,w0,w3],[w20,w7,w15,w2,w4,w0],[w7,w1,w2,w74,w4,w0,w3],[w1,w13,w2,w74,w4,w0,w3],[w1,w2,w74,w4,w0,w3],[w206,w1,w13,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_6 : LevelN true s23_T 6 s23_d_6_6 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 464 [17415908835105570415,2010028156234194477,17415908834331873503,10615230143676744973,16347906316022926233,14990686754965741463,14670405209884062932,14973956351558919417,18315575509957619195,869081786409917855,3310180008406872799,18131469043133243183,14919350177846128841,10369521369684629247,17637770556586457344,10317174690801479469,5511191180863286768,18315569723012281055,62819453266747291,17234710335645014937,16103600792299225823,4463352962017525746,279012336734560032,6934968118550694661,9240806216118502367,4336392164822691312,4464404925098034143,18387624101738982832,279077007046007823,18354346630698708476,13031080717879017533,13650159010104491505,2012262199490981361,17439028296616500251,4463915916197752840,16073696666465853424,17515588709640550386,8885951683509567805,16109446501969944396,11212727286778360018,14417112509607164313,18352347560263888383,13408306330515107373,13371536888158043646,5735782601103160510,16127739893464930708,17357222563802991074,2584944076934984876,4463388149796421872,11291126656500162449,12752594216257834907,2585008810682225631,10746679275232050675,17736265820568031053,17643345172560310845,17979000799402891712,16114510556943053373,7939279598814954146,4465076998908256991,2584860565153246146,17977857313927326615,18384784266651867460,1386528365888642605,17956764299526550495,16130920819795641149,591061499854583347,3737948740698546911,5522835849962439386,5827391953749016527,16137028559374889210,16112810602161617715,16113655028438138163,16079044709615267907,6070276445116232515,9529044257468595705,14742491890274925519,1124668128442004447,15293657278064455927,18321733055825261535,17317430814508577853,3327584886229729200,1083972293039678175,16074822593482604027,4466096745496572499,6043642949534998483,4465129775479893398,5998219675711539989,4465692722897084299,17372687802190520229,16108123720848236418,4467100101218532435,17883519508657987461,15267760009319997]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_7 : List (List Nat) := [[w11,w7,w1,w13,w4,w0,w3],[w23,w7,w1,w13,w2,w0,w3],[w23,w7,w1,w2,w0,w3],[w7,w1,w2,w4,w0,w3,w82],[w111,w7,w1,w2,w4,w0,w3],[w7,w1,w13,w4,w0,w16,w3],[w6,w7,w1,w13,w2,w0,w3],[w7,w1,w293,w2,w4,w0,w3],[w10,w7,w1,w4,w0,w16,w3],[w6,w7,w1,w2,w0,w16,w3],[w149,w7,w1,w2,w4,w0,w3],[w7,w230,w1,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w3,w90],[w192,w7,w1,w2,w4,w0,w3],[w11,w37,w7,w1,w4,w0,w3],[w11,w7,w1,w4,w0,w3,w46],[w10,w11,w7,w1,w4,w0,w3],[w11,w6,w7,w1,w2,w0,w3],[w7,w294,w1,w2,w4,w0,w3],[w7,w1,w55,w2,w0,w3],[w7,w1,w2,w4,w0,w3,w120],[w6,w37,w7,w1,w2,w0,w3],[w7,w1,w2,w422,w4,w0,w3],[w7,w1,w2,w4,w0,w193,w3],[w166,w7,w1,w2,w4,w0,w3],[w6,w7,w1,w42,w2,w0,w3],[w7,w1,w291,w2,w4,w0,w3],[w7,w131,w2,w4,w0,w3],[w6,w7,w1,w2,w0,w3,w46],[w7,w1,w2,w4,w134,w0,w3],[w179,w7,w1,w2,w4,w0,w3],[w10,w53,w1,w2,w4,w0,w3],[w7,w53,w1,w2,w4,w0,w3],[w53,w1,w2,w4,w0,w3],[w10,w94,w1,w2,w4,w0,w3],[w10,w7,w18,w2,w4,w0,w3],[w7,w18,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w73,w3],[w7,w1,w2,w4,w44,w0,w3],[w10,w6,w7,w1,w2,w0,w3],[w7,w183,w1,w2,w4,w0,w3],[w183,w1,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w180,w3],[w7,w1,w203,w2,w4,w0,w3],[w6,w68,w7,w1,w2,w0,w3],[w6,w7,w290,w1,w2,w0,w3],[w237,w6,w7,w1,w2,w0,w3],[w118,w6,w7,w1,w2,w0,w3],[w6,w7,w1,w2,w164,w0,w3],[w191,w6,w7,w1,w2,w0,w3],[w6,w7,w1,w103,w2,w0,w3],[w250,w6,w7,w1,w2,w0,w3],[w6,w7,w1,w2,w0,w3,w101],[w213,w6,w7,w1,w2,w0,w3],[w6,w7,w1,w2,w0,w167,w3],[w6,w7,w1,w2,w38,w0,w3],[w6,w7,w1,w2,w0,w3,w33],[w20,w6,w7,w1,w2,w0,w3],[w6,w43,w7,w1,w2,w0,w3],[w7,w1,w2,w4,w0,w116,w3],[w1,w2,w4,w0,w116,w3],[w7,w1,w4,w0,w80,w3],[w30,w7,w1,w2,w4,w0,w3],[w30,w7,w1,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_7 : LevelN true s23_T 6 s23_d_6_7 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 260 [11814547538521177588,13094848300014261215,17785523979832763381,5720484078526877229,17682222073856081397,4464673025546020413,7196722783965142918,1947312033907478009,18389287608581096415,4463154110362072637,4466554740968513411,16111132839008661718,16079044672564993891,2664365180370481523,17406310571409924027,16088339870440440893,3980607784506094195,17370543470906683641,17994611978003226413,6286445317002839869,16102407118266987487,18205588122207385715,17500965903867830093,17817329781648797170,16049162074815838013,4463435768918584820,7196707390789771140,18335244031053217274,18347384473424557885,5756991941641217853,16088021418355384088,12987803548618715267,4464338125375534521,16080170573742676983,17370555973579437187,9502410761980471753,4465464025873399286,6624001143104331672,1007543938271018831,8133466008777318167,13583946796520957682,4463261104997862897,16088843521444011992,4463229819679784835,18090708092117438233,6430560501320595773,6043561771593461983,17986109797859657969,17911905963621710141,16090170667587705149,4124728346759763186,17508189896740398329,1288489001679257]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_8 : List (List Nat) := [[w58,w7,w1,w2,w0,w3],[w7,w1,w2,w4,w38,w0,w33],[w7,w1,w292,w2,w4,w0,w3],[w7,w79,w2,w4,w0,w3,w33],[w7,w79,w2,w4,w0,w3],[w7,w1,w105,w2,w4,w0,w3],[w20,w7,w1,w2,w4,w0,w33],[w7,w174,w1,w2,w4,w0,w3],[w20,w7,w89,w2,w4,w0,w3],[w7,w89,w2,w4,w0,w3],[w7,w1,w102,w2,w4,w0,w3],[w20,w7,w1,w2,w49,w0,w3],[w7,w1,w2,w49,w0,w3],[w20,w43,w7,w1,w2,w4,w0],[w7,w423,w1,w2,w4,w0,w3],[w7,w1,w96,w2,w4,w0,w3],[w15,w5,w13,w25,w4,w0,w3],[w10,w15,w5,w25,w4,w0],[w6,w15,w5,w2,w25,w0,w3],[w20,w15,w5,w2,w25,w4,w0],[w671,w1,w5,w2,w4,w0,w3],[w67,w1,w5,w2,w25,w0,w3],[w1,w5,w24,w25,w4,w0,w3],[w1,w5,w2,w313,w4,w31,w3],[w106,w1,w5,w2,w4,w31,w3],[w1,w5,w2,w672,w4,w0,w3],[w122,w5,w2,w25,w4,w0,w3],[w1,w5,w123,w25,w4,w0,w3],[w1,w5,w2,w673,w4,w0,w3],[w1,w5,w2,w25,w4,w0,w56],[w1,w5,w2,w25,w4,w0,w71],[w1,w674,w5,w2,w4,w0,w3],[w1,w66,w5,w2,w25,w0,w3],[w106,w63,w1,w5,w2,w4,w3],[w153,w1,w5,w25,w4,w0,w3],[w675,w1,w5,w2,w4,w0,w3],[w14,w5,w2,w25,w4,w0,w3],[w10,w1,w5,w25,w4,w0,w21],[w1,w5,w2,w676,w4,w0,w3],[w152,w5,w2,w25,w4,w0,w3],[w1,w5,w2,w677,w4,w0,w3],[w1,w41,w5,w25,w4,w0,w3],[w1,w678,w5,w2,w4,w0,w3],[w10,w34,w1,w5,w25,w4,w0],[w314,w34,w1,w5,w2,w4,w0],[w1,w13,w25,w50,w4,w0,w3],[w54,w1,w13,w25,w4,w0,w3],[w226,w1,w5,w13,w4,w0,w3],[w23,w1,w5,w13,w25,w0,w3],[w1,w5,w25,w4,w0,w3,w82],[w111,w1,w5,w25,w4,w0,w3],[w106,w1,w5,w13,w4,w0,w3],[w6,w1,w5,w13,w25,w0,w3],[w10,w18,w5,w25,w4,w0,w3],[w10,w1,w40,w25,w4,w0,w3],[w10,w1,w51,w25,w4,w0,w3],[w10,w1,w5,w380,w4,w0,w3],[w1,w5,w25,w4,w44,w0,w3],[w10,w106,w1,w5,w4,w0,w3],[w10,w6,w1,w5,w25,w0,w3],[w679,w1,w5,w2,w0,w3],[w1,w5,w2,w313,w4,w3,w33],[w106,w6,w1,w5,w2,w0,w3],[w106,w1,w5,w2,w4,w3,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_8 : LevelN true s23_T 6 s23_d_6_8 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 156 [11056106139288558427,15653945591851466233,1290630886421164767,10655310225960661727,16806867096454118911,4464221661560389108,1890935859355622154,16118152104908071903,17767790396147254307,16094552193958364477,16122655703301486163,4464674420628518179,4463259665188194777,16103251552314122090,4463260523966625955,11808343931081920410,148267698726239179,12757414472667103249,14573076332924886813,16077899808950519019,4467469537477787043,17415168237127327499,8133266997141763242,16139963435519843069,4268841404521838499,4467341694886047967,12961090739105640267,6121886647571856884,149173624587]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_9 : List (List Nat) := [[w20,w106,w1,w5,w2,w4,w3],[w1,w5,w2,w4,w0,w680,w3],[w314,w6,w1,w5,w2,w0,w3],[w6,w1,w5,w103,w25,w0,w3],[w6,w1,w5,w2,w681,w0,w3],[w1,w2,w25,w4,w0,w154,w3],[w155,w1,w2,w25,w4,w0,w3],[w30,w1,w5,w25,w4,w0,w3],[w682,w1,w5,w2,w4,w0,w3],[w58,w1,w5,w2,w25,w0,w3],[w79,w5,w2,w25,w4,w0,w3],[w1,w5,w105,w25,w4,w0,w3],[w1,w5,w2,w683,w4,w0,w3],[w89,w5,w2,w25,w4,w0,w3],[w1,w5,w2,w684,w4,w0,w3],[w1,w5,w2,w25,w49,w0,w3],[w1,w5,w96,w25,w4,w0,w3],[w1,w5,w2,w685,w4,w0,w3],[w17,w5,w87,w2,w4,w0,w3],[w17,w1,w5,w2,w4,w0,w686],[w17,w1,w381,w5,w2,w4,w0],[w425,w1,w295,w2,w4,w0,w3],[w17,w126,w5,w2,w4,w0,w3],[w426,w427,w1,w2,w4,w0,w3],[w17,w5,w2,w91,w4,w0,w3],[w17,w1,w687,w2,w4,w0,w3],[w17,w688,w1,w2,w4,w0,w3],[w17,w1,w296,w5,w2,w0,w3],[w17,w1,w5,w2,w4,w0,w428],[w17,w1,w689,w5,w2,w4,w0],[w315,w1,w5,w2,w4,w70,w3],[w1,w296,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w428],[w88,w1,w5,w2,w4,w70,w3],[w17,w1,w5,w13,w4,w70,w3],[w6,w17,w1,w5,w2,w70,w3],[w1,w5,w13,w2,w4,w70,w3],[w1,w5,w13,w4,w0,w70,w3],[w11,w1,w5,w2,w4,w70,w3],[w37,w1,w5,w4,w0,w70,w3],[w1,w5,w4,w0,w70,w3,w46],[w10,w1,w5,w4,w0,w70,w3],[w6,w1,w5,w2,w0,w70,w3],[w6,w1,w5,w2,w70,w3],[w17,w64,w5,w2,w4,w0,w3],[w88,w1,w168,w5,w2,w4,w3],[w88,w64,w5,w2,w4,w0,w3],[w88,w1,w5,w104,w4,w0,w3],[w88,w1,w5,w13,w4,w0,w3],[w88,w37,w1,w5,w4,w0,w3],[w88,w1,w5,w4,w0,w3,w46],[w10,w88,w1,w5,w4,w0,w3],[w88,w6,w1,w5,w2,w0,w3],[w429,w17,w1,w5,w2,w0,w3],[w17,w1,w168,w5,w13,w4,w3],[w6,w17,w1,w168,w5,w2,w3],[w429,w1,w5,w2,w0,w3],[w11,w1,w168,w5,w2,w4,w3],[w6,w1,w168,w5,w2,w3],[w17,w5,w2,w316,w4,w0,w3],[w430,w1,w5,w2,w4,w0,w137],[w10,w17,w1,w5,w4,w0,w137],[w34,w1,w5,w2,w4,w0,w137],[w1,w5,w42,w2,w4,w0,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_9 : LevelN true s23_T 6 s23_d_6_9 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 80 [1004776725261545695,4999907542121429751,16108036595289815041,6463755668433110963,6121886865377833951,12961175377559596936,4466924177001758203,12961354496042131435,17906808956152311997,16950983521475631117,16089262173935612895,6856745773409628867,3177555135876828662,6344997383886373087,5239310401016]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_10 : List (List Nat) := [[w6,w1,w5,w2,w0,w3,w137],[w43,w1,w5,w2,w4,w0,w137],[w690,w1,w5,w2,w4,w0,w3],[w17,w18,w5,w2,w4,w0,w3],[w17,w1,w382,w2,w4,w0,w3],[w17,w1,w691,w2,w4,w0,w3],[w253,w1,w243,w5,w2,w4,w0],[w1,w5,w2,w4,w0,w383,w3],[w253,w6,w1,w5,w2,w0,w3],[w17,w1,w384,w2,w4,w0,w3],[w692,w17,w1,w2,w4,w0,w3],[w10,w17,w1,w243,w5,w4,w0],[w1,w5,w693,w2,w4,w0,w3],[w694,w1,w5,w2,w4,w0,w3],[w67,w17,w1,w5,w2,w0,w3],[w431,w1,w5,w2,w4,w0,w3],[w1,w695,w5,w2,w4,w0,w3],[w17,w1,w5,w24,w4,w0,w3],[w696,w1,w5,w2,w4,w0,w3],[w697,w1,w5,w2,w4,w0,w3],[w17,w1,w5,w123,w4,w0,w3],[w17,w1,w5,w2,w4,w0,w56],[w17,w1,w5,w2,w4,w0,w71],[w698,w1,w5,w2,w4,w0,w3],[w699,w1,w5,w2,w4,w0,w3],[w17,w1,w66,w5,w2,w0,w3],[w1,w5,w700,w2,w4,w0,w3],[w701,w1,w5,w2,w4,w0,w3],[w153,w17,w1,w5,w4,w0,w3],[w300,w1,w5,w2,w4,w0,w3],[w1,w702,w5,w2,w4,w0,w3],[w17,w14,w5,w2,w4,w0,w3],[w10,w17,w1,w5,w4,w0,w21],[w703,w1,w5,w2,w4,w0,w3],[w704,w1,w5,w2,w4,w0,w3],[w385,w1,w5,w2,w4,w0,w3],[w432,w1,w5,w2,w4,w0,w3],[w17,w1,w41,w5,w4,w0,w3],[w10,w34,w17,w1,w5,w4,w0],[w17,w1,w2,w50,w4,w0,w3],[w54,w17,w1,w2,w4,w0,w3],[w23,w17,w1,w5,w2,w0,w3],[w17,w5,w13,w91,w4,w0,w3],[w17,w1,w13,w50,w4,w0,w3],[w54,w17,w1,w13,w4,w0,w3],[w23,w17,w1,w5,w13,w0,w3],[w17,w1,w5,w4,w0,w3,w82],[w111,w17,w1,w5,w4,w0,w3],[w6,w17,w1,w5,w13,w0,w3],[w17,w1,w5,w4,w0,w3,w120],[w6,w37,w17,w1,w5,w0,w3],[w6,w17,w1,w5,w0,w3,w46],[w17,w1,w5,w4,w134,w0,w3],[w17,w1,w40,w2,w4,w0,w3],[w17,w1,w51,w2,w4,w0,w3],[w10,w17,w18,w5,w4,w0,w3],[w10,w17,w1,w40,w4,w0,w3],[w10,w17,w1,w51,w4,w0,w3],[w17,w1,w5,w4,w44,w0,w3],[w10,w6,w17,w1,w5,w0,w3],[w6,w705,w1,w5,w2,w0,w3],[w6,w706,w1,w5,w2,w0,w3],[w6,w17,w1,w5,w164,w0,w3],[w6,w17,w1,w5,w103,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_10 : LevelN true s23_T 6 s23_d_6_10 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 89 [4340893715294807000,17418441681890821087,14114136362826689597,288366991691036183,18353167104265269524,12772236872274447421,12961250042484375038,18141589477624373083,16088352543301951458,15798053955959125632,7909410596280251359,13746075799301828879,1992156412900031984,6848917250427314008,29613942]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_11 : List (List Nat) := [[w1,w5,w2,w4,w0,w707,w3],[w433,w1,w5,w2,w4,w0,w3],[w17,w1,w2,w4,w0,w154,w3],[w155,w17,w1,w2,w4,w0,w3],[w30,w17,w1,w5,w4,w0,w3],[w58,w17,w1,w5,w2,w0,w3],[w708,w1,w5,w2,w4,w0,w3],[w1,w709,w5,w2,w4,w0,w3],[w17,w1,w5,w105,w4,w0,w3],[w710,w1,w5,w2,w4,w0,w3],[w711,w1,w5,w2,w4,w0,w3],[w17,w1,w5,w2,w49,w0,w3],[w712,w1,w5,w2,w4,w0,w3],[w713,w1,w5,w2,w4,w0,w3],[w17,w1,w5,w96,w4,w0,w3],[w1,w5,w2,w4,w0,w714,w3],[w715,w1,w5,w2,w4,w0,w3],[w1,w19,w5,w104,w4,w0,w3],[w1,w5,w2,w716,w4,w0,w3],[w717,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w718,w3],[w1,w5,w2,w719,w4,w0,w3],[w1,w5,w2,w4,w0,w22,w32],[w1,w5,w2,w146,w4,w0,w22],[w26,w1,w5,w104,w4,w0,w3],[w1,w5,w2,w4,w0,w720,w3],[w1,w5,w721,w2,w4,w0,w3],[w67,w1,w5,w2,w0,w22,w3],[w93,w5,w2,w4,w0,w22,w3],[w1,w5,w24,w4,w0,w22,w3],[w75,w1,w5,w4,w0,w22,w3],[w122,w5,w2,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w22,w56],[w1,w5,w2,w4,w0,w71,w22],[w1,w66,w5,w2,w0,w22,w3],[w1,w434,w2,w4,w0,w435,w3],[w1,w5,w722,w4,w0,w22,w3],[w723,w1,w5,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w22,w724],[w1,w5,w2,w4,w0,w22,w725],[w436,w437,w1,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w726,w3],[w727,w1,w5,w2,w4,w0,w3],[w14,w5,w2,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w728,w3],[w438,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w729,w3],[w1,w5,w2,w4,w0,w730,w3],[w1,w5,w135,w4,w0,w22,w3],[w1,w41,w5,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w731,w3],[w1,w732,w5,w2,w4,w0,w3],[w195,w34,w1,w5,w2,w4,w0],[w1,w2,w50,w4,w0,w22,w3],[w54,w1,w2,w4,w0,w22,w3],[w23,w1,w5,w2,w0,w22,w3],[w171,w5,w2,w4,w0,w22,w3],[w1,w5,w104,w4,w0,w16,w3],[w64,w5,w2,w4,w0,w22,w3],[w11,w1,w5,w104,w4,w0,w3],[w1,w5,w55,w2,w0,w22,w3],[w1,w2,w439,w4,w0,w22,w3],[w440,w1,w2,w4,w0,w22,w3],[w1,w5,w104,w4,w0,w441,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_11 : LevelN true s23_T 6 s23_d_6_11 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 35 [1130436578524808514,12758930699293948033,9857040344791729821,194312786911]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_12 : List (List Nat) := [[w1,w104,w2,w439,w4,w0,w3],[w440,w1,w104,w2,w4,w0,w3],[w6,w1,w5,w104,w2,w0,w3],[w88,w442,w1,w5,w4,w0,w3],[w1,w5,w2,w4,w0,w733,w3],[w734,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w735,w3],[w736,w1,w5,w2,w4,w0,w3],[w18,w5,w2,w4,w0,w22,w3],[w1,w40,w2,w4,w0,w22,w3],[w1,w51,w2,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w443,w3],[w1,w5,w2,w4,w0,w737,w3],[w1,w185,w2,w4,w0,w22,w3],[w1,w207,w2,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w738,w3],[w1,w5,w739,w2,w4,w0,w3],[w6,w444,w5,w2,w0,w22,w3],[w6,w1,w5,w2,w0,w3,w215],[w195,w6,w1,w5,w2,w0,w3],[w1,w2,w4,w0,w22,w154,w3],[w155,w1,w2,w4,w0,w22,w3],[w1,w5,w4,w0,w22,w80,w3],[w30,w1,w5,w4,w0,w22,w3],[w58,w1,w5,w2,w0,w22,w3],[w1,w5,w2,w4,w38,w0,w215],[w79,w5,w2,w4,w0,w22,w3],[w1,w5,w2,w49,w0,w22,w3],[w254,w5,w2,w4,w0,w22,w3],[w195,w43,w1,w5,w2,w4,w0],[w1,w2,w4,w0,w22,w740,w3],[w741,w1,w2,w4,w0,w22,w3],[w1,w5,w4,w0,w22,w742,w3],[w743,w1,w5,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w445,w215],[w1,w5,w744,w2,w4,w0,w3],[w195,w446,w1,w5,w2,w4,w0],[w1,w5,w745,w2,w4,w0,w3],[w36,w1,w5,w447,w2,w0,w3],[w448,w36,w1,w5,w2,w0,w3],[w36,w1,w5,w2,w449,w0,w3],[w138,w36,w1,w5,w2,w0,w3],[w138,w1,w5,w52,w4,w0,w3],[w48,w138,w1,w5,w4,w0,w3],[w138,w1,w5,w4,w0,w3,w46],[w10,w138,w1,w5,w4,w0,w3],[w6,w138,w1,w5,w2,w0,w3],[w36,w1,w5,w2,w0,w3,w150],[w36,w1,w450,w5,w2,w0,w3],[w317,w47,w36,w5,w2,w0,w3],[w36,w1,w5,w746,w2,w0,w3],[w747,w36,w1,w5,w2,w0,w3],[w36,w1,w5,w2,w748,w0,w3],[w749,w36,w1,w5,w2,w0,w3],[w36,w1,w5,w2,w0,w3,w750],[w751,w36,w1,w5,w2,w0,w3],[w36,w1,w19,w5,w2,w0,w3],[w36,w1,w5,w2,w52,w0,w3],[w26,w36,w1,w5,w2,w0,w3],[w48,w36,w1,w5,w2,w0,w3],[w36,w1,w5,w2,w0,w31,w3],[w28,w36,w1,w5,w2,w0,w3],[w36,w1,w78,w5,w2,w0,w3],[w36,w1,w5,w2,w0,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_12 : LevelN true s23_T 6 s23_d_6_12 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 38 [3770077131886934544,4465465076056145400,15267023782474407757,17857862952128738053,16117606784639667517,4466959363595959251,16419858425863987181,1094972034924017]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_13 : List (List Nat) := [[w59,w36,w1,w5,w2,w0,w3],[w34,w36,w1,w5,w2,w0,w3],[w36,w1,w5,w2,w0,w16,w3],[w11,w36,w1,w5,w2,w0,w3],[w36,w1,w5,w42,w2,w0,w3],[w36,w1,w5,w2,w0,w3,w46],[w10,w36,w1,w5,w2,w0,w3],[w68,w36,w1,w5,w2,w0,w3],[w36,w1,w5,w2,w0,w3,w33],[w43,w36,w1,w5,w2,w0,w3],[w34,w1,w5,w2,w4,w0,w150],[w68,w1,w5,w2,w4,w0,w150],[w1,w5,w752,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w3,w150],[w1,w5,w753,w2,w4,w0,w3],[w1,w5,w2,w754,w0,w3],[w1,w5,w755,w2,w4,w0,w3],[w47,w5,w87,w2,w4,w0,w3],[w756,w1,w5,w2,w4,w0,w3],[w757,w1,w5,w2,w4,w0,w3],[w47,w1,w5,w2,w4,w0,w32],[w47,w1,w5,w2,w146,w4,w0],[w758,w1,w5,w2,w4,w0,w3],[w47,w1,w5,w24,w4,w0,w3],[w75,w47,w1,w5,w4,w0,w3],[w47,w1,w5,w2,w4,w0,w56],[w47,w1,w5,w2,w4,w0,w71],[w1,w5,w759,w2,w4,w0,w3],[w1,w760,w5,w2,w4,w0,w3],[w47,w14,w5,w2,w4,w0,w3],[w761,w1,w5,w2,w4,w0,w3],[w762,w1,w5,w2,w4,w0,w3],[w47,w1,w5,w135,w4,w0,w3],[w47,w1,w41,w5,w4,w0,w3],[w1,w5,w2,w763,w4,w0,w3],[w1,w764,w5,w2,w4,w0,w3],[w765,w1,w5,w2,w4,w0,w3],[w47,w18,w5,w2,w4,w0,w3],[w47,w1,w40,w2,w4,w0,w3],[w47,w1,w51,w2,w4,w0,w3],[w766,w1,w5,w2,w4,w0,w3],[w47,w1,w185,w2,w4,w0,w3],[w47,w1,w207,w2,w4,w0,w3],[w317,w6,w47,w5,w2,w0,w3],[w767,w1,w5,w2,w4,w0,w3],[w10,w1,w19,w5,w4,w0,w35],[w1,w5,w2,w768,w4,w0,w3],[w1,w5,w2,w386,w4,w0,w3],[w10,w26,w1,w5,w4,w0,w35],[w1,w5,w769,w2,w4,w0,w3],[w67,w1,w5,w2,w0,w3,w35],[w770,w1,w5,w2,w4,w0,w3],[w1,w5,w24,w4,w0,w3,w35],[w75,w1,w5,w4,w0,w3,w35],[w1,w5,w2,w4,w0,w771,w3],[w1,w5,w2,w4,w0,w772,w3],[w1,w66,w5,w2,w0,w3,w35],[w1,w5,w773,w2,w4,w0,w3],[w1,w2,w50,w4,w0,w3,w35],[w54,w1,w2,w4,w0,w3,w35],[w23,w1,w5,w2,w0,w3,w35],[w774,w1,w5,w2,w4,w0,w3],[w10,w1,w5,w4,w0,w16,w35],[w1,w5,w2,w4,w0,w775,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_13 : LevelN true s23_T 6 s23_d_6_13 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 76 [16419891549694125023,4465569579573047478,16420051939827638174,4544044648644304732,1147641642788666864,2237794171219688949,1454167891877182965,18401589209381010865,4464790422671019581,18363115080727159902,17527867079271607613,16420016755280154173,6417058471320055612,16072753196283891935,4398460771811]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_14 : List (List Nat) := [[w776,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w777,w3],[w10,w11,w1,w5,w4,w0,w35],[w1,w5,w55,w2,w0,w3,w35],[w1,w5,w2,w778,w4,w0,w3],[w166,w1,w5,w2,w4,w0,w35],[w6,w1,w5,w42,w2,w0,w35],[w1,w5,w2,w4,w44,w0,w35],[w10,w6,w1,w5,w2,w0,w35],[w1,w5,w2,w4,w0,w779,w3],[w6,w1,w5,w318,w2,w0,w3],[w1,w780,w2,w4,w0,w3,w35],[w1,w781,w2,w4,w0,w3,w35],[w6,w1,w5,w2,w0,w101,w35],[w6,w1,w5,w2,w0,w167,w35],[w6,w1,w5,w2,w0,w3,w782],[w6,w1,w5,w2,w0,w783,w3],[w6,w1,w5,w2,w38,w0,w35],[w20,w6,w1,w5,w2,w0,w35],[w6,w186,w1,w5,w2,w0,w3],[w30,w1,w5,w2,w4,w0,w35],[w30,w1,w5,w4,w0,w35],[w186,w1,w5,w2,w4,w38,w0],[w1,w5,w102,w2,w4,w0,w35],[w20,w186,w1,w5,w2,w4,w0],[w1,w2,w4,w0,w784,w3,w35],[w785,w1,w2,w4,w0,w3,w35],[w451,w1,w5,w2,w0,w3,w35],[w786,w1,w5,w2,w4,w0,w3],[w451,w1,w5,w2,w0,w3],[w1,w5,w787,w2,w4,w0,w3],[w121,w18,w5,w2,w4,w0,w3],[w121,w1,w387,w2,w4,w0,w3],[w388,w121,w1,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w788,w3],[w789,w1,w5,w2,w4,w0,w3],[w121,w1,w19,w5,w4,w0,w3],[w26,w121,w1,w5,w4,w0,w3],[w121,w1,w5,w4,w0,w16,w3],[w11,w121,w1,w5,w4,w0,w3],[w6,w121,w1,w5,w2,w0,w3],[w1,w69,w5,w2,w4,w95,w3],[w28,w1,w5,w2,w4,w95,w3],[w1,w5,w13,w2,w4,w95,w3],[w11,w1,w5,w2,w4,w95,w3],[w1,w5,w405,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w95,w3],[w6,w1,w5,w2,w95,w3],[w20,w1,w5,w2,w4,w0,w95],[w790,w1,w5,w2,w4,w0,w3],[w791,w1,w5,w2,w0,w3],[w28,w255,w1,w5,w2,w4,w3],[w11,w255,w1,w5,w2,w4,w3],[w6,w255,w1,w5,w2,w3],[w1,w5,w792,w2,w4,w0,w3],[w15,w5,w87,w2,w4,w0,w3],[w10,w15,w1,w19,w5,w4,w0],[w793,w1,w5,w2,w4,w0,w3],[w128,w15,w5,w2,w4,w0,w3],[w181,w15,w1,w5,w2,w4,w0],[w794,w1,w5,w2,w4,w0,w3],[w15,w1,w5,w2,w4,w0,w32],[w10,w26,w15,w1,w5,w4,w0],[w795,w1,w5,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_14 : LevelN true s23_T 6 s23_d_6_14 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 104 [18438826760588963860,17572891880340586045,16077637328232717216,17572776568553519248,17879151927421301490,17641689639697727293,11028745463121063741,17572868990730231553,3544684846548644100,1725968392152085471,12627515695970186207,12181660555683006475,4464385811247960287,1005080440813357231,16072380461003699641,4690234919702478067,3808668696299646449,462684]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_15 : List (List Nat) := [[w15,w126,w5,w2,w4,w0,w3],[w1,w5,w796,w2,w4,w0,w3],[w67,w15,w1,w5,w2,w0,w3],[w797,w1,w5,w2,w4,w0,w3],[w93,w15,w5,w2,w4,w0,w3],[w15,w1,w5,w24,w4,w0,w3],[w75,w15,w1,w5,w4,w0,w3],[w182,w15,w1,w5,w2,w4,w0],[w798,w1,w5,w2,w4,w0,w3],[w15,w1,w5,w2,w4,w0,w56],[w799,w1,w5,w2,w4,w0,w3],[w15,w208,w5,w2,w4,w0,w3],[w15,w1,w66,w5,w2,w0,w3],[w1,w5,w2,w800,w4,w0,w3],[w15,w5,w2,w91,w4,w0,w3],[w15,w1,w2,w50,w4,w0,w3],[w54,w15,w1,w2,w4,w0,w3],[w23,w15,w1,w5,w2,w0,w3],[w111,w15,w1,w5,w2,w4,w0],[w801,w1,w5,w2,w4,w0,w3],[w10,w15,w1,w5,w4,w0,w16],[w149,w15,w1,w5,w2,w4,w0],[w802,w1,w5,w2,w4,w0,w3],[w15,w64,w5,w2,w4,w0,w3],[w15,w1,w5,w2,w4,w0,w90],[w10,w11,w15,w1,w5,w4,w0],[w803,w1,w5,w2,w4,w0,w3],[w15,w1,w5,w55,w2,w0,w3],[w15,w1,w5,w2,w4,w0,w120],[w10,w200,w1,w5,w2,w4,w0],[w10,w15,w18,w5,w2,w4,w0],[w10,w15,w1,w40,w2,w4,w0],[w10,w15,w1,w51,w2,w4,w0],[w15,w1,w5,w2,w4,w44,w0],[w10,w6,w15,w1,w5,w2,w0],[w6,w804,w1,w5,w2,w0,w3],[w6,w15,w1,w5,w2,w0,w101],[w20,w6,w15,w1,w5,w2,w0],[w20,w373,w1,w5,w2,w4,w0],[w15,w1,w5,w102,w2,w4,w0],[w20,w15,w1,w5,w2,w49,w0],[w1,w87,w2,w4,w0,w3,w21],[w805,w1,w5,w2,w4,w0,w3],[w1,w5,w87,w13,w4,w0,w3],[w37,w1,w5,w87,w4,w0,w3],[w1,w5,w87,w4,w0,w3,w46],[w10,w1,w5,w87,w4,w0,w3],[w6,w1,w5,w87,w2,w0,w3],[w806,w1,w5,w2,w4,w0,w3],[w1,w2,w4,w0,w83,w3,w21],[w1,w5,w13,w2,w4,w83,w3],[w1,w5,w13,w4,w0,w83,w3],[w11,w1,w5,w2,w4,w83,w3],[w37,w1,w5,w4,w0,w83,w3],[w1,w5,w24,w4,w0,w83,w3],[w1,w5,w4,w0,w83,w3,w46],[w10,w1,w5,w4,w0,w83,w3],[w6,w1,w5,w2,w0,w83,w3],[w1,w807,w5,w2,w4,w0,w3],[w1,w342,w5,w2,w0,w3],[w11,w308,w1,w5,w2,w4,w3],[w808,w1,w5,w2,w4,w0,w3],[w1,w5,w42,w2,w4,w0,w187],[w6,w1,w5,w2,w0,w3,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_15 : LevelN true s23_T 6 s23_d_6_15 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 111 [17920176802613157697,12702171797649303341,17573005426309329949,17698933185468825021,791846143610831677,17239205446724563935,2611523682319811551,14214450333102371807,11834880399023033845,12387700532204564703,11808192267364140255,4890779719217119479,16071992806559333883,17693415743325860612,16129938866254626621,4464003873253489395,351255542134726469,3910256994460650996,16135202239206973323,351117061282200819,351025877662097176,3208844593022914042,3504]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_16 : List (List Nat) := [[w1,w5,w2,w4,w38,w0,w187],[w809,w1,w5,w2,w4,w0,w3],[w14,w1,w19,w2,w4,w0,w3],[w14,w19,w2,w4,w0,w3],[w163,w1,w2,w4,w0,w3],[w1,w19,w13,w4,w0,w3,w21],[w37,w1,w19,w4,w0,w3,w21],[w1,w19,w42,w2,w4,w0,w21],[w10,w1,w19,w2,w4,w0,w21],[w10,w1,w19,w4,w0,w21],[w6,w1,w19,w2,w0,w3,w21],[w1,w19,w2,w4,w38,w0,w21],[w20,w1,w19,w2,w4,w0,w21],[w23,w1,w19,w5,w2,w0,w3],[w1,w5,w13,w24,w4,w0,w3],[w1,w19,w13,w50,w4,w0,w3],[w23,w1,w19,w5,w13,w0,w3],[w1,w19,w5,w4,w0,w3,w82],[w111,w1,w19,w5,w4,w0,w3],[w6,w1,w19,w5,w13,w0,w3],[w1,w19,w5,w4,w0,w3,w120],[w6,w37,w1,w19,w5,w0,w3],[w6,w1,w19,w5,w0,w3,w46],[w1,w19,w5,w4,w134,w0,w3],[w18,w19,w5,w2,w4,w0,w3],[w10,w18,w19,w5,w4,w0,w3],[w10,w57,w19,w5,w4,w0,w3],[w10,w1,w19,w40,w4,w0,w3],[w1,w19,w5,w4,w44,w0,w3],[w10,w6,w1,w19,w5,w0,w3],[w6,w1,w810,w5,w2,w0,w3],[w6,w1,w19,w5,w164,w0,w3],[w6,w1,w19,w5,w103,w0,w3],[w1,w5,w2,w4,w0,w811,w3],[w30,w1,w19,w5,w4,w0,w3],[w58,w1,w19,w5,w2,w0,w3],[w812,w1,w5,w2,w4,w0,w3],[w1,w19,w5,w105,w4,w0,w3],[w1,w813,w5,w2,w4,w0,w3],[w1,w19,w5,w2,w49,w0,w3],[w1,w814,w5,w2,w4,w0,w3],[w1,w19,w5,w96,w4,w0,w3],[w1,w5,w2,w4,w0,w390,w3],[w28,w128,w1,w2,w4,w0,w3],[w128,w1,w78,w2,w4,w0,w3],[w6,w128,w1,w5,w2,w0,w3],[w1,w122,w2,w52,w4,w0,w3],[w1,w2,w52,w4,w0,w71],[w181,w28,w1,w2,w4,w0,w3],[w28,w6,w1,w2,w52,w0,w3],[w1,w244,w2,w52,w4,w0,w3],[w298,w1,w2,w4,w0,w3],[w1,w2,w52,w4,w0,w249,w3],[w6,w1,w78,w2,w52,w0,w3],[w1,w5,w2,w815,w4,w0,w3],[w357,w1,w5,w2,w0,w3],[w1,w816,w5,w2,w4,w0,w3],[w199,w6,w1,w5,w2,w0,w3],[w1,w358,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w817,w3],[w181,w6,w1,w5,w2,w0,w3],[w188,w6,w1,w2,w52,w0,w3],[w6,w1,w5,w2,w818,w0,w3],[w30,w1,w5,w52,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_16 : LevelN true s23_T 6 s23_d_6_16 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 189 [5616077031011798512,15834742045582285632,13764372515625174239,17299698200628235773,5616293160899280973,17587927914837761825,1504027788017196864,11623220081357573623,12776133524874134751,17424094638672450783,17387819603763122509,16087135035539395807,5620160372091711524,1503936815960890417,17586331423970635476,13816680838858936909,18353598808652271103,18428376427106607693,1504045380376932941,2656873126207420158,12822115346292883701,17398054030061555960,4679629574701548109,17329641333764169951,5710832441457877069,11695268948015661300,1303519410818010618,4904724717291373791,15154045556473613810,2656943401420596447,947127548583475803,3809782466060685552,16074277192750812656,5616609821463543588,3809837811850600418,11592115005234382612,5616728567634669041,1166681366355]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_17 : List (List Nat) := [[w819,w1,w5,w2,w4,w0,w3],[w58,w1,w5,w2,w52,w0,w3],[w1,w5,w2,w820,w4,w0,w3],[w1,w5,w2,w821,w4,w0,w3],[w1,w5,w2,w52,w49,w0,w3],[w1,w5,w2,w822,w4,w0,w3],[w823,w1,w5,w2,w4,w0,w3],[w1,w113,w2,w4,w0,w31,w3],[w34,w1,w113,w2,w4,w0,w3],[w1,w113,w5,w13,w4,w0,w3],[w10,w1,w113,w5,w4,w0,w3],[w6,w1,w113,w5,w2,w0,w3],[w343,w1,w5,w2,w4,w0,w3],[w1,w5,w13,w4,w0,w145,w3],[w10,w1,w5,w4,w0,w145,w3],[w6,w1,w5,w2,w0,w145,w3],[w1,w5,w2,w824,w4,w0,w3],[w344,w1,w5,w2,w0,w3],[w60,w1,w5,w2,w4,w0,w3],[w60,w5,w2,w4,w0,w3],[w1,w2,w4,w0,w31,w3,w32],[w34,w1,w2,w4,w0,w32],[w6,w1,w5,w2,w0,w3,w32],[w1,w5,w2,w4,w38,w0,w32],[w43,w1,w5,w2,w4,w0,w32],[w452,w1,w5,w2,w4,w0,w3],[w176,w5,w2,w4,w0,w32],[w60,w1,w5,w2,w4,w0,w32],[w60,w5,w2,w4,w0,w32],[w1,w2,w4,w0,w31,w32],[w6,w1,w5,w2,w0,w32],[w1,w5,w2,w4,w391,w0,w32],[w452,w1,w5,w2,w4,w0,w32],[w6,w1,w5,w2,w146,w0],[w26,w93,w1,w2,w4,w0,w3],[w26,w1,w13,w4,w0,w31,w3],[w26,w1,w24,w4,w0,w3],[w10,w26,w1,w4,w0,w31,w3],[w6,w26,w1,w2,w0,w31,w3],[w26,w1,w165,w2,w4,w0,w3],[w26,w1,w41,w4,w0,w3],[w26,w1,w2,w4,w0,w98,w3],[w26,w34,w1,w13,w4,w0,w3],[w6,w26,w34,w1,w2,w0,w3],[w20,w26,w34,w1,w2,w4,w0],[w1,w5,w13,w393,w4,w0,w3],[w26,w1,w13,w50,w4,w0,w3],[w26,w23,w1,w5,w13,w0,w3],[w26,w1,w5,w4,w0,w3,w82],[w111,w26,w1,w5,w4,w0,w3],[w6,w26,w1,w5,w13,w0,w3],[w10,w825,w1,w5,w4,w0,w3],[w10,w26,w18,w5,w4,w0,w3],[w10,w26,w57,w5,w4,w0,w3],[w10,w26,w1,w40,w4,w0,w3],[w26,w1,w5,w4,w44,w0,w3],[w10,w6,w26,w1,w5,w0,w3],[w6,w826,w1,w5,w2,w0,w3],[w148,w6,w26,w1,w2,w0,w3],[w6,w26,w1,w5,w103,w0,w3],[w1,w5,w2,w4,w0,w827,w3],[w30,w26,w1,w5,w4,w0,w3],[w58,w26,w1,w5,w2,w0,w3],[w1,w5,w2,w828,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_17 : LevelN true s23_T 6 s23_d_6_17 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 260 [3809872996225794352,10614414864338341367,8677059063285342091,18173396357546592496,8684911113480950605,13348629055709230175,16130588043046693629,17752176926053498420,17736386931129779277,5616236964121408333,17421406462099201092,17753191686460105805,1463090132480394317,18096674903272251163,812019041010245408,16106857943308431388,5619442161600559216,4962804845059825620,4601453902032031230,6655310068739603897,7411558628459864027,5617207952886593116,18249957216205387349,13814603702963283277,11911450732387454463,5616465697168097531,5616473134693629893,10758521934201544692,18110467209537985307,960637828713471776,12876274500856864540,16087410188329635315,16083565925803935540,6115858942142629716,17676058255413366271,307616558458877151,5616497607868757215,2760127562190167124,13929053338553763039,18308503946935952607,10083926744129049677,17898676518284322015,1004731861220431437,4442323788178296791,18042791847020684511,7268743063123506765,1975406727044325292,18182403310915249375,16085244743727716904,15172]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_18 : List (List Nat) := [[w26,w1,w5,w105,w4,w0,w3],[w829,w1,w5,w2,w4,w0,w3],[w26,w1,w5,w2,w49,w0,w3],[w830,w1,w5,w2,w4,w0,w3],[w26,w1,w5,w96,w4,w0,w3],[w831,w1,w5,w2,w4,w0,w3],[w59,w1,w126,w2,w4,w0,w3],[w6,w1,w126,w5,w2,w0,w3],[w832,w1,w5,w2,w4,w0,w3],[w59,w1,w2,w4,w0,w125,w3],[w1,w5,w13,w2,w4,w125,w3],[w11,w1,w5,w2,w4,w125,w3],[w6,w1,w5,w2,w0,w125,w3],[w1,w5,w833,w2,w4,w0,w3],[w359,w1,w5,w2,w0,w3],[w11,w1,w5,w312,w2,w4,w3],[w360,w1,w5,w2,w4,w0,w3],[w1,w5,w42,w2,w4,w0,w251],[w6,w1,w5,w2,w0,w3,w251],[w834,w1,w5,w2,w4,w0,w3],[w48,w1,w152,w2,w4,w0,w3],[w59,w6,w48,w1,w2,w0,w3],[w23,w48,w1,w5,w2,w0,w3],[w48,w18,w5,w2,w4,w0,w3],[w6,w835,w1,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w836,w3],[w30,w48,w1,w5,w4,w0,w3],[w58,w48,w1,w5,w2,w0,w3],[w1,w5,w837,w2,w4,w0,w3],[w838,w1,w5,w2,w4,w0,w3],[w48,w1,w5,w2,w49,w0,w3],[w839,w1,w5,w2,w4,w0,w3],[w1,w245,w2,w4,w0,w31,w3],[w1,w5,w840,w2,w4,w0,w3],[w6,w1,w5,w245,w2,w0,w3],[w1,w346,w5,w2,w4,w0,w3],[w211,w1,w5,w4,w0,w3,w46],[w10,w211,w1,w5,w4,w0,w3],[w6,w211,w1,w5,w2,w0,w3],[w67,w1,w841,w5,w2,w0,w3],[w67,w1,w5,w2,w842,w0,w3],[w67,w1,w843,w5,w2,w0,w3],[w67,w1,w5,w2,w0,w3,w844],[w67,w1,w5,w845,w2,w0,w3],[w67,w1,w5,w2,w0,w16,w3],[w11,w67,w1,w5,w2,w0,w3],[w67,w1,w5,w42,w2,w0,w3],[w67,w1,w5,w2,w0,w3,w46],[w10,w67,w1,w5,w2,w0,w3],[w68,w67,w1,w5,w2,w0,w3],[w67,w1,w5,w2,w0,w3,w33],[w43,w67,w1,w5,w2,w0,w3],[w846,w1,w5,w2,w4,w0,w3],[w1,w2,w4,w0,w31,w3,w212],[w1,w5,w42,w2,w4,w0,w212],[w1,w5,w847,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w3,w212],[w93,w1,w69,w2,w4,w0,w3],[w848,w1,w2,w4,w0,w3],[w849,w1,w5,w2,w4,w0,w3],[w1,w5,w850,w2,w4,w0,w3],[w1,w5,w2,w851,w4,w0,w3],[w852,w1,w5,w2,w4,w0,w3],[w18,w69,w5,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_18 : LevelN true s23_T 6 s23_d_6_18 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 65 [16108043340619669526,12143980284404956772,7268747323760145119,179022710316420606,12700279454443632671,142040267912246961,14012069631841272304,15780789744687336946,17614950291515405535,972929216350029]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_19 : List (List Nat) := [[w1,w853,w5,w2,w4,w0,w3],[w1,w5,w854,w2,w4,w0,w3],[w148,w6,w1,w69,w2,w0,w3],[w855,w1,w5,w2,w4,w0,w3],[w1,w5,w856,w2,w4,w0,w3],[w857,w1,w5,w2,w4,w0,w3],[w59,w93,w1,w2,w4,w0,w3],[w6,w93,w1,w5,w2,w0,w3],[w1,w152,w2,w4,w0,w31,w3],[w59,w1,w24,w2,w4,w0,w3],[w59,w1,w24,w4,w0,w3],[w59,w6,w1,w2,w0,w31,w3],[w23,w1,w5,w2,w0,w31,w3],[w858,w1,w5,w2,w4,w0,w3],[w1,w5,w24,w4,w0,w16,w3],[w11,w1,w5,w24,w4,w0,w3],[w1,w5,w55,w2,w0,w31,w3],[w1,w5,w859,w2,w4,w0,w3],[w37,w1,w5,w24,w4,w0,w3],[w1,w5,w2,w453,w4,w0,w3],[w1,w5,w24,w42,w4,w0,w3],[w1,w5,w24,w4,w0,w3,w46],[w10,w1,w5,w24,w4,w0,w3],[w68,w1,w5,w24,w4,w0,w3],[w6,w1,w5,w24,w2,w0,w3],[w1,w5,w24,w453,w4,w0,w3],[w431,w1,w5,w24,w4,w0,w3],[w1,w5,w860,w24,w4,w0,w3],[w1,w5,w24,w4,w0,w3,w861],[w862,w1,w5,w24,w4,w0,w3],[w863,w1,w5,w24,w4,w0,w3],[w6,w1,w5,w24,w0,w3],[w1,w5,w24,w4,w38,w0,w3],[w1,w5,w24,w4,w0,w3,w33],[w20,w1,w5,w24,w4,w0,w3],[w43,w1,w5,w24,w4,w0,w3],[w6,w75,w1,w5,w0,w3],[w75,w1,w5,w4,w38,w0,w3],[w75,w1,w5,w4,w0,w3,w33],[w20,w75,w1,w5,w4,w0,w3],[w43,w75,w1,w5,w4,w0,w3],[w864,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w865,w3],[w18,w5,w2,w4,w0,w31,w3],[w1,w5,w2,w4,w0,w392,w3],[w1,w5,w866,w2,w4,w0,w3],[w6,w1,w198,w2,w0,w31,w3],[w182,w6,w1,w5,w2,w0,w3],[w1,w5,w4,w0,w31,w80,w3],[w30,w1,w5,w4,w0,w31,w3],[w58,w1,w5,w2,w0,w31,w3],[w867,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w49,w0,w31,w3],[w1,w5,w2,w4,w0,w868,w3],[w182,w43,w1,w5,w2,w4,w0],[w1,w361,w5,w2,w4,w0,w3],[w1,w5,w869,w2,w4,w0,w3],[w870,w1,w5,w2,w4,w0,w3],[w63,w1,w122,w2,w4,w0,w3],[w1,w122,w2,w4,w0,w3,w21],[w6,w1,w122,w5,w2,w0,w3],[w1,w5,w2,w871,w4,w0,w3],[w1,w123,w2,w4,w0,w3,w21],[w1,w5,w123,w4,w0,w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_19 : LevelN true s23_T 6 s23_d_6_19 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 152 [2368798905949544209,5619004651542470474,8596807427783188327,10902635387448254347,13124861123725259999,16120439121079562498,14361404232043670644,15514336398960800017,6115704340437578575,8421704150277024799,17331223471172061983,5833585982535414068,5619073200369905146,9574547589543014823,9574460335354499313,6699689322541160899,3185416406815769823,4544930840136905425,15514321405758426609,9821771348968791900,14073169963584718047,16070678414306965535,9574433240333164932,9574442169570204695,482371714949795321,12738890703799519]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_20 : List (List Nat) := [[w11,w1,w5,w123,w4,w0,w3],[w6,w1,w5,w123,w2,w0,w3],[w454,w1,w5,w2,w4,w0,w3],[w1,w5,w42,w2,w4,w0,w56],[w68,w1,w5,w2,w4,w0,w56],[w1,w5,w455,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w3,w56],[w1,w5,w2,w4,w38,w0,w56],[w43,w1,w5,w2,w4,w0,w56],[w454,w1,w5,w2,w4,w0,w56],[w1,w5,w13,w2,w4,w0,w56],[w1,w5,w2,w4,w0,w16,w56],[w11,w1,w5,w2,w4,w0,w56],[w37,w1,w5,w2,w4,w0,w56],[w1,w5,w455,w2,w4,w0,w56],[w872,w1,w5,w2,w4,w0,w56],[w6,w1,w5,w2,w0,w56],[w194,w1,w5,w2,w4,w0,w56],[w1,w5,w13,w2,w4,w0,w71],[w1,w5,w2,w4,w0,w71,w16],[w11,w1,w5,w2,w4,w0,w71],[w37,w1,w5,w2,w4,w0,w71],[w6,w1,w5,w2,w0,w71],[w28,w1,w208,w2,w4,w0,w3],[w28,w1,w2,w4,w0,w3,w252],[w28,w14,w1,w2,w4,w0,w3],[w28,w14,w2,w4,w0,w3],[w28,w1,w42,w2,w4,w0,w21],[w10,w28,w1,w2,w4,w0,w21],[w28,w6,w1,w2,w0,w3,w21],[w28,w1,w2,w4,w38,w0,w21],[w20,w28,w1,w2,w4,w0,w21],[w28,w23,w1,w5,w2,w0,w3],[w28,w1,w5,w55,w2,w0,w3],[w1,w5,w2,w873,w4,w0,w3],[w1,w5,w2,w4,w0,w874,w3],[w269,w1,w5,w2,w4,w0,w3],[w28,w18,w5,w2,w4,w0,w3],[w875,w1,w5,w2,w4,w0,w3],[w28,w6,w1,w235,w2,w0,w3],[w28,w1,w5,w4,w0,w80,w3],[w28,w30,w1,w5,w4,w0,w3],[w28,w58,w1,w5,w2,w0,w3],[w28,w1,w5,w2,w49,w0,w3],[w1,w876,w5,w2,w4,w0,w3],[w6,w1,w208,w5,w2,w0,w3],[w1,w5,w877,w2,w4,w0,w3],[w1,w214,w5,w4,w0,w3,w46],[w10,w1,w214,w5,w4,w0,w3],[w6,w1,w214,w5,w2,w0,w3],[w1,w66,w5,w878,w2,w0,w3],[w1,w66,w5,w2,w879,w0,w3],[w880,w1,w66,w5,w2,w0,w3],[w1,w66,w5,w2,w0,w3,w881],[w882,w1,w66,w5,w2,w0,w3],[w1,w66,w5,w2,w0,w16,w3],[w11,w1,w66,w5,w2,w0,w3],[w1,w66,w5,w42,w2,w0,w3],[w1,w66,w5,w2,w0,w3,w46],[w10,w1,w66,w5,w2,w0,w3],[w68,w1,w66,w5,w2,w0,w3],[w1,w66,w5,w2,w0,w3,w33],[w43,w1,w66,w5,w2,w0,w3],[w362,w1,w5,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_20 : LevelN true s23_T 6 s23_d_6_20 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 144 [11241157134425542136,16091922790216125936,670461433205342084,5904945749552108767,8021461924980167903,5282157486844395960,16426480376509469919,14266910917820650719,5616520562629467931,710346419008233368,16130637458419982559,13670977493995993988,18283370800579738013,16130009287628929549,5616170017198309012,1005046947919033114,10727358641922289850,17853294625684322767,16071462458381769293,2235919426472768660,15432232829411459588,16086159538814578707,7203593312817593988,1087635877137105211,5616770096708603384,35168640078475130]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_21 : List (List Nat) := [[w1,w5,w883,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w3,w252],[w1,w5,w2,w884,w4,w0,w3],[w1,w5,w885,w2,w4,w0,w3],[w886,w1,w5,w2,w4,w0,w3],[w63,w18,w5,w2,w4,w0,w3],[w887,w1,w5,w2,w4,w0,w3],[w188,w6,w63,w1,w2,w0,w3],[w1,w5,w888,w2,w4,w0,w3],[w889,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w244,w2,w0,w3],[w1,w347,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w890,w3],[w891,w1,w5,w2,w4,w0,w3],[w153,w1,w5,w4,w0,w16,w3],[w11,w153,w1,w5,w4,w0,w3],[w6,w153,w1,w5,w2,w0,w3],[w892,w1,w5,w2,w4,w0,w3],[w1,w5,w893,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w249,w3],[w1,w894,w5,w2,w4,w0,w3],[w1,w895,w5,w2,w4,w0,w3],[w1,w348,w5,w2,w0,w3],[w1,w5,w2,w896,w4,w0,w3],[w23,w1,w78,w5,w2,w0,w3],[w897,w1,w5,w2,w4,w0,w3],[w1,w5,w898,w2,w4,w0,w3],[w1,w5,w899,w2,w4,w0,w3],[w1,w78,w5,w55,w2,w0,w3],[w6,w1,w5,w900,w2,w0,w3],[w297,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w209,w3],[w14,w1,w5,w42,w2,w4,w0],[w10,w14,w1,w5,w2,w4,w0],[w6,w14,w1,w5,w2,w0,w3],[w14,w1,w5,w2,w4,w38,w0],[w20,w14,w1,w5,w2,w4,w0],[w300,w14,w5,w2,w4,w0,w3],[w14,w5,w2,w389,w4,w0,w3],[w395,w14,w5,w2,w4,w0,w3],[w14,w297,w5,w2,w4,w0,w3],[w901,w14,w5,w2,w4,w0,w3],[w14,w5,w2,w4,w0,w209,w3],[w438,w14,w5,w2,w4,w0,w3],[w14,w299,w5,w2,w4,w0,w3],[w14,w5,w13,w2,w4,w0,w3],[w14,w5,w2,w4,w0,w16,w3],[w11,w14,w5,w2,w4,w0,w3],[w37,w14,w5,w2,w4,w0,w3],[w14,w5,w42,w2,w4,w0],[w10,w14,w5,w2,w4,w0],[w6,w14,w5,w2,w0,w3],[w14,w5,w2,w4,w38,w0],[w20,w14,w5,w2,w4,w0],[w23,w1,w5,w2,w0,w3,w21],[w902,w1,w5,w2,w4,w0,w3],[w1,w5,w13,w189,w4,w0,w3],[w10,w1,w5,w4,w0,w16,w21],[w1,w5,w2,w4,w0,w903,w3],[w904,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w905,w3],[w10,w11,w1,w5,w4,w0,w21],[w1,w5,w55,w2,w0,w3,w21],[w1,w5,w2,w906,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_21 : LevelN true s23_T 6 s23_d_6_21 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 263 [16107209762529999808,7717819856934796704,10020993664131533967,4690867454476400047,8884094493325057857,4466339357925284383,16094669134457200586,14392783026273409700,17868532605308074903,13692314827097727451,15730507318017030935,13033301848428029151,18280656580111989520,13033365587468688205,5426258639475046755,2141034373660914911,7473640980021227926,5619843121895150815,13033251962382782225,10817002659884506554,15059388284461167839,8906186356882846943,13033313912032827771,17971272699814584831,17738638733090950221,11478635271682407501,16139506119191355291,14186334408059778068,17781583353175064501,16126068634196868173,1128931121288837316,9208821081800954109,5971644797884358574,17964290084167472886,16112839271905209103,16103600793618087364,8978344755221481492,5618536638672053471,7411884792093841693,7378256144292369631,15339151003739617273,17786086132463290821,17366050922271075405,16947343072128105805,5616428047369286879,235]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_22 : List (List Nat) := [[w37,w1,w5,w189,w4,w0,w3],[w166,w1,w5,w2,w4,w0,w21],[w6,w1,w5,w42,w2,w0,w21],[w1,w5,w2,w4,w44,w0,w21],[w10,w6,w1,w5,w2,w0,w21],[w1,w5,w2,w907,w4,w0,w3],[w1,w5,w2,w4,w0,w908,w3],[w6,w1,w5,w189,w2,w0,w3],[w188,w6,w1,w2,w0,w3,w21],[w6,w1,w5,w2,w0,w101,w21],[w6,w1,w5,w2,w0,w167,w21],[w6,w1,w5,w2,w0,w909,w3],[w6,w1,w5,w2,w38,w0,w21],[w20,w6,w1,w5,w2,w0,w21],[w6,w194,w1,w5,w2,w0,w3],[w30,w1,w5,w2,w4,w0,w21],[w30,w1,w5,w4,w0,w21],[w194,w1,w5,w2,w4,w38,w0],[w1,w5,w102,w2,w4,w0,w21],[w20,w194,w1,w5,w2,w4,w0],[w1,w5,w2,w4,w0,w910,w3],[w911,w1,w5,w2,w4,w0,w3],[w363,w1,w5,w2,w0,w3],[w1,w912,w5,w2,w4,w0,w3],[w1,w5,w913,w2,w4,w0,w3],[w914,w1,w5,w2,w4,w0,w3],[w915,w1,w5,w2,w4,w0,w3],[w6,w1,w152,w5,w2,w0,w3],[w1,w5,w2,w916,w4,w0,w3],[w1,w5,w2,w4,w0,w917,w3],[w918,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w309,w2,w0,w3],[w919,w1,w5,w2,w4,w0,w3],[w1,w5,w920,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w310,w3],[w1,w5,w2,w4,w0,w921,w3],[w922,w1,w5,w2,w4,w0,w3],[w349,w1,w5,w2,w0,w3],[w1,w5,w923,w2,w4,w0,w3],[w59,w23,w1,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w924,w3],[w925,w1,w5,w2,w4,w0,w3],[w926,w1,w5,w2,w4,w0,w3],[w59,w1,w5,w55,w2,w0,w3],[w6,w927,w1,w5,w2,w0,w3],[w59,w148,w6,w1,w2,w0,w3],[w1,w928,w5,w2,w4,w0,w3],[w929,w1,w5,w2,w4,w0,w3],[w10,w1,w165,w5,w2,w4,w0],[w6,w1,w165,w5,w2,w0,w3],[w20,w1,w165,w5,w2,w4,w0],[w6,w1,w5,w135,w0,w3],[w1,w5,w108,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w456,w3],[w246,w1,w5,w2,w4,w0,w3],[w1,w41,w5,w13,w4,w0,w3],[w1,w41,w5,w4,w0,w16,w3],[w11,w1,w41,w5,w4,w0,w3],[w37,w1,w41,w5,w4,w0,w3],[w6,w1,w41,w5,w2,w0,w3],[w1,w41,w5,w108,w4,w0,w3],[w432,w1,w41,w5,w4,w0,w3],[w1,w397,w41,w5,w4,w0,w3],[w1,w41,w5,w4,w0,w456,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_22 : LevelN true s23_T 6 s23_d_6_22 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 137 [17637467422068884703,16129353808146862669,16077691911849294292,8918499093235613344,1007308016950494431,16122127941722497018,5616019437064925360,18218432141877108493,16105426556846350209,15946667752173992868,5616889943478630431,1712727812748926957,5062116357830474376,79775033941125915,17457107802535550779,12949461017765875277,13799838152538847692,2183666449815302834,17735152316632133652,5620124088302255693,12098040110871011166,12820924136212024826,5617712679692811774,165994382]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_23 : List (List Nat) := [[w246,w1,w41,w5,w4,w0,w3],[w930,w1,w41,w5,w4,w0,w3],[w6,w1,w41,w5,w0,w3],[w284,w1,w5,w2,w4,w0,w3],[w1,w5,w398,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w98,w3],[w20,w1,w5,w2,w4,w0,w98],[w1,w5,w285,w2,w4,w0,w3],[w399,w1,w5,w2,w4,w0,w3],[w364,w1,w5,w2,w0,w3],[w1,w5,w2,w227,w4,w0,w3],[w23,w34,w1,w5,w2,w0,w3],[w111,w34,w1,w5,w2,w4,w0],[w1,w931,w5,w2,w4,w0,w3],[w10,w34,w1,w5,w4,w0,w16],[w149,w34,w1,w5,w2,w4,w0],[w228,w1,w5,w2,w4,w0,w3],[w34,w1,w5,w2,w4,w0,w90],[w10,w11,w34,w1,w5,w4,w0],[w932,w1,w5,w2,w4,w0,w3],[w34,w1,w5,w55,w2,w0,w3],[w34,w1,w5,w2,w4,w0,w120],[w10,w933,w1,w5,w2,w4,w0],[w10,w34,w18,w5,w2,w4,w0],[w10,w34,w57,w5,w2,w4,w0],[w10,w34,w1,w51,w2,w4,w0],[w34,w1,w5,w2,w4,w44,w0],[w10,w6,w34,w1,w5,w2,w0],[w6,w934,w1,w5,w2,w0,w3],[w6,w34,w1,w5,w2,w0,w101],[w20,w6,w34,w1,w5,w2,w0],[w20,w935,w1,w5,w2,w4,w0],[w34,w1,w5,w102,w2,w4,w0],[w20,w34,w1,w5,w2,w49,w0],[w1,w2,w91,w50,w4,w0,w3],[w54,w1,w2,w91,w4,w0,w3],[w23,w1,w5,w2,w91,w0,w3],[w1,w2,w91,w201,w4,w0,w3],[w206,w1,w2,w91,w4,w0,w3],[w6,w1,w5,w2,w91,w0,w3],[w54,w1,w2,w50,w4,w0,w3],[w23,w1,w5,w2,w50,w0,w3],[w112,w1,w13,w2,w4,w0,w3],[w11,w1,w2,w50,w4,w0,w3],[w23,w1,w2,w50,w0,w3],[w1,w2,w50,w4,w0,w3,w82],[w256,w1,w2,w50,w4,w0,w3],[w1,w13,w24,w50,w4,w0,w3],[w112,w1,w2,w4,w0,w3],[w1,w42,w2,w50,w4,w0,w3],[w10,w1,w2,w50,w4,w0,w3],[w6,w1,w2,w50,w0,w3],[w1,w2,w50,w4,w0,w3,w33],[w43,w1,w2,w50,w4,w0,w3],[w1,w5,w13,w2,w4,w0,w139],[w1,w5,w13,w2,w140,w4,w0],[w54,w23,w1,w5,w2,w0,w3],[w1,w117,w13,w2,w4,w0,w3],[w54,w1,w13,w2,w4,w0,w139],[w54,w1,w13,w2,w140,w4,w0],[w11,w54,w1,w2,w4,w0,w3],[w54,w23,w1,w2,w0,w3],[w54,w1,w2,w4,w0,w3,w82],[w54,w256,w1,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_23 : LevelN true s23_T 6 s23_d_6_23 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 180 [6795367450091906271,2291854979868020211,2760137338858922486,16491906488820270010,14982998704488386045,10583361854047051546,3102784361742093816,2255724112631817439,2255726574742729951,9101197522041626603,1005926647792873394,17644970359091683131,17795093464885448180,1005066829688448269,16069264918377979723,5616661494880016628,5616300591015653503,16122690921693503391,17644830864666654820,16131698139099792119,11481180750293630708,9677655082310520304,423057293471768459,9436173575395340562,17727821044481127391,18039466395748495453,16107979439549866077,5618809942856038405,18160167021025210543,16122989990113169501,18315892998235420916,16069228295331242077,17444093997373503988,4710194267155280221,17804382311160288735,16078235440328470621,36413580280657173]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_24 : List (List Nat) := [[w1,w117,w2,w4,w0,w3],[w54,w1,w42,w2,w4,w0,w3],[w10,w54,w1,w2,w4,w0,w3],[w6,w54,w1,w2,w0,w3],[w54,w1,w2,w4,w0,w3,w33],[w43,w54,w1,w2,w4,w0,w3],[w11,w23,w1,w5,w2,w0,w3],[w1,w64,w5,w13,w4,w0,w3],[w11,w1,w5,w4,w0,w3,w82],[w118,w23,w1,w5,w13,w0,w3],[w23,w1,w5,w2,w0,w3,w82],[w23,w256,w1,w5,w2,w0,w3],[w23,w1,w936,w5,w2,w0,w3],[w23,w1,w5,w937,w2,w0,w3],[w23,w1,w938,w5,w2,w0,w3],[w23,w1,w5,w2,w0,w3,w939],[w23,w1,w5,w2,w940,w0,w3],[w23,w1,w5,w42,w2,w0,w3],[w10,w23,w1,w5,w2,w0,w3],[w23,w1,w5,w2,w0,w3,w33],[w43,w23,w1,w5,w2,w0,w3],[w374,w1,w5,w2,w4,w0,w3],[w1,w5,w4,w0,w16,w3,w82],[w1,w5,w42,w2,w4,w0,w82],[w6,w1,w5,w2,w0,w3,w82],[w1,w178,w5,w2,w4,w0,w3],[w178,w5,w2,w4,w0,w3],[w1,w5,w2,w278,w0,w3],[w171,w1,w5,w13,w4,w0,w3],[w232,w1,w5,w4,w0,w3],[w1,w5,w13,w2,w4,w193,w3],[w18,w5,w13,w2,w4,w0,w3],[w1,w40,w13,w2,w4,w0,w3],[w1,w51,w13,w2,w4,w0,w3],[w1,w5,w13,w2,w4,w73,w3],[w118,w6,w1,w5,w13,w0,w3],[w191,w6,w1,w5,w13,w0,w3],[w941,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w942,w4,w0,w3],[w10,w171,w1,w5,w4,w0,w3],[w6,w171,w1,w5,w2,w0,w3],[w10,w18,w5,w4,w0,w16,w3],[w10,w57,w5,w4,w0,w16,w3],[w10,w1,w40,w4,w0,w16,w3],[w10,w1,w51,w4,w0,w16,w3],[w10,w1,w5,w4,w0,w301,w3],[w10,w6,w1,w5,w0,w16,w3],[w6,w1,w5,w103,w0,w16,w3],[w6,w1,w5,w2,w38,w16,w3],[w6,w43,w1,w5,w2,w16,w3],[w149,w6,w1,w5,w2,w0,w3],[w1,w2,w4,w0,w154,w16,w3],[w155,w1,w2,w4,w0,w16,w3],[w30,w1,w5,w4,w0,w16,w3],[w58,w1,w5,w2,w0,w16,w3],[w943,w1,w5,w2,w4,w0,w3],[w1,w5,w105,w4,w0,w16,w3],[w1,w5,w2,w49,w0,w16,w3],[w1,w5,w2,w4,w0,w944,w3],[w1,w5,w96,w4,w0,w16,w3],[w149,w43,w1,w5,w2,w4,w0],[w1,w375,w5,w2,w4,w0,w3],[w37,w1,w64,w5,w4,w0,w3],[w1,w64,w5,w4,w0,w3,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_24 : LevelN true s23_T 6 s23_d_6_24 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 91 [17948498055866146560,16355690519265780061,6769158429284981263,1576208596215999681,170572830314395342,17676384849325580140,6148079744502936157,17300406304001844191,16098105147705483869,17679271622352603235,2476412219787538525,16078969035694810591,4542766291565277989,5935177123533839859,16084882806239071736,2886241597437574437,18385347285861934559,17655058310360925021,17825095533302059869,11504158704528466781,3]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_25 : List (List Nat) := [[w10,w1,w64,w5,w4,w0,w3],[w6,w1,w64,w5,w2,w0,w3],[w11,w302,w5,w2,w4,w0,w3],[w11,w1,w5,w2,w4,w0,w400],[w11,w1,w5,w2,w4,w0,w303],[w457,w1,w247,w2,w4,w0,w3],[w458,w1,w459,w2,w4,w0,w3],[w11,w1,w5,w96,w4,w0,w3],[w11,w1,w5,w2,w4,w193,w3],[w460,w1,w5,w2,w4,w0,w90],[w10,w11,w1,w5,w4,w0,w90],[w376,w1,w5,w2,w4,w0,w3],[w1,w5,w42,w2,w4,w0,w90],[w6,w1,w5,w2,w0,w3,w90],[w43,w1,w5,w2,w4,w0,w90],[w11,w110,w5,w2,w4,w0,w3],[w11,w1,w304,w2,w4,w0,w3],[w11,w1,w401,w2,w4,w0,w3],[w11,w1,w5,w105,w4,w0,w3],[w11,w1,w5,w2,w4,w73,w3],[w192,w1,w5,w2,w4,w0,w190],[w1,w110,w5,w2,w4,w0,w3],[w110,w5,w2,w4,w0,w3],[w192,w6,w1,w5,w2,w0,w3],[w11,w1,w2,w4,w0,w229,w3],[w402,w11,w1,w2,w4,w0,w3],[w11,w30,w1,w5,w4,w0,w3],[w10,w11,w1,w5,w4,w0,w190],[w11,w232,w1,w5,w4,w0,w3],[w11,w1,w5,w4,w0,w3,w120],[w11,w166,w1,w5,w2,w4,w3],[w11,w1,w5,w4,w0,w403,w3],[w11,w6,w1,w5,w0,w3,w46],[w11,w18,w5,w2,w4,w0,w3],[w11,w1,w40,w2,w4,w0,w3],[w11,w1,w51,w2,w4,w0,w3],[w11,w1,w5,w2,w4,w44,w3],[w10,w11,w18,w5,w4,w0,w3],[w10,w11,w57,w5,w4,w0,w3],[w10,w11,w1,w40,w4,w0,w3],[w10,w11,w1,w51,w4,w0,w3],[w10,w11,w1,w5,w4,w73,w3],[w10,w11,w1,w5,w4,w44,w3],[w10,w11,w6,w1,w5,w0,w3],[w11,w6,w1,w5,w164,w0,w3],[w11,w6,w1,w5,w103,w0,w3],[w11,w1,w2,w4,w0,w154,w3],[w155,w11,w1,w2,w4,w0,w3],[w11,w58,w1,w5,w2,w0,w3],[w11,w1,w5,w2,w49,w0,w3],[w6,w1,w461,w5,w2,w0,w3],[w1,w5,w55,w2,w945,w0,w3],[w1,w5,w55,w2,w946,w0,w3],[w947,w1,w5,w55,w2,w0,w3],[w1,w5,w55,w2,w0,w3,w948],[w949,w1,w5,w55,w2,w0,w3],[w1,w5,w55,w2,w0,w3,w33],[w43,w1,w5,w55,w2,w0,w3],[w377,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w3,w120],[w118,w6,w37,w1,w5,w0,w3],[w6,w43,w37,w1,w5,w2,w3],[w950,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w2,w316,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_25 : LevelN true s23_T 6 s23_d_6_25 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 99 [3701383436519208831,6770376847845619888,6769813898697502819,17909552782754832259,18101620170034811741,7869441954087880253,9243040046594799071,16383528327756989919,17302376629342451167,16088087068304942173,8498778529647686981,17889950785684784607,3216799346164995165,6769990901188740575,16455587090018662084,6187931591233191212,16070354135263043056,17679811852801000021,4998418959325061044,17750339052898702815,16092051823937090909,2021539603467333941,68]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_26 : List (List Nat) := [[w951,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w193,w3],[w1,w952,w5,w2,w4,w0,w3],[w1,w5,w279,w2,w0,w3],[w6,w1,w5,w2,w953,w0,w3],[w1,w5,w2,w4,w0,w404,w3],[w6,w131,w1,w5,w2,w0,w3],[w118,w6,w1,w5,w0,w3,w46],[w6,w1,w5,w2,w0,w954,w3],[w6,w179,w1,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w955,w3],[w280,w1,w5,w2,w0,w3],[w1,w956,w5,w2,w4,w0,w3],[w1,w18,w40,w2,w4,w0,w3],[w1,w18,w51,w2,w4,w0,w3],[w18,w5,w40,w2,w4,w0,w3],[w18,w40,w2,w4,w0,w3],[w18,w51,w5,w2,w4,w0,w3],[w18,w51,w2,w4,w0,w3],[w18,w5,w2,w4,w0,w73,w3],[w18,w5,w2,w4,w44,w0,w3],[w10,w18,w100,w2,w4,w0,w3],[w10,w94,w18,w2,w4,w0,w3],[w10,w6,w18,w5,w2,w0,w3],[w1,w18,w100,w2,w4,w0,w3],[w94,w1,w18,w2,w4,w0,w3],[w462,w1,w5,w2,w4,w0,w3],[w6,w1,w18,w5,w2,w0,w3],[w957,w18,w5,w2,w4,w0,w3],[w18,w5,w100,w2,w4,w0,w3],[w18,w100,w2,w4,w0,w3],[w958,w18,w5,w2,w4,w0,w3],[w94,w18,w5,w2,w4,w0,w3],[w94,w18,w2,w4,w0,w3],[w959,w18,w5,w2,w4,w0,w3],[w18,w5,w2,w4,w0,w443,w3],[w462,w18,w5,w2,w4,w0,w3],[w960,w18,w5,w2,w4,w0,w3],[w6,w18,w5,w2,w0,w3],[w57,w5,w40,w2,w4,w0,w3],[w57,w40,w2,w4,w0,w3],[w57,w51,w5,w2,w4,w0,w3],[w57,w51,w2,w4,w0,w3],[w57,w5,w2,w4,w0,w73,w3],[w57,w5,w2,w4,w44,w0,w3],[w10,w6,w57,w5,w2,w0,w3],[w1,w51,w40,w2,w4,w0,w3],[w1,w40,w2,w4,w0,w73,w3],[w1,w40,w2,w4,w44,w0,w3],[w10,w151,w1,w2,w4,w0,w3],[w10,w1,w41,w40,w4,w0,w3],[w10,w6,w1,w40,w2,w0,w3],[w151,w1,w2,w4,w0,w3],[w6,w1,w40,w2,w0,w3],[w1,w51,w2,w4,w0,w73,w3],[w1,w51,w2,w4,w44,w0,w3],[w10,w1,w210,w2,w4,w0,w3],[w10,w6,w1,w51,w2,w0,w3],[w1,w210,w2,w4,w0,w3],[w6,w1,w51,w2,w0,w3],[w10,w6,w1,w5,w2,w73,w3],[w961,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w73,w3],[w6,w1,w5,w2,w73,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_26 : LevelN true s23_T 6 s23_d_6_26 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 228 [9610106045758043583,13897922898712419828,3106256416786812402,8155446665605857503,17300953863627961311,4442323776042935645,11983510529743584847,5714494898468312543,6187751609297337935,18141572859946163710,12767141729063081565,6769119830063346655,7340592918422740949,99542489665723890,16106263952743710532,17538670086016193381,16097657226639918685,16084146421064071013,10835089394954990437,18115130981802160143,16599700661153547869,8493695470374184415,14012351815209495393,5619196970512808907,17279384122699937462,17777482287141616737,16093435097962724109,16100665493129396005,6867422867426768501,17723036037277671439,3433816566899115869,14365914870058847743,8493673852083494844,15518823895678803450,17824682682410594575,17439309933016117500,6773327817642849629,16129463883197177813,13944797048251424629,4061669095751028223,16116756192778515007,6770464808517092485,16069108456960155496,16089212999643823957,17907965201373726341,16072814392637603635,6772699018081202277,181233747918095688]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_27 : List (List Nat) := [[w10,w147,w1,w5,w2,w0,w3],[w10,w6,w1,w5,w2,w44,w3],[w1,w5,w2,w4,w0,w962,w3],[w147,w1,w5,w2,w0,w3],[w6,w1,w5,w2,w44,w3],[w6,w963,w1,w5,w2,w0,w3],[w964,w6,w1,w5,w2,w0,w3],[w10,w118,w6,w1,w5,w0,w3],[w10,w191,w6,w1,w5,w0,w3],[w1,w257,w965,w2,w4,w0,w3],[w966,w1,w257,w2,w4,w0,w3],[w967,w1,w5,w2,w4,w0,w3],[w6,w1,w257,w5,w2,w0,w3],[w248,w1,w2,w4,w0,w3],[w6,w1,w185,w2,w0,w3],[w1,w305,w2,w4,w0,w3],[w6,w1,w207,w2,w0,w3],[w968,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w180,w3],[w1,w5,w2,w969,w4,w0,w3],[w281,w1,w5,w2,w0,w3],[w6,w970,w1,w5,w2,w0,w3],[w6,w971,w1,w5,w2,w0,w3],[w972,w6,w1,w5,w2,w0,w3],[w6,w1,w5,w973,w2,w0,w3],[w6,w1,w5,w2,w0,w3,w974],[w6,w1,w975,w5,w2,w0,w3],[w6,w1,w5,w976,w2,w0,w3],[w6,w1,w5,w2,w0,w3,w275],[w6,w1,w5,w2,w0,w275],[w6,w1,w5,w2,w0,w276],[w6,w977,w1,w5,w2,w0,w3],[w6,w1,w978,w5,w2,w0,w3],[w979,w6,w1,w5,w2,w0,w3],[w6,w1,w980,w5,w2,w0,w3],[w6,w1,w5,w365,w0,w3],[w6,w1,w5,w162,w2,w0,w3],[w6,w1,w5,w162,w0,w3],[w6,w1,w5,w2,w0,w3,w981],[w6,w1,w5,w982,w2,w0,w3],[w6,w983,w1,w5,w2,w0,w3],[w6,w1,w5,w2,w0,w3,w984],[w6,w1,w353,w5,w2,w0,w3],[w6,w1,w5,w2,w0,w3,w985],[w6,w986,w1,w5,w2,w0,w3],[w987,w6,w1,w5,w2,w0,w3],[w6,w1,w988,w5,w2,w0,w3],[w6,w1,w5,w2,w0,w3,w989],[w6,w1,w5,w2,w990,w0,w3],[w6,w1,w103,w2,w463,w0,w3],[w6,w1,w2,w463,w0,w3],[w6,w464,w1,w103,w2,w0,w3],[w6,w464,w1,w2,w0,w3],[w6,w1,w5,w2,w0,w3,w991],[w6,w1,w992,w5,w2,w0,w3],[w6,w1,w5,w993,w2,w0,w3],[w20,w250,w6,w1,w5,w2,w0],[w6,w378,w1,w5,w2,w0,w3],[w6,w1,w5,w994,w2,w0,w3],[w6,w1,w5,w2,w0,w101,w33],[w6,w43,w1,w5,w2,w0,w101],[w6,w1,w379,w5,w2,w0,w3],[w6,w1,w5,w995,w2,w0,w3],[w213,w6,w1,w5,w2,w38,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_27 : LevelN true s23_T 6 s23_d_6_27 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 171 [18335807436556953055,16124960286495955037,3312546369773633397,9646596456135778098,17619171942235639290,16140406278959614781,5619477346715038468,6770462429692616605,10979199427490220984,13040882866865094879,16073658937325472521,6771647584120052869,16114001542562308056,6770234807897210501,6769313859230883832,11244910442816674569,17907402293565163634,2265792961851337741,17416404801051924213,13897927160487433037,13343596234629950043,14496518001237839354,7718040897792134650,13428843192577172191,6771884389079683313,16114154411916241433,17552180432502633109,17707043218427730189,18339747613784987709,61939882685057373]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_28 : List (List Nat) := [[w213,w20,w6,w1,w5,w2,w0],[w6,w1,w5,w2,w0,w996,w3],[w6,w1,w2,w0,w997,w3],[w998,w6,w1,w2,w0,w3],[w6,w1,w5,w0,w282,w3],[w109,w6,w1,w5,w2,w0,w3],[w109,w6,w1,w5,w0,w3],[w6,w1,w5,w2,w0,w167,w33],[w6,w1,w5,w2,w0,w258,w3],[w6,w1,w2,w0,w154,w3],[w155,w6,w1,w2,w0,w3],[w6,w1,w5,w0,w80,w3],[w30,w6,w1,w5,w2,w0,w3],[w30,w6,w1,w5,w0,w3],[w6,w79,w1,w5,w2,w0,w3],[w6,w1,w5,w105,w2,w0,w3],[w6,w1,w89,w5,w2,w0,w3],[w6,w1,w5,w102,w2,w0,w3],[w6,w1,w254,w5,w2,w0,w3],[w6,w1,w5,w96,w2,w0,w3],[w1,w2,w4,w0,w258,w999,w3],[w1000,w1,w2,w4,w0,w258,w3],[w1,w5,w1001,w2,w4,w0,w3],[w184,w1,w2,w4,w0,w3],[w1,w242,w2,w4,w0,w3],[w1,w233,w5,w2,w4,w0,w3],[w30,w1,w233,w5,w4,w0,w3],[w433,w30,w1,w5,w4,w0,w3],[w270,w30,w1,w5,w4,w0,w3],[w30,w1,w5,w1002,w4,w0,w3],[w1003,w30,w1,w5,w4,w0,w3],[w30,w1,w1004,w5,w4,w0,w3],[w58,w1,w1005,w5,w2,w0,w3],[w58,w1,w5,w1006,w2,w0,w3],[w58,w1,w1007,w5,w2,w0,w3],[w58,w1,w5,w2,w1008,w0,w3],[w58,w1,w5,w1009,w2,w0,w3],[w79,w1,w5,w2,w4,w38,w0],[w234,w1,w5,w2,w4,w0,w33],[w234,w1,w5,w2,w4,w0],[w20,w79,w1,w5,w2,w4,w0],[w1010,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w1011,w4,w0,w3],[w1,w89,w5,w2,w49,w0,w3],[w1012,w1,w5,w2,w4,w0,w3],[w1,w5,w465,w2,w49,w0,w3],[w20,w1,w306,w5,w4,w0,w3],[w20,w307,w1,w5,w4,w0,w3],[w1,w466,w5,w2,w49,w0,w3],[w1,w5,w2,w467,w49,w0,w3],[w1,w5,w102,w2,w49,w0,w3],[w1,w5,w2,w1013,w4,w0,w3],[w1,w5,w2,w49,w1014,w0,w3],[w1,w5,w2,w49,w1015,w0,w3],[w1016,w1,w5,w2,w49,w0,w3],[w1,w5,w2,w49,w1017,w0,w3],[w1018,w1,w5,w2,w49,w0,w3],[w20,w1,w254,w5,w2,w4,w0],[w1019,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w1020,w4,w0,w3],[w1,w96,w2,w1021,w4,w0,w3],[w1022,w1,w96,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_28 : LevelN true s23_T 6 s23_d_6_28 := levelStep_fast (nl := 1012) (nx := s23_x_5) (decHints s23_P 134 [8006169581552668152,13156667461354530546,8018363845568606641,17663382256455134708,17951227136574454109,4255688280665686829,17418297584492664031,1993227636630856998,17843073085783096091,5923886227868956989,17572844801621973279,10655300371146994609,12724743844502519285,18122374493557031188,16112111399754254685,17776797347827547541,4593576366109482889,18388189985495266015,9363282474730500173,6769092617607726303,10655397069102243610,3043852904365421917,6769937042775076885,16094279545655779146,106500855122846629,16]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6 : List (List Nat) := ((((s23_d_6_0 ++ (s23_d_6_1 ++ s23_d_6_2)) ++ ((s23_d_6_3 ++ s23_d_6_4) ++ (s23_d_6_5 ++ s23_d_6_6))) ++ ((s23_d_6_7 ++ (s23_d_6_8 ++ s23_d_6_9)) ++ ((s23_d_6_10 ++ s23_d_6_11) ++ (s23_d_6_12 ++ s23_d_6_13)))) ++ (((s23_d_6_14 ++ (s23_d_6_15 ++ s23_d_6_16)) ++ ((s23_d_6_17 ++ s23_d_6_18) ++ (s23_d_6_19 ++ s23_d_6_20))) ++ (((s23_d_6_21 ++ s23_d_6_22) ++ (s23_d_6_23 ++ s23_d_6_24)) ++ ((s23_d_6_25 ++ s23_d_6_26) ++ (s23_d_6_27 ++ s23_d_6_28)))))
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_6_0 (LevelN_append s23_l_6_1 s23_l_6_2)) (LevelN_append (LevelN_append s23_l_6_3 s23_l_6_4) (LevelN_append s23_l_6_5 s23_l_6_6))) (LevelN_append (LevelN_append s23_l_6_7 (LevelN_append s23_l_6_8 s23_l_6_9)) (LevelN_append (LevelN_append s23_l_6_10 s23_l_6_11) (LevelN_append s23_l_6_12 s23_l_6_13)))) (LevelN_append (LevelN_append (LevelN_append s23_l_6_14 (LevelN_append s23_l_6_15 s23_l_6_16)) (LevelN_append (LevelN_append s23_l_6_17 s23_l_6_18) (LevelN_append s23_l_6_19 s23_l_6_20))) (LevelN_append (LevelN_append (LevelN_append s23_l_6_21 s23_l_6_22) (LevelN_append s23_l_6_23 s23_l_6_24)) (LevelN_append (LevelN_append s23_l_6_25 s23_l_6_26) (LevelN_append s23_l_6_27 s23_l_6_28)))))
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_6 : 1854 = s23_d_6.length := by decide +kernel
def s23_d_7_0 : List (List Nat) := [[w7,w8,w2,w4,w0,w3],[w1,w19,w8,w2,w4,w0,w3],[w26,w1,w8,w2,w4,w0,w3],[w1,w69,w8,w2,w4,w0,w3],[w28,w1,w8,w2,w4,w0,w3],[w1,w78,w8,w2,w4,w0,w3],[w59,w1,w8,w2,w4,w0,w3],[w1,w5,w81,w2,w4,w0,w3],[w1,w5,w157,w2,w4,w0,w3],[w72,w1,w5,w2,w4,w0,w3],[w156,w1,w5,w2,w4,w0,w3],[w1,w5,w8,w13,w2,w4,w0,w3],[w1,w5,w8,w2,w4,w0,w16,w3],[w11,w1,w5,w8,w2,w4,w0,w3],[w37,w1,w5,w8,w2,w4,w0,w3],[w1,w5,w8,w42,w2,w4,w0,w3],[w1,w5,w8,w2,w4,w0,w3,w46],[w10,w1,w5,w8,w2,w4,w0,w3],[w68,w1,w5,w8,w2,w4,w0,w3],[w6,w1,w5,w8,w2,w0,w3],[w1,w5,w8,w2,w4,w38,w0,w3],[w1,w5,w8,w2,w4,w0,w3,w33],[w20,w1,w5,w8,w2,w4,w0,w3],[w43,w1,w5,w8,w2,w4,w0,w3],[w1,w81,w8,w2,w4,w0,w3],[w119,w1,w8,w2,w4,w0,w3],[w1,w157,w8,w2,w4,w0,w3],[w72,w1,w8,w2,w4,w0,w3],[w1,w231,w8,w2,w4,w0,w3],[w156,w1,w8,w2,w4,w0,w3],[w1,w8,w13,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w16,w3],[w11,w1,w8,w2,w4,w0,w3],[w37,w1,w8,w2,w4,w0,w3],[w1,w8,w42,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w3,w46],[w10,w1,w8,w2,w4,w0,w3],[w68,w1,w8,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_0 : LevelN true s23_T 7 s23_d_7_0 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 1101 [17429382324075496516,1580851378364817106,17091093499547480655,17820573245052536049,1157953192462540756,9152263350625699504,6866002757221068546,17784960561785554425,481902822109476005,17295140911713931487,38549633814880120,14970491902830178747,15050916686649061137,13475084565617096184,15050748941052193008,1005622925158549242,5516818344132415917,12707733984545868831,16098943705289907974,4751579609943771857,10879800459457851669,4030927279969568244,16071287748440295088,17081579550247289057,13475056002395136479,1139655925543345648,17294109412235141599,16275747356898582045,5413067817061577014,13475918023008317504,9732663752416538900,3919074711280940408,16203875547878063503,4540759495200873968,1234846065799282779,8469165869830918481,5038108871444471215,3003633079785948160,17729531614436260594,13975007602324950813,16077318918336540942,9159758207291094753,451557348084347359,2158764120279478822,10350669031883757231,1643002360301149972,72654671581339409,17424178405710992881,17581278747837248216,4737525257133297680,5692600442537574672,1165852938188400624,18137226147187056491,3799383389491229416,10341377046234541553,2390270486769634229,206903212182394353,12681005810179884022,3403579003038086699,12871140909414750716,839283955778762422,8046964600411414283,16275908446423998377,11503237954191109038,17380718901503348640,9181496013095420235,9159757244983702775,17371792306253791967,17698193074127072073,3310448096381931293,17415965439456075553,12745432210031189937,3311010900270249654,1359888493244170049,17779949349028719095,18235883603417554916,1996222181008150029,18137087374535670545,11239776000616952109,3615815162993451743,17370870949254992255,17389011656537882125,1006311386063266349,12965946062364925758,3543754202767406065,16078710462620875707,3521729344011940400,18240386954317409778,1927277935364885435,17308142549184164063,13096215650144220363,17777592158471715771,16135269088024927757,3311473055158236466,9795823953105395587,2165660992722049727,6866919465946854111,5442028814094168136,7731505379644519601,5468264901587820395,12760143460684477151,11886129911965998868,4818776539920419648,17501233804414422513,1387917908377788347,17396273205625332977,1230812226320936461,4764593194307608799,3310481274478773308,3312189578180161876,912531029164880260,18033221110976478527,4818652800063098835,13534439753475436028,17360602213826577119,4671626929319703597,3313437367851998989,3313448328598633444,3521574313112166165,18137327967250659007,16072297233852871981,16073729649678533970,17777601634732996178,3312207169944664999,13527592755320867717,18109782952144098015,1094643711654956711,12743987734202399555,16123746465572371387,13543781983398379090,16082621515458350923,16077494166186867474,18212665606275987794,3310509728023233572,7731461525191389462,5415066131073392491,1030122840326890207,15582310976097738975,16121625491059591127,13527614872836838754,4896745079776629471,16203782331987713867,13527535845522519739,13358484961082499807,17770998158737157626,7124631036143711789,13610124142453337597,3313878429816714934,9059842969406988278,16127722257639030699,16203896543822984994,13525641545504861692,4558050603435947195,16089972874339959796,7731410947313365618,5424354805371953003,13560131755946898143,8277578791652144308,6]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_1 : List (List Nat) := [[w6,w1,w8,w2,w0,w3],[w1,w8,w2,w4,w38,w0,w3],[w1,w8,w2,w4,w0,w3,w33],[w20,w1,w8,w2,w4,w0,w3],[w43,w1,w8,w2,w4,w0,w3],[w1,w61,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w29,w3],[w1,w85,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w12],[w1,w5,w2,w4,w0,w12],[w1,w27,w5,w2,w4,w0],[w7,w15,w5,w2,w4,w0,w3],[w7,w1,w2,w52,w4,w0,w3],[w48,w7,w1,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w31,w3],[w63,w7,w1,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w3,w21],[w34,w7,w1,w2,w4,w0,w3],[w7,w1,w5,w13,w2,w4,w0,w3],[w7,w1,w5,w2,w4,w0,w16,w3],[w11,w7,w1,w5,w2,w4,w0,w3],[w37,w7,w1,w5,w2,w4,w0,w3],[w7,w1,w5,w42,w2,w4,w0,w3],[w7,w1,w5,w2,w4,w0,w3,w46],[w10,w7,w1,w5,w2,w4,w0,w3],[w68,w7,w1,w5,w2,w4,w0,w3],[w6,w7,w1,w5,w2,w0,w3],[w7,w1,w5,w2,w4,w38,w0,w3],[w7,w1,w5,w2,w4,w0,w3,w33],[w20,w7,w1,w5,w2,w4,w0,w3],[w43,w7,w1,w5,w2,w4,w0,w3],[w7,w1,w2,w77,w4,w0,w3],[w7,w1,w61,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_1 : LevelN true s23_T 7 s23_d_7_1 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 1052 [9740717166165958155,18118790159988781791,3313931203159770925,6560346275847528423,9380429009262787663,3313139893763452410,16137573917684267524,5056962264050758226,17758501571323650783,18074215100930510684,1491055478045332580,13022089500756851615,3311482182097484724,4674572909900680088,17528255403202049203,15328217605922048860,12413978498262863096,14424452152463063748,5971698168074730481,292160919835638712,14937187580251266923,14466860495287145657,4818843002512064328,932472761198820285,10583191881034698347,14794197973931316402,17999141904638015688,11309858967556443916,1491973014449001183,10583260917138009585,12415038847983203509,16074488304628510027,1462325373553652866,699222265715371796,7578983645944235008,3310156378548689615,3310410566938259593,10583194202056875929,17384262966512251131,289595067413350701,3310402109854375684,11736127938563858425,5345195157370842610,7651041421848131314,4545280147745441671,2473672465492295429,11736228383166014175,5766031729950601224,12262727792836846303,1605105997291434107,3311483531891316244,4629785778864775370,16139262751076966240,14295776101730230450,12889132994198534260,34654427665094227,16166565829317224368,3310150961152601586,16077372219716919419,13487713328124786866,2183360909822178015,18099391610403212495,57139549939359590,53533022939114672,14041976095788614367,6642234143247445490,1592336682762313436,1808645392411941956,3314006948421780625,16130648108788865932,15921044558423374274,12686882240327383343,16197528060556149001,17320634442588295409,12771942392819539717,1810379838775811861,74577609711735519,17356615338866844404,16074423350550781717,18132300241394275538,16108300485391313709,360547525216564720,1441287318200835841,15195035389138039028,15194891916170944278,8002326796994285048,79607799071398673,2004910085574317044,15195003365627377073,16069134969131175948,16092469779959248880,76230101063039682,16802359498206909151,1446940705074393568,11461148678482237364,17938083172917849597,3311747821679361581,16073749688739880782,1445968515051816930,18006199526673480113,14923223681201188397,6921699475461431071,3312839446659703519,3312940882141962206,3310861852039049470,2446231812984141305,17434242691780775952,3399637316534137507,76349246390514399,2310628826644930305,17988185096485245663,16072906187208843196,6858407944103404786,1582385110264443437,11736152408021048109,10440152146288725822,4575426255787535375,1157596357346910024,1174017692586159600,13744370078313540353,3166838738728770046,17853100128688148736,16131662906356387629,795848118623125234,16076543981196618523,3311582905560331682,1953380248768428970,13569240883131506491,3310621329789350112,17090581941349981021,17360864129688198939,10830931372679429933,17294912824587259920,433297757929410621,1171004023259726815,5045121221499154448,15344721621711257872,1144722850897052383,4264328377998509023,11171653864815338995,16077297632001592816,1442823549411523075,16069054842716227060,17356820453510462192,16112718648635143610,16109397718213443331,698096356719196912,221766140537340059,1431878749766430528,17356691935561904132,8159948665076661744,11618716477436728287,12771629035617717753,942342002802693087]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_2 : List (List Nat) := [[w7,w1,w2,w4,w0,w29,w3],[w7,w1,w85,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w3,w12],[w7,w1,w2,w4,w0,w12],[w7,w1,w27,w2,w4,w0,w3],[w7,w1,w27,w2,w4,w0],[w7,w15,w2,w4,w0,w3],[w7,w1,w13,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w16,w3],[w11,w7,w1,w2,w4,w0,w3],[w37,w7,w1,w2,w4,w0,w3],[w7,w1,w42,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w3,w46],[w10,w7,w1,w2,w4,w0,w3],[w68,w7,w1,w2,w4,w0,w3],[w6,w7,w1,w2,w0,w3],[w7,w1,w2,w4,w38,w0,w3],[w7,w1,w2,w4,w0,w3,w33],[w20,w7,w1,w2,w4,w0,w3],[w43,w7,w1,w2,w4,w0,w3],[w15,w5,w2,w25,w4,w0,w3],[w1,w69,w5,w2,w25,w4,w0,w3],[w1,w5,w2,w25,w4,w0,w31,w3],[w28,w1,w5,w2,w25,w4,w0,w3],[w63,w1,w5,w2,w25,w4,w0,w3],[w1,w78,w5,w2,w25,w4,w0,w3],[w1,w5,w2,w25,w4,w0,w3,w21],[w59,w1,w5,w2,w25,w4,w0,w3],[w34,w1,w5,w2,w25,w4,w0,w3],[w1,w5,w13,w25,w4,w0,w3],[w10,w1,w5,w25,w4,w0,w3],[w1,w5,w2,w313,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_2 : LevelN true s23_T 7 s23_d_7_2 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 1048 [1431896230595653872,4467311204109639438,17362525488723984386,4463669621668314895,2584875137176428338,17808323210265885110,16110006922009084477,10377907003299658275,378031623590585311,1014399597932319711,4463319289810908190,16302460802153308114,18384783356621815631,17380481196524560372,17596653580242723645,12710070696716209908,1086457452671786759,17959928224339065134,3737841736046904125,12915754407076638201,13705544189389583327,14930522709784870393,16070037495873909476,4463986281319100739,4890666469461057348,16154761451712224773,4463876480911279298,17430274452652718963,4890884972847526973,15293657278066212346,5545125150335058911,6043572580723711790,11546658852539022834,13027576746778529792,16112505712528167244,10832247085961155667,4465729414559980379,11120477736990736517,16112151981951541212,17297393825102036051,14667673147646440253,4467100100223351086,15893594369500772853,14079342679924121033,4464584416215036397,9673153578216447846,16130514664585927132,13344125294181465091,4466921173059080957,17601420396771383762,16115636457923616402,15437761084051553123,16830794462335505145,4463133347349413365,4463110377721552647,2584938141613682743,5061473427113852402,4465710315450680260,16072884879968111687,3529052391811052915,18032299056452550137,11188979940825471907,17580434082925439551,4463237702604528397,4671453537648238519,10898141252241263885,14356905763095419803,12858023051693027551,8349563318566238645,14125280608917516446,6622248327178043584,17330941604273221467,4466730661935643129,18347457340281970625,5133535556634699325,16084674180957576091,16642352992068498563,3527179703320854000,17992133097192217012,16110442082063083021,11181647263079970947,17357734389336392671,4463605709579208253,14001577158546349864,5306152925805141772,13094686067622986956,4465803081837121013,13766934074071710152,17995275242825417695,4463237695088341821,9027417612649135592,11212783356297338779,17961474185577595871,6615521704554778381,4465804677855796123,10655298181574404905,7583492310820273652,13300220052121711616,13095888135463914170,11042255037943188981,13564698710176038815,13426320943773302458,16131627772217889514,11210730369575681520,17945599729917098395,4557653395294374205,1005909900067619828,14553731814393772527,4898178332786410236,738026224455629209,800279804323815195,17343162319968132894,4465217733975042621,5695833336898117514,1431892967394752188,17418273951947026877,17527431089652454205,7196670007214818271,18047014311779033272,16111695791606716221,4466326041610026371,11808379115552366346,11808168663568760317,305674166792871839,17986138388823321929,10643096165582576445,12961242564611773881,16112652271481648564,11050494249694696816,14212781272868877561,5308735974538362352,4465235328810796204,16112746942805827467,17704618666596627312,12961242852374558477,4463255513379474842,10145270703800442811,9745213762143368159,12812491345157397403,882126977610150117,17928073294657747673,16109631835677336637,14924082145463697251,16071407797773000593,17986132872515326659,14503576473936935997,15651202743909985690,16112166693709602712,15446322240586289603,4464269880426481091,7333482931813243980,17570446363056797276,17523378872771443773,14114046777950837821,16078164871799913979,4463103498467299011,2378231822301781773,17675852227177954801,4463102884286979389,16073502367319523709,4463649616444144083,16078146248808465597,17301913685640486355,4916870925048347965,17430020501403845180,1941682825133239869,16419946386564637663,1016397223998659318,12366389745439794143,16420051939827638084,12331663087410339628,16959498414161834510,1161365564386262514,1161350507829387042,4347165802065028063,2719116380405321989,17572893500237816868,1005981731076321824,351983850999]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_3 : List (List Nat) := [[w106,w1,w5,w2,w4,w0,w3],[w314,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w2,w25,w0,w3],[w1,w5,w2,w25,w4,w38,w0,w3],[w1,w5,w2,w25,w4,w0,w3,w33],[w20,w1,w5,w2,w25,w4,w0,w3],[w43,w1,w5,w2,w25,w4,w0,w3],[w425,w17,w1,w5,w2,w4,w0,w3],[w17,w1,w5,w295,w2,w4,w0,w3],[w426,w17,w1,w5,w2,w4,w0,w3],[w17,w427,w1,w5,w2,w4,w0,w3],[w315,w17,w1,w5,w2,w4,w0,w3],[w315,w1,w5,w2,w4,w0,w3],[w17,w1,w5,w2,w4,w0,w70,w3],[w1,w5,w2,w4,w0,w70,w3],[w88,w17,w1,w5,w2,w4,w0,w3],[w88,w1,w5,w2,w4,w0,w3],[w17,w1,w168,w5,w2,w4,w0,w3],[w1,w168,w5,w2,w4,w0,w3],[w430,w17,w1,w5,w2,w4,w0,w3],[w17,w1,w5,w2,w4,w0,w3,w137],[w1,w5,w2,w4,w0,w3,w137],[w253,w17,w1,w5,w2,w4,w0,w3],[w253,w1,w5,w2,w4,w0,w3],[w17,w1,w243,w5,w2,w4,w0,w3],[w17,w1,w19,w5,w2,w4,w0,w3],[w48,w17,w1,w5,w2,w4,w0,w3],[w17,w1,w69,w5,w2,w4,w0,w3],[w17,w1,w5,w2,w4,w0,w31,w3],[w28,w17,w1,w5,w2,w4,w0,w3],[w63,w17,w1,w5,w2,w4,w0,w3],[w17,w1,w78,w5,w2,w4,w0,w3],[w17,w1,w5,w2,w4,w0,w3,w21],[w59,w17,w1,w5,w2,w4,w0,w3],[w34,w17,w1,w5,w2,w4,w0,w3],[w17,w1,w5,w13,w2,w4,w0,w3],[w17,w1,w5,w13,w4,w0,w3],[w11,w17,w1,w5,w2,w4,w0,w3],[w37,w17,w1,w5,w4,w0,w3],[w17,w1,w5,w42,w2,w4,w0,w3],[w17,w1,w5,w4,w0,w3,w46],[w10,w17,w1,w5,w2,w4,w0,w3],[w10,w17,w1,w5,w4,w0,w3],[w6,w17,w1,w5,w2,w0,w3],[w17,w1,w5,w2,w4,w38,w0,w3],[w17,w1,w5,w2,w4,w0,w3,w33],[w20,w17,w1,w5,w2,w4,w0,w3],[w43,w17,w1,w5,w2,w4,w0,w3],[w47,w5,w2,w4,w0,w22,w3],[w1,w19,w5,w2,w4,w0,w22,w3],[w1,w5,w2,w52,w4,w0,w22,w3],[w26,w1,w5,w2,w4,w0,w22,w3],[w48,w1,w5,w2,w4,w0,w22,w3],[w1,w69,w5,w2,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w22,w31,w3],[w28,w1,w5,w2,w4,w0,w22,w3],[w63,w1,w5,w2,w4,w0,w22,w3],[w1,w434,w5,w2,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w22,w435,w3],[w436,w1,w5,w2,w4,w0,w22,w3],[w437,w1,w5,w2,w4,w0,w22,w3],[w1,w78,w5,w2,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w22,w3,w21],[w59,w1,w5,w2,w4,w0,w22,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_3 : LevelN true s23_T 7 s23_d_7_3 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 842 [17601230631633731780,14079996430394752573,4464707563765494240,16965306010639131262,4557074860168134128,6937350794396365791,17688036126293516561,12350747779614007101,16077883595483766630,16101133374930990835,15182444354015000819,11725714731522110141,4463826687844354827,17488520992517174782,4465868645644070717,3239177901634876079,16136184111818470191,16086644503378604019,16419914255595610116,5616884976054314278,16079244710195224368,351022406625801220,16104957990810886902,350999403414096132,351001152691745274,5619653269078798539,94011563645406432,5781589623166801119,8469165818658181393,6058713024499487967,16078217860757046069,8164448082304390420,1503938462076902925,12776142685477096952,1504115748900061396,5616237778469735932,5616209155184713697,16085734502910288721,54646685985273108,16102769160274964497,17793934073206461716,17808604439837484255,2656931194433650717,18024777428110266945,1175689156914098765,5618056402770732033,6184090953891141058,2656963409816650207,238113550838909631,9036428483432341302,16073364813903176740,5617679643086971700,5617826600793005891,5616945736956863827,17783750991665225587,437154878733067085,6247422824777501792,14073175998022265702,16128320427568084541,90424881253199412,5333633068081480927,15925085481999396865,16073686054406866143,451731063741215812,10686470465505412319,16076519019667670239,16451069808486505540,1154414581285602527,17592553217165942582,384177077930112333,16075410711962342623,2543953356122957908,9317371537644670451,5619178277445848565,12837052436168302021,6874169747747653816,16138360182771109366,4345504008350452260,5617782065874293983,6860756785815298582,6071070410199134438,5618826434119214303,13988818215862656978,1005097466818088435,2657037253578121064,7268642732720992501,17459878732062024758,10384733460378036916,3901489198539538911,10384724905186968563,5056049821580223711,5618632920256536372,5617172102741374630,18258964832071232438,16999714403049748045,18236446669920666079,4554510397183586893,16115372553406455467,17800281779589741057,15940295109839361869,12732162825211816925,1504168525539106640,2656942519098691071,12951284761922237374,16088632414979666144,16086687304916006500,16097921100596245620,10902649379049383796,16120439111939317558,16667248101042760820,16086704898827314399,17475337789160501380,2158728483429372749,253572688570867632,5616008905805300959,613860646635565416,1982955649905558751,16077152338410229232,4617667328630709892,10727320659966334175,17582409433142542658,5617625932117264717,16070977481063743337,16107491241784897684,2238070546740935060,14505514653498119391,16072666330864869136,5617730497391054484,190522282410447114,1287391]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_4 : List (List Nat) := [[w34,w1,w5,w2,w4,w0,w22,w3],[w1,w5,w13,w2,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w22,w16,w3],[w11,w1,w5,w2,w4,w0,w22,w3],[w37,w1,w5,w2,w4,w0,w22,w3],[w1,w5,w104,w2,w4,w0,w22,w3],[w1,w5,w104,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w22,w441,w3],[w88,w1,w5,w2,w4,w0,w22,w3],[w442,w1,w5,w2,w4,w0,w22,w3],[w1,w5,w42,w2,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w22,w3,w46],[w10,w1,w5,w2,w4,w0,w22,w3],[w68,w1,w5,w2,w4,w0,w22,w3],[w6,w1,w5,w2,w0,w22,w3],[w1,w5,w2,w4,w38,w0,w22,w3],[w1,w5,w2,w4,w0,w22,w3,w33],[w20,w1,w5,w2,w4,w0,w22,w3],[w43,w1,w5,w2,w4,w0,w22,w3],[w1,w5,w2,w4,w0,w445,w22,w3],[w1,w5,w2,w4,w0,w22,w3,w215],[w1,w5,w2,w4,w0,w3,w215],[w195,w1,w5,w2,w4,w0,w22,w3],[w195,w1,w5,w2,w4,w0,w3],[w446,w1,w5,w2,w4,w0,w22,w3],[w47,w1,w5,w447,w2,w4,w0,w3],[w47,w448,w1,w5,w2,w4,w0,w3],[w47,w1,w5,w2,w449,w4,w0,w3],[w47,w138,w1,w5,w2,w4,w0,w3],[w138,w1,w5,w2,w4,w0,w3],[w47,w36,w1,w5,w2,w0,w3],[w36,w1,w5,w2,w0,w3],[w47,w1,w5,w2,w4,w0,w3,w150],[w1,w5,w2,w4,w0,w3,w150],[w1023,w1,w5,w2,w4,w0,w3],[w47,w1,w450,w5,w2,w4,w0,w3],[w47,w1,w19,w5,w2,w4,w0,w3],[w47,w1,w5,w2,w52,w4,w0,w3],[w26,w47,w1,w5,w2,w4,w0,w3],[w48,w47,w1,w5,w2,w4,w0,w3],[w47,w1,w5,w2,w4,w0,w31,w3],[w28,w47,w1,w5,w2,w4,w0,w3],[w47,w1,w78,w5,w2,w4,w0,w3],[w47,w1,w5,w2,w4,w0,w3,w21],[w59,w47,w1,w5,w2,w4,w0,w3],[w34,w47,w1,w5,w2,w4,w0,w3],[w47,w1,w5,w2,w4,w0,w16,w3],[w11,w47,w1,w5,w2,w4,w0,w3],[w47,w1,w5,w42,w2,w4,w0,w3],[w47,w1,w5,w2,w4,w0,w3,w46],[w10,w47,w1,w5,w2,w4,w0,w3],[w68,w47,w1,w5,w2,w4,w0,w3],[w6,w47,w1,w5,w2,w0,w3],[w47,w1,w5,w2,w4,w0,w3,w33],[w43,w47,w1,w5,w2,w4,w0,w3],[w1,w19,w5,w2,w4,w0,w3,w35],[w1,w5,w2,w52,w4,w0,w3,w35],[w26,w1,w5,w2,w4,w0,w3,w35],[w48,w1,w5,w2,w4,w0,w3,w35],[w1,w69,w5,w2,w4,w0,w3,w35],[w1,w5,w2,w4,w0,w31,w3,w35],[w28,w1,w5,w2,w4,w0,w3,w35],[w63,w1,w5,w2,w4,w0,w3,w35],[w1,w1024,w5,w2,w4,w0,w3,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_4 : LevelN true s23_T 7 s23_d_7_4 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 694 [7660043911384311007,11880366409428651505,3529596012231020025,18204921115575318258,5666899474883205709,16149330995684052004,17664488983103856477,17560906187180809037,14106755917911175757,411198662648918275,3624830922716106225,16084152126585472780,5619829191741406977,11880332324761624570,16883415288764911100,2578228182407574029,13033198196123743455,16078601970996535081,16130572204135807924,2361257775517888180,2505372605384959199,6651241351090521311,13046377847258438923,13165393496415884624,16085462636686364146,17925697863422965444,6754359280589053005,16087944521342305503,6716103320699535044,16084061939660997855,16077091951985574100,5617348690509165268,10226634561757771357,1157531665651127519,5616571335399953631,7389683255916070764,1226202599759148598,4915547575141999200,9965892633354618467,7138732609335661023,17540043719256657398,15339050452685000013,2719415464963821594,17677417222107160332,291621604295667997,7364548981285015569,6905390338973753539,8150936865907559925,5617408585975915743,17711898627356358061,5617464614764010829,5814346499452026190,7948281310577381557,5618115525683858935,8855448463195494302,13045533217669244127,5619899559918301664,5616257975554727918,5617102399669663007,5617946825248268111,5618791251140539775,16095008408472969135,3842666555672231412,5617867003093494956,423337600301928687,9732382114780751392,1227447868197197191,8469165824041493072,7302807549941843423,6769001835718578655,423283724350588224,6769215823873704261,8096892542663925600,2234225623419969360,17460913555643452927,1085647120941186381,16118486403793243638,16167356439003724805,6847124007982988560,16114706380893414384,16086881916779979764,211692281187467541,6770338599479342303,17723035912282431297,15043980844445462349,16083517413044122304,16080371708459177493,2473437120802517220,6770432057972037087,16080970944685667473,13933559656895599076,17667587656992022354,6422660009391275853,6178359649595105759,3336592465354663261,5814344709180355925,2159718965602767029,16070547665696173234,16096727164223754277,3629321170745430565,1523869334855081744,2728906522684756464,17742253848897908759,2728906510798266973,16075066868927426587,102612261]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_5 : List (List Nat) := [[w1025,w1,w5,w2,w4,w0,w3,w35],[w1,w5,w13,w2,w4,w0,w3,w35],[w1,w5,w2,w4,w0,w16,w3,w35],[w11,w1,w5,w2,w4,w0,w3,w35],[w37,w1,w5,w2,w4,w0,w3,w35],[w1,w5,w42,w2,w4,w0,w35],[w10,w1,w5,w2,w4,w0,w35],[w1,w5,w318,w2,w4,w0,w3,w35],[w1,w5,w318,w2,w4,w0,w3],[w1026,w1,w5,w2,w4,w0,w3,w35],[w6,w1,w5,w2,w0,w3,w35],[w1,w5,w2,w4,w38,w0,w35],[w20,w1,w5,w2,w4,w0,w35],[w1,w5,w2,w4,w468,w0,w3,w35],[w1,w5,w2,w4,w468,w0,w3],[w186,w1,w5,w2,w4,w0,w3,w35],[w186,w1,w5,w2,w4,w0,w3],[w121,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w95,w3],[w255,w1,w5,w2,w4,w0,w3],[w15,w1,w19,w5,w2,w4,w0,w3],[w15,w1,w5,w2,w52,w4,w0,w3],[w26,w15,w1,w5,w2,w4,w0,w3],[w48,w15,w1,w5,w2,w4,w0,w3],[w15,w1,w69,w5,w2,w4,w0,w3],[w15,w1,w5,w2,w4,w0,w31,w3],[w28,w15,w1,w5,w2,w4,w0,w3],[w63,w15,w1,w5,w2,w4,w0,w3],[w15,w1,w5,w13,w2,w4,w0,w3],[w15,w1,w5,w2,w4,w0,w16,w3],[w11,w15,w1,w5,w2,w4,w0,w3],[w37,w15,w1,w5,w2,w4,w0,w3],[w10,w15,w1,w5,w2,w4,w0],[w6,w15,w1,w5,w2,w0,w3],[w20,w15,w1,w5,w2,w4,w0],[w1,w5,w87,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w83,w3],[w308,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w187],[w1,w19,w2,w4,w0,w3,w21],[w1,w19,w5,w13,w2,w4,w0,w3],[w1,w19,w5,w13,w4,w0,w3],[w11,w1,w19,w5,w2,w4,w0,w3],[w37,w1,w19,w5,w4,w0,w3],[w1,w19,w5,w42,w2,w4,w0,w3],[w1,w19,w5,w4,w0,w3,w46],[w10,w1,w19,w5,w2,w4,w0,w3],[w10,w1,w19,w5,w4,w0,w3],[w6,w1,w19,w5,w2,w0,w3],[w1,w19,w5,w2,w4,w38,w0,w3],[w1,w19,w5,w2,w4,w0,w3,w33],[w20,w1,w19,w5,w2,w4,w0,w3],[w43,w1,w19,w5,w2,w4,w0,w3],[w128,w1,w5,w2,w4,w0,w3],[w28,w1,w2,w52,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_5 : LevelN true s23_T 7 s23_d_7_5 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 1156 [18385347217142363664,3881916331992669969,6770654296767864305,16097627988876747315,1296510986057807157,14426682336246969823,3907470407127813324,17446366768996627935,16096769297993053663,16083232415201512245,224616714700976421,7365038108627186143,2611021115914319394,922326717522822758,18245735032406040833,1377527962955760477,4631354028167411167,16073893662159129795,17812965742205595973,12949589709772506205,18173677764072840097,6769680125159793501,16093266781959216980,2176446823591360325,5034804781172096124,1005786918166590265,14186212615257120649,12996814881857756669,7149685153770779494,10439172816016301980,18250238721110533735,10179248267101987933,1178486538482931046,9736876811262906389,4913961012092163973,1226161376009078115,9832015353344122352,15250417541886850663,6770957389712454120,12922480200844703396,1230703014523399114,16093481821740029407,16912180182400235093,6187811051715343808,11915948684128493049,6187738208944215519,18254742595622267596,6773226781124126045,16079915411376037638,8315297642887308593,3765911325551507576,76637662407321055,17823145434011267621,6128990363164304989,2158728790956008927,11988001887486866787,5432994289392156931,7340604819996270555,6770007956076113405,6770533325382480118,6772773193101935383,4933094369329541415,17308870343653515009,1618445257365902685,17626013582479003952,17557104998332991325,8493561055076726621,15813930488501829949,3409073044418158065,9646493535490825718,16111132843557385521,16084709374993318533,9646487775945618565,17447971204281605622,17548379278047934557,3987338959330187357,6769539735565862367,7196618467584630709,9646473121524899323,674976469618979630,17596010005679980019,6769919451030301021,7158856396071449417,16131032856136922107,12370082222689664355,17956378549476419039,16129745387406725917,13220701498328873265,4268156108518941427,17488237878954930463,7340628102599787869,17501191999151387571,795848772677787628,17561388582978652987,9646503945264142685,14510028666571415030,6771779824418317107,7196712819434767174,6771779825909382655,351194952668147865,7340781583560847862,6769116123568927755,9574467576340418777,17968785708594847219,17484626432674014687,16086917189543637789,16090814756400612228,16103286731542824357,2425854641550784677,11952476848847707937,610375900885884412,2162957787553031728,18040847641932665377,6770317625545548544,7236495010163545355,1597473794851298804,8679480880065802770,411480502882229752,10439318707352722928,1187646218212077854,224623241400098288,12348300312854617585,4682817683031045599,16137274815305070047,217565785620149,18239332292224741633,17924209827101416541,1779252109777210261,10055265137057628043,10059737484666625521,17709806448107450495,9186320629068950621,16107790339931115776,2459267564742504629,17496666930214723467,6769087120333221189,724502136244612506,1381301000405108191,13903075905820646896,1449591797020947855,1093265524499654111,6769264141252280564,14726193448437014444,6769512085384661791,1242648112466358987,7808677365626036017,8064586140719568351,12838748646486703798,16951193468068437502,13744341608277455851,15411161613270785535,2255562290229091186,17415617284034777597,16092240730527570853,12804778135921999269,16076702083690736547,6771942553896744901,3798187259574743069,15129515152752631553,6771397193607140831,7808661601856193181,891135945764491762,15951171541388844528,8358755748544536337,3852915238120675208,16070517066190164838,15411055365423443557,16564015257694920191,16069129476628176369,4494013049912493121,5646934580305681905,405303214559]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_6 : List (List Nat) := [[w1,w78,w2,w52,w4,w0,w3],[w1,w5,w2,w283,w4,w0,w3],[w199,w1,w5,w2,w4,w0,w3],[w181,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w2,w52,w0,w3],[w1,w5,w2,w52,w4,w38,w0,w3],[w1,w5,w2,w52,w4,w0,w3,w33],[w20,w1,w5,w2,w52,w4,w0,w3],[w43,w1,w5,w2,w52,w4,w0,w3],[w1,w113,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w145,w3],[w1,w5,w2,w274,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w32],[w1,w5,w2,w4,w0,w32],[w1,w5,w2,w146,w4,w0],[w26,w1,w2,w4,w0,w31,w3],[w26,w34,w1,w2,w4,w0,w3],[w26,w1,w5,w13,w4,w0,w3],[w10,w26,w1,w5,w4,w0,w3],[w6,w26,w1,w5,w2,w0,w3],[w26,w1,w5,w2,w4,w38,w0,w3],[w26,w1,w5,w2,w4,w0,w3,w33],[w20,w26,w1,w5,w2,w4,w0,w3],[w43,w26,w1,w5,w2,w4,w0,w3],[w1,w126,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w125,w3],[w1,w5,w312,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w251],[w59,w48,w1,w2,w4,w0,w3],[w48,w1,w5,w13,w2,w4,w0,w3],[w11,w48,w1,w5,w2,w4,w0,w3],[w48,w1,w5,w42,w2,w4,w0,w3],[w10,w48,w1,w5,w2,w4,w0,w3],[w6,w48,w1,w5,w2,w0,w3],[w48,w1,w5,w2,w4,w38,w0,w3],[w48,w1,w5,w2,w4,w0,w3,w33],[w20,w48,w1,w5,w2,w4,w0,w3],[w43,w48,w1,w5,w2,w4,w0,w3],[w1,w5,w245,w2,w4,w0,w3],[w211,w1,w5,w2,w4,w0,w3],[w67,w1,w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_6 : LevelN true s23_T 7 s23_d_7_6 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 1059 [10732093708662400479,6770390040987426576,16092520311169286286,5396965257843251685,1414375564299534613,6379444675744503057,11592042665490669047,18223216956073369427,9831921074227673165,2386840590888612119,1008214637777915378,440807710361777178,6268551040216801282,2447246758886895889,1607325407059762961,16073168907357069841,18311406690545148405,2188169675811650273,17718814231035028154,16023238317767827037,17472842445122151349,18311377656153849693,78275288790753117,10330692531492090133,17293997794928038044,19212312168628247,16107209783975035156,8367107703866350325,17717107461465044447,6770952994824253997,9520038149129408511,17573046218253684212,2387207341878677613,16072865543887445793,7133850824887628550,17677825278325600054,477626949246686237,8469165824498802693,7642031694215972575,7583788609709936117,6948478512115703286,495118813905317366,16313129186190839304,6935438345216397842,17756293512959558646,17429159728610918509,286329449933233181,4587001953376270655,7413045903931497977,16150717510449039071,16095303316010959858,2408847321155381510,3561767035405070399,2305993573655830374,18032939706768024350,16181536790570580045,2226455947958754861,1156288071335220959,78495786218819664,17072145004548775696,17948779569930661361,122756049808634909,14942372598700315072,1648036608961020160,4746543416843509275,15284638517331848700,17424094638672582367,175061832281605149,2388842018247669215,10049485846642291343,17478341617015483889,2953823554976313709,2801030533228996319,16080373116337793269,16110059729629161254,7923281862591584806,16081987234149900978,11021207560382185025,16135033374466498539,18157138120757083713,7924015847054630684,16081195856290822098,18401128356171087654,16095336946681449259,18016332735845675782,17660548434000290157,13409150319173770165,12877522927782588849,16082358040065633778,2239254326352624390,3705882364411604479,383771271423778576,7164663091448700673,15541455127240502,4473130433457348385,16078688518496514607,306319691525211253,6428571638231824519,2160099303114225251,16087652674596954100,77721299612290436,16132859224485990657,5106806128633843510,15194884997402622064,207448179917381443,1316985636947062818,16074846008828450353,1161388048534357202,5899469360388824848,7923350752194751985,9542555752129892724,16073348871521108000,2674561011615134289,16388028054139127519,3827490440634036245,3777956273568419841,1392859062593671647,2520686340304118256,12088908211608283905,840826087028159263,6486430265877651962,11948858655667154426,15307156328304749482,17518972236365300017,7922119189280715885,17409831413668058389,5971970949284836717,6133322425295959045,5616592740323448543,16084152057849218836,16101896939174229329,3540418131893698884,11592135758351758182,17966793527609610248,8887536631198737693,7924019145469725087,16532141766489536469,11457166724881018359,17664329372973940217,7088095851349801037,7412742332016884127,7412685765380304368,7412737411996085747,124182358]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_7 : List (List Nat) := [[w1,w5,w2,w4,w0,w3,w212],[w1,w69,w2,w4,w0,w31,w3],[w1,w69,w5,w2,w4,w0,w16,w3],[w11,w1,w69,w5,w2,w4,w0,w3],[w1,w69,w5,w42,w2,w4,w0,w3],[w1,w69,w5,w2,w4,w0,w3,w46],[w10,w1,w69,w5,w2,w4,w0,w3],[w68,w1,w69,w5,w2,w4,w0,w3],[w6,w1,w69,w5,w2,w0,w3],[w1,w69,w5,w2,w4,w0,w3,w33],[w43,w1,w69,w5,w2,w4,w0,w3],[w93,w1,w5,w2,w4,w0,w3],[w59,w1,w2,w4,w0,w31,w3],[w1,w5,w13,w2,w4,w0,w31,w3],[w1,w5,w2,w4,w0,w31,w16,w3],[w11,w1,w5,w2,w4,w0,w31,w3],[w37,w1,w5,w2,w4,w0,w31,w3],[w1,w5,w24,w2,w4,w0,w3],[w1,w5,w24,w4,w0,w3],[w75,w1,w5,w4,w0,w3],[w1,w5,w42,w2,w4,w0,w31,w3],[w1,w5,w2,w4,w0,w31,w3,w46],[w10,w1,w5,w2,w4,w0,w31,w3],[w68,w1,w5,w2,w4,w0,w31,w3],[w6,w1,w5,w2,w0,w31,w3],[w1,w5,w2,w4,w38,w0,w31,w3],[w1,w5,w2,w4,w0,w31,w3,w33],[w20,w1,w5,w2,w4,w0,w31,w3],[w43,w1,w5,w2,w4,w0,w31,w3],[w182,w1,w5,w2,w4,w0,w3],[w1,w122,w5,w2,w4,w0,w3],[w1,w5,w123,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w56],[w1,w5,w2,w4,w0,w56],[w1,w5,w2,w4,w0,w71],[w28,w63,w1,w2,w4,w0,w3],[w28,w1,w2,w4,w0,w3,w21],[w28,w1,w5,w13,w2,w4,w0,w3],[w28,w1,w5,w2,w4,w0,w16,w3],[w28,w11,w1,w5,w2,w4,w0,w3],[w28,w37,w1,w5,w2,w4,w0,w3],[w28,w1,w5,w42,w2,w4,w0,w3],[w28,w1,w5,w2,w4,w0,w3,w46],[w10,w28,w1,w5,w2,w4,w0,w3],[w28,w68,w1,w5,w2,w4,w0,w3],[w28,w6,w1,w5,w2,w0,w3],[w28,w1,w5,w2,w4,w38,w0,w3],[w28,w1,w5,w2,w4,w0,w3,w33],[w20,w28,w1,w5,w2,w4,w0,w3],[w28,w43,w1,w5,w2,w4,w0,w3],[w1,w208,w5,w2,w4,w0,w3],[w1,w214,w5,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_7 : LevelN true s23_T 7 s23_d_7_7 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 1006 [7923068039369526159,5623138719945846918,16079587240407885535,3554896498098305105,15451270897517658161,7925885502451998956,17294267999981736086,8565835968327114528,16071748238820897472,7922507802779779446,7412840291354223526,4555230436252385795,6259757261845356299,6299955569661704665,6345385430253240578,17676663066515847183,6905456153561097581,14298354140167664939,16097674824990958517,18219442995715766134,17586860349646272109,5154503324982195277,17365615310012822528,17365615220801425887,15451276474670675423,8565781748828790545,1157513128528276987,8565597412677610993,2161577049886421278,1112791460785160661,3196976872072703478,1162639946434289138,16078843386996457744,7923105938413784913,7867209271859997784,17532289383795289588,1229575392043445309,17372660713577651904,7142711725695031149,9718535302890721078,9830784620750728690,18124419664891709151,17857580861617528656,18340591951197691700,16083749614908673844,16083756171885080980,16077315713805908005,16505444655243859990,7924288765934984689,10871418393538781032,4138229598727532017,17696577292269184271,2441265628395301229,17429281908494360990,16128812976028243213,1006877634976414725,17429281981181845461,16112030031823210861,17301869756083468950,2920267533341758369,2204194437093851628,17372074747220123410,12136637741251103341,13289543774449508370,8680142240865509282,4674617725980696488,1648224515677462713,7926184572119000490,7924694504419752648,118121494696623497,10871507453798178684,16098800721580355060,7923405004222220198,7923537156068369321,16098519262609989514,8749913606857124758,12024411610672830175,8982111845570643051,7697459977555818376,12024336255771440607,2998228186701299,2288390202894322719,17348415060331339260,16078653785379194049,17538763047660189508,18045359274602802781,4637283434548829680,18175955546312652511,4752107130633864415,1330962124003270400,2746617849936503585,17465486344979723999,6770715084092037997,7923485871439111383,7105393752094500475,2262586000052015602,13177363989899278453,3045505978413372,10686471815166818687,17978178369511094655,7602023798061091149,16077377870600302070,7922050409842998966,2250794818764988188,7372943579757277669,416265647902553375,15266980764017785584,3899548026082303474,3899552399817047615,4469223628758947039,1035756694863902,17854203429550943807,17167508722430217325,16073450691534548465,315778643918716518,76915175146254337,70489644584431088,287392888174303,1277348818699882547,18189474600119551711,16093083252785469151,95656271133143510,16135110978472275440,16090637989284157126,7922114334986020449,16078133248626450427,17300796629832299702,14330210822622508573,17714592462306831857,4014641516934721601,145068194070454017,10191065420001695455,7127792767875866374,2354659057969528499,16072072216438159071,17488235695334076598,13177280976553401197,14330237526924357114,13362177882965503482,15483193709098327537,88865689148715441,15985210000804075231,16073364731912351231,15483372291138386017,74698480264541039,6142696655529143793,6048634807512945653,9783029992884985668,1901045942409511032,2192683891871739377,3310643040182234612,153254908831797437,7922930016354121315,103826461941582]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_8 : List (List Nat) := [[w1,w66,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w3,w252],[w63,w1,w5,w2,w4,w0,w16,w3],[w11,w63,w1,w5,w2,w4,w0,w3],[w63,w1,w5,w42,w2,w4,w0,w3],[w63,w1,w5,w2,w4,w0,w3,w46],[w10,w63,w1,w5,w2,w4,w0,w3],[w68,w63,w1,w5,w2,w4,w0,w3],[w6,w63,w1,w5,w2,w0,w3],[w63,w1,w5,w2,w4,w0,w3,w33],[w43,w63,w1,w5,w2,w4,w0,w3],[w1,w5,w244,w2,w4,w0,w3],[w153,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w249,w3],[w406,w1,w5,w2,w4,w0,w3],[w1,w78,w5,w13,w2,w4,w0,w3],[w1,w78,w5,w2,w4,w0,w16,w3],[w11,w1,w78,w5,w2,w4,w0,w3],[w37,w1,w78,w5,w2,w4,w0,w3],[w6,w1,w78,w5,w2,w0,w3],[w14,w1,w5,w2,w4,w0,w3],[w14,w5,w2,w4,w0,w3],[w1,w5,w13,w2,w4,w0,w3,w21],[w1,w5,w2,w4,w0,w16,w3,w21],[w11,w1,w5,w2,w4,w0,w3,w21],[w37,w1,w5,w2,w4,w0,w3,w21],[w1,w5,w42,w2,w4,w0,w21],[w10,w1,w5,w2,w4,w0,w21],[w1,w5,w189,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w3,w21],[w1,w5,w2,w4,w38,w0,w21],[w20,w1,w5,w2,w4,w0,w21],[w1,w5,w2,w4,w421,w0,w3],[w194,w1,w5,w2,w4,w0,w3],[w1,w152,w5,w2,w4,w0,w3],[w1,w5,w309,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w310,w3],[w1,w5,w2,w4,w407,w0,w3],[w59,w1,w5,w13,w2,w4,w0,w3],[w59,w1,w5,w2,w4,w0,w16,w3],[w59,w11,w1,w5,w2,w4,w0,w3],[w59,w37,w1,w5,w2,w4,w0,w3],[w59,w6,w1,w5,w2,w0,w3],[w1,w165,w5,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_8 : LevelN true s23_T 7 s23_d_7_8 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 1084 [3310956600632438263,5619488812594655181,18189859053550564820,8205849195805917789,9804187846795847391,1938482404287018375,16094993016962282910,7926307718647643622,17379230386607748367,7052425282969722157,16073364738715545884,6876429703350461686,17442178780496234375,3239897861493603949,8029339612599871199,4498518639954177841,9182260343314709295,6051139012365610481,2298770526537904641,17789028244170405599,1129267569257415152,6201263950742287704,6876421953069905195,5787371119528879029,17903742694739858853,603204134430930797,6770036450680386350,4962723588683608174,16099803058763434111,5689981358667023381,670760316828645087,567172619061200718,17785804559526011217,16068896249514820941,9075324857593233249,12628231890959020848,16091499959166039048,16079548173987481829,9759438864167936263,9258824772210589831,9617727134161297477,17380253022220678536,567175605630537245,18160729642861860107,9074788573075609373,72347727140090064,567174766171028978,17840148009244160047,17345120713387217277,12804263564475625325,6055053600524796659,16564031597405734879,1461331330326045113,8221284982267442193,4979378044484409224,16075514075562377339,6115742665552674770,5618166934367434675,8890360412191554553,7922145170164146070,1103801871008471516,9330885684885552637,16109795819913031153,15058937503543065111,1720341513912180510,8891709711922134527,16271772503940919675,17081905004663303669,3638330327045406193,9076553320940971999,15057547718384744802,2873127797930956393,11195368205186972825,9075058241800370735,17353338992521109426,9076509340467208829,1293234527266804194,4025992108383942623,2557475243208154609,9075614387912380982,11669463792826572610,16114435954826076895,17510845444960416791,18023220020022066013,4025996185633742753,4026032378021027637,17740530368600827494,16130204671819150205,7284536552637462995,13105417045253957599,16139770109915807677,17758220439675678934,2158950872315318909,16087670266732732263,8277898695314196791,2734386437399992200,17754377065181606400,18069424647868217117,9094984071942647714,15488972993802526586,7025035675617508719,7924838590472945146,7169161347423517213,16081134582345775071,2629527846816444487,8969821231855214639,16105573720580939644,3472411699623481269,3782445220083136448,9074947721835871731,8970104170899103492,9076449110468675551,3312890134524028516,17953564077705881182,17999145675616160861,1476617319251918189,17394951110563700959,8205369974117920301,17460826365091713048,11852899691537798269,5178934388006655320,17473386085141335547,16082661619284827938,3310485783894296006,16079115079930286462,11884999860218193223,5694355669566484480,5616601471991694410,5178904610818525029,2157369829227566174,12042050015619112871,6331850167922149343,17688036511839477568,7359183410970957181,279750072713572831,17573122153269317108,14347890230713013629,1240284336884176863,380369309904281075,5899806635224560095,9076292945308909042,16070359770812733589,6331782868235520599,1208510545316486651,16073388292926963184,211689035299491697,8192161931589539807,7202294506560413451,6331871237977615131,17395117395533255094,5106830306446421762,16229752853008707065,4957074593466760371,8685056976228607967,4612622148952542709,9075652312205165771,9075692772987625286,102]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_9 : List (List Nat) := [[w1,w5,w135,w4,w0,w3],[w1,w41,w5,w2,w4,w0,w3],[w1,w41,w5,w4,w0,w3],[w1,w5,w2,w4,w0,w98,w3],[w1,w286,w5,w2,w4,w0,w3],[w34,w1,w5,w13,w2,w4,w0,w3],[w34,w1,w5,w2,w4,w0,w16,w3],[w11,w34,w1,w5,w2,w4,w0,w3],[w37,w34,w1,w5,w2,w4,w0,w3],[w10,w34,w1,w5,w2,w4,w0],[w6,w34,w1,w5,w2,w0,w3],[w20,w34,w1,w5,w2,w4,w0],[w1,w5,w13,w2,w91,w4,w0,w3],[w1,w5,w2,w91,w4,w0,w3],[w1,w5,w13,w2,w50,w4,w0,w3],[w1,w13,w2,w50,w4,w0,w3],[w1,w2,w50,w4,w0,w3],[w54,w1,w5,w13,w2,w4,w0,w3],[w54,w1,w13,w2,w4,w0,w3],[w54,w1,w2,w4,w0,w3],[w11,w1,w5,w13,w2,w4,w0,w3],[w11,w1,w5,w13,w4,w0,w3],[w23,w1,w5,w13,w2,w0,w3],[w23,w1,w5,w2,w0,w3],[w1,w5,w13,w2,w4,w0,w3,w82],[w1,w5,w2,w4,w0,w3,w82],[w111,w1,w5,w2,w4,w0,w3],[w256,w1,w5,w13,w2,w4,w0,w3],[w1,w5,w13,w4,w0,w16,w3],[w1,w5,w13,w42,w2,w4,w0,w3],[w10,w1,w5,w13,w2,w4,w0,w3],[w6,w1,w5,w13,w2,w0,w3],[w1,w5,w13,w2,w4,w0,w3,w33],[w43,w1,w5,w13,w2,w4,w0,w3],[w171,w1,w5,w2,w4,w0,w3],[w10,w1,w5,w4,w0,w16,w3],[w6,w1,w5,w2,w0,w16,w3],[w1,w5,w2,w4,w38,w0,w16,w3],[w1,w5,w2,w4,w0,w16,w3,w33],[w20,w1,w5,w2,w4,w0,w16,w3],[w43,w1,w5,w2,w4,w0,w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_9 : LevelN true s23_T 7 s23_d_7_9 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 1055 [2230955145782227681,17897550429399048415,17725010201857442141,16088515889408237342,18006199555776792679,672407731794337604,9076293145537204705,15195428955703730070,16077395416362085886,9078526634654301031,4971806722758927334,3319566201166788575,2253196327753802463,1576054216426734838,16582185030971891253,5151541244952280561,7057485730103523295,14922082950248390430,11880286368076144127,80245515789786950,11997011646132457729,1006967791593131506,4213081386858809131,8637693230183297027,180671050107786571,9837405815347236881,17370439842650382197,17380329167797963533,16069325597487261565,9790613899006115350,17375387081609059824,1407338816697473149,9074772655926970335,16098255395358712664,16087685971006395521,16026023142996441223,16120773390472084990,974994113692482695,9078843290815427376,16348061365119103814,15055456953020792317,2917758071752629758,9189559134225598431,9075931113774421983,18017676599768070937,9077752063486306978,11937204088434319350,11893430192130991679,9075795288394919418,12914491887345155064,17624800894303341756,7385326375464298525,12069073614078686771,17304764483590027715,16523132342976342045,17672933600652597215,2925052189992040253,351014948834246511,9075037498127425116,883762203136557465,2158181012518439028,16076891755376009080,10943624980577776581,7601501748958354941,16137890541057562671,17724336303631103298,17679178927485012349,5883916995701235600,17448879248607717343,1105932042833039248,1969445145741030745,5617429718143328046,3450423585046802330,1147451382202654200,12096492230041951945,1106163589011340997,17662714172590125289,16080297746622679677,13099139464058239655,16114157264673241272,12780256827530935719,16095768173399111864,7268579167252445079,6489582563545833296,13249402438212886773,4754129540601077586,16068937620262024533,2252360766545855671,11880304407755443700,16356834015148630778,2279089828131014111,6592694859246870356,16865791623449932831,9076194300697214448,16139069220603164043,4103380330435756215,17880006903874697183,6085453442512555832,10327755998875296286,7812860787664799059,6157511011784283845,16090866642543220703,17341074483286331748,5502823818142796413,16092868589250619103,17822242083765706423,17806245527951969405,9711668915134213245,14402357435638924679,17676414123834823924,3110673385112149805,17678031122876683487,17691792267095170900,16094254142677785693,16123025158505885830,3125348469124758055,9075516069155354591,10123517452436712300,18210268996185466847,9358257231627257885,6790855890192051704,14402307402683802847,17366166203119984121,16117395672736434205,7104461357738491063,6374982470433512946,16130906457717809957,5766033679881428679,14402359362569535967,17902899046125032799,17763849923219910205,17332067316495510621,9076475461258673165,13249511067529764650,4467081409032222015,2689365124908446359,6150448002214261330,9076345200878203103,9075086631360131931,16092161772328836956,17642815515069906049,16093287672142191997,9077527658094261927,16210109813200205420,17781738058701854687,13517518386159940653,17700631211151712080,6770453395734755965,9076254272947412860,17917535200069531084,11348499073862568829,17989593172790903263,2021545345096194941,15310135651387641890,946333222099435712,15555166800504127967,9079118171759047200,15555412763346460621,2459501817911737855,13654336582808851167,9075575170029204959,16708227134099283922,17488096055777824242,16106991167883656829,1004725890757554770,11654427288693050136,9075515576508660267,6808867488372829230,9114708088255884091,16078125443989432287,9078104420175968999,16078117105361629902,2593648917748776423,69769741863974386]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_10 : List (List Nat) := [[w149,w1,w5,w2,w4,w0,w3],[w11,w1,w64,w5,w2,w4,w0,w3],[w1,w64,w5,w2,w4,w0,w3],[w88,w11,w1,w5,w2,w4,w0,w3],[w457,w11,w1,w5,w2,w4,w0,w3],[w11,w1,w5,w247,w2,w4,w0,w3],[w458,w11,w1,w5,w2,w4,w0,w3],[w11,w1,w459,w5,w2,w4,w0,w3],[w460,w11,w1,w5,w2,w4,w0,w3],[w11,w1,w5,w2,w4,w0,w3,w90],[w1,w5,w2,w4,w0,w3,w90],[w192,w11,w1,w5,w2,w4,w0,w3],[w192,w1,w5,w2,w4,w0,w3],[w11,w1,w5,w2,w4,w0,w190,w3],[w11,w37,w1,w5,w4,w0,w3],[w11,w1,w5,w42,w2,w4,w0,w3],[w11,w1,w5,w4,w0,w3,w46],[w10,w11,w1,w5,w2,w4,w0,w3],[w10,w11,w1,w5,w4,w0,w3],[w11,w6,w1,w5,w2,w0,w3],[w11,w1,w5,w2,w4,w38,w0,w3],[w11,w1,w5,w2,w4,w0,w3,w33],[w20,w11,w1,w5,w2,w4,w0,w3],[w11,w43,w1,w5,w2,w4,w0,w3],[w1,w461,w5,w2,w4,w0,w3],[w1,w5,w55,w2,w0,w3],[w1,w5,w2,w4,w0,w3,w120],[w6,w37,w1,w5,w2,w0,w3],[w37,w1,w5,w2,w4,w0,w3,w33],[w43,w37,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w316,w4,w0,w3],[w1,w5,w2,w4,w0,w193,w3],[w166,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w42,w2,w0,w3],[w131,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w3,w46],[w1,w5,w2,w4,w134,w0,w3],[w179,w1,w5,w2,w4,w0,w3],[w10,w1,w18,w5,w2,w4,w0,w3],[w10,w18,w5,w2,w4,w0,w3],[w1,w18,w5,w2,w4,w0,w3],[w18,w5,w2,w4,w0,w3],[w10,w57,w5,w2,w4,w0,w3],[w10,w1,w5,w40,w2,w4,w0,w3],[w10,w1,w40,w2,w4,w0,w3],[w1,w40,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_10 : LevelN true s23_T 7 s23_d_7_10 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 1130 [8206122640430038516,3831985091834230664,9790660138626872287,2159168016487412259,2471896482079270409,1809871262050909684,5971522351779864332,10511133259343126725,830314949169008113,4766066828294275089,16082211314438452835,9075195112425649143,5618826437307790431,9075105221711957026,16107790322865474671,10018811385619544055,10511121839830503903,9075302377690947331,10065402162287075247,14951383379963384287,16104298948922832863,16102934881532108598,7262157710416541522,1157522402272312820,16079304781882984671,9756927504962942865,17538744432617977479,5804563813689471117,9263330971849459935,639388611506639327,16095871738675742314,3311948235434129793,7712660141878779781,15027944646644895219,11033255075708440050,3422157201335130335,16121494627673253087,3310727977472240560,7674660660126670741,18228283985069379059,16086714909133316493,16130501866604787236,3310763161811037616,16073024973098442661,3903300526054175768,16096302608437272373,2551316536850511640,10228611402607867122,1792346400061185937,17448600331269758812,13042071264718442365,17333790881373891407,7160147829820042739,17764412529997350367,8685109414134222516,1948794535118626571,10228714956909779882,16069562498365841168,6162014236724871464,18381687351760202539,17452167577221459581,13339086127721406605,10511161874851439414,17665614919065566716,17452021260524706077,1094640991280807805,9832521545015448099,16138963670887908439,16514121502784288296,16102483988084289935,814576617477699368,17406257932132110735,8730473629478287453,17680408609128665570,16137943319024959869,17823128432932694151,16093018099992208013,16137855405087743016,4653871416534313091,16096582353499512646,16078424743379798407,17477890306920554776,14225782934879963015,10229185547881123318,6134172190306776418,16070582845071068661,6344997269778119043,10229173067372414431,16117677163399834899,13923124343434172887,13907399202831200492,10037949042491868748,17411442981215549663,17633912452219351949,16073364952415767373,2749871845745226455,9765866186102398771,312499755688337891,9837403659273654289,3310764902414081909,9075759705959423798,16101271719500534611,7124433962612258872,12732583102134107636,16114365705274744307,13058432696457606711,2500539798246075219,16093481825803964674,16705089367505238328,2765825364596829680,12938272426675543538,4098120319237828395,5616745834439126524,6771787520321194870,1792199154623785900,13054619147197199028,8515729350521839442,4098073784007889887,360658517358409038,8237684412087274993,4327388541915330648,6211980260137504245,76644433873112564,3311102516645097954,1030213748374364038,5382336244011055327,17970170811254917343,17777482314756880701,3632502724355893597,10228599303019607602,15448628706416748100,16097915517482220643,18034910536935041096,14258160428818210365,13599947825898221053,14293412092705626079,18257500167034146299,4466149022963050029,14607202051656821641,16117199227254983355,2038124038960363797,9832277384651923217,2469631269214150487,10227772472662293444,6403896078916706069,15759717244639481332,17823241152584870851,17570348340525106573,16990751944326564957,11344004059871276529,14252700771309713119,14202347012174509515,11929456982912033749,13131764501691383228,7807235924910566346,17783710356570738166,17694069386240220173,18065660676743269878,18196758462130547805,16135691534394678285,6633228886101879320,7735177776821528799,2801234973638954481,17386391991484676970,16099340486978192525,2591298175351784040,16097631493617520118,5619054033467472738,7923635902354421446,18266022016685422242,10228307448988113119,17144637011306668406,13997183398436234463,1223314300548632063,18361807904238014310,7029554783503510819,17429562849962823661,17370214510761055885,17786384]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_11 : List (List Nat) := [[w10,w1,w51,w5,w2,w4,w0,w3],[w10,w1,w51,w2,w4,w0,w3],[w1,w51,w2,w4,w0,w3],[w10,w1,w5,w2,w4,w0,w73,w3],[w1,w5,w2,w4,w0,w73,w3],[w10,w1,w5,w2,w4,w44,w0,w3],[w1,w5,w2,w4,w44,w0,w3],[w10,w6,w1,w5,w2,w0,w3],[w1,w257,w5,w2,w4,w0,w3],[w1,w185,w2,w4,w0,w3],[w1,w207,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w180,w3],[w1,w5,w203,w2,w4,w0,w3],[w6,w68,w1,w5,w2,w0,w3],[w6,w1,w444,w5,w2,w0,w3],[w317,w6,w1,w5,w2,w0,w3],[w188,w6,w1,w5,w2,w0,w3],[w6,w1,w5,w235,w2,w0,w3],[w148,w6,w1,w5,w2,w0,w3],[w6,w1,w198,w5,w2,w0,w3],[w118,w6,w1,w5,w2,w0,w3],[w6,w1,w5,w2,w164,w0,w3],[w191,w6,w1,w5,w2,w0,w3],[w6,w1,w5,w103,w2,w0,w3],[w250,w6,w1,w5,w2,w0,w3],[w6,w1,w5,w2,w0,w3,w101],[w213,w6,w1,w5,w2,w0,w3],[w6,w1,w5,w2,w0,w167,w3],[w6,w1,w5,w2,w38,w0,w3],[w6,w1,w5,w2,w0,w3,w33],[w20,w6,w1,w5,w2,w0,w3],[w6,w43,w1,w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_11 : LevelN true s23_T 7 s23_d_7_11 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 1042 [7556760716472305887,15599896177404945250,1109684919011434342,2044958096977399280,17773049068037485558,7583494874916632205,5286652937894618079,3743405914333834012,7588396878638671839,1038324908801520447,11983508303699250944,17298101799893594127,7357950908234197837,3745111649624776732,8182470217268328783,16077344833267681615,7357787116101959528,7557028689838923548,3661864057157619187,5301827434770888927,17366163256771589343,8498910658754997629,9765835399774134030,7556904444955341286,7311025997946981872,16088984298116931378,4466044566598710648,17673946688150364126,16072605954518004573,9790671099678231334,6003919123078847998,6306595665646408995,16092665349086345439,8709809272993962104,16119665031278726649,10231110588638822216,16115965099009313558,17766121900857076072,2850198541128773435,6158918439817935071,18120479060394539231,4463475010448508813,3882092218682695609,14010119916698033660,17503204735157024735,4549263630192603533,1285652281427117044,8684983128808721905,3765958686157852149,16215366544469733922,16077295355709394418,6770777069422769825,2163693622804997073,10227681226390669535,2157753563850211384,1576112663648591738,16244241543230135870,8277438206543695345,9952384125688692212,1157522470945443316,7533942638414607586,16086350068415316191,6086770979684349298,9615715238038609397,2458457596267296136,8301641272554864863,815984065449134303,16114638888666958047,17488753744801407624,1365352835089036722,4255386020900926175,826337676327874743,17418412289144708875,9822760764122572941,8339409627244262325,10229692846007893367,16103676959758612424,818934640533011848,9117783149937811214,9189840723439122187,10227842839306368527,8609319638577936153,1953189351742611453,12080655051890882271,16081785276234440735,7924777583390013963,13080804261189181373,7606007438950064035,8758923720112697527,16129529425490927479,17845363145822494591,16132577739716557408,12080922589698631286,13517799519922692007,3110610166004314544,15676453838948964575,16102464004804262683,17828750058448453272,13203287027127291680,4465726808358942578,4097998094213832506,3128923612824178171,5349707303675297295,10227871225736388395,8803307685519154954,3115180895553581751,8262099220529522911,3183057641441568523,17810460490245770743,13319359661232807712,3130773665957671602,11808375748117840567,17398776500027519158,12168622510310391613,10229830754786512373,6304800743859550858,13436735343159391624,16102463413044542963,17810454184962259624,14805336895274859149,13232666245426803639,4283969006241222131,17916409926611351327,3773436738385417309,10943698157613670155,16081204789963891121,5816645185965308536,12036839467910068312,15913235697074139575,8277400024411217276,5444275499911757311,4283969135084435231,13321379048596734687,13419384542061637813,12085655045004824051,10228715663573006303,3146764842580893579,5897309487162688901,6697900339742842653,16091568970802111455,5890067157103129925,3122032789434579167,14474376551073549813,6031952806089842513,8915121729596479189,12181670347865389176,16072058777208787167,3115521147578462920,13606418165612087519,5516334988424861011,14474378665193525429,16125857499653690709,10439165419678659768,1476610674940730876,14809954588535461855,7822172782367137741,3110644957635611451,5201082897950820575,5852673312701719519,243003]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_12 : List (List Nat) := [[w1,w5,w2,w4,w0,w258,w3],[w1,w2,w4,w0,w154,w3],[w155,w1,w2,w4,w0,w3],[w1,w5,w4,w0,w80,w3],[w30,w1,w5,w2,w4,w0,w3],[w30,w1,w5,w4,w0,w3],[w58,w1,w5,w2,w0,w3],[w1,w5,w2,w4,w38,w0,w33],[w79,w1,w5,w2,w4,w0,w3,w33],[w79,w1,w5,w2,w4,w0,w3],[w1,w1027,w5,w2,w4,w0,w3,w33],[w1028,w1,w5,w2,w4,w0,w3,w33],[w1,w5,w105,w2,w4,w0,w3,w33],[w1,w5,w105,w2,w4,w0,w3],[w1029,w1,w5,w2,w4,w0,w3,w33],[w20,w1,w5,w2,w4,w0,w33],[w20,w1,w89,w5,w2,w4,w0,w3],[w1,w89,w5,w2,w4,w0,w3],[w20,w1,w5,w465,w2,w4,w0,w3],[w20,w1,w466,w5,w2,w4,w0,w3],[w20,w1,w5,w2,w467,w4,w0,w3],[w20,w1,w5,w102,w2,w4,w0,w3],[w1,w5,w102,w2,w4,w0,w3],[w20,w1,w5,w2,w49,w0,w3],[w1,w5,w2,w49,w0,w3],[w20,w43,w1,w5,w2,w4,w0],[w1,w254,w5,w2,w4,w0,w3],[w1,w5,w96,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_12 : LevelN true s23_T 7 s23_d_7_12 := levelStep_fast (nl := 1854) (nx := s23_x_6) (decHints s23_P 728 [10128016127437417901,17486507519563587329,8987179115596633933,16120620865457248376,8050173840778066419,13256561966604859378,16316293217108569621,2167676788793663313,1575008560426734051,8463916461056798,4465493870033815775,3961091207030415279,6385994655275088031,16108951408878219747,10227924821013123880,9198303725244790251,1962988912020819454,5111727273521742047,3594523967033724405,7923141122533388062,17358121261286172109,16365555355258059661,5004871224282848801,2545137939012321552,4467341218145074994,4054892811739148223,17381325275135399391,5902283091755394157,2242288903047997407,16135427692107173369,2129623013076959176,5902283135880714463,3395210407654844383,279208855376706047,18388076328772124145,16083303352897500561,12024419591795194181,3694216077884878325,6788363409288666963,10229813363858050551,17833566193291491165,17429872257185320333,10439247376647428365,11028740115879968249,6446022815131759583,16077346651240187103,7922455027503724501,16383768749472085492,6788405190898212689,10231550392043174095,1005800129275114397,18075442523996741389,16097689424102669709,2497050211873352920,6216149768003770591,17920912809247435460,5619825892075040573,3210500981064641772,6989694157157161183,5310834505176998556,18392131833120610527,16113138331487597791,6206579481356166198,14879323080099372530,14474454981847419103,14952482193712618995,6469083924376796665,11664117783617867253,6140214661779131902,16130554617193762444,10227693472926187780,4915547595006222862,6109379091145975363,10229397198846680833,12817051108730527534,12114105024788729328,2158722162455851487,12961088345616211880,6772979391944777550,7241208762673258420,2531646999759198175,14474472574033416806,16780224604724059989,16093024889378234193,1814377071311148776,10943585010488161247,6482192127498507605,4465041813315687135,5617500771285557004,5617525163488573431,15411101760153280508,2697082467404176891,7923374260030967287,17814945156191149962,16032240165340561037,9356012061153634527,17533557220174099847,11258410688832716173,16084938075490279219,3106904200722076099,10227693459294180575,15440459868604932846,7822174973580297032,4340895627024961011,351026019060059636,17298599805662547444,9470504686442258317,3612773614102284083,18439952644290359775,8975097577698738045]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7 : List (List Nat) := (((s23_d_7_0 ++ (s23_d_7_1 ++ s23_d_7_2)) ++ (s23_d_7_3 ++ (s23_d_7_4 ++ s23_d_7_5))) ++ ((s23_d_7_6 ++ (s23_d_7_7 ++ s23_d_7_8)) ++ ((s23_d_7_9 ++ s23_d_7_10) ++ (s23_d_7_11 ++ s23_d_7_12))))
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := (LevelN_append (LevelN_append (LevelN_append s23_l_7_0 (LevelN_append s23_l_7_1 s23_l_7_2)) (LevelN_append s23_l_7_3 (LevelN_append s23_l_7_4 s23_l_7_5))) (LevelN_append (LevelN_append s23_l_7_6 (LevelN_append s23_l_7_7 s23_l_7_8)) (LevelN_append (LevelN_append s23_l_7_9 s23_l_7_10) (LevelN_append s23_l_7_11 s23_l_7_12))))
def s23_x_7 := toC16 s23_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_7 : 570 = s23_d_7.length := by decide +kernel
def s23_d_8_0 : List (List Nat) := [[w1,w5,w8,w2,w4,w0,w3],[w1,w8,w2,w4,w0,w3],[w7,w1,w5,w2,w4,w0,w3],[w7,w1,w2,w4,w0,w3],[w1,w5,w2,w25,w4,w0,w3],[w17,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w22,w3],[w47,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w35],[w15,w1,w5,w2,w4,w0,w3],[w1,w19,w5,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_0 : LevelN true s23_T 8 s23_d_8_0 := levelStep_fast (nl := 570) (nx := s23_x_7) (decHints s23_P 826 [8976431218361572,1255098090709393215,1319274389962823344,3391523051313577729,1261431667488330012,1238790497742472433,2737431140575048945,17969161249684452191,7418245203697232709,16438688690716867167,7716550570499209469,17399360275528911089,9726244356870287768,13163840276617624463,17847534888293364198,136238527182523677,578712589412860416,2157224282142277723,279750041037561886,4764529010856031006,16275727603604587262,12682236606308876294,697776505414942725,17430547454197862144,15779680631639486295,2157758243785080495,16138919683862453071,16070006704621615089,409927668656441841,18298652007673561247,17167724936806067997,16077901186676622047,13790072625255150338,6569047500408166899,16462894829902544686,3327881809374626857,17626840670694023456,1359859685893791577,4931773601849236468,17448844217389362724,17447759634998919730,2487379122899300653,17501885152357376815,4776559487803907963,1765150619443798751,15961018575331074783,17808041489347763672,2512905435460108845,17562909498086141435,17843204481171321389,17451096498705941467,8299570884635349805,18028718081541944031,15194532912276102956,3310976054934560557,16078487145549787652,15935216383209370434,8371614385667497758,18323531562307044063,3310678151541280514,4818821012483399620,17389206324569564639,17313294865586398509,8443669193742701869,11902443524542770673,5971576232743752415,445292669588286973,3904042697793561311,6209885844446847711,15592270558580335327,16562021016955384293,16115618843730009472,3313913614056684386,3310272032350794726,14934841459771367191,8277357817701008707,2676953332537226501,9289753432950272735,8277543097139451992,14352404058289292362,15916915646136790517,18407020154254738507,17662763064271767597,7506932815632719740,10965690180101996159,16125189012454015711,17883214591049923970,10583266241086090197,17479278519334141505,2258887216562387245,9884832525877899745,6965148822120534751,16077307449650835553,3314247865910295698,3576666683436037113,8788253754180936415,6498115786557924063,7521327014643904799,17755057660556865823,7611892104778971693,12262736030215467743,1374445898084098783,3731845763519689475,15721489276249277315,6781849176443319091,4315838423089873631,14551327071078839364,17560343218673070815,16387242202408897325,10028944292843512561,13487702419474854623,16384936239504974579,291835692023754229,17001698955422023454,18095412704298793759,18095453604656694317,1360362162859485485,3310146627800432640,3310145778427625723,14042151078966853660,14041991775088738306,3310810028479098355,3312611789631577964,15920766875848597404,3314019167823392031,264429548]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8_1 : List (List Nat) := [[w1,w5,w2,w52,w4,w0,w3],[w26,w1,w5,w2,w4,w0,w3],[w48,w1,w5,w2,w4,w0,w3],[w1,w69,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w31,w3],[w28,w1,w5,w2,w4,w0,w3],[w63,w1,w5,w2,w4,w0,w3],[w1,w78,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w21],[w59,w1,w5,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_1 : LevelN true s23_T 8 s23_d_8_1 := levelStep_fast (nl := 570) (nx := s23_x_7) (decHints s23_P 907 [1446185917939192080,6854164107350709265,6847773743839981040,3146735156801008,1157708649119748098,1225310248945880833,1261432178061746176,1246703185251085809,17158452197205283121,9020132733236358641,779931551662658271,85009841211498244,15194863732716472320,15194896712492580876,63858750057688574,17433186896820831472,1726513734123446039,161580514073154271,3311800327640915758,3311801857687609902,17435090980359500366,16347923908258881326,1274006258803682808,17402332345150804289,14856795805325529393,1229536651083903249,2257198356221609968,14925772777735778787,12889059096684077814,1157442765676679170,2243671256876384528,16078117710107696931,17429809217818010098,16091130514833882925,290467742445598194,386057498063583,18104466083569859391,4541086329596493569,3313311671836688219,16185706094610604091,788938084158277761,16154412684487426064,2260258300249506294,17721433627450888672,16073415171151757101,17667689442936050179,5782047152879771137,6484919091498848528,1108165950155128591,18378931891619193087,1107953614721204604,76643854590127359,933053264181599647,1087342091363692048,4465604763978691046,16076729026571657120,4467012137015713027,1431882164245618672,17393169027578093810,534429241016672,17731761697912525791,1261357476225315133,2585136557291597888,15024149097101520896,1432058086136221711,166352609923505676,3313557653203721984,2244250550191193475,2272398047864958460,16117820730591882748,17280312806346853907,2467393307236515313,17664207639077397471,4463612412999721533,11690774140187245954,4463421008220201951,4463367551501537746,16105137353269567970,1225891629156536099,3311623035686031409,5901984436474691377,10583269962484503263,1081146513828041721,16230392519467274264,17380480929831522320,17596653580242461501,17359141626611454781,9456984303909303101,4657634541716061685,1359952878336471520,17744048366504871412,9653556921247350661,4463067384808094623,17293932453701877939,72289857010975549,7201783822615916016,4890895167931014942,16077397610307272176,10304536139387892291,11743051157589456829,16103628917255581563,1446802801014027906,307334473427391505,1160291535612461791,13512934520000769,4464549231178478305,16857963231854190436,16263692260615642982,4192785548435926818,16084624864369906534,4890649591360679235,16070002357120740895,16068845935836266835,51711540462163,1154139621756720095,7002528212841152256,11885527387350104655,244951947687908063,17293874443967455022,4463595199089635389,6043678133940641621,17965948658502559288,233592742658]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8_2 : List (List Nat) := [[w34,w1,w5,w2,w4,w0,w3],[w1,w5,w13,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w16,w3],[w11,w1,w5,w2,w4,w0,w3],[w37,w1,w5,w2,w4,w0,w3],[w1,w5,w42,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w46],[w10,w1,w5,w2,w4,w0,w3],[w68,w1,w5,w2,w4,w0,w3],[w6,w1,w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_2 : LevelN true s23_T 8 s23_d_8_2 := levelStep_fast (nl := 570) (nx := s23_x_7) (decHints s23_P 907 [2657476799167852865,4466537148192609247,17370738842771984853,1288299139814253885,18210044370703937553,13055368735784686381,17298611814627508171,1153204083407007277,16070600429442904065,2176192855020532067,6214389023187952607,5709498230176101423,4981031720296691197,16092553915764532191,18316947991440901922,5545457522946405165,12889087493314692412,16115636424408952919,16129147219801406307,2648924980409097827,5901632935030566386,16374513210167395295,17321934149001757663,1039296600546997821,4464968783998256520,8349452973382967847,14322404755776986964,16102407102928153638,2914918721082228579,12051055250877543391,8349492787394307781,16121462637621276892,2373627965710672642,4798635915491860237,10583192867452371490,2171000975692525789,17375977597933843167,3737726015842161469,1602707882504371711,16662747847887549410,17447225829562917106,3180071368135967264,16080170637620428274,13989451336893277059,9502428354096389952,17332171284329672183,13276032981454133309,16340959901871652336,9502351271467166848,9502569091718963004,6848903644495560191,877074798516930291,3310358905749692194,16802350537358904549,16078514972198625036,279204682530996466,305666654331878906,14007284960696157151,2338458880229649442,4463693118903148318,16339738112887611209,17911905601109704179,4807942223626737981,1302105725338205682,16132160119533527554,3356271485093293459,17514420827522659106,16208810060202991562,17514308803870192926,7795153423393880365,16118451189353345506,16106066273818858275,17862086403001546835,4463328980289857853,17656993412053792249,12667717502303476285,4839748864579743229,1368181979281017907,14973437616614092748,221522881311273784,3395483162133061395,4467293615968612833,15196246798423547714,16083252773146604345,3396317355233719203,10655279721511726881,12618544037120647715,15893001839296320240,15222975079726967543,7362813486587294455,2460130218459979645,2173201083888033572,17299415785792465711,2315807007793173053,10655338782949187617,4463607294107787812,2894459014601191290,3326088503580047394,12267229664407823327,7900404231054271455,16070608093171070879,1592934998690627491,5421753663656997855,7627365387761181491,7400504195674371039,2932933502761472991,18424133007815191330,16088034288090655513,12355113182487500098,16084071903907381983,17449973971854162866,4463605797927996973,3737814233917939472,15304321384511829557,17480508621851535833,3632502699408222013,11356738994564177443,12339284920259262051,1349740619194581538,17474674514246627362,4463668505710043730,4569733461919867627,17430389739348757492,2177999785647333187,4463634437498925538,2441904540755418913,5980696601039139774,12809327008843609571,5493815143050264048,17853359003815756767,14114149882480528445,15870118580125974010,17428661921106988811,3310353614866426356,17883214374376508260,14973111897986096907,4552565153101327869,17880380348176729055,16124080676623315773,4466009383553071443,17343354734569054199,16139561832286222909,4463300189687250627,29]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8_3 : List (List Nat) := [[w1,w5,w2,w4,w38,w0,w3],[w1,w5,w2,w4,w0,w3,w33],[w20,w1,w5,w2,w4,w0,w3],[w43,w1,w5,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_3 : LevelN true s23_T 8 s23_d_8_3 := levelStep_fast (nl := 570) (nx := s23_x_7) (decHints s23_P 393 [17722191944864919469,12498665421244706123,3260029176286730015,17525104454229373763,17857581681262946861,224742328275791405,5565871909737722643,3700028010640831763,3688983690982802399,16084276074834550578,9889324805953566675,15266981869035998773,3885548683392931896,4463598420253679390,14758823357839500189,12461792199072282874,18070371102479631071,14079994692396430893,18074035221429089866,16108582010093550909,278975157017376738,9456989824525352436,16070556564668233315,18013118536723799507,16084152014840894431,665958967238590163,16123976412689392607,7885073313495737910,16365586223652396856,3332087931876613474,380780061769589727,17655768461446800351,16419883615378167613,15589351817581837815,3691513391997664753,10878039783248903670,14465434708738170764,10143845741494118904,18280919262521325109,16108863468158839853,4464777930456815346,7196531083481331122,12195170014190494166,5824243994834724405,2179168494457086419,4387595877288394227,3617287913545413683,14787631169203855154,15239982096600755507,10204022985179733496,15433265078574138079,18429537945927212941,14807604651093896493,2584909222051569438,4463609091911269884,11808360423718379463,4382516867656130097,1004789614]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8 : List (List Nat) := ((s23_d_8_0 ++ s23_d_8_1) ++ (s23_d_8_2 ++ s23_d_8_3))
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := (LevelN_append (LevelN_append s23_l_8_0 s23_l_8_1) (LevelN_append s23_l_8_2 s23_l_8_3))
def s23_x_8 := toC16 s23_d_8
theorem s23_n_8 : 35 = s23_d_8.length := rfl
def s23_d_9 : List (List Nat) := [[w1,w5,w2,w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_9 : LevelN true s23_T 9 s23_d_9 := levelStep_fast (nl := 35) (nx := s23_x_8) (decHints s23_P 53 [17588228143187960308,3408168570319008804,18252936415997087564,10320828123859607333,11958868288376641012,13970017561436811752,9912272145707141373,10342229087171075870,50683]) s23_cfg s23_l_8 s23_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 10 := lowSearch s23_B s23_l_9 (by decide +kernel)

def T_raw : Nat := 12297899018394794752
def wit : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [7, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s23_T) (V := 12) (p0 := 8) (p1 := 10) (p2 := 11) (p3 := 31) (by decide +kernel) (by decide +kernel) s23_B (by change LowN true s23_R s23_T 10; exact s23_L) h hlt

end PEqualNP.Outside.V_meta_129625__k12

theorem PEqualNP.Outside.V_meta_129625__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297899018394794752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297899018394794752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129625__k12.upper, PEqualNP.Outside.V_meta_129625__k12.lower⟩
